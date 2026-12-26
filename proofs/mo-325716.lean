import OMAStatements.S_mo_325716
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellFoundedSet

universe u v

namespace Mo325716Proof

open OMA.S_mo_325716

/-! ### Section 1: Reduction retraction and cubical decomposition properties -/

private lemma posIndices_mem_of_pos :
    ∀ {m : ℕ} (w : Fin m → NonnegReal) (i : Fin m) (hi : (0 : ℝ) < (w i).1),
      (⟨i, hi⟩ : { j : Fin m // (0 : ℝ) < (w j).1 }) ∈ posIndices w
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, w, i, hi => by
    refine Fin.cases ?_ ?_ i hi
    · intro h0
      simp only [posIndices, dif_pos h0, List.mem_cons, true_or]
    · intro (j : Fin m) hj
      let w' : Fin m → NonnegReal := fun k => w k.succ
      have hmem : (⟨j, hj⟩ : { k : Fin m // (0 : ℝ) < (w' k).1 }) ∈ posIndices w' :=
        posIndices_mem_of_pos w' j hj
      have htail : (⟨j.succ, hj⟩ : { k : Fin (m + 1) // (0 : ℝ) < (w k).1 }) ∈
          (posIndices w').map (fun p => ⟨p.1.succ, p.2⟩) :=
        List.mem_map.mpr ⟨⟨j, hj⟩, hmem, rfl⟩
      simp only [posIndices]
      split_ifs
      · exact List.mem_cons_of_mem _ htail
      · exact htail

private lemma posIndices_pairwise :
    ∀ {m : ℕ} (w : Fin m → NonnegReal),
      List.Pairwise (fun a b : { j : Fin m // (0 : ℝ) < (w j).1 } => a.1 < b.1) (posIndices w)
  | 0, _ => List.Pairwise.nil
  | _ + 1, w => by
    have ih := posIndices_pairwise (fun k => w k.succ)
    have htail : List.Pairwise
        (fun a b : { j // (0 : ℝ) < (w j).1 } => a.1 < b.1)
        ((posIndices (fun k => w k.succ)).map (fun p => ⟨p.1.succ, p.2⟩)) := by
      rw [List.pairwise_map]
      exact ih.imp (fun h => Fin.succ_lt_succ_iff.mpr h)
    simp only [posIndices]
    split_ifs with h0
    · refine List.Pairwise.cons ?_ htail
      intro b hb
      rcases List.mem_map.mp hb with ⟨p, _, rfl⟩
      exact Fin.succ_pos p.1
    · exact htail

private lemma posIndices_strictMono {m : ℕ} (w : Fin m → NonnegReal) :
    StrictMono (fun r : Fin (posIndices w).length => ((posIndices w).get r).1) := by
  intro r₁ r₂ hr
  exact List.pairwise_iff_get.mp (posIndices_pairwise w) r₁ r₂ hr

private lemma posIndices_exists_get {m : ℕ} (w : Fin m → NonnegReal)
    (i : Fin m) (hi : (0 : ℝ) < (w i).1) :
    ∃ r : Fin (posIndices w).length, ((posIndices w).get r).1 = i := by
  rcases List.mem_iff_get.mp (posIndices_mem_of_pos w i hi) with ⟨r, hr⟩
  exact ⟨r, congrArg Subtype.val hr⟩

private lemma posIndices_sum_filter {m : ℕ} (w : Fin m → NonnegReal)
    (P : Fin m → Prop) [DecidablePred P] :
    ∑ r ∈ Finset.univ.filter
      (fun r : Fin (posIndices w).length => P ((posIndices w).get r).1),
        (w ((posIndices w).get r).1).1 =
    ∑ i ∈ Finset.univ.filter P, (w i).1 := by
  classical
  have hsub :
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => P i ∧ (0 : ℝ) < (w i).1), (w i).1 =
      ∑ i ∈ Finset.univ.filter P, (w i).1 := by
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.1
    · intro i hi hni
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hni
      have hnp : ¬ (0 : ℝ) < (w i).1 := fun hp => hni ⟨hi, hp⟩
      exact le_antisymm (not_lt.mp hnp) (w i).2
  rw [← hsub]
  refine Finset.sum_nbij (fun r : Fin (posIndices w).length => ((posIndices w).get r).1)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr, ((posIndices w).get r).2⟩
  · intro r₁ _ r₂ _ heq
    exact (posIndices_strictMono w).injective heq
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨hiP, hiPos⟩
    rcases posIndices_exists_get w i hiPos with ⟨r, hr⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr.symm ▸ hiP⟩, hr⟩

private lemma posIndices_sum {m : ℕ} (w : Fin m → NonnegReal) :
    ∑ r : Fin (posIndices w).length, (w ((posIndices w).get r).1).1 =
    ∑ i : Fin m, (w i).1 := by
  have h := posIndices_sum_filter w (fun _ => True)
  have h1 : (∑ r ∈ Finset.univ.filter (fun _ : Fin (posIndices w).length => True),
      (w ((posIndices w).get r).1).1) =
      ∑ r : Fin (posIndices w).length, (w ((posIndices w).get r).1).1 :=
    Finset.sum_congr (Finset.filter_true_of_mem (fun _ _ => trivial)) (fun _ _ => rfl)
  have h2 : (∑ i ∈ Finset.univ.filter (fun _ : Fin m => True), (w i).1) =
      ∑ i : Fin m, (w i).1 :=
    Finset.sum_congr (Finset.filter_true_of_mem (fun _ _ => trivial)) (fun _ _ => rfl)
  exact h1.symm.trans (h.trans h2)

private lemma posIndices_prefix_sum {m : ℕ} (w : Fin m → NonnegReal)
    (r : Fin (posIndices w).length) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (posIndices w).length => k < r),
      (w ((posIndices w).get k).1).1 =
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i < ((posIndices w).get r).1), (w i).1 := by
  have hfilt :
      Finset.univ.filter (fun k : Fin (posIndices w).length => k < r) =
      Finset.univ.filter (fun k : Fin (posIndices w).length =>
        ((posIndices w).get k).1 < ((posIndices w).get r).1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      (posIndices_strictMono w).lt_iff_lt]
  rw [hfilt]
  exact posIndices_sum_filter w (fun i => i < ((posIndices w).get r).1)

private lemma reduceSchedule_sideLength {n : ℕ} {A : Type v}
    (s : CubeSchedule n A) (d : Fin n) :
    sideLength (reduceSchedule s).1 d = sideLength s d :=
  posIndices_sum (s.2 d)

private lemma reduceSchedule_cellLower {n : ℕ} {A : Type v}
    (s : CubeSchedule n A) (d : Fin n) (r : Fin ((reduceSchedule s).1.1.1 d)) :
    cellLower (reduceSchedule s).1 d r =
      cellLower s d ((posIndices (s.2 d)).get r).1 :=
  posIndices_prefix_sum (s.2 d) r

private lemma reduceSchedule_cellUpper {n : ℕ} {A : Type v}
    (s : CubeSchedule n A) (d : Fin n) (r : Fin ((reduceSchedule s).1.1.1 d)) :
    cellUpper (reduceSchedule s).1 d r =
      cellUpper s d ((posIndices (s.2 d)).get r).1 := by
  simp only [cellUpper, reduceSchedule_cellLower]
  rfl

private lemma reduceSchedule_cellBox {n : ℕ} {A : Type v}
    (s : CubeSchedule n A) (r : (d : Fin n) → Fin ((reduceSchedule s).1.1.1 d)) :
    cellBox (reduceSchedule s).1 r =
      cellBox s (fun d => ((posIndices (s.2 d)).get (r d)).1) := by
  ext x
  simp only [cellBox, Set.mem_ofPred, reduceSchedule_cellLower, reduceSchedule_cellUpper]

private lemma cellUpper_eq_sum_le {n : ℕ} {A : Type v}
    (s : CubeSchedule n A) (d : Fin n) (r : Fin (s.1.1 d)) :
    cellUpper s d r =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (s.1.1 d) => k ≤ r), (s.2 d k).1 := by
  have hsplit :
      Finset.univ.filter (fun k : Fin (s.1.1 d) => k ≤ r) =
      insert r (Finset.univ.filter (fun k : Fin (s.1.1 d) => k < r)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_lt_or_eq, or_comm]
  have hnot : r ∉ Finset.univ.filter (fun k : Fin (s.1.1 d) => k < r) := by
    simp
  rw [hsplit, Finset.sum_insert hnot, cellUpper, cellLower, add_comm]

private lemma cellUpper_le_cellLower_of_lt {n : ℕ} {A : Type v}
    (s : CubeSchedule n A) (d : Fin n) {r₁ r₂ : Fin (s.1.1 d)} (h : r₁ < r₂) :
    cellUpper s d r₁ ≤ cellLower s d r₂ := by
  rw [cellUpper_eq_sum_le, cellLower]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => (s.2 d k).2)
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_le_of_lt hk h

private lemma exists_cell_1d {n : ℕ} {A : Type v}
    (s : CubeSchedule n A) (d : Fin n) (hd : sideLength s d = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ r : Fin (s.1.1 d), cellLower s d r ≤ t ∧ t ≤ cellUpper s d r := by
  classical
  have hm : 0 < s.1.1 d := by
    by_contra h0
    have hz : s.1.1 d = 0 := Nat.eq_zero_of_not_pos h0
    have hsum : sideLength s d = 0 := by
      unfold sideLength
      exact Finset.sum_eq_zero (fun r _ => Fin.elim0 (hz ▸ r))
    linarith
  let rmax : Fin (s.1.1 d) := ⟨s.1.1 d - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hmax : cellUpper s d rmax = 1 := by
    rw [cellUpper_eq_sum_le, ← hd, sideLength]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, rmax]
    exact Nat.le_sub_one_of_lt k.2
  let E : Finset (Fin (s.1.1 d)) :=
    Finset.univ.filter (fun r => t ≤ cellUpper s d r)
  have hE : E.Nonempty := by
    refine ⟨rmax, ?_⟩
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hmax]
    exact ht1
  let r₀ : Fin (s.1.1 d) := E.min' hE
  have hr₀_up : t ≤ cellUpper s d r₀ :=
    (Finset.mem_filter.mp (Finset.min'_mem E hE)).2
  refine ⟨r₀, ?_, hr₀_up⟩
  by_cases hz : r₀.1 = 0
  · have hlow : cellLower s d r₀ = 0 := by
      unfold cellLower
      refine Finset.sum_eq_zero (fun k hk => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hz] at hk
      omega
    linarith
  · have hp : r₀.1 - 1 < s.1.1 d := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r₀.2
    let r' : Fin (s.1.1 d) := ⟨r₀.1 - 1, hp⟩
    have hlt : r' < r₀ := by
      simp only [Fin.lt_def, r']
      omega
    have hnot : r' ∉ E := fun hmem => not_lt_of_ge (Finset.min'_le E r' hmem) hlt
    have hgt : cellUpper s d r' < t := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
    have heq : cellLower s d r₀ = cellUpper s d r' := by
      rw [cellUpper_eq_sum_le, cellLower]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, r']
      omega
    linarith

private lemma isCubeDecomposition_of_isUnit {n : ℕ} {A : Type v}
    (s : ReducedCubeSchedule n A) (hunit : IsUnitSchedule s.1) :
    IsCubeDecomposition s := by
  refine ⟨hunit, ?_, ?_, ?_⟩
  · intro d r
    have hlow : 0 ≤ cellLower s.1 d r :=
      Finset.sum_nonneg (fun k _ => (s.1.2 d k).2)
    have hlt : cellLower s.1 d r < cellUpper s.1 d r := by
      simp only [cellUpper, lt_add_iff_pos_right]
      exact s.2 d r
    have hup : cellUpper s.1 d r ≤ 1 := by
      rw [cellUpper_eq_sum_le, ← hunit d, sideLength]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k _ => Finset.mem_univ k) (fun k _ _ => (s.1.2 d k).2)
    exact ⟨hlow, hlt, hup⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : ∀ d : Fin n, ∃ r : Fin (s.1.1.1 d),
        cellLower s.1 d r ≤ (x d).1 ∧ (x d).1 ≤ cellUpper s.1 d r :=
      fun d => exists_cell_1d s.1 d (hunit d) (x d).1 (x d).2.1 (x d).2.2
    exact ⟨fun d => Classical.choose (hex d),
      fun d => Classical.choose_spec (hex d)⟩
  · intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hex : ∃ d : Fin n, r₁ d ≠ r₂ d := by
      by_contra hall
      apply hne
      funext d
      exact Classical.not_not.mp (fun hd => hall ⟨d, hd⟩)
    rcases hex with ⟨d, hd⟩
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · have hle := cellUpper_le_cellLower_of_lt s.1 d hlt
      linarith [(hx₁ d).2, (hx₂ d).1]
    · have hle := cellUpper_le_cellLower_of_lt s.1 d hgt
      linarith [(hx₂ d).2, (hx₁ d).1]

/-! ### Section 2: Hausdorffness of the reduced cubical schedule space -/

private def EpsClose {n : ℕ} {A : Type v}
    (s : ReducedCubeSchedule n A) (ε : ℝ) (s' : ReducedCubeSchedule n A) : Prop :=
  ∃ φ : (d : Fin n) → Fin (s.1.1.1 d) → Fin (s'.1.1.1 d),
    (∀ d, StrictMono (φ d)) ∧
    (∀ d r, |(s'.1.2 d (φ d r)).1 - (s.1.2 d r).1| < ε) ∧
    (∀ d, ∑ k ∈ Finset.univ.filter
      (fun k : Fin (s'.1.1.1 d) => ∀ r, φ d r ≠ k), (s'.1.2 d k).1 < ε) ∧
    (∀ r : (d : Fin n) → Fin (s.1.1.1 d),
      s'.1.1.2 (fun d => φ d (r d)) = s.1.1.2 r)

private lemma self_mem_epsClose {n : ℕ} {A : Type v}
    (s : ReducedCubeSchedule n A) {ε : ℝ} (hε : 0 < ε) :
    EpsClose s ε s := by
  refine ⟨fun _ => id, fun _ => strictMono_id, ?_, ?_, fun _ => rfl⟩
  · intro d r
    simpa using hε
  · intro d
    have hemp : Finset.univ.filter (fun k : Fin (s.1.1.1 d) => ∀ r, r ≠ k) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_forall, Classical.not_not]
      exact ⟨k, rfl⟩
    simpa [hemp] using hε

private lemma isOpen_forall_fin {α : Type*} [TopologicalSpace α] {ι : Type*} [Finite ι]
    {P : ι → α → Prop} (hP : ∀ i, IsOpen { x : α | P i x }) :
    IsOpen { x : α | ∀ i, P i x } := by
  have heq : { x : α | ∀ i, P i x } = ⋂ i, { x : α | P i x } := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iInter]
  rw [heq]
  exact isOpen_iInter_of_finite hP

private lemma isOpen_epsClose {n : ℕ} {A : Type v}
    (s : ReducedCubeSchedule n A) (ε : ℝ) :
    @IsOpen (ReducedCubeSchedule n A) (reducedCubeScheduleTopology n A)
      { s' | EpsClose s ε s' } := by
  classical
  rw [isOpen_coinduced, isOpen_sigma_iff]
  intro g
  rw [isOpen_iff_forall_mem_open]
  intro t₀ ht₀
  rcases ht₀ with ⟨φ, hφ_mono, hφ_dist, hφ_rem, hφ_lbl⟩
  let ψ : (d : Fin n) → Fin (s.1.1.1 d) → Fin (g.1 d) :=
    fun d r => ((posIndices (t₀ d)).get (φ d r)).1
  have hψ_mono : ∀ d, StrictMono (ψ d) :=
    fun d => (posIndices_strictMono (t₀ d)).comp (hφ_mono d)
  let O : Set ((d : Fin n) → Fin (g.1 d) → NonnegReal) :=
    { t | (∀ d r, (0 : ℝ) < (t d (ψ d r)).1) ∧
          (∀ d r, |(t d (ψ d r)).1 - (s.1.2 d r).1| < ε) ∧
          (∀ d, ∑ i ∈ Finset.univ.filter
            (fun i : Fin (g.1 d) => ∀ r, ψ d r ≠ i), (t d i).1 < ε) }
  have hcoord : ∀ (d : Fin n) (i : Fin (g.1 d)),
      Continuous (fun t : (d : Fin n) → Fin (g.1 d) → NonnegReal => (t d i).1) :=
    fun d i => continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply d))
  have hO_open : IsOpen O := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_forall_fin (fun d => isOpen_forall_fin (fun r =>
        isOpen_Ioi.preimage (hcoord d (ψ d r))))
    · exact isOpen_forall_fin (fun d => isOpen_forall_fin (fun r =>
        isOpen_Iio.preimage (((hcoord d (ψ d r)).sub continuous_const).abs)))
    · exact isOpen_forall_fin (fun d =>
        isOpen_Iio.preimage (continuous_finsetSum _ (fun i _ => hcoord d i)))
  have ht₀_mem : t₀ ∈ O := by
    refine ⟨?_, ?_, ?_⟩
    · intro d r
      exact ((posIndices (t₀ d)).get (φ d r)).2
    · intro d r
      exact hφ_dist d r
    · intro d
      rw [← posIndices_sum_filter (t₀ d) (fun i => ∀ r, ψ d r ≠ i)]
      have hfilt :
          Finset.univ.filter (fun k : Fin (posIndices (t₀ d)).length =>
            ∀ r, ψ d r ≠ ((posIndices (t₀ d)).get k).1) =
          Finset.univ.filter (fun k : Fin (posIndices (t₀ d)).length =>
            ∀ r, φ d r ≠ k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ψ]
        constructor <;> intro hk r hne
        · exact hk r (congrArg (fun j => ((posIndices (t₀ d)).get j).1) hne)
        · exact hk r ((posIndices_strictMono (t₀ d)).injective hne)
      have heq_sum : ∑ r ∈ Finset.univ.filter
            (fun k : Fin (posIndices (t₀ d)).length => ∀ r, φ d r ≠ k),
            (t₀ d ((posIndices (t₀ d)).get r).1).1 =
          ∑ k ∈ Finset.univ.filter
            (fun k : Fin ((reduceSchedule ⟨g, t₀⟩).1.1.1 d) => ∀ r, φ d r ≠ k),
            ((reduceSchedule ⟨g, t₀⟩).1.2 d k).1 :=
        Finset.sum_congr (by congr) (fun _ _ => rfl)
      rw [hfilt, heq_sum]
      exact hφ_rem d
  refine ⟨O, ?_, hO_open, ht₀_mem⟩
  intro t ⟨ht_pos, ht_dist, ht_rem⟩
  have hex : ∀ (d : Fin n) (r : Fin (s.1.1.1 d)),
      ∃ k : Fin (posIndices (t d)).length, ((posIndices (t d)).get k).1 = ψ d r :=
    fun d r => posIndices_exists_get (t d) (ψ d r) (ht_pos d r)
  let φ' : (d : Fin n) → Fin (s.1.1.1 d) → Fin (posIndices (t d)).length :=
    fun d r => Classical.choose (hex d r)
  have hφ'_eq : ∀ d r, ((posIndices (t d)).get (φ' d r)).1 = ψ d r :=
    fun d r => Classical.choose_spec (hex d r)
  refine ⟨φ', ?_, ?_, ?_, ?_⟩
  · intro d r₁ r₂ hr
    have hlt : ((posIndices (t d)).get (φ' d r₁)).1 <
        ((posIndices (t d)).get (φ' d r₂)).1 := by
      rw [hφ'_eq, hφ'_eq]
      exact hψ_mono d hr
    exact (posIndices_strictMono (t d)).lt_iff_lt.mp hlt
  · intro d r
    change |(t d ((posIndices (t d)).get (φ' d r)).1).1 - (s.1.2 d r).1| < ε
    rw [hφ'_eq]
    exact ht_dist d r
  · intro d
    have hfilt :
        Finset.univ.filter (fun k : Fin (posIndices (t d)).length => ∀ r, φ' d r ≠ k) =
        Finset.univ.filter (fun k : Fin (posIndices (t d)).length =>
          (fun i => ∀ r, ψ d r ≠ i) ((posIndices (t d)).get k).1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hk r hne
      · apply hk r
        apply (posIndices_strictMono (t d)).injective
        exact (hφ'_eq d r).trans hne
      · apply hk r
        exact (hφ'_eq d r).symm.trans (congrArg (fun j => ((posIndices (t d)).get j).1) hne)
    change ∑ k ∈ Finset.univ.filter
        (fun k : Fin (posIndices (t d)).length => ∀ r, φ' d r ≠ k),
        (t d ((posIndices (t d)).get k).1).1 < ε
    rw [hfilt, posIndices_sum_filter (t d) (fun i => ∀ r, ψ d r ≠ i)]
    exact ht_rem d
  · intro r
    change g.2 (fun d => ((posIndices (t d)).get (φ' d (r d))).1) = s.1.1.2 r
    have hfun : (fun d => ((posIndices (t d)).get (φ' d (r d))).1) =
        (fun d => ψ d (r d)) := funext (fun d => hφ'_eq d (r d))
    rw [hfun]
    exact hφ_lbl r

private lemma strictMono_fin_eq_of_range_eq {p q m : ℕ}
    {f : Fin p → Fin m} {g : Fin q → Fin m}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) :
    p = q ∧ ∀ (i : Fin p) (j : Fin q), i.1 = j.1 → f i = g j := by
  have himg : Finset.univ.image f = Finset.univ.image g := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp hr x
  have hpq : p = q := by
    have h1 := Finset.card_image_of_injective (Finset.univ : Finset (Fin p)) hf.injective
    have h2 := Finset.card_image_of_injective (Finset.univ : Finset (Fin q)) hg.injective
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    rw [← h1, himg, h2]
  refine ⟨hpq, ?_⟩
  subst hpq
  have hpoint : ∀ k : ℕ, ∀ hk : k < p, f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hfg : f ⟨k, hk⟩ ∈ Set.range g := hr ▸ ⟨⟨k, hk⟩, rfl⟩
      rcases hfg with ⟨j₁, hj₁⟩
      have hgf : g ⟨k, hk⟩ ∈ Set.range f := hr.symm ▸ ⟨⟨k, hk⟩, rfl⟩
      rcases hgf with ⟨j₂, hj₂⟩
      have hle₁ : k ≤ j₁.1 := by
        by_contra hlt
        have hj₁k : j₁.1 < k := Nat.lt_of_not_ge hlt
        have heq : f ⟨j₁.1, lt_trans hj₁k hk⟩ = g j₁ := ih j₁.1 hj₁k (lt_trans hj₁k hk)
        have hinj : (⟨j₁.1, lt_trans hj₁k hk⟩ : Fin p) = ⟨k, hk⟩ :=
          hf.injective (heq.trans hj₁)
        exact Nat.ne_of_lt hj₁k (congrArg Fin.val hinj)
      have hle₂ : k ≤ j₂.1 := by
        by_contra hlt
        have hj₂k : j₂.1 < k := Nat.lt_of_not_ge hlt
        have heq : f j₂ = g ⟨j₂.1, lt_trans hj₂k hk⟩ := ih j₂.1 hj₂k (lt_trans hj₂k hk)
        have hinj : (⟨j₂.1, lt_trans hj₂k hk⟩ : Fin p) = ⟨k, hk⟩ :=
          hg.injective (heq.symm.trans hj₂)
        exact Nat.ne_of_lt hj₂k (congrArg Fin.val hinj)
      have h1 : g ⟨k, hk⟩ ≤ f ⟨k, hk⟩ := by
        rw [← hj₁]
        exact hg.monotone (Fin.le_def.mpr hle₁)
      have h2 : f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ := by
        rw [← hj₂]
        exact hf.monotone (Fin.le_def.mpr hle₂)
      exact le_antisymm h2 h1
  intro i j hij
  have hj : j = i := Fin.ext hij.symm
  rw [hj]
  exact hpoint i.1 i.2

private lemma exists_min_width {n : ℕ} {A : Type v}
    (s : ReducedCubeSchedule n A) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (d : Fin n) (r : Fin (s.1.1.1 d)), μ ≤ (s.1.2 d r).1 := by
  let S : Finset (Σ d : Fin n, Fin (s.1.1.1 d)) := Finset.univ
  by_cases hS : S.Nonempty
  · let μ : ℝ := min 1 (S.inf' hS (fun p => (s.1.2 p.1 p.2).1))
    refine ⟨μ, ?_, ?_⟩
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro p _
      exact s.2 p.1 p.2
    · intro d r
      exact le_trans (min_le_right _ _)
        (Finset.inf'_le (fun p : Σ d : Fin n, Fin (s.1.1.1 d) => (s.1.2 p.1 p.2).1)
          (Finset.mem_univ ⟨d, r⟩))
  · exact ⟨1, zero_lt_one, fun d r => False.elim (hS ⟨⟨d, r⟩, Finset.mem_univ _⟩)⟩

private lemma epsClose_range_eq {n : ℕ} {A : Type v}
    {s s' : ReducedCubeSchedule n A} {μ ε : ℝ}
    (hμ : ∀ d r, μ ≤ (s.1.2 d r).1) (hε : 3 * ε ≤ μ) (hε_pos : 0 < ε)
    {φ : (d : Fin n) → Fin (s.1.1.1 d) → Fin (s'.1.1.1 d)}
    (hdist : ∀ d r, |(s'.1.2 d (φ d r)).1 - (s.1.2 d r).1| < ε)
    (hrem : ∀ d, ∑ k ∈ Finset.univ.filter
      (fun k : Fin (s'.1.1.1 d) => ∀ r, φ d r ≠ k), (s'.1.2 d k).1 < ε)
    (d : Fin n) :
    Set.range (φ d) = { k : Fin (s'.1.1.1 d) | ε < (s'.1.2 d k).1 } := by
  classical
  ext k
  simp only [Set.mem_range, Set.mem_ofPred]
  constructor
  · rintro ⟨r, rfl⟩
    have h1 := (abs_lt.mp (hdist d r)).1
    have h2 := hμ d r
    linarith
  · intro hk
    by_contra hnot
    have hmem : k ∈ Finset.univ.filter
        (fun j : Fin (s'.1.1.1 d) => ∀ r, φ d r ≠ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun r hr => hnot ⟨r, hr⟩
    have hle : (s'.1.2 d k).1 ≤ ∑ j ∈ Finset.univ.filter
        (fun j : Fin (s'.1.1.1 d) => ∀ r, φ d r ≠ j), (s'.1.2 d j).1 :=
      Finset.single_le_sum (fun j _ => (s'.1.2 d j).2) hmem
    linarith [hrem d]

private lemma epsClose_same_grid {n : ℕ} {A : Type v}
    {s₁ s₂ s' : ReducedCubeSchedule n A} {μ ε : ℝ}
    (hμ₁ : ∀ d r, μ ≤ (s₁.1.2 d r).1) (hμ₂ : ∀ d r, μ ≤ (s₂.1.2 d r).1)
    (hε : 3 * ε ≤ μ) (hε_pos : 0 < ε)
    (hc₁ : EpsClose s₁ ε s') (hc₂ : EpsClose s₂ ε s') :
    s₁.1.1 = s₂.1.1 ∧
      ∀ (d : Fin n) (r₁ : Fin (s₁.1.1.1 d)) (r₂ : Fin (s₂.1.1.1 d)),
        r₁.1 = r₂.1 → |(s₁.1.2 d r₁).1 - (s₂.1.2 d r₂).1| < 2 * ε := by
  rcases s₁ with ⟨⟨⟨m₁, a₁⟩, t₁⟩, hs₁⟩
  rcases s₂ with ⟨⟨⟨m₂, a₂⟩, t₂⟩, hs₂⟩
  rcases hc₁ with ⟨φ₁, hmono₁, hdist₁, hrem₁, hlbl₁⟩
  rcases hc₂ with ⟨φ₂, hmono₂, hdist₂, hrem₂, hlbl₂⟩
  have hmatch : ∀ d : Fin n, m₁ d = m₂ d ∧
      ∀ (i : Fin (m₁ d)) (j : Fin (m₂ d)), i.1 = j.1 → φ₁ d i = φ₂ d j := by
    intro d
    have hr₁ := epsClose_range_eq hμ₁ hε hε_pos hdist₁ hrem₁ d
    have hr₂ := epsClose_range_eq hμ₂ hε hε_pos hdist₂ hrem₂ d
    exact strictMono_fin_eq_of_range_eq (hmono₁ d) (hmono₂ d) (hr₁.trans hr₂.symm)
  have hm : m₁ = m₂ := funext (fun d => (hmatch d).1)
  subst hm
  have hφ : ∀ d r, φ₁ d r = φ₂ d r := fun d r => (hmatch d).2 r r rfl
  have ha : a₁ = a₂ := by
    funext r
    have hl₁ : s'.1.1.2 (fun d => φ₁ d (r d)) = a₁ r := hlbl₁ r
    have hl₂ : s'.1.1.2 (fun d => φ₂ d (r d)) = a₂ r := hlbl₂ r
    rw [← hl₁, ← hl₂]
    exact congrArg s'.1.1.2 (funext (fun d => hφ d (r d)))
  refine ⟨congrArg (Sigma.mk m₁) ha, ?_⟩
  intro d r₁ r₂ hrr
  have hreq : r₂ = r₁ := Fin.ext hrr.symm
  rw [hreq]
  have h1 : |(s'.1.2 d (φ₁ d r₁)).1 - (t₁ d r₁).1| < ε := hdist₁ d r₁
  have h2 : |(s'.1.2 d (φ₂ d r₁)).1 - (t₂ d r₁).1| < ε := hdist₂ d r₁
  rw [← hφ d r₁] at h2
  have htri : |(t₁ d r₁).1 - (t₂ d r₁).1| ≤
      |(s'.1.2 d (φ₁ d r₁)).1 - (t₁ d r₁).1| +
      |(s'.1.2 d (φ₁ d r₁)).1 - (t₂ d r₁).1| := by
    rw [abs_sub_comm (s'.1.2 d (φ₁ d r₁)).1 (t₁ d r₁).1]
    exact abs_sub_le (t₁ d r₁).1 (s'.1.2 d (φ₁ d r₁)).1 (t₂ d r₁).1
  linarith

private lemma reducedCubeSchedule_t2 (n : ℕ) (A : Type v) :
    @T2Space (ReducedCubeSchedule n A) (reducedCubeScheduleTopology n A) := by
  let _ : TopologicalSpace (ReducedCubeSchedule n A) :=
    reducedCubeScheduleTopology n A
  refine T2Space.mk ?_
  intro s₁ s₂ hne
  rcases exists_min_width s₁ with ⟨μ₁, hμ₁_pos, hμ₁⟩
  rcases exists_min_width s₂ with ⟨μ₂, hμ₂_pos, hμ₂⟩
  let μ : ℝ := min μ₁ μ₂
  have hμ_pos : 0 < μ := lt_min hμ₁_pos hμ₂_pos
  have h1 : ∀ d r, μ ≤ (s₁.1.2 d r).1 := fun d r => le_trans (min_le_left _ _) (hμ₁ d r)
  have h2 : ∀ d r, μ ≤ (s₂.1.2 d r).1 := fun d r => le_trans (min_le_right _ _) (hμ₂ d r)
  by_cases hg : s₁.1.1 = s₂.1.1
  · have hdiff : ∃ (d : Fin n) (r₁ : Fin (s₁.1.1.1 d)) (r₂ : Fin (s₂.1.1.1 d)),
        r₁.1 = r₂.1 ∧ (s₁.1.2 d r₁).1 ≠ (s₂.1.2 d r₂).1 := by
      rcases s₁ with ⟨⟨g₁, t₁⟩, hs₁⟩
      rcases s₂ with ⟨⟨g₂, t₂⟩, hs₂⟩
      dsimp only at hg
      subst hg
      by_contra hall
      apply hne
      apply Subtype.ext
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext d r
      apply Subtype.ext
      exact Classical.not_not.mp (fun hd => hall ⟨d, r, r, rfl, hd⟩)
    rcases hdiff with ⟨d, r₁, r₂, hrr, hne_val⟩
    let δ : ℝ := |(s₁.1.2 d r₁).1 - (s₂.1.2 d r₂).1|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne_val)
    let ε : ℝ := min (μ / 3) (δ / 3)
    have hε_pos : 0 < ε := lt_min (div_pos hμ_pos (by norm_num)) (div_pos hδ_pos (by norm_num))
    have hε_μ : 3 * ε ≤ μ := by
      have hle : ε ≤ μ / 3 := min_le_left _ _
      linarith
    have hε_δ : 3 * ε ≤ δ := by
      have hle : ε ≤ δ / 3 := min_le_right _ _
      linarith
    refine ⟨{ s' | EpsClose s₁ ε s' }, { s' | EpsClose s₂ ε s' },
      isOpen_epsClose s₁ ε, isOpen_epsClose s₂ ε,
      self_mem_epsClose s₁ hε_pos, self_mem_epsClose s₂ hε_pos, ?_⟩
    rw [Set.disjoint_left]
    intro s' hc₁ hc₂
    have hlt : δ < 2 * ε := (epsClose_same_grid h1 h2 hε_μ hε_pos hc₁ hc₂).2 d r₁ r₂ hrr
    linarith
  · let ε : ℝ := μ / 3
    have hε_pos : 0 < ε := div_pos hμ_pos (by norm_num)
    have hε_μ : 3 * ε ≤ μ := by change 3 * (μ / 3) ≤ μ; linarith
    refine ⟨{ s' | EpsClose s₁ ε s' }, { s' | EpsClose s₂ ε s' },
      isOpen_epsClose s₁ ε, isOpen_epsClose s₂ ε,
      self_mem_epsClose s₁ hε_pos, self_mem_epsClose s₂ hε_pos, ?_⟩
    rw [Set.disjoint_left]
    intro s' hc₁ hc₂
    exact hg (epsClose_same_grid h1 h2 hε_μ hε_pos hc₁ hc₂).1

/-! ### Section 3: Compact-open continuity and neighborhood finiteness of sub-box infima -/

private noncomputable def boxInf {n : ℕ} {X : Type u} [TopologicalSpace X]
    (g : C(X, ℝ)) (Q : Set (UnitCube n)) (α : C(UnitCube n, X)) : ℝ :=
  sInf ((fun x : UnitCube n => g (α x)) '' Q)

private lemma boxInf_attained {n : ℕ} {X : Type u} [TopologicalSpace X]
    (g : C(X, ℝ)) {Q : Set (UnitCube n)} (hQc : IsCompact Q) (hQn : Q.Nonempty)
    (α : C(UnitCube n, X)) :
    ∃ x₀ ∈ Q, g (α x₀) = boxInf g Q α := by
  have himg_c : IsCompact ((fun x : UnitCube n => g (α x)) '' Q) :=
    hQc.image (g.continuous.comp α.continuous)
  exact himg_c.sInf_mem (hQn.image _)

private lemma boxInf_le_apply {n : ℕ} {X : Type u} [TopologicalSpace X]
    (g : C(X, ℝ)) {Q : Set (UnitCube n)} (hQc : IsCompact Q)
    (α : C(UnitCube n, X)) {x : UnitCube n} (hx : x ∈ Q) :
    boxInf g Q α ≤ g (α x) :=
  csInf_le (hQc.image (g.continuous.comp α.continuous)).bddBelow ⟨x, hx, rfl⟩

private lemma le_boxInf_iff {n : ℕ} {X : Type u} [TopologicalSpace X]
    (g : C(X, ℝ)) {Q : Set (UnitCube n)} (hQc : IsCompact Q) (hQn : Q.Nonempty)
    (α : C(UnitCube n, X)) (c : ℝ) :
    c ≤ boxInf g Q α ↔ ∀ x ∈ Q, c ≤ g (α x) := by
  constructor
  · intro hc x hx
    exact le_trans hc (boxInf_le_apply g hQc α hx)
  · intro hall
    rcases boxInf_attained g hQc hQn α with ⟨x₀, hx₀, heq⟩
    rw [← heq]
    exact hall x₀ hx₀

private lemma continuous_boxInf {n : ℕ} {X : Type u} [TopologicalSpace X]
    (g : C(X, ℝ)) {Q : Set (UnitCube n)} (hQc : IsCompact Q) (hQn : Q.Nonempty) :
    Continuous (boxInf g Q) := by
  rw [continuous_iff_continuousAt]
  intro α₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let m₀ : ℝ := boxInf g Q α₀
  rcases boxInf_attained g hQc hQn α₀ with ⟨x₀, hx₀, hx₀_eq⟩
  let W₁ : Set C(UnitCube n, X) :=
    { α | Set.MapsTo α {x₀} (g ⁻¹' Set.Iio (m₀ + ε)) }
  let W₂ : Set C(UnitCube n, X) :=
    { α | Set.MapsTo α Q (g ⁻¹' Set.Ioi (m₀ - ε)) }
  have hW₁_open : IsOpen W₁ :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton (isOpen_Iio.preimage g.continuous)
  have hW₂_open : IsOpen W₂ :=
    ContinuousMap.isOpen_setOfPred_mapsTo hQc (isOpen_Ioi.preimage g.continuous)
  have hα₁ : α₀ ∈ W₁ := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change g (α₀ x₀) < m₀ + ε
    linarith
  have hα₂ : α₀ ∈ W₂ := by
    intro x hx
    change m₀ - ε < g (α₀ x)
    linarith [boxInf_le_apply g hQc α₀ hx]
  refine Filter.mem_of_superset ((hW₁_open.inter hW₂_open).mem_nhds ⟨hα₁, hα₂⟩) ?_
  rintro α ⟨h₁, h₂⟩
  change |boxInf g Q α - m₀| < ε
  rw [abs_lt]
  constructor
  · rcases boxInf_attained g hQc hQn α with ⟨x₁, hx₁, hx₁_eq⟩
    have hmem : m₀ - ε < g (α x₁) := h₂ hx₁
    linarith
  · have hmem : g (α x₀) < m₀ + ε := h₁ (Set.mem_singleton x₀)
    linarith [boxInf_le_apply g hQc α hx₀]

private lemma continuous_finset_inf' {Y ι : Type*} [TopologicalSpace Y] [DecidableEq ι]
    {S : Finset ι} (hS : S.Nonempty) {F : ι → Y → ℝ} (hF : ∀ i ∈ S, Continuous (F i)) :
    Continuous (fun y : Y => S.inf' hS (fun i => F i y)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.inf'_singleton] using hF i (Finset.mem_singleton_self i)
  | cons i T hiT hTn ih =>
    simp only [Finset.inf'_cons hTn]
    exact (hF i (Finset.mem_cons_self i T)).min
      (ih (fun j hj => hF j (Finset.mem_cons_of_mem hj)))

private lemma continuous_finset_sup' {Y ι : Type*} [TopologicalSpace Y] [DecidableEq ι]
    {S : Finset ι} (hS : S.Nonempty) {F : ι → Y → ℝ} (hF : ∀ i ∈ S, Continuous (F i)) :
    Continuous (fun y : Y => S.sup' hS (fun i => F i y)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.sup'_singleton] using hF i (Finset.mem_singleton_self i)
  | cons i T hiT hTn ih =>
    simp only [Finset.sup'_cons hTn]
    exact (hF i (Finset.mem_cons_self i T)).max
      (ih (fun j hj => hF j (Finset.mem_cons_of_mem hj)))

private lemma exists_local_finset {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ))
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1)
    (α₀ : C(UnitCube n, X)) :
    ∃ (V : Set C(UnitCube n, X)) (F : Finset A),
      IsOpen V ∧ α₀ ∈ V ∧ F.Nonempty ∧
      ∀ α ∈ V, ∀ a ∉ F, ∀ x : UnitCube n, f a (α x) = 0 := by
  classical
  have hpoint : ∀ x : UnitCube n, ∃ (O : Set X) (E : Finset A),
      IsOpen O ∧ α₀ x ∈ O ∧ ∀ a ∉ E, ∀ y ∈ O, f a y = 0 := by
    intro x
    rcases hlf (α₀ x) with ⟨O, hO_nhds, hfin⟩
    rcases mem_nhds_iff.mp hO_nhds with ⟨O', hO'_sub, hO'_open, hxO'⟩
    refine ⟨O', hfin.toFinset, hO'_open, hxO', ?_⟩
    intro a ha y hy
    rw [Set.Finite.mem_toFinset] at ha
    by_contra hne
    exact ha ⟨y, hne, hO'_sub hy⟩
  let Ox : UnitCube n → Set X := fun x => Classical.choose (hpoint x)
  let Ex : UnitCube n → Finset A :=
    fun x => Classical.choose (Classical.choose_spec (hpoint x))
  have hOx : ∀ x, IsOpen (Ox x) ∧ α₀ x ∈ Ox x ∧ ∀ a ∉ Ex x, ∀ y ∈ Ox x, f a y = 0 :=
    fun x => Classical.choose_spec (Classical.choose_spec (hpoint x))
  have hcov : (Set.univ : Set (UnitCube n)) ⊆ ⋃ x : UnitCube n, α₀ ⁻¹' Ox x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, (hOx x).2.1⟩
  rcases isCompact_univ.elim_finite_subcover (fun x => α₀ ⁻¹' Ox x)
    (fun x => (hOx x).1.preimage α₀.continuous) hcov with ⟨T, hT⟩
  let Oall : Set X := ⋃ x ∈ T, Ox x
  have hOall_open : IsOpen Oall := isOpen_biUnion (fun x _ => (hOx x).1)
  let x₀ : UnitCube n := fun _ => ⟨0, le_rfl, zero_le_one⟩
  have hne_a : ∃ a₀ : A, f a₀ (α₀ x₀) ≠ 0 := by
    by_contra hall
    have hz : ∑ᶠ a, f a (α₀ x₀) = 0 :=
      finsum_eq_zero_of_forall_eq_zero (fun a => Classical.not_not.mp (fun h => hall ⟨a, h⟩))
    linarith [hsum (α₀ x₀)]
  rcases hne_a with ⟨a₀, _⟩
  let F : Finset A := insert a₀ (T.biUnion Ex)
  let V : Set C(UnitCube n, X) := { α | Set.MapsTo α Set.univ Oall }
  have hV_open : IsOpen V := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hOall_open
  have hα₀V : α₀ ∈ V := by
    intro x _
    have hx := hT (Set.mem_univ x)
    simp only [Set.mem_iUnion, Set.mem_preimage] at hx
    rcases hx with ⟨z, hzT, hxz⟩
    exact Set.mem_biUnion hzT hxz
  refine ⟨V, F, hV_open, hα₀V, ⟨a₀, Finset.mem_insert_self _ _⟩, ?_⟩
  intro α hα a ha x
  have hmem : α x ∈ Oall := hα (Set.mem_univ x)
  rcases Set.mem_iUnion₂.mp hmem with ⟨z, hzT, hxz⟩
  have haEz : a ∉ Ex z := fun h =>
    ha (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨z, hzT, h⟩))
  exact (hOx z).2.2 a haEz (α x) hxz

private lemma f_le_one {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (a : A) (x : X) :
    f a x ≤ 1 := by
  classical
  rcases hlf x with ⟨O, hO, hfin⟩
  have hsub : Function.support (fun b => f b x) ⊆ (hfin.toFinset : Set A) := by
    intro b hb
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨x, hb, mem_of_mem_nhds hO⟩
  have hsub' : Function.support (fun b => f b x) ⊆ ((insert a hfin.toFinset : Finset A) : Set A) :=
    Set.Subset.trans hsub (Finset.coe_subset.mpr (Finset.subset_insert a _))
  have hfs : ∑ᶠ b, f b x = ∑ b ∈ insert a hfin.toFinset, f b x :=
    finsum_eq_sum_of_support_subset _ hsub'
  have hle : f a x ≤ ∑ b ∈ insert a hfin.toFinset, f b x :=
    Finset.single_le_sum (fun b _ => hnn b x) (Finset.mem_insert_self a _)
  linarith [hsum x]

/-! ### Section 4: Dyadic pattern partition of unity on the cube space -/

private def dyadicBox (n k : ℕ) (q : Fin n → Fin (2 ^ k)) : Set (UnitCube n) :=
  { x | ∀ d : Fin n,
      ((q d).1 : ℝ) / (2 : ℝ) ^ k ≤ (x d).1 ∧
      (x d).1 ≤ (((q d).1 : ℝ) + 1) / (2 : ℝ) ^ k }

private lemma dyadicBox_compact (n k : ℕ) (q : Fin n → Fin (2 ^ k)) :
    IsCompact (dyadicBox n k q) := by
  have hclosed : IsClosed (dyadicBox n k q) := by
    have heq : dyadicBox n k q =
        ⋂ d : Fin n, (fun x : UnitCube n => (x d).1) ⁻¹'
          Set.Icc (((q d).1 : ℝ) / (2 : ℝ) ^ k) ((((q d).1 : ℝ) + 1) / (2 : ℝ) ^ k) := by
      ext x
      simp only [dyadicBox, Set.mem_ofPred, Set.mem_iInter, Set.mem_preimage, Set.mem_Icc]
    rw [heq]
    exact isClosed_iInter (fun d =>
      isClosed_Icc.preimage (continuous_subtype_val.comp (continuous_apply d)))
  exact hclosed.isCompact

private lemma dyadicBox_nonempty (n k : ℕ) (q : Fin n → Fin (2 ^ k)) :
    (dyadicBox n k q).Nonempty := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hmem : ∀ d : Fin n, ((q d).1 : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 := by
    intro d
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpow), ?_⟩
    rw [div_le_one hpow]
    have hle : (q d).1 ≤ 2 ^ k := le_of_lt (q d).2
    exact_mod_cast hle
  refine ⟨fun d => ⟨((q d).1 : ℝ) / (2 : ℝ) ^ k, hmem d⟩, ?_⟩
  intro d
  exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (le_of_lt hpow)⟩

private def coarsenIdx {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (q : Fin (2 ^ k₂)) : Fin (2 ^ k₁) :=
  ⟨q.1 / 2 ^ (k₂ - k₁), by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))]
    calc q.1 < 2 ^ k₂ := q.2
      _ = 2 ^ (k₂ - k₁) * 2 ^ k₁ := by rw [← pow_add, Nat.sub_add_cancel hk]
      _ = 2 ^ k₁ * 2 ^ (k₂ - k₁) := Nat.mul_comm _ _⟩

private lemma dyadic_coarsen_bounds {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (q : Fin (2 ^ k₂)) :
    (((coarsenIdx hk q).1 : ℝ) / (2 : ℝ) ^ k₁) ≤ ((q.1 : ℝ) / (2 : ℝ) ^ k₂) ∧
    (((q.1 : ℝ) + 1) / (2 : ℝ) ^ k₂) ≤ ((((coarsenIdx hk q).1 : ℝ) + 1) / (2 : ℝ) ^ k₁) := by
  have hp₁ : (0 : ℝ) < (2 : ℝ) ^ k₁ := pow_pos (by norm_num) k₁
  have hp₂ : (0 : ℝ) < (2 : ℝ) ^ k₂ := pow_pos (by norm_num) k₂
  have hsplit : (2 : ℝ) ^ k₂ = (2 : ℝ) ^ (k₂ - k₁) * (2 : ℝ) ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  let m : ℕ := 2 ^ (k₂ - k₁)
  have hm_pos : 0 < m := Nat.pow_pos (by norm_num)
  have hlo_nat : (q.1 / m) * m ≤ q.1 := Nat.div_mul_le_self q.1 m
  have hhi_nat : q.1 + 1 ≤ (q.1 / m + 1) * m := by
    have hlt := Nat.lt_mul_div_succ q.1 hm_pos
    rwa [Nat.mul_comm] at hlt
  have hlo_r : ((q.1 / m : ℕ) : ℝ) * ((2 : ℝ) ^ (k₂ - k₁)) ≤ (q.1 : ℝ) := by
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ (k₂ - k₁) := by simp [m]
    rw [← hm_eq]
    exact_mod_cast hlo_nat
  have hhi_r : (q.1 : ℝ) + 1 ≤ (((q.1 / m : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (k₂ - k₁)) := by
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ (k₂ - k₁) := by simp [m]
    rw [← hm_eq]
    exact_mod_cast hhi_nat
  constructor
  · rw [div_le_div_iff₀ hp₁ hp₂, hsplit]
    change ((q.1 / m : ℕ) : ℝ) * ((2 : ℝ) ^ (k₂ - k₁) * (2 : ℝ) ^ k₁) ≤
      (q.1 : ℝ) * (2 : ℝ) ^ k₁
    nlinarith
  · rw [div_le_div_iff₀ hp₂ hp₁, hsplit]
    change ((q.1 : ℝ) + 1) * (2 : ℝ) ^ k₁ ≤
      (((q.1 / m : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (k₂ - k₁) * (2 : ℝ) ^ k₁)
    nlinarith

private lemma dyadicBox_subset_coarsen {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (q : Fin n → Fin (2 ^ k₂)) :
    dyadicBox n k₂ q ⊆ dyadicBox n k₁ (fun d => coarsenIdx hk (q d)) := by
  intro x hx d
  have hb := dyadic_coarsen_bounds hk (q d)
  exact ⟨le_trans hb.1 (hx d).1, le_trans (hx d).2 hb.2⟩

private abbrev Pattern (n : ℕ) (A : Type v) : Type v :=
  Σ k : ℕ, (Fin n → Fin (2 ^ k)) → A

private lemma dyadicIndex_nonempty (n k : ℕ) :
    (Finset.univ : Finset (Fin n → Fin (2 ^ k))).Nonempty :=
  ⟨fun _ => ⟨0, Nat.pow_pos (by norm_num)⟩, Finset.mem_univ _⟩

private noncomputable def patWeight {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (k : ℕ) (c : (Fin n → Fin (2 ^ k)) → A)
    (α : C(UnitCube n, X)) : ℝ :=
  (Finset.univ : Finset (Fin n → Fin (2 ^ k))).inf' (dyadicIndex_nonempty n k)
    (fun q => boxInf (f (c q)) (dyadicBox n k q) α)

private lemma continuous_patWeight {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (k : ℕ) (c : (Fin n → Fin (2 ^ k)) → A) :
    Continuous (patWeight f k c) :=
  continuous_finset_inf' (dyadicIndex_nonempty n k) (fun q _ =>
    continuous_boxInf (f (c q)) (dyadicBox_compact n k q) (dyadicBox_nonempty n k q))

private lemma patWeight_nonneg {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (k : ℕ) (c : (Fin n → Fin (2 ^ k)) → A) (α : C(UnitCube n, X)) :
    0 ≤ patWeight f k c α := by
  unfold patWeight
  rw [Finset.le_inf'_iff]
  intro q _
  rw [le_boxInf_iff (f (c q)) (dyadicBox_compact n k q) (dyadicBox_nonempty n k q)]
  exact fun x _ => hnn (c q) (α x)

private lemma patWeight_bounds {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1)
    (k : ℕ) (c : (Fin n → Fin (2 ^ k)) → A) (α : C(UnitCube n, X)) :
    0 ≤ patWeight f k c α ∧ patWeight f k c α ≤ 1 := by
  refine ⟨patWeight_nonneg f hnn k c α, ?_⟩
  let q₀ : Fin n → Fin (2 ^ k) := fun _ => ⟨0, Nat.pow_pos (by norm_num)⟩
  have h1 : patWeight f k c α ≤ boxInf (f (c q₀)) (dyadicBox n k q₀) α :=
    Finset.inf'_le _ (Finset.mem_univ q₀)
  rcases dyadicBox_nonempty n k q₀ with ⟨x₀, hx₀⟩
  have h2 : boxInf (f (c q₀)) (dyadicBox n k q₀) α ≤ f (c q₀) (α x₀) :=
    boxInf_le_apply (f (c q₀)) (dyadicBox_compact n k q₀) α hx₀
  exact le_trans (le_trans h1 h2) (f_le_one f hnn hlf hsum (c q₀) (α x₀))

private lemma patWeight_pos_subset {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    {U : A → Set X} (f : A → C(X, ℝ)) (hsub : ∀ a x, f a x ≠ 0 → x ∈ U a)
    (k : ℕ) (c : (Fin n → Fin (2 ^ k)) → A) (α : C(UnitCube n, X))
    (hpos : 0 < patWeight f k c α) (q : Fin n → Fin (2 ^ k)) :
    α '' dyadicBox n k q ⊆ U (c q) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : patWeight f k c α ≤ boxInf (f (c q)) (dyadicBox n k q) α :=
    Finset.inf'_le _ (Finset.mem_univ q)
  have h2 : boxInf (f (c q)) (dyadicBox n k q) α ≤ f (c q) (α x) :=
    boxInf_le_apply (f (c q)) (dyadicBox_compact n k q) α hx
  exact hsub (c q) (α x) (ne_of_gt (lt_of_lt_of_le hpos (le_trans h1 h2)))

private lemma patWeight_eq_zero_of_not_mem {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    {F : Finset A} {α : C(UnitCube n, X)}
    (hF : ∀ a ∉ F, ∀ x : UnitCube n, f a (α x) = 0)
    (k : ℕ) {c : (Fin n → Fin (2 ^ k)) → A}
    (hc : ¬ ∀ q, c q ∈ F) :
    patWeight f k c α = 0 := by
  have hex : ∃ q, c q ∉ F := by
    by_contra hall
    exact hc (fun q => Classical.not_not.mp (fun h => hall ⟨q, h⟩))
  rcases hex with ⟨q₀, hq₀⟩
  have hle : patWeight f k c α ≤ boxInf (f (c q₀)) (dyadicBox n k q₀) α :=
    Finset.inf'_le _ (Finset.mem_univ q₀)
  rcases dyadicBox_nonempty n k q₀ with ⟨x₀, hx₀⟩
  have hle2 : boxInf (f (c q₀)) (dyadicBox n k q₀) α ≤ f (c q₀) (α x₀) :=
    boxInf_le_apply (f (c q₀)) (dyadicBox_compact n k q₀) α hx₀
  have hge : 0 ≤ patWeight f k c α := patWeight_nonneg f hnn k c α
  linarith [hF (c q₀) hq₀ x₀]

private noncomputable def levelSup {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (k : ℕ) (α : C(UnitCube n, X)) : ℝ :=
  sSup (Set.range (fun c : (Fin n → Fin (2 ^ k)) → A => patWeight f k c α))

private lemma levelSup_eq_finset_sup' {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    [DecidableEq A] (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    {F : Finset A} (hFn : F.Nonempty) {α : C(UnitCube n, X)}
    (hF : ∀ a ∉ F, ∀ x : UnitCube n, f a (α x) = 0) (k : ℕ) :
    levelSup f k α = (Fintype.piFinset (fun _ : Fin n → Fin (2 ^ k) => F)).sup'
      (Fintype.piFinset_nonempty.mpr (fun _ => hFn)) (fun c => patWeight f k c α) := by
  let CF : Finset ((Fin n → Fin (2 ^ k)) → A) := Fintype.piFinset (fun _ => F)
  have hCF : CF.Nonempty := Fintype.piFinset_nonempty.mpr (fun _ => hFn)
  rcases hCF with ⟨c₀, hc₀⟩
  let M : ℝ := CF.sup' ⟨c₀, hc₀⟩ (fun c => patWeight f k c α)
  have hub : ∀ c : (Fin n → Fin (2 ^ k)) → A, patWeight f k c α ≤ M := by
    intro c
    by_cases hc : c ∈ CF
    · exact Finset.le_sup' (fun c' => patWeight f k c' α) hc
    · have hnot : ¬ ∀ q, c q ∈ F := fun hall => hc (Fintype.mem_piFinset.mpr hall)
      have hz := patWeight_eq_zero_of_not_mem f hnn hF k hnot
      have h0 : 0 ≤ M := le_trans (patWeight_nonneg f hnn k c₀ α)
        (Finset.le_sup' (fun c' => patWeight f k c' α) hc₀)
      linarith
  rcases Finset.exists_mem_eq_sup' ⟨c₀, hc₀⟩ (fun c => patWeight f k c α) with ⟨cm, _, hcm⟩
  change levelSup f k α = M
  apply le_antisymm
  · refine csSup_le ⟨patWeight f k c₀ α, ⟨c₀, rfl⟩⟩ ?_
    rintro _ ⟨c, rfl⟩
    exact hub c
  · have hcm' : M = patWeight f k cm α := hcm
    rw [hcm']
    refine le_csSup ⟨M, ?_⟩ ⟨cm, rfl⟩
    rintro _ ⟨c, rfl⟩
    exact hub c

private lemma continuous_levelSup {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (k : ℕ) :
    Continuous (levelSup f k : C(UnitCube n, X) → ℝ) := by
  classical
  rw [continuous_iff_continuousAt]
  intro α₀
  rcases exists_local_finset f hlf hsum α₀ with ⟨V, F, hVo, hαV, hFn, hF⟩
  let CF : Finset ((Fin n → Fin (2 ^ k)) → A) := Fintype.piFinset (fun _ => F)
  have hCF : CF.Nonempty := Fintype.piFinset_nonempty.mpr (fun _ => hFn)
  let g : C(UnitCube n, X) → ℝ := fun α => CF.sup' hCF (fun c => patWeight f k c α)
  have hg : Continuous g :=
    continuous_finset_sup' hCF (fun c _ => continuous_patWeight f k c)
  have heq : levelSup f k =ᶠ[nhds α₀] g := by
    refine Filter.mem_of_superset (hVo.mem_nhds hαV) ?_
    intro α hα
    exact levelSup_eq_finset_sup' f hnn hFn (hF α hα) k
  exact hg.continuousAt.congr heq.symm

private lemma levelSup_bounds {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (k : ℕ) (α : C(UnitCube n, X)) :
    0 ≤ levelSup f k α ∧ levelSup f k α ≤ 1 := by
  classical
  rcases exists_local_finset f hlf hsum α with ⟨V, F, _, hαV, hFn, hF⟩
  rw [levelSup_eq_finset_sup' f hnn hFn (hF α hαV) k]
  let CF : Finset ((Fin n → Fin (2 ^ k)) → A) := Fintype.piFinset (fun _ => F)
  have hCF : CF.Nonempty := Fintype.piFinset_nonempty.mpr (fun _ => hFn)
  rcases hCF with ⟨c₀, hc₀⟩
  constructor
  · exact le_trans (patWeight_nonneg f hnn k c₀ α)
      (Finset.le_sup' (fun c => patWeight f k c α) hc₀)
  · rw [Finset.sup'_le_iff]
    exact fun c _ => (patWeight_bounds f hnn hlf hsum k c α).2

private lemma levelSup_attained {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (k : ℕ) (α : C(UnitCube n, X)) :
    ∃ c : (Fin n → Fin (2 ^ k)) → A, patWeight f k c α = levelSup f k α := by
  classical
  rcases exists_local_finset f hlf hsum α with ⟨V, F, _, hαV, hFn, hF⟩
  rw [levelSup_eq_finset_sup' f hnn hFn (hF α hαV) k]
  let CF : Finset ((Fin n → Fin (2 ^ k)) → A) := Fintype.piFinset (fun _ => F)
  have hCF : CF.Nonempty := Fintype.piFinset_nonempty.mpr (fun _ => hFn)
  rcases Finset.exists_mem_eq_sup' hCF (fun c => patWeight f k c α) with ⟨c, _, hc⟩
  exact ⟨c, hc.symm⟩

private lemma patWeight_le_levelSup {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1)
    (k : ℕ) (c : (Fin n → Fin (2 ^ k)) → A) (α : C(UnitCube n, X)) :
    patWeight f k c α ≤ levelSup f k α := by
  refine le_csSup ⟨1, ?_⟩ ⟨c, rfl⟩
  rintro _ ⟨c', rfl⟩
  exact (patWeight_bounds f hnn hlf hsum k c' α).2

private lemma levelSup_mono {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (α : C(UnitCube n, X)) :
    levelSup f k₁ α ≤ levelSup f k₂ α := by
  rcases levelSup_attained f hnn hlf hsum k₁ α with ⟨c₁, hc₁⟩
  rw [← hc₁]
  let c₂ : (Fin n → Fin (2 ^ k₂)) → A := fun q => c₁ (fun d => coarsenIdx hk (q d))
  refine le_trans ?_ (patWeight_le_levelSup f hnn hlf hsum k₂ c₂ α)
  have hgoal : ∀ q ∈ (Finset.univ : Finset (Fin n → Fin (2 ^ k₂))),
      patWeight f k₁ c₁ α ≤ boxInf (f (c₂ q)) (dyadicBox n k₂ q) α := by
    intro q _
    let q₁ : Fin n → Fin (2 ^ k₁) := fun d => coarsenIdx hk (q d)
    have h1 : patWeight f k₁ c₁ α ≤ boxInf (f (c₁ q₁)) (dyadicBox n k₁ q₁) α :=
      Finset.inf'_le _ (Finset.mem_univ q₁)
    refine le_trans h1 ?_
    rw [le_boxInf_iff (f (c₂ q)) (dyadicBox_compact n k₂ q) (dyadicBox_nonempty n k₂ q)]
    intro x hx
    exact boxInf_le_apply (f (c₁ q₁)) (dyadicBox_compact n k₁ q₁) α
      (dyadicBox_subset_coarsen hk q hx)
  exact Finset.le_inf' (dyadicIndex_nonempty n k₂) _ hgoal

private lemma exists_levelSup_pos {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α : C(UnitCube n, X)) :
    ∃ k : ℕ, 0 < levelSup f k α := by
  have hpoint : ∀ x : UnitCube n, ∃ (a : A) (δ : ℝ),
      0 < δ ∧ ∀ y : UnitCube n, dist y x < 2 * δ → 0 < f a (α y) := by
    intro x
    have hex : ∃ a : A, 0 < f a (α x) := by
      by_contra hall
      have hz : ∑ᶠ a, f a (α x) = 0 :=
        finsum_eq_zero_of_forall_eq_zero (fun a =>
          le_antisymm (not_lt.mp (fun h => hall ⟨a, h⟩)) (hnn a (α x)))
      linarith [hsum (α x)]
    rcases hex with ⟨a, ha⟩
    have hopen : IsOpen { y : UnitCube n | f a (α x) / 2 < f a (α y) } :=
      isOpen_Ioi.preimage ((f a).continuous.comp α.continuous)
    have hxmem : x ∈ { y : UnitCube n | f a (α x) / 2 < f a (α y) } := half_lt_self ha
    rcases Metric.isOpen_iff.mp hopen x hxmem with ⟨ε, hε, hball⟩
    refine ⟨a, ε / 2, half_pos hε, fun y hy => ?_⟩
    have hy' : dist y x < ε := by linarith
    have hmem : f a (α x) / 2 < f a (α y) := hball hy'
    linarith
  let ax : UnitCube n → A := fun x => Classical.choose (hpoint x)
  let δx : UnitCube n → ℝ := fun x => Classical.choose (Classical.choose_spec (hpoint x))
  have hδx : ∀ x, 0 < δx x ∧ ∀ y, dist y x < 2 * δx x → 0 < f (ax x) (α y) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hpoint x))
  have hcov : (Set.univ : Set (UnitCube n)) ⊆ ⋃ x : UnitCube n, Metric.ball x (δx x) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hδx x).1⟩
  rcases isCompact_univ.elim_finite_subcover (fun x => Metric.ball x (δx x))
    (fun _ => Metric.isOpen_ball) hcov with ⟨T, hT⟩
  have hTn : T.Nonempty := by
    let x₀ : UnitCube n := fun _ => ⟨0, le_rfl, zero_le_one⟩
    have hx₀ := hT (Set.mem_univ x₀)
    simp only [Set.mem_iUnion] at hx₀
    rcases hx₀ with ⟨z, hzT, _⟩
    exact ⟨z, hzT⟩
  let δ₀ : ℝ := T.inf' hTn δx
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hTn).mpr (fun z _ => (hδx z).1)
  rcases exists_nat_gt (1 / δ₀) with ⟨k, hk⟩
  have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hmesh : (1 : ℝ) / (2 : ℝ) ^ k < δ₀ := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    rw [div_lt_iff₀ hp]
    have h1 : 1 < (k : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).mp hk
    nlinarith
  have hbox_a : ∀ q : Fin n → Fin (2 ^ k),
      ∃ a : A, 0 < boxInf (f a) (dyadicBox n k q) α := by
    intro q
    rcases dyadicBox_nonempty n k q with ⟨xq, hxq⟩
    have hmem := hT (Set.mem_univ xq)
    simp only [Set.mem_iUnion] at hmem
    rcases hmem with ⟨z, hzT, hxz⟩
    refine ⟨ax z, ?_⟩
    rcases boxInf_attained (f (ax z)) (dyadicBox_compact n k q) (dyadicBox_nonempty n k q) α
      with ⟨ym, hym, hym_eq⟩
    rw [← hym_eq]
    refine (hδx z).2 ym ?_
    have hydist : dist ym xq ≤ (1 : ℝ) / (2 : ℝ) ^ k := by
      rw [dist_pi_le_iff (div_nonneg zero_le_one (pow_nonneg (by norm_num) k))]
      intro d
      change |(ym d).1 - (xq d).1| ≤ (1 : ℝ) / (2 : ℝ) ^ k
      have h1 := hym d
      have h2 := hxq d
      have hsub : (((q d).1 : ℝ) + 1) / (2 : ℝ) ^ k - ((q d).1 : ℝ) / (2 : ℝ) ^ k =
          (1 : ℝ) / (2 : ℝ) ^ k := by ring
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hδz : δ₀ ≤ δx z := Finset.inf'_le δx hzT
    have hxz' : dist xq z < δx z := Metric.mem_ball.mp hxz
    calc dist ym z ≤ dist ym xq + dist xq z := dist_triangle ym xq z
      _ < δ₀ + δx z := add_lt_add_of_le_of_lt (le_trans hydist (le_of_lt hmesh)) hxz'
      _ ≤ 2 * δx z := by linarith
  let c : (Fin n → Fin (2 ^ k)) → A := fun q => Classical.choose (hbox_a q)
  have hc : 0 < patWeight f k c α :=
    (Finset.lt_inf'_iff (dyadicIndex_nonempty n k)).mpr
      (fun q _ => Classical.choose_spec (hbox_a q))
  exact ⟨k, lt_of_lt_of_le hc (patWeight_le_levelSup f hnn hlf hsum k c α)⟩

private noncomputable def levelCut {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (k : ℕ) (α : C(UnitCube n, X)) : ℝ :=
  max 0 (levelSup f k α - 2 * ∑ i ∈ Finset.range k, levelSup f i α)

private noncomputable def rawPat {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (γ : Pattern n A) (α : C(UnitCube n, X)) : ℝ :=
  levelCut f γ.1 α * patWeight f γ.1 γ.2 α

private lemma continuous_rawPat {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (γ : Pattern n A) :
    Continuous (rawPat f γ) := by
  have hcut : Continuous (levelCut f γ.1 : C(UnitCube n, X) → ℝ) :=
    continuous_const.max ((continuous_levelSup f hnn hlf hsum γ.1).sub
      (continuous_const.mul (continuous_finsetSum _ (fun i _ =>
        continuous_levelSup f hnn hlf hsum i))))
  exact hcut.mul (continuous_patWeight f γ.1 γ.2)

private lemma rawPat_nonneg {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (γ : Pattern n A) (α : C(UnitCube n, X)) :
    0 ≤ rawPat f γ α :=
  mul_nonneg (le_max_left _ _) (patWeight_nonneg f hnn γ.1 γ.2 α)

private lemma exists_local_patterns {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α₀ : C(UnitCube n, X)) :
    ∃ (W : Set C(UnitCube n, X)) (S : Finset (Pattern n A)),
      IsOpen W ∧ α₀ ∈ W ∧
      ∀ α ∈ W, ∀ γ ∉ S, rawPat f γ α = 0 := by
  classical
  rcases exists_local_finset f hlf hsum α₀ with ⟨V, F, hVo, hαV, _, hF⟩
  have hex := exists_levelSup_pos f hnn hlf hsum α₀
  let k₀ : ℕ := Nat.find hex
  have hk₀_pos : 0 < levelSup f k₀ α₀ := Nat.find_spec hex
  rcases exists_nat_gt (1 / levelSup f k₀ α₀) with ⟨m, hm⟩
  have hm_mul : 1 < (m : ℝ) * levelSup f k₀ α₀ := (div_lt_iff₀ hk₀_pos).mp hm
  let K : ℕ := k₀ + m
  let W : Set C(UnitCube n, X) :=
    V ∩ { α | levelSup f k₀ α₀ / 2 < levelSup f k₀ α }
  have hWo : IsOpen W :=
    hVo.inter (isOpen_Ioi.preimage (continuous_levelSup f hnn hlf hsum k₀))
  have hαW : α₀ ∈ W := ⟨hαV, half_lt_self hk₀_pos⟩
  let S : Finset (Pattern n A) :=
    (Finset.range K).biUnion (fun k =>
      (Fintype.piFinset (fun _ : Fin n → Fin (2 ^ k) => F)).map
        ⟨Sigma.mk k, sigma_mk_injective⟩)
  refine ⟨W, S, hWo, hαW, ?_⟩
  intro α ⟨hα_V, hα_sup⟩ γ hγ
  change levelSup f k₀ α₀ / 2 < levelSup f k₀ α at hα_sup
  by_cases hk : γ.1 < K
  · have hc_not : ¬ ∀ q, γ.2 q ∈ F := by
      intro hall
      apply hγ
      refine Finset.mem_biUnion.mpr ⟨γ.1, Finset.mem_range.mpr hk, ?_⟩
      exact Finset.mem_map.mpr ⟨γ.2, Fintype.mem_piFinset.mpr hall, rfl⟩
    rw [rawPat, patWeight_eq_zero_of_not_mem f hnn (hF α hα_V) γ.1 hc_not, mul_zero]
  · have hK : K ≤ γ.1 := Nat.le_of_not_lt hk
    have hsub_sum : ∑ i ∈ Finset.Ico k₀ K, levelSup f i α ≤
        ∑ i ∈ Finset.range γ.1, levelSup f i α :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hK))
        (fun i _ _ => (levelSup_bounds f hnn hlf hsum i α).1)
    have hlow : (m : ℝ) * (levelSup f k₀ α₀ / 2) ≤
        ∑ i ∈ Finset.Ico k₀ K, levelSup f i α := by
      have hcard : ((Finset.Ico k₀ K).card : ℝ) = (m : ℝ) := by
        simp only [Nat.card_Ico, K, add_tsub_cancel_left]
      rw [← hcard, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum (Finset.Ico k₀ K) _ _ (fun i hi =>
        le_trans (le_of_lt hα_sup)
          (levelSup_mono f hnn hlf hsum (Finset.mem_Ico.mp hi).1 α))
    have htop : levelSup f γ.1 α ≤ 1 := (levelSup_bounds f hnn hlf hsum γ.1 α).2
    have hcut_zero : levelCut f γ.1 α = 0 := max_eq_left (by linarith)
    rw [rawPat, hcut_zero, zero_mul]

private lemma rawPat_exists_pos {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α : C(UnitCube n, X)) :
    ∃ γ : Pattern n A, 0 < rawPat f γ α := by
  classical
  have hex := exists_levelSup_pos f hnn hlf hsum α
  let k₀ : ℕ := Nat.find hex
  have hk₀_pos : 0 < levelSup f k₀ α := Nat.find_spec hex
  have hprev : ∀ i ∈ Finset.range k₀, levelSup f i α = 0 := by
    intro i hi
    have hnot : ¬ 0 < levelSup f i α := Nat.find_min hex (Finset.mem_range.mp hi)
    exact le_antisymm (not_lt.mp hnot) (levelSup_bounds f hnn hlf hsum i α).1
  have hcut : levelCut f k₀ α = levelSup f k₀ α := by
    unfold levelCut
    rw [Finset.sum_eq_zero hprev, mul_zero, sub_zero, max_eq_right (le_of_lt hk₀_pos)]
  rcases levelSup_attained f hnn hlf hsum k₀ α with ⟨c₀, hc₀⟩
  refine ⟨⟨k₀, c₀⟩, ?_⟩
  change 0 < levelCut f k₀ α * patWeight f k₀ c₀ α
  rw [hcut, hc₀]
  exact mul_pos hk₀_pos hk₀_pos

private noncomputable def partWeight {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (γ : Pattern n A) (α : C(UnitCube n, X)) : ℝ :=
  rawPat f γ α / ∑ᶠ γ', rawPat f γ' α

private lemma rawPat_finsum_pos {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α : C(UnitCube n, X)) :
    0 < ∑ᶠ γ', rawPat f γ' α := by
  classical
  rcases exists_local_patterns f hnn hlf hsum α with ⟨W, S, _, hαW, hS⟩
  rcases rawPat_exists_pos f hnn hlf hsum α with ⟨γ₀, hγ₀⟩
  have hγ₀S : γ₀ ∈ S := by
    by_contra hnot
    linarith [hS α hαW γ₀ hnot]
  have heq : ∑ᶠ γ', rawPat f γ' α = ∑ γ' ∈ S, rawPat f γ' α :=
    finsum_eq_sum_of_support_subset _ (fun γ' hne =>
      Finset.mem_coe.mpr (Classical.not_not.mp (fun hnot => hne (hS α hαW γ' hnot))))
  rw [heq]
  exact lt_of_lt_of_le hγ₀
    (Finset.single_le_sum (fun γ' _ => rawPat_nonneg f hnn γ' α) hγ₀S)

private lemma continuous_partWeight {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (γ : Pattern n A) :
    Continuous (partWeight f γ) := by
  have hden : Continuous (fun α : C(UnitCube n, X) => ∑ᶠ γ', rawPat f γ' α) := by
    rw [continuous_iff_continuousAt]
    intro α₀
    rcases exists_local_patterns f hnn hlf hsum α₀ with ⟨W, S, hWo, hαW, hS⟩
    have hg : Continuous (fun α => ∑ γ' ∈ S, rawPat f γ' α) :=
      continuous_finsetSum S (fun γ' _ => continuous_rawPat f hnn hlf hsum γ')
    have heq : (fun α => ∑ᶠ γ', rawPat f γ' α) =ᶠ[nhds α₀]
        (fun α => ∑ γ' ∈ S, rawPat f γ' α) := by
      refine Filter.mem_of_superset (hWo.mem_nhds hαW) ?_
      intro α hα
      exact finsum_eq_sum_of_support_subset _ (fun γ' hne =>
        Finset.mem_coe.mpr (Classical.not_not.mp (fun hnot => hne (hS α hα γ' hnot))))
    exact hg.continuousAt.congr heq.symm
  exact (continuous_rawPat f hnn hlf hsum γ).div hden
    (fun α => ne_of_gt (rawPat_finsum_pos f hnn hlf hsum α))

private lemma partWeight_nonneg {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (γ : Pattern n A) (α : C(UnitCube n, X)) :
    0 ≤ partWeight f γ α :=
  div_nonneg (rawPat_nonneg f hnn γ α)
    (le_of_lt (rawPat_finsum_pos f hnn hlf hsum α))

private lemma partWeight_sum_eq_one {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1)
    {S : Finset (Pattern n A)} {α : C(UnitCube n, X)}
    (hS : ∀ γ ∉ S, rawPat f γ α = 0) :
    ∑ γ ∈ S, partWeight f γ α = 1 := by
  have hden_eq : ∑ᶠ γ', rawPat f γ' α = ∑ γ ∈ S, rawPat f γ α :=
    finsum_eq_sum_of_support_subset _ (fun γ' hne =>
      Finset.mem_coe.mpr (Classical.not_not.mp (fun hnot => hne (hS γ' hnot))))
  have hpos : 0 < ∑ᶠ γ', rawPat f γ' α := rawPat_finsum_pos f hnn hlf hsum α
  have hsd : ∑ γ ∈ S, partWeight f γ α = (∑ γ ∈ S, rawPat f γ α) * (∑ᶠ γ', rawPat f γ' α)⁻¹ := by
    simp only [partWeight, div_eq_mul_inv, Finset.sum_mul]
  rw [hsd, ← hden_eq]
  exact mul_inv_cancel₀ (ne_of_gt hpos)

private lemma partWeight_pos_subset {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    {U : A → Set X} (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsub : ∀ a x, f a x ≠ 0 → x ∈ U a)
    (hsum : ∀ x, ∑ᶠ a, f a x = 1)
    (γ : Pattern n A) (α : C(UnitCube n, X))
    (hpos : 0 < partWeight f γ α) (q : Fin n → Fin (2 ^ γ.1)) :
    α '' dyadicBox n γ.1 q ⊆ U (γ.2 q) := by
  have hden : 0 < ∑ᶠ γ', rawPat f γ' α := rawPat_finsum_pos f hnn hlf hsum α
  have hraw : 0 < rawPat f γ α := (div_pos_iff_of_pos_right hden).mp hpos
  have hpw : 0 < patWeight f γ.1 γ.2 α := by
    by_contra hnot
    have hz : patWeight f γ.1 γ.2 α = 0 :=
      le_antisymm (not_lt.mp hnot) (patWeight_nonneg f hnn γ.1 γ.2 α)
    rw [rawPat, hz, mul_zero] at hraw
    exact lt_irrefl 0 hraw
  exact patWeight_pos_subset f hsub γ.1 γ.2 α hpw q

/-! ### Section 5: Level-monotone strict total order on patterns and clamped dyadic slices -/

private def cubeTupleLt {n k : ℕ} (p q : Fin n → Fin (2 ^ k)) : Prop :=
  ∃ d : Fin n, (∀ d' < d, p d' = q d') ∧ p d < q d

private lemma cubeTupleLt_irrefl {n k : ℕ} (p : Fin n → Fin (2 ^ k)) :
    ¬ cubeTupleLt p p := by
  rintro ⟨d, _, hlt⟩
  exact lt_irrefl (p d) hlt

private lemma cubeTupleLt_trans {n k : ℕ} {p q r : Fin n → Fin (2 ^ k)}
    (h1 : cubeTupleLt p q) (h2 : cubeTupleLt q r) : cubeTupleLt p r := by
  rcases h1 with ⟨d₁, heq₁, hlt₁⟩
  rcases h2 with ⟨d₂, heq₂, hlt₂⟩
  rcases lt_trichotomy d₁ d₂ with h | rfl | h
  · refine ⟨d₁, fun d' hd' => (heq₁ d' hd').trans (heq₂ d' (lt_trans hd' h)), ?_⟩
    rw [← heq₂ d₁ h]
    exact hlt₁
  · exact ⟨d₁, fun d' hd' => (heq₁ d' hd').trans (heq₂ d' hd'), lt_trans hlt₁ hlt₂⟩
  · refine ⟨d₂, fun d' hd' => (heq₁ d' (lt_trans hd' h)).trans (heq₂ d' hd'), ?_⟩
    rw [heq₁ d₂ h]
    exact hlt₂

private lemma cubeTupleLt_trichotomous {n k : ℕ} (p q : Fin n → Fin (2 ^ k)) :
    cubeTupleLt p q ∨ p = q ∨ cubeTupleLt q p := by
  classical
  by_cases heq : p = q
  · exact Or.inr (Or.inl heq)
  · let D : Finset (Fin n) := Finset.univ.filter (fun d => p d ≠ q d)
    have hD : D.Nonempty := by
      by_contra hemp
      apply heq
      funext d
      by_contra hd
      exact hemp ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
    let d₀ : Fin n := D.min' hD
    have hd₀_ne : p d₀ ≠ q d₀ := (Finset.mem_filter.mp (Finset.min'_mem D hD)).2
    have hprev : ∀ d' < d₀, p d' = q d' := by
      intro d' hd'
      by_contra hne
      exact not_lt_of_ge
        (Finset.min'_le D d' (Finset.mem_filter.mpr ⟨Finset.mem_univ d', hne⟩)) hd'
    rcases lt_or_gt_of_ne hd₀_ne with hlt | hgt
    · exact Or.inl ⟨d₀, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨d₀, fun d' hd' => (hprev d' hd').symm, hgt⟩)

private lemma exists_min_cubeTuple {n k : ℕ} {S : Finset (Fin n → Fin (2 ^ k))}
    (hS : S.Nonempty) : ∃ q₀ ∈ S, ∀ q' ∈ S, ¬ cubeTupleLt q' q₀ := by
  classical
  revert hS
  refine Finset.induction_on S (fun h => False.elim (Finset.not_nonempty_empty h)) ?_
  intro q T _ ih _
  by_cases hTn : T.Nonempty
  · rcases ih hTn with ⟨q₀, hq₀T, hmin⟩
    by_cases hlt : cubeTupleLt q q₀
    · refine ⟨q, Finset.mem_insert_self q T, fun q' hq' hq'q => ?_⟩
      rcases Finset.mem_insert.mp hq' with hq'eq | hq'T
      · rw [hq'eq] at hq'q; exact cubeTupleLt_irrefl q hq'q
      · exact hmin q' hq'T (cubeTupleLt_trans hq'q hlt)
    · refine ⟨q₀, Finset.mem_insert_of_mem hq₀T, fun q' hq' => ?_⟩
      rcases Finset.mem_insert.mp hq' with rfl | hq'T
      · exact hlt
      · exact hmin q' hq'T
  · refine ⟨q, Finset.mem_insert_self q T, fun q' hq' => ?_⟩
    rcases Finset.mem_insert.mp hq' with hq'eq | hq'T
    · rw [hq'eq]; exact cubeTupleLt_irrefl q
    · exact False.elim (hTn ⟨q', hq'T⟩)

private def patFuncLt {n k : ℕ} {A : Type v}
    (c₁ c₂ : (Fin n → Fin (2 ^ k)) → A) : Prop :=
  ∃ q : Fin n → Fin (2 ^ k),
    (∀ q', cubeTupleLt q' q → c₁ q' = c₂ q') ∧ WellOrderingRel (c₁ q) (c₂ q)

private lemma patFuncLt_irrefl {n k : ℕ} {A : Type v}
    (c : (Fin n → Fin (2 ^ k)) → A) : ¬ patFuncLt c c := by
  rintro ⟨q, _, hlt⟩
  exact irrefl_of WellOrderingRel (c q) hlt

private lemma patFuncLt_trans {n k : ℕ} {A : Type v}
    {c₁ c₂ c₃ : (Fin n → Fin (2 ^ k)) → A}
    (h1 : patFuncLt c₁ c₂) (h2 : patFuncLt c₂ c₃) : patFuncLt c₁ c₃ := by
  rcases h1 with ⟨q₁, heq₁, hlt₁⟩
  rcases h2 with ⟨q₂, heq₂, hlt₂⟩
  rcases cubeTupleLt_trichotomous q₁ q₂ with h | rfl | h
  · refine ⟨q₁, fun q' hq' => (heq₁ q' hq').trans
      (heq₂ q' (cubeTupleLt_trans hq' h)), ?_⟩
    rw [← heq₂ q₁ h]
    exact hlt₁
  · exact ⟨q₁, fun q' hq' => (heq₁ q' hq').trans (heq₂ q' hq'),
      IsTrans.trans (c₁ q₁) (c₂ q₁) (c₃ q₁) hlt₁ hlt₂⟩
  · refine ⟨q₂, fun q' hq' => (heq₁ q' (cubeTupleLt_trans hq' h)).trans
      (heq₂ q' hq'), ?_⟩
    rw [heq₁ q₂ h]
    exact hlt₂

private lemma patFuncLt_trichotomous {n k : ℕ} {A : Type v}
    (c₁ c₂ : (Fin n → Fin (2 ^ k)) → A) :
    patFuncLt c₁ c₂ ∨ c₁ = c₂ ∨ patFuncLt c₂ c₁ := by
  classical
  by_cases heq : c₁ = c₂
  · exact Or.inr (Or.inl heq)
  · let S : Finset (Fin n → Fin (2 ^ k)) :=
      Finset.univ.filter (fun q => c₁ q ≠ c₂ q)
    have hS : S.Nonempty := by
      by_contra hemp
      apply heq
      funext q
      by_contra hq
      exact hemp ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
    rcases exists_min_cubeTuple hS with ⟨q₀, hq₀S, hmin⟩
    have hq₀_ne : c₁ q₀ ≠ c₂ q₀ := (Finset.mem_filter.mp hq₀S).2
    have hprev : ∀ q', cubeTupleLt q' q₀ → c₁ q' = c₂ q' := by
      intro q' hq'
      by_contra hne
      exact hmin q' (Finset.mem_filter.mpr ⟨Finset.mem_univ q', hne⟩) hq'
    rcases trichotomous_of WellOrderingRel (c₁ q₀) (c₂ q₀) with hlt | heqc | hgt
    · exact Or.inl ⟨q₀, hprev, hlt⟩
    · exact False.elim (hq₀_ne heqc)
    · exact Or.inr (Or.inr ⟨q₀, fun q' hq' => (hprev q' hq').symm, hgt⟩)

private def patLt {n : ℕ} {A : Type v} (γ₁ γ₂ : Pattern n A) : Prop :=
  γ₁.1 < γ₂.1 ∨ ∃ h : γ₁.1 = γ₂.1, patFuncLt (h ▸ γ₁.2) γ₂.2

private lemma patLt_irrefl {n : ℕ} {A : Type v} (γ : Pattern n A) : ¬ patLt γ γ := by
  rcases γ with ⟨k, c⟩
  rintro (hlt | ⟨h, hlt⟩)
  · exact lt_irrefl k hlt
  · exact patFuncLt_irrefl c hlt

private lemma patLt_trans {n : ℕ} {A : Type v} {γ₁ γ₂ γ₃ : Pattern n A}
    (h1 : patLt γ₁ γ₂) (h2 : patLt γ₂ γ₃) : patLt γ₁ γ₃ := by
  rcases γ₁ with ⟨k₁, c₁⟩
  rcases γ₂ with ⟨k₂, c₂⟩
  rcases γ₃ with ⟨k₃, c₃⟩
  rcases h1 with hlt₁ | ⟨hk₁, hf₁⟩ <;> rcases h2 with hlt₂ | ⟨hk₂, hf₂⟩
  · exact Or.inl (lt_trans hlt₁ hlt₂)
  · dsimp only at hk₂
    subst hk₂
    exact Or.inl hlt₁
  · dsimp only at hk₁
    subst hk₁
    exact Or.inl hlt₂
  · dsimp only at hk₁ hk₂
    subst hk₁
    subst hk₂
    exact Or.inr ⟨rfl, patFuncLt_trans hf₁ hf₂⟩

private lemma patLt_trichotomous {n : ℕ} {A : Type v} (γ₁ γ₂ : Pattern n A) :
    patLt γ₁ γ₂ ∨ γ₁ = γ₂ ∨ patLt γ₂ γ₁ := by
  rcases γ₁ with ⟨k₁, c₁⟩
  rcases γ₂ with ⟨k₂, c₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases patFuncLt_trichotomous c₁ c₂ with hf | rfl | hf
    · exact Or.inl (Or.inr ⟨rfl, hf⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hf⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private lemma patLt_level_le {n : ℕ} {A : Type v} {γ₁ γ₂ : Pattern n A}
    (h : patLt γ₁ γ₂ ∨ γ₁ = γ₂) : γ₁.1 ≤ γ₂.1 := by
  rcases h with (hlt | ⟨heq, _⟩) | rfl
  · exact le_of_lt hlt
  · exact le_of_eq heq
  · exact le_rfl

private noncomputable def insertSorted {n : ℕ} {A : Type v}
    (γ : Pattern n A) : List (Pattern n A) → List (Pattern n A)
  | [] => [γ]
  | x :: xs =>
    let _ := Classical.propDecidable (patLt γ x)
    if patLt γ x then γ :: x :: xs else x :: insertSorted γ xs

private lemma mem_insertSorted {n : ℕ} {A : Type v}
    (γ y : Pattern n A) : ∀ L : List (Pattern n A),
      y ∈ insertSorted γ L ↔ y = γ ∨ y ∈ L
  | [] => by simp [insertSorted]
  | x :: xs => by
    simp only [insertSorted]
    split_ifs
    · simp
    · simp only [List.mem_cons, mem_insertSorted γ y xs]
      tauto

private lemma pairwise_insertSorted {n : ℕ} {A : Type v}
    (γ : Pattern n A) : ∀ {L : List (Pattern n A)},
      List.Pairwise patLt L → γ ∉ L → List.Pairwise patLt (insertSorted γ L)
  | [], _, _ => List.pairwise_singleton patLt γ
  | x :: xs, hp, hnot => by
    rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
    have hne : γ ≠ x := fun h => hnot (List.mem_cons.mpr (Or.inl h))
    have hnot_xs : γ ∉ xs := fun h => hnot (List.mem_cons.mpr (Or.inr h))
    simp only [insertSorted]
    split_ifs with hlt
    · refine List.Pairwise.cons ?_ hp
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hlt
      · exact patLt_trans hlt (hx y hys)
    · have hgt : patLt x γ := by
        rcases patLt_trichotomous γ x with h | h | h
        · exact False.elim (hlt h)
        · exact False.elim (hne h)
        · exact h
      refine List.Pairwise.cons ?_ (pairwise_insertSorted γ hxs hnot_xs)
      intro y hy
      rcases (mem_insertSorted γ y xs).mp hy with rfl | hys
      · exact hgt
      · exact hx y hys

private noncomputable def sortList {n : ℕ} {A : Type v} :
    List (Pattern n A) → List (Pattern n A)
  | [] => []
  | x :: xs =>
    let L := sortList xs
    let _ := Classical.propDecidable (x ∈ L)
    if x ∈ L then L else insertSorted x L

private lemma sortList_mem_and_pairwise {n : ℕ} {A : Type v} :
    ∀ L : List (Pattern n A),
      List.Pairwise patLt (sortList L) ∧ ∀ y, y ∈ sortList L ↔ y ∈ L
  | [] => ⟨List.Pairwise.nil, fun _ => Iff.rfl⟩
  | x :: xs => by
    rcases sortList_mem_and_pairwise xs with ⟨hp, hmem⟩
    simp only [sortList]
    split_ifs with hx
    · refine ⟨hp, fun y => ?_⟩
      simp only [List.mem_cons, hmem]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun hy => hy ▸ (hmem x).mp hx) id⟩
    · refine ⟨pairwise_insertSorted x hp hx, fun y => ?_⟩
      simp only [mem_insertSorted, hmem, List.mem_cons]

private noncomputable def sortFinset {n : ℕ} {A : Type v}
    (S : Finset (Pattern n A)) : List (Pattern n A) :=
  sortList (Classical.choose (Quot.exists_rep S.val))

private lemma sortFinset_pairwise {n : ℕ} {A : Type v} (S : Finset (Pattern n A)) :
    List.Pairwise patLt (sortFinset S) :=
  (sortList_mem_and_pairwise _).1

private lemma mem_sortFinset {n : ℕ} {A : Type v} (S : Finset (Pattern n A))
    (γ : Pattern n A) : γ ∈ sortFinset S ↔ γ ∈ S := by
  let L := Classical.choose (Quot.exists_rep S.val)
  have hL : Quot.mk _ L = S.val := Classical.choose_spec (Quot.exists_rep S.val)
  change γ ∈ sortList L ↔ γ ∈ S.val
  rw [(sortList_mem_and_pairwise L).2, ← hL]
  rfl

private lemma list_eq_of_pairwise_patLt {n : ℕ} {A : Type v} :
    ∀ {L₁ L₂ : List (Pattern n A)},
      List.Pairwise patLt L₁ → List.Pairwise patLt L₂ →
      (∀ γ, γ ∈ L₁ ↔ γ ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | x :: _, [], _, _, hm => False.elim (List.not_mem_nil ((hm x).mp List.mem_cons_self))
  | [], y :: _, _, _, hm => False.elim (List.not_mem_nil ((hm y).mpr List.mem_cons_self))
  | x :: xs, y :: ys, hp₁, hp₂, hm => by
    rcases List.pairwise_cons.mp hp₁ with ⟨hx, hxs⟩
    rcases List.pairwise_cons.mp hp₂ with ⟨hy, hys⟩
    have hxy : x = y := by
      have hx_in : x ∈ y :: ys := (hm x).mp List.mem_cons_self
      have hy_in : y ∈ x :: xs := (hm y).mpr List.mem_cons_self
      rcases List.mem_cons.mp hx_in with h | hxys
      · exact h
      · rcases List.mem_cons.mp hy_in with h | hyxs
        · exact h.symm
        · exact False.elim (patLt_irrefl x (patLt_trans (hx y hyxs) (hy x hxys)))
    subst hxy
    congr 1
    refine list_eq_of_pairwise_patLt hxs hys (fun γ => ?_)
    constructor <;> intro hγ
    · have h1 : γ ≠ x := fun h => patLt_irrefl x (h ▸ hx γ hγ)
      exact (List.mem_cons.mp ((hm γ).mp (List.mem_cons_of_mem x hγ))).resolve_left h1
    · have h1 : γ ≠ x := fun h => patLt_irrefl x (h ▸ hy γ hγ)
      exact (List.mem_cons.mp ((hm γ).mpr (List.mem_cons_of_mem x hγ))).resolve_left h1

private def clampVal (u v t : ℝ) : ℝ :=
  min v (max u t)

private noncomputable def clampLen (k : ℕ) (q : Fin (2 ^ k)) (u v : ℝ) : ℝ :=
  clampVal u v (((q.1 : ℝ) + 1) / (2 : ℝ) ^ k) -
    clampVal u v ((q.1 : ℝ) / (2 : ℝ) ^ k)

private lemma clampLen_nonneg (k : ℕ) (q : Fin (2 ^ k)) (u v : ℝ) :
    0 ≤ clampLen k q u v := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hle : ((q.1 : ℝ) / (2 : ℝ) ^ k) ≤ (((q.1 : ℝ) + 1) / (2 : ℝ) ^ k) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hp)
  exact sub_nonneg.mpr (min_le_min_left v (max_le_max_left u hle))

private lemma clampLen_zero_of_eq (k : ℕ) (q : Fin (2 ^ k)) (u : ℝ) :
    clampLen k q u u = 0 := by
  have h : ∀ t : ℝ, clampVal u u t = u := fun t => min_eq_left (le_max_left u t)
  simp only [clampLen, h, sub_self]

private lemma clampLen_telescope (k : ℕ) (u v : ℝ) (huv : u ≤ v) (hu : 0 ≤ u) :
    ∀ m : ℕ, m ≤ 2 ^ k →
      ∑ q ∈ Finset.univ.filter (fun q : Fin (2 ^ k) => q.1 < m), clampLen k q u v =
        clampVal u v ((m : ℝ) / (2 : ℝ) ^ k) - u
  | 0, _ => by
    have h0 : clampVal u v 0 = u := by
      unfold clampVal
      rw [max_eq_left hu, min_eq_right huv]
    simp [h0]
  | m + 1, hm => by
    have ih := clampLen_telescope k u v huv hu m (le_of_lt hm)
    let qm : Fin (2 ^ k) := ⟨m, hm⟩
    have hsplit : Finset.univ.filter (fun q : Fin (2 ^ k) => q.1 < m + 1) =
        insert qm (Finset.univ.filter (fun q : Fin (2 ^ k) => q.1 < m)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, qm]
      omega
    have hnot : qm ∉ Finset.univ.filter (fun q : Fin (2 ^ k) => q.1 < m) := by
      simp [qm]
    rw [hsplit, Finset.sum_insert hnot, ih]
    simp only [clampLen, qm, Nat.cast_add, Nat.cast_one]
    ring

private lemma clampLen_sum (k : ℕ) (u v : ℝ) (huv : u ≤ v) (hu : 0 ≤ u) (hv : v ≤ 1) :
    ∑ q : Fin (2 ^ k), clampLen k q u v = v - u := by
  have h := clampLen_telescope k u v huv hu (2 ^ k) le_rfl
  have hall : Finset.univ.filter (fun q : Fin (2 ^ k) => q.1 < 2 ^ k) = Finset.univ :=
    Finset.filter_true_of_mem (fun q _ => q.2)
  have h1 : ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (ne_of_gt (pow_pos (by norm_num) k))
  have hc1 : clampVal u v 1 = v := by
    unfold clampVal
    rw [max_eq_right (le_trans huv hv), min_eq_left hv]
  rw [hall, h1, hc1] at h
  exact h

private lemma clampLen_pos_bounds (k : ℕ) (q : Fin (2 ^ k)) (u v : ℝ)
    (hpos : 0 < clampLen k q u v) :
    u < v ∧
    ((q.1 : ℝ) / (2 : ℝ) ^ k) ≤ clampVal u v ((q.1 : ℝ) / (2 : ℝ) ^ k) ∧
    clampVal u v (((q.1 : ℝ) + 1) / (2 : ℝ) ^ k) ≤ (((q.1 : ℝ) + 1) / (2 : ℝ) ^ k) := by
  let a : ℝ := (q.1 : ℝ) / (2 : ℝ) ^ k
  let b : ℝ := ((q.1 : ℝ) + 1) / (2 : ℝ) ^ k
  change 0 < min v (max u b) - min v (max u a) at hpos
  have hlt : min v (max u a) < min v (max u b) := sub_pos.mp hpos
  have hav : a < v := by
    by_contra hge
    have h1 : min v (max u a) = v := min_eq_left (le_trans (not_lt.mp hge) (le_max_right u a))
    have h2 : min v (max u b) ≤ v := min_le_left v (max u b)
    linarith
  have hub : u < b := by
    by_contra hge
    have h1 : max u b = u := max_eq_left (not_lt.mp hge)
    have h2 : min v (max u b) ≤ min v (max u a) := by
      rw [h1]
      exact min_le_min_left v (le_max_left u a)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hge
    have hvu : v ≤ u := not_lt.mp hge
    have h1 : min v (max u a) = v := min_eq_left (le_trans hvu (le_max_left u a))
    have h2 : min v (max u b) = v := min_eq_left (le_trans hvu (le_max_left u b))
    linarith
  · exact le_min (le_of_lt hav) (le_max_right u a)
  · exact le_trans (min_le_right v (max u b)) (max_le (le_of_lt hub) le_rfl)

/-! ### Section 6: Global continuous cubical schedule and main theorem -/

private abbrev GridEntry (n : ℕ) (A : Type v) : Type v :=
  Σ γ : Pattern n A, Fin (2 ^ γ.1)

private def gridEntries {n : ℕ} {A : Type v} :
    List (Pattern n A) → List (GridEntry n A)
  | [] => []
  | γ :: rest => (List.finRange (2 ^ γ.1)).map (Sigma.mk γ) ++ gridEntries rest

private noncomputable def cumLt {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (γ : Pattern n A) (α : C(UnitCube n, X)) : ℝ :=
  let _ := fun γ' => Classical.propDecidable (patLt γ' γ)
  ∑ᶠ γ', if patLt γ' γ then partWeight f γ' α else 0

private lemma cumLt_eq_sum {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) {S : Finset (Pattern n A)} {α : C(UnitCube n, X)}
    (hS : ∀ γ' ∉ S, rawPat f γ' α = 0) (γ : Pattern n A) :
    cumLt f γ α = ∑ γ' ∈ S,
      @ite ℝ (patLt γ' γ) (Classical.propDecidable _) (partWeight f γ' α) 0 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro γ' hne
  rw [Finset.mem_coe]
  by_contra hnot
  apply hne
  have hz : partWeight f γ' α = 0 := by simp [partWeight, hS γ' hnot]
  change @ite ℝ (patLt γ' γ) (Classical.propDecidable _) (partWeight f γ' α) 0 = 0
  rw [hz, ite_self]

private lemma cumLt_bounds {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (γ : Pattern n A) (α : C(UnitCube n, X)) :
    0 ≤ cumLt f γ α ∧ cumLt f γ α + partWeight f γ α ≤ 1 := by
  classical
  rcases exists_local_patterns f hnn hlf hsum α with ⟨W, S, _, hαW, hS⟩
  have hS' : ∀ γ' ∉ insert γ S, rawPat f γ' α = 0 :=
    fun γ' hnot => hS α hαW γ' (fun h => hnot (Finset.mem_insert_of_mem h))
  have hcs : cumLt f γ α = ∑ γ' ∈ insert γ S,
      if patLt γ' γ then partWeight f γ' α else 0 := by
    rw [cumLt_eq_sum f hS' γ]
  rw [hcs]
  constructor
  · refine Finset.sum_nonneg (fun γ' _ => ?_)
    split_ifs
    · exact partWeight_nonneg f hnn hlf hsum γ' α
    · exact le_rfl
  · rw [← partWeight_sum_eq_one f hnn hlf hsum hS']
    have hmem : γ ∈ insert γ S := Finset.mem_insert_self γ S
    have hadd : (∑ γ' ∈ insert γ S, if patLt γ' γ then partWeight f γ' α else 0) +
        partWeight f γ α =
        ∑ γ' ∈ insert γ S,
          if patLt γ' γ ∨ γ' = γ then partWeight f γ' α else 0 := by
      rw [← Finset.add_sum_erase _ _ hmem,
        ← Finset.add_sum_erase _
          (fun γ' => if patLt γ' γ ∨ γ' = γ then partWeight f γ' α else 0) hmem]
      simp only [patLt_irrefl γ, ite_false, zero_add, or_true, ite_true]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun γ' hγ' => ?_)
      have hne : γ' ≠ γ := (Finset.mem_erase.mp hγ').1
      simp only [hne, or_false]
    rw [hadd]
    refine Finset.sum_le_sum (fun γ' _ => ?_)
    split_ifs
    · exact le_rfl
    · exact partWeight_nonneg f hnn hlf hsum γ' α

private lemma continuous_cumLt {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (γ : Pattern n A) :
    Continuous (cumLt f γ) := by
  rw [continuous_iff_continuousAt]
  intro α₀
  rcases exists_local_patterns f hnn hlf hsum α₀ with ⟨W, S, hWo, hαW, hS⟩
  let g : C(UnitCube n, X) → ℝ := fun α => ∑ γ' ∈ S,
    @ite ℝ (patLt γ' γ) (Classical.propDecidable _) (partWeight f γ' α) 0
  have hg : Continuous g :=
    continuous_finsetSum S (fun γ' _ => by
      by_cases h : patLt γ' γ
      · simpa only [if_pos h] using continuous_partWeight f hnn hlf hsum γ'
      · simpa only [if_neg h] using (continuous_const : Continuous (fun _ => (0 : ℝ))))
  have heq : cumLt f γ =ᶠ[nhds α₀] g := by
    refine Filter.mem_of_superset (hWo.mem_nhds hαW) ?_
    intro α hα
    exact cumLt_eq_sum f (hS α hα) γ
  exact hg.continuousAt.congr heq.symm

private noncomputable def entryLen {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (α : C(UnitCube n, X)) (p : GridEntry n A) : NonnegReal :=
  ⟨clampLen p.1.1 p.2 (cumLt f p.1 α) (cumLt f p.1 α + partWeight f p.1 α),
   clampLen_nonneg _ _ _ _⟩

private lemma continuous_entryLen {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (p : GridEntry n A) :
    Continuous (fun α : C(UnitCube n, X) => entryLen f α p) := by
  have hu : Continuous (cumLt f p.1) := continuous_cumLt f hnn hlf hsum p.1
  have hv : Continuous (fun α => cumLt f p.1 α + partWeight f p.1 α) :=
    hu.add (continuous_partWeight f hnn hlf hsum p.1)
  have hcl : ∀ c : ℝ, Continuous (fun α => clampVal (cumLt f p.1 α)
      (cumLt f p.1 α + partWeight f p.1 α) c) :=
    fun c => hv.min (hu.max continuous_const)
  exact Continuous.subtype_mk
    ((hcl (((p.2.1 : ℝ) + 1) / (2 : ℝ) ^ p.1.1)).sub
      (hcl ((p.2.1 : ℝ) / (2 : ℝ) ^ p.1.1))) _

private lemma exists_min_coord {n : ℕ} {A : Type v} (hn : 1 ≤ n)
    (e : Fin n → GridEntry n A) :
    ∃ d₀ : Fin n, ∀ d : Fin n, patLt (e d₀).1 (e d).1 ∨ (e d₀).1 = (e d).1 := by
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have haux : ∀ m : ℕ, m < n →
      ∃ d₀ : Fin n, d₀.1 ≤ m ∧
        ∀ d : Fin n, d.1 ≤ m → patLt (e d₀).1 (e d).1 ∨ (e d₀).1 = (e d).1 := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨⟨0, hm⟩, le_rfl, fun d hd => ?_⟩
      have hdeq : d = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hd)
      exact Or.inr (congrArg (fun j => (e j).1) hdeq.symm)
    | succ m ih =>
      intro hm
      rcases ih (Nat.lt_of_succ_lt hm) with ⟨d₀, hd₀, hmin⟩
      let dm : Fin n := ⟨m + 1, hm⟩
      rcases patLt_trichotomous (e dm).1 (e d₀).1 with hlt | heq | hgt
      · refine ⟨dm, le_rfl, fun d hd => ?_⟩
        rcases Nat.eq_or_lt_of_le hd with heqd | hltd
        · exact Or.inr (congrArg (fun j => (e j).1) (Fin.ext heqd).symm)
        · rcases hmin d (Nat.lt_succ_iff.mp hltd) with h1 | h1
          · exact Or.inl (patLt_trans hlt h1)
          · exact Or.inl (h1 ▸ hlt)
      · refine ⟨d₀, le_trans hd₀ (Nat.le_succ m), fun d hd => ?_⟩
        rcases Nat.eq_or_lt_of_le hd with heqd | hltd
        · have hdeq : d = dm := Fin.ext heqd
          exact Or.inr (hdeq ▸ heq.symm)
        · exact hmin d (Nat.lt_succ_iff.mp hltd)
      · refine ⟨d₀, le_trans hd₀ (Nat.le_succ m), fun d hd => ?_⟩
        rcases Nat.eq_or_lt_of_le hd with heqd | hltd
        · have hdeq : d = dm := Fin.ext heqd
          exact Or.inl (hdeq ▸ hgt)
        · exact hmin d (Nat.lt_succ_iff.mp hltd)
  rcases haux (n - 1) (Nat.sub_lt hpos Nat.one_pos) with ⟨d₀, _, hmin⟩
  exact ⟨d₀, fun d => hmin d (Nat.le_sub_one_of_lt d.2)⟩

private noncomputable def entryLabel {n : ℕ} {A : Type v} (hn : 1 ≤ n)
    (e : Fin n → GridEntry n A) : A :=
  let d₀ : Fin n := Classical.choose (exists_min_coord hn e)
  have hd₀ : ∀ d : Fin n, (e d₀).1.1 ≤ (e d).1.1 :=
    fun d => patLt_level_le (Classical.choose_spec (exists_min_coord hn e) d)
  (e d₀).1.2 (fun d => coarsenIdx (hd₀ d) (e d).2)

private noncomputable def scheduleFromEntries {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (hn : 1 ≤ n) (f : A → C(X, ℝ))
    (E : List (GridEntry n A)) (α : C(UnitCube n, X)) : CubeSchedule n A :=
  ⟨⟨fun _ => E.length, fun r => entryLabel hn (fun d => E.get (r d))⟩,
   fun _ i => entryLen f α (E.get i)⟩

private lemma continuous_scheduleFromEntries {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (hn : 1 ≤ n) (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (E : List (GridEntry n A)) :
    Continuous (scheduleFromEntries hn f E) := by
  let g : CubeGrid n A := ⟨fun _ => E.length, fun r => entryLabel hn (fun d => E.get (r d))⟩
  have hfib : Continuous
      (fun (α : C(UnitCube n, X)) (d : Fin n) (i : Fin (g.1 d)) =>
        entryLen f α (E.get i)) :=
    continuous_pi (fun _ => continuous_pi (fun i =>
      continuous_entryLen f hnn hlf hsum (E.get i)))
  exact (continuous_sigmaMk (σ := fun g' : CubeGrid n A =>
    (d : Fin n) → Fin (g'.1 d) → NonnegReal)).comp hfib

private noncomputable def filterPosEntries {β : Type v} (w : β → NonnegReal) :
    List β → List { p : β // (0 : ℝ) < (w p).1 }
  | [] => []
  | x :: xs =>
    let _ := Classical.propDecidable ((0 : ℝ) < (w x).1)
    if h : (0 : ℝ) < (w x).1 then ⟨x, h⟩ :: filterPosEntries w xs
    else filterPosEntries w xs

private lemma posIndices_map_get {β : Type v} (w : β → NonnegReal) :
    ∀ E : List β,
      (posIndices (fun i : Fin E.length => w (E.get i))).map
        (fun q => (⟨E.get q.1, q.2⟩ : { p : β // (0 : ℝ) < (w p).1 })) =
      filterPosEntries w E
  | [] => rfl
  | x :: xs => by
    have ih := posIndices_map_get w xs
    change (posIndices (m := xs.length + 1)
        (fun i : Fin (xs.length + 1) => w ((x :: xs).get i))).map
        (fun q => (⟨(x :: xs).get q.1, q.2⟩ : { p : β // (0 : ℝ) < (w p).1 })) =
      filterPosEntries w (x :: xs)
    dsimp only [posIndices, filterPosEntries]
    by_cases hx : (0 : ℝ) < (w x).1
    · have hx' : (0 : ℝ) < (w ((x :: xs).get (0 : Fin (xs.length + 1)))).1 := hx
      rw [dif_pos hx', dif_pos hx, List.map_cons, List.map_map]
      exact congrArg (List.cons ⟨x, hx⟩) ih
    · have hx' : ¬ (0 : ℝ) < (w ((x :: xs).get (0 : Fin (xs.length + 1)))).1 := hx
      rw [dif_neg hx', dif_neg hx, List.map_map]
      exact ih

private noncomputable def mkUniformReduced {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (hn : 1 ≤ n) (f : A → C(X, ℝ)) (α : C(UnitCube n, X))
    (m : ℕ) (getE : Fin m → GridEntry n A)
    (hpos : ∀ i : Fin m, (0 : ℝ) < (entryLen f α (getE i)).1) :
    ReducedCubeSchedule n A :=
  ⟨⟨⟨fun _ => m, fun r => entryLabel hn (fun d => getE (r d))⟩,
    fun _ i => entryLen f α (getE i)⟩,
   fun _ i => hpos i⟩

private lemma mkUniformReduced_congr {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (hn : 1 ≤ n) (f : A → C(X, ℝ)) (α : C(UnitCube n, X))
    {m₁ m₂ : ℕ} {g₁ : Fin m₁ → GridEntry n A} {g₂ : Fin m₂ → GridEntry n A}
    {hp₁ : ∀ i, (0 : ℝ) < (entryLen f α (g₁ i)).1}
    {hp₂ : ∀ i, (0 : ℝ) < (entryLen f α (g₂ i)).1}
    (hm : m₁ = m₂)
    (hg : ∀ (k : ℕ) (h₁ : k < m₁) (h₂ : k < m₂), g₁ ⟨k, h₁⟩ = g₂ ⟨k, h₂⟩) :
    mkUniformReduced hn f α m₁ g₁ hp₁ = mkUniformReduced hn f α m₂ g₂ hp₂ := by
  subst hm
  have hfun : g₁ = g₂ := funext (fun i => hg i.1 i.2 i.2)
  subst hfun
  rfl

private lemma reducedSchedule_eq_of_eq_list {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (hn : 1 ≤ n) (f : A → C(X, ℝ)) (α : C(UnitCube n, X))
    {E₁ E₂ : List (GridEntry n A)}
    (heq : filterPosEntries (entryLen f α) E₁ = filterPosEntries (entryLen f α) E₂) :
    reduceSchedule (scheduleFromEntries hn f E₁ α) =
      reduceSchedule (scheduleFromEntries hn f E₂ α) := by
  have canon : ∀ E : List (GridEntry n A),
      reduceSchedule (scheduleFromEntries hn f E α) =
        mkUniformReduced hn f α (filterPosEntries (entryLen f α) E).length
          (fun i => ((filterPosEntries (entryLen f α) E).get i).1)
          (fun i => ((filterPosEntries (entryLen f α) E).get i).2) := by
    intro E
    let P := filterPosEntries (entryLen f α) E
    let Q := posIndices (fun i : Fin E.length => entryLen f α (E.get i))
    have hm := posIndices_map_get (entryLen f α) E
    have hlen : Q.length = P.length := by
      have hl := congrArg List.length hm
      rw [List.length_map] at hl
      exact hl
    exact mkUniformReduced_congr (hp₁ := fun i => (Q.get i).2) hn f α hlen (by
    intro k hk₁ hk₂
    let Lmap := Q.map (fun q => (⟨E.get q.1, q.2⟩ : { p // (0 : ℝ) < (entryLen f α p).1 }))
    have hkL : k < Lmap.length := by
      rw [List.length_map]
      exact hk₁
    have hget : Lmap.get ⟨k, hkL⟩ = P.get ⟨k, hk₂⟩ := by
      exact List.get_of_eq hm ⟨k, hkL⟩
    have hval := congrArg Subtype.val hget
    simpa only [Lmap, List.get_eq_getElem, List.getElem_map] using hval)
  rw [canon E₁, canon E₂]
  exact mkUniformReduced_congr hn f α (congrArg List.length heq) (fun k hk₁ hk₂ =>
    congrArg Subtype.val (List.get_of_eq heq ⟨k, hk₁⟩))

private lemma filterPosEntries_append {β : Type v} (w : β → NonnegReal)
    (L₁ L₂ : List β) :
    filterPosEntries w (L₁ ++ L₂) = filterPosEntries w L₁ ++ filterPosEntries w L₂ := by
  induction L₁ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, filterPosEntries]
    split_ifs
    · simp only [List.cons_append, ih]
    · exact ih

private lemma filterPosEntries_eq_nil {β : Type v} (w : β → NonnegReal)
    (L : List β) (hz : ∀ x ∈ L, (w x).1 = 0) :
    filterPosEntries w L = [] := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : ¬ (0 : ℝ) < (w x).1 := by
      rw [hz x List.mem_cons_self]
      exact lt_irrefl 0
    simp only [filterPosEntries, dif_neg hx]
    exact ih (fun y hy => hz y (List.mem_cons_of_mem x hy))

private noncomputable def filterActivePat {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (f : A → C(X, ℝ)) (α : C(UnitCube n, X)) :
    List (Pattern n A) → List (Pattern n A)
  | [] => []
  | γ :: rest =>
    let _ := Classical.propDecidable ((0 : ℝ) < partWeight f γ α)
    if (0 : ℝ) < partWeight f γ α then γ :: filterActivePat f α rest
    else filterActivePat f α rest

private lemma mem_filterActivePat {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (α : C(UnitCube n, X)) (γ : Pattern n A) :
    ∀ L : List (Pattern n A),
      γ ∈ filterActivePat f α L ↔ γ ∈ L ∧ (0 : ℝ) < partWeight f γ α
  | [] => by simp [filterActivePat]
  | x :: xs => by
    simp only [filterActivePat]
    split_ifs with hx
    · simp only [List.mem_cons, mem_filterActivePat f α γ xs]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hx⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · simp only [List.mem_cons, mem_filterActivePat f α γ xs]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact False.elim (hx h2)
        · exact ⟨h1, h2⟩

private lemma pairwise_filterActivePat {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (α : C(UnitCube n, X)) :
    ∀ {L : List (Pattern n A)}, List.Pairwise patLt L →
      List.Pairwise patLt (filterActivePat f α L)
  | [], _ => List.Pairwise.nil
  | x :: xs, hp => by
    rcases List.pairwise_cons.mp hp with ⟨hx, hxs⟩
    simp only [filterActivePat]
    split_ifs
    · refine List.Pairwise.cons ?_ (pairwise_filterActivePat f α hxs)
      intro y hy
      exact hx y ((mem_filterActivePat f α y xs).mp hy).1
    · exact pairwise_filterActivePat f α hxs

private lemma filterPosEntries_gridEntries_eq {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α : C(UnitCube n, X)) :
    ∀ L : List (Pattern n A),
      filterPosEntries (entryLen f α) (gridEntries L) =
        filterPosEntries (entryLen f α) (gridEntries (filterActivePat f α L))
  | [] => rfl
  | γ :: rest => by
    have ih := filterPosEntries_gridEntries_eq f hnn hlf hsum α rest
    simp only [gridEntries, filterPosEntries_append, filterActivePat]
    split_ifs with hγ
    · simp only [gridEntries, filterPosEntries_append, ih]
    · have hpw : partWeight f γ α = 0 :=
        le_antisymm (not_lt.mp hγ) (partWeight_nonneg f hnn hlf hsum γ α)
      have hnil : filterPosEntries (entryLen f α)
          ((List.finRange (2 ^ γ.1)).map (Sigma.mk γ)) = [] := by
        refine filterPosEntries_eq_nil _ _ (fun p hp => ?_)
        rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
        change clampLen γ.1 q (cumLt f γ α) (cumLt f γ α + partWeight f γ α) = 0
        rw [hpw, add_zero]
        exact clampLen_zero_of_eq γ.1 q (cumLt f γ α)
      rw [hnil, List.nil_append, ih]

private lemma localSchedule_agree {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (hn : 1 ≤ n) (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α : C(UnitCube n, X))
    {S₁ S₂ : Finset (Pattern n A)}
    (hS₁ : ∀ γ ∉ S₁, rawPat f γ α = 0) (hS₂ : ∀ γ ∉ S₂, rawPat f γ α = 0) :
    reduceSchedule (scheduleFromEntries hn f (gridEntries (sortFinset S₁)) α) =
      reduceSchedule (scheduleFromEntries hn f (gridEntries (sortFinset S₂)) α) := by
  refine reducedSchedule_eq_of_eq_list hn f α ?_
  rw [filterPosEntries_gridEntries_eq f hnn hlf hsum α (sortFinset S₁),
    filterPosEntries_gridEntries_eq f hnn hlf hsum α (sortFinset S₂)]
  have hlist : filterActivePat f α (sortFinset S₁) =
      filterActivePat f α (sortFinset S₂) := by
    refine list_eq_of_pairwise_patLt
      (pairwise_filterActivePat f α (sortFinset_pairwise S₁))
      (pairwise_filterActivePat f α (sortFinset_pairwise S₂)) ?_
    intro γ
    simp only [mem_filterActivePat, mem_sortFinset]
    have hmem₁ : (0 : ℝ) < partWeight f γ α → γ ∈ S₁ := by
      intro hpos
      by_contra hnot
      simp only [partWeight, hS₁ γ hnot, zero_div, lt_irrefl] at hpos
    have hmem₂ : (0 : ℝ) < partWeight f γ α → γ ∈ S₂ := by
      intro hpos
      by_contra hnot
      simp only [partWeight, hS₂ γ hnot, zero_div, lt_irrefl] at hpos
    exact ⟨fun ⟨_, hp⟩ => ⟨hmem₂ hp, hp⟩, fun ⟨_, hp⟩ => ⟨hmem₁ hp, hp⟩⟩
  rw [hlist]

private lemma sum_fin_take_eq_list {β : Type v} (g : β → ℝ) (E : List β) :
    ∀ r : ℕ, r ≤ E.length →
      ∑ k ∈ Finset.univ.filter (fun k : Fin E.length => k.1 < r), g (E.get k) =
        ((E.take r).map g).sum
  | 0, _ => by simp
  | r + 1, hr => by
    let kr : Fin E.length := ⟨r, hr⟩
    have hsp : Finset.univ.filter (fun k : Fin E.length => k.1 < r + 1) =
        insert kr (Finset.univ.filter (fun k : Fin E.length => k.1 < r)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, kr]
      omega
    have hnot : kr ∉ Finset.univ.filter (fun k : Fin E.length => k.1 < r) := by
      simp [kr]
    rw [hsp, Finset.sum_insert hnot, sum_fin_take_eq_list g E r (le_of_lt hr),
      List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_comm]
    rfl

private lemma sum_fin_eq_list_map {β : Type v} (g : β → ℝ) (E : List β) :
    ∑ k : Fin E.length, g (E.get k) = (E.map g).sum := by
  have h := sum_fin_take_eq_list g E E.length le_rfl
  have hall : Finset.univ.filter (fun k : Fin E.length => k.1 < E.length) = Finset.univ :=
    Finset.filter_true_of_mem (fun k _ => k.2)
  rw [hall, List.take_length] at h
  exact h

private lemma finRange_take_map_sum {m : ℕ} (g : Fin m → ℝ) :
    ∀ r : ℕ, r ≤ m →
      (((List.finRange m).take r).map g).sum =
        ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.1 < r), g q
  | 0, _ => by simp
  | r + 1, hr => by
    have hlen : r < (List.finRange m).length := by rw [List.length_finRange]; exact hr
    let qr : Fin m := ⟨r, hr⟩
    have hsp : Finset.univ.filter (fun q : Fin m => q.1 < r + 1) =
        insert qr (Finset.univ.filter (fun q : Fin m => q.1 < r)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, qr]
      omega
    have hnot : qr ∉ Finset.univ.filter (fun q : Fin m => q.1 < r) := by
      simp [qr]
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      finRange_take_map_sum g r (le_of_lt hr), hsp, Finset.sum_insert hnot, add_comm]
    simp [qr]

private lemma finRange_map_sum {m : ℕ} (g : Fin m → ℝ) :
    ((List.finRange m).map g).sum = ∑ q : Fin m, g q := by
  have h := finRange_take_map_sum g m le_rfl
  have hall : Finset.univ.filter (fun q : Fin m => q.1 < m) = Finset.univ :=
    Finset.filter_true_of_mem (fun q _ => q.2)
  rw [List.take_of_length_le (by simp), hall] at h
  exact h

private lemma list_sum_entryLen {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α : C(UnitCube n, X)) :
    ∀ L : List (Pattern n A),
      ((gridEntries L).map (fun p => (entryLen f α p).1)).sum =
        (L.map (fun γ => partWeight f γ α)).sum
  | [] => rfl
  | γ :: rest => by
    have ih := list_sum_entryLen f hnn hlf hsum α rest
    simp only [gridEntries, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    congr 1
    simp only [List.map_map, Function.comp_def, entryLen]
    rw [finRange_map_sum]
    have hb := cumLt_bounds f hnn hlf hsum γ α
    have hpw := partWeight_nonneg f hnn hlf hsum γ α
    rw [clampLen_sum γ.1 _ _ (by linarith) hb.1 hb.2]
    ring

private noncomputable def sumLtInList {n : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Type v} (f : A → C(X, ℝ)) (α : C(UnitCube n, X)) (γ : Pattern n A) :
    List (Pattern n A) → ℝ
  | [] => 0
  | x :: xs =>
    (@ite ℝ (patLt x γ) (Classical.propDecidable _) (partWeight f x α) 0) +
      sumLtInList f α γ xs

private lemma list_prefix_entryLen {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α : C(UnitCube n, X)) :
    ∀ (L : List (Pattern n A)), List.Pairwise patLt L →
      ∀ (acc : ℝ), (∀ γ ∈ L, cumLt f γ α = acc + sumLtInList f α γ L) →
      ∀ (i : Fin (gridEntries L).length),
        (((gridEntries L).take i.1).map (fun p => (entryLen f α p).1)).sum =
          clampVal (cumLt f ((gridEntries L).get i).1 α)
            (cumLt f ((gridEntries L).get i).1 α +
              partWeight f ((gridEntries L).get i).1 α)
            (((((gridEntries L).get i).2.1 : ℝ)) /
              (2 : ℝ) ^ ((gridEntries L).get i).1.1) - acc
  | [], _, _, _, i => Fin.elim0 i
  | γ :: rest, hp, acc, hacc, i => by
    rcases List.pairwise_cons.mp hp with ⟨hγ_lt, hrest⟩
    let B : List (GridEntry n A) := (List.finRange (2 ^ γ.1)).map (Sigma.mk γ)
    have hB_len : B.length = 2 ^ γ.1 := by simp [B]
    have hrest_zero : sumLtInList f α γ rest = 0 := by
      have haux : ∀ M : List (Pattern n A), (∀ y ∈ M, patLt γ y) →
          sumLtInList f α γ M = 0 := by
        intro M
        induction M with
        | nil => intro _; rfl
        | cons y ys ihM =>
          intro hM
          have hny : ¬ patLt y γ :=
            fun hy => patLt_irrefl γ (patLt_trans (hM y List.mem_cons_self) hy)
          rw [sumLtInList, if_neg hny, zero_add]
          exact ihM (fun z hz => hM z (List.mem_cons_of_mem y hz))
      exact haux rest hγ_lt
    have hcum_γ : cumLt f γ α = acc := by
      have h0 := hacc γ List.mem_cons_self
      rw [sumLtInList, if_neg (patLt_irrefl γ), zero_add, hrest_zero, add_zero] at h0
      exact h0
    have hb_γ := cumLt_bounds f hnn hlf hsum γ α
    have hpw_γ := partWeight_nonneg f hnn hlf hsum γ α
    have hB_sum : (B.map (fun p => (entryLen f α p).1)).sum = partWeight f γ α := by
      simp only [B, List.map_map, Function.comp_def, entryLen]
      rw [finRange_map_sum, clampLen_sum γ.1 _ _ (by linarith) hb_γ.1 hb_γ.2]
      ring
    by_cases hi : i.1 < B.length
    · have hlt2 : i.1 < 2 ^ γ.1 := hB_len ▸ hi
      have hget : (gridEntries (γ :: rest)).get i = ⟨γ, ⟨i.1, hlt2⟩⟩ := by
        change (B ++ gridEntries rest)[i.1] = ⟨γ, ⟨i.1, hlt2⟩⟩
        rw [List.getElem_append_left hi]
        simp only [B, List.getElem_map, List.getElem_finRange]
        rfl
      have htake_eq : ((gridEntries (γ :: rest)).take i.1) = B.take i.1 :=
        List.take_append_of_le_length (le_of_lt hi)
      rw [htake_eq, hget]
      simp only [B, ← List.map_take, List.map_map, Function.comp_def, entryLen]
      rw [finRange_take_map_sum _ i.1 (le_of_lt hlt2),
        clampLen_telescope γ.1 _ _ (by linarith) hb_γ.1 i.1 (le_of_lt hlt2), hcum_γ]
    · have hge : B.length ≤ i.1 := Nat.le_of_not_lt hi
      have hj_lt : i.1 - B.length < (gridEntries rest).length := by
        have htot : i.1 < B.length + (gridEntries rest).length := by
          simpa only [gridEntries, List.length_append] using i.2
        omega
      let j : Fin (gridEntries rest).length := ⟨i.1 - B.length, hj_lt⟩
      have hget : (gridEntries (γ :: rest)).get i = (gridEntries rest).get j := by
        change (B ++ gridEntries rest)[i.1] = (gridEntries rest)[i.1 - B.length]
        exact List.getElem_append_right hge
      have hacc' : ∀ δ ∈ rest, cumLt f δ α =
          (acc + partWeight f γ α) + sumLtInList f α δ rest := by
        intro δ hδ
        have h0 := hacc δ (List.mem_cons_of_mem γ hδ)
        simp only [sumLtInList, if_pos (hγ_lt δ hδ)] at h0
        linarith
      have ih := list_prefix_entryLen f hnn hlf hsum α rest hrest
        (acc + partWeight f γ α) hacc' j
      have htake_eq : (gridEntries (γ :: rest)).take i.1 =
          B ++ (gridEntries rest).take j.1 := by
        change (B ++ gridEntries rest).take i.1 = B ++ (gridEntries rest).take (i.1 - B.length)
        rw [List.take_append, List.take_of_length_le hge]
      rw [htake_eq, List.map_append, List.sum_append, hB_sum, ih, hget]
      ring

private lemma localSchedule_fits {n : ℕ} {X : Type u} [TopologicalSpace X] {A : Type v}
    {U : A → Set X} (hn : 1 ≤ n) (f : A → C(X, ℝ)) (hnn : ∀ a x, 0 ≤ f a x)
    (hlf : LocallyFinite (fun a => Function.support (f a)))
    (hsub : ∀ a x, f a x ≠ 0 → x ∈ U a)
    (hsum : ∀ x, ∑ᶠ a, f a x = 1) (α : C(UnitCube n, X))
    {S : Finset (Pattern n A)} (hS : ∀ γ ∉ S, rawPat f γ α = 0) :
    CubeFitsSchedule U α
      (reduceSchedule (scheduleFromEntries hn f (gridEntries (sortFinset S)) α)).1 := by
  classical
  let L : List (Pattern n A) := sortFinset S
  let E : List (GridEntry n A) := gridEntries L
  let s : CubeSchedule n A := scheduleFromEntries hn f E α
  have hL_pw : List.Pairwise patLt L := sortFinset_pairwise S
  have hL_nodup : L.Nodup := by
    rw [List.Nodup]
    exact List.Pairwise.imp (fun {a b} (h : patLt a b) (hEq : a = b) =>
      patLt_irrefl a (hEq ▸ h)) hL_pw
  have hto : L.toFinset = S := by
    ext γ
    simp only [List.mem_toFinset, L, mem_sortFinset]
  have hunit : IsUnitSchedule (reduceSchedule s).1 := by
    intro d
    rw [reduceSchedule_sideLength]
    change ∑ i : Fin E.length, (entryLen f α (E.get i)).1 = 1
    rw [sum_fin_eq_list_map (fun p => (entryLen f α p).1) E, list_sum_entryLen f hnn hlf hsum α L,
      ← List.sum_toFinset _ hL_nodup, hto]
    exact partWeight_sum_eq_one f hnn hlf hsum hS
  refine ⟨hunit, ?_⟩
  intro r
  rw [reduceSchedule_cellBox]
  let idx : Fin n → Fin E.length := fun d => ((posIndices (s.2 d)).get (r d)).1
  have hpos : ∀ d : Fin n, (0 : ℝ) < (entryLen f α (E.get (idx d))).1 :=
    fun d => ((posIndices (s.2 d)).get (r d)).2
  have hsumLt_eq : ∀ (γ : Pattern n A) (M : List (Pattern n A)),
      sumLtInList f α γ M =
        (M.map (fun γ' => @ite ℝ (patLt γ' γ) (Classical.propDecidable _)
          (partWeight f γ' α) 0)).sum := by
    intro γ M
    induction M with
    | nil => rfl
    | cons x xs ih => simp only [sumLtInList, List.map_cons, List.sum_cons, ih]
  have hacc : ∀ γ ∈ L, cumLt f γ α = 0 + sumLtInList f α γ L := by
    intro γ _
    rw [zero_add, hsumLt_eq γ L, ← List.sum_toFinset _ hL_nodup, hto,
      cumLt_eq_sum f hS γ]
  have hbox_d : ∀ d : Fin n,
      (0 : ℝ) < partWeight f (E.get (idx d)).1 α ∧
      (((E.get (idx d)).2.1 : ℝ) / (2 : ℝ) ^ (E.get (idx d)).1.1) ≤ cellLower s d (idx d) ∧
      cellUpper s d (idx d) ≤
        ((((E.get (idx d)).2.1 : ℝ) + 1) / (2 : ℝ) ^ (E.get (idx d)).1.1) := by
    intro d
    let p := E.get (idx d)
    have hlow : cellLower s d (idx d) =
        clampVal (cumLt f p.1 α) (cumLt f p.1 α + partWeight f p.1 α)
          ((p.2.1 : ℝ) / (2 : ℝ) ^ p.1.1) := by
      change ∑ k ∈ Finset.univ.filter (fun k : Fin E.length => k.1 < (idx d).1),
        (entryLen f α (E.get k)).1 = _
      rw [sum_fin_take_eq_list (fun q => (entryLen f α q).1) E (idx d).1 (le_of_lt (idx d).2)]
      have hpr := list_prefix_entryLen f hnn hlf hsum α L hL_pw 0 hacc (idx d)
      simpa only [sub_zero] using hpr
    have hup : cellUpper s d (idx d) =
        clampVal (cumLt f p.1 α) (cumLt f p.1 α + partWeight f p.1 α)
          (((p.2.1 : ℝ) + 1) / (2 : ℝ) ^ p.1.1) := by
      change cellLower s d (idx d) +
        clampLen p.1.1 p.2 (cumLt f p.1 α) (cumLt f p.1 α + partWeight f p.1 α) = _
      rw [hlow, clampLen]
      ring
    have hpb := clampLen_pos_bounds p.1.1 p.2
      (cumLt f p.1 α) (cumLt f p.1 α + partWeight f p.1 α) (hpos d)
    refine ⟨by linarith [hpb.1], ?_, ?_⟩
    · rw [hlow]; exact hpb.2.1
    · rw [hup]; exact hpb.2.2
  let e : Fin n → GridEntry n A := fun d => E.get (idx d)
  let d₀ : Fin n := Classical.choose (exists_min_coord hn e)
  have hd₀ : ∀ d : Fin n, (e d₀).1.1 ≤ (e d).1.1 :=
    fun d => patLt_level_le (Classical.choose_spec (exists_min_coord hn e) d)
  let q₀ : Fin n → Fin (2 ^ (e d₀).1.1) := fun d => coarsenIdx (hd₀ d) (e d).2
  have hlbl : cellLabel (reduceSchedule s).1 r = (e d₀).1.2 q₀ := rfl
  rw [hlbl]
  have hbox_sub : cellBox s idx ⊆ dyadicBox n (e d₀).1.1 q₀ := by
    intro x hx d
    have hbd := hbox_d d
    have hcb := dyadic_coarsen_bounds (hd₀ d) (e d).2
    exact ⟨le_trans hcb.1 (le_trans hbd.2.1 (hx d).1),
      le_trans (hx d).2 (le_trans hbd.2.2 hcb.2)⟩
  exact Set.Subset.trans (Set.image_mono hbox_sub)
    (partWeight_pos_subset f hnn hlf hsub hsum (e d₀).1 α (hbox_d d₀).1 q₀)

end Mo325716Proof

theorem OMA.solution : type_of% @OMA.S_mo_325716.main := by
  intro n hn X _ A U ⟨f, hnn, hlf, hsub, hsum⟩
  refine ⟨Mo325716Proof.reducedCubeSchedule_t2 n A, ?_⟩
  let locData := fun α : C(OMA.S_mo_325716.UnitCube n, X) =>
    Mo325716Proof.exists_local_patterns f hnn hlf hsum α
  let Sα : C(OMA.S_mo_325716.UnitCube n, X) → Finset (Mo325716Proof.Pattern n A) :=
    fun α => Classical.choose (Classical.choose_spec (locData α))
  have hSα : ∀ α, ∀ γ ∉ Sα α, Mo325716Proof.rawPat f γ α = 0 := by
    intro α
    have h := Classical.choose_spec (Classical.choose_spec (locData α))
    exact h.2.2 α h.2.1
  let schedule : C(OMA.S_mo_325716.UnitCube n, X) →
      OMA.S_mo_325716.ReducedCubeSchedule n A :=
    fun α => OMA.S_mo_325716.reduceSchedule
      (Mo325716Proof.scheduleFromEntries hn f
        (Mo325716Proof.gridEntries (Mo325716Proof.sortFinset (Sα α))) α)
  refine ⟨schedule, ?_, ?_⟩
  · let _ : TopologicalSpace (OMA.S_mo_325716.ReducedCubeSchedule n A) :=
      OMA.S_mo_325716.reducedCubeScheduleTopology n A
    have hred : Continuous (OMA.S_mo_325716.reduceSchedule (n := n) (A := A)) :=
      continuous_coinduced_rng
    rw [continuous_iff_continuousAt]
    intro α₀
    rcases Mo325716Proof.exists_local_patterns f hnn hlf hsum α₀ with
      ⟨W, S₀, hWo, hαW, hS₀⟩
    let locMap : C(OMA.S_mo_325716.UnitCube n, X) →
        OMA.S_mo_325716.ReducedCubeSchedule n A :=
      fun α => OMA.S_mo_325716.reduceSchedule
        (Mo325716Proof.scheduleFromEntries hn f
          (Mo325716Proof.gridEntries (Mo325716Proof.sortFinset S₀)) α)
    have hloc : Continuous locMap :=
      hred.comp (Mo325716Proof.continuous_scheduleFromEntries hn f hnn hlf hsum
        (Mo325716Proof.gridEntries (Mo325716Proof.sortFinset S₀)))
    have heq : schedule =ᶠ[nhds α₀] locMap := by
      refine Filter.mem_of_superset (hWo.mem_nhds hαW) ?_
      intro α hα
      exact Mo325716Proof.localSchedule_agree hn f hnn hlf hsum α (hSα α) (hS₀ α hα)
    exact hloc.continuousAt.congr heq.symm
  · intro α
    have hfits : OMA.S_mo_325716.CubeFitsSchedule U α (schedule α).1 :=
      Mo325716Proof.localSchedule_fits hn f hnn hlf hsub hsum α (hSα α)
    exact ⟨Mo325716Proof.isCubeDecomposition_of_isUnit (schedule α) hfits.1, hfits⟩
