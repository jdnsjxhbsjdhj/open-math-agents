import OMAStatements.S_mo_372426
namespace MO372426
open MeasureTheory Set Filter
open scoped Pointwise Topology ContDiff
structure Box where
  lo : Fin 3 → ℝ
  hi : Fin 3 → ℝ
  le : ∀ i, lo i ≤ hi i
def Box.toSet (B : Box) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun i => Set.Icc (B.lo i) (B.hi i)
noncomputable def Box.vol (B : Box) : ℝ :=
  ∏ i : Fin 3, (B.hi i - B.lo i)
lemma Box.vol_nonneg (B : Box) : 0 ≤ B.vol :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr (B.le i)
lemma Box.vol_pos_iff (B : Box) : 0 < B.vol ↔ ∀ i : Fin 3, B.lo i < B.hi i := by
  unfold Box.vol
  constructor
  · intro h i
    by_contra hle
    push Not at hle
    have heq : B.hi i - B.lo i = 0 := le_antisymm (sub_nonpos.mpr hle) (sub_nonneg.mpr (B.le i))
    have : ∏ j : Fin 3, (B.hi j - B.lo j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) heq
    linarith
  · intro h
    exact Finset.prod_pos fun i _ => sub_pos.mpr (h i)
lemma Box.toSet_isCompact (B : Box) : IsCompact B.toSet :=
  isCompact_univ_pi fun _ => isCompact_Icc
lemma Box.volume_toSet (B : Box) :
    volume B.toSet = ENNReal.ofReal B.vol := by
  unfold Box.toSet Box.vol
  rw [MeasureTheory.volume_pi_pi]
  simp_rw [Real.volume_Icc]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (B.le i))]
def Box.add (A B : Box) : Box where
  lo := fun i => A.lo i + B.lo i
  hi := fun i => A.hi i + B.hi i
  le := fun i => add_le_add (A.le i) (B.le i)
lemma Box.add_toSet_subset (A B : Box) :
    A.toSet + B.toSet ⊆ (A.add B).toSet := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ i _
  have hai := ha i (mem_univ i)
  have hbi := hb i (mem_univ i)
  exact ⟨add_le_add hai.1 hbi.1, add_le_add hai.2 hbi.2⟩
lemma Box.add_toSet_eq (A B : Box) :
    A.toSet + B.toSet = (A.add B).toSet := by
  refine subset_antisymm (A.add_toSet_subset B) ?_
  intro x hx
  have hex : ∀ i : Fin 3, ∃ a b : ℝ,
      a ∈ Icc (A.lo i) (A.hi i) ∧ b ∈ Icc (B.lo i) (B.hi i) ∧ a + b = x i := by
    intro i
    have hxi := hx i (mem_univ i)
    dsimp [Box.add] at hxi
    by_cases h : x i - B.lo i ≤ A.hi i
    · refine ⟨x i - B.lo i, B.lo i, ⟨by linarith [hxi.1], h⟩, ⟨le_rfl, B.le i⟩, by ring⟩
    · refine ⟨A.hi i, x i - A.hi i, ⟨A.le i, le_rfl⟩, ⟨by linarith, by linarith [hxi.2]⟩, by ring⟩
  choose a b ha hb hab using hex
  exact ⟨a, fun i _ => ha i, b, fun i _ => hb i, funext hab⟩
def Box.DisjInt (A B : Box) : Prop :=
  ∃ i : Fin 3, A.hi i ≤ B.lo i ∨ B.hi i ≤ A.lo i
lemma Box.volume_inter_of_disjInt {A B : Box} (h : A.DisjInt B) :
    volume (A.toSet ∩ B.toSet) = 0 := by
  obtain ⟨i, hi⟩ := h
  have hsub : A.toSet ∩ B.toSet ⊆
      {x : Fin 3 → ℝ | x i = if A.hi i ≤ B.lo i then A.hi i else B.hi i} := by
    rintro x ⟨hA, hB⟩
    have hAi := hA i (mem_univ i)
    have hBi := hB i (mem_univ i)
    split_ifs with hle
    · exact le_antisymm hAi.2 (hle.trans hBi.1)
    · have hle' : B.hi i ≤ A.lo i := hi.resolve_left hle
      exact le_antisymm hBi.2 (hle'.trans hAi.1)
  refine measure_mono_null hsub ?_
  have heq : {x : Fin 3 → ℝ | x i = if A.hi i ≤ B.lo i then A.hi i else B.hi i} =
      Set.pi Set.univ (fun j => if j = i then
        {if A.hi i ≤ B.lo i then A.hi i else B.hi i} else Set.univ) := by
    ext x
    simp [Set.mem_pi]
  rw [heq, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp
def BoxUnion (L : List Box) : Set (Fin 3 → ℝ) :=
  ⋃ B ∈ L, B.toSet
noncomputable def BoxListVol (L : List Box) : ℝ :=
  (L.map Box.vol).sum
def BoxListDisj (L : List Box) : Prop :=
  L.Pairwise Box.DisjInt
lemma BoxListVol_nonneg (L : List Box) : 0 ≤ BoxListVol L :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨B, _, rfl⟩ := List.mem_map.mp hx
    exact B.vol_nonneg
lemma BoxUnion_isCompact (L : List Box) : IsCompact (BoxUnion L) := by
  induction L with
  | nil => simp [BoxUnion]
  | cons B L ih =>
    have : BoxUnion (B :: L) = B.toSet ∪ BoxUnion L := by simp [BoxUnion]
    rw [this]
    exact B.toSet_isCompact.union ih
lemma BoxUnion_measurableSet (L : List Box) : MeasurableSet (BoxUnion L) :=
  (BoxUnion_isCompact L).measurableSet
lemma BoxUnion_volume {L : List Box} (hL : BoxListDisj L) :
    volume (BoxUnion L) = ENNReal.ofReal (BoxListVol L) := by
  induction L with
  | nil => simp [BoxUnion, BoxListVol]
  | cons B L ih =>
    obtain ⟨hB, htail⟩ := List.pairwise_cons.mp hL
    have hunion : BoxUnion (B :: L) = B.toSet ∪ BoxUnion L := by simp [BoxUnion]
    have hinter : volume (B.toSet ∩ BoxUnion L) = 0 := by
      have : B.toSet ∩ BoxUnion L = ⋃ C ∈ L, (B.toSet ∩ C.toSet) := by
        ext x; simp [BoxUnion]
      rw [this]
      exact (measure_biUnion_null_iff (by classical exact L.toFinset.countable_toSet.mono (fun x hx => Finset.mem_coe.mpr (List.mem_toFinset.mpr hx)))).mpr fun C hC =>
        Box.volume_inter_of_disjInt (hB C hC)
    have hadd : volume (B.toSet ∪ BoxUnion L) = volume B.toSet + volume (BoxUnion L) := by
      have h1 := measure_union_add_inter (μ := volume) B.toSet (BoxUnion_measurableSet L)
      rw [hinter, add_zero] at h1
      exact h1
    rw [hunion, hadd, B.volume_toSet, ih htail,
      ← ENNReal.ofReal_add B.vol_nonneg (BoxListVol_nonneg L)]
    simp [BoxListVol]
noncomputable def Box.cutLeft (B : Box) (i : Fin 3) (t : ℝ) : Option Box :=
  if h : B.lo i < t then
    some ⟨B.lo, Function.update B.hi i (min (B.hi i) t), fun j => by
      by_cases hj : j = i
      · subst hj; simpa using le_min (B.le j) h.le
      · simp [hj, B.le j]⟩
  else none
noncomputable def Box.cutRight (B : Box) (i : Fin 3) (t : ℝ) : Option Box :=
  if h : t < B.hi i then
    some ⟨Function.update B.lo i (max (B.lo i) t), B.hi, fun j => by
      by_cases hj : j = i
      · subst hj; simpa using max_le (B.le j) h.le
      · simp [hj, B.le j]⟩
  else none
noncomputable def cutListLeft (L : List Box) (i : Fin 3) (t : ℝ) : List Box :=
  L.filterMap fun B => B.cutLeft i t
noncomputable def cutListRight (L : List Box) (i : Fin 3) (t : ℝ) : List Box :=
  L.filterMap fun B => B.cutRight i t
lemma Box.cutLeft_subset {B B' : Box} {i : Fin 3} {t : ℝ} (h : B.cutLeft i t = some B') :
    B'.toSet ⊆ B.toSet ∩ {x | x i ≤ t} := by
  unfold Box.cutLeft at h
  split_ifs at h with hlt
  injection h with h'
  subst h'
  intro x hx
  refine ⟨fun j _ => ?_, ?_⟩
  · have hxj := hx j (mem_univ j)
    by_cases hj : j = i
    · subst hj; simp only [mem_Icc, Function.update_self] at hxj ⊢
      exact ⟨hxj.1, hxj.2.trans (min_le_left _ _)⟩
    · simp only [mem_Icc, Function.update_of_ne hj] at hxj ⊢; exact hxj
  · have hxi := hx i (mem_univ i)
    simp only [mem_Icc, Function.update_self] at hxi
    exact hxi.2.trans (min_le_right _ _)
lemma Box.cutRight_subset {B B' : Box} {i : Fin 3} {t : ℝ} (h : B.cutRight i t = some B') :
    B'.toSet ⊆ B.toSet ∩ {x | t ≤ x i} := by
  unfold Box.cutRight at h
  split_ifs at h with hlt
  injection h with h'
  subst h'
  intro x hx
  refine ⟨fun j _ => ?_, ?_⟩
  · have hxj := hx j (mem_univ j)
    by_cases hj : j = i
    · subst hj; simp only [mem_Icc, Function.update_self] at hxj ⊢
      exact ⟨(le_max_left _ _).trans hxj.1, hxj.2⟩
    · simp only [mem_Icc, Function.update_of_ne hj] at hxj ⊢; exact hxj
  · have hxi := hx i (mem_univ i)
    simp only [mem_Icc, Function.update_self] at hxi
    exact (le_max_right _ _).trans hxi.1
lemma Box.cutLeft_vol_add_cutRight_vol (B : Box) (i : Fin 3) (t : ℝ) :
    ((B.cutLeft i t).map Box.vol).getD 0 + ((B.cutRight i t).map Box.vol).getD 0 = B.vol := by
  have hprod : ∀ (l h : ℝ),
      (∏ j : Fin 3, (Function.update B.hi i h j - Function.update B.lo i l j)) =
        (h - l) * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
    intro l h
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hne]
  have hB : B.vol = (B.hi i - B.lo i) * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
    unfold Box.vol
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  unfold Box.cutLeft Box.cutRight
  by_cases h1 : B.lo i < t <;> by_cases h2 : t < B.hi i
  · simp only [h1, h2, ↓reduceDIte, Option.map_some, Option.getD_some]
    dsimp [Box.vol]
    have hl : (∏ j : Fin 3, (Function.update B.hi i (min (B.hi i) t) j - B.lo j)) =
        (t - B.lo i) * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
      have := hprod (B.lo i) t
      simp only [Function.update_eq_self] at this
      rw [min_eq_right h2.le]; exact this
    have hr : (∏ j : Fin 3, (B.hi j - Function.update B.lo i (max (B.lo i) t) j)) =
        (B.hi i - t) * ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
      have := hprod t (B.hi i)
      simp only [Function.update_eq_self] at this
      rw [max_eq_right h1.le]; exact this
    rw [hl, hr]; change _ = B.vol; rw [hB]; ring
  · push Not at h2
    simp only [h1, not_lt.mpr h2, ↓reduceDIte, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, add_zero]
    dsimp [Box.vol]; simp [min_eq_left h2]
  · push Not at h1
    simp only [not_lt.mpr h1, h2, ↓reduceDIte, Option.map_none, Option.getD_none,
      Option.map_some, Option.getD_some, zero_add]
    dsimp [Box.vol]; simp [max_eq_left h1]
  · push Not at h1 h2
    have heq : B.hi i = B.lo i := le_antisymm (h2.trans h1) (B.le i)
    simp only [not_lt.mpr h1, not_lt.mpr h2, ↓reduceDIte, Option.map_none, Option.getD_none,
      add_zero]
    rw [hB, heq]; ring
lemma Box.cutLeft_vol_continuous (B : Box) (i : Fin 3) :
    Continuous (fun t : ℝ => ((B.cutLeft i t).map Box.vol).getD 0) := by
  have heq : (fun t : ℝ => ((B.cutLeft i t).map Box.vol).getD 0) =
      fun t => (min (B.hi i) t - max (B.lo i) (min (B.hi i) t)) * 0 +
        max 0 (min (B.hi i) t - B.lo i) *
          ∏ j ∈ Finset.univ.erase i, (B.hi j - B.lo j) := by
    funext t
    simp only [mul_zero, zero_add]
    unfold Box.cutLeft
    by_cases h : B.lo i < t
    · simp only [h, ↓reduceDIte, Option.map_some, Option.getD_some, Box.vol]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hnn : 0 ≤ min (B.hi i) t - B.lo i := sub_nonneg.mpr (le_min (B.le i) h.le)
      rw [max_eq_right hnn]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    · push Not at h
      simp only [not_lt.mpr h, ↓reduceDIte, Option.map_none, Option.getD_none]
      have hnp : min (B.hi i) t - B.lo i ≤ 0 := sub_nonpos.mpr ((min_le_right _ _).trans h)
      rw [max_eq_left hnp, zero_mul]
  rw [heq]
  fun_prop
lemma cutListLeft_vol_add_right (L : List Box) (i : Fin 3) (t : ℝ) :
    BoxListVol (cutListLeft L i t) + BoxListVol (cutListRight L i t) = BoxListVol L := by
  induction L with
  | nil => simp [cutListLeft, cutListRight, BoxListVol]
  | cons B L ih =>
    have hl : BoxListVol (cutListLeft (B :: L) i t) =
        ((B.cutLeft i t).map Box.vol).getD 0 + BoxListVol (cutListLeft L i t) := by
      unfold cutListLeft BoxListVol
      rw [List.filterMap_cons]
      cases B.cutLeft i t <;> simp
    have hr : BoxListVol (cutListRight (B :: L) i t) =
        ((B.cutRight i t).map Box.vol).getD 0 + BoxListVol (cutListRight L i t) := by
      unfold cutListRight BoxListVol
      rw [List.filterMap_cons]
      cases B.cutRight i t <;> simp
    rw [hl, hr]
    have hB := B.cutLeft_vol_add_cutRight_vol i t
    change _ = B.vol + BoxListVol L
    linarith
lemma cutListLeft_vol_continuous (L : List Box) (i : Fin 3) :
    Continuous (fun t : ℝ => BoxListVol (cutListLeft L i t)) := by
  induction L with
  | nil => simpa [cutListLeft, BoxListVol] using continuous_const
  | cons B L ih =>
    have heq : (fun t => BoxListVol (cutListLeft (B :: L) i t)) =
        fun t => ((B.cutLeft i t).map Box.vol).getD 0 + BoxListVol (cutListLeft L i t) := by
      funext t
      unfold cutListLeft BoxListVol
      rw [List.filterMap_cons]
      cases B.cutLeft i t <;> simp
    rw [heq]
    exact (B.cutLeft_vol_continuous i).add ih
lemma Box.DisjInt_cutLeft {A B A' B' : Box} {i : Fin 3} {t : ℝ}
    (h : A.DisjInt B) (hA : A.cutLeft i t = some A') (hB : B.cutLeft i t = some B') :
    A'.DisjInt B' := by
  obtain ⟨j, hj⟩ := h
  unfold Box.cutLeft at hA hB
  split_ifs at hA with hAt
  split_ifs at hB with hBt
  injection hA with hA'
  injection hB with hB'
  subst hA' hB'
  refine ⟨j, ?_⟩
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]
    rcases hj with hj | hj
    · exact Or.inl ((min_le_left _ _).trans hj)
    · exact Or.inr ((min_le_left _ _).trans hj)
  · simp only [Function.update_of_ne hji]; exact hj
lemma Box.DisjInt_cutRight {A B A' B' : Box} {i : Fin 3} {t : ℝ}
    (h : A.DisjInt B) (hA : A.cutRight i t = some A') (hB : B.cutRight i t = some B') :
    A'.DisjInt B' := by
  obtain ⟨j, hj⟩ := h
  unfold Box.cutRight at hA hB
  split_ifs at hA with hAt
  split_ifs at hB with hBt
  injection hA with hA'
  injection hB with hB'
  subst hA' hB'
  refine ⟨j, ?_⟩
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]
    rcases hj with hj | hj
    · exact Or.inl (hj.trans (le_max_left _ _))
    · exact Or.inr (hj.trans (le_max_left _ _))
  · simp only [Function.update_of_ne hji]; exact hj
lemma cutListLeft_disj {L : List Box} {i : Fin 3} {t : ℝ} (hL : BoxListDisj L) :
    BoxListDisj (cutListLeft L i t) := by
  induction L with
  | nil => simp [cutListLeft, BoxListDisj]
  | cons B L ih =>
    obtain ⟨hB, htail⟩ := List.pairwise_cons.mp hL
    unfold cutListLeft
    rw [List.filterMap_cons]
    cases hcut : B.cutLeft i t with
    | none => exact ih htail
    | some B' =>
      refine List.pairwise_cons.mpr ⟨fun C' hC' => ?_, ih htail⟩
      obtain ⟨C, hC, hCcut⟩ := List.mem_filterMap.mp hC'
      exact Box.DisjInt_cutLeft (hB C hC) hcut hCcut
lemma cutListRight_disj {L : List Box} {i : Fin 3} {t : ℝ} (hL : BoxListDisj L) :
    BoxListDisj (cutListRight L i t) := by
  induction L with
  | nil => simp [cutListRight, BoxListDisj]
  | cons B L ih =>
    obtain ⟨hB, htail⟩ := List.pairwise_cons.mp hL
    unfold cutListRight
    rw [List.filterMap_cons]
    cases hcut : B.cutRight i t with
    | none => exact ih htail
    | some B' =>
      refine List.pairwise_cons.mpr ⟨fun C' hC' => ?_, ih htail⟩
      obtain ⟨C, hC, hCcut⟩ := List.mem_filterMap.mp hC'
      exact Box.DisjInt_cutRight (hB C hC) hcut hCcut
lemma cutListLeft_length_le (L : List Box) (i : Fin 3) (t : ℝ) :
    (cutListLeft L i t).length ≤ L.length := by
  unfold cutListLeft
  exact List.length_filterMap_le _ _
lemma cutListRight_length_le (L : List Box) (i : Fin 3) (t : ℝ) :
    (cutListRight L i t).length ≤ L.length := by
  unfold cutListRight
  exact List.length_filterMap_le _ _
lemma cutListLeft_subset (L : List Box) (i : Fin 3) (t : ℝ) :
    BoxUnion (cutListLeft L i t) ⊆ BoxUnion L ∩ {x | x i ≤ t} := by
  intro x hx
  simp only [BoxUnion, mem_iUnion] at hx ⊢
  obtain ⟨B', hB', hxB'⟩ := hx
  obtain ⟨B, hB, hcut⟩ := List.mem_filterMap.mp hB'
  have hsub := Box.cutLeft_subset hcut hxB'
  exact ⟨mem_iUnion.mpr ⟨B, mem_iUnion.mpr ⟨hB, hsub.1⟩⟩, hsub.2⟩
lemma cutListRight_subset (L : List Box) (i : Fin 3) (t : ℝ) :
    BoxUnion (cutListRight L i t) ⊆ BoxUnion L ∩ {x | t ≤ x i} := by
  intro x hx
  simp only [BoxUnion, mem_iUnion] at hx ⊢
  obtain ⟨B', hB', hxB'⟩ := hx
  obtain ⟨B, hB, hcut⟩ := List.mem_filterMap.mp hB'
  have hsub := Box.cutRight_subset hcut hxB'
  exact ⟨mem_iUnion.mpr ⟨B, mem_iUnion.mpr ⟨hB, hsub.1⟩⟩, hsub.2⟩
lemma brunn_minkowski_two_boxes (A B : Box) :
    (A.vol ^ (1 / 3 : ℝ) + B.vol ^ (1 / 3 : ℝ)) ^ 3 ≤ (A.add B).vol := by
  by_cases hA : A.vol = 0
  · rw [hA, Real.zero_rpow (by norm_num), zero_add, ← Real.rpow_natCast, ← Real.rpow_mul B.vol_nonneg]
    norm_num
    unfold Box.vol Box.add
    exact Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (B.le i))
      (fun i _ => by linarith [A.le i])
  by_cases hB : B.vol = 0
  · rw [hB, Real.zero_rpow (by norm_num), add_zero, ← Real.rpow_natCast, ← Real.rpow_mul A.vol_nonneg]
    norm_num
    unfold Box.vol Box.add
    exact Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (A.le i))
      (fun i _ => by linarith [B.le i])
  have hAp : ∀ i : Fin 3, 0 < A.hi i - A.lo i := fun i =>
    sub_pos.mpr ((A.vol_pos_iff.mp (lt_of_le_of_ne A.vol_nonneg (Ne.symm hA))) i)
  have hBp : ∀ i : Fin 3, 0 < B.hi i - B.lo i := fun i =>
    sub_pos.mpr ((B.vol_pos_iff.mp (lt_of_le_of_ne B.vol_nonneg (Ne.symm hB))) i)
  have hABp : ∀ i : Fin 3, 0 < (A.hi i + B.hi i) - (A.lo i + B.lo i) := fun i => by
    linarith [hAp i, hBp i]
  have hVAB : 0 < (A.add B).vol := Finset.prod_pos fun i _ => hABp i
  have hw : ∀ i : Fin 3, 0 ≤ (1 / 3 : ℝ) := fun _ => by norm_num
  have hsumw : ∑ _i : Fin 3, (1 / 3 : ℝ) = 1 := by norm_num
  have h1 : (A.vol / (A.add B).vol) ^ (1 / 3 : ℝ) ≤
      ∑ i : Fin 3, (1 / 3 : ℝ) * ((A.hi i - A.lo i) / ((A.hi i + B.hi i) - (A.lo i + B.lo i))) := by
    have hprod : A.vol / (A.add B).vol =
        ∏ i : Fin 3, (A.hi i - A.lo i) / ((A.hi i + B.hi i) - (A.lo i + B.lo i)) := by
      unfold Box.vol Box.add
      rw [← Finset.prod_div_distrib]
    rw [hprod, ← Real.finsetProd_rpow _ _ (fun i _ => div_nonneg (hAp i).le (hABp i).le)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ _ _ (fun i _ => hw i) hsumw
      (fun i _ => div_nonneg (hAp i).le (hABp i).le)
  have h2 : (B.vol / (A.add B).vol) ^ (1 / 3 : ℝ) ≤
      ∑ i : Fin 3, (1 / 3 : ℝ) * ((B.hi i - B.lo i) / ((A.hi i + B.hi i) - (A.lo i + B.lo i))) := by
    have hprod : B.vol / (A.add B).vol =
        ∏ i : Fin 3, (B.hi i - B.lo i) / ((A.hi i + B.hi i) - (A.lo i + B.lo i)) := by
      unfold Box.vol Box.add
      rw [← Finset.prod_div_distrib]
    rw [hprod, ← Real.finsetProd_rpow _ _ (fun i _ => div_nonneg (hBp i).le (hABp i).le)]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ _ _ (fun i _ => hw i) hsumw
      (fun i _ => div_nonneg (hBp i).le (hABp i).le)
  have hadd : (A.vol / (A.add B).vol) ^ (1 / 3 : ℝ) + (B.vol / (A.add B).vol) ^ (1 / 3 : ℝ) ≤ 1 := by
    have hs : (∑ i : Fin 3, (1 / 3 : ℝ) * ((A.hi i - A.lo i) / ((A.hi i + B.hi i) - (A.lo i + B.lo i)))) +
        (∑ i : Fin 3, (1 / 3 : ℝ) * ((B.hi i - B.lo i) / ((A.hi i + B.hi i) - (A.lo i + B.lo i)))) = 1 := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin 3,
          (1 / 3 : ℝ) * ((A.hi i - A.lo i) / ((A.hi i + B.hi i) - (A.lo i + B.lo i))) +
          (1 / 3 : ℝ) * ((B.hi i - B.lo i) / ((A.hi i + B.hi i) - (A.lo i + B.lo i))) = 1 / 3 := by
        intro i
        have hne : (A.hi i + B.hi i) - (A.lo i + B.lo i) ≠ 0 := (hABp i).ne'
        field_simp [hne]
        ring
      simp_rw [this]; norm_num
    linarith
  rw [Real.div_rpow A.vol_nonneg hVAB.le, Real.div_rpow B.vol_nonneg hVAB.le, ← add_div,
    div_le_one (Real.rpow_pos_of_pos hVAB _)] at hadd
  have hnn_sum : 0 ≤ A.vol ^ (1 / 3 : ℝ) + B.vol ^ (1 / 3 : ℝ) := add_nonneg (Real.rpow_nonneg A.vol_nonneg _) (Real.rpow_nonneg B.vol_nonneg _)
  have hcube := pow_le_pow_left₀ hnn_sum hadd 3
  have hrhs : ((A.add B).vol ^ (1 / 3 : ℝ)) ^ 3 = (A.add B).vol := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hVAB.le]; norm_num
  linarith
private lemma split_pair {L : List Box} (hL : BoxListDisj L) (hlen : 2 ≤ L.length)
    (hpos : ∀ B ∈ L, 0 < B.vol) :
    ∃ (i : Fin 3) (t : ℝ),
      0 < BoxListVol (cutListLeft L i t) ∧ 0 < BoxListVol (cutListRight L i t) ∧
      (cutListLeft L i t).length < L.length ∧ (cutListRight L i t).length < L.length := by
  match L, hL, hlen, hpos with
  | A :: B :: rest, hL, _, hpos =>
    obtain ⟨hA_disj, _⟩ := List.pairwise_cons.mp hL
    have hAB : A.DisjInt B := hA_disj B (by simp)
    obtain ⟨i, hi⟩ := hAB
    have hAp : A.lo i < A.hi i := (A.vol_pos_iff.mp (hpos A (by simp))) i
    have hBp : B.lo i < B.hi i := (B.vol_pos_iff.mp (hpos B (by simp))) i
    rcases hi with hle | hle
    · refine ⟨i, A.hi i, ?_, ?_, ?_, ?_⟩
      · have hcut : A.cutLeft i (A.hi i) = some A := by
          unfold Box.cutLeft; simp only [hAp, ↓reduceDIte]
          congr 1; cases A; simp [min_self]
        have : BoxListVol (cutListLeft (A :: B :: rest) i (A.hi i)) =
            A.vol + BoxListVol (cutListLeft (B :: rest) i (A.hi i)) := by
          unfold cutListLeft BoxListVol; simp [hcut]
        linarith [hpos A (by simp), BoxListVol_nonneg (cutListLeft (B :: rest) i (A.hi i))]
      · have hcut : B.cutRight i (A.hi i) = some B := by
          unfold Box.cutRight; simp only [lt_of_le_of_lt hle hBp, ↓reduceDIte]
          congr 1; cases B; simp [max_eq_left hle]
        have : BoxListVol (cutListRight (A :: B :: rest) i (A.hi i)) =
            ((A.cutRight i (A.hi i)).map Box.vol).getD 0 +
            B.vol + BoxListVol (cutListRight rest i (A.hi i)) := by
          unfold cutListRight BoxListVol
          rw [List.filterMap_cons, List.filterMap_cons, hcut]
          cases A.cutRight i (A.hi i) <;> simp [add_assoc]
        have hA0 : A.cutRight i (A.hi i) = none := by unfold Box.cutRight; simp
        simp only [hA0, Option.map_none, Option.getD_none, zero_add] at this
        linarith [hpos B (by simp), BoxListVol_nonneg (cutListRight rest i (A.hi i))]
      · have hB0 : B.cutLeft i (A.hi i) = none := by unfold Box.cutLeft; simp [not_lt.mpr hle]
        have : (cutListLeft (A :: B :: rest) i (A.hi i)).length =
            (cutListLeft (A :: rest) i (A.hi i)).length := by
          unfold cutListLeft
          rw [List.filterMap_cons, List.filterMap_cons, hB0, List.filterMap_cons]
        rw [this]
        have := cutListLeft_length_le (A :: rest) i (A.hi i)
        simp at this ⊢; omega
      · have hA0 : A.cutRight i (A.hi i) = none := by unfold Box.cutRight; simp
        have : (cutListRight (A :: B :: rest) i (A.hi i)).length =
            (cutListRight (B :: rest) i (A.hi i)).length := by
          unfold cutListRight
          rw [List.filterMap_cons, hA0]
        rw [this]
        have := cutListRight_length_le (B :: rest) i (A.hi i)
        simp at this ⊢; omega
    · refine ⟨i, B.hi i, ?_, ?_, ?_, ?_⟩
      · have hcut : B.cutLeft i (B.hi i) = some B := by
          unfold Box.cutLeft; simp only [hBp, ↓reduceDIte]
          congr 1; cases B; simp [min_self]
        have : BoxListVol (cutListLeft (A :: B :: rest) i (B.hi i)) =
            ((A.cutLeft i (B.hi i)).map Box.vol).getD 0 +
            B.vol + BoxListVol (cutListLeft rest i (B.hi i)) := by
          unfold cutListLeft BoxListVol
          rw [List.filterMap_cons, List.filterMap_cons, hcut]
          cases A.cutLeft i (B.hi i) <;> simp [add_assoc]
        have hA0 : A.cutLeft i (B.hi i) = none := by unfold Box.cutLeft; simp [not_lt.mpr hle]
        simp only [hA0, Option.map_none, Option.getD_none, zero_add] at this
        linarith [hpos B (by simp), BoxListVol_nonneg (cutListLeft rest i (B.hi i))]
      · have hcut : A.cutRight i (B.hi i) = some A := by
          unfold Box.cutRight; simp only [lt_of_le_of_lt hle hAp, ↓reduceDIte]
          congr 1; cases A; simp [max_eq_left hle]
        have : BoxListVol (cutListRight (A :: B :: rest) i (B.hi i)) =
            A.vol + BoxListVol (cutListRight (B :: rest) i (B.hi i)) := by
          unfold cutListRight BoxListVol; simp [hcut]
        linarith [hpos A (by simp), BoxListVol_nonneg (cutListRight (B :: rest) i (B.hi i))]
      · have hA0 : A.cutLeft i (B.hi i) = none := by unfold Box.cutLeft; simp [not_lt.mpr hle]
        have : (cutListLeft (A :: B :: rest) i (B.hi i)).length =
            (cutListLeft (B :: rest) i (B.hi i)).length := by
          unfold cutListLeft
          rw [List.filterMap_cons, hA0]
        rw [this]
        have := cutListLeft_length_le (B :: rest) i (B.hi i)
        simp at this ⊢; omega
      · have hB0 : B.cutRight i (B.hi i) = none := by unfold Box.cutRight; simp
        have : (cutListRight (A :: B :: rest) i (B.hi i)).length =
            (cutListRight (A :: rest) i (B.hi i)).length := by
          unfold cutListRight
          rw [List.filterMap_cons, List.filterMap_cons, hB0, List.filterMap_cons]
        rw [this]
        have := cutListRight_length_le (A :: rest) i (B.hi i)
        simp at this ⊢; omega
private lemma volume_union_sep {S₁ S₂ : Set (Fin 3 → ℝ)} {i : Fin 3} {s : ℝ}
    (hS₂ : MeasurableSet S₂)
    (h1 : ∀ x ∈ S₁, x i ≤ s) (h2 : ∀ x ∈ S₂, s ≤ x i) :
    volume S₁ + volume S₂ ≤ volume (S₁ ∪ S₂) := by
  have hinter : volume (S₁ ∩ S₂) = 0 := by
    have hsub : S₁ ∩ S₂ ⊆ Set.pi Set.univ (fun j => if j = i then {s} else Set.univ) := by
      rintro x ⟨hx1, hx2⟩ j _
      by_cases hji : j = i
      · subst hji; simp [le_antisymm (h1 x hx1) (h2 x hx2)]
      · simp [hji]
    refine measure_mono_null hsub ?_
    rw [MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h := measure_union_add_inter (μ := volume) S₁ hS₂
  rw [hinter, add_zero] at h
  exact h.symm.le
private lemma exists_cut_ratio {L : List Box} (i : Fin 3) (hV : 0 < BoxListVol L)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ t : ℝ, BoxListVol (cutListLeft L i t) = lam * BoxListVol L := by
  have hne : L ≠ [] := by
    rintro rfl; simp [BoxListVol] at hV
  let M : ℝ := (L.map fun B => B.hi i).foldr max ((L.head hne).hi i)
  let m : ℝ := (L.map fun B => B.lo i).foldr min ((L.head hne).lo i)
  have hm_le : ∀ B ∈ L, m ≤ B.lo i := by
    intro B hB
    have : ∀ (xs : List Box) (init : ℝ), B ∈ xs →
        (xs.map fun C => C.lo i).foldr min init ≤ B.lo i := by
      intro xs init hxs
      induction xs with
      | nil => cases hxs
      | cons C cs ih =>
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp hxs with rfl | h'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih h')
    exact this L _ hB
  have hM_ge : ∀ B ∈ L, B.hi i ≤ M := by
    intro B hB
    have : ∀ (xs : List Box) (init : ℝ), B ∈ xs →
        B.hi i ≤ (xs.map fun C => C.hi i).foldr max init := by
      intro xs init hxs
      induction xs with
      | nil => cases hxs
      | cons C cs ih =>
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp hxs with rfl | h'
        · exact le_max_left _ _
        · exact (ih h').trans (le_max_right _ _)
    exact this L _ hB
  have h_fm : BoxListVol (cutListLeft L i m) = 0 := by
    have : cutListLeft L i m = [] := by
      unfold cutListLeft
      refine List.filterMap_eq_nil_iff.mpr fun B hB => ?_
      unfold Box.cutLeft
      simp [not_lt.mpr (hm_le B hB)]
    simp [this, BoxListVol]
  have h_fM : BoxListVol (cutListLeft L i M) = BoxListVol L := by
    have hR : cutListRight L i M = [] := by
      unfold cutListRight
      refine List.filterMap_eq_nil_iff.mpr fun B hB => ?_
      unfold Box.cutRight
      simp [not_lt.mpr (hM_ge B hB)]
    have := cutListLeft_vol_add_right L i M
    simp [hR, BoxListVol] at this
    exact this
  have hcont : ContinuousOn (fun t => BoxListVol (cutListLeft L i t)) (Icc m M) :=
    (cutListLeft_vol_continuous L i).continuousOn
  have hmM : m ≤ M := by
    have hhd := List.head_mem hne
    exact (hm_le _ hhd).trans (((L.head hne).le i).trans (hM_ge _ hhd))
  have hmem : lam * BoxListVol L ∈ Icc (BoxListVol (cutListLeft L i m))
      (BoxListVol (cutListLeft L i M)) := by
    rw [h_fm, h_fM]
    exact ⟨by positivity, by nlinarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hmM hcont hmem
  exact ⟨t, ht⟩
private lemma brunn_minkowski_boxlist_aux :
    ∀ (k : ℕ) (L R : List Box),
      L.length + R.length ≤ k →
      BoxListDisj L → BoxListDisj R →
      0 < BoxListVol L → 0 < BoxListVol R →
      ENNReal.ofReal ((BoxListVol L ^ (1 / 3 : ℝ) + BoxListVol R ^ (1 / 3 : ℝ)) ^ 3) ≤
        volume (BoxUnion L + BoxUnion R) := by
  intro k
  induction k with
  | zero =>
    intro L R hlen _ _ hVL _
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hL0, BoxListVol] at hVL
  | succ k ih =>
    intro L R hlen hLd hRd hVL hVR
    let L' := L.filter fun B => decide (0 < B.vol)
    let R' := R.filter fun B => decide (0 < B.vol)
    have hL'_sub : BoxUnion L' ⊆ BoxUnion L := by
      intro x hx; simp only [BoxUnion, mem_iUnion] at hx ⊢
      obtain ⟨B, hB, hxB⟩ := hx
      exact ⟨B, (List.mem_filter.mp hB).1, hxB⟩
    have hR'_sub : BoxUnion R' ⊆ BoxUnion R := by
      intro x hx; simp only [BoxUnion, mem_iUnion] at hx ⊢
      obtain ⟨B, hB, hxB⟩ := hx
      exact ⟨B, (List.mem_filter.mp hB).1, hxB⟩
    have hL'_vol : BoxListVol L' = BoxListVol L := by
      unfold BoxListVol
      have : ∀ (xs : List Box), ((xs.filter fun B => decide (0 < B.vol)).map Box.vol).sum =
          (xs.map Box.vol).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons B bs ihs =>
          by_cases hB : 0 < B.vol
          · simp [hB, ihs]
          · have h0 : B.vol = 0 := le_antisymm (not_lt.mp hB) B.vol_nonneg
            simp [h0, ihs]
      exact this L
    have hR'_vol : BoxListVol R' = BoxListVol R := by
      unfold BoxListVol
      have : ∀ (xs : List Box), ((xs.filter fun B => decide (0 < B.vol)).map Box.vol).sum =
          (xs.map Box.vol).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons B bs ihs =>
          by_cases hB : 0 < B.vol
          · simp [hB, ihs]
          · have h0 : B.vol = 0 := le_antisymm (not_lt.mp hB) B.vol_nonneg
            simp [h0, ihs]
      exact this R
    have hL'_disj : BoxListDisj L' := hLd.filter _
    have hR'_disj : BoxListDisj R' := hRd.filter _
    have hL'_len : L'.length ≤ L.length := List.length_filter_le _ _
    have hR'_len : R'.length ≤ R.length := List.length_filter_le _ _
    have hL'_pos : ∀ B ∈ L', 0 < B.vol := fun B hB => of_decide_eq_true (List.mem_filter.mp hB).2
    have hR'_pos : ∀ B ∈ R', 0 < B.vol := fun B hB => of_decide_eq_true (List.mem_filter.mp hB).2
    have hL'V : 0 < BoxListVol L' := by linarith
    have hR'V : 0 < BoxListVol R' := by linarith
    rw [← hL'_vol, ← hR'_vol]
    refine le_trans ?_ (measure_mono (Set.add_subset_add hL'_sub hR'_sub))
    by_cases hL1 : L'.length ≤ 1
    · by_cases hR1 : R'.length ≤ 1
      · match L', R', hL1, hR1, hL'V, hR'V with
        | [A], [B], _, _, _, _ =>
          simp only [BoxListVol, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hsum : BoxUnion [A] + BoxUnion [B] = (A.add B).toSet := by
            simp only [BoxUnion, List.mem_singleton, iUnion_iUnion_eq_left]
            exact A.add_toSet_eq B
          rw [hsum, (A.add B).volume_toSet]
          exact ENNReal.ofReal_le_ofReal (brunn_minkowski_two_boxes A B)
        | [], _, _, _, hV, _ => simp [BoxListVol] at hV
        | _, [], _, _, _, hV => simp [BoxListVol] at hV
      · have hR2 : 2 ≤ R'.length := by omega
        obtain ⟨i, t, hR1v, hR2v, hR1l, hR2l⟩ := split_pair hR'_disj hR2 hR'_pos
        have hsumR := cutListLeft_vol_add_right R' i t
        set lam := BoxListVol (cutListLeft R' i t) / BoxListVol R'
        have hlam0 : 0 < lam := div_pos hR1v hR'V
        have hlam1 : lam < 1 := (div_lt_one hR'V).mpr (by linarith)
        obtain ⟨s, hs⟩ := exists_cut_ratio i hL'V hlam0 hlam1
        have hsumL := cutListLeft_vol_add_right L' i s
        have hL1v : 0 < BoxListVol (cutListLeft L' i s) := by rw [hs]; exact mul_pos hlam0 hL'V
        have hL2v : 0 < BoxListVol (cutListRight L' i s) := by
          have : BoxListVol (cutListRight L' i s) = (1 - lam) * BoxListVol L' := by linarith
          rw [this]; exact mul_pos (by linarith) hL'V
        have hR1eq : BoxListVol (cutListLeft R' i t) = lam * BoxListVol R' := by
          dsimp [lam]; field_simp [hR'V.ne']
        have hR2eq : BoxListVol (cutListRight R' i t) = (1 - lam) * BoxListVol R' := by linarith
        have hL2eq : BoxListVol (cutListRight L' i s) = (1 - lam) * BoxListVol L' := by linarith
        have hih1 := ih (cutListLeft L' i s) (cutListLeft R' i t)
          (by have := cutListLeft_length_le L' i s; omega)
          (cutListLeft_disj hL'_disj) (cutListLeft_disj hR'_disj) hL1v hR1v
        have hih2 := ih (cutListRight L' i s) (cutListRight R' i t)
          (by have := cutListRight_length_le L' i s; omega)
          (cutListRight_disj hL'_disj) (cutListRight_disj hR'_disj) hL2v hR2v
        have hcomp : IsCompact (BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t)) :=
          (BoxUnion_isCompact _).add (BoxUnion_isCompact _)
        have hsep := volume_union_sep
          (S₁ := BoxUnion (cutListLeft L' i s) + BoxUnion (cutListLeft R' i t))
          (S₂ := BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t))
          (i := i) (s := s + t) hcomp.measurableSet
          (by rintro _ ⟨a, ha, b, hb, rfl⟩
              exact add_le_add (cutListLeft_subset L' i s ha).2 (cutListLeft_subset R' i t hb).2)
          (by rintro _ ⟨a, ha, b, hb, rfl⟩
              exact add_le_add (cutListRight_subset L' i s ha).2 (cutListRight_subset R' i t hb).2)
        have hsub_u : (BoxUnion (cutListLeft L' i s) + BoxUnion (cutListLeft R' i t)) ∪
            (BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t)) ⊆
            BoxUnion L' + BoxUnion R' :=
          union_subset
            (add_subset_add ((cutListLeft_subset L' i s).trans inter_subset_left)
              ((cutListLeft_subset R' i t).trans inter_subset_left))
            (add_subset_add ((cutListRight_subset L' i s).trans inter_subset_left)
              ((cutListRight_subset R' i t).trans inter_subset_left))
        have hadd_alg :
            (BoxListVol (cutListLeft L' i s) ^ (1 / 3 : ℝ) +
              BoxListVol (cutListLeft R' i t) ^ (1 / 3 : ℝ)) ^ 3 +
            (BoxListVol (cutListRight L' i s) ^ (1 / 3 : ℝ) +
              BoxListVol (cutListRight R' i t) ^ (1 / 3 : ℝ)) ^ 3 =
            (BoxListVol L' ^ (1 / 3 : ℝ) + BoxListVol R' ^ (1 / 3 : ℝ)) ^ 3 := by
          rw [hs, hR1eq, hL2eq, hR2eq]
          rw [Real.mul_rpow hlam0.le hL'V.le, Real.mul_rpow hlam0.le hR'V.le,
            Real.mul_rpow (by linarith : 0 ≤ 1 - lam) hL'V.le,
            Real.mul_rpow (by linarith : 0 ≤ 1 - lam) hR'V.le]
          have hc1 : (lam ^ (1 / 3 : ℝ)) ^ 3 = lam := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]; norm_num
          have hc2 : ((1 - lam) ^ (1 / 3 : ℝ)) ^ 3 = 1 - lam := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 - lam)]; norm_num
          rw [← mul_add, ← mul_add, mul_pow, mul_pow, hc1, hc2]; ring
        calc ENNReal.ofReal ((BoxListVol L' ^ (1 / 3 : ℝ) + BoxListVol R' ^ (1 / 3 : ℝ)) ^ 3)
            = ENNReal.ofReal (BoxListVol (cutListLeft L' i s) ^ (1 / 3 : ℝ) +
                BoxListVol (cutListLeft R' i t) ^ (1 / 3 : ℝ)) ^ 3 +
              ENNReal.ofReal (BoxListVol (cutListRight L' i s) ^ (1 / 3 : ℝ) +
                BoxListVol (cutListRight R' i t) ^ (1 / 3 : ℝ)) ^ 3 := by
              rw [← hadd_alg, ENNReal.ofReal_add (pow_nonneg (add_nonneg (Real.rpow_nonneg hL1v.le _) (Real.rpow_nonneg hR1v.le _)) 3) (pow_nonneg (add_nonneg (Real.rpow_nonneg hL2v.le _) (Real.rpow_nonneg hR2v.le _)) 3),
                ENNReal.ofReal_pow (add_nonneg (Real.rpow_nonneg hL1v.le _) (Real.rpow_nonneg hR1v.le _)), ENNReal.ofReal_pow (add_nonneg (Real.rpow_nonneg hL2v.le _) (Real.rpow_nonneg hR2v.le _))]
          _ = ENNReal.ofReal ((BoxListVol (cutListLeft L' i s) ^ (1 / 3 : ℝ) +
                BoxListVol (cutListLeft R' i t) ^ (1 / 3 : ℝ)) ^ 3) +
              ENNReal.ofReal ((BoxListVol (cutListRight L' i s) ^ (1 / 3 : ℝ) +
                BoxListVol (cutListRight R' i t) ^ (1 / 3 : ℝ)) ^ 3) := by
              rw [← ENNReal.ofReal_pow (add_nonneg (Real.rpow_nonneg hL1v.le _) (Real.rpow_nonneg hR1v.le _)), ← ENNReal.ofReal_pow (add_nonneg (Real.rpow_nonneg hL2v.le _) (Real.rpow_nonneg hR2v.le _))]
          _ ≤ volume (BoxUnion (cutListLeft L' i s) + BoxUnion (cutListLeft R' i t)) +
              volume (BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t)) :=
              add_le_add hih1 hih2
          _ ≤ volume ((BoxUnion (cutListLeft L' i s) + BoxUnion (cutListLeft R' i t)) ∪
                (BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t))) := hsep
          _ ≤ volume (BoxUnion L' + BoxUnion R') := measure_mono hsub_u
    · have hL2 : 2 ≤ L'.length := by omega
      obtain ⟨i, s, hL1v, hL2v, hL1l, hL2l⟩ := split_pair hL'_disj hL2 hL'_pos
      have hsumL := cutListLeft_vol_add_right L' i s
      set lam := BoxListVol (cutListLeft L' i s) / BoxListVol L'
      have hlam0 : 0 < lam := div_pos hL1v hL'V
      have hlam1 : lam < 1 := (div_lt_one hL'V).mpr (by linarith)
      obtain ⟨t, ht⟩ := exists_cut_ratio i hR'V hlam0 hlam1
      have hsumR := cutListLeft_vol_add_right R' i t
      have hR1v : 0 < BoxListVol (cutListLeft R' i t) := by rw [ht]; exact mul_pos hlam0 hR'V
      have hR2v : 0 < BoxListVol (cutListRight R' i t) := by
        have : BoxListVol (cutListRight R' i t) = (1 - lam) * BoxListVol R' := by linarith
        rw [this]; exact mul_pos (by linarith) hR'V
      have hL1eq : BoxListVol (cutListLeft L' i s) = lam * BoxListVol L' := by
        dsimp [lam]; field_simp [hL'V.ne']
      have hL2eq : BoxListVol (cutListRight L' i s) = (1 - lam) * BoxListVol L' := by linarith
      have hR2eq : BoxListVol (cutListRight R' i t) = (1 - lam) * BoxListVol R' := by linarith
      have hih1 := ih (cutListLeft L' i s) (cutListLeft R' i t)
        (by have := cutListLeft_length_le R' i t; omega)
        (cutListLeft_disj hL'_disj) (cutListLeft_disj hR'_disj) hL1v hR1v
      have hih2 := ih (cutListRight L' i s) (cutListRight R' i t)
        (by have := cutListRight_length_le R' i t; omega)
        (cutListRight_disj hL'_disj) (cutListRight_disj hR'_disj) hL2v hR2v
      have hcomp : IsCompact (BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t)) :=
        (BoxUnion_isCompact _).add (BoxUnion_isCompact _)
      have hsep := volume_union_sep
        (S₁ := BoxUnion (cutListLeft L' i s) + BoxUnion (cutListLeft R' i t))
        (S₂ := BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t))
        (i := i) (s := s + t) hcomp.measurableSet
        (by rintro _ ⟨a, ha, b, hb, rfl⟩
            exact add_le_add (cutListLeft_subset L' i s ha).2 (cutListLeft_subset R' i t hb).2)
        (by rintro _ ⟨a, ha, b, hb, rfl⟩
            exact add_le_add (cutListRight_subset L' i s ha).2 (cutListRight_subset R' i t hb).2)
      have hsub_u : (BoxUnion (cutListLeft L' i s) + BoxUnion (cutListLeft R' i t)) ∪
          (BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t)) ⊆
          BoxUnion L' + BoxUnion R' :=
        union_subset
          (add_subset_add ((cutListLeft_subset L' i s).trans inter_subset_left)
            ((cutListLeft_subset R' i t).trans inter_subset_left))
          (add_subset_add ((cutListRight_subset L' i s).trans inter_subset_left)
            ((cutListRight_subset R' i t).trans inter_subset_left))
      have hadd_alg :
          (BoxListVol (cutListLeft L' i s) ^ (1 / 3 : ℝ) +
            BoxListVol (cutListLeft R' i t) ^ (1 / 3 : ℝ)) ^ 3 +
          (BoxListVol (cutListRight L' i s) ^ (1 / 3 : ℝ) +
            BoxListVol (cutListRight R' i t) ^ (1 / 3 : ℝ)) ^ 3 =
          (BoxListVol L' ^ (1 / 3 : ℝ) + BoxListVol R' ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [hL1eq, ht, hL2eq, hR2eq]
        rw [Real.mul_rpow hlam0.le (by linarith), Real.mul_rpow hlam0.le (by linarith),
          Real.mul_rpow (by linarith : 0 ≤ 1 - lam) (by linarith),
          Real.mul_rpow (by linarith : 0 ≤ 1 - lam) (by linarith)]
        have hc1 : (lam ^ (1 / 3 : ℝ)) ^ 3 = lam := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]; norm_num
        have hc2 : ((1 - lam) ^ (1 / 3 : ℝ)) ^ 3 = 1 - lam := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 - lam)]; norm_num
        rw [← mul_add, ← mul_add, mul_pow, mul_pow, hc1, hc2]; ring
      calc ENNReal.ofReal ((BoxListVol L' ^ (1 / 3 : ℝ) + BoxListVol R' ^ (1 / 3 : ℝ)) ^ 3)
          = ENNReal.ofReal ((BoxListVol (cutListLeft L' i s) ^ (1 / 3 : ℝ) +
              BoxListVol (cutListLeft R' i t) ^ (1 / 3 : ℝ)) ^ 3) +
            ENNReal.ofReal ((BoxListVol (cutListRight L' i s) ^ (1 / 3 : ℝ) +
              BoxListVol (cutListRight R' i t) ^ (1 / 3 : ℝ)) ^ 3) := by
            rw [← hadd_alg, ENNReal.ofReal_add (pow_nonneg (add_nonneg (Real.rpow_nonneg hL1v.le _) (Real.rpow_nonneg hR1v.le _)) 3) (pow_nonneg (add_nonneg (Real.rpow_nonneg hL2v.le _) (Real.rpow_nonneg hR2v.le _)) 3)]
        _ ≤ volume (BoxUnion (cutListLeft L' i s) + BoxUnion (cutListLeft R' i t)) +
            volume (BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t)) :=
            add_le_add hih1 hih2
        _ ≤ volume ((BoxUnion (cutListLeft L' i s) + BoxUnion (cutListLeft R' i t)) ∪
              (BoxUnion (cutListRight L' i s) + BoxUnion (cutListRight R' i t))) := hsep
        _ ≤ volume (BoxUnion L' + BoxUnion R') := measure_mono hsub_u
theorem brunn_minkowski_boxlist {L R : List Box} (hLd : BoxListDisj L) (hRd : BoxListDisj R)
    (hVL : 0 < BoxListVol L) (hVR : 0 < BoxListVol R) :
    ENNReal.ofReal ((BoxListVol L ^ (1 / 3 : ℝ) + BoxListVol R ^ (1 / 3 : ℝ)) ^ 3) ≤
      volume (BoxUnion L + BoxUnion R) :=
  brunn_minkowski_boxlist_aux (L.length + R.length) L R le_rfl hLd hRd hVL hVR
noncomputable def dyadicBox (n : ℕ) (k : Fin 3 → ℤ) : Box where
  lo := fun i => (k i : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
  hi := fun i => ((k i : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))
  le := fun i => by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    linarith
lemma dyadicBox_disjInt {n : ℕ} {k₁ k₂ : Fin 3 → ℤ} (hne : k₁ ≠ k₂) :
    (dyadicBox n k₁).DisjInt (dyadicBox n k₂) := by
  have hex : ∃ i : Fin 3, k₁ i ≠ k₂ i := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  refine ⟨i, ?_⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · left; dsimp [dyadicBox]
    have hle : (k₁ i : ℝ) + 1 ≤ (k₂ i : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
    nlinarith
  · right; dsimp [dyadicBox]
    have hle : (k₂ i : ℝ) + 1 ≤ (k₁ i : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hgt)
    nlinarith
theorem exists_boxlist_inner_approx {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : List Box, BoxListDisj L ∧ BoxUnion L ⊆ Ω ∧
      (volume Ω).toReal - δ ≤ BoxListVol L := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Fin 3 → ℝ)
  have hM : ∃ M : ℕ, ∀ x ∈ Ω, ∀ i : Fin 3, |x i| < (M : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max R 0)
    refine ⟨M, fun x hx i => ?_⟩
    have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hxi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact (hxi.trans hx').trans_lt ((le_max_left R 0).trans_lt hM)
  obtain ⟨M, hM⟩ := hM
  let inside (n : ℕ) (k : Fin 3 → ℤ) : Prop := (dyadicBox n k).toSet ⊆ Ω
  let S (n : ℕ) : Finset (Fin 3 → ℤ) := by
    classical
    exact (Fintype.piFinset fun _ : Fin 3 =>
      Finset.Icc (-(M * (2 : ℤ) ^ n)) (M * (2 : ℤ) ^ n)).filter (inside n)
  let U (n : ℕ) : Set (Fin 3 → ℝ) := BoxUnion ((S n).toList.map (dyadicBox n))
  have hU_sub : ∀ n, U n ⊆ Ω := by
    intro n x hx
    simp only [U, BoxUnion, mem_iUnion, List.mem_map, Finset.mem_toList] at hx
    obtain ⟨_, ⟨k, hk, rfl⟩, hxk⟩ := hx
    classical
    exact (Finset.mem_filter.mp hk).2 hxk
  have hU_disj : ∀ n, BoxListDisj ((S n).toList.map (dyadicBox n)) := by
    intro n
    rw [BoxListDisj, List.pairwise_map]
    exact (S n).nodup_toList.imp fun hne => dyadicBox_disjInt hne
  have hU_mono : Monotone U := by
    intro m n hmn x hx
    simp only [U, BoxUnion, mem_iUnion, List.mem_map, Finset.mem_toList] at hx ⊢
    obtain ⟨_, ⟨k, hk, rfl⟩, hxk⟩ := hx
    classical
    have hk_in : (dyadicBox m k).toSet ⊆ Ω := (Finset.mem_filter.mp hk).2
    have hk_bd : k ∈ Fintype.piFinset fun _ : Fin 3 =>
        Finset.Icc (-(M * (2 : ℤ) ^ m)) (M * (2 : ℤ) ^ m) := (Finset.mem_filter.mp hk).1
    have hpow_n : (2 : ℝ) ^ (n : ℤ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num)]; simp
    have hd_eq : (2 : ℝ) ^ (-(m : ℤ)) = ((2 : ℤ) ^ (n - m) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [show ((2 : ℤ) ^ (n - m) : ℝ) = (2 : ℝ) ^ ((n - m : ℕ) : ℤ) by push_cast; rw [zpow_natCast],
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    have hsub_ex : ∀ i : Fin 3, ∃ c : ℤ,
        k i * (2 : ℤ) ^ (n - m) ≤ c ∧ c < (k i + 1) * (2 : ℤ) ^ (n - m) ∧
        (c : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ x i ∧
        x i ≤ ((c : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) := by
      intro i
      have hxi := hxk i (mem_univ i)
      dsimp [dyadicBox] at hxi
      have hn_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
      have hq_pos : (0 : ℤ) < (2 : ℤ) ^ (n - m) := by positivity
      have hlo : ((k i * (2 : ℤ) ^ (n - m) : ℤ) : ℝ) ≤ x i * (2 : ℝ) ^ (n : ℤ) := by
        push_cast
        calc (k i : ℝ) * ((2 : ℤ) ^ (n - m) : ℝ)
            = (k i : ℝ) * ((2 : ℤ) ^ (n - m) : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (n : ℤ)) := by
              rw [mul_comm ((2 : ℝ) ^ (-(n : ℤ))), hpow_n, mul_one]
          _ = ((k i : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) * (2 : ℝ) ^ (n : ℤ) := by
              rw [hd_eq]; ring
          _ ≤ x i * (2 : ℝ) ^ (n : ℤ) := by
              have : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := by positivity
              nlinarith [hxi.1]
      have hhi : x i * (2 : ℝ) ^ (n : ℤ) ≤ (((k i + 1) * (2 : ℤ) ^ (n - m) : ℤ) : ℝ) := by
        push_cast
        calc x i * (2 : ℝ) ^ (n : ℤ)
            ≤ (((k i : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℤ))) * (2 : ℝ) ^ (n : ℤ) := by
              have : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := by positivity
              nlinarith [hxi.2]
          _ = ((k i : ℝ) + 1) * ((2 : ℤ) ^ (n - m) : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (n : ℤ)) := by
              rw [hd_eq]; ring
          _ = ((k i : ℝ) + 1) * ((2 : ℤ) ^ (n - m) : ℝ) := by
              rw [mul_comm ((2 : ℝ) ^ (-(n : ℤ))), hpow_n, mul_one]
      by_cases heq : x i * (2 : ℝ) ^ (n : ℤ) = (((k i + 1) * (2 : ℤ) ^ (n - m) : ℤ) : ℝ)
      · refine ⟨(k i + 1) * (2 : ℤ) ^ (n - m) - 1, by nlinarith, by omega, ?_, ?_⟩
        · have hx_eq : x i = (((k i + 1) * (2 : ℤ) ^ (n - m) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
            rw [← heq, mul_assoc, hpow_n, mul_one]
          rw [hx_eq]; push_cast; nlinarith
        · have hx_eq : x i = (((k i + 1) * (2 : ℤ) ^ (n - m) : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
            rw [← heq, mul_assoc, hpow_n, mul_one]
          rw [hx_eq]; push_cast; linarith
      · have hlt : x i * (2 : ℝ) ^ (n : ℤ) < (((k i + 1) * (2 : ℤ) ^ (n - m) : ℤ) : ℝ) :=
          lt_of_le_of_ne hhi heq
        refine ⟨⌊x i * (2 : ℝ) ^ (n : ℤ)⌋, ?_, ?_, ?_, ?_⟩
        · exact Int.le_floor.mpr hlo
        · exact Int.floor_lt.mpr hlt
        · calc (⌊x i * (2 : ℝ) ^ (n : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
              ≤ (x i * (2 : ℝ) ^ (n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
                nlinarith [Int.floor_le (x i * (2 : ℝ) ^ (n : ℤ))]
            _ = x i := by rw [mul_assoc, hpow_n, mul_one]
        · calc x i = (x i * (2 : ℝ) ^ (n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
                rw [mul_assoc, hpow_n, mul_one]
            _ ≤ ((⌊x i * (2 : ℝ) ^ (n : ℤ)⌋ : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) := by
                nlinarith [(Int.lt_floor_add_one (x i * (2 : ℝ) ^ (n : ℤ))).le]
    choose k' hk'_lo hk'_hi hk'_xl hk'_xh using hsub_ex
    have hk'_sub : (dyadicBox n k').toSet ⊆ (dyadicBox m k).toSet := by
      intro y hy i _
      have hyi := hy i (mem_univ i)
      dsimp [dyadicBox] at hyi ⊢
      have hn_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
      have hloR : (k i : ℝ) * ((2 : ℤ) ^ (n - m) : ℝ) ≤ (k' i : ℝ) := by
        exact_mod_cast (hk'_lo i)
      have hhiR : (k' i : ℝ) + 1 ≤ ((k i : ℝ) + 1) * ((2 : ℤ) ^ (n - m) : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr (hk'_hi i))
      constructor
      · rw [hd_eq]; nlinarith [hyi.1]
      · rw [hd_eq]; nlinarith [hyi.2]
    have hk'_bd : k' ∈ Fintype.piFinset fun _ : Fin 3 =>
        Finset.Icc (-(M * (2 : ℤ) ^ n)) (M * (2 : ℤ) ^ n) := by
      rw [Fintype.mem_piFinset]
      intro i
      have hki := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk_bd i)
      have hpe : (2 : ℤ) ^ m * (2 : ℤ) ^ (n - m) = (2 : ℤ) ^ n := by
        rw [← pow_add]; congr 1; omega
      have hq : (0 : ℤ) < (2 : ℤ) ^ (n - m) := by positivity
      rw [Finset.mem_Icc]
      constructor
      · calc -(M * (2 : ℤ) ^ n) = -(M * (2 : ℤ) ^ m) * (2 : ℤ) ^ (n - m) := by rw [← hpe]; ring
          _ ≤ k i * (2 : ℤ) ^ (n - m) := by nlinarith [hki.1]
          _ ≤ k' i := hk'_lo i
      · have hxi := hM x (hk_in hxk) i
        have hk_lt : k i < M * (2 : ℤ) ^ m := by
          by_contra hge; push Not at hge
          have hgeR : (M : ℝ) * (2 : ℝ) ^ (m : ℤ) ≤ (k i : ℝ) := by
            have : ((M * (2 : ℤ) ^ m : ℤ) : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hge
            simpa [zpow_natCast] using this
          have hpow_m : (2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (-(m : ℤ)) = 1 := by
            rw [← zpow_add₀ (by norm_num)]; simp
          have hmp : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
          have hxge : (M : ℝ) ≤ x i := by
            calc (M : ℝ) = (M : ℝ) * ((2 : ℝ) ^ (m : ℤ) * (2 : ℝ) ^ (-(m : ℤ))) := by
                  rw [hpow_m, mul_one]
              _ = ((M : ℝ) * (2 : ℝ) ^ (m : ℤ)) * (2 : ℝ) ^ (-(m : ℤ)) := by ring
              _ ≤ (k i : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by nlinarith
              _ ≤ x i := (hxk i (mem_univ i)).1
          linarith [(abs_lt.mp hxi).2]
        have hk_le : k i + 1 ≤ M * (2 : ℤ) ^ m := Int.add_one_le_iff.mpr hk_lt
        have hprod_le : (k i + 1) * (2 : ℤ) ^ (n - m) ≤ M * (2 : ℤ) ^ n := by
          calc (k i + 1) * (2 : ℤ) ^ (n - m)
              ≤ (M * (2 : ℤ) ^ m) * (2 : ℤ) ^ (n - m) := by nlinarith
            _ = M * (2 : ℤ) ^ n := by rw [mul_assoc, hpe]
        linarith [hk'_hi i]
    refine ⟨dyadicBox n k', ⟨k', Finset.mem_filter.mpr ⟨hk'_bd, hk'_sub.trans hk_in⟩, rfl⟩, ?_⟩
    intro i _; exact ⟨hk'_xl i, hk'_xh i⟩
  have hU_eq : (⋃ n : ℕ, U n) = Ω := by
    refine subset_antisymm (iUnion_subset hU_sub) fun x hx => ?_
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow_eq : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow, zpow_neg, zpow_natCast]
    have hpn : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hlt_r : (2 : ℝ) ^ (-(n : ℤ)) < r := by rwa [hpow_eq]
    have hpow_one : (2 : ℝ) ^ (n : ℤ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num)]; simp
    let k : Fin 3 → ℤ := fun i => ⌊x i * (2 : ℝ) ^ (n : ℤ)⌋
    have hxk : x ∈ (dyadicBox n k).toSet := by
      intro i _; dsimp [dyadicBox, k]
      constructor
      · calc (⌊x i * (2 : ℝ) ^ (n : ℤ)⌋ : ℝ) * (2 : ℝ) ^ (-(n : ℤ))
            ≤ (x i * (2 : ℝ) ^ (n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
              nlinarith [Int.floor_le (x i * (2 : ℝ) ^ (n : ℤ))]
          _ = x i := by rw [mul_assoc, hpow_one, mul_one]
      · calc x i = (x i * (2 : ℝ) ^ (n : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
              rw [mul_assoc, hpow_one, mul_one]
          _ ≤ ((⌊x i * (2 : ℝ) ^ (n : ℤ)⌋ : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ)) := by
              nlinarith [(Int.lt_floor_add_one (x i * (2 : ℝ) ^ (n : ℤ))).le]
    have hk_in : (dyadicBox n k).toSet ⊆ Ω := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
      intro i
      have hxi := hxk i (mem_univ i)
      have hyi := hy i (mem_univ i)
      dsimp [dyadicBox] at hxi hyi
      rw [Real.norm_eq_abs, abs_lt, Pi.sub_apply]
      constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]
    have hk_bd : k ∈ Fintype.piFinset fun _ : Fin 3 =>
        Finset.Icc (-(M * (2 : ℤ) ^ n)) (M * (2 : ℤ) ^ n) := by
      rw [Fintype.mem_piFinset]
      intro i
      have hxi := abs_lt.mp (hM x hx i)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := by positivity
      rw [Finset.mem_Icc]
      constructor
      · refine Int.le_floor.mpr ?_
        push_cast; rw [← zpow_natCast]; nlinarith [hxi.1]
      · have : x i * (2 : ℝ) ^ (n : ℤ) < ((M * (2 : ℤ) ^ n : ℤ) : ℝ) := by
          push_cast; rw [← zpow_natCast]; nlinarith [hxi.2]
        exact (Int.floor_lt.mpr this).le
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simp only [U, BoxUnion, mem_iUnion, List.mem_map, Finset.mem_toList]
    exact ⟨dyadicBox n k, ⟨k, by classical exact Finset.mem_filter.mpr ⟨hk_bd, hk_in⟩, rfl⟩, hxk⟩
  have htend : Tendsto (fun n => volume (U n)) atTop (𝓝 (volume Ω)) := by
    rw [← hU_eq]
    exact tendsto_measure_iUnion_atTop hU_mono
  have hfin : volume Ω ≠ ⊤ := hbdd.measure_lt_top.ne
  have htendR : Tendsto (fun n => (volume (U n)).toReal) atTop (𝓝 (volume Ω).toReal) :=
    (ENNReal.tendsto_toReal hfin).comp htend
  have hev : ∀ᶠ n in atTop, (volume Ω).toReal - δ < (volume (U n)).toReal :=
    htendR.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(S n).toList.map (dyadicBox n), hU_disj n, hU_sub n, ?_⟩
  have hvol := BoxUnion_volume (hU_disj n)
  change (volume (U n)).toReal > _ at hn
  rw [show U n = BoxUnion ((S n).toList.map (dyadicBox n)) from rfl] at hn
  rw [hvol, ENNReal.toReal_ofReal (BoxListVol_nonneg _)] at hn
  exact hn.le
theorem brunn_minkowski_open {Ω V : Set (Fin 3 → ℝ)}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVne : V.Nonempty) :
    ((volume Ω).toReal ^ (1 / 3 : ℝ) + (volume V).toReal ^ (1 / 3 : ℝ)) ^ 3 ≤
      (volume (Ω + V)).toReal := by
  have hΩ_pos : 0 < (volume Ω).toReal := by
    have h1 := hΩ.measure_pos volume hΩne
    have h2 : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
    exact ENNReal.toReal_pos h1.ne' h2
  have hV_pos : 0 < (volume V).toReal := by
    have h1 := hV.measure_pos volume hVne
    have h2 : volume V ≠ ⊤ := hVb.measure_lt_top.ne
    exact ENNReal.toReal_pos h1.ne' h2
  have hsum_fin : volume (Ω + V) ≠ ⊤ := by
    obtain ⟨R₁, hR₁⟩ := hΩb.subset_closedBall 0
    obtain ⟨R₂, hR₂⟩ := hVb.subset_closedBall 0
    have hsub : Ω + V ⊆ Metric.closedBall (0 : Fin 3 → ℝ) (max R₁ 0 + max R₂ 0) := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have hR₁' : ‖a‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ ha
      have hR₂' : ‖b‖ ≤ R₂ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₂ hb
      simpa [Metric.mem_closedBall, dist_zero_right] using (norm_add_le a b).trans (add_le_add (hR₁'.trans (le_max_left _ _)) (hR₂'.trans (le_max_left _ _)))
    exact (measure_mono hsub).trans_lt (ProperSpace.isCompact_closedBall _ _).measure_lt_top |>.ne
  have hstep : ∀ δ : ℝ, 0 < δ → δ < min (volume Ω).toReal (volume V).toReal →
      (((volume Ω).toReal - δ) ^ (1 / 3 : ℝ) + ((volume V).toReal - δ) ^ (1 / 3 : ℝ)) ^ 3 ≤
        (volume (Ω + V)).toReal := by
    intro δ hδ hδlt
    obtain ⟨L, hLd, hLsub, hLvol⟩ := exists_boxlist_inner_approx hΩ hΩb hδ
    obtain ⟨R, hRd, hRsub, hRvol⟩ := exists_boxlist_inner_approx hV hVb hδ
    have hLpos : 0 < BoxListVol L := by linarith [lt_of_lt_of_le hδlt (min_le_left _ _)]
    have hRpos : 0 < BoxListVol R := by linarith [lt_of_lt_of_le hδlt (min_le_right _ _)]
    have hbm := brunn_minkowski_boxlist hLd hRd hLpos hRpos
    have hmono := hbm.trans (measure_mono (Set.add_subset_add hLsub hRsub))
    have hnn_s : 0 ≤ BoxListVol L ^ (1 / 3 : ℝ) + BoxListVol R ^ (1 / 3 : ℝ) :=
      add_nonneg (Real.rpow_nonneg hLpos.le _) (Real.rpow_nonneg hRpos.le _)
    have hreal : (BoxListVol L ^ (1 / 3 : ℝ) + BoxListVol R ^ (1 / 3 : ℝ)) ^ 3 ≤
        (volume (Ω + V)).toReal := by
      rw [← ENNReal.toReal_ofReal (pow_nonneg hnn_s 3)]
      exact ENNReal.toReal_mono hsum_fin hmono
    have h1 : ((volume Ω).toReal - δ) ^ (1 / 3 : ℝ) ≤ BoxListVol L ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by linarith [lt_of_lt_of_le hδlt (min_le_left _ _)]) hLvol (by norm_num)
    have h2 : ((volume V).toReal - δ) ^ (1 / 3 : ℝ) ≤ BoxListVol R ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by linarith [lt_of_lt_of_le hδlt (min_le_right _ _)]) hRvol (by norm_num)
    have hnn_l : 0 ≤ ((volume Ω).toReal - δ) ^ (1 / 3 : ℝ) + ((volume V).toReal - δ) ^ (1 / 3 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (by linarith [lt_of_lt_of_le hδlt (min_le_left _ _)]) _)
        (Real.rpow_nonneg (by linarith [lt_of_lt_of_le hδlt (min_le_right _ _)]) _)
    exact (pow_le_pow_left₀ hnn_l (add_le_add h1 h2) 3).trans hreal
  have htend : Tendsto (fun δ : ℝ =>
      (((volume Ω).toReal - δ) ^ (1 / 3 : ℝ) + ((volume V).toReal - δ) ^ (1 / 3 : ℝ)) ^ 3)
      (𝓝[>] 0) (𝓝 (((volume Ω).toReal ^ (1 / 3 : ℝ) + (volume V).toReal ^ (1 / 3 : ℝ)) ^ 3)) := by
    have hc : Continuous (fun δ : ℝ =>
        (((volume Ω).toReal - δ) ^ (1 / 3 : ℝ) + ((volume V).toReal - δ) ^ (1 / 3 : ℝ)) ^ 3) :=
      (((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num))).add
        ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num)))).pow 3
    simpa only [sub_zero] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (((volume Ω).toReal - δ) ^ (1 / 3 : ℝ) + ((volume V).toReal - δ) ^ (1 / 3 : ℝ)) ^ 3 ≤
        (volume (Ω + V)).toReal := by
    have hpos_m : 0 < min (volume Ω).toReal (volume V).toReal := lt_min hΩ_pos hV_pos
    filter_upwards [Ioo_mem_nhdsGT hpos_m] with δ hδ
    exact hstep δ hδ.1 hδ.2
  exact le_of_tendsto htend hev
def eucBall (r : ℝ) : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | dotProduct x x < r ^ 2}
lemma eucBall_isOpen (r : ℝ) : IsOpen (eucBall r) := by
  have hc : Continuous (fun x : Fin 3 → ℝ => dotProduct x x) := by
    change Continuous (fun x : Fin 3 → ℝ => ∑ i : Fin 3, x i * x i)
    fun_prop
  exact isOpen_lt hc continuous_const
lemma eucBall_isBounded {r : ℝ} (hr : 0 < r) : Bornology.IsBounded (eucBall r) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := r)).subset fun x hx => ?_
  simp only [Metric.mem_closedBall, dist_zero_right]
  refine pi_norm_le_iff_of_nonneg hr.le |>.mpr fun i => ?_
  rw [Real.norm_eq_abs]
  have hsq : x i ^ 2 ≤ dotProduct x x := by
    unfold dotProduct
    rw [sq]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have hlt : x i ^ 2 < r ^ 2 := hsq.trans_lt hx
  nlinarith [abs_nonneg (x i), sq_abs (x i)]
lemma eucBall_nonempty {r : ℝ} (hr : 0 < r) : (eucBall r).Nonempty :=
  ⟨0, by simp [eucBall, sq_pos_of_pos hr]⟩
lemma volume_eucBall {r : ℝ} (hr : 0 < r) :
    volume (eucBall r) = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hpre : e ⁻¹' eucBall r = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    simp only [mem_preimage, eucBall, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    have hnorm : dotProduct (e x) (e x) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, e, sq]
    rw [hnorm]
    constructor
    · intro h; nlinarith [norm_nonneg x]
    · intro h; nlinarith [norm_nonneg x]
  rw [← hmp.measure_preimage (eucBall_isOpen r).measurableSet.nullMeasurableSet, hpre, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hvol : (ENNReal.ofReal r) ^ 3 *
      ENNReal.ofReal (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) =
      ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
    have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hsq : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi) = 4 * Real.pi / 3 := by
      have hpos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hsq2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      have hne : Real.sqrt Real.pi ≠ 0 := hpos.ne'
      calc Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
          = Real.sqrt Real.pi ^ 2 / (3 / 4) := by field_simp [hne]
        _ = 4 * Real.pi / 3 := by rw [hsq2]; ring
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hG, hsq]
    ring
  simpa using hvol
theorem isoperimetric_ball_step {Ω : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (36 * Real.pi) ^ (1 / 3 : ℝ) * (volume Ω).toReal ^ (2 / 3 : ℝ) * ε ≤
      (volume (Ω + eucBall ε)).toReal - (volume Ω).toReal := by
  have hbm := brunn_minkowski_open hΩ hΩb hΩne (eucBall_isOpen ε) (eucBall_isBounded hε)
    (eucBall_nonempty hε)
  rw [volume_eucBall hε, ENNReal.toReal_ofReal (by positivity)] at hbm
  set a := (volume Ω).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb_eq : (4 * Real.pi / 3 * ε ^ 3) ^ (1 / 3 : ℝ) =
      (4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hε.le]
    norm_num
  have hcube_a : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hsq_a : (a ^ (1 / 3 : ℝ)) ^ 2 = a ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hconst : 3 * (4 * Real.pi / 3) ^ (1 / 3 : ℝ) = (36 * Real.pi) ^ (1 / 3 : ℝ) := by
    have h3 : (3 : ℝ) = (27 : ℝ) ^ (1 / 3 : ℝ) := by
      have : (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    nth_rw 1 [h3]; rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  have hexp : a + 3 * (a ^ (1 / 3 : ℝ)) ^ 2 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) ≤
      (a ^ (1 / 3 : ℝ) + (4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) ^ 3 := by
    have h1 : 0 ≤ a ^ (1 / 3 : ℝ) := Real.rpow_nonneg ha _
    have h2 : 0 ≤ (4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε := by positivity
    have h3 := by
      calc (a ^ (1 / 3 : ℝ) + (4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) ^ 3
          = (a ^ (1 / 3 : ℝ)) ^ 3 +
            3 * (a ^ (1 / 3 : ℝ)) ^ 2 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) +
            3 * a ^ (1 / 3 : ℝ) * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) ^ 2 +
            ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) ^ 3 := by ring
        _ ≥ (a ^ (1 / 3 : ℝ)) ^ 3 +
            3 * (a ^ (1 / 3 : ℝ)) ^ 2 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) := by
            have : 0 ≤ 3 * a ^ (1 / 3 : ℝ) * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) ^ 2 +
                ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) ^ 3 := by positivity
            linarith
    rwa [hcube_a] at h3
  rw [hb_eq] at hbm
  have hfin := hexp.trans hbm
  have hterm : 3 * (a ^ (1 / 3 : ℝ)) ^ 2 * ((4 * Real.pi / 3) ^ (1 / 3 : ℝ) * ε) =
      (36 * Real.pi) ^ (1 / 3 : ℝ) * a ^ (2 / 3 : ℝ) * ε := by
    rw [hsq_a, ← hconst]; ring
  linarith
abbrev Space := Fin 3 → ℝ
noncomputable def eucNorm (x : Space) : ℝ := Real.sqrt (dotProduct x x)
lemma eucNorm_nonneg (x : Space) : 0 ≤ eucNorm x := Real.sqrt_nonneg _
lemma eucNorm_sq (x : Space) : eucNorm x ^ 2 = dotProduct x x :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
lemma dotProduct_self_nonneg (x : Space) : 0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
lemma dotProduct_self_eq_zero {x : Space} : dotProduct x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hle : x i * x i ≤ dotProduct x x :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have : x i * x i = 0 := le_antisymm (hle.trans h.le) (mul_self_nonneg (x i))
    exact mul_self_eq_zero.mp this
  · rintro rfl; simp [dotProduct]
lemma eucNorm_eq_zero {x : Space} : eucNorm x = 0 ↔ x = 0 := by
  unfold eucNorm
  rw [Real.sqrt_eq_zero (dotProduct_self_nonneg x), dotProduct_self_eq_zero]
lemma eucNorm_pos {x : Space} (hx : x ≠ 0) : 0 < eucNorm x :=
  lt_of_le_of_ne (eucNorm_nonneg x) (Ne.symm (mt eucNorm_eq_zero.mp hx))
lemma eucNorm_smul (c : ℝ) (x : Space) : eucNorm (c • x) = |c| * eucNorm x := by
  unfold eucNorm
  have : dotProduct (c • x) (c • x) = c ^ 2 * dotProduct x x := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
lemma abs_dotProduct_le (x y : Space) : |dotProduct x y| ≤ eucNorm x * eucNorm y := by
  have hsq : dotProduct x y ^ 2 ≤ dotProduct x x * dotProduct y y := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
               sq_nonneg (x 0 * y 2 - x 2 * y 0),
               sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)),
    sq_abs, mul_pow, eucNorm_sq, eucNorm_sq]
  exact hsq
lemma eucNorm_add_le (x y : Space) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  rw [← sq_le_sq₀ (eucNorm_nonneg _) (add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y))]
  rw [eucNorm_sq, add_sq, eucNorm_sq, eucNorm_sq]
  have hd : dotProduct (x + y) (x + y) = dotProduct x x + 2 * dotProduct x y + dotProduct y y := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  linarith [(abs_le.mp (abs_dotProduct_le x y)).2]
lemma eucNorm_sub_comm (x y : Space) : eucNorm (x - y) = eucNorm (y - x) := by
  have : x - y = (-1 : ℝ) • (y - x) := by ext i; simp
  rw [this, eucNorm_smul]; simp
lemma eucNorm_sub_le (x y z : Space) : eucNorm (x - z) ≤ eucNorm (x - y) + eucNorm (y - z) := by
  have : x - z = (x - y) + (y - z) := by abel
  rw [this]; exact eucNorm_add_le _ _
lemma pi_norm_le_eucNorm (x : Space) : ‖x‖ ≤ eucNorm x := by
  refine (pi_norm_le_iff_of_nonneg (eucNorm_nonneg x)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (eucNorm_nonneg x), sq_abs, eucNorm_sq, sq]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
lemma eucNorm_le_two_pi_norm (x : Space) : eucNorm x ≤ 2 * ‖x‖ := by
  rw [← sq_le_sq₀ (eucNorm_nonneg x) (by positivity), eucNorm_sq]
  have hi : ∀ i : Fin 3, x i * x i ≤ ‖x‖ ^ 2 := fun i => by
    have h := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [hi 0, hi 1, hi 2, sq_nonneg ‖x‖]
lemma dotProduct_toE3 (x : Space) :
    ‖(MeasurableEquiv.toLp 2 Space) x‖ = eucNorm x := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (eucNorm_nonneg _), EuclideanSpace.norm_sq_eq, eucNorm_sq]
  simp [dotProduct, sq]
lemma cross_dot_left (a b : Space) : dotProduct (crossProduct a b) a = 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
lemma cross_dot_right (a b : Space) : dotProduct (crossProduct a b) b = 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
lemma lagrange_identity (a b : Space) :
    dotProduct (crossProduct a b) (crossProduct a b) =
      dotProduct a a * dotProduct b b - dotProduct a b ^ 2 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
lemma cross_cross (a b c : Space) :
    crossProduct a (crossProduct b c) = dotProduct a c • b - dotProduct a b • c := by
  ext i; fin_cases i <;> simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring
lemma dot_cross_swap (a b c : Space) :
    dotProduct a (crossProduct b c) = dotProduct b (crossProduct c a) := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
lemma eucNorm_cross_le (a b : Space) : eucNorm (crossProduct a b) ≤ eucNorm a * eucNorm b := by
  rw [← sq_le_sq₀ (eucNorm_nonneg _) (mul_nonneg (eucNorm_nonneg a) (eucNorm_nonneg b)),
    eucNorm_sq, mul_pow, eucNorm_sq, eucNorm_sq, lagrange_identity]
  nlinarith [sq_nonneg (dotProduct a b)]
noncomputable def orthoFrame (u : Space) (_hu : dotProduct u u = 1) : Space × Space :=
  let e : Space := if (u 0) ^ 2 ≤ (u 1) ^ 2 then ![1, 0, 0] else ![0, 1, 0]
  let w : Space := crossProduct u e
  let v₁ : Space := (eucNorm w)⁻¹ • w
  let v₂ : Space := crossProduct u v₁
  (v₁, v₂)
lemma orthoFrame_props {u : Space} (hu : dotProduct u u = 1) :
    dotProduct (orthoFrame u hu).1 (orthoFrame u hu).1 = 1 ∧
    dotProduct (orthoFrame u hu).2 (orthoFrame u hu).2 = 1 ∧
    dotProduct (orthoFrame u hu).1 (orthoFrame u hu).2 = 0 ∧
    dotProduct u (orthoFrame u hu).1 = 0 ∧
    dotProduct u (orthoFrame u hu).2 = 0 ∧
    crossProduct (orthoFrame u hu).1 (orthoFrame u hu).2 = u := by
  dsimp only [orthoFrame]
  set e : Space := if (u 0) ^ 2 ≤ (u 1) ^ 2 then ![1, 0, 0] else ![0, 1, 0]
  set w : Space := crossProduct u e
  have hw_pos : 0 < dotProduct w w := by
    rw [lagrange_identity, hu, one_mul]
    by_cases h : (u 0) ^ 2 ≤ (u 1) ^ 2
    · simp only [e, h, ↓reduceIte, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hu
      nlinarith
    · push Not at h
      simp only [e, not_le.mpr h, ↓reduceIte, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hu
      nlinarith
  have hw_ne : eucNorm w ≠ 0 := (Real.sqrt_pos.mpr hw_pos).ne'
  set v₁ : Space := (eucNorm w)⁻¹ • w
  set v₂ : Space := crossProduct u v₁
  have hv₁ : dotProduct v₁ v₁ = 1 := by
    simp only [v₁, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← eucNorm_sq w]
    field_simp [hw_ne]
  have huv₁ : dotProduct u v₁ = 0 := by
    simp only [v₁, dotProduct_smul, smul_eq_mul, w]
    rw [dotProduct_comm u (crossProduct u e), cross_dot_left, mul_zero]
  have huv₂ : dotProduct u v₂ = 0 := by
    simp only [v₂]
    rw [dotProduct_comm, cross_dot_left]
  have hv₁v₂ : dotProduct v₁ v₂ = 0 := by
    simp only [v₂]
    rw [dotProduct_comm, cross_dot_right]
  have hv₂ : dotProduct v₂ v₂ = 1 := by
    simp only [v₂, lagrange_identity, hu, hv₁, huv₁]; ring
  have hcr : crossProduct v₁ v₂ = u := by
    simp only [v₂, cross_cross, hv₁, one_smul]
    rw [dotProduct_comm v₁ u, huv₁, zero_smul, sub_zero]
  exact ⟨hv₁, hv₂, hv₁v₂, huv₁, huv₂, hcr⟩
noncomputable def frameEquiv (u : Space) (hu : dotProduct u u = 1) :
    Space ≃ₗ[ℝ] Space :=
  { toFun := fun c => c 0 • (orthoFrame u hu).1 + c 1 • (orthoFrame u hu).2 + c 2 • u
    invFun := fun x => ![dotProduct x (orthoFrame u hu).1, dotProduct x (orthoFrame u hu).2, dotProduct x u]
    left_inv := fun c => by
      rcases orthoFrame_props hu with ⟨h1, h2, h3, h4, h5, _⟩
      have h3' : dotProduct (orthoFrame u hu).2 (orthoFrame u hu).1 = 0 := by rw [dotProduct_comm]; exact h3
      have h4' : dotProduct (orthoFrame u hu).1 u = 0 := by rw [dotProduct_comm]; exact h4
      have h5' : dotProduct (orthoFrame u hu).2 u = 0 := by rw [dotProduct_comm]; exact h5
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          add_dotProduct, smul_dotProduct, smul_eq_mul,
          h1, h2, h3, h3', h4, h4', h5, h5', hu] <;> ring
    right_inv := fun x => by
      rcases orthoFrame_props hu with ⟨hv₁, hv₂, hv₁v₂, huv₁, huv₂, _⟩
      let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
        match j with
        | 0 => (orthoFrame u hu).1 i
        | 1 => (orthoFrame u hu).2 i
        | 2 => u i
      have hMM : Matrix.transpose M * M = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
        simp only [Matrix.transpose_apply]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq]
        · simpa [M, dotProduct, Fin.sum_univ_three] using hv₁
        · simpa [M, dotProduct, Fin.sum_univ_three] using hv₁v₂
        · rw [dotProduct_comm] at huv₁; simpa [M, dotProduct, Fin.sum_univ_three] using huv₁
        · rw [dotProduct_comm] at hv₁v₂; simpa [M, dotProduct, Fin.sum_univ_three] using hv₁v₂
        · simpa [M, dotProduct, Fin.sum_univ_three] using hv₂
        · rw [dotProduct_comm] at huv₂; simpa [M, dotProduct, Fin.sum_univ_three] using huv₂
        · simpa [M, dotProduct, Fin.sum_univ_three] using huv₁
        · simpa [M, dotProduct, Fin.sum_univ_three] using huv₂
        · simpa [M, dotProduct, Fin.sum_univ_three] using hu
      have hMM' : M * Matrix.transpose M = 1 := mul_eq_one_comm.mp hMM
      ext i
      have hrow : ∀ a : Fin 3,
          (orthoFrame u hu).1 i * (orthoFrame u hu).1 a +
          (orthoFrame u hu).2 i * (orthoFrame u hu).2 a + u i * u a =
          if i = a then 1 else 0 := fun a => by
        have hia := congrFun (congrFun hMM' i) a
        rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at hia
        change M i 0 * M a 0 + M i 1 * M a 1 + M i 2 * M a 2 = if i = a then 1 else 0 at hia
        exact hia
      have hsum : ∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) * x j = x i := by simp
      rw [← hsum]
      simp_rw [← hrow]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    map_add' := fun a b => by ext i; simp; ring
    map_smul' := fun r a => by ext i; simp; ring }
lemma frameEquiv_right_inv_eq {u : Space} (hu : dotProduct u u = 1) (x : Space) :
    dotProduct x (orthoFrame u hu).1 • (orthoFrame u hu).1 +
    dotProduct x (orthoFrame u hu).2 • (orthoFrame u hu).2 +
    dotProduct x u • u = x :=
  (frameEquiv u hu).right_inv x
lemma frameEquiv_preserves_volume (u : Space) (hu : dotProduct u u = 1) :
    MeasurePreserving (frameEquiv u hu) volume volume := by
  rcases orthoFrame_props hu with ⟨h1, h2, h3, h4, h5, _⟩
  have h3' : dotProduct (orthoFrame u hu).2 (orthoFrame u hu).1 = 0 := by rw [dotProduct_comm]; exact h3
  have h4' : dotProduct (orthoFrame u hu).1 u = 0 := by rw [dotProduct_comm]; exact h4
  have h5' : dotProduct (orthoFrame u hu).2 u = 0 := by rw [dotProduct_comm]; exact h5
  have hnorm : ∀ c : Space, dotProduct (frameEquiv u hu c) (frameEquiv u hu c) = dotProduct c c := by
    intro c
    change dotProduct (c 0 • (orthoFrame u hu).1 + c 1 • (orthoFrame u hu).2 + c 2 • u)
        (c 0 • (orthoFrame u hu).1 + c 1 • (orthoFrame u hu).2 + c 2 • u) = dotProduct c c
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h1, h2, h3, h3', h4, h4', h5, h5', hu]
    simp only [dotProduct, Fin.sum_univ_three]; ring
  let lie : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toLinearEquiv :=
        (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.trans
          ((frameEquiv u hu).trans (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv)
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        have hsq : ∀ v : Space, ∑ i : Fin 3, ‖v i‖ ^ 2 = dotProduct v v := fun v => by
          simp [dotProduct, sq, Real.norm_eq_abs, sq_abs]
        rw [hsq, hsq]; exact hnorm x.ofLp }
  have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hmp2 := lie.measurePreserving
  have hmp3 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  exact (hmp3.comp hmp2).comp hmp1
noncomputable def planeArea (u a : Space) (hu : dotProduct u u = 1) (S : Set Space) : ENNReal :=
  volume {z : Fin 2 → ℝ | a + z 0 • (orthoFrame u hu).1 + z 1 • (orthoFrame u hu).2 ∈ S}
lemma volume_plane_slab {u a : Space} (hu : dotProduct u u = 1)
    {S : Set Space} (hS : S ⊆ {p | dotProduct (p - a) u = 0}) {ε : ℝ} (hε : 0 < ε) :
    volume {x : Space | ∃ p ∈ S, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • u} =
      ENNReal.ofReal ε * planeArea u a hu S := by
  set v₁ := (orthoFrame u hu).1
  set v₂ := (orthoFrame u hu).2
  let S2 : Set (Fin 2 → ℝ) := {z | a + z 0 • v₁ + z 1 • v₂ ∈ S}
  let P3 : Set Space := {c | (fun i : Fin 2 => c i.castSucc) ∈ S2 ∧ c 2 ∈ Ioo (0 : ℝ) ε}
  have htrans : (fun x => x - a) ⁻¹' ((frameEquiv u hu) '' P3) =
      {x : Space | ∃ p ∈ S, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • u} := by
    ext x
    constructor
    · rintro ⟨c, ⟨hcS, hct⟩, hcx⟩
      refine ⟨a + c 0 • v₁ + c 1 • v₂, hcS, c 2, hct, ?_⟩
      have hsub : x - a = c 0 • v₁ + c 1 • v₂ + c 2 • u := hcx.symm
      ext i
      have hi := congrFun hsub i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    · rintro ⟨p, hpS, t, ht, rfl⟩
      have horth : dotProduct (p - a) u = 0 := hS hpS
      let c : Space := ![dotProduct (p - a) v₁, dotProduct (p - a) v₂, t]
      refine ⟨c, ⟨?_, ht⟩, ?_⟩
      · change a + dotProduct (p - a) v₁ • v₁ + dotProduct (p - a) v₂ • v₂ ∈ S
        have hrec := frameEquiv_right_inv_eq hu (p - a)
        rw [horth, zero_smul, add_zero] at hrec
        have : a + dotProduct (p - a) v₁ • v₁ + dotProduct (p - a) v₂ • v₂ = p := by
          ext i; have hi := congrFun hrec i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
        rwa [this]
      · change dotProduct (p - a) v₁ • v₁ + dotProduct (p - a) v₂ • v₂ + t • u = p + t • u - a
        have hrec := frameEquiv_right_inv_eq hu (p - a)
        rw [horth, zero_smul, add_zero] at hrec
        ext i; have hi := congrFun hrec i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have hmp := frameEquiv_preserves_volume u hu
  have hvol_eq : volume {x : Space | ∃ p ∈ S, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • u} = volume P3 := by
    rw [← htrans]
    have hshift : MeasurePreserving (fun x : Space => x - a) volume volume :=
      measurePreserving_sub_right volume a
    let eF : Space ≃ᵐ Space := (frameEquiv u hu).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have himg : volume ((frameEquiv u hu) '' P3) = volume P3 := by
      rw [show (frameEquiv u hu) '' P3 = eF.symm ⁻¹' P3 by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; simpa [eF] using hz
        · intro hy; exact ⟨(frameEquiv u hu).symm y, hy, (frameEquiv u hu).apply_symm_apply y⟩]
      exact hmp.symm.measure_preimage_equiv (f := eF.symm) P3
    rw [show (fun x => x - a) ⁻¹' ((frameEquiv u hu) '' P3) =
        (Homeomorph.subRight a).toMeasurableEquiv ⁻¹' ((frameEquiv u hu) '' P3) from rfl,
      hshift.measure_preimage_equiv, himg]
  rw [hvol_eq]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hme : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  have hpre : e ⁻¹' (Ioo (0 : ℝ) ε ×ˢ S2) = P3 := by
    ext c
    simp only [mem_preimage, mem_prod, P3, mem_ofPred_eq, e,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth, Fin.succAbove_last]
    exact and_comm
  rw [← hpre, hme.measure_preimage_equiv, Measure.prod_prod, Real.volume_Ioo, sub_zero]
  rfl
structure Tri where
  a : Space
  b : Space
  c : Space
def Tri.e1 (T : Tri) : Space := T.b - T.a
def Tri.e2 (T : Tri) : Space := T.c - T.a
def Tri.normal (T : Tri) : Space := crossProduct T.e1 T.e2
noncomputable def Tri.area (T : Tri) : ℝ := (1 / 2 : ℝ) * eucNorm T.normal
noncomputable def Tri.unitN (T : Tri) : Space := (eucNorm T.normal)⁻¹ • T.normal
lemma Tri.area_nonneg (T : Tri) : 0 ≤ T.area := mul_nonneg (by norm_num) (eucNorm_nonneg _)
lemma Tri.unitN_dot_self {T : Tri} (h : T.normal ≠ 0) : dotProduct T.unitN T.unitN = 1 := by
  unfold Tri.unitN
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← eucNorm_sq T.normal]
  field_simp [(eucNorm_pos h).ne']
def Tri.toSet (T : Tri) : Set Space :=
  {p | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ p = T.a + s • T.e1 + t • T.e2}
def Tri.toInt (T : Tri) : Set Space :=
  {p | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ p = T.a + s • T.e1 + t • T.e2}
def seg (u v : Space) : Set Space :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, p = u + t • (v - u)}
def Tri.edgeSet (T : Tri) : Set Space :=
  seg T.a T.b ∪ seg T.b T.c ∪ seg T.c T.a
lemma Tri.toSet_isCompact (T : Tri) : IsCompact T.toSet := by
  let Δ : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have hΔ : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ ?_
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨s, t⟩ ⟨hs, ht, hst⟩; exact ⟨⟨hs, by linarith⟩, ⟨ht, by linarith⟩⟩
  have heq : T.toSet = (fun q : ℝ × ℝ => T.a + q.1 • T.e1 + q.2 • T.e2) '' Δ := by
    ext p; constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩; exact ⟨(s, t), ⟨hs, ht, hst⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩; exact ⟨s, t, hs, ht, hst, rfl⟩
  rw [heq]
  exact hΔ.image (by fun_prop)
lemma Tri.toSet_subset_plane (T : Tri) :
    T.toSet ⊆ {p | dotProduct (p - T.a) T.normal = 0} := by
  rintro _ ⟨s, t, _, _, _, rfl⟩
  change dotProduct (T.a + s • T.e1 + t • T.e2 - T.a) (crossProduct T.e1 T.e2) = 0
  have : T.a + s • T.e1 + t • T.e2 - T.a = s • T.e1 + t • T.e2 := by abel
  rw [this, add_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_comm T.e1 _, cross_dot_left, dotProduct_comm T.e2 _, cross_dot_right]
  simp
lemma Tri.toSet_subset_unitPlane {T : Tri} :
    T.toSet ⊆ {p | dotProduct (p - T.a) T.unitN = 0} := by
  intro p hp
  change dotProduct (p - T.a) ((eucNorm T.normal)⁻¹ • T.normal) = 0
  rw [dotProduct_smul, smul_eq_mul,
    show dotProduct (p - T.a) T.normal = 0 from T.toSet_subset_plane hp, mul_zero]
lemma volume_plane_eq_zero {u a : Space} (hu : dotProduct u u = 1) :
    volume {p : Space | dotProduct (p - a) u = 0} = 0 := by
  let P0 : Set Space := {c | c 2 = 0}
  have hP0 : volume P0 = 0 := by
    have heq : P0 = Set.pi Set.univ (fun i : Fin 3 => if i = 2 then {(0 : ℝ)} else Set.univ) := by
      ext c; simp [P0, Set.mem_pi]
    rw [heq, MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 3)) (by simp)
  have htrans : (fun x => x - a) ⁻¹' ((frameEquiv u hu) '' P0) =
      {p : Space | dotProduct (p - a) u = 0} := by
    ext x
    constructor
    · rintro ⟨c, hc, hcx⟩
      have hsub : x - a = c 0 • (orthoFrame u hu).1 + c 1 • (orthoFrame u hu).2 + c 2 • u :=
        hcx.symm
      change dotProduct (x - a) u = 0
      rw [hsub, show c 2 = 0 from hc, zero_smul, add_zero, add_dotProduct, smul_dotProduct, smul_dotProduct]
      rcases orthoFrame_props hu with ⟨_, _, _, huv₁, huv₂, _⟩
      have h1 : dotProduct (orthoFrame u hu).1 u = 0 := by rw [dotProduct_comm]; exact huv₁
      have h2 : dotProduct (orthoFrame u hu).2 u = 0 := by rw [dotProduct_comm]; exact huv₂
      rw [h1, h2]; simp
    · intro hx
      refine ⟨![dotProduct (x - a) (orthoFrame u hu).1, dotProduct (x - a) (orthoFrame u hu).2, dotProduct (x - a) u], hx, ?_⟩
      exact frameEquiv_right_inv_eq hu (x - a)
  rw [← htrans]
  have hshift := measurePreserving_sub_right (volume : Measure Space) a
  have hmp := frameEquiv_preserves_volume u hu
  let eF : Space ≃ᵐ Space := (frameEquiv u hu).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  rw [show (fun x => x - a) ⁻¹' ((frameEquiv u hu) '' P0) =
      (Homeomorph.subRight a).toMeasurableEquiv ⁻¹' ((frameEquiv u hu) '' P0) from rfl,
    hshift.measure_preimage_equiv,
    show (frameEquiv u hu) '' P0 = eF.symm ⁻¹' P0 by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; simpa [eF] using hz
      · intro hy; exact ⟨(frameEquiv u hu).symm y, hy, (frameEquiv u hu).apply_symm_apply y⟩,
    hmp.symm.measure_preimage_equiv (f := eF.symm), hP0]
lemma Tri.volume_toSet_eq_zero (T : Tri) : volume T.toSet = 0 := by
  by_cases h : T.normal = 0
  ·
    have hex : ∃ u : Space, dotProduct u u = 1 ∧ dotProduct T.e1 u = 0 ∧ dotProduct T.e2 u = 0 := by
      have hcol : ∃ w : Space, w ≠ 0 ∧ (∃ α : ℝ, T.e1 = α • w) ∧ (∃ β : ℝ, T.e2 = β • w) := by
        by_cases h1 : T.e1 = 0
        · by_cases h2 : T.e2 = 0
          · exact ⟨![1, 0, 0], by intro hz; have := congrFun hz 0; simp at this,
              ⟨0, by simp [h1]⟩, ⟨0, by simp [h2]⟩⟩
          · exact ⟨T.e2, h2, ⟨0, by simp [h1]⟩, ⟨1, by simp⟩⟩
        · refine ⟨T.e1, h1, ⟨1, by simp⟩, ?_⟩
          have hlag := lagrange_identity T.e1 T.e2
          rw [show crossProduct T.e1 T.e2 = 0 from h] at hlag; simp [dotProduct] at hlag
          have hpos : 0 < dotProduct T.e1 T.e1 :=
            lt_of_le_of_ne (dotProduct_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp h1))
          refine ⟨dotProduct T.e1 T.e2 / dotProduct T.e1 T.e1, ?_⟩
          set d := T.e2 - (dotProduct T.e1 T.e2 / dotProduct T.e1 T.e1) • T.e1
          have hdp : dotProduct d d = 0 := by
            have h0 : dotProduct T.e1 d = 0 := by
              simp only [d, dotProduct_sub, dotProduct_smul, smul_eq_mul]
              field_simp [hpos.ne']; ring
            have he : dotProduct d d = dotProduct T.e2 T.e2 -
                dotProduct T.e1 T.e2 ^ 2 / dotProduct T.e1 T.e1 := by
              simp only [d, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, dotProduct_comm T.e2 T.e1]
              field_simp [hpos.ne']; ring
            rw [he]
            have : dotProduct T.e1 T.e1 * dotProduct T.e2 T.e2 - dotProduct T.e1 T.e2 ^ 2 = 0 := by
              simpa [dotProduct, Fin.sum_univ_three] using hlag.symm
            field_simp [hpos.ne']; linarith
          exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdp)
      obtain ⟨w, hw, ⟨α, hα⟩, ⟨β, hβ⟩⟩ := hcol
      let wn : Space := (eucNorm w)⁻¹ • w
      have hwn : dotProduct wn wn = 1 := by
        simp only [wn, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        rw [← eucNorm_sq w]; field_simp [(eucNorm_pos hw).ne']
      refine ⟨(orthoFrame wn hwn).1, (orthoFrame_props hwn).1, ?_, ?_⟩
      · rw [hα, smul_dotProduct, smul_eq_mul,
          show w = eucNorm w • wn by simp [wn, smul_smul, (eucNorm_pos hw).ne'],
          smul_dotProduct, smul_eq_mul]
        have h0 : dotProduct wn (orthoFrame wn hwn).1 = 0 := by
          have := (orthoFrame_props hwn).2.2.2.1; exact this
        rw [h0]; simp
      · rw [hβ, smul_dotProduct, smul_eq_mul,
          show w = eucNorm w • wn by simp [wn, smul_smul, (eucNorm_pos hw).ne'],
          smul_dotProduct, smul_eq_mul]
        have h0 : dotProduct wn (orthoFrame wn hwn).1 = 0 := by
          have := (orthoFrame_props hwn).2.2.2.1; exact this
        rw [h0]; simp
    obtain ⟨u, hu, h1, h2⟩ := hex
    refine measure_mono_null ?_ (volume_plane_eq_zero (a := T.a) hu)
    rintro _ ⟨s, t, _, _, _, rfl⟩
    change dotProduct (T.a + s • T.e1 + t • T.e2 - T.a) u = 0
    have : T.a + s • T.e1 + t • T.e2 - T.a = s • T.e1 + t • T.e2 := by abel
    rw [this, add_dotProduct, smul_dotProduct, smul_dotProduct, h1, h2]; simp
  · exact measure_mono_null T.toSet_subset_unitPlane (volume_plane_eq_zero (T.unitN_dot_self h))
lemma Tri.toSet_subset_edgeSet_of_normal_eq_zero {T : Tri} (h : T.normal = 0) :
    T.toSet ⊆ T.edgeSet := by
  rintro p ⟨s, t, hs, ht, hst, rfl⟩
  by_cases h1 : T.e1 = 0
  · refine Or.inr ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    have hb : T.b = T.a := sub_eq_zero.mp h1
    ext i; simp only [Tri.e1, Tri.e2, hb, sub_self, smul_zero, add_zero, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpos : 0 < dotProduct T.e1 T.e1 :=
    lt_of_le_of_ne (dotProduct_self_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp h1))
  have hlag := lagrange_identity T.e1 T.e2
  rw [show crossProduct T.e1 T.e2 = 0 from h] at hlag
  set α : ℝ := dotProduct T.e1 T.e2 / dotProduct T.e1 T.e1
  have he2 : T.e2 = α • T.e1 := by
    set d := T.e2 - α • T.e1
    have hdp : dotProduct d d = 0 := by
      have he : dotProduct d d = dotProduct T.e2 T.e2 -
          dotProduct T.e1 T.e2 ^ 2 / dotProduct T.e1 T.e1 := by
        simp only [d, α, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, dotProduct_comm T.e2 T.e1]
        field_simp [hpos.ne']; ring
      rw [he]
      have h0 : dotProduct T.e1 T.e1 * dotProduct T.e2 T.e2 - dotProduct T.e1 T.e2 ^ 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hlag.symm
      field_simp [hpos.ne']; linarith
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdp)
  have hpt : T.a + s • T.e1 + t • T.e2 = T.a + (s + t * α) • T.e1 := by
    rw [he2, smul_smul, add_assoc, ← add_smul]
  rw [hpt]
  by_cases hα0 : α ≤ 0
  ·
    by_cases hc : 0 ≤ s + t * α
    · exact Or.inl (Or.inl ⟨s + t * α, ⟨hc, by nlinarith⟩, rfl⟩)
    · have hneg : α < 0 := by nlinarith
      refine Or.inr ⟨1 - (s + t * α) / α, ⟨?_, ?_⟩, ?_⟩
      · have : (s + t * α) / α ≤ 1 := by
          rw [div_le_one_of_neg hneg]; nlinarith
        linarith
      · have : 0 ≤ (s + t * α) / α := div_nonneg_of_nonpos (by linarith) hneg.le
        linarith
      · simp only [show T.a - T.c = -T.e2 from by simp [Tri.e2], he2, smul_neg, smul_smul]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        have hce : T.c i = T.a i + α * T.e1 i := by
          have := congrFun he2 i; simp [Tri.e2] at this; linarith
        rw [hce]; field_simp [hneg.ne]; ring
  · push Not at hα0
    by_cases hα1 : α ≤ 1
    · exact Or.inl (Or.inl ⟨s + t * α, ⟨by nlinarith, by nlinarith⟩, rfl⟩)
    · push Not at hα1
      by_cases hle1 : s + t * α ≤ 1
      · exact Or.inl (Or.inl ⟨s + t * α, ⟨by nlinarith, hle1⟩, rfl⟩)
      · refine Or.inr ⟨1 - (s + t * α) / α, ⟨?_, ?_⟩, ?_⟩
        · have : (s + t * α) / α ≤ 1 := (div_le_one hα0).mpr (by nlinarith)
          linarith
        · have : 0 ≤ (s + t * α) / α := div_nonneg (by nlinarith) hα0.le
          linarith
        · have hce : ∀ i, T.c i = T.a i + α * T.e1 i := fun i => by
            have := congrFun he2 i; simp [Tri.e2] at this; linarith
          ext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hce i]
          field_simp [hα0.ne']; ring
lemma Tri.planeArea_toSet {T : Tri} (h : T.normal ≠ 0) {u a : Space}
    (hu : dotProduct u u = 1) (hpar : u = T.unitN ∨ u = -T.unitN)
    (hplane : dotProduct (T.a - a) u = 0) :
    planeArea u a hu T.toSet = ENNReal.ofReal T.area := by
  set v₁ := (orthoFrame u hu).1
  set v₂ := (orthoFrame u hu).2
  rcases orthoFrame_props hu with ⟨hv₁, hv₂, hv₁v₂, huv₁, huv₂, hcr⟩
  have h1u : dotProduct T.e1 u = 0 := by
    have h0 : dotProduct T.e1 T.normal = 0 := by
      rw [dotProduct_comm]; exact cross_dot_left T.e1 T.e2
    rcases hpar with rfl | rfl <;> simp [Tri.unitN, dotProduct_smul, h0]
  have h2u : dotProduct T.e2 u = 0 := by
    have h0 : dotProduct T.e2 T.normal = 0 := by
      rw [dotProduct_comm]; exact cross_dot_right T.e1 T.e2
    rcases hpar with rfl | rfl <;> simp [Tri.unitN, dotProduct_smul, h0]
  let p0 : Fin 2 → ℝ := ![dotProduct (T.a - a) v₁, dotProduct (T.a - a) v₂]
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    ![![dotProduct T.e1 v₁, dotProduct T.e2 v₁],
      ![dotProduct T.e1 v₂, dotProduct T.e2 v₂]]
  let Δ : Set (Fin 2 → ℝ) := {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}
  have hΔ_vol : volume Δ = ENNReal.ofReal (1 / 2) := by
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
    have hme := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    have hpre : e ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} = Δ := by
      ext q; simp [e, Δ]
    rw [← hpre, hme.measure_preimage_equiv]
    have hms : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
      (isClosed_le continuous_const continuous_fst).measurableSet.inter
        ((isClosed_le continuous_const continuous_snd).measurableSet.inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet)
    rw [Measure.volume_eq_prod, Measure.prod_apply hms]
    have hsec : ∀ s : ℝ, volume {t : ℝ | 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1} =
        if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - s) else 0 := by
      intro s
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · simp only [hs, ↓reduceIte]
        have : {t : ℝ | 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1} = Icc (0 : ℝ) (1 - s) := by
          ext t; simp only [mem_ofPred_eq, mem_Icc]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨hs.1, h1, by linarith⟩⟩
        rw [this, Real.volume_Icc, sub_zero]
      · simp only [hs, ↓reduceIte]
        have : {t : ℝ | 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1} = ∅ := by
          ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro ⟨h0, ht, hst⟩; exact hs ⟨h0, by linarith⟩
        rw [this, measure_empty]
    simp_rw [show ∀ s : ℝ, Prod.mk s ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
        {t : ℝ | 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1} from fun _ => rfl, hsec]
    rw [show (fun s : ℝ => if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - s) else 0) =
        (Icc (0 : ℝ) 1).indicator (fun s => ENNReal.ofReal (1 - s)) from by
      ext s; simp [Set.indicator]]
    rw [lintegral_indicator measurableSet_Icc]
    have hint1 : IntegrableOn (fun s : ℝ => 1 - s) (Icc (0 : ℝ) 1) volume :=
      (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
    have hnn1 : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun s : ℝ => 1 - s) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact sub_nonneg.mpr hs.2
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 hnn1]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [intervalIntegral.integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
    simp; norm_num
  have hdet : |A.det| = eucNorm T.normal := by
    have hrec_e1 : T.e1 = dotProduct T.e1 v₁ • v₁ + dotProduct T.e1 v₂ • v₂ := by
      have hrec := frameEquiv_right_inv_eq hu T.e1
      rw [h1u, zero_smul, add_zero] at hrec; exact hrec.symm
    have hrec_e2 : T.e2 = dotProduct T.e2 v₁ • v₁ + dotProduct T.e2 v₂ • v₂ := by
      have hrec := frameEquiv_right_inv_eq hu T.e2
      rw [h2u, zero_smul, add_zero] at hrec; exact hrec.symm
    have hcross_eq : T.normal = A.det • u := by
      change crossProduct T.e1 T.e2 = A.det • u
      rw [hrec_e1, hrec_e2]
      have hdet_eq : A.det = dotProduct T.e1 v₁ * dotProduct T.e2 v₂ -
          dotProduct T.e2 v₁ * dotProduct T.e1 v₂ := by
        rw [Matrix.det_fin_two]; simp [A]
      rw [hdet_eq]
      have hlin : crossProduct (dotProduct T.e1 v₁ • v₁ + dotProduct T.e1 v₂ • v₂)
          (dotProduct T.e2 v₁ • v₁ + dotProduct T.e2 v₂ • v₂) =
          (dotProduct T.e1 v₁ * dotProduct T.e2 v₂ - dotProduct T.e2 v₁ * dotProduct T.e1 v₂) •
            crossProduct v₁ v₂ := by
        ext i; fin_cases i <;> simp [crossProduct] <;> ring
      rw [hlin, hcr]
    have := congrArg eucNorm hcross_eq
    rw [eucNorm_smul, show eucNorm u = 1 by unfold eucNorm; rw [hu]; simp, mul_one] at this
    exact this.symm
  have hset : {z : Fin 2 → ℝ | a + z 0 • v₁ + z 1 • v₂ ∈ T.toSet} =
      (fun z => z + p0) '' (Matrix.toLin' A '' Δ) := by
    have hrec_a : T.a - a = dotProduct (T.a - a) v₁ • v₁ + dotProduct (T.a - a) v₂ • v₂ := by
      have hrec := frameEquiv_right_inv_eq hu (T.a - a)
      rw [hplane, zero_smul, add_zero] at hrec; exact hrec.symm
    have hrec_e1 : T.e1 = dotProduct T.e1 v₁ • v₁ + dotProduct T.e1 v₂ • v₂ := by
      have hrec := frameEquiv_right_inv_eq hu T.e1
      rw [h1u, zero_smul, add_zero] at hrec; exact hrec.symm
    have hrec_e2 : T.e2 = dotProduct T.e2 v₁ • v₁ + dotProduct T.e2 v₂ • v₂ := by
      have hrec := frameEquiv_right_inv_eq hu T.e2
      rw [h2u, zero_smul, add_zero] at hrec; exact hrec.symm
    ext z
    constructor
    · rintro ⟨s, t, hs, ht, hst, hz⟩
      refine ⟨Matrix.toLin' A ![s, t], ⟨![s, t], ⟨hs, ht, hst⟩, rfl⟩, ?_⟩
      have hdiff : z 0 • v₁ + z 1 • v₂ =
          (dotProduct (T.a - a) v₁ + s * dotProduct T.e1 v₁ + t * dotProduct T.e2 v₁) • v₁ +
          (dotProduct (T.a - a) v₂ + s * dotProduct T.e1 v₂ + t * dotProduct T.e2 v₂) • v₂ := by
        have h1 : z 0 • v₁ + z 1 • v₂ = (T.a - a) + s • T.e1 + t • T.e2 := by
          ext i; have hi := congrFun hz i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
        rw [h1]
        conv_lhs => rw [hrec_a, hrec_e1, hrec_e2]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      ext i
      have hi1 := congrArg (fun w => dotProduct w v₁) hdiff
      have hi2 := congrArg (fun w => dotProduct w v₂) hdiff
      have hv₂v₁ : dotProduct v₂ v₁ = 0 := by rw [dotProduct_comm]; exact hv₁v₂
      have hv1' : dotProduct v₁ v₁ = 1 := hv₁
      have hv2' : dotProduct v₂ v₂ = 1 := hv₂
      have hv12' : dotProduct v₁ v₂ = 0 := hv₁v₂
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hv1', hv2', hv12', hv₂v₁,
        mul_one, mul_zero, add_zero, zero_add] at hi1 hi2
      fin_cases i
      · have h0 : (Matrix.toLin' A ![s, t] + p0) 0 =
            s * dotProduct T.e1 v₁ + t * dotProduct T.e2 v₁ + dotProduct (T.a - a) v₁ := by
          simp only [Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_zero]
          change (∑ k : Fin 2, A 0 k * ![s, t] k) + dotProduct (T.a - a) v₁ = _
          rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        exact (by rw [h0]; linarith : (Matrix.toLin' A ![s, t] + p0) 0 = z 0)
      · have h1 : (Matrix.toLin' A ![s, t] + p0) 1 =
            s * dotProduct T.e1 v₂ + t * dotProduct T.e2 v₂ + dotProduct (T.a - a) v₂ := by
          simp only [Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_one]
          change (∑ k : Fin 2, A 1 k * ![s, t] k) + dotProduct (T.a - a) v₂ = _
          rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        exact (by rw [h1]; linarith : (Matrix.toLin' A ![s, t] + p0) 1 = z 1)
    · rintro ⟨_, ⟨q, ⟨h0, h1, h01⟩, rfl⟩, rfl⟩
      refine ⟨q 0, q 1, h0, h1, h01, ?_⟩
      have hq0 : (Matrix.toLin' A q + p0) 0 =
          q 0 * dotProduct T.e1 v₁ + q 1 * dotProduct T.e2 v₁ + dotProduct (T.a - a) v₁ := by
        simp only [Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_zero]
        change (∑ k : Fin 2, A 0 k * q k) + dotProduct (T.a - a) v₁ = _
        rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hq1 : (Matrix.toLin' A q + p0) 1 =
          q 0 * dotProduct T.e1 v₂ + q 1 * dotProduct T.e2 v₂ + dotProduct (T.a - a) v₂ := by
        simp only [Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_one]
        change (∑ k : Fin 2, A 1 k * q k) + dotProduct (T.a - a) v₂ = _
        rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      dsimp only; rw [hq0, hq1]
      conv_rhs => rw [hrec_e1, hrec_e2]
      have hta : T.a = a + dotProduct (T.a - a) v₁ • v₁ + dotProduct (T.a - a) v₂ • v₂ := by
        ext i; have hi := congrFun hrec_a i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
      conv_rhs => rw [hta]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold planeArea
  change volume {z : Fin 2 → ℝ | a + z 0 • v₁ + z 1 • v₂ ∈ T.toSet} = ENNReal.ofReal T.area
  rw [hset]
  have hsh : volume ((fun z => z + p0) '' (Matrix.toLin' A '' Δ)) = volume (Matrix.toLin' A '' Δ) := by
    rw [show (fun z => z + p0) '' (Matrix.toLin' A '' Δ) =
        (Homeomorph.subRight p0).toMeasurableEquiv ⁻¹' (Matrix.toLin' A '' Δ) by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨z - p0, hz, by abel⟩]
    exact (measurePreserving_sub_right volume p0).measure_preimage_equiv _
  rw [hsh, Measure.addHaar_image_linearMap, LinearMap.det_toLin', hdet, hΔ_vol,
    ← ENNReal.ofReal_mul (eucNorm_nonneg _)]
  congr 1; unfold Tri.area; ring
lemma volume_seg_tube_le (u v : Space) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    volume (seg u v + eucBall ε) ≤
      ENNReal.ofReal (32 * Real.pi / 3 * (eucNorm (v - u) + 2) * ε ^ 2) := by
  let L := eucNorm (v - u)
  let N : ℕ := ⌈L / ε⌉₊
  have hsub : seg u v + eucBall ε ⊆
      ⋃ k ∈ Finset.range (N + 1), (fun x => x + (u + ((k : ℝ) / max N 1) • (v - u))) '' eucBall (2 * ε) := by
    rintro _ ⟨p, ⟨t, ⟨ht0, ht1⟩, rfl⟩, w, hw, rfl⟩
    let k : ℕ := if N = 0 then 0 else ⌊t * N⌋₊
    have hk_mem : k ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]
      by_cases hN : N = 0
      · simp [k, hN]
      · simp only [k, hN, ↓reduceIte]
        have : ⌊t * N⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith)
        omega
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk_mem, ?_⟩⟩
    let pk := u + ((k : ℝ) / max N 1) • (v - u)
    refine ⟨u + t • (v - u) + w - pk, ?_, by ext i; simp [pk]⟩
    have hdiff_t : |t - (k : ℝ) / max N 1| * L ≤ ε := by
      by_cases hN : N = 0
      · have hL0 : L = 0 := by
          have hle0 : L / ε ≤ 0 := Nat.ceil_eq_zero.mp hN
          have hLnn : 0 ≤ L := eucNorm_nonneg _
          have hLle : L ≤ 0 := by
            rw [div_nonpos_iff] at hle0
            rcases hle0 with ⟨_, h2⟩ | ⟨h1, _⟩
            · linarith
            · exact h1
          exact le_antisymm hLle hLnn
        simp [k, hN, hL0, hε.le]
      · have hNpos : 0 < (N : ℝ) := by positivity
        have hmax : (↑(max N 1) : ℝ) = N := by
          exact_mod_cast max_eq_left (Nat.one_le_iff_ne_zero.mpr hN)
        simp only [k, hN, ↓reduceIte, hmax]
        have hfl1 : (⌊t * N⌋₊ : ℝ) ≤ t * N := Nat.floor_le (by positivity)
        have hfl2 : t * N < (⌊t * N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have htd : |t - (⌊t * N⌋₊ : ℝ) / N| ≤ 1 / N := by
          rw [abs_le]; constructor
          · have : (⌊t * N⌋₊ : ℝ) / N ≤ t := (div_le_iff₀ hNpos).mpr hfl1
            linarith [div_pos one_pos hNpos]
          · have : t - (⌊t * N⌋₊ : ℝ) / N < 1 / N := by
              rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hNpos]; linarith
            linarith
        have hLN : L ≤ N * ε := (div_le_iff₀ hε).mp (Nat.le_ceil (L / ε))
        have hmul := mul_le_mul htd hLN (eucNorm_nonneg _) (by positivity)
        have hsimp : (1 / (N : ℝ)) * ((N : ℝ) * ε) = ε := by field_simp [hNpos.ne']
        exact hmul.trans_eq hsimp
    have hnorm_lt : eucNorm (u + t • (v - u) + w - pk) < 2 * ε := by
      have heq : u + t • (v - u) + w - pk = (t - (k : ℝ) / max N 1) • (v - u) + w := by
        dsimp [pk]; ext i; simp; ring
      rw [heq]
      have hw_lt : eucNorm w < ε := by
        have := Real.sqrt_lt_sqrt (dotProduct_self_nonneg w) hw
        rwa [Real.sqrt_sq hε.le] at this
      calc eucNorm ((t - (k : ℝ) / max N 1) • (v - u) + w)
          ≤ eucNorm ((t - (k : ℝ) / max N 1) • (v - u)) + eucNorm w := eucNorm_add_le _ _
        _ = |t - (k : ℝ) / max N 1| * L + eucNorm w := by rw [eucNorm_smul]
        _ < ε + ε := by linarith
        _ = 2 * ε := by ring
    change dotProduct (u + t • (v - u) + w - pk) (u + t • (v - u) + w - pk) < (2 * ε) ^ 2
    rw [← eucNorm_sq]
    exact sq_lt_sq' (by linarith [eucNorm_nonneg (u + t • (v - u) + w - pk)]) hnorm_lt
  calc volume (seg u v + eucBall ε)
      ≤ ∑ k ∈ Finset.range (N + 1),
          volume ((fun x => x + (u + ((k : ℝ) / max N 1) • (v - u))) '' eucBall (2 * ε)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = (N + 1 : ENNReal) * volume (eucBall (2 * ε)) := by
        have htr : ∀ c : Space, volume ((fun x => x + c) '' eucBall (2 * ε)) = volume (eucBall (2 * ε)) := by
          intro c
          rw [show (fun x => x + c) '' eucBall (2 * ε) =
              (Homeomorph.subRight c).toMeasurableEquiv ⁻¹' eucBall (2 * ε) by
            ext x; constructor
            · rintro ⟨y, hy, rfl⟩; simpa using hy
            · intro hx; exact ⟨x - c, hx, by abel⟩]
          exact (measurePreserving_sub_right volume c).measure_preimage_equiv _
        simp_rw [htr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_cast
    _ = ENNReal.ofReal (((N : ℝ) + 1) * (4 * Real.pi / 3 * (2 * ε) ^ 3)) := by
        rw [volume_eucBall (by linarith), show (N + 1 : ENNReal) = ENNReal.ofReal ((N : ℝ) + 1) by
          simp [ENNReal.ofReal_add, ENNReal.ofReal_natCast],
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (32 * Real.pi / 3 * (L + 2) * ε ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hN_le : (N : ℝ) ≤ L / ε + 1 := by
          exact (Nat.ceil_lt_add_one (div_nonneg (eucNorm_nonneg _) hε.le)).le
        have hN1 : ((N : ℝ) + 1) * ε ≤ L + 2 := by
          have := mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) + 1 ≤ L / ε + 2) hε.le
          have hsimp : (L / ε + 2) * ε = L + 2 * ε := by field_simp [hε.ne']
          linarith
        have hprod := mul_le_mul_of_nonneg_right hN1 (by positivity : 0 ≤ 32 * Real.pi / 3 * ε ^ 2)
        linarith
lemma sum_rpow_three_halves_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) :
    ∑ j ∈ s, a j ^ (3 / 2 : ℝ) ≤ (∑ j ∈ s, a j) ^ (3 / 2 : ℝ) := by
  have hS : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha
  have hsqrt_le : ∀ j ∈ s, Real.sqrt (a j) ≤ Real.sqrt (∑ k ∈ s, a k) := fun j hj =>
    Real.sqrt_le_sqrt (Finset.single_le_sum ha hj)
  have hrew : ∀ x : ℝ, 0 ≤ x → x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    intro x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx (by norm_num)]
    norm_num
  rw [hrew _ hS]
  calc ∑ j ∈ s, a j ^ (3 / 2 : ℝ)
      = ∑ j ∈ s, a j * Real.sqrt (a j) := Finset.sum_congr rfl fun j hj => hrew _ (ha j hj)
    _ ≤ ∑ j ∈ s, a j * Real.sqrt (∑ k ∈ s, a k) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hsqrt_le j hj) (ha j hj)
    _ = (∑ j ∈ s, a j) * Real.sqrt (∑ k ∈ s, a k) := (Finset.sum_mul _ _ _).symm
lemma int_level_jump_sum (a b : ℤ) (K : ℕ) (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ K) :
    (∑ k ∈ Finset.Icc 1 K,
      ((if (k : ℤ) ≤ a ∧ b < (k : ℤ) then (1 : ℝ) else 0) +
       (if (k : ℤ) ≤ b ∧ a < (k : ℤ) then (1 : ℝ) else 0) +
       (if a ≤ -(k : ℤ) ∧ -(k : ℤ) < b then (1 : ℝ) else 0) +
       (if b ≤ -(k : ℤ) ∧ -(k : ℤ) < a then (1 : ℝ) else 0))) = |(a - b : ℝ)| := by
  have haux : ∀ (x y : ℤ), x.natAbs ≤ K → y.natAbs ≤ K → y ≤ x →
      (∑ k ∈ Finset.Icc 1 K,
        ((if (k : ℤ) ≤ x ∧ y < (k : ℤ) then (1 : ℝ) else 0) +
         (if y ≤ -(k : ℤ) ∧ -(k : ℤ) < x then (1 : ℝ) else 0))) = (x - y : ℝ) := by
    intro x y hx hy hyx
    have h1 : ∀ k ∈ Finset.Icc 1 K,
        ((if (k : ℤ) ≤ x ∧ y < (k : ℤ) then (1 : ℝ) else 0) +
         (if y ≤ -(k : ℤ) ∧ -(k : ℤ) < x then (1 : ℝ) else 0)) =
        ((if (k : ℤ) ≤ max x 0 ∧ max y 0 < (k : ℤ) then (1 : ℝ) else 0) +
         (if (k : ℤ) ≤ max (-y) 0 ∧ max (-x) 0 < (k : ℤ) then (1 : ℝ) else 0)) := by
      intro k hk
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      congr 1
      · refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨le_max_of_le_left h1, max_lt h2 (by omega)⟩,
          fun ⟨h1, h2⟩ => ⟨by rcases le_max_iff.mp h1 with h | h; exact h; omega,
            lt_of_le_of_lt (le_max_left _ _) h2⟩⟩ rfl rfl
      · refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨le_max_of_le_left (by omega), max_lt (by omega) (by omega)⟩,
          fun ⟨h1, h2⟩ => ⟨by rcases le_max_iff.mp h1 with h | h; omega; omega,
            by have := lt_of_le_of_lt (le_max_left _ _) h2; omega⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have hcount : ∀ p q : ℕ, p ≤ q → q ≤ K →
        (∑ k ∈ Finset.Icc 1 K, if (k : ℤ) ≤ (q : ℤ) ∧ (p : ℤ) < (k : ℤ) then (1 : ℝ) else 0) =
          ((q : ℝ) - (p : ℝ)) := by
      intro p q hpq hqK
      have hset : (Finset.Icc 1 K).filter (fun k : ℕ => (k : ℤ) ≤ q ∧ (p : ℤ) < k) =
          Finset.Icc (p + 1) q := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [Finset.sum_boole, hset, Nat.card_Icc]
      have : q + 1 - (p + 1) = q - p := by omega
      rw [this, Nat.cast_sub hpq]
    have hx_le : (max x 0).toNat ≤ K := by omega
    have hy_le : (max y 0).toNat ≤ K := by omega
    have hnx_le : (max (-x) 0).toNat ≤ K := by omega
    have hny_le : (max (-y) 0).toNat ≤ K := by omega
    have he1 := hcount (max y 0).toNat (max x 0).toNat (by omega) hx_le
    have he2 := hcount (max (-x) 0).toNat (max (-y) 0).toNat (by omega) hny_le
    have hs1 : (∑ k ∈ Finset.Icc 1 K, if (k : ℤ) ≤ max x 0 ∧ max y 0 < (k : ℤ) then (1 : ℝ) else 0) =
        ((max x 0 : ℤ) : ℝ) - ((max y 0 : ℤ) : ℝ) := by
      rw [show ((max x 0 : ℤ) : ℝ) = ((max x 0).toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg (le_max_right x 0)).symm,
          show ((max y 0 : ℤ) : ℝ) = ((max y 0).toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg (le_max_right y 0)).symm,
          ← he1]
      refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
      omega
    have hs2 : (∑ k ∈ Finset.Icc 1 K, if (k : ℤ) ≤ max (-y) 0 ∧ max (-x) 0 < (k : ℤ) then (1 : ℝ) else 0) =
        ((max (-y) 0 : ℤ) : ℝ) - ((max (-x) 0 : ℤ) : ℝ) := by
      rw [show ((max (-y) 0 : ℤ) : ℝ) = ((max (-y) 0).toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg (le_max_right (-y) 0)).symm,
          show ((max (-x) 0 : ℤ) : ℝ) = ((max (-x) 0).toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg (le_max_right (-x) 0)).symm,
          ← he2]
      refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
      omega
    rw [hs1, hs2]
    have : (max x 0 - max y 0) + (max (-y) 0 - max (-x) 0) = x - y := by omega
    exact_mod_cast this
  rcases le_total b a with hba | hab
  · have hzero : ∀ k ∈ Finset.Icc 1 K,
        (if (k : ℤ) ≤ b ∧ a < (k : ℤ) then (1 : ℝ) else 0) = 0 ∧
        (if a ≤ -(k : ℤ) ∧ -(k : ℤ) < b then (1 : ℝ) else 0) = 0 := by
      intro k _; constructor <;> (rw [if_neg]; omega)
    rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr hba)]
    calc _ = ∑ k ∈ Finset.Icc 1 K,
              ((if (k : ℤ) ≤ a ∧ b < (k : ℤ) then (1 : ℝ) else 0) +
               (if b ≤ -(k : ℤ) ∧ -(k : ℤ) < a then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun k hk => by rw [(hzero k hk).1, (hzero k hk).2]; ring
      _ = (a - b : ℝ) := haux a b ha hb hba
  · have hzero : ∀ k ∈ Finset.Icc 1 K,
        (if (k : ℤ) ≤ a ∧ b < (k : ℤ) then (1 : ℝ) else 0) = 0 ∧
        (if b ≤ -(k : ℤ) ∧ -(k : ℤ) < a then (1 : ℝ) else 0) = 0 := by
      intro k _; constructor <;> (rw [if_neg]; omega)
    rw [abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr hab)]
    calc _ = ∑ k ∈ Finset.Icc 1 K,
              ((if (k : ℤ) ≤ b ∧ a < (k : ℤ) then (1 : ℝ) else 0) +
               (if a ≤ -(k : ℤ) ∧ -(k : ℤ) < b then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun k hk => by rw [(hzero k hk).1, (hzero k hk).2]; ring
      _ = (b - a : ℝ) := haux b a hb ha hab
      _ = -(a - b : ℝ) := by ring
lemma plane_inter_subset_seg {u₁ a₁ u₂ a₂ : Space}
    (hu₁ : dotProduct u₁ u₁ = 1) (hu₂ : dotProduct u₂ u₂ = 1)
    (hnp : crossProduct u₁ u₂ ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    ∃ p q : Space,
      {x : Space | dotProduct (x - a₁) u₁ = 0 ∧ dotProduct (x - a₂) u₂ = 0 ∧ eucNorm x ≤ R} ⊆
        seg p q := by
  let d : Space := crossProduct u₁ u₂
  have hd_pos : 0 < dotProduct d d :=
    lt_of_le_of_ne (dotProduct_self_nonneg d) (Ne.symm (mt dotProduct_self_eq_zero.mp hnp))
  let c₁ := dotProduct a₁ u₁
  let c₂ := dotProduct a₂ u₂
  let x₀ : Space := (dotProduct d d)⁻¹ •
    crossProduct (c₁ • u₂ - c₂ • u₁) d
  have hx₀1 : dotProduct (x₀ - a₁) u₁ = 0 := by
    have : dotProduct x₀ u₁ = c₁ := by
      have hd_eq : dotProduct d d = 1 - dotProduct u₁ u₂ ^ 2 := by
        simpa [d, hu₁, hu₂] using lagrange_identity u₁ u₂
      have hnum : dotProduct (crossProduct (c₁ • u₂ - c₂ • u₁) d) u₁ =
          c₁ * (1 - dotProduct u₁ u₂ ^ 2) := by
        have h1 : u₁ 0 * u₁ 0 + u₁ 1 * u₁ 1 + u₁ 2 * u₁ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three] using hu₁
        have h2 : u₂ 0 * u₂ 0 + u₂ 1 * u₂ 1 + u₂ 2 * u₂ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three] using hu₂
        have : dotProduct (crossProduct (c₁ • u₂ - c₂ • u₁) d) u₁ =
            c₁ * ((u₁ 0 * u₁ 0 + u₁ 1 * u₁ 1 + u₁ 2 * u₁ 2) * (u₂ 0 * u₂ 0 + u₂ 1 * u₂ 1 + u₂ 2 * u₂ 2) -
              (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2) ^ 2) := by
          simp [d, crossProduct, dotProduct, Fin.sum_univ_three]; ring
        rw [this, h1, h2]; simp [dotProduct, Fin.sum_univ_three]
      simp only [x₀, smul_dotProduct, smul_eq_mul, hnum, hd_eq]
      have h1m : 1 - dotProduct u₁ u₂ ^ 2 ≠ 0 := by rw [← hd_eq]; exact hd_pos.ne'
      field_simp [h1m]
    rw [sub_dotProduct, this]; simp [c₁]
  have hx₀2 : dotProduct (x₀ - a₂) u₂ = 0 := by
    have : dotProduct x₀ u₂ = c₂ := by
      have hd_eq : dotProduct d d = 1 - dotProduct u₁ u₂ ^ 2 := by
        simpa [d, hu₁, hu₂] using lagrange_identity u₁ u₂
      have hnum : dotProduct (crossProduct (c₁ • u₂ - c₂ • u₁) d) u₂ =
          c₂ * (1 - dotProduct u₁ u₂ ^ 2) := by
        have h1 : u₁ 0 * u₁ 0 + u₁ 1 * u₁ 1 + u₁ 2 * u₁ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three] using hu₁
        have h2 : u₂ 0 * u₂ 0 + u₂ 1 * u₂ 1 + u₂ 2 * u₂ 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three] using hu₂
        have : dotProduct (crossProduct (c₁ • u₂ - c₂ • u₁) d) u₂ =
            c₂ * ((u₁ 0 * u₁ 0 + u₁ 1 * u₁ 1 + u₁ 2 * u₁ 2) * (u₂ 0 * u₂ 0 + u₂ 1 * u₂ 1 + u₂ 2 * u₂ 2) -
              (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + u₁ 2 * u₂ 2) ^ 2) := by
          simp [d, crossProduct, dotProduct, Fin.sum_univ_three]; ring
        rw [this, h1, h2]; simp [dotProduct, Fin.sum_univ_three]
      simp only [x₀, smul_dotProduct, smul_eq_mul, hnum, hd_eq]
      have h1m : 1 - dotProduct u₁ u₂ ^ 2 ≠ 0 := by rw [← hd_eq]; exact hd_pos.ne'
      field_simp [h1m]
    rw [sub_dotProduct, this]; simp [c₂]
  have hdn : 0 < eucNorm d := eucNorm_pos hnp
  let ud : Space := (eucNorm d)⁻¹ • d
  have hud1 : dotProduct ud ud = 1 := by
    simp only [ud, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← eucNorm_sq d]; field_simp [hdn.ne']
  let L : ℝ := R + eucNorm x₀
  refine ⟨x₀ - L • ud, x₀ + L • ud, ?_⟩
  rintro x ⟨h1, h2, hxR⟩
  have hdu1 : dotProduct (x - x₀) u₁ = 0 := by
    have : x - x₀ = (x - a₁) - (x₀ - a₁) := by abel
    rw [this, sub_dotProduct, h1, hx₀1, sub_self]
  have hdu2 : dotProduct (x - x₀) u₂ = 0 := by
    have : x - x₀ = (x - a₂) - (x₀ - a₂) := by abel
    rw [this, sub_dotProduct, h2, hx₀2, sub_self]
  have hpar : x - x₀ = dotProduct (x - x₀) ud • ud := by
    have hw_c : crossProduct (x - x₀) d = 0 := by
      change crossProduct (x - x₀) (crossProduct u₁ u₂) = 0
      rw [cross_cross, hdu2, hdu1]; simp
    have hc0 : crossProduct (x - x₀) ud = 0 := by
      have heq : crossProduct (x - x₀) ud = (eucNorm d)⁻¹ • crossProduct (x - x₀) d := by
        ext i; fin_cases i <;> simp [ud, crossProduct] <;> ring
      rw [heq, hw_c, smul_zero]
    have hcc := congrArg (crossProduct ud) hc0
    have hcz : crossProduct ud 0 = 0 := by ext i; fin_cases i <;> simp [crossProduct]
    rw [cross_cross, hcz, hud1, one_smul, dotProduct_comm ud (x - x₀)] at hcc
    exact sub_eq_zero.mp hcc
  set s := dotProduct (x - x₀) ud
  have hs_abs : |s| ≤ L := by
    have h1s : |s| = eucNorm (x - x₀) := by
      have := congrArg eucNorm hpar
      rw [eucNorm_smul, show eucNorm ud = 1 by unfold eucNorm; rw [hud1]; simp, mul_one] at this
      exact this.symm
    have h2s : eucNorm (x - x₀) ≤ eucNorm x + eucNorm x₀ := by
      have : x - x₀ = x + (-1 : ℝ) • x₀ := by ext i; simp; ring
      rw [this]
      calc eucNorm (x + (-1 : ℝ) • x₀) ≤ eucNorm x + eucNorm ((-1 : ℝ) • x₀) := eucNorm_add_le _ _
        _ = eucNorm x + eucNorm x₀ := by rw [eucNorm_smul]; simp
    linarith
  have hLpos : 0 < L ∨ L = 0 := (lt_or_eq_of_le (add_nonneg hR (eucNorm_nonneg x₀))).imp_right Eq.symm
  rcases hLpos with hLp | hL0
  · refine ⟨(s + L) / (2 * L), ⟨div_nonneg (by linarith [(abs_le.mp hs_abs).1]) (by linarith), by
        rw [div_le_one (by linarith)]; linarith [(abs_le.mp hs_abs).2]⟩, ?_⟩
    have hsub : x₀ + L • ud - (x₀ - L • ud) = (2 * L) • ud := by ext i; simp; ring
    have hmul_eq : (s + L) / (2 * L) * (2 * L) = s + L := div_mul_cancel₀ _ (by linarith)
    rw [hsub]
    rw [show ((s + L) / (2 * L)) • (2 * L) • ud = ((s + L) / (2 * L) * (2 * L)) • ud from
      smul_smul _ _ _, hmul_eq]
    ext i
    have hi := congrFun hpar i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · have hs0 : s = 0 := abs_nonpos_iff.mp (hs_abs.trans hL0.le)
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have : x = x₀ := by
      have := hpar; rw [hs0, zero_smul] at this; exact sub_eq_zero.mp this
    simp [this, hL0]
lemma unit_cross_eq_zero_iff {u v : Space} (hu : dotProduct u u = 1) (hv : dotProduct v v = 1) :
    crossProduct u v = 0 ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hlag := lagrange_identity u v
    rw [h, hu, hv] at hlag
    simp only [dotProduct, Fin.sum_univ_three, Pi.zero_apply, mul_zero, add_zero, one_mul] at hlag
    have hd : dotProduct u v = 1 ∨ dotProduct u v = -1 := by
      have : dotProduct u v ^ 2 = 1 := by
        simp only [dotProduct, Fin.sum_univ_three]; linarith
      exact sq_eq_one_iff.mp this
    rcases hd with h1 | hm1
    · left
      have : dotProduct (u - v) (u - v) = 0 := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hv, dotProduct_comm v u, h1]; ring
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp this)
    · right
      have : dotProduct (u + v) (u + v) = 0 := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, hu, hv, dotProduct_comm v u, hm1]; ring
      exact eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.mp this)
  · rintro (rfl | rfl) <;> (ext i; fin_cases i <;> simp [crossProduct] <;> ring)
lemma Tri.exists_ball_subset_toSet_of_not_edge {T : Tri} (h : T.normal ≠ 0) {p : Space}
    (hp : p ∈ T.toSet) (hne : p ∉ T.edgeSet) :
    ∃ η > 0, ∀ q : Space, dotProduct (q - T.a) T.unitN = 0 → eucNorm (q - p) < η → q ∈ T.toSet := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  have hs0 : 0 < s := by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · exfalso; apply hne; right
      refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
      ext i; simp [Tri.e2]; ring
    · exact hpos
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exfalso; apply hne; left; left
      refine ⟨s, ⟨hs, by linarith⟩, ?_⟩
      simp [Tri.e1]
    · exact hpos
  have hst1 : s + t < 1 := by
    rcases eq_or_lt_of_le hst with heq | hlt
    · exfalso; apply hne; left; right
      refine ⟨t, ⟨ht, by linarith⟩, ?_⟩
      ext i; simp [Tri.e1, Tri.e2]
      have : s = 1 - t := by linarith
      rw [this]; ring
    · exact hlt
  have hu := T.unitN_dot_self h
  have hcross_ne : dotProduct (crossProduct T.e1 T.e2) T.unitN ≠ 0 := by
    change dotProduct T.normal ((eucNorm T.normal)⁻¹ • T.normal) ≠ 0
    rw [dotProduct_smul, smul_eq_mul, ← eucNorm_sq T.normal]
    have hpos := eucNorm_pos h
    have : (eucNorm T.normal)⁻¹ * eucNorm T.normal ^ 2 = eucNorm T.normal := by field_simp [hpos.ne']
    rw [this]; exact hpos.ne'
  let c := dotProduct (crossProduct T.e1 T.e2) T.unitN
  let α (q : Space) : ℝ := dotProduct (crossProduct (q - T.a) T.e2) T.unitN / c
  let β (q : Space) : ℝ := dotProduct (crossProduct T.e1 (q - T.a)) T.unitN / c
  have hlin : ∀ q : Space, dotProduct (q - T.a) T.unitN = 0 →
      q = T.a + α q • T.e1 + β q • T.e2 := by
    intro q hq
    let w := q - T.a - α q • T.e1 - β q • T.e2
    have hw_u : dotProduct w T.unitN = 0 := by
      have h1u : dotProduct T.e1 T.unitN = 0 := by
        unfold Tri.unitN; rw [dotProduct_smul, smul_eq_mul]
        rw [show dotProduct T.e1 T.normal = 0 by rw [dotProduct_comm]; exact cross_dot_left T.e1 T.e2, mul_zero]
      have h2u : dotProduct T.e2 T.unitN = 0 := by
        unfold Tri.unitN; rw [dotProduct_smul, smul_eq_mul]
        rw [show dotProduct T.e2 T.normal = 0 by rw [dotProduct_comm]; exact cross_dot_right T.e1 T.e2, mul_zero]
      simp [w, sub_dotProduct, smul_dotProduct, hq, h1u, h2u]
    have hw_e1 : dotProduct (crossProduct w T.e2) T.unitN = 0 := by
      have hlin' : dotProduct (crossProduct w T.e2) T.unitN =
          dotProduct (crossProduct (q - T.a) T.e2) T.unitN - α q * c := by
        simp [w, c, crossProduct, dotProduct, Fin.sum_univ_three]; ring
      rw [hlin']; dsimp [α]
      have hc_ne : c ≠ 0 := hcross_ne
      field_simp [hc_ne]; ring
    have hw_e2 : dotProduct (crossProduct T.e1 w) T.unitN = 0 := by
      have hlin' : dotProduct (crossProduct T.e1 w) T.unitN =
          dotProduct (crossProduct T.e1 (q - T.a)) T.unitN - β q * c := by
        simp [w, c, crossProduct, dotProduct, Fin.sum_univ_three]; ring
      rw [hlin']; dsimp [β]
      have hc_ne : c ≠ 0 := hcross_ne
      field_simp [hc_ne]; ring
    have hdet0 : ∀ x : Space, dotProduct x T.unitN = 0 →
        dotProduct (crossProduct x T.e2) T.unitN = 0 →
        dotProduct (crossProduct T.e1 x) T.unitN = 0 → x = 0 := by
      intro x hxu hx1 hx2
      have hM : dotProduct (crossProduct T.e1 T.e2) T.unitN ≠ 0 := hcross_ne
      let N : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
        ![crossProduct T.e2 T.unitN, crossProduct T.unitN T.e1, T.unitN] i j
      have hNx : Matrix.mulVec N x = 0 := by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.mulVec, N, Matrix.cons_val_zero, Pi.zero_apply]
          have : dotProduct (crossProduct T.e2 T.unitN) x = dotProduct (crossProduct x T.e2) T.unitN := by
            simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
          exact this.trans hx1
        · simp only [Fin.mk_one, Matrix.mulVec, N, Matrix.cons_val_one, Pi.zero_apply]
          have : dotProduct (crossProduct T.unitN T.e1) x = dotProduct (crossProduct T.e1 x) T.unitN := by
            simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
          exact this.trans hx2
        · simp only [Fin.reduceFinMk, Matrix.mulVec, N, Matrix.cons_val, Pi.zero_apply]
          rw [dotProduct_comm]; exact hxu
      have hdetN : N.det ≠ 0 := by
        have : N.det = dotProduct T.unitN T.unitN * dotProduct (crossProduct T.e1 T.e2) T.unitN := by
          rw [Matrix.det_fin_three]; simp [N, crossProduct, dotProduct, Fin.sum_univ_three]; ring
        rw [this, hu, one_mul]; exact hM
      have hadj : N.det • x = 0 := by
        have h1 : Matrix.mulVec (Matrix.adjugate N * N) x = Matrix.mulVec (Matrix.adjugate N) (Matrix.mulVec N x) :=
          (Matrix.mulVec_mulVec x (Matrix.adjugate N) N).symm
        rw [Matrix.adjugate_mul, hNx, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        exact h1
      exact (smul_eq_zero.mp hadj).resolve_left hdetN
    have hw0 := hdet0 w hw_u hw_e1 hw_e2
    ext i; have hi := congrFun hw0 i; simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
  have hαp : α (T.a + s • T.e1 + t • T.e2) = s := by
    have hlin' : dotProduct (crossProduct (T.a + s • T.e1 + t • T.e2 - T.a) T.e2) T.unitN = s * c := by
      simp [c, crossProduct, dotProduct, Fin.sum_univ_three]; ring
    dsimp [α]; rw [hlin']; exact mul_div_cancel_right₀ s hcross_ne
  have hβp : β (T.a + s • T.e1 + t • T.e2) = t := by
    have hlin' : dotProduct (crossProduct T.e1 (T.a + s • T.e1 + t • T.e2 - T.a)) T.unitN = t * c := by
      simp [c, crossProduct, dotProduct, Fin.sum_univ_three]; ring
    dsimp [β]; rw [hlin']; exact mul_div_cancel_right₀ t hcross_ne
  have hα_cont : Continuous α := by
    have : α = fun q : Space => ((q 1 - T.a 1) * T.e2 2 - (q 2 - T.a 2) * T.e2 1) * T.unitN 0 / c +
        ((q 2 - T.a 2) * T.e2 0 - (q 0 - T.a 0) * T.e2 2) * T.unitN 1 / c +
        ((q 0 - T.a 0) * T.e2 1 - (q 1 - T.a 1) * T.e2 0) * T.unitN 2 / c := funext fun q => by
      simp [α, crossProduct, dotProduct, Fin.sum_univ_three]; ring
    rw [this]; fun_prop
  have hβ_cont : Continuous β := by
    have : β = fun q : Space => (T.e1 1 * (q 2 - T.a 2) - T.e1 2 * (q 1 - T.a 1)) * T.unitN 0 / c +
        (T.e1 2 * (q 0 - T.a 0) - T.e1 0 * (q 2 - T.a 2)) * T.unitN 1 / c +
        (T.e1 0 * (q 1 - T.a 1) - T.e1 1 * (q 0 - T.a 0)) * T.unitN 2 / c := funext fun q => by
      simp [β, crossProduct, dotProduct, Fin.sum_univ_three]; ring
    rw [this]; fun_prop
  let V : Set Space := {q | 0 < α q ∧ 0 < β q ∧ α q + β q < 1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const hα_cont).inter
      ((isOpen_lt continuous_const hβ_cont).inter
        (isOpen_lt (hα_cont.add hβ_cont) continuous_const))
  have hpV : T.a + s • T.e1 + t • T.e2 ∈ V := ⟨by rwa [hαp], by rwa [hβp], by rwa [hαp, hβp]⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hV_open _ hpV
  refine ⟨η, hη, fun q hqp hqd => ?_⟩
  have hqV : q ∈ V := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (pi_norm_le_eucNorm _).trans_lt hqd)
  exact ⟨α q, β q, hqV.1.le, hqV.2.1.le, hqV.2.2.le, hlin q hqp⟩
lemma exists_closest_point {K : Set Space} (hK : IsCompact K) (hne : K.Nonempty) (x : Space) :
    ∃ z ∈ K, ∀ y ∈ K, eucNorm (x - z) ≤ eucNorm (x - y) := by
  have hc : ContinuousOn (fun y : Space => eucNorm (x - y)) K := by
    have : Continuous (fun y : Space => Real.sqrt (dotProduct (x - y) (x - y))) := by
      have hd : Continuous (fun y : Space => ∑ i : Fin 3, (x i - y i) * (x i - y i)) := by fun_prop
      exact hd.sqrt
    exact this.continuousOn
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hc
  exact ⟨z, hz, fun y hy => hmin hy⟩
open scoped Classical in
set_option maxHeartbeats 800000 in
theorem polyhedral_isoperimetric {m : ℕ} (T : Fin m → Tri) (w : Space → ℤ)
    (R : ℝ) (hR : 0 ≤ R) (K : ℕ)
    (hw_loc : ∀ x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ, ∃ δ > 0, ∀ y, eucNorm (y - x) < δ → w y = w x)
    (hw_supp : ∀ x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ, R < eucNorm x → w x = 0)
    (hw_bd : ∀ x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ, (w x).natAbs ≤ K)
    (hw_jump : ∀ (i₀ : Fin m), (T i₀).normal ≠ 0 → ∀ p : Space,
      dotProduct (p - (T i₀).a) (T i₀).unitN = 0 →
      (∀ i : Fin m, p ∉ (T i).edgeSet) →
      (∀ j : Fin m, (T j).normal ≠ 0 →
        crossProduct (T i₀).unitN (T j).unitN = 0 →
        dotProduct (p - (T j).a) (T j).unitN = 0 →
        dotProduct ((T j).a - (T i₀).a) (T i₀).unitN = 0) →
      (∀ j : Fin m, (T j).normal ≠ 0 →
        crossProduct (T i₀).unitN (T j).unitN ≠ 0 →
        dotProduct (p - (T j).a) (T j).unitN ≠ 0) →
      ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        p + δ • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ ∧
        p - δ • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ ∧
        |(w (p + δ • (T i₀).unitN) - w (p - δ • (T i₀).unitN) : ℝ)| ≤
          ((Finset.univ.filter fun i : Fin m => p ∈ (T i).toSet).card : ℝ)) :
    (∑ k ∈ Finset.Icc 1 K,
      ((volume {x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ | (k : ℤ) ≤ w x}).toReal +
       (volume {x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ | w x ≤ -(k : ℤ)}).toReal)) ^ 2 ≤
      (∑ i : Fin m, (T i).area) ^ 3 / (36 * Real.pi) := by
  classical
  set S : Set Space := ⋃ i : Fin m, (T i).toSet
  set U : Set Space := Sᶜ
  have hS_compact : IsCompact S := isCompact_iUnion fun i => (T i).toSet_isCompact
  have hU_open : IsOpen U := hS_compact.isClosed.isOpen_compl
  have hS_null : volume S = 0 :=
    measure_iUnion_null fun i => (T i).volume_toSet_eq_zero
  let R' : ℝ := R + 1 + ∑ i : Fin m, (eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c)
  have hR'_nonneg : 0 ≤ R' := by
    have : 0 ≤ ∑ i : Fin m, (eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c) :=
      Finset.sum_nonneg fun i _ => by linarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
    linarith
  have hS_le_R' : ∀ x ∈ S, eucNorm x ≤ R' := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hxi
    have htri : eucNorm ((T i).a + s • (T i).e1 + t • (T i).e2) ≤
        eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c := by
      have heq : (T i).a + s • (T i).e1 + t • (T i).e2 =
          (1 - s - t) • (T i).a + s • (T i).b + t • (T i).c := by
        ext j; simp [Tri.e1, Tri.e2]; ring
      rw [heq]
      calc eucNorm ((1 - s - t) • (T i).a + s • (T i).b + t • (T i).c)
          ≤ eucNorm ((1 - s - t) • (T i).a + s • (T i).b) + eucNorm (t • (T i).c) := eucNorm_add_le _ _
        _ ≤ eucNorm ((1 - s - t) • (T i).a) + eucNorm (s • (T i).b) + eucNorm (t • (T i).c) := by
            linarith [eucNorm_add_le ((1 - s - t) • (T i).a) (s • (T i).b)]
        _ = (1 - s - t) * eucNorm (T i).a + s * eucNorm (T i).b + t * eucNorm (T i).c := by
            simp [eucNorm_smul, abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ 1 - s - t)]
        _ ≤ eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c := by
            nlinarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
    have hle := Finset.single_le_sum (f := fun j : Fin m => eucNorm (T j).a + eucNorm (T j).b + eucNorm (T j).c)
      (fun j _ => by linarith [eucNorm_nonneg (T j).a, eucNorm_nonneg (T j).b, eucNorm_nonneg (T j).c])
      (Finset.mem_univ i)
    linarith
  have hw_supp' : ∀ x ∈ U, R' < eucNorm x → w x = 0 := fun x hxU hgt =>
    hw_supp x hxU (by
      have : 0 ≤ ∑ i : Fin m, (eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c) :=
        Finset.sum_nonneg fun i _ => by linarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
      linarith)
  let Ωp (k : ℕ) : Set Space := {x ∈ U | (k : ℤ) ≤ w x}
  let Ωn (k : ℕ) : Set Space := {x ∈ U | w x ≤ -(k : ℤ)}
  have hΩp_open : ∀ k, IsOpen (Ωp k) := fun k => by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hx⟩
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    obtain ⟨δ₂, hδ₂, hloc⟩ := hw_loc x hxU
    refine ⟨Metric.ball x (min δ₁ (δ₂ / 2)), fun y hy => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hδ₁ (by linarith))⟩
    refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hy), ?_⟩
    have hd : eucNorm (y - x) < δ₂ := by
      have h1 : ‖y - x‖ < δ₂ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hy
      linarith [eucNorm_le_two_pi_norm (y - x)]
    rw [hloc y hd]; exact hx
  have hΩn_open : ∀ k, IsOpen (Ωn k) := fun k => by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hx⟩
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    obtain ⟨δ₂, hδ₂, hloc⟩ := hw_loc x hxU
    refine ⟨Metric.ball x (min δ₁ (δ₂ / 2)), fun y hy => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (lt_min hδ₁ (by linarith))⟩
    refine ⟨hball (Metric.ball_subset_ball (min_le_left _ _) hy), ?_⟩
    have hd : eucNorm (y - x) < δ₂ := by
      have h1 : ‖y - x‖ < δ₂ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hy
      linarith [eucNorm_le_two_pi_norm (y - x)]
    rw [hloc y hd]; exact hx
  have hΩp_bdd : ∀ k ∈ Finset.Icc 1 K, Bornology.IsBounded (Ωp k) := fun k hk => by
    refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := R')).subset ?_
    rintro x ⟨hxU, hxw⟩
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hle : eucNorm x ≤ R' := by
      by_contra hgt; push Not at hgt
      have := hw_supp' x hxU hgt; omega
    simpa [Metric.mem_closedBall, dist_zero_right] using (pi_norm_le_eucNorm x).trans hle
  have hΩn_bdd : ∀ k ∈ Finset.Icc 1 K, Bornology.IsBounded (Ωn k) := fun k hk => by
    refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := R')).subset ?_
    rintro x ⟨hxU, hxw⟩
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hle : eucNorm x ≤ R' := by
      by_contra hgt; push Not at hgt
      have := hw_supp' x hxU hgt; omega
    simpa [Metric.mem_closedBall, dist_zero_right] using (pi_norm_le_eucNorm x).trans hle
  let nondegIdx : Finset (Fin m) := Finset.univ.filter fun i => (T i).normal ≠ 0
  let samePlane (i j : Fin m) : Prop :=
    (T i).normal ≠ 0 ∧ (T j).normal ≠ 0 ∧
    crossProduct (T i).unitN (T j).unitN = 0 ∧
    dotProduct ((T j).a - (T i).a) (T i).unitN = 0
  have hsp_refl : ∀ i ∈ nondegIdx, samePlane i i := fun i hi => by
    have h := (Finset.mem_filter.mp hi).2
    exact ⟨h, h, (unit_cross_eq_zero_iff ((T i).unitN_dot_self h) ((T i).unitN_dot_self h)).mpr (Or.inl rfl),
      by simp⟩
  have hsp_symm : ∀ i j, samePlane i j → samePlane j i := by
    rintro i j ⟨hi, hj, hcr, hoff⟩
    have hpar := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hi) ((T j).unitN_dot_self hj)).mp hcr
    refine ⟨hj, hi, ?_, ?_⟩
    · exact (unit_cross_eq_zero_iff ((T j).unitN_dot_self hj) ((T i).unitN_dot_self hi)).mpr
        (hpar.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by rw [h]; simp)))
    · have hsub : (T i).a - (T j).a = -((T j).a - (T i).a) := by abel
      rw [hsub]
      rcases hpar with h | h
      · rw [← h, neg_dotProduct, hoff, neg_zero]
      · rw [show (T j).unitN = -(T i).unitN by rw [h]; simp, neg_dotProduct, dotProduct_neg, neg_neg, hoff]
  have hsp_trans : ∀ i j l, samePlane i j → samePlane j l → samePlane i l := by
    rintro i j l ⟨hi, hj, hcr1, hoff1⟩ ⟨_, hl, hcr2, hoff2⟩
    have hp1 := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hi) ((T j).unitN_dot_self hj)).mp hcr1
    have hp2 := (unit_cross_eq_zero_iff ((T j).unitN_dot_self hj) ((T l).unitN_dot_self hl)).mp hcr2
    refine ⟨hi, hl, ?_, ?_⟩
    · refine (unit_cross_eq_zero_iff ((T i).unitN_dot_self hi) ((T l).unitN_dot_self hl)).mpr ?_
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
      · exact Or.inr (by rw [h1, h2])
      · exact Or.inl (by rw [h1, h2]; simp)
    · have hsub : (T l).a - (T i).a = ((T l).a - (T j).a) + ((T j).a - (T i).a) := by abel
      rw [hsub, add_dotProduct, hoff1, add_zero]
      rcases hp1 with h1 | h1
      · rw [h1, hoff2]
      · rw [h1, dotProduct_neg, hoff2, neg_zero]
  let rep (i : Fin m) : Fin m :=
    if h : (T i).normal ≠ 0 then
      (nondegIdx.filter (samePlane i)).min' ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, hsp_refl i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)⟩⟩
    else i
  have hrep_sp : ∀ i ∈ nondegIdx, samePlane i (rep i) := fun i hi => by
    have h := (Finset.mem_filter.mp hi).2
    have hdef : rep i = (nondegIdx.filter (samePlane i)).min' ⟨i, Finset.mem_filter.mpr
        ⟨hi, hsp_refl i hi⟩⟩ := dif_pos h
    have hmem : rep i ∈ nondegIdx.filter (samePlane i) := by
      rw [hdef]; exact Finset.min'_mem _ _
    exact (Finset.mem_filter.mp hmem).2
  have hrep_mem : ∀ i ∈ nondegIdx, rep i ∈ nondegIdx := fun i hi => by
    have h := (Finset.mem_filter.mp hi).2
    have hdef : rep i = (nondegIdx.filter (samePlane i)).min' ⟨i, Finset.mem_filter.mpr
        ⟨hi, hsp_refl i hi⟩⟩ := dif_pos h
    have hmem : rep i ∈ nondegIdx.filter (samePlane i) := by
      rw [hdef]; exact Finset.min'_mem _ _
    exact (Finset.mem_filter.mp hmem).1
  have hrep_eq : ∀ i j, samePlane i j → rep i = rep j := by
    intro i j hij
    have hi : i ∈ nondegIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij.1⟩
    have hj : j ∈ nondegIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.2.1⟩
    have hset : nondegIdx.filter (samePlane i) = nondegIdx.filter (samePlane j) := by
      ext l; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hl, h⟩ => ⟨hl, hsp_trans j i l (hsp_symm i j hij) h⟩,
             fun ⟨hl, h⟩ => ⟨hl, hsp_trans i j l hij h⟩⟩
    have h1 : rep i = (nondegIdx.filter (samePlane i)).min' ⟨i, Finset.mem_filter.mpr ⟨hi, hsp_refl i hi⟩⟩ := dif_pos hij.1
    have h2 : rep j = (nondegIdx.filter (samePlane j)).min' ⟨j, Finset.mem_filter.mpr ⟨hj, hsp_refl j hj⟩⟩ := dif_pos hij.2.1
    rw [h1, h2]; congr 1
  let planes : Finset (Fin m) := nondegIdx.image rep
  have hplane_nd : ∀ r ∈ planes, (T r).normal ≠ 0 := fun r hr => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp (hrep_mem j hj)).2
  have hplane_hu : ∀ r ∈ planes, dotProduct (T r).unitN (T r).unitN = 1 := fun r hr =>
    (T r).unitN_dot_self (hplane_nd r hr)
  have hplane_fix : ∀ r ∈ planes, rep r = r := fun r hr => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    exact hrep_eq (rep j) j (hsp_symm j (rep j) (hrep_sp j hj))
  let edgeSegs : Finset (Space × Space) :=
    Finset.univ.biUnion fun i : Fin m =>
      {((T i).a, (T i).b), ((T i).b, (T i).c), ((T i).c, (T i).a)}
  let interSeg (p : Fin m × Fin m) : Finset (Space × Space) :=
    if h : (T p.1).normal ≠ 0 ∧ (T p.2).normal ≠ 0 ∧
        crossProduct (T p.1).unitN (T p.2).unitN ≠ 0 then
      let ex := plane_inter_subset_seg ((T p.1).unitN_dot_self h.1)
        ((T p.2).unitN_dot_self h.2.1) h.2.2 hR'_nonneg (a₁ := (T p.1).a) (a₂ := (T p.2).a)
      {(Classical.choose ex, Classical.choose (Classical.choose_spec ex))}
    else ∅
  let allSegs : Finset (Space × Space) :=
    edgeSegs ∪ (Finset.univ : Finset (Fin m × Fin m)).biUnion interSeg
  let badSet : Set Space := ⋃ sg ∈ allSegs, seg sg.1 sg.2
  have hbad_compact : IsCompact badSet := by
    refine Finset.isCompact_biUnion allSegs fun sg _ => ?_
    have heq : seg sg.1 sg.2 = (fun t : ℝ => sg.1 + t • (sg.2 - sg.1)) '' Icc (0 : ℝ) 1 := by
      ext x; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
    rw [heq]; exact isCompact_Icc.image (by fun_prop)
  have hedge_sub_bad : ∀ i : Fin m, (T i).edgeSet ⊆ badSet := by
    intro i x hx
    simp only [badSet, mem_iUnion]
    rcases hx with (hx | hx) | hx
    · exact ⟨((T i).a, (T i).b), Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩), hx⟩
    · exact ⟨((T i).b, (T i).c), Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩), hx⟩
    · exact ⟨((T i).c, (T i).a), Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩), hx⟩
  have hdeg_sub_bad : ∀ i : Fin m, (T i).normal = 0 → (T i).toSet ⊆ badSet := fun i h =>
    ((T i).toSet_subset_edgeSet_of_normal_eq_zero h).trans (hedge_sub_bad i)
  have hinter_sub_bad : ∀ i j : Fin m, (T i).normal ≠ 0 → (T j).normal ≠ 0 →
      crossProduct (T i).unitN (T j).unitN ≠ 0 →
      ∀ x : Space, dotProduct (x - (T i).a) (T i).unitN = 0 →
        dotProduct (x - (T j).a) (T j).unitN = 0 → eucNorm x ≤ R' → x ∈ badSet := by
    intro i j hi hj hnp x h1 h2 hxR
    let hcond : (T i).normal ≠ 0 ∧ (T j).normal ≠ 0 ∧
        crossProduct (T i).unitN (T j).unitN ≠ 0 := ⟨hi, hj, hnp⟩
    have hex := plane_inter_subset_seg ((T i).unitN_dot_self hi)
      ((T j).unitN_dot_self hj) hnp hR'_nonneg (a₁ := (T i).a) (a₂ := (T j).a)
    have hmem_seg : x ∈ seg (Classical.choose hex) (Classical.choose (Classical.choose_spec hex)) :=
      Classical.choose_spec (Classical.choose_spec hex) ⟨h1, h2, hxR⟩
    simp only [badSet, mem_iUnion]
    refine ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩), hmem_seg⟩
    rw [show interSeg (i, j) = {(Classical.choose hex, Classical.choose (Classical.choose_spec hex))} from dif_pos hcond]
    exact Finset.mem_singleton_self _
  let Cbad : ℝ := ∑ sg ∈ allSegs, (32 * Real.pi / 3 * (eucNorm (sg.2 - sg.1) + 2))
  have hCbad_nn : 0 ≤ Cbad := Finset.sum_nonneg fun sg _ => by
    have := eucNorm_nonneg (sg.2 - sg.1); positivity
  have hbad_vol : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      volume (badSet + eucBall ε) ≤ ENNReal.ofReal (Cbad * ε ^ 2) := by
    intro ε hε hε1
    have hsub : badSet + eucBall ε ⊆ ⋃ sg ∈ allSegs, (seg sg.1 sg.2 + eucBall ε) := by
      rintro _ ⟨x, hx, v, hv, rfl⟩
      simp only [badSet, mem_iUnion] at hx ⊢
      obtain ⟨sg, hsg, hxsg⟩ := hx
      exact ⟨sg, hsg, x, hxsg, v, hv, rfl⟩
    calc volume (badSet + eucBall ε)
        ≤ ∑ sg ∈ allSegs, volume (seg sg.1 sg.2 + eucBall ε) :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ sg ∈ allSegs, ENNReal.ofReal (32 * Real.pi / 3 * (eucNorm (sg.2 - sg.1) + 2) * ε ^ 2) :=
          Finset.sum_le_sum fun sg _ => volume_seg_tube_le sg.1 sg.2 hε hε1
      _ = ENNReal.ofReal (Cbad * ε ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun sg _ => by
            have := eucNorm_nonneg (sg.2 - sg.1); positivity)]
          congr 1; simp [Cbad, Finset.sum_mul]
  have hgood_plane : ∀ p ∈ S, p ∉ badSet →
      ∃ r ∈ planes, dotProduct (p - (T r).a) (T r).unitN = 0 ∧
      (∀ i : Fin m, p ∈ (T i).toSet → (T i).normal ≠ 0 ∧ rep i = r) ∧
      (∀ δ₀ > 0, True) ∧
      (∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        p + δ • (T r).unitN ∈ U ∧ p - δ • (T r).unitN ∈ U ∧
        |(w (p + δ • (T r).unitN) - w (p - δ • (T r).unitN) : ℝ)| ≤
          ((Finset.univ.filter fun i : Fin m => p ∈ (T i).toSet).card : ℝ)) := by
    intro p hpS hpnB
    obtain ⟨i₀, hpi₀⟩ := mem_iUnion.mp hpS
    have hi₀_nd : (T i₀).normal ≠ 0 := by
      intro h0; exact hpnB (hdeg_sub_bad i₀ h0 hpi₀)
    have hi₀_mem : i₀ ∈ nondegIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_nd⟩
    let r := rep i₀
    have hr_mem : r ∈ planes := Finset.mem_image_of_mem rep hi₀_mem
    have hsp_i₀r : samePlane i₀ r := hrep_sp i₀ hi₀_mem
    have hr_nd : (T r).normal ≠ 0 := hsp_i₀r.2.1
    have hp_r : dotProduct (p - (T r).a) (T r).unitN = 0 := by
      have hp0 := (T i₀).toSet_subset_unitPlane hpi₀
      have hpar := (unit_cross_eq_zero_iff ((T i₀).unitN_dot_self hi₀_nd) ((T r).unitN_dot_self hr_nd)).mp hsp_i₀r.2.2.1
      have hsub : p - (T r).a = (p - (T i₀).a) - ((T r).a - (T i₀).a) := by abel
      rw [hsub, sub_dotProduct]
      rcases hpar with h | h
      · rw [← h, hp0, hsp_i₀r.2.2.2, sub_self]
      · rw [show (T r).unitN = -(T i₀).unitN by rw [h]; simp, dotProduct_neg, dotProduct_neg,
          hp0, hsp_i₀r.2.2.2]; simp
    have hrep_all : ∀ i : Fin m, p ∈ (T i).toSet → (T i).normal ≠ 0 ∧ rep i = r := by
      intro i hpi
      have hind : (T i).normal ≠ 0 := by intro h0; exact hpnB (hdeg_sub_bad i h0 hpi)
      refine ⟨hind, ?_⟩
      have hpi_plane := (T i).toSet_subset_unitPlane hpi
      by_cases hcr : crossProduct (T i).unitN (T r).unitN = 0
      · have hpar := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hind) ((T r).unitN_dot_self hr_nd)).mp hcr
        have hoff : dotProduct ((T r).a - (T i).a) (T i).unitN = 0 := by
          have hsub : (T r).a - (T i).a = (p - (T i).a) - (p - (T r).a) := by abel
          rw [hsub, sub_dotProduct, hpi_plane, zero_sub]
          rcases hpar with h | h
          · rw [h, hp_r, neg_zero]
          · rw [show (T i).unitN = -(T r).unitN by rw [h], dotProduct_neg, hp_r, neg_zero, neg_zero]
        have hsp_ir : samePlane i r := ⟨hind, hr_nd, hcr, hoff⟩
        have hr_eq : rep r = r := hplane_fix r hr_mem
        rw [hrep_eq i r hsp_ir, hr_eq]
      · exfalso
        exact hpnB (hinter_sub_bad i r hind hr_nd hcr p hpi_plane hp_r (hS_le_R' p hpS))
    have hjump := hw_jump r hr_nd p hp_r
      (fun i hpe => hpnB (hedge_sub_bad i hpe))
      (fun j hj hcr hjp => by
        have hpar := (unit_cross_eq_zero_iff ((T r).unitN_dot_self hr_nd) ((T j).unitN_dot_self hj)).mp hcr
        have hsub : (T j).a - (T r).a = (p - (T r).a) - (p - (T j).a) := by abel
        rw [hsub, sub_dotProduct, hp_r, zero_sub]
        rcases hpar with h | h
        · rw [h, hjp, neg_zero]
        · rw [h, dotProduct_neg, hjp, neg_zero, neg_zero])
      (fun j hj hcr hjp => hpnB (hinter_sub_bad r j hr_nd hj hcr p hp_r hjp (hS_le_R' p hpS)))
    exact ⟨r, hr_mem, hp_r, hrep_all, fun _ _ => trivial, hjump⟩
  have hlocal_sheet : ∀ r ∈ planes, ∀ p : Space,
      dotProduct (p - (T r).a) (T r).unitN = 0 → p ∈ S → p ∉ badSet →
      ∃ η > 0,
        (∀ q : Space, dotProduct (q - (T r).a) (T r).unitN = 0 → eucNorm (q - p) < η →
          q ∈ S ∧ q ∉ badSet ∧
          (∀ i : Fin m, (q ∈ (T i).toSet ↔ p ∈ (T i).toSet)) ∧
          (∀ δ ∈ Ioo (0 : ℝ) η,
            q + δ • (T r).unitN ∈ U ∧ q - δ • (T r).unitN ∈ U ∧
            w (q + δ • (T r).unitN) = w (p + (η / 2) • (T r).unitN) ∧
            w (q - δ • (T r).unitN) = w (p - (η / 2) • (T r).unitN))) := by
    intro r hr p hpr hpS hpnB
    obtain ⟨r', hr', _, hrep_all, _, _⟩ := hgood_plane p hpS hpnB
    have hrr' : r = r' := by
      obtain ⟨i, hpi⟩ := mem_iUnion.mp hpS
      obtain ⟨hind, hri⟩ := hrep_all i hpi
      have hr_nd : (T r).normal ≠ 0 := by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        exact (Finset.mem_filter.mp (hrep_mem j hj)).2
      have hcr0 : crossProduct (T i).unitN (T r).unitN = 0 := by
        by_contra hcr
        exact hpnB (hinter_sub_bad i r hind hr_nd hcr p ((T i).toSet_subset_unitPlane hpi) hpr (hS_le_R' p hpS))
      have hpar := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hind) ((T r).unitN_dot_self hr_nd)).mp hcr0
      have hoff : dotProduct ((T r).a - (T i).a) (T i).unitN = 0 := by
        have hsub : (T r).a - (T i).a = (p - (T i).a) - (p - (T r).a) := by abel
        rw [hsub, sub_dotProduct, (T i).toSet_subset_unitPlane hpi, zero_sub]
        rcases hpar with h | h
        · rw [h, hpr, neg_zero]
        · rw [show (T i).unitN = -(T r).unitN by rw [h], dotProduct_neg, hpr, neg_zero, neg_zero]
      have hr_fix : rep r = r := hplane_fix r hr
      rw [← hr_fix, ← hrep_eq i r ⟨hind, hr_nd, hcr0, hoff⟩, hri]
    subst hrr'
    have hr_nd : (T r).normal ≠ 0 := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
      exact (Finset.mem_filter.mp (hrep_mem j hj)).2
    have hu := (T r).unitN_dot_self hr_nd
    obtain ⟨η₁, hη₁, hB_disj⟩ := Metric.isOpen_iff.mp hbad_compact.isClosed.isOpen_compl p hpnB
    have htri_loc : ∀ i : Fin m, ∃ η > 0, ∀ q : Space,
        dotProduct (q - (T r).a) (T r).unitN = 0 → eucNorm (q - p) < η →
        (q ∈ (T i).toSet ↔ p ∈ (T i).toSet) ∧
        (p ∉ (T i).toSet → ∀ v : Space, eucNorm (v - p) < η → v ∉ (T i).toSet) := by
      intro i
      by_cases hpi : p ∈ (T i).toSet
      · obtain ⟨hind, hri⟩ := hrep_all i hpi
        have hsp : samePlane i r := by
          obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp hr
          have := hrep_sp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hind⟩)
          rwa [hri] at this
        have hpar := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hind) hu).mp hsp.2.2.1
        obtain ⟨ηi, hηi, hsub⟩ := (T i).exists_ball_subset_toSet_of_not_edge hind hpi
          (fun he => hpnB (hedge_sub_bad i he))
        refine ⟨ηi, hηi, fun q hqr hqd => ⟨⟨fun _ => hpi, fun _ => hsub q ?_ hqd⟩, fun h => absurd hpi h⟩⟩
        have hsub' : q - (T i).a = (q - (T r).a) + ((T r).a - (T i).a) := by abel
        rw [hsub', add_dotProduct, hsp.2.2.2]
        rcases hpar with h | h
        · rw [h, hqr, add_zero]
        · rw [show (T i).unitN = -(T r).unitN by rw [h], dotProduct_neg, hqr, neg_zero, add_zero]
      · obtain ⟨ηi, hηi, hdisj⟩ := Metric.isOpen_iff.mp (T i).toSet_isCompact.isClosed.isOpen_compl p hpi
        refine ⟨ηi, hηi, fun q _ hqd => ?_⟩
        have hq_not : q ∉ (T i).toSet := hdisj (by
          rw [Metric.mem_ball, dist_eq_norm]; exact (pi_norm_le_eucNorm _).trans_lt hqd)
        refine ⟨⟨fun h => absurd h hq_not, fun h => absurd h hpi⟩, fun _ v hvd => hdisj (by
          rw [Metric.mem_ball, dist_eq_norm]; exact (pi_norm_le_eucNorm _).trans_lt hvd)⟩
    choose ηt hηt_pos hηt using htri_loc
    let η_tri : ℝ := if hm : 0 < m then
      Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ ηt else 1
    have hη_tri_pos : 0 < η_tri := by
      dsimp [η_tri]; split_ifs with hm
      · exact (Finset.lt_inf'_iff _).mpr fun i _ => hηt_pos i
      · norm_num
    have hη_tri_le : ∀ i : Fin m, η_tri ≤ ηt i := fun i => by
      dsimp [η_tri]; rw [dif_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    let η : ℝ := min (η₁ / 2) (η_tri / 2)
    have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
    have hun : eucNorm (T r).unitN = 1 := by unfold eucNorm; rw [hu]; simp
    have hhalf_U : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        ∀ q : Space, dotProduct (q - (T r).a) (T r).unitN = 0 → eucNorm (q - p) < η →
        ∀ δ ∈ Ioo (0 : ℝ) η, q + (sgn * δ) • (T r).unitN ∈ U := by
      intro sgn hsgn q hqr hqd δ hδ hmemS
      obtain ⟨i, hqi⟩ := mem_iUnion.mp hmemS
      by_cases hpi : p ∈ (T i).toSet
      · obtain ⟨hind, hri⟩ := hrep_all i hpi
        have hsp : samePlane i r := by
          have := hrep_sp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hind⟩)
          rwa [hri] at this
        have hpar := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hind) hu).mp hsp.2.2.1
        have hq_in_r : dotProduct (q + (sgn * δ) • (T r).unitN - (T r).a) (T r).unitN = 0 := by
          have hp_in_i := (T i).toSet_subset_unitPlane hqi
          have hsub : q + (sgn * δ) • (T r).unitN - (T r).a =
              (q + (sgn * δ) • (T r).unitN - (T i).a) - ((T r).a - (T i).a) := by abel
          rw [hsub, sub_dotProduct]
          rcases hpar with h | h
          · have hri : (T r).unitN = (T i).unitN := h.symm
            rw [hri] at hp_in_i ⊢
            rw [hp_in_i, hsp.2.2.2, sub_self]
          · have hri : (T r).unitN = -(T i).unitN := by rw [h]; simp
            rw [hri] at hp_in_i ⊢
            have hsp4 := hsp.2.2.2
            simp only [mem_setOf_eq, sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_neg,
              smul_eq_mul, neg_dotProduct] at hp_in_i hsp4 ⊢
            linarith
        have hcalc : dotProduct (q + (sgn * δ) • (T r).unitN - (T r).a) (T r).unitN = sgn * δ := by
          rw [show q + (sgn * δ) • (T r).unitN - (T r).a = (q - (T r).a) + (sgn * δ) • (T r).unitN by abel,
            add_dotProduct, hqr, zero_add, smul_dotProduct, hu, smul_eq_mul, mul_one]
        rw [hcalc] at hq_in_r
        rcases hsgn with rfl | rfl <;> linarith [hδ.1]
      · have hdist : eucNorm (q + (sgn * δ) • (T r).unitN - p) < ηt i := by
          have h1 : q + (sgn * δ) • (T r).unitN - p = (q - p) + (sgn * δ) • (T r).unitN := by abel
          rw [h1]
          calc eucNorm ((q - p) + (sgn * δ) • (T r).unitN)
              ≤ eucNorm (q - p) + eucNorm ((sgn * δ) • (T r).unitN) := eucNorm_add_le _ _
            _ = eucNorm (q - p) + |sgn * δ| * 1 := by rw [eucNorm_smul, hun]
            _ = eucNorm (q - p) + δ := by
                rcases hsgn with rfl | rfl <;> simp [abs_of_pos hδ.1]
            _ < η + η := add_lt_add hqd hδ.2
            _ ≤ η_tri := by linarith [min_le_right (η₁ / 2) (η_tri / 2)]
            _ ≤ ηt i := hη_tri_le i
        exact (hηt i q hqr (by linarith [min_le_right (η₁ / 2) (η_tri / 2), hη_tri_le i])).2 hpi _ hdist hqi
    have hconst_half : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
        ∀ q : Space, dotProduct (q - (T r).a) (T r).unitN = 0 → eucNorm (q - p) < η →
        ∀ δ ∈ Ioo (0 : ℝ) η,
        w (q + (sgn * δ) • (T r).unitN) = w (p + (sgn * (η / 2)) • (T r).unitN) := by
      intro sgn hsgn q hqr hqd δ hδ
      let x₀ := p + (sgn * (η / 2)) • (T r).unitN
      let x₁ := q + (sgn * δ) • (T r).unitN
      let γ (t : ℝ) : Space := (1 - t) • x₀ + t • x₁
      have hγ_U : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
        intro t ht
        let qt := (1 - t) • p + t • q
        let δt := (1 - t) * (η / 2) + t * δ
        have hqt_r : dotProduct (qt - (T r).a) (T r).unitN = 0 := by
          have : qt - (T r).a = (1 - t) • (p - (T r).a) + t • (q - (T r).a) := by
            ext j; simp [qt]; ring
          rw [this, add_dotProduct, smul_dotProduct, smul_dotProduct, hpr, hqr]; simp
        have hqt_d : eucNorm (qt - p) < η := by
          have : qt - p = t • (q - p) := by ext j; simp [qt]; ring
          rw [this, eucNorm_smul, abs_of_nonneg ht.1]
          calc t * eucNorm (q - p) ≤ 1 * eucNorm (q - p) := mul_le_mul_of_nonneg_right ht.2 (eucNorm_nonneg _)
            _ = eucNorm (q - p) := one_mul _
            _ < η := hqd
        have hδt : δt ∈ Ioo (0 : ℝ) η := by
          have hm1 : 0 < min (η / 2) δ := lt_min (by linarith) hδ.1
          have hm2 : max (η / 2) δ < η := max_lt (by linarith) hδ.2
          exact ⟨by dsimp [δt]; nlinarith [ht.1, ht.2, min_le_left (η / 2) δ, min_le_right (η / 2) δ],
                 by dsimp [δt]; nlinarith [ht.1, ht.2, le_max_left (η / 2) δ, le_max_right (η / 2) δ]⟩
        have heq : γ t = qt + (sgn * δt) • (T r).unitN := by
          ext j; simp [γ, x₀, x₁, qt, δt]; ring
        rw [heq]; exact hhalf_U sgn hsgn qt hqt_r hqt_d δt hδt
      have hloc_t : IsLocallyConstant (fun t : Icc (0 : ℝ) 1 => w (γ t.val)) := by
        rw [IsLocallyConstant.iff_exists_open]
        intro t
        obtain ⟨ρ, hρ, hloc⟩ := hw_loc (γ t.val) (hγ_U t.val t.property)
        have hcont : Continuous (fun s : Icc (0 : ℝ) 1 => eucNorm (γ s.val - γ t.val)) := by
          have : Continuous (fun s : Icc (0 : ℝ) 1 =>
              Real.sqrt (∑ i : Fin 3, (γ s.val i - γ t.val i) * (γ s.val i - γ t.val i))) := by
            have : Continuous (fun s : Icc (0 : ℝ) 1 =>
                ∑ i : Fin 3, (γ s.val i - γ t.val i) * (γ s.val i - γ t.val i)) := by fun_prop
            exact this.sqrt
          exact this
        refine ⟨{s : Icc (0 : ℝ) 1 | eucNorm (γ s.val - γ t.val) < ρ},
          isOpen_lt hcont continuous_const, by simp [eucNorm, dotProduct, hρ],
          fun s hs => hloc (γ s.val) hs⟩
      have hconn : IsConnected (Set.univ : Set (Icc (0 : ℝ) 1)) :=
        isConnected_univ (α := Icc (0 : ℝ) 1)
      have h := hloc_t.apply_eq_of_isPreconnected (isPreconnected_univ)
        (mem_univ ⟨1, zero_le_one, le_rfl⟩) (mem_univ ⟨0, le_rfl, zero_le_one⟩)
      simpa [γ, x₀, x₁] using h
    refine ⟨η, hη_pos, fun q hqr hqd => ?_⟩
    have hq_notB : q ∉ badSet := hB_disj (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (pi_norm_le_eucNorm _).trans_lt (by linarith [min_le_left (η₁ / 2) (η_tri / 2)]))
    have hq_iff : ∀ i : Fin m, q ∈ (T i).toSet ↔ p ∈ (T i).toSet := fun i =>
      (hηt i q hqr (by linarith [min_le_right (η₁ / 2) (η_tri / 2), hη_tri_le i])).1
    have hq_S : q ∈ S := by
      obtain ⟨i, hpi⟩ := mem_iUnion.mp hpS
      exact mem_iUnion.mpr ⟨i, (hq_iff i).mpr hpi⟩
    refine ⟨hq_S, hq_notB, hq_iff, fun δ hδ => ?_⟩
    have h1 := hhalf_U 1 (Or.inl rfl) q hqr hqd δ hδ
    have h2 := hhalf_U (-1) (Or.inr rfl) q hqr hqd δ hδ
    have hc1 := hconst_half 1 (Or.inl rfl) q hqr hqd δ hδ
    have hc2 := hconst_half (-1) (Or.inr rfl) q hqr hqd δ hδ
    refine ⟨by simpa using h1, by simpa [sub_eq_add_neg] using h2,
      by simpa using hc1, by simpa [sub_eq_add_neg] using hc2⟩
  let patch (r : Fin m) (P_in : ℤ → Prop) (sgn : ℝ) : Set Space :=
    {p : Space | dotProduct (p - (T r).a) (T r).unitN = 0 ∧ p ∈ S ∧ p ∉ badSet ∧
      ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        p + (sgn * δ) • (T r).unitN ∈ U ∧ p - (sgn * δ) • (T r).unitN ∈ U ∧
        ¬ P_in (w (p + (sgn * δ) • (T r).unitN)) ∧
        P_in (w (p - (sgn * δ) • (T r).unitN))}
  have hpatch_sub_plane : ∀ r P_in sgn, patch r P_in sgn ⊆ {p | dotProduct (p - (T r).a) (T r).unitN = 0} :=
    fun _ _ _ _ hp => hp.1
  have hpatch_meas : ∀ r ∈ planes, ∀ (P_in : ℤ → Prop) (sgn : ℝ),
      (sgn = 1 ∨ sgn = -1) →
      ∀ (hu : dotProduct (T r).unitN (T r).unitN = 1),
      MeasurableSet {z : Fin 2 → ℝ | (T r).a + z 0 • (orthoFrame (T r).unitN hu).1 + z 1 • (orthoFrame (T r).unitN hu).2 ∈ patch r P_in sgn} := by
    intro r hr P_in sgn hsgn hu
    set v₁ := (orthoFrame (T r).unitN hu).1
    set v₂ := (orthoFrame (T r).unitN hu).2
    have hpr := orthoFrame_props hu
    refine IsOpen.measurableSet ?_
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    let p := (T r).a + z 0 • v₁ + z 1 • v₂
    obtain ⟨η, hη, hloc⟩ := hlocal_sheet r hr p hz.1 hz.2.1 hz.2.2.1
    obtain ⟨δ₀, hδ₀, hcond⟩ := hz.2.2.2
    let δstar := min (η / 2) (δ₀ / 2)
    have hδs : δstar ∈ Ioo (0 : ℝ) δ₀ := ⟨lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩
    have hδs_η : δstar ∈ Ioo (0 : ℝ) η := ⟨hδs.1, (min_le_left _ _).trans_lt (by linarith)⟩
    have hnp_out := (hcond δstar hδs).2.2.1
    have hnp_in := (hcond δstar hδs).2.2.2
    have hp_half := (hloc p hz.1 (by simp [eucNorm, dotProduct, hη])).2.2.2 δstar hδs_η
    have hwp_out : w (p + (sgn * (η / 2)) • (T r).unitN) = w (p + (sgn * δstar) • (T r).unitN) := by
      rcases hsgn with rfl | rfl
      · simpa using hp_half.2.2.1.symm
      · simpa [sub_eq_add_neg] using hp_half.2.2.2.symm
    have hwp_in : w (p - (sgn * (η / 2)) • (T r).unitN) = w (p - (sgn * δstar) • (T r).unitN) := by
      rcases hsgn with rfl | rfl
      · simpa using hp_half.2.2.2.symm
      · simpa [sub_eq_add_neg] using hp_half.2.2.1.symm
    refine ⟨Metric.ball z (η / 2), fun z' hz' => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by linarith)⟩
    let q := (T r).a + z' 0 • v₁ + z' 1 • v₂
    have hv₁u : dotProduct v₁ (T r).unitN = 0 := by rw [dotProduct_comm]; exact hpr.2.2.2.1
    have hv₂u : dotProduct v₂ (T r).unitN = 0 := by rw [dotProduct_comm]; exact hpr.2.2.2.2.1
    have hqr : dotProduct (q - (T r).a) (T r).unitN = 0 := by
      have : q - (T r).a = z' 0 • v₁ + z' 1 • v₂ := by dsimp [q]; abel
      rw [this, add_dotProduct, smul_dotProduct, smul_dotProduct, hv₁u, hv₂u]; simp
    have hqd : eucNorm (q - p) < η := by
      have hdiff : q - p = (z' 0 - z 0) • v₁ + (z' 1 - z 1) • v₂ := by
        dsimp [q, p]; ext j; simp; ring
      have hv₂v₁ : dotProduct v₂ v₁ = 0 := by rw [dotProduct_comm]; exact hpr.2.2.1
      have hsq : dotProduct (q - p) (q - p) = (z' 0 - z 0) ^ 2 + (z' 1 - z 1) ^ 2 := by
        rw [hdiff, add_dotProduct, dotProduct_add, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hpr.1, hpr.2.1, hpr.2.2.1, hv₂v₁]
        ring
      have h0 : |z' 0 - z 0| < η / 2 := by
        have := norm_le_pi_norm (z' - z) 0
        rw [Real.norm_eq_abs, Pi.sub_apply] at this
        exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz')
      have h1 : |z' 1 - z 1| < η / 2 := by
        have := norm_le_pi_norm (z' - z) 1
        rw [Real.norm_eq_abs, Pi.sub_apply] at this
        exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz')
      unfold eucNorm; rw [hsq, ← Real.sqrt_sq hη.le]
      exact Real.sqrt_lt_sqrt (by positivity)
        (by nlinarith [sq_abs (z' 0 - z 0), sq_abs (z' 1 - z 1), abs_nonneg (z' 0 - z 0), abs_nonneg (z' 1 - z 1)])
    obtain ⟨hqS, hqnB, _, hqU⟩ := hloc q hqr hqd
    refine ⟨hqr, hqS, hqnB, η, hη, fun δ hδ => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hqU δ hδ
    rcases hsgn with rfl | rfl
    · refine ⟨by simpa using h1, by simpa using h2, ?_, ?_⟩
      · simp only [one_mul] at hwp_out hnp_out ⊢; rw [h3, hwp_out]; exact hnp_out
      · simp only [one_mul] at hwp_in hnp_in ⊢; rw [h4, hwp_in]; exact hnp_in
    · refine ⟨by simpa [sub_eq_add_neg] using h2, by simpa [sub_eq_add_neg] using h1, ?_, ?_⟩
      · have hq1 : q + (-1 * δ) • (T r).unitN = q - δ • (T r).unitN := by ext j; simp; ring
        have hp1 : p + (-1 * (η / 2)) • (T r).unitN = p - (η / 2) • (T r).unitN := by ext j; simp; ring
        rw [hq1, h4, ← hp1, hwp_out]; exact hnp_out
      · have hq2 : q - (-1 * δ) • (T r).unitN = q + δ • (T r).unitN := by ext j; simp
        have hp2 : p - (-1 * (η / 2)) • (T r).unitN = p + (η / 2) • (T r).unitN := by ext j; simp
        rw [hq2, h3, ← hp2, hwp_in]; exact hnp_in
  have hnbhd_sub : ∀ (P_in : ℤ → Prop) (Ω : Set Space), Ω = {x ∈ U | P_in (w x)} →
      IsOpen Ω → Bornology.IsBounded Ω →
      ∀ ε : ℝ, 0 < ε →
      (Ω + eucBall ε) \ closure Ω ⊆
        (badSet + eucBall ε) ∪
        ⋃ r ∈ planes,
          ({x | ∃ p ∈ patch r P_in 1, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (T r).unitN} ∪
           {x | ∃ p ∈ patch r P_in (-1), ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (-(T r).unitN)}) := by
    intro P_in Ω hΩdef hΩ_open hΩ_bdd ε hε
    rintro x ⟨⟨y, hyΩ, v, hv, rfl⟩, hx_nc⟩
    have hK_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
    have hK_ne : (closure Ω).Nonempty := ⟨y, subset_closure hyΩ⟩
    obtain ⟨z, hzK, hzmin⟩ := exists_closest_point hK_comp hK_ne (y + v)
    have hdist_lt : eucNorm (y + v - z) < ε := by
      have h1 := hzmin y (subset_closure hyΩ)
      have h2 : eucNorm (y + v - y) = eucNorm v := by congr 1; abel
      rw [h2] at h1
      have h3 : eucNorm v < ε := by
        have := Real.sqrt_lt_sqrt (dotProduct_self_nonneg v) hv
        rwa [Real.sqrt_sq hε.le] at this
      exact h1.trans_lt h3
    have hdist_pos : 0 < eucNorm (y + v - z) := by
      refine eucNorm_pos fun h0 => hx_nc ?_
      have : y + v = z := sub_eq_zero.mp h0
      dsimp only; rw [this]; exact hzK
    have hz_S : z ∈ S := by
      by_contra hnotS
      have hzU : z ∈ U := hnotS
      have hz_nΩ : z ∉ Ω := by
        intro h'
        obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ_open z h'
        let t := min (1 / 2) (ρ / (2 * eucNorm (y + v - z)))
        have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
        have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let z' := z + t • (y + v - z)
        have hz'_Ω : z' ∈ Ω := hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          have : z' - z = t • (y + v - z) := by dsimp [z']; abel
          rw [this]
          calc ‖t • (y + v - z)‖ ≤ eucNorm (t • (y + v - z)) := pi_norm_le_eucNorm _
            _ = t * eucNorm (y + v - z) := by rw [eucNorm_smul, abs_of_pos ht0]
            _ ≤ (ρ / (2 * eucNorm (y + v - z))) * eucNorm (y + v - z) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hdist_pos.le
            _ = ρ / 2 := by field_simp [hdist_pos.ne']
            _ < ρ := by linarith)
        have hclose : eucNorm (y + v - z') < eucNorm (y + v - z) := by
          have : y + v - z' = (1 - t) • (y + v - z) := by ext j; simp [z']; ring
          rw [this, eucNorm_smul, abs_of_pos (by linarith)]
          nlinarith
        linarith [hzmin z' (subset_closure hz'_Ω)]
      obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hU_open z hzU
      obtain ⟨δ₂, hδ₂, hlocw⟩ := hw_loc z hzU
      obtain ⟨w₀, hw₀Ω, hw₀d⟩ := Metric.mem_closure_iff.mp hzK (min δ₁ (δ₂ / 2)) (lt_min hδ₁ (by linarith))
      have hweq : w w₀ = w z := hlocw w₀ (by
        have h1 : ‖w₀ - z‖ < δ₂ / 2 := by
          rw [dist_comm, dist_eq_norm] at hw₀d
          exact hw₀d.trans_le (min_le_right _ _)
        linarith [eucNorm_le_two_pi_norm (w₀ - z)])
      rw [hΩdef] at hw₀Ω hz_nΩ
      exact hz_nΩ ⟨hzU, hweq ▸ hw₀Ω.2⟩
    by_cases hznB : z ∈ badSet
    · left
      refine ⟨z, hznB, y + v - z, ?_, by abel⟩
      change dotProduct (y + v - z) (y + v - z) < ε ^ 2
      rw [← eucNorm_sq]
      exact sq_lt_sq' (by linarith [eucNorm_nonneg (y + v - z)]) hdist_lt
    · right
      obtain ⟨r, hr, hzr, _, _, _⟩ := hgood_plane z hz_S hznB
      obtain ⟨η, hη, hloc⟩ := hlocal_sheet r hr z hzr hz_S hznB
      have hr_nd : (T r).normal ≠ 0 := by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
        exact (Finset.mem_filter.mp (hrep_mem j hj)).2
      have hu := (T r).unitN_dot_self hr_nd
      have hun : eucNorm (T r).unitN = 1 := by unfold eucNorm; rw [hu]; simp
      set u := (T r).unitN
      set d := y + v - z
      have horth : ∀ h : Space, dotProduct h u = 0 → dotProduct d h = 0 := by
        intro h hhu
        by_contra hdh
        have hhn : 0 < eucNorm h := eucNorm_pos (by rintro rfl; simp at hdh)
        have hex_side : P_in (w (z + (η / 2) • u)) ∨ P_in (w (z - (η / 2) • u)) := by
          obtain ⟨q₀, hq₀Ω, hq₀d⟩ := Metric.mem_closure_iff.mp hzK (η / 4) (by linarith)
          have hq₀U : q₀ ∈ U := by rw [hΩdef] at hq₀Ω; exact hq₀Ω.1
          have hq₀P : P_in (w q₀) := by rw [hΩdef] at hq₀Ω; exact hq₀Ω.2
          set τ := dotProduct (q₀ - (T r).a) u
          let q' := q₀ - τ • u
          have hq'r : dotProduct (q' - (T r).a) u = 0 := by
            have : q' - (T r).a = (q₀ - (T r).a) - τ • u := by dsimp [q']; abel
            rw [this, sub_dotProduct, smul_dotProduct, hu, smul_eq_mul, mul_one]; simp [τ]
          have hτ_eq : τ = dotProduct (q₀ - z) u := by
            have : q₀ - (T r).a = (q₀ - z) + (z - (T r).a) := by abel
            simp only [τ, this, add_dotProduct, hzr, add_zero]
          have hq₀_en : eucNorm (q₀ - z) < η / 2 := by
            have : ‖q₀ - z‖ < η / 4 := by
              rw [dist_comm, dist_eq_norm] at hq₀d; exact hq₀d
            linarith [eucNorm_le_two_pi_norm (q₀ - z)]
          have hτ_lt : |τ| < η / 2 := by
            rw [hτ_eq]
            calc |dotProduct (q₀ - z) u| ≤ eucNorm (q₀ - z) * eucNorm u := abs_dotProduct_le _ _
              _ = eucNorm (q₀ - z) := by rw [hun, mul_one]
              _ < η / 2 := hq₀_en
          have hq'_d : eucNorm (q' - z) < η := by
            have : q' - z = (q₀ - z) - τ • u := by dsimp [q']; abel
            rw [this]
            calc eucNorm (q₀ - z - τ • u)
                = eucNorm ((q₀ - z) + (-τ) • u) := by congr 1; ext j; simp; ring
              _ ≤ eucNorm (q₀ - z) + eucNorm ((-τ) • u) := eucNorm_add_le _ _
              _ = eucNorm (q₀ - z) + |τ| := by rw [eucNorm_smul, abs_neg, hun, mul_one]
              _ < η / 2 + η / 2 := add_lt_add hq₀_en hτ_lt
              _ = η := by ring
          have hτ_ne : τ ≠ 0 := by
            intro hτ0
            have hq'_eq : q' = q₀ := by simp [q', hτ0]
            have := (hloc q' hq'r hq'_d).1
            rw [hq'_eq] at this
            exact hq₀U this
          rcases lt_or_gt_of_ne hτ_ne with hneg | hpos
          · right
            have hmem : -τ ∈ Ioo (0 : ℝ) η := ⟨by linarith, by rw [abs_of_neg hneg] at hτ_lt; linarith⟩
            have hw := (hloc q' hq'r hq'_d).2.2.2 (-τ) hmem
            have hq_eq : q' - (-τ) • u = q₀ := by dsimp [q']; ext j; simp
            rw [hq_eq] at hw; rwa [← hw.2.2.2]
          · left
            have hmem : τ ∈ Ioo (0 : ℝ) η := ⟨hpos, by rw [abs_of_pos hpos] at hτ_lt; linarith⟩
            have hw := (hloc q' hq'r hq'_d).2.2.2 τ hmem
            have hq_eq : q' + τ • u = q₀ := by dsimp [q']; abel
            rw [hq_eq] at hw; rwa [← hw.2.2.1]
        have hseg_cl : ∀ t : ℝ, |t| * eucNorm h < η → z + t • h ∈ closure Ω := by
          intro t ht
          have hzr' : dotProduct (z + t • h - (T r).a) u = 0 := by
            have : z + t • h - (T r).a = (z - (T r).a) + t • h := by abel
            rw [this, add_dotProduct, hzr, smul_dotProduct, hhu]; simp
          have hzd : eucNorm (z + t • h - z) < η := by
            have : z + t • h - z = t • h := by abel
            rwa [this, eucNorm_smul]
          have hloc_q := (hloc (z + t • h) hzr' hzd).2.2.2
          rw [Metric.mem_closure_iff]
          intro ρ hρ
          let δ := min (η / 2) (ρ / 2)
          have hδ : δ ∈ Ioo (0 : ℝ) η := ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
          obtain ⟨hU1, hU2, hw1, hw2⟩ := hloc_q δ hδ
          rcases hex_side with hp1 | hp2
          · refine ⟨z + t • h + δ • u, ?_, ?_⟩
            · rw [hΩdef]; exact ⟨hU1, by rwa [hw1]⟩
            · rw [dist_eq_norm]
              have : z + t • h - (z + t • h + δ • u) = (-δ) • u := by ext j; simp
              rw [this]
              calc ‖(-δ) • u‖ ≤ eucNorm ((-δ) • u) := pi_norm_le_eucNorm _
                _ = δ := by rw [eucNorm_smul, abs_neg, abs_of_pos hδ.1, hun, mul_one]
                _ ≤ ρ / 2 := min_le_right _ _
                _ < ρ := by linarith
          · refine ⟨z + t • h - δ • u, ?_, ?_⟩
            · rw [hΩdef]; exact ⟨hU2, by rwa [hw2]⟩
            · rw [dist_eq_norm]
              have : z + t • h - (z + t • h - δ • u) = δ • u := by ext j; simp
              rw [this]
              calc ‖δ • u‖ ≤ eucNorm (δ • u) := pi_norm_le_eucNorm _
                _ = δ := by rw [eucNorm_smul, abs_of_pos hδ.1, hun, mul_one]
                _ ≤ ρ / 2 := min_le_right _ _
                _ < ρ := by linarith
        let t := (dotProduct d h / dotProduct h h) * min (1 / 2) (η / (2 * (|dotProduct d h / dotProduct h h| * eucNorm h + 1)))
        have hhh : 0 < dotProduct h h := by
          have : dotProduct h h = eucNorm h ^ 2 := (eucNorm_sq h).symm
          rw [this]; positivity
        have ht_small : |t| * eucNorm h < η := by
          dsimp [t]
          have h1 : |min (1 / 2) (η / (2 * (|dotProduct d h / dotProduct h h| * eucNorm h + 1)))| ≤
              η / (2 * (|dotProduct d h / dotProduct h h| * eucNorm h + 1)) := by
            rw [abs_of_pos (lt_min (by norm_num) (by positivity))]
            exact min_le_right _ _
          rw [abs_mul, mul_assoc, mul_comm _ (eucNorm h), ← mul_assoc]
          calc |dotProduct d h / dotProduct h h| * eucNorm h *
                  |min (1 / 2) (η / (2 * (|dotProduct d h / dotProduct h h| * eucNorm h + 1)))|
              ≤ (|dotProduct d h / dotProduct h h| * eucNorm h) *
                  (η / (2 * (|dotProduct d h / dotProduct h h| * eucNorm h + 1))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ < η := by
                have hden : 0 < |dotProduct d h / dotProduct h h| * eucNorm h + 1 := by positivity
                have : (|dotProduct d h / dotProduct h h| * eucNorm h) /
                    (2 * (|dotProduct d h / dotProduct h h| * eucNorm h + 1)) < 1 := by
                  rw [div_lt_one (by linarith)]; linarith
                calc _ = η * ((|dotProduct d h / dotProduct h h| * eucNorm h) /
                      (2 * (|dotProduct d h / dotProduct h h| * eucNorm h + 1))) := by ring
                  _ < η * 1 := mul_lt_mul_of_pos_left this hη
                  _ = η := mul_one _
        have hmin_t := hzmin (z + t • h) (hseg_cl t ht_small)
        have hsq_t : dotProduct (y + v - z) (y + v - z) ≤ dotProduct (y + v - (z + t • h)) (y + v - (z + t • h)) := by
          rw [← eucNorm_sq, ← eucNorm_sq]
          exact pow_le_pow_left₀ (eucNorm_nonneg _) hmin_t 2
        have hexp : dotProduct (y + v - (z + t • h)) (y + v - (z + t • h)) =
            dotProduct d d - 2 * t * dotProduct d h + t ^ 2 * dotProduct h h := by
          have : y + v - (z + t • h) = d - t • h := by dsimp [d]; abel
          rw [this]
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, dotProduct_comm h d]
          ring
        rw [hexp] at hsq_t
        set lam := min (1 / 2) (η / (2 * (|dotProduct d h / dotProduct h h| * eucNorm h + 1)))
        have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
        have hlam1 : lam < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hval : -2 * t * dotProduct d h + t ^ 2 * dotProduct h h =
            -lam * (2 - lam) * (dotProduct d h ^ 2 / dotProduct h h) := by
          dsimp [t]; field_simp [hhh.ne']; ring
        have hneg : -lam * (2 - lam) * (dotProduct d h ^ 2 / dotProduct h h) < 0 := by
          have hsqp : 0 < dotProduct d h ^ 2 / dotProduct h h := div_pos (sq_pos_of_ne_zero hdh) hhh
          have hfac : 0 < lam * (2 - lam) := mul_pos hlam0 (by linarith)
          linarith [mul_pos hfac hsqp]
        linarith
      have hd_par : d = dotProduct d u • u := by
        let h := d - dotProduct d u • u
        have hhu : dotProduct h u = 0 := by
          simp [h, sub_dotProduct, smul_dotProduct, hu]
        have hdh := horth h hhu
        have hhhh : dotProduct h h = 0 := by
          simp only [h, dotProduct_sub, dotProduct_smul, smul_eq_mul, hhu, mul_zero, sub_zero]
          rw [dotProduct_comm, hdh]
        exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hhhh)
      set s := dotProduct d u
      have hs_ne : s ≠ 0 := by
        intro h0; exact hdist_pos.ne' (by rw [hd_par, h0, zero_smul, eucNorm_eq_zero])
      have hs_lt : |s| < ε := by
        have := congrArg eucNorm hd_par
        rw [eucNorm_smul, hun, mul_one] at this
        linarith
      refine mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr, ?_⟩⟩
      rcases lt_or_gt_of_ne hs_ne with hsn | hsp
      · right
        refine ⟨z, ⟨hzr, hz_S, hznB, η, hη, fun δ hδ => ?_⟩, -s,
          ⟨by linarith, by rw [abs_of_neg hsn] at hs_lt; linarith⟩, ?_⟩
        · obtain ⟨hU1, hU2, hw1, hw2⟩ := (hloc z hzr (by simp [eucNorm, dotProduct, hη])).2.2.2 δ hδ
          have hU_out : z - δ • u ∈ U := hU2
          have hU_in : z + δ • u ∈ U := hU1
          refine ⟨by simpa [sub_eq_add_neg] using hU_out, by simpa [sub_eq_add_neg] using hU_in, ?_, ?_⟩
          ·
            intro hPin
            let δ' := min δ (-s)
            have hδ'_mem : δ' ∈ Ioo (0 : ℝ) η := ⟨lt_min hδ.1 (by linarith), (min_le_left _ _).trans_lt hδ.2⟩
            obtain ⟨_, hU2', _, hw2'⟩ := (hloc z hzr (by simp [eucNorm, dotProduct, hη])).2.2.2 δ' hδ'_mem
            have hcl : z - δ' • u ∈ closure Ω := subset_closure (by
              rw [hΩdef]; refine ⟨hU2', ?_⟩
              have heq_w : w (z - δ' • u) = w (z + (-1 * δ) • u) := by
                rw [hw2', show z + (-1 * δ) • u = z - δ • u by ext j; simp; ring, hw2]
              rw [heq_w]; exact hPin)
            have hdist' : eucNorm (y + v - (z - δ' • u)) < eucNorm d := by
              have hsub' : y + v - (z - δ' • u) = (s + δ') • u := by
                ext j; have hj := congrFun hd_par j
                simp only [d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith
              have h1 : eucNorm (y + v - (z - δ' • u)) = |s + δ'| := by
                rw [hsub', eucNorm_smul, hun, mul_one]
              have h2 : eucNorm d = |s| := by
                rw [hd_par, eucNorm_smul, hun, mul_one]
              rw [h1, h2, abs_of_neg hsn, abs_of_nonpos (by linarith [min_le_right δ (-s)])]
              linarith [hδ'_mem.1]
            linarith [hzmin (z - δ' • u) hcl]
          ·
            by_contra hnotP
            obtain ⟨q₀, hq₀Ω, hq₀d⟩ := Metric.mem_closure_iff.mp hzK (η / 4) (by linarith)
            have hq₀U : q₀ ∈ U := by rw [hΩdef] at hq₀Ω; exact hq₀Ω.1
            have hq₀P : P_in (w q₀) := by rw [hΩdef] at hq₀Ω; exact hq₀Ω.2
            set τ := dotProduct (q₀ - (T r).a) u
            let q' := q₀ - τ • u
            have hq'r : dotProduct (q' - (T r).a) u = 0 := by
              have : q' - (T r).a = (q₀ - (T r).a) - τ • u := by dsimp [q']; abel
              rw [this, sub_dotProduct, smul_dotProduct, hu, smul_eq_mul, mul_one]; simp [τ]
            have hτ_eq : τ = dotProduct (q₀ - z) u := by
              have : q₀ - (T r).a = (q₀ - z) + (z - (T r).a) := by abel
              simp only [τ, this, add_dotProduct, hzr, add_zero]
            have hq₀_en : eucNorm (q₀ - z) < η / 2 := by
              have : ‖q₀ - z‖ < η / 4 := by rw [dist_comm, dist_eq_norm] at hq₀d; exact hq₀d
              linarith [eucNorm_le_two_pi_norm (q₀ - z)]
            have hτ_lt : |τ| < η / 2 := by
              rw [hτ_eq]
              calc |dotProduct (q₀ - z) u| ≤ eucNorm (q₀ - z) * eucNorm u := abs_dotProduct_le _ _
                _ = eucNorm (q₀ - z) := by rw [hun, mul_one]
                _ < η / 2 := hq₀_en
            have hq'_d : eucNorm (q' - z) < η := by
              have : q' - z = (q₀ - z) - τ • u := by dsimp [q']; abel
              rw [this]
              calc eucNorm (q₀ - z - τ • u)
                  = eucNorm ((q₀ - z) + (-τ) • u) := by congr 1; ext j; simp; ring
                _ ≤ eucNorm (q₀ - z) + eucNorm ((-τ) • u) := eucNorm_add_le _ _
                _ = eucNorm (q₀ - z) + |τ| := by rw [eucNorm_smul, abs_neg, hun, mul_one]
                _ < η / 2 + η / 2 := add_lt_add hq₀_en hτ_lt
                _ = η := by ring
            have hτ_ne : τ ≠ 0 := fun h0 => hq₀U (by
              have := (hloc q' hq'r hq'_d).1; rw [show q' = q₀ by simp [q', h0]] at this; exact this)
            rcases lt_or_gt_of_ne hτ_ne with htn | htp
            · have hm : -τ ∈ Ioo (0 : ℝ) η := ⟨by linarith, by rw [abs_of_neg htn] at hτ_lt; linarith⟩
              have hwq := (hloc q' hq'r hq'_d).2.2.2 (-τ) hm
              have hq_eq : q' - (-τ) • u = q₀ := by dsimp [q']; ext j; simp
              rw [hq_eq] at hwq
              have hPin_out : P_in (w (z - δ • u)) := by
                have := hw2; rw [← hwq.2.2.2] at this; exact this.symm ▸ hq₀P
              let δ' := min δ (-s)
              have hδ'_mem : δ' ∈ Ioo (0 : ℝ) η := ⟨lt_min hδ.1 (by linarith), (min_le_left _ _).trans_lt hδ.2⟩
              obtain ⟨_, hU2', _, hw2'⟩ := (hloc z hzr (by simp [eucNorm, dotProduct, hη])).2.2.2 δ' hδ'_mem
              have hcl : z - δ' • u ∈ closure Ω := subset_closure (by
                rw [hΩdef]; exact ⟨hU2', by rw [hw2', ← hw2]; exact hPin_out⟩)
              have hdist' : eucNorm (y + v - (z - δ' • u)) < eucNorm d := by
                have : y + v - (z - δ' • u) = (s + δ') • u := by
                  have := hd_par; ext j; have hj := congrFun this j; simp [d] at hj ⊢; linarith
                rw [this, eucNorm_smul, hun, mul_one, hd_par, eucNorm_smul, hun, mul_one]
                rw [abs_of_neg hsn, abs_of_nonpos (by linarith [min_le_right δ (-s)])]; linarith [hδ'_mem.1]
              linarith [hzmin (z - δ' • u) hcl]
            · have hm : τ ∈ Ioo (0 : ℝ) η := ⟨htp, by rw [abs_of_pos htp] at hτ_lt; linarith⟩
              have hwq := (hloc q' hq'r hq'_d).2.2.2 τ hm
              have hq_eq : q' + τ • u = q₀ := by dsimp [q']; abel
              rw [hq_eq] at hwq
              apply hnotP
              rw [show z - (-1 * δ) • (T r).unitN = z + δ • u by ext j; simp [u], hw1, ← hwq.2.2.1]
              exact hq₀P
        · have := hd_par; ext j; have hj := congrFun this j; simp [d] at hj ⊢; linarith
      · left
        refine ⟨z, ⟨hzr, hz_S, hznB, η, hη, fun δ hδ => ?_⟩, s,
          ⟨hsp, by rw [abs_of_pos hsp] at hs_lt; exact hs_lt⟩, ?_⟩
        · obtain ⟨hU1, hU2, hw1, hw2⟩ := (hloc z hzr (by simp [eucNorm, dotProduct, hη])).2.2.2 δ hδ
          refine ⟨by simpa using hU1, by simpa using hU2, ?_, ?_⟩
          · intro hPin
            let δ' := min δ s
            have hδ'_mem : δ' ∈ Ioo (0 : ℝ) η := ⟨lt_min hδ.1 hsp, (min_le_left _ _).trans_lt hδ.2⟩
            obtain ⟨hU1', _, hw1', _⟩ := (hloc z hzr (by simp [eucNorm, dotProduct, hη])).2.2.2 δ' hδ'_mem
            have hcl : z + δ' • u ∈ closure Ω := subset_closure (by
              rw [hΩdef]; refine ⟨hU1', ?_⟩
              simp only [one_mul] at hPin; rw [hw1', ← hw1]; exact hPin)
            have hdist' : eucNorm (y + v - (z + δ' • u)) < eucNorm d := by
              have hsub' : y + v - (z + δ' • u) = (s - δ') • u := by
                ext j; have hj := congrFun hd_par j
                simp only [d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith
              have h1 : eucNorm (y + v - (z + δ' • u)) = |s - δ'| := by
                rw [hsub', eucNorm_smul, hun, mul_one]
              have h2 : eucNorm d = |s| := by
                rw [hd_par, eucNorm_smul, hun, mul_one]
              rw [h1, h2, abs_of_pos hsp, abs_of_nonneg (by linarith [min_le_right δ s])]
              linarith [hδ'_mem.1]
            linarith [hzmin (z + δ' • u) hcl]
          · by_contra hnotP
            obtain ⟨q₀, hq₀Ω, hq₀d⟩ := Metric.mem_closure_iff.mp hzK (η / 4) (by linarith)
            have hq₀U : q₀ ∈ U := by rw [hΩdef] at hq₀Ω; exact hq₀Ω.1
            have hq₀P : P_in (w q₀) := by rw [hΩdef] at hq₀Ω; exact hq₀Ω.2
            set τ := dotProduct (q₀ - (T r).a) u
            let q' := q₀ - τ • u
            have hq'r : dotProduct (q' - (T r).a) u = 0 := by
              have : q' - (T r).a = (q₀ - (T r).a) - τ • u := by dsimp [q']; abel
              rw [this, sub_dotProduct, smul_dotProduct, hu, smul_eq_mul, mul_one]; simp [τ]
            have hτ_eq : τ = dotProduct (q₀ - z) u := by
              have : q₀ - (T r).a = (q₀ - z) + (z - (T r).a) := by abel
              simp only [τ, this, add_dotProduct, hzr, add_zero]
            have hq₀_en : eucNorm (q₀ - z) < η / 2 := by
              have : ‖q₀ - z‖ < η / 4 := by rw [dist_comm, dist_eq_norm] at hq₀d; exact hq₀d
              linarith [eucNorm_le_two_pi_norm (q₀ - z)]
            have hτ_lt : |τ| < η / 2 := by
              rw [hτ_eq]
              calc |dotProduct (q₀ - z) u| ≤ eucNorm (q₀ - z) * eucNorm u := abs_dotProduct_le _ _
                _ = eucNorm (q₀ - z) := by rw [hun, mul_one]
                _ < η / 2 := hq₀_en
            have hq'_d : eucNorm (q' - z) < η := by
              have : q' - z = (q₀ - z) - τ • u := by dsimp [q']; abel
              rw [this]
              calc eucNorm (q₀ - z - τ • u)
                  = eucNorm ((q₀ - z) + (-τ) • u) := by congr 1; ext j; simp; ring
                _ ≤ eucNorm (q₀ - z) + eucNorm ((-τ) • u) := eucNorm_add_le _ _
                _ = eucNorm (q₀ - z) + |τ| := by rw [eucNorm_smul, abs_neg, hun, mul_one]
                _ < η / 2 + η / 2 := add_lt_add hq₀_en hτ_lt
                _ = η := by ring
            have hτ_ne : τ ≠ 0 := fun h0 => hq₀U (by
              have := (hloc q' hq'r hq'_d).1; rw [show q' = q₀ by simp [q', h0]] at this; exact this)
            rcases lt_or_gt_of_ne hτ_ne with htn | htp
            · have hm : -τ ∈ Ioo (0 : ℝ) η := ⟨by linarith, by rw [abs_of_neg htn] at hτ_lt; linarith⟩
              have hwq := (hloc q' hq'r hq'_d).2.2.2 (-τ) hm
              have hq_eq : q' - (-τ) • u = q₀ := by dsimp [q']; ext j; simp
              rw [hq_eq] at hwq
              apply hnotP
              simp only [one_mul]; rw [hw2, ← hwq.2.2.2]; exact hq₀P
            · have hm : τ ∈ Ioo (0 : ℝ) η := ⟨htp, by rw [abs_of_pos htp] at hτ_lt; linarith⟩
              have hwq := (hloc q' hq'r hq'_d).2.2.2 τ hm
              have hq_eq : q' + τ • u = q₀ := by dsimp [q']; abel
              rw [hq_eq] at hwq
              have hPin_out : P_in (w (z + δ • u)) := by
                rw [hw1, ← hwq.2.2.1]; exact hq₀P
              let δ' := min δ s
              have hδ'_mem : δ' ∈ Ioo (0 : ℝ) η := ⟨lt_min hδ.1 hsp, (min_le_left _ _).trans_lt hδ.2⟩
              obtain ⟨hU1', _, hw1', _⟩ := (hloc z hzr (by simp [eucNorm, dotProduct, hη])).2.2.2 δ' hδ'_mem
              have hcl : z + δ' • u ∈ closure Ω := subset_closure (by
                rw [hΩdef]; exact ⟨hU1', by rw [hw1', ← hw1]; exact hPin_out⟩)
              have hdist' : eucNorm (y + v - (z + δ' • u)) < eucNorm d := by
                have hsub' : y + v - (z + δ' • u) = (s - δ') • u := by
                  ext j; have hj := congrFun hd_par j
                  simp only [d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith
                have h1 : eucNorm (y + v - (z + δ' • u)) = |s - δ'| := by
                  rw [hsub', eucNorm_smul, hun, mul_one]
                have h2 : eucNorm d = |s| := by
                  rw [hd_par, eucNorm_smul, hun, mul_one]
                rw [h1, h2, abs_of_pos hsp, abs_of_nonneg (by linarith [min_le_right δ s])]
                linarith [hδ'_mem.1]
              linarith [hzmin (z + δ' • u) hcl]
        · have := hd_par; ext j; have hj := congrFun this j; simp [d] at hj ⊢; linarith
  let perim (r : Fin m) (P_in : ℤ → Prop) : ℝ :=
    if h : (T r).normal ≠ 0 then
      (planeArea (T r).unitN (T r).a ((T r).unitN_dot_self h) (patch r P_in 1)).toReal +
      (planeArea (T r).unitN (T r).a ((T r).unitN_dot_self h) (patch r P_in (-1))).toReal
    else 0
  have hperim_eq : ∀ r (hr : r ∈ planes), ∀ P_in : ℤ → Prop,
      perim r P_in =
        (planeArea (T r).unitN (T r).a (hplane_hu r hr) (patch r P_in 1)).toReal +
        (planeArea (T r).unitN (T r).a (hplane_hu r hr) (patch r P_in (-1))).toReal :=
    fun r hr _ => dif_pos (hplane_nd r hr)
  have hlevel_bound : ∀ (P_in : ℤ → Prop) (Ω : Set Space),
      Ω = {x ∈ U | P_in (w x)} → IsOpen Ω → Bornology.IsBounded Ω →
      (36 * Real.pi) ^ (1 / 3 : ℝ) * (volume Ω).toReal ^ (2 / 3 : ℝ) ≤
        ∑ r ∈ planes, perim r P_in := by
    intro P_in Ω hΩdef hΩ_open hΩ_bdd
    by_cases hΩne : Ω.Nonempty
    · have harea_fin : ∀ r (hr : r ∈ planes), ∀ sgn : ℝ,
          planeArea (T r).unitN (T r).a (hplane_hu r hr) (patch r P_in sgn) ≠ ⊤ := by
        intro r hr sgn
        have hu := hplane_hu r hr
        have hr_nd := hplane_nd r hr
        have hsub : patch r P_in sgn ⊆ ⋃ i ∈ nondegIdx.filter (fun i => rep i = r), (T i).toSet := by
          intro p hp
          obtain ⟨i, hpi⟩ := mem_iUnion.mp hp.2.1
          obtain ⟨_, _, _, hrep_all, _, _⟩ := hgood_plane p hp.2.1 hp.2.2.1
          obtain ⟨hind, _⟩ := hrep_all i hpi
          have hrr' : rep i = r := by
            have hcr0 : crossProduct (T i).unitN (T r).unitN = 0 := by
              by_contra hcr
              exact hp.2.2.1 (hinter_sub_bad i r hind hr_nd hcr p
                ((T i).toSet_subset_unitPlane hpi) hp.1 (hS_le_R' p hp.2.1))
            have hpar := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hind) hu).mp hcr0
            have hoff : dotProduct ((T r).a - (T i).a) (T i).unitN = 0 := by
              have hsub' : (T r).a - (T i).a = (p - (T i).a) - (p - (T r).a) := by abel
              rw [hsub', sub_dotProduct, (T i).toSet_subset_unitPlane hpi, zero_sub]
              rcases hpar with h | h
              · rw [h, hp.1, neg_zero]
              · rw [show (T i).unitN = -(T r).unitN by rw [h], dotProduct_neg, hp.1, neg_zero, neg_zero]
            rw [hrep_eq i r ⟨hind, hr_nd, hcr0, hoff⟩, hplane_fix r hr]
          exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hind⟩, hrr'⟩, hpi⟩⟩
        set v₁ := (orthoFrame (T r).unitN hu).1
        set v₂ := (orthoFrame (T r).unitN hu).2
        refine lt_top_iff_ne_top.mp (lt_of_le_of_lt
          (b := volume {z : Fin 2 → ℝ | (T r).a + z 0 • v₁ + z 1 • v₂ ∈
            ⋃ i ∈ nondegIdx.filter (fun i => rep i = r), (T i).toSet}) ?_ ?_)
        · exact measure_mono (fun z hz => hsub hz)
        · have : volume {z : Fin 2 → ℝ | (T r).a + z 0 • v₁ + z 1 • v₂ ∈
              ⋃ i ∈ nondegIdx.filter (fun i => rep i = r), (T i).toSet} ≤
              ∑ i ∈ nondegIdx.filter (fun i => rep i = r),
                planeArea (T r).unitN (T r).a hu (T i).toSet := by
            have hrew : {z : Fin 2 → ℝ | (T r).a + z 0 • v₁ + z 1 • v₂ ∈
                ⋃ i ∈ nondegIdx.filter (fun i => rep i = r), (T i).toSet} =
                ⋃ i ∈ nondegIdx.filter (fun i => rep i = r),
                  {z : Fin 2 → ℝ | (T r).a + z 0 • v₁ + z 1 • v₂ ∈ (T i).toSet} := by
              ext z; simp
            rw [hrew]; exact measure_biUnion_finset_le _ _
          refine lt_of_le_of_lt this (ENNReal.sum_lt_top.mpr fun i hi => ?_)
          obtain ⟨hind, hri⟩ := Finset.mem_filter.mp hi
          have hind' := (Finset.mem_filter.mp hind).2
          have hsp : samePlane i r := by
            have := hrep_sp i hind; rwa [hri] at this
          have hpar := (unit_cross_eq_zero_iff hu ((T i).unitN_dot_self hind')).mp
            ((hsp_symm i r hsp).2.2.1)
          rw [(T i).planeArea_toSet hind' hu hpar (hsp_symm i r hsp).2.2.2]
          exact ENNReal.ofReal_lt_top
      set Per := ∑ r ∈ planes, perim r P_in
      have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) 1,
          (36 * Real.pi) ^ (1 / 3 : ℝ) * (volume Ω).toReal ^ (2 / 3 : ℝ) ≤ Per + Cbad * ε := by
        intro ε hε
        have hstep := isoperimetric_ball_step hΩ_open hΩ_bdd hΩne hε.1
        have hsub := hnbhd_sub P_in Ω hΩdef hΩ_open hΩ_bdd ε hε.1
        have hcl_eq : volume (closure Ω) = volume Ω := by
          have hsub_cl : closure Ω \ Ω ⊆ S := by
            rintro z ⟨hzcl, hznΩ⟩
            by_contra hnotS
            obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.isOpen_iff.mp hU_open z hnotS
            obtain ⟨δ₂, hδ₂, hlocw⟩ := hw_loc z hnotS
            obtain ⟨w₀, hw₀Ω, hw₀d⟩ := Metric.mem_closure_iff.mp hzcl (min δ₁ (δ₂ / 2)) (lt_min hδ₁ (by linarith))
            have hweq : w w₀ = w z := hlocw w₀ (by
              have h1 : ‖w₀ - z‖ < δ₂ / 2 := by rw [dist_comm, dist_eq_norm] at hw₀d; exact hw₀d.trans_le (min_le_right _ _)
              linarith [eucNorm_le_two_pi_norm (w₀ - z)])
            rw [hΩdef] at hw₀Ω hznΩ
            exact hznΩ ⟨hnotS, by rw [← hweq]; exact hw₀Ω.2⟩
          have hnull : volume (closure Ω \ Ω) = 0 := measure_mono_null hsub_cl hS_null
          have heq : closure Ω = Ω ∪ (closure Ω \ Ω) := (union_diff_cancel subset_closure).symm
          rw [heq]
          exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero])) (measure_mono subset_union_left)
        have hdiff_vol : volume ((Ω + eucBall ε) \ closure Ω) ≤
            ENNReal.ofReal (Cbad * ε ^ 2 + ε * Per) := by
          have h1 := (measure_mono (μ := (volume : Measure Space)) hsub).trans (measure_union_le _ _)
          have h2 : volume (⋃ r ∈ planes,
              ({x | ∃ p ∈ patch r P_in 1, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (T r).unitN} ∪
               {x | ∃ p ∈ patch r P_in (-1), ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (-(T r).unitN)})) ≤
              ENNReal.ofReal (ε * Per) := by
            calc _ ≤ ∑ r ∈ planes, volume
                      ({x | ∃ p ∈ patch r P_in 1, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (T r).unitN} ∪
                       {x | ∃ p ∈ patch r P_in (-1), ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (-(T r).unitN)}) :=
                    measure_biUnion_finset_le _ _
              _ ≤ ∑ r ∈ planes,
                    (volume {x | ∃ p ∈ patch r P_in 1, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (T r).unitN} +
                     volume {x | ∃ p ∈ patch r P_in (-1), ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (-(T r).unitN)}) :=
                    Finset.sum_le_sum fun r _ => measure_union_le _ _
              _ = ∑ r ∈ planes, ENNReal.ofReal (ε * perim r P_in) := by
                    refine Finset.sum_congr rfl fun r hr => ?_
                    have hr_nd := hplane_nd r hr
                    have hu := hplane_hu r hr
                    have hnu : dotProduct (-(T r).unitN) (-(T r).unitN) = 1 := by simp [hu]
                    have hsl1 := volume_plane_slab hu (hpatch_sub_plane r P_in 1) hε.1
                    have hsub2 : patch r P_in (-1) ⊆ {p | dotProduct (p - (T r).a) (-(T r).unitN) = 0} :=
                      fun p hp => by
                        change dotProduct (p - (T r).a) (-(T r).unitN) = 0
                        rw [dotProduct_neg, hp.1, neg_zero]
                    have hsl2 := volume_plane_slab hnu hsub2 hε.1
                    have harea_neg : planeArea (-(T r).unitN) (T r).a hnu (patch r P_in (-1)) =
                        planeArea (T r).unitN (T r).a hu (patch r P_in (-1)) := by
                      let S := patch r P_in (-1)
                      let u := (T r).unitN
                      have hu' : dotProduct u u = 1 := hu
                      let refl : Space ≃ₗ[ℝ] Space :=
                        { toFun := fun x => x - (2 * dotProduct x u) • u
                          invFun := fun x => x - (2 * dotProduct x u) • u
                          left_inv := fun x => by
                            ext i
                            simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hu',
                              mul_one, Pi.sub_apply, Pi.smul_apply]
                            ring
                          right_inv := fun x => by
                            ext i
                            simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hu',
                              mul_one, Pi.sub_apply, Pi.smul_apply]
                            ring
                          map_add' := fun x y => by
                            ext i
                            simp only [add_dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
                              smul_eq_mul]
                            ring
                          map_smul' := fun c x => by
                            ext i
                            simp only [smul_dotProduct, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
                              RingHom.id_apply]
                            ring }
                      have hrefl_mp : MeasurePreserving refl volume volume := by
                        have hnorm : ∀ x : Space, dotProduct (refl x) (refl x) = dotProduct x x := by
                          intro x
                          simp only [refl, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
                            sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
                            smul_eq_mul, hu', dotProduct_comm u x]
                          ring
                        let lie : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
                          { toLinearEquiv :=
                              (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.trans
                                (refl.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv)
                            norm_map' := fun x => by
                              rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
                                EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
                              have hx := hnorm x.ofLp
                              simp only [dotProduct] at hx
                              have hstep : ∀ y : Space, ∑ i : Fin 3, ‖y i‖ ^ 2 = ∑ i : Fin 3, y i * y i :=
                                fun y => Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
                              exact (hstep (refl x.ofLp)).trans (hx.trans (hstep x.ofLp).symm) }
                        exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).comp
                          lie.measurePreserving).comp
                          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
                      let slabP : Set Space := {x | ∃ p ∈ S, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • u}
                      let slabN : Set Space := {x | ∃ p ∈ S, ∃ t ∈ Ioo (0 : ℝ) ε, x = p + t • (-u)}
                      have hpre : (fun x => x - (T r).a) ⁻¹' (refl ⁻¹' ((fun x => x - (T r).a) '' slabP)) = slabN := by
                        ext x
                        constructor
                        · rintro ⟨y, ⟨p, hpS, t, ht, rfl⟩, hy⟩
                          have hpu : dotProduct (p - (T r).a) u = 0 := hpS.1
                          have hrx : refl (x - (T r).a) = p + t • u - (T r).a := hy.symm
                          have hx_eq : refl (refl (x - (T r).a)) = refl (p + t • u - (T r).a) := congrArg refl hrx
                          have hinv : refl (refl (x - (T r).a)) = x - (T r).a := refl.left_inv _
                          rw [hinv] at hx_eq
                          have hr_rhs : refl (p + t • u - (T r).a) = p + t • (-u) - (T r).a := by
                            simp only [refl, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                            have hdp : dotProduct (p + t • u - (T r).a) u = t := by
                              rw [show p + t • u - (T r).a = (p - (T r).a) + t • u by abel,
                                add_dotProduct, hpu, zero_add, smul_dotProduct, hu', smul_eq_mul, mul_one]
                            rw [hdp]; ext i; simp; ring
                          rw [hr_rhs] at hx_eq
                          refine ⟨p, hpS, t, ht, ?_⟩
                          ext i; have hi := congrFun hx_eq i; simp at hi ⊢; linarith
                        · rintro ⟨p, hpS, t, ht, rfl⟩
                          have hpu : dotProduct (p - (T r).a) u = 0 := hpS.1
                          refine ⟨p + t • u, ⟨p, hpS, t, ht, rfl⟩, ?_⟩
                          simp only [refl, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
                          have hdp : dotProduct (p + t • (-u) - (T r).a) u = -t := by
                            rw [show p + t • (-u) - (T r).a = (p - (T r).a) + (-t) • u by ext i; simp; ring,
                              add_dotProduct, hpu, zero_add, smul_dotProduct, hu', smul_eq_mul, mul_one]
                          rw [hdp]; ext i; simp; ring
                      have hslab_eq : volume slabN = volume slabP := by
                        rw [← hpre]
                        let eR : Space ≃ᵐ Space := refl.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
                        have hshift := measurePreserving_sub_right (volume : Measure Space) (T r).a
                        rw [show (fun x => x - (T r).a) ⁻¹' (refl ⁻¹' ((fun x => x - (T r).a) '' slabP)) =
                            (Homeomorph.subRight (T r).a).toMeasurableEquiv ⁻¹'
                              (eR ⁻¹' ((fun x => x - (T r).a) '' slabP)) from rfl,
                          hshift.measure_preimage_equiv,
                          hrefl_mp.measure_preimage_equiv (f := eR),
                          show (fun x => x - (T r).a) '' slabP =
                              (Homeomorph.addRight (T r).a).toMeasurableEquiv ⁻¹' slabP by
                            ext y; constructor
                            · rintro ⟨z, hz, rfl⟩; simpa using hz
                            · intro hy; exact ⟨y + (T r).a, hy, by abel⟩,
                          (measurePreserving_add_right (volume : Measure Space) (T r).a).measure_preimage_equiv]
                      have h1' := volume_plane_slab hnu hsub2 hε.1
                      have h2' := volume_plane_slab hu (hpatch_sub_plane r P_in (-1)) hε.1
                      exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hε.1).ne' ENNReal.ofReal_ne_top).mp
                        (by rw [← h1', hslab_eq, h2'])
                    rw [hsl1, hsl2, harea_neg, ← mul_add]
                    have hf1 := harea_fin r hr 1
                    have hf2 := harea_fin r hr (-1)
                    rw [hperim_eq r hr P_in, ← ENNReal.ofReal_toReal hf1, ← ENNReal.ofReal_toReal hf2,
                      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
                      ← ENNReal.ofReal_mul hε.1.le]
                    simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
              _ = ENNReal.ofReal (ε * Per) := by
                    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => by
                      have : 0 ≤ perim r P_in := by
                        dsimp [perim]; split_ifs <;> positivity
                      exact mul_nonneg hε.1.le this)]
                    congr 1; simp [Per, Finset.mul_sum]
          calc _ ≤ ENNReal.ofReal (Cbad * ε ^ 2) + ENNReal.ofReal (ε * Per) :=
                h1.trans (add_le_add (hbad_vol ε hε.1 hε.2.le) h2)
            _ = ENNReal.ofReal (Cbad * ε ^ 2 + ε * Per) :=
                (ENNReal.ofReal_add (by positivity) (mul_nonneg hε.1.le (Finset.sum_nonneg fun r _ => by
                  dsimp [perim]; split_ifs <;> positivity))).symm
        have hvol_le : volume (Ω + eucBall ε) ≤ volume (closure Ω) + volume ((Ω + eucBall ε) \ closure Ω) := by
          have : Ω + eucBall ε ⊆ closure Ω ∪ ((Ω + eucBall ε) \ closure Ω) := fun x hx => by
            by_cases h : x ∈ closure Ω
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩
          exact (measure_mono this).trans (measure_union_le _ _)
        have hfin_Ω : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
        have hreal : (volume (Ω + eucBall ε)).toReal - (volume Ω).toReal ≤ Cbad * ε ^ 2 + ε * Per := by
          rw [hcl_eq] at hvol_le
          have hle2 := hvol_le.trans (add_le_add le_rfl hdiff_vol)
          have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_Ω, ENNReal.ofReal_ne_top⟩) hle2
          rw [ENNReal.toReal_add hfin_Ω ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by
              have hP_nn : 0 ≤ Per := Finset.sum_nonneg fun r _ => by dsimp [perim]; split_ifs <;> positivity
              exact add_nonneg (mul_nonneg hCbad_nn (sq_nonneg _)) (mul_nonneg hε.1.le hP_nn))] at htr
          linarith
        have hcomb := hstep.trans hreal
        have hdiv : (36 * Real.pi) ^ (1 / 3 : ℝ) * (volume Ω).toReal ^ (2 / 3 : ℝ) * ε ≤ (Per + Cbad * ε) * ε := by
          linarith
        exact le_of_mul_le_mul_right hdiv hε.1
      have htend : Tendsto (fun ε : ℝ => Per + Cbad * ε) (𝓝[>] 0) (𝓝 Per) := by
        have hc : Continuous (fun ε : ℝ => Per + Cbad * ε) := by fun_prop
        simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      exact ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hε_bound ε hε)
    · rw [Set.not_nonempty_iff_eq_empty.mp hΩne, measure_empty, ENNReal.toReal_zero,
        Real.zero_rpow (by norm_num), mul_zero]
      exact Finset.sum_nonneg fun r _ => by dsimp [perim]; split_ifs <;> positivity
  have hsum_bound :
      (36 * Real.pi) ^ (1 / 3 : ℝ) *
        ∑ k ∈ Finset.Icc 1 K, ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ)) ≤
        ∑ i : Fin m, (T i).area := by
    have h1 : ∀ k ∈ Finset.Icc 1 K,
        (36 * Real.pi) ^ (1 / 3 : ℝ) * ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ)) ≤
        ∑ r ∈ planes, (perim r (fun z => (k : ℤ) ≤ z) + perim r (fun z => z ≤ -(k : ℤ))) := by
      intro k hk
      have hp := hlevel_bound (fun z => (k : ℤ) ≤ z) (Ωp k) rfl (hΩp_open k) (hΩp_bdd k hk)
      have hn := hlevel_bound (fun z => z ≤ -(k : ℤ)) (Ωn k) rfl (hΩn_open k) (hΩn_bdd k hk)
      have hadd := add_le_add hp hn
      rw [← mul_add, ← Finset.sum_add_distrib] at hadd
      exact hadd
    have h2 : ∑ k ∈ Finset.Icc 1 K,
        (36 * Real.pi) ^ (1 / 3 : ℝ) * ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ)) ≤
        ∑ r ∈ planes, ∑ i ∈ nondegIdx.filter (fun i => rep i = r), (T i).area := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ r ∈ planes,
              (perim r (fun z => (k : ℤ) ≤ z) + perim r (fun z => z ≤ -(k : ℤ))) :=
            Finset.sum_le_sum h1
        _ = ∑ r ∈ planes, ∑ k ∈ Finset.Icc 1 K,
              (perim r (fun z => (k : ℤ) ≤ z) + perim r (fun z => z ≤ -(k : ℤ))) :=
            Finset.sum_comm
        _ ≤ ∑ r ∈ planes, ∑ i ∈ nondegIdx.filter (fun i => rep i = r), (T i).area := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_nd := hplane_nd r hr
            have hu := hplane_hu r hr
            set v₁ := (orthoFrame (T r).unitN hu).1
            set v₂ := (orthoFrame (T r).unitN hu).2
            let φ (z : Fin 2 → ℝ) : Space := (T r).a + z 0 • v₁ + z 1 • v₂
            let Aset (S₀ : Set Space) : Set (Fin 2 → ℝ) := {z | φ z ∈ S₀}
            have htri_sum :
                (∑ i ∈ nondegIdx.filter (fun i => rep i = r), (T i).area) =
                (∫⁻ z : Fin 2 → ℝ, ∑ i ∈ nondegIdx.filter (fun i => rep i = r),
                  (Aset (T i).toSet).indicator (fun _ => (1 : ENNReal)) z).toReal := by
              rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (by
                have hc : Continuous φ := by fun_prop
                exact (T i).toSet_isCompact.isClosed.measurableSet.preimage hc.measurable)]
              have heq_i : ∀ i ∈ nondegIdx.filter (fun i => rep i = r),
                  ∫⁻ z, (Aset (T i).toSet).indicator (fun _ => (1 : ENNReal)) z =
                  ENNReal.ofReal (T i).area := by
                intro i hi
                obtain ⟨hind, hri⟩ := Finset.mem_filter.mp hi
                have hind' := (Finset.mem_filter.mp hind).2
                have hsp : samePlane i r := by
                  have := hrep_sp i hind; rwa [hri] at this
                have hpar := (unit_cross_eq_zero_iff hu ((T i).unitN_dot_self hind')).mp
                  (hsp_symm i r hsp).2.2.1
                have hm : MeasurableSet (Aset (T i).toSet) := by
                  have hc : Continuous φ := by fun_prop
                  exact (T i).toSet_isCompact.isClosed.measurableSet.preimage hc.measurable
                rw [show (fun _ => (1 : ENNReal)) = 1 from rfl, lintegral_indicator_one hm]
                exact (T i).planeArea_toSet hind' hu hpar (hsp_symm i r hsp).2.2.2
              rw [Finset.sum_congr rfl heq_i, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (T i).area_nonneg),
                ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => (T i).area_nonneg)]
            have hpatch_int : ∀ (P_in : ℤ → Prop) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
                (planeArea (T r).unitN (T r).a hu (patch r P_in sgn)).toReal =
                (∫⁻ z, (Aset (patch r P_in sgn)).indicator (fun _ => (1 : ENNReal)) z).toReal := by
              intro P_in sgn hsgn
              have hm := hpatch_meas r hr P_in sgn hsgn hu
              congr 1; exact (lintegral_indicator_one hm).symm
            have hpt : ∀ z : Fin 2 → ℝ,
                (∑ k ∈ Finset.Icc 1 K,
                  ((Aset (patch r (fun a => (k : ℤ) ≤ a) 1)).indicator (fun _ => (1 : ENNReal)) z +
                   (Aset (patch r (fun a => (k : ℤ) ≤ a) (-1))).indicator (fun _ => (1 : ENNReal)) z +
                   (Aset (patch r (fun a => a ≤ -(k : ℤ)) 1)).indicator (fun _ => (1 : ENNReal)) z +
                   (Aset (patch r (fun a => a ≤ -(k : ℤ)) (-1))).indicator (fun _ => (1 : ENNReal)) z)) ≤
                ∑ i ∈ nondegIdx.filter (fun i => rep i = r),
                  (Aset (T i).toSet).indicator (fun _ => (1 : ENNReal)) z := by
              intro z
              let p := φ z
              by_cases hp : p ∈ S ∧ p ∉ badSet
              · obtain ⟨η, hη, hloc⟩ := hlocal_sheet r hr p (by
                  have hpr := orthoFrame_props hu
                  change dotProduct ((T r).a + z 0 • v₁ + z 1 • v₂ - (T r).a) (T r).unitN = 0
                  have : (T r).a + z 0 • v₁ + z 1 • v₂ - (T r).a = z 0 • v₁ + z 1 • v₂ := by abel
                  rw [this, add_dotProduct, smul_dotProduct, smul_dotProduct,
                    dotProduct_comm v₁ _, hpr.2.2.2.1, dotProduct_comm v₂ _, hpr.2.2.2.2.1]; simp) hp.1 hp.2
                obtain ⟨r', _, _, hrep_all, _, hjump_ex⟩ := hgood_plane p hp.1 hp.2
                obtain ⟨δ₀, hδ₀, hjump⟩ := hjump_ex
                let δ := min (η / 2) (δ₀ / 2)
                have hδ0 : δ ∈ Ioo (0 : ℝ) δ₀ := ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
                have hδ_η : δ ∈ Ioo (0 : ℝ) η := ⟨hδ0.1, (min_le_left _ _).trans_lt (by linarith)⟩
                obtain ⟨hU1, hU2, hjb⟩ := hjump δ hδ0
                have hpr_eq : r = r' := by
                  obtain ⟨i, hpi⟩ := mem_iUnion.mp hp.1
                  obtain ⟨hind, hri⟩ := hrep_all i hpi
                  have hpr_p : dotProduct (p - (T r).a) (T r).unitN = 0 := by
                    have hpr := orthoFrame_props hu
                    change dotProduct ((T r).a + z 0 • v₁ + z 1 • v₂ - (T r).a) (T r).unitN = 0
                    have : (T r).a + z 0 • v₁ + z 1 • v₂ - (T r).a = z 0 • v₁ + z 1 • v₂ := by abel
                    rw [this, add_dotProduct, smul_dotProduct, smul_dotProduct,
                      dotProduct_comm v₁ _, hpr.2.2.2.1, dotProduct_comm v₂ _, hpr.2.2.2.2.1]; simp
                  have hcr0 : crossProduct (T i).unitN (T r).unitN = 0 := by
                    by_contra hcr
                    exact hp.2 (hinter_sub_bad i r hind hr_nd hcr p ((T i).toSet_subset_unitPlane hpi) hpr_p (hS_le_R' p hp.1))
                  have hpar := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hind) hu).mp hcr0
                  have hoff : dotProduct ((T r).a - (T i).a) (T i).unitN = 0 := by
                    have hsub' : (T r).a - (T i).a = (p - (T i).a) - (p - (T r).a) := by abel
                    rw [hsub', sub_dotProduct, (T i).toSet_subset_unitPlane hpi, zero_sub]
                    rcases hpar with h | h
                    · rw [h, hpr_p, neg_zero]
                    · rw [show (T i).unitN = -(T r).unitN by rw [h], dotProduct_neg, hpr_p, neg_zero, neg_zero]
                  rw [← hplane_fix r hr, ← hrep_eq i r ⟨hind, hr_nd, hcr0, hoff⟩, hri]
                subst hpr_eq
                set a := w (p + δ • (T r).unitN)
                set b := w (p - δ • (T r).unitN)
                have hloc_p := (hloc p (by
                  have hpr := orthoFrame_props hu
                  change dotProduct ((T r).a + z 0 • v₁ + z 1 • v₂ - (T r).a) (T r).unitN = 0
                  have : (T r).a + z 0 • v₁ + z 1 • v₂ - (T r).a = z 0 • v₁ + z 1 • v₂ := by abel
                  rw [this, add_dotProduct, smul_dotProduct, smul_dotProduct,
                    dotProduct_comm v₁ _, hpr.2.2.2.1, dotProduct_comm v₂ _, hpr.2.2.2.2.1]; simp)
                  (by simp [eucNorm, dotProduct, hη])).2.2.2
                have hmem_ind : ∀ (P_in : ℤ → Prop) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
                    (Aset (patch r P_in sgn)).indicator (fun _ => (1 : ENNReal)) z =
                    if (if sgn = 1 then ¬ P_in a ∧ P_in b else ¬ P_in b ∧ P_in a) then 1 else 0 := by
                  intro P_in sgn hsgn
                  have hiff : p ∈ patch r P_in sgn ↔
                      (if sgn = 1 then ¬ P_in a ∧ P_in b else ¬ P_in b ∧ P_in a) := by
                    constructor
                    · rintro ⟨_, _, _, δ₁, hδ₁, hc⟩
                      let δ' := min δ (δ₁ / 2)
                      have hδ'1 : δ' ∈ Ioo (0 : ℝ) δ₁ := ⟨lt_min hδ0.1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
                      have hδ'η : δ' ∈ Ioo (0 : ℝ) η := ⟨hδ'1.1, (min_le_left _ _).trans_lt hδ_η.2⟩
                      have hc' := hc δ' hδ'1
                      have hw_eq1 : w (p + δ' • (T r).unitN) = a := by
                        rw [(hloc_p δ' hδ'η).2.2.1, ← (hloc_p δ hδ_η).2.2.1]
                      have hw_eq2 : w (p - δ' • (T r).unitN) = b := by
                        rw [(hloc_p δ' hδ'η).2.2.2, ← (hloc_p δ hδ_η).2.2.2]
                      rcases hsgn with rfl | rfl
                      · simp only [one_mul, ↓reduceIte] at hc' ⊢; rw [hw_eq1, hw_eq2] at hc'; exact hc'.2.2
                      · simp only [neg_one_mul, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hc' ⊢
                        rw [show p + -δ' • (T r).unitN = p - δ' • (T r).unitN by ext j; simp; ring,
                          show p - -δ' • (T r).unitN = p + δ' • (T r).unitN by ext j; simp,
                          hw_eq1, hw_eq2] at hc'; exact hc'.2.2
                    · intro hcond
                      refine ⟨by
                        have hpr := orthoFrame_props hu
                        change dotProduct ((T r).a + z 0 • v₁ + z 1 • v₂ - (T r).a) (T r).unitN = 0
                        have : (T r).a + z 0 • v₁ + z 1 • v₂ - (T r).a = z 0 • v₁ + z 1 • v₂ := by abel
                        rw [this, add_dotProduct, smul_dotProduct, smul_dotProduct,
                          dotProduct_comm v₁ _, hpr.2.2.2.1, dotProduct_comm v₂ _, hpr.2.2.2.2.1]; simp,
                        hp.1, hp.2, η, hη, fun δ' hδ' => ?_⟩
                      obtain ⟨hU1', hU2', hw1', hw2'⟩ := hloc_p δ' hδ'
                      have hwa : w (p + δ' • (T r).unitN) = a := by rw [hw1', ← (hloc_p δ hδ_η).2.2.1]
                      have hwb : w (p - δ' • (T r).unitN) = b := by rw [hw2', ← (hloc_p δ hδ_η).2.2.2]
                      rcases hsgn with rfl | rfl
                      · simp only [↓reduceIte, one_mul] at hcond ⊢
                        exact ⟨hU1', hU2', by rw [hwa]; exact hcond.1, by rw [hwb]; exact hcond.2⟩
                      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul] at hcond ⊢
                        rw [show p + -δ' • (T r).unitN = p - δ' • (T r).unitN by ext j; simp; ring,
                          show p - -δ' • (T r).unitN = p + δ' • (T r).unitN by ext j; simp]
                        exact ⟨hU2', hU1', by rw [hwb]; exact hcond.1, by rw [hwa]; exact hcond.2⟩
                  by_cases hm : p ∈ patch r P_in sgn
                  · simp [Set.indicator_of_mem (show z ∈ Aset (patch r P_in sgn) from hm), hiff.mp hm]
                  · simp [Set.indicator_of_notMem (show z ∉ Aset (patch r P_in sgn) from hm),
                      show ¬ (if sgn = 1 then ¬ P_in a ∧ P_in b else ¬ P_in b ∧ P_in a) from mt hiff.mpr hm]
                have hrhs_eq :
                    (∑ i ∈ nondegIdx.filter (fun i => rep i = r),
                      (Aset (T i).toSet).indicator (fun _ => (1 : ENNReal)) z) =
                    ENNReal.ofReal ((Finset.univ.filter fun i : Fin m => p ∈ (T i).toSet).card : ℝ) := by
                  have hf_eq : (nondegIdx.filter (fun i => rep i = r)).filter (fun i => p ∈ (T i).toSet) =
                      Finset.univ.filter (fun i : Fin m => p ∈ (T i).toSet) := by
                    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · exact fun h => h.2
                    · intro hpi; obtain ⟨hind, hri⟩ := hrep_all i hpi
                      exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hind⟩, hri⟩, hpi⟩
                  have hboole : ∀ i ∈ nondegIdx.filter (fun i => rep i = r),
                      (Aset (T i).toSet).indicator (fun _ => (1 : ENNReal)) z =
                      if p ∈ (T i).toSet then (1 : ENNReal) else 0 := fun i _ => by
                    by_cases h : p ∈ (T i).toSet
                    · simp [Set.indicator_of_mem (show z ∈ Aset (T i).toSet from h), h]
                    · simp [Set.indicator_of_notMem (show z ∉ Aset (T i).toSet from h), h]
                  rw [Finset.sum_congr rfl hboole, Finset.sum_boole, hf_eq]
                  simp
                have hlim : (∑ k ∈ Finset.Icc 1 K,
                    ((Aset (patch r (fun x => (k : ℤ) ≤ x) 1)).indicator (fun _ => (1 : ENNReal)) z +
                     (Aset (patch r (fun x => (k : ℤ) ≤ x) (-1))).indicator (fun _ => (1 : ENNReal)) z +
                     (Aset (patch r (fun x => x ≤ -(k : ℤ)) 1)).indicator (fun _ => (1 : ENNReal)) z +
                     (Aset (patch r (fun x => x ≤ -(k : ℤ)) (-1))).indicator (fun _ => (1 : ENNReal)) z)) =
                    ENNReal.ofReal |(b - a : ℝ)| := by
                  rw [← int_level_jump_sum b a K (hw_bd _ hU2) (hw_bd _ hU1),
                    ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp only [hmem_ind _ 1 (Or.inl rfl), hmem_ind _ (-1) (Or.inr rfl),
                    ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num, not_le]
                  rw [ENNReal.ofReal_add (by positivity) (by positivity),
                      ENNReal.ofReal_add (by positivity) (by positivity),
                      ENNReal.ofReal_add (by positivity) (by positivity)]
                  have hof_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) →
                      (if P then (1 : ENNReal) else 0) = ENNReal.ofReal (if Q then (1 : ℝ) else 0) := by
                    intro P Q _ _ hpq
                    by_cases hP : P
                    · rw [if_pos hP, if_pos (hpq.mp hP), ENNReal.ofReal_one]
                    · rw [if_neg hP, if_neg (mt hpq.mpr hP), ENNReal.ofReal_zero]
                  have hsw : ∀ P Q : Prop, (P ∧ Q) ↔ (Q ∧ P) := fun _ _ => and_comm
                  congr 1; congr 1; congr 1
                  · exact hof_ite _ _ (hsw _ _)
                  · exact hof_ite _ _ (hsw _ _)
                  · exact hof_ite _ _ (hsw _ _)
                  · exact hof_ite _ _ (hsw _ _)
                rw [hlim, hrhs_eq]
                exact ENNReal.ofReal_le_ofReal (by rw [abs_sub_comm]; exact hjb)
              · have hz0 : ∀ P_in sgn, (Aset (patch r P_in sgn)).indicator (fun _ => (1 : ENNReal)) z = 0 := by
                  intro P_in sgn
                  refine Set.indicator_of_notMem ?_ _
                  intro hmem; exact hp ⟨hmem.2.1, hmem.2.2.1⟩
                simp [hz0]
            have hlint_le := lintegral_mono (μ := (volume : Measure (Fin 2 → ℝ))) hpt
            have hfin_rhs : (∫⁻ z, ∑ i ∈ nondegIdx.filter (fun i => rep i = r),
                (Aset (T i).toSet).indicator (fun _ => (1 : ENNReal)) z) ≠ ⊤ := by
              rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (by
                have hc : Continuous φ := by fun_prop
                exact (T i).toSet_isCompact.isClosed.measurableSet.preimage hc.measurable)]
              refine (ENNReal.sum_lt_top.mpr fun i hi => ?_).ne
              obtain ⟨hind, hri⟩ := Finset.mem_filter.mp hi
              have hind' := (Finset.mem_filter.mp hind).2
              have hsp : samePlane i r := by have := hrep_sp i hind; rwa [hri] at this
              have hpar := (unit_cross_eq_zero_iff hu ((T i).unitN_dot_self hind')).mp (hsp_symm i r hsp).2.2.1
              have hm : MeasurableSet (Aset (T i).toSet) := by
                have hc : Continuous φ := by fun_prop
                exact (T i).toSet_isCompact.isClosed.measurableSet.preimage hc.measurable
              rw [show (fun _ => (1 : ENNReal)) = 1 from rfl, lintegral_indicator_one hm]
              change planeArea (T r).unitN (T r).a hu (T i).toSet < ⊤
              rw [(T i).planeArea_toSet hind' hu hpar (hsp_symm i r hsp).2.2.2]
              exact ENNReal.ofReal_lt_top
            have hreal_le := ENNReal.toReal_mono hfin_rhs hlint_le
            rw [← htri_sum] at hreal_le
            refine le_trans ?_ hreal_le
            have hterm_fin : ∀ k ∈ Finset.Icc 1 K, ∀ (P_in : ℤ → Prop) (sgn : ℝ),
                (sgn = 1 ∨ sgn = -1) →
                (∫⁻ z, (Aset (patch r P_in sgn)).indicator (fun _ => (1 : ENNReal)) z) ≠ ⊤ := by
              intro k _ P_in sgn hsgn
              refine (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin_rhs)).ne
              refine lintegral_mono (μ := (volume : Measure (Fin 2 → ℝ))) fun z => ?_
              by_cases hmem : φ z ∈ patch r P_in sgn
              · obtain ⟨i, hpi⟩ := mem_iUnion.mp hmem.2.1
                obtain ⟨_, _, _, hrep_all, _, _⟩ := hgood_plane (φ z) hmem.2.1 hmem.2.2.1
                obtain ⟨hind, hri⟩ := hrep_all i hpi
                have hrr' : rep i = r := by
                  have hcr0 : crossProduct (T i).unitN (T r).unitN = 0 := by
                    by_contra hcr
                    exact hmem.2.2.1 (hinter_sub_bad i r hind hr_nd hcr (φ z)
                      ((T i).toSet_subset_unitPlane hpi) hmem.1 (hS_le_R' (φ z) hmem.2.1))
                  have hpar := (unit_cross_eq_zero_iff ((T i).unitN_dot_self hind) hu).mp hcr0
                  have hoff : dotProduct ((T r).a - (T i).a) (T i).unitN = 0 := by
                    have hsub' : (T r).a - (T i).a = (φ z - (T i).a) - (φ z - (T r).a) := by abel
                    rw [hsub', sub_dotProduct, (T i).toSet_subset_unitPlane hpi, zero_sub]
                    rcases hpar with h | h
                    · rw [h, hmem.1, neg_zero]
                    · rw [show (T i).unitN = -(T r).unitN by rw [h], dotProduct_neg, hmem.1, neg_zero, neg_zero]
                  rw [hrep_eq i r ⟨hind, hr_nd, hcr0, hoff⟩, hplane_fix r hr]
                have himem : i ∈ nondegIdx.filter (fun i => rep i = r) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hind⟩, hrr'⟩
                calc (Aset (patch r P_in sgn)).indicator (fun _ => (1 : ENNReal)) z
                    = 1 := Set.indicator_of_mem (show z ∈ Aset (patch r P_in sgn) from hmem) _
                  _ = (Aset (T i).toSet).indicator (fun _ => (1 : ENNReal)) z :=
                        (Set.indicator_of_mem (show z ∈ Aset (T i).toSet from hpi) (fun _ => (1 : ENNReal))).symm
                  _ ≤ ∑ j ∈ nondegIdx.filter (fun j => rep j = r),
                        (Aset (T j).toSet).indicator (fun _ => (1 : ENNReal)) z :=
                        Finset.single_le_sum
                          (f := fun j => (Aset (T j).toSet).indicator (fun _ => (1 : ENNReal)) z)
                          (fun _ _ => by simp) himem
              · simp [Set.indicator_of_notMem (show z ∉ Aset (patch r P_in sgn) from hmem)]
            have hadd4 : ∀ f1 f2 f3 f4 : (Fin 2 → ℝ) → ENNReal,
                Measurable f1 → Measurable f2 → Measurable f3 →
                ∫⁻ z, (f1 z + f2 z + f3 z + f4 z) =
                  (∫⁻ z, f1 z) + (∫⁻ z, f2 z) + (∫⁻ z, f3 z) + (∫⁻ z, f4 z) := by
              intro f1 f2 f3 f4 m1 m2 m3
              calc ∫⁻ z, (f1 z + f2 z + f3 z + f4 z)
                  = (∫⁻ z, (f1 z + f2 z + f3 z)) + ∫⁻ z, f4 z :=
                      lintegral_add_left (f := fun z => f1 z + f2 z + f3 z) ((m1.add m2).add m3) f4
                _ = ((∫⁻ z, (f1 z + f2 z)) + ∫⁻ z, f3 z) + ∫⁻ z, f4 z := by
                      rw [lintegral_add_left (f := fun z => f1 z + f2 z) (m1.add m2) f3]
                _ = (((∫⁻ z, f1 z) + ∫⁻ z, f2 z) + ∫⁻ z, f3 z) + ∫⁻ z, f4 z := by
                      rw [lintegral_add_left (f := f1) m1 f2]
            rw [lintegral_finsetSum _ fun k _ => by
              have h1m := hpatch_meas r hr (fun a => (k : ℤ) ≤ a) 1 (Or.inl rfl) hu
              have h2m := hpatch_meas r hr (fun a => (k : ℤ) ≤ a) (-1) (Or.inr rfl) hu
              have h3m := hpatch_meas r hr (fun a => a ≤ -(k : ℤ)) 1 (Or.inl rfl) hu
              have h4m := hpatch_meas r hr (fun a => a ≤ -(k : ℤ)) (-1) (Or.inr rfl) hu
              exact (((measurable_const.indicator h1m).add (measurable_const.indicator h2m)).add
                (measurable_const.indicator h3m)).add (measurable_const.indicator h4m)]
            rw [ENNReal.toReal_sum (fun k hk => by
              have h1m : MeasurableSet (Aset (patch r (fun a => (k : ℤ) ≤ a) 1)) :=
                hpatch_meas r hr (fun a => (k : ℤ) ≤ a) 1 (Or.inl rfl) hu
              have h2m : MeasurableSet (Aset (patch r (fun a => (k : ℤ) ≤ a) (-1))) :=
                hpatch_meas r hr (fun a => (k : ℤ) ≤ a) (-1) (Or.inr rfl) hu
              have h3m : MeasurableSet (Aset (patch r (fun a => a ≤ -(k : ℤ)) 1)) :=
                hpatch_meas r hr (fun a => a ≤ -(k : ℤ)) 1 (Or.inl rfl) hu
              rw [hadd4 _ _ _ _ (measurable_const.indicator h1m) (measurable_const.indicator h2m)
                (measurable_const.indicator h3m)]
              have f1 := hterm_fin k hk (fun a => (k : ℤ) ≤ a) 1 (Or.inl rfl)
              have f2 := hterm_fin k hk (fun a => (k : ℤ) ≤ a) (-1) (Or.inr rfl)
              have f3 := hterm_fin k hk (fun a => a ≤ -(k : ℤ)) 1 (Or.inl rfl)
              have f4 := hterm_fin k hk (fun a => a ≤ -(k : ℤ)) (-1) (Or.inr rfl)
              exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨f1, f2⟩, f3⟩, f4⟩)]
            refine Finset.sum_le_sum fun k hk => ?_
            have h1m : MeasurableSet (Aset (patch r (fun a => (k : ℤ) ≤ a) 1)) :=
              hpatch_meas r hr (fun a => (k : ℤ) ≤ a) 1 (Or.inl rfl) hu
            have h2m : MeasurableSet (Aset (patch r (fun a => (k : ℤ) ≤ a) (-1))) :=
              hpatch_meas r hr (fun a => (k : ℤ) ≤ a) (-1) (Or.inr rfl) hu
            have h3m : MeasurableSet (Aset (patch r (fun a => a ≤ -(k : ℤ)) 1)) :=
              hpatch_meas r hr (fun a => a ≤ -(k : ℤ)) 1 (Or.inl rfl) hu
            have f1 := hterm_fin k hk (fun a => (k : ℤ) ≤ a) 1 (Or.inl rfl)
            have f2 := hterm_fin k hk (fun a => (k : ℤ) ≤ a) (-1) (Or.inr rfl)
            have f3 := hterm_fin k hk (fun a => a ≤ -(k : ℤ)) 1 (Or.inl rfl)
            have f4 := hterm_fin k hk (fun a => a ≤ -(k : ℤ)) (-1) (Or.inr rfl)
            rw [hadd4 _ _ _ _ (measurable_const.indicator h1m) (measurable_const.indicator h2m)
                  (measurable_const.indicator h3m),
                ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨f1, f2⟩, f3⟩) f4,
                ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨f1, f2⟩) f3,
                ENNReal.toReal_add f1 f2]
            simp_rw [hperim_eq r hr, hpatch_int _ 1 (Or.inl rfl), hpatch_int _ (-1) (Or.inr rfl)]
            linarith
    rw [Finset.mul_sum]
    refine h2.trans ?_
    have hdisj_sum : (∑ r ∈ planes, ∑ i ∈ nondegIdx.filter (fun i => rep i = r), (T i).area) =
        ∑ i ∈ nondegIdx, (T i).area := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨rep i, Finset.mem_image_of_mem rep hi, hi, rfl⟩⟩
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
          hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    rw [hdisj_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => (T i).area_nonneg
  let a : Fin (2 * K) → ℝ := fun j =>
    if j.val < K then (volume (Ωp (j.val + 1))).toReal else (volume (Ωn (j.val - K + 1))).toReal
  have ha_nn : ∀ j, 0 ≤ a j := fun j => by dsimp [a]; split_ifs <;> exact ENNReal.toReal_nonneg
  have hsum_a : ∑ j : Fin (2 * K), a j =
      ∑ k ∈ Finset.Icc 1 K, ((volume (Ωp k)).toReal + (volume (Ωn k)).toReal) := by
    rw [Finset.sum_add_distrib,
      (Equiv.sum_comp (finCongr (two_mul K).symm) a).symm, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_bij (fun j _ => j.val + 1)
        (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by omega))
        (fun k hk => ⟨⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
          Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun j _ => by simp [a, j.isLt])
    · refine Finset.sum_bij (fun j _ => j.val + 1)
        (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by omega))
        (fun k hk => ⟨⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
          Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun j _ => by simp [a])
  have hsum_23 : ∑ j : Fin (2 * K), (a j ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      ∑ j : Fin (2 * K), a j := Finset.sum_congr rfl fun j _ => by
    rw [← Real.rpow_mul (ha_nn j)]; norm_num
  have hsum_23_eq : ∑ j : Fin (2 * K), a j ^ (2 / 3 : ℝ) =
      ∑ k ∈ Finset.Icc 1 K, ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ)) := by
    rw [Finset.sum_add_distrib,
      (Equiv.sum_comp (finCongr (two_mul K).symm) (fun j => a j ^ (2 / 3 : ℝ))).symm, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_bij (fun j _ => j.val + 1)
        (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by omega))
        (fun k hk => ⟨⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
          Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun j _ => by simp [a, j.isLt])
    · refine Finset.sum_bij (fun j _ => j.val + 1)
        (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by omega))
        (fun k hk => ⟨⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega⟩,
          Finset.mem_univ _, by dsimp; have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun j _ => by simp [a])
  have hell := sum_rpow_three_halves_le Finset.univ (fun j => a j ^ (2 / 3 : ℝ))
    (fun j _ => Real.rpow_nonneg (ha_nn j) _)
  rw [hsum_23, hsum_a, hsum_23_eq] at hell
  set Vsum := ∑ k ∈ Finset.Icc 1 K, ((volume (Ωp k)).toReal + (volume (Ωn k)).toReal)
  set Asum := ∑ i : Fin m, (T i).area
  have hAsum_nn : 0 ≤ Asum := Finset.sum_nonneg fun i _ => (T i).area_nonneg
  have hVsum_nn : 0 ≤ Vsum := Finset.sum_nonneg fun _ _ => add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hpow2 : Vsum ^ 2 ≤ ((∑ k ∈ Finset.Icc 1 K,
      ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hVsum_nn hell 2
  have hcube_eq : ((∑ k ∈ Finset.Icc 1 K,
      ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ)) ^ 2 =
      (∑ k ∈ Finset.Icc 1 K,
        ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ))) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ =>
      add_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    norm_num
  have hmul_cube := pow_le_pow_left₀ (by positivity : 0 ≤ (36 * Real.pi) ^ (1 / 3 : ℝ) *
      ∑ k ∈ Finset.Icc 1 K, ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ)))
    hsum_bound 3
  rw [mul_pow, ← Real.rpow_natCast ((36 * Real.pi) ^ (1 / 3 : ℝ)),
    ← Real.rpow_mul (by positivity : 0 ≤ 36 * Real.pi)] at hmul_cube
  norm_num at hmul_cube
  rw [le_div_iff₀ (by positivity : 0 < 36 * Real.pi)]
  calc Vsum ^ 2 * (36 * Real.pi)
      ≤ ((∑ k ∈ Finset.Icc 1 K,
            ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ))) ^ (3 / 2 : ℝ)) ^ 2 *
          (36 * Real.pi) := mul_le_mul_of_nonneg_right hpow2 (by positivity)
    _ = 36 * Real.pi * (∑ k ∈ Finset.Icc 1 K,
          ((volume (Ωp k)).toReal ^ (2 / 3 : ℝ) + (volume (Ωn k)).toReal ^ (2 / 3 : ℝ))) ^ 3 := by
        rw [hcube_eq, mul_comm]
    _ ≤ Asum ^ 3 := hmul_cube
noncomputable def coulomb (z : Space) : Space :=
  (eucNorm z ^ 3)⁻¹ • z
def Tri.param (T : Tri) (s t : ℝ) : Space :=
  T.a + s • T.e1 + t • T.e2
noncomputable def segIntegral (F : Space → Space) (u v : Space) : ℝ :=
  ∫ t in (0 : ℝ)..1, dotProduct (F (u + t • (v - u))) (v - u)
lemma segIntegral_self (F : Space → Space) (u : Space) : segIntegral F u u = 0 := by
  simp [segIntegral, dotProduct]
lemma segIntegral_swap (F : Space → Space) (u v : Space) :
    segIntegral F v u = -segIntegral F u v := by
  unfold segIntegral
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => dotProduct (F (u + t • (v - u))) (v - u)) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hcomp
  rw [show (fun t : ℝ => dotProduct (F (v + t • (u - v))) (u - v)) =
      fun t : ℝ => -dotProduct (F (u + (1 - t) • (v - u))) (v - u) by
    ext t
    have hp : v + t • (u - v) = u + (1 - t) • (v - u) := by ext i; simp; ring
    have hd : u - v = -(v - u) := by abel
    rw [hp, hd, dotProduct_neg]]
  rw [intervalIntegral.integral_neg, hcomp]
noncomputable def solidAngle (T : Tri) (x : Space) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s),
    dotProduct (coulomb (T.param s t - x)) T.normal
noncomputable def windingNum {m : ℕ} (T : Fin m → Tri) (x : Space) : ℝ :=
  (4 * Real.pi)⁻¹ * ∑ i : Fin m, solidAngle (T i) x
def IsClosedMesh {m : ℕ} (T : Fin m → Tri) : Prop :=
  ∀ F : Space → Space, ContinuousOn F (⋃ i : Fin m, (T i).edgeSet) →
    (∑ i : Fin m, (segIntegral F (T i).a (T i).b +
                   segIntegral F (T i).b (T i).c +
                   segIntegral F (T i).c (T i).a)) = 0
lemma eucNorm_coulomb {z : Space} (hz : z ≠ 0) :
    eucNorm (coulomb z) = (eucNorm z ^ 2)⁻¹ := by
  unfold coulomb
  have hn : 0 < eucNorm z := eucNorm_pos hz
  rw [eucNorm_smul, abs_of_pos (inv_pos.mpr (pow_pos hn 3))]
  field_simp [hn.ne']
lemma continuousAt_eucNorm (z : Space) : ContinuousAt eucNorm z := by
  have h : Continuous (fun y : Space => Real.sqrt (∑ i : Fin 3, y i * y i)) :=
    (by fun_prop : Continuous fun y : Space => ∑ i : Fin 3, y i * y i).sqrt
  exact h.continuousAt
lemma continuousOn_coulomb : ContinuousOn coulomb {z : Space | z ≠ 0} := by
  intro z hz
  have hne : eucNorm z ^ 3 ≠ 0 := pow_ne_zero 3 (eucNorm_pos hz).ne'
  have hc : ContinuousAt (fun y : Space => (eucNorm y ^ 3)⁻¹ • y) z :=
    (((continuousAt_eucNorm z).pow 3).inv₀ hne).smul continuousAt_id
  exact hc.continuousWithinAt
lemma hasDerivAt_inv_eucNorm_cube (z w : Space) (hz : z ≠ 0) :
    HasDerivAt (fun τ : ℝ => (eucNorm (z + τ • w) ^ 3)⁻¹)
      (-3 * dotProduct z w / eucNorm z ^ 5) 0 := by
  have hn : 0 < eucNorm z := eucNorm_pos hz
  have hd_dot : HasDerivAt (fun τ : ℝ => dotProduct (z + τ • w) (z + τ • w))
      (2 * dotProduct z w) 0 := by
    have heq : (fun τ : ℝ => dotProduct (z + τ • w) (z + τ • w)) =
        fun τ : ℝ => dotProduct z z + 2 * dotProduct z w * τ + dotProduct w w * τ ^ 2 := by
      ext τ; simp [dotProduct, Fin.sum_univ_three]; ring
    rw [heq]
    have h1 : HasDerivAt (fun τ : ℝ => dotProduct z z + 2 * dotProduct z w * τ + dotProduct w w * τ ^ 2)
        (0 + 2 * dotProduct z w * 1 + dotProduct w w * (2 * 0 ^ 1)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (dotProduct z z)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * dotProduct z w))).add
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (dotProduct w w))
    refine h1.congr_deriv ?_; ring
  have hsq : (z + (0 : ℝ) • w) ⬝ᵥ (z + (0 : ℝ) • w) ≠ 0 := by
    simp only [zero_smul, add_zero]
    intro h0
    have := eucNorm_sq z
    rw [h0] at this
    exact (pow_pos hn 2).ne' this
  have hd_norm : HasDerivAt (fun τ : ℝ => eucNorm (z + τ • w))
      (dotProduct z w / eucNorm z) 0 := by
    have := hd_dot.sqrt hsq
    refine this.congr_deriv ?_
    simp only [zero_smul, add_zero]
    change 2 * dotProduct z w / (2 * eucNorm z) = dotProduct z w / eucNorm z
    field_simp [hn.ne']
  have hd_pow := hd_norm.pow 3
  have hinv := hd_pow.inv (by simp [pow_ne_zero 3 hn.ne'])
  refine hinv.congr_deriv ?_
  change -(↑3 * eucNorm (z + (0 : ℝ) • w) ^ (3 - 1) * (dotProduct z w / eucNorm z)) /
    (eucNorm (z + (0 : ℝ) • w) ^ 3) ^ 2 = -3 * dotProduct z w / eucNorm z ^ 5
  simp only [zero_smul, add_zero]
  field_simp [hn.ne']; ring
lemma hasDerivAt_coulomb_sub (z v : Space) (hz : z ≠ 0) :
    HasDerivAt (fun τ : ℝ => coulomb (z - τ • v))
      ((-(eucNorm z ^ 3)⁻¹) • v + (3 * dotProduct z v / eucNorm z ^ 5) • z) 0 := by
  have h1 := hasDerivAt_inv_eucNorm_cube z (-v) hz
  have h2 : HasDerivAt (fun τ : ℝ => z - τ • v) (-v) 0 := by
    have hsub : HasDerivAt (fun τ : ℝ => z - τ • v) (0 - (1 : ℝ) • v) 0 :=
      (hasDerivAt_const (0 : ℝ) z).sub ((hasDerivAt_id (0 : ℝ)).smul_const v)
    simpa only [zero_sub, one_smul] using hsub
  have h1' : HasDerivAt (fun τ : ℝ => (eucNorm (z - τ • v) ^ 3)⁻¹)
      (3 * dotProduct z v / eucNorm z ^ 5) 0 := by
    have : (fun τ : ℝ => (eucNorm (z - τ • v) ^ 3)⁻¹) =
        fun τ : ℝ => (eucNorm (z + τ • (-v)) ^ 3)⁻¹ := by
      ext τ; congr 3; ext i; simp; ring
    rw [this]
    refine h1.congr_deriv ?_
    simp [dotProduct_neg]
  have hsm := h1'.smul h2
  refine hsm.congr_deriv ?_
  simp only [zero_smul, sub_zero, smul_neg, neg_smul]
noncomputable def vecPot (v z : Space) : Space :=
  (eucNorm z ^ 3)⁻¹ • crossProduct v z
lemma hasDerivAt_vecPot (v z w : Space) (hz : z ≠ 0) :
    HasDerivAt (fun τ : ℝ => vecPot v (z + τ • w))
      ((eucNorm z ^ 3)⁻¹ • crossProduct v w +
       (-3 * dotProduct z w / eucNorm z ^ 5) • crossProduct v z) 0 := by
  have h1 := hasDerivAt_inv_eucNorm_cube z w hz
  have h2 : HasDerivAt (fun τ : ℝ => crossProduct v (z + τ • w)) (crossProduct v w) 0 := by
    have heq : (fun τ : ℝ => crossProduct v (z + τ • w)) =
        fun τ : ℝ => crossProduct v z + τ • crossProduct v w := by
      ext τ i; fin_cases i <;> simp [crossProduct] <;> ring
    rw [heq]
    have hsum : HasDerivAt (fun τ : ℝ => crossProduct v z + τ • crossProduct v w)
        (0 + (1 : ℝ) • crossProduct v w) 0 :=
      (hasDerivAt_const (0 : ℝ) (crossProduct v z)).add ((hasDerivAt_id (0 : ℝ)).smul_const (crossProduct v w))
    simpa only [zero_add, one_smul] using hsum
  have hsm := h1.smul h2
  refine hsm.congr_deriv ?_
  simp only [zero_smul, add_zero]
lemma curl_vecPot_eq (v z e₁ e₂ : Space) (hz : z ≠ 0) :
    dotProduct ((eucNorm z ^ 3)⁻¹ • crossProduct v e₁ +
      (-3 * dotProduct z e₁ / eucNorm z ^ 5) • crossProduct v z) e₂ -
    dotProduct ((eucNorm z ^ 3)⁻¹ • crossProduct v e₂ +
      (-3 * dotProduct z e₂ / eucNorm z ^ 5) • crossProduct v z) e₁ =
    dotProduct ((-(eucNorm z ^ 3)⁻¹) • v +
      (3 * dotProduct z v / eucNorm z ^ 5) • z) (crossProduct e₁ e₂) := by
  have hn : eucNorm z ≠ 0 := (eucNorm_pos hz).ne'
  have hr2 : dotProduct z z = eucNorm z ^ 2 := (eucNorm_sq z).symm
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have h1 : dotProduct (crossProduct v e₁) e₂ - dotProduct (crossProduct v e₂) e₁ =
      2 * dotProduct v (crossProduct e₁ e₂) := by
    simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
  have h2 : dotProduct z e₂ * dotProduct (crossProduct v z) e₁ -
      dotProduct z e₁ * dotProduct (crossProduct v z) e₂ =
      dotProduct z v * dotProduct z (crossProduct e₁ e₂) -
      dotProduct z z * dotProduct v (crossProduct e₁ e₂) := by
    simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
  have hLHS :
      (eucNorm z ^ 3)⁻¹ * dotProduct (crossProduct v e₁) e₂ +
        -3 * dotProduct z e₁ / eucNorm z ^ 5 * dotProduct (crossProduct v z) e₂ -
      ((eucNorm z ^ 3)⁻¹ * dotProduct (crossProduct v e₂) e₁ +
        -3 * dotProduct z e₂ / eucNorm z ^ 5 * dotProduct (crossProduct v z) e₁) =
      (eucNorm z ^ 3)⁻¹ * (dotProduct (crossProduct v e₁) e₂ - dotProduct (crossProduct v e₂) e₁) +
      3 / eucNorm z ^ 5 * (dotProduct z e₂ * dotProduct (crossProduct v z) e₁ -
        dotProduct z e₁ * dotProduct (crossProduct v z) e₂) := by ring
  rw [hLHS, h1, h2, hr2]
  field_simp [hn]; ring
set_option maxHeartbeats 600000 in
lemma solidAngle_deriv_eq_boundary (T : Tri) (x v : Space) (hx : x ∉ T.toSet) :
    HasDerivAt (fun τ : ℝ => solidAngle T (x + τ • v))
      (segIntegral (fun y => vecPot v (y - x)) T.a T.b +
       segIntegral (fun y => vecPot v (y - x)) T.b T.c +
       segIntegral (fun y => vecPot v (y - x)) T.c T.a) 0 := by
  obtain ⟨δ, hδ, hdist⟩ := Metric.isOpen_iff.mp T.toSet_isCompact.isClosed.isOpen_compl x hx
  have hne_pt : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      ∀ τ : ℝ, |τ| * eucNorm v < δ / 2 → T.param s t - (x + τ • v) ≠ 0 := by
    intro s t hs ht hst τ hτ h0
    have hmem : T.param s t ∈ T.toSet := ⟨s, t, hs, ht, hst, rfl⟩
    have hlt : dist (T.param s t) x < δ := by
      rw [dist_eq_norm, show T.param s t - x = τ • v by
        have := sub_eq_zero.mp h0; ext i; have hi := congrFun this i; simp at hi ⊢; linarith]
      calc ‖τ • v‖ ≤ eucNorm (τ • v) := pi_norm_le_eucNorm _
        _ = |τ| * eucNorm v := eucNorm_smul τ v
        _ < δ := by linarith
    exact hdist hlt hmem
  let ε : ℝ := δ / (4 * (eucNorm v + 1))
  have hε : 0 < ε := div_pos hδ (by linarith [eucNorm_nonneg v])
  have hlb : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → ∀ τ : ℝ, |τ| ≤ ε →
      δ / 2 ≤ eucNorm (T.param s t - (x + τ • v)) := by
    intro s t hs ht hst τ hτ
    have hmem : T.param s t ∈ T.toSet := ⟨s, t, hs, ht, hst, rfl⟩
    have hpx : δ ≤ eucNorm (T.param s t - x) := by
      by_contra hlt; push Not at hlt
      exact hdist (by rw [Metric.mem_ball, dist_eq_norm]; exact (pi_norm_le_eucNorm _).trans_lt hlt) hmem
    have hτv : eucNorm (τ • v) ≤ δ / 4 := by
      rw [eucNorm_smul]
      calc |τ| * eucNorm v ≤ ε * eucNorm v := mul_le_mul_of_nonneg_right hτ (eucNorm_nonneg v)
        _ ≤ δ / 4 := by
            dsimp [ε]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith [eucNorm_nonneg v]) (by norm_num)]
            nlinarith [eucNorm_nonneg v]
    have htri := eucNorm_sub_le (T.param s t) (x + τ • v) x
    have : (x + τ • v) - x = τ • v := by abel
    rw [this] at htri; linarith
  let f (τ s t : ℝ) : ℝ := dotProduct (coulomb (T.param s t - (x + τ • v))) T.normal
  let f' (τ s t : ℝ) : ℝ :=
    dotProduct ((-(eucNorm (T.param s t - (x + τ • v)) ^ 3)⁻¹) • v +
      (3 * dotProduct (T.param s t - (x + τ • v)) v /
        eucNorm (T.param s t - (x + τ • v)) ^ 5) • (T.param s t - (x + τ • v))) T.normal
  let M : ℝ := 4 * (eucNorm v * eucNorm T.normal) / (δ / 2) ^ 3
  have hf_bound : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → ∀ τ : ℝ, |τ| ≤ ε →
      |f' τ s t| ≤ M := by
    intro s t hs ht hst τ hτ
    set z := T.param s t - (x + τ • v)
    have hzn : δ / 2 ≤ eucNorm z := hlb s t hs ht hst τ hτ
    have hz_pos : 0 < eucNorm z := lt_of_lt_of_le (by linarith) hzn
    have h1 : |-(eucNorm z ^ 3)⁻¹ * dotProduct v T.normal| ≤
        eucNorm v * eucNorm T.normal / (δ / 2) ^ 3 := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hz_pos 3)), inv_mul_eq_div]
      exact div_le_div₀ (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))
        (abs_dotProduct_le _ _) (by positivity) (pow_le_pow_left₀ (by linarith) hzn 3)
    have h2 : |3 * dotProduct z v / eucNorm z ^ 5 * dotProduct z T.normal| ≤
        3 * (eucNorm v * eucNorm T.normal) / (δ / 2) ^ 3 := by
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hz_pos 5), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hnum : 3 * |dotProduct z v| * |dotProduct z T.normal| ≤
          3 * (eucNorm v * eucNorm T.normal) * eucNorm z ^ 2 := by
        have ha := abs_dotProduct_le z v
        have hb := abs_dotProduct_le z T.normal
        nlinarith [eucNorm_nonneg z, eucNorm_nonneg v, eucNorm_nonneg T.normal, abs_nonneg (dotProduct z v), abs_nonneg (dotProduct z T.normal)]
      calc 3 * |dotProduct z v| / eucNorm z ^ 5 * |dotProduct z T.normal|
          = (3 * |dotProduct z v| * |dotProduct z T.normal|) / eucNorm z ^ 5 := by ring
        _ ≤ (3 * (eucNorm v * eucNorm T.normal) * eucNorm z ^ 2) / eucNorm z ^ 5 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 3 * (eucNorm v * eucNorm T.normal) / eucNorm z ^ 3 := by field_simp [hz_pos.ne']
        _ ≤ 3 * (eucNorm v * eucNorm T.normal) / (δ / 2) ^ 3 :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by norm_num) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _)))
              (pow_pos (by linarith) 3) (pow_le_pow_left₀ (by linarith) hzn 3)
    dsimp [f']
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    calc |-(eucNorm z ^ 3)⁻¹ * dotProduct v T.normal +
            3 * dotProduct z v / eucNorm z ^ 5 * dotProduct z T.normal|
        ≤ |-(eucNorm z ^ 3)⁻¹ * dotProduct v T.normal| +
          |3 * dotProduct z v / eucNorm z ^ 5 * dotProduct z T.normal| := abs_add_le _ _
      _ ≤ M := by
          have : M = eucNorm v * eucNorm T.normal / (δ / 2) ^ 3 +
              3 * (eucNorm v * eucNorm T.normal) / (δ / 2) ^ 3 := by dsimp [M]; ring
          linarith
  have hf_cont : ∀ τ : ℝ, |τ| ≤ ε → ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      ContinuousOn (fun t : ℝ => f τ s t) (Icc 0 (1 - s)) := by
    intro τ hτ s hs t ht
    have hz : T.param s t - (x + τ • v) ≠ 0 := eucNorm_eq_zero.not.mp (lt_of_lt_of_le (by linarith) (hlb s t hs.1 ht.1 (by linarith [ht.2]) τ hτ)).ne'
    have hpar : Continuous (fun t' : ℝ => T.param s t' - (x + τ • v)) := by
      have : ∀ t' i, (T.param s t' - (x + τ • v)) i = T.a i + s * T.e1 i + t' * T.e2 i - (x i + τ * v i) := fun _ _ => rfl
      exact continuous_pi fun i => by simp_rw [this]; fun_prop
    have hcoul : ContinuousAt (fun t' : ℝ => coulomb (T.param s t' - (x + τ • v))) t :=
      ContinuousAt.comp (f := fun t' => T.param s t' - (x + τ • v)) (g := coulomb)
        (continuousOn_coulomb.continuousAt (isOpen_ne.mem_nhds hz)) hpar.continuousAt
    have hdot : ContinuousAt (fun t' : ℝ => dotProduct (coulomb (T.param s t' - (x + τ • v))) T.normal) t := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((((continuous_apply 0).continuousAt.comp hcoul).mul continuousAt_const).add
        (((continuous_apply 1).continuousAt.comp hcoul).mul continuousAt_const)).add
        (((continuous_apply 2).continuousAt.comp hcoul).mul continuousAt_const)
    exact hdot.continuousWithinAt
  have hf'_cont : ∀ τ : ℝ, |τ| ≤ ε →
      ContinuousOn (fun p : ℝ × ℝ => f' τ p.1 p.2) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    intro τ hτ p hp
    have hz : eucNorm (T.param p.1 p.2 - (x + τ • v)) ≠ 0 :=
      (lt_of_lt_of_le (by linarith) (hlb p.1 p.2 hp.1 hp.2.1 hp.2.2 τ hτ)).ne'
    have hpar : Continuous (fun q : ℝ × ℝ => T.param q.1 q.2 - (x + τ • v)) := by
      exact continuous_pi fun i => by
        change Continuous (fun q : ℝ × ℝ => T.a i + q.1 * T.e1 i + q.2 * T.e2 i - (x i + τ * v i))
        fun_prop
    have hn_c : ContinuousAt (fun q : ℝ × ℝ => eucNorm (T.param q.1 q.2 - (x + τ • v))) p :=
      (continuousAt_eucNorm _).comp hpar.continuousAt
    have hd1 : ContinuousAt (fun q : ℝ × ℝ => dotProduct (T.param q.1 q.2 - (x + τ • v)) v) p := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (by fun_prop : Continuous _).continuousAt
    have hd2 : ContinuousAt (fun q : ℝ × ℝ => dotProduct (T.param q.1 q.2 - (x + τ • v)) T.normal) p := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (by fun_prop : Continuous _).continuousAt
    have hrew : ∀ q : ℝ × ℝ, f' τ q.1 q.2 =
        -(eucNorm (T.param q.1 q.2 - (x + τ • v)) ^ 3)⁻¹ * dotProduct v T.normal +
        3 * dotProduct (T.param q.1 q.2 - (x + τ • v)) v /
          eucNorm (T.param q.1 q.2 - (x + τ • v)) ^ 5 *
          dotProduct (T.param q.1 q.2 - (x + τ • v)) T.normal := by
      intro q; simp [f', add_dotProduct, smul_dotProduct, smul_eq_mul]
    simp_rw [hrew]
    exact (((((hn_c.pow 3).inv₀ (pow_ne_zero 3 hz)).neg).mul continuousAt_const).add
      ((((continuousAt_const.mul hd1).div (hn_c.pow 5) (pow_ne_zero 5 hz))).mul hd2)).continuousWithinAt
  have hderiv_pt : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → ∀ τ : ℝ, |τ| ≤ ε →
      HasDerivAt (fun τ' : ℝ => f τ' s t) (f' τ s t) τ := by
    intro s t hs ht hst τ hτ
    have hz : T.param s t - (x + τ • v) ≠ 0 :=
      eucNorm_eq_zero.not.mp (lt_of_lt_of_le (by linarith) (hlb s t hs ht hst τ hτ)).ne'
    have h0 := hasDerivAt_coulomb_sub (T.param s t - (x + τ • v)) v hz
    have hshift : HasDerivAt (fun τ' : ℝ => coulomb (T.param s t - (x + τ' • v)))
        ((-(eucNorm (T.param s t - (x + τ • v)) ^ 3)⁻¹) • v +
         (3 * dotProduct (T.param s t - (x + τ • v)) v /
           eucNorm (T.param s t - (x + τ • v)) ^ 5) • (T.param s t - (x + τ • v))) τ := by
      have hlin : HasDerivAt (fun τ' : ℝ => τ' - τ) 1 τ := by
        simpa using (hasDerivAt_id τ).sub_const τ
      have hsub := h0.scomp_of_eq τ hlin (sub_self τ).symm
      refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun τ' => ?_)).congr_deriv (by simp)
      congr 1; ext i; simp; ring
    have hdot : HasDerivAt (fun τ' : ℝ => dotProduct (coulomb (T.param s t - (x + τ' • v))) T.normal)
        (f' τ s t) τ := by
      simp only [dotProduct, f']
      have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
        (((hasDerivAt_pi.mp hshift) i).mul_const (T.normal i))
      exact hsum
    exact hdot
  have hcont_param_Icc : ∀ G : ℝ × ℝ → ℝ, ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) →
      ContinuousOn (fun s : ℝ => ∫ u in (0 : ℝ)..1, G (s, u)) (Icc 0 1) := by
    intro G hG
    let cl (t : ℝ) : ℝ := max 0 (min 1 t)
    have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hcl_m : ∀ t : ℝ, cl t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hcl_eq : ∀ t ∈ Icc (0 : ℝ) 1, cl t = t := fun t ht => by
      simp [cl, min_eq_right ht.2, max_eq_right ht.1]
    have hext_c : Continuous (fun p : ℝ × ℝ => G (cl p.1, cl p.2)) :=
      hG.comp_continuous ((hcl_c.comp continuous_fst).prodMk (hcl_c.comp continuous_snd))
        fun p => ⟨hcl_m p.1, hcl_m p.2⟩
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun s u => G (cl s, cl u)) hext_c 0 1).continuousOn.congr fun s hs => ?_
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [hcl_eq s hs, hcl_eq u hu]
  have houter : HasDerivAt (fun τ : ℝ => solidAngle T (x + τ • v))
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), f' 0 s t) 0 := by
    have hf_joint : ∀ τ : ℝ, |τ| ≤ ε →
        ContinuousOn (fun p : ℝ × ℝ => f τ p.1 p.2) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
      intro τ hτ p hp
      have hz : T.param p.1 p.2 - (x + τ • v) ≠ 0 :=
        eucNorm_eq_zero.not.mp (lt_of_lt_of_le (by linarith) (hlb p.1 p.2 hp.1 hp.2.1 hp.2.2 τ hτ)).ne'
      have hpar : Continuous (fun q : ℝ × ℝ => T.param q.1 q.2 - (x + τ • v)) :=
        continuous_pi fun i => by
          change Continuous (fun q : ℝ × ℝ => T.a i + q.1 * T.e1 i + q.2 * T.e2 i - (x i + τ * v i))
          fun_prop
      have hcoul : ContinuousAt (fun q : ℝ × ℝ => coulomb (T.param q.1 q.2 - (x + τ • v))) p :=
        ContinuousAt.comp (f := fun q : ℝ × ℝ => T.param q.1 q.2 - (x + τ • v)) (g := coulomb)
          (continuousOn_coulomb.continuousAt (isOpen_ne.mem_nhds hz)) hpar.continuousAt
      have hdot : ContinuousAt (fun q : ℝ × ℝ => dotProduct (coulomb (T.param q.1 q.2 - (x + τ • v))) T.normal) p := by
        simp only [dotProduct, Fin.sum_univ_three]
        exact ((((continuous_apply 0).continuousAt.comp hcoul).mul continuousAt_const).add
          (((continuous_apply 1).continuousAt.comp hcoul).mul continuousAt_const)).add
          (((continuous_apply 2).continuousAt.comp hcoul).mul continuousAt_const)
      exact hdot.continuousWithinAt
    have hF_cont : ∀ τ : ℝ, |τ| ≤ ε →
        ContinuousOn (fun s : ℝ => ∫ t in (0 : ℝ)..(1 - s), f τ s t) (Icc 0 1) := by
      intro τ hτ
      have hrew : ∀ s ∈ Icc (0 : ℝ) 1,
          (∫ t in (0 : ℝ)..(1 - s), f τ s t) =
          ∫ u in (0 : ℝ)..1, (1 - s) * f τ s (u * (1 - s)) := by
        intro s _
        by_cases h1 : 1 - s = 0
        · simp [h1]
        · have hcomp := intervalIntegral.integral_comp_mul_right (fun t : ℝ => f τ s t) (a := 0) (b := 1) h1
          simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
          rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
      refine ContinuousOn.congr ?_ hrew
      have hjc : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * f τ p.1 (p.2 * (1 - p.1))) (Icc 0 1 ×ˢ Icc 0 1) := by
        refine (continuous_const.sub continuous_fst).continuousOn.mul ?_
        exact (hf_joint τ hτ).comp
          (f := fun p : ℝ × ℝ => (p.1, p.2 * (1 - p.1)))
          (continuous_fst.prodMk (continuous_snd.mul (continuous_const.sub continuous_fst))).continuousOn
          (fun p hp => ⟨hp.1.1, mul_nonneg hp.2.1 (by linarith [hp.1.2]), by nlinarith [hp.1.2, hp.2.2]⟩)
      exact hcont_param_Icc _ hjc
    have hF'_cont : ContinuousOn (fun s : ℝ => ∫ t in (0 : ℝ)..(1 - s), f' 0 s t) (Icc 0 1) := by
      have hrew : ∀ s ∈ Icc (0 : ℝ) 1,
          (∫ t in (0 : ℝ)..(1 - s), f' 0 s t) =
          ∫ u in (0 : ℝ)..1, (1 - s) * f' 0 s (u * (1 - s)) := by
        intro s _
        by_cases h1 : 1 - s = 0
        · simp [h1]
        · have hcomp := intervalIntegral.integral_comp_mul_right (fun t : ℝ => f' 0 s t) (a := 0) (b := 1) h1
          simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
          have := congrArg (fun r => (1 - s) * r) hcomp
          simp only [← mul_assoc, mul_inv_cancel₀ h1, one_mul] at this
          rw [← intervalIntegral.integral_const_mul] at this
          exact this.symm
      refine ContinuousOn.congr ?_ hrew
      have hjc : ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * f' 0 p.1 (p.2 * (1 - p.1))) (Icc 0 1 ×ˢ Icc 0 1) := by
        refine (continuous_const.sub continuous_fst).continuousOn.mul ?_
        exact (hf'_cont 0 (by simp [hε.le])).comp
          (f := fun p : ℝ × ℝ => (p.1, p.2 * (1 - p.1)))
          (continuous_fst.prodMk (continuous_snd.mul (continuous_const.sub continuous_fst))).continuousOn
          (fun p hp => ⟨hp.1.1, mul_nonneg hp.2.1 (by linarith [hp.1.2]), by nlinarith [hp.1.2, hp.2.2]⟩)
      exact hcont_param_Icc _ hjc
    have hball2 : Metric.ball (0 : ℝ) (ε / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by linarith)
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun τ s => ∫ t in (0 : ℝ)..(1 - s), f τ s t)
      (F' := fun τ s => ∫ t in (0 : ℝ)..(1 - s), f' τ s t)
      (bound := fun _ => M) (s := Metric.ball (0 : ℝ) (ε / 2)) hball2 ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hball2] with τ hτ
      have hle : |τ| ≤ ε := by
        have := (by simpa [Metric.mem_ball, Real.dist_eq] using hτ : |τ| < ε / 2)
        linarith
      exact ((hF_cont τ hle).aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
    · exact (hF_cont 0 (by simp [hε.le])).intervalIntegrable_of_Icc zero_le_one
    · exact (hF'_cont.aestronglyMeasurable measurableSet_Icc).mono_set
        (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
    · filter_upwards with s hs τ hτ
      rw [uIoc_of_le zero_le_one] at hs
      have hle : |τ| ≤ ε := by
        have := (by simpa [Metric.mem_ball, Real.dist_eq] using hτ : |τ| < ε / 2)
        linarith
      calc ‖∫ t in (0 : ℝ)..(1 - s), f' τ s t‖
          ≤ M * |(1 - s) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
              rw [uIoc_of_le (by linarith [hs.2])] at ht
              exact by simpa [Real.norm_eq_abs] using hf_bound s t hs.1.le ht.1.le (by linarith [ht.2]) τ hle
        _ ≤ M * 1 := by
              rw [sub_zero, abs_of_nonneg (by linarith [hs.2])]
              have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg (by norm_num)
                (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))) (pow_nonneg (by linarith) 3)
              nlinarith [hs.1]
        _ = M := mul_one _
    · exact intervalIntegrable_const
    · filter_upwards with s hs τ hτ
      rw [uIoc_of_le zero_le_one] at hs
      have hlt : |τ| < ε := by
        have := (by simpa [Metric.mem_ball, Real.dist_eq] using hτ : |τ| < ε / 2)
        linarith
      let ρ := (ε - |τ|) / 2
      have hρ : 0 < ρ := by dsimp [ρ]; linarith
      have hb : Metric.ball τ ρ ∈ 𝓝 τ := Metric.ball_mem_nhds τ hρ
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun τ' t => f τ' s t) (F' := fun τ' t => f' τ' s t) (bound := fun _ => M)
        (s := Metric.ball τ ρ) hb ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [hb] with τ' hτ'
        have hle : |τ'| ≤ ε := by
          have hd : |τ' - τ| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ'
          have htri := abs_sub_abs_le_abs_sub τ' τ
          dsimp [ρ] at hd; linarith
        exact ((hf_cont τ' hle s ⟨hs.1.le, hs.2⟩).aestronglyMeasurable measurableSet_Icc).mono_set
          (by rw [uIoc_of_le (by linarith [hs.2])]; exact Ioc_subset_Icc_self)
      · exact (hf_cont τ hlt.le s ⟨hs.1.le, hs.2⟩).intervalIntegrable_of_Icc (by linarith [hs.2])
      · have hc : ContinuousOn (fun t : ℝ => f' τ s t) (Icc 0 (1 - s)) :=
          (hf'_cont τ hlt.le).comp (f := fun t : ℝ => (s, t))
            (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht => ⟨hs.1.le, ht.1, by linarith [ht.2]⟩)
        exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set
          (by rw [uIoc_of_le (by linarith [hs.2])]; exact Ioc_subset_Icc_self)
      · filter_upwards with t ht τ' hτ'
        rw [uIoc_of_le (by linarith [hs.2])] at ht
        have hle : |τ'| ≤ ε := by
          have hd : |τ' - τ| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ'
          have htri := abs_sub_abs_le_abs_sub τ' τ
          dsimp [ρ] at hd; linarith
        exact by simpa [Real.norm_eq_abs] using hf_bound s t hs.1.le ht.1.le (by linarith [ht.2]) τ' hle
      · exact intervalIntegrable_const
      · filter_upwards with t ht τ' hτ'
        rw [uIoc_of_le (by linarith [hs.2])] at ht
        have hle : |τ'| ≤ ε := by
          have hd : |τ' - τ| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ'
          have htri := abs_sub_abs_le_abs_sub τ' τ
          dsimp [ρ] at hd; linarith
        exact hderiv_pt s t hs.1.le ht.1.le (by linarith [ht.2]) τ' hle
  refine houter.congr_deriv ?_
  let A (y : Space) : Space := vecPot v (y - x)
  let g1 (s t : ℝ) : ℝ :=
    let z := T.param s t - x
    dotProduct ((eucNorm z ^ 3)⁻¹ • crossProduct v T.e1 +
      (-3 * dotProduct z T.e1 / eucNorm z ^ 5) • crossProduct v z) T.e2
  let g2 (s t : ℝ) : ℝ :=
    let z := T.param s t - x
    dotProduct ((eucNorm z ^ 3)⁻¹ • crossProduct v T.e2 +
      (-3 * dotProduct z T.e2 / eucNorm z ^ 5) • crossProduct v z) T.e1
  have hpt_ne : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → T.param s t - x ≠ 0 := by
    intro s t hs ht hst
    simpa using eucNorm_eq_zero.not.mp (lt_of_lt_of_le (by linarith) (hlb s t hs ht hst 0 (by simp [hε.le]))).ne'
  have hsplit : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → f' 0 s t = g1 s t - g2 s t := by
    intro s t hs ht hst
    simp only [f', zero_smul, add_zero, Tri.normal]
    exact (curl_vecPot_eq v (T.param s t - x) T.e1 T.e2 (hpt_ne s t hs ht hst)).symm
  have hg1_cont : ContinuousOn (fun p : ℝ × ℝ => g1 p.1 p.2) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    intro p hp
    have hz : eucNorm (T.param p.1 p.2 - x) ≠ 0 := (eucNorm_pos (hpt_ne p.1 p.2 hp.1 hp.2.1 hp.2.2)).ne'
    have hpar : Continuous (fun q : ℝ × ℝ => T.param q.1 q.2 - x) :=
      continuous_pi fun i => by
        change Continuous (fun q : ℝ × ℝ => T.a i + q.1 * T.e1 i + q.2 * T.e2 i - x i); fun_prop
    have hn_c : ContinuousAt (fun q : ℝ × ℝ => eucNorm (T.param q.1 q.2 - x)) p :=
      (continuousAt_eucNorm _).comp hpar.continuousAt
    have hd1 : ContinuousAt (fun q : ℝ × ℝ => dotProduct (T.param q.1 q.2 - x) T.e1) p := by
      simp only [dotProduct, Fin.sum_univ_three]; exact (by fun_prop : Continuous _).continuousAt
    have hcr : ContinuousAt (fun q : ℝ × ℝ => dotProduct (crossProduct v (T.param q.1 q.2 - x)) T.e2) p := by
      simp only [crossProduct, dotProduct, Fin.sum_univ_three]; exact (by fun_prop : Continuous _).continuousAt
    have hrew : ∀ q : ℝ × ℝ, g1 q.1 q.2 =
        (eucNorm (T.param q.1 q.2 - x) ^ 3)⁻¹ * dotProduct (crossProduct v T.e1) T.e2 +
        (-3 * dotProduct (T.param q.1 q.2 - x) T.e1 / eucNorm (T.param q.1 q.2 - x) ^ 5) *
          dotProduct (crossProduct v (T.param q.1 q.2 - x)) T.e2 := fun q => by
      simp [g1, add_dotProduct, smul_dotProduct, smul_eq_mul]
    simp_rw [hrew]
    exact ((((hn_c.pow 3).inv₀ (pow_ne_zero 3 hz)).mul continuousAt_const).add
      (((continuousAt_const.mul hd1).div (hn_c.pow 5) (pow_ne_zero 5 hz)).mul hcr)).continuousWithinAt
  have hg2_cont : ContinuousOn (fun p : ℝ × ℝ => g2 p.1 p.2) {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    intro p hp
    have hz : eucNorm (T.param p.1 p.2 - x) ≠ 0 := (eucNorm_pos (hpt_ne p.1 p.2 hp.1 hp.2.1 hp.2.2)).ne'
    have hpar : Continuous (fun q : ℝ × ℝ => T.param q.1 q.2 - x) :=
      continuous_pi fun i => by
        change Continuous (fun q : ℝ × ℝ => T.a i + q.1 * T.e1 i + q.2 * T.e2 i - x i); fun_prop
    have hn_c : ContinuousAt (fun q : ℝ × ℝ => eucNorm (T.param q.1 q.2 - x)) p :=
      (continuousAt_eucNorm _).comp hpar.continuousAt
    have hd2 : ContinuousAt (fun q : ℝ × ℝ => dotProduct (T.param q.1 q.2 - x) T.e2) p := by
      simp only [dotProduct, Fin.sum_univ_three]; exact (by fun_prop : Continuous _).continuousAt
    have hcr : ContinuousAt (fun q : ℝ × ℝ => dotProduct (crossProduct v (T.param q.1 q.2 - x)) T.e1) p := by
      simp only [crossProduct, dotProduct, Fin.sum_univ_three]; exact (by fun_prop : Continuous _).continuousAt
    have hrew : ∀ q : ℝ × ℝ, g2 q.1 q.2 =
        (eucNorm (T.param q.1 q.2 - x) ^ 3)⁻¹ * dotProduct (crossProduct v T.e2) T.e1 +
        (-3 * dotProduct (T.param q.1 q.2 - x) T.e2 / eucNorm (T.param q.1 q.2 - x) ^ 5) *
          dotProduct (crossProduct v (T.param q.1 q.2 - x)) T.e1 := fun q => by
      simp [g2, add_dotProduct, smul_dotProduct, smul_eq_mul]
    simp_rw [hrew]
    exact ((((hn_c.pow 3).inv₀ (pow_ne_zero 3 hz)).mul continuousAt_const).add
      (((continuousAt_const.mul hd2).div (hn_c.pow 5) (pow_ne_zero 5 hz)).mul hcr)).continuousWithinAt
  have hds_g1 : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      HasDerivAt (fun s' : ℝ => dotProduct (A (T.param s' t)) T.e2) (g1 s t) s := by
    intro s t hs ht hst
    have h0 := hasDerivAt_vecPot v (T.param s t - x) T.e1 (hpt_ne s t hs ht hst)
    have hshift : HasDerivAt (fun s' : ℝ => A (T.param s' t))
        ((eucNorm (T.param s t - x) ^ 3)⁻¹ • crossProduct v T.e1 +
         (-3 * dotProduct (T.param s t - x) T.e1 / eucNorm (T.param s t - x) ^ 5) •
           crossProduct v (T.param s t - x)) s := by
      have hlin : HasDerivAt (fun s' : ℝ => s' - s) 1 s := by
        simpa using (hasDerivAt_id s).sub_const s
      have hc := h0.scomp_of_eq s hlin (sub_self s).symm
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun s' => ?_)).congr_deriv (by simp)
      change vecPot v (T.param s' t - x) = vecPot v (T.param s t - x + (s' - s) • T.e1)
      congr 1; ext i; simp [Tri.param]; ring
    simp only [dotProduct, g1]
    exact HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => ((hasDerivAt_pi.mp hshift) i).mul_const (T.e2 i)
  have hdt_g2 : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      HasDerivAt (fun t' : ℝ => dotProduct (A (T.param s t')) T.e1) (g2 s t) t := by
    intro s t hs ht hst
    have h0 := hasDerivAt_vecPot v (T.param s t - x) T.e2 (hpt_ne s t hs ht hst)
    have hshift : HasDerivAt (fun t' : ℝ => A (T.param s t'))
        ((eucNorm (T.param s t - x) ^ 3)⁻¹ • crossProduct v T.e2 +
         (-3 * dotProduct (T.param s t - x) T.e2 / eucNorm (T.param s t - x) ^ 5) •
           crossProduct v (T.param s t - x)) t := by
      have hlin : HasDerivAt (fun t' : ℝ => t' - t) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have hc := h0.scomp_of_eq t hlin (sub_self t).symm
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun t' => ?_)).congr_deriv (by simp)
      change vecPot v (T.param s t' - x) = vecPot v (T.param s t - x + (t' - t) • T.e2)
      congr 1; ext i; simp [Tri.param]; ring
    simp only [dotProduct, g2]
    exact HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => ((hasDerivAt_pi.mp hshift) i).mul_const (T.e1 i)
  let Δ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hΔ_meas : MeasurableSet Δ :=
    (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  have hg1_int : IntegrableOn (fun p : ℝ × ℝ => g1 p.1 p.2) Δ volume := by
    have hcomp : IsCompact Δ :=
      IsCompact.of_isClosed_subset
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
        ((isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
        fun p hp => ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
    exact hg1_cont.integrableOn_compact hcomp
  have hg2_int : IntegrableOn (fun p : ℝ × ℝ => g2 p.1 p.2) Δ volume := by
    have hcomp : IsCompact Δ :=
      IsCompact.of_isClosed_subset
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
        ((isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
        fun p hp => ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
    exact hg2_cont.integrableOn_compact hcomp
  have hI1 : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g1 s t) =
      ∫ t in (0 : ℝ)..1, (dotProduct (A (T.param (1 - t) t)) T.e2 - dotProduct (A (T.param 0 t)) T.e2) := by
    have hswap : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g1 s t) =
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), g1 s t := by
      have hind : Integrable (Δ.indicator fun p : ℝ × ℝ => g1 p.1 p.2) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hΔ_meas).mpr hg1_int
      have hL : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g1 s t) =
          ∫ s : ℝ, ∫ t : ℝ, Δ.indicator (fun p : ℝ × ℝ => g1 p.1 p.2) (s, t) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0
        by_cases hs : s ∈ Ioc (0 : ℝ) 1
        · simp only [Set.indicator_of_mem hs]
          rw [intervalIntegral.integral_of_le (by linarith [hs.2]), ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht0
          by_cases ht : t ∈ Ioc (0 : ℝ) (1 - s)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show (s, t) ∈ Δ from ⟨hs.1.le, ht.1.le, by linarith [ht.2]⟩)]
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
            intro hmem; exact ht ⟨lt_of_le_of_ne hmem.2.1 (Ne.symm ht0), by linarith [hmem.2.2]⟩
        · simp only [Set.indicator_of_notMem hs]
          symm
          refine integral_eq_zero_of_ae (Eventually.of_forall fun t => Set.indicator_of_notMem ?_ _)
          intro hmem; exact hs ⟨lt_of_le_of_ne hmem.1 (Ne.symm hs0), by linarith [hmem.2.1, hmem.2.2]⟩
      have hR : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), g1 s t) =
          ∫ t : ℝ, ∫ s : ℝ, Δ.indicator (fun p : ℝ × ℝ => g1 p.1 p.2) (s, t) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht0
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · simp only [Set.indicator_of_mem ht]
          rw [intervalIntegral.integral_of_le (by linarith [ht.2]), ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0
          by_cases hs : s ∈ Ioc (0 : ℝ) (1 - t)
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, t) ∈ Δ from ⟨hs.1.le, ht.1.le, by linarith [hs.2]⟩)]
          · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem]
            intro hmem; exact hs ⟨lt_of_le_of_ne hmem.1 (Ne.symm hs0), by linarith [hmem.2.2]⟩
        · simp only [Set.indicator_of_notMem ht]
          symm
          refine integral_eq_zero_of_ae (Eventually.of_forall fun s => Set.indicator_of_notMem ?_ _)
          intro hmem; exact ht ⟨lt_of_le_of_ne hmem.2.1 (Ne.symm ht0), by linarith [hmem.1, hmem.2.2]⟩
      rw [hL, hR]; exact integral_integral_swap hind
    rw [hswap]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hci : ContinuousOn (fun s => g1 s t) (Icc 0 (1 - t)) :=
      hg1_cont.comp (f := fun s : ℝ => (s, t)) (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨hs.1, ht.1, by linarith [hs.2]⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [uIcc_of_le (by linarith [ht.2])] at hs
        exact hds_g1 s t hs.1 ht.1 (by linarith [hs.2]))
      (hci.intervalIntegrable_of_Icc (by linarith [ht.2]))
  have hI2 : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g2 s t) =
      ∫ s in (0 : ℝ)..1, (dotProduct (A (T.param s (1 - s))) T.e1 - dotProduct (A (T.param s 0)) T.e1) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have hci : ContinuousOn (fun t => g2 s t) (Icc 0 (1 - s)) :=
      hg2_cont.comp (f := fun t : ℝ => (s, t)) (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨hs.1, ht.1, by linarith [ht.2]⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by
        rw [uIcc_of_le (by linarith [hs.2])] at ht
        exact hdt_g2 s t hs.1 ht.1 (by linarith [ht.2]))
      (hci.intervalIntegrable_of_Icc (by linarith [hs.2]))
  have hsub_int : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), f' 0 s t) =
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g1 s t) -
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g2 s t) := by
    have hcongr : ∀ s ∈ uIcc (0 : ℝ) 1,
        (∫ t in (0 : ℝ)..(1 - s), f' 0 s t) =
        (∫ t in (0 : ℝ)..(1 - s), g1 s t) - (∫ t in (0 : ℝ)..(1 - s), g2 s t) := by
      intro s hs; rw [uIcc_of_le zero_le_one] at hs
      rw [intervalIntegral.integral_congr (g := fun t => g1 s t - g2 s t) fun t ht => by
        rw [uIcc_of_le (by linarith [hs.2])] at ht
        exact hsplit s t hs.1 ht.1 (by linarith [ht.2])]
      exact intervalIntegral.integral_sub
        ((hg1_cont.comp (f := fun t : ℝ => (s, t)) (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => ⟨hs.1, ht.1, by linarith [ht.2]⟩).intervalIntegrable_of_Icc (by linarith [hs.2]))
        ((hg2_cont.comp (f := fun t : ℝ => (s, t)) (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => ⟨hs.1, ht.1, by linarith [ht.2]⟩).intervalIntegrable_of_Icc (by linarith [hs.2]))
    rw [intervalIntegral.integral_congr hcongr]
    have hc1 : ContinuousOn (fun s => ∫ t in (0 : ℝ)..(1 - s), g1 s t) (Icc 0 1) := by
      have hrew : ∀ s ∈ Icc (0 : ℝ) 1,
          (∫ t in (0 : ℝ)..(1 - s), g1 s t) = ∫ u in (0 : ℝ)..1, (1 - s) * g1 s (u * (1 - s)) := by
        intro s _
        by_cases h1 : 1 - s = 0
        · simp [h1]
        · have hcomp := intervalIntegral.integral_comp_mul_right (fun t : ℝ => g1 s t) (a := 0) (b := 1) h1
          simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
          rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
      exact (hcont_param_Icc (fun p : ℝ × ℝ => (1 - p.1) * g1 p.1 (p.2 * (1 - p.1)))
        ((continuous_const.sub continuous_fst).continuousOn.mul
          (hg1_cont.comp (f := fun p : ℝ × ℝ => (p.1, p.2 * (1 - p.1)))
            (continuous_fst.prodMk (continuous_snd.mul (continuous_const.sub continuous_fst))).continuousOn
            fun p hp => ⟨hp.1.1, mul_nonneg hp.2.1 (by linarith [hp.1.2]), by nlinarith [hp.1.2, hp.2.2]⟩))).congr hrew
    have hc2 : ContinuousOn (fun s => ∫ t in (0 : ℝ)..(1 - s), g2 s t) (Icc 0 1) := by
      have hrew : ∀ s ∈ Icc (0 : ℝ) 1,
          (∫ t in (0 : ℝ)..(1 - s), g2 s t) = ∫ u in (0 : ℝ)..1, (1 - s) * g2 s (u * (1 - s)) := by
        intro s _
        by_cases h1 : 1 - s = 0
        · simp [h1]
        · have hcomp := intervalIntegral.integral_comp_mul_right (fun t : ℝ => g2 s t) (a := 0) (b := 1) h1
          simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
          rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ h1, one_mul]
      exact (hcont_param_Icc (fun p : ℝ × ℝ => (1 - p.1) * g2 p.1 (p.2 * (1 - p.1)))
        ((continuous_const.sub continuous_fst).continuousOn.mul
          (hg2_cont.comp (f := fun p : ℝ × ℝ => (p.1, p.2 * (1 - p.1)))
            (continuous_fst.prodMk (continuous_snd.mul (continuous_const.sub continuous_fst))).continuousOn
            fun p hp => ⟨hp.1.1, mul_nonneg hp.2.1 (by linarith [hp.1.2]), by nlinarith [hp.1.2, hp.2.2]⟩))).congr hrew
    exact intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc zero_le_one) (hc2.intervalIntegrable_of_Icc zero_le_one)
  rw [hsub_int, hI1, hI2]
  have hA_cont : ContinuousOn (fun p : ℝ × ℝ => A (T.param p.1 p.2)) Δ := by
    intro p hp
    have hz : T.param p.1 p.2 - x ≠ 0 := hpt_ne p.1 p.2 hp.1 hp.2.1 hp.2.2
    have hpar : Continuous (fun q : ℝ × ℝ => T.param q.1 q.2 - x) :=
      continuous_pi fun i => by
        change Continuous (fun q : ℝ × ℝ => T.a i + q.1 * T.e1 i + q.2 * T.e2 i - x i); fun_prop
    have hn_c : ContinuousAt (fun q : ℝ × ℝ => eucNorm (T.param q.1 q.2 - x)) p :=
      (continuousAt_eucNorm _).comp hpar.continuousAt
    have hne : eucNorm (T.param p.1 p.2 - x) ^ 3 ≠ 0 := pow_ne_zero 3 (eucNorm_pos hz).ne'
    have hcr_c : Continuous (fun q : ℝ × ℝ => crossProduct v (T.param q.1 q.2 - x)) :=
      continuous_pi fun i => by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, crossProduct,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, Tri.param, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
          fun_prop
    exact (((hn_c.pow 3).inv₀ hne).smul hcr_c.continuousAt).continuousWithinAt
  have hdot_cwa : ∀ (γ : ℝ → ℝ × ℝ) (w : Space) (t : ℝ),
      ContinuousOn (fun t' => A (T.param (γ t').1 (γ t').2)) (Icc 0 1) → t ∈ Icc (0 : ℝ) 1 →
      ContinuousWithinAt (fun t' => dotProduct (A (T.param (γ t').1 (γ t').2)) w) (Icc 0 1) t := by
    intro γ w t hc ht
    have hct := hc t ht
    change ContinuousWithinAt (fun t' => ∑ i : Fin 3, A (T.param (γ t').1 (γ t').2) i * w i) _ t
    rw [show (fun t' => ∑ i : Fin 3, A (T.param (γ t').1 (γ t').2) i * w i) =
      fun t' => A (T.param (γ t').1 (γ t').2) 0 * w 0 + A (T.param (γ t').1 (γ t').2) 1 * w 1 +
        A (T.param (γ t').1 (γ t').2) 2 * w 2 by ext t'; exact Fin.sum_univ_three _]
    exact ((((continuous_apply 0).continuousAt.comp_continuousWithinAt hct).mul continuousWithinAt_const).add
      (((continuous_apply 1).continuousAt.comp_continuousWithinAt hct).mul continuousWithinAt_const)).add
      (((continuous_apply 2).continuousAt.comp_continuousWithinAt hct).mul continuousWithinAt_const)
  have hbi1 : ContinuousOn (fun t => dotProduct (A (T.param (1 - t) t)) T.e2) (Icc 0 1) :=
    fun t ht => hdot_cwa (fun t' => (1 - t', t')) T.e2 t
      (hA_cont.comp (f := fun t' : ℝ => (1 - t', t'))
        ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
        fun t' ht' => ⟨by linarith [ht'.2], ht'.1, by linarith⟩) ht
  have hbi2 : ContinuousOn (fun t => dotProduct (A (T.param 0 t)) T.e2) (Icc 0 1) :=
    fun t ht => hdot_cwa (fun t' => (0, t')) T.e2 t
      (hA_cont.comp (f := fun t' : ℝ => (0, t'))
        (continuous_const.prodMk continuous_id).continuousOn
        fun t' ht' => ⟨le_rfl, ht'.1, by linarith [ht'.2]⟩) ht
  have hbi3 : ContinuousOn (fun s => dotProduct (A (T.param s (1 - s))) T.e1) (Icc 0 1) :=
    fun s hs => hdot_cwa (fun s' => (s', 1 - s')) T.e1 s
      (hA_cont.comp (f := fun s' : ℝ => (s', 1 - s'))
        (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn
        fun s' hs' => ⟨hs'.1, by linarith [hs'.2], by linarith⟩) hs
  have hbi4 : ContinuousOn (fun s => dotProduct (A (T.param s 0)) T.e1) (Icc 0 1) :=
    fun s hs => hdot_cwa (fun s' => (s', 0)) T.e1 s
      (hA_cont.comp (f := fun s' : ℝ => (s', 0))
        (continuous_id.prodMk continuous_const).continuousOn
        fun s' hs' => ⟨hs'.1, le_rfl, by linarith [hs'.2]⟩) hs
  rw [intervalIntegral.integral_sub (hbi1.intervalIntegrable_of_Icc zero_le_one) (hbi2.intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_sub (hbi3.intervalIntegrable_of_Icc zero_le_one) (hbi4.intervalIntegrable_of_Icc zero_le_one)]
  have he_ab : (∫ s in (0 : ℝ)..1, dotProduct (A (T.param s 0)) T.e1) = segIntegral A T.a T.b := by
    unfold segIntegral Tri.param Tri.e1; congr 1; ext s; simp
  have he_ca : -(∫ t in (0 : ℝ)..1, dotProduct (A (T.param 0 t)) T.e2) = segIntegral A T.c T.a := by
    rw [segIntegral_swap A T.a T.c]
    unfold segIntegral Tri.param Tri.e2; congr 1; congr 1; ext t; simp
  have he_bc : (∫ t in (0 : ℝ)..1, dotProduct (A (T.param (1 - t) t)) T.e2) -
      (∫ s in (0 : ℝ)..1, dotProduct (A (T.param s (1 - s))) T.e1) = segIntegral A T.b T.c := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ => dotProduct (A (T.param s (1 - s))) T.e1) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hcomp
    have hbi3_c : ContinuousOn (fun t : ℝ => dotProduct (A (T.param (1 - t) t)) T.e1) (Icc 0 1) :=
      fun t ht => hdot_cwa (fun t' => (1 - t', t')) T.e1 t
        (hA_cont.comp (f := fun t' : ℝ => (1 - t', t'))
          ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
          fun t' ht' => ⟨by linarith [ht'.2], ht'.1, by linarith⟩) ht
    have hbi3' : IntervalIntegrable (fun t : ℝ => dotProduct (A (T.param (1 - t) t)) T.e1) volume 0 1 :=
      hbi3_c.intervalIntegrable_of_Icc zero_le_one
    calc _ = (∫ t in (0 : ℝ)..1, dotProduct (A (T.param (1 - t) t)) T.e2) -
            (∫ t in (0 : ℝ)..1, dotProduct (A (T.param (1 - t) t)) T.e1) := by rw [hcomp]
      _ = ∫ t in (0 : ℝ)..1, (dotProduct (A (T.param (1 - t) t)) T.e2 - dotProduct (A (T.param (1 - t) t)) T.e1) :=
            (intervalIntegral.integral_sub (hbi1.intervalIntegrable_of_Icc zero_le_one) hbi3').symm
      _ = segIntegral A T.b T.c := by
            unfold segIntegral; congr 1; ext t
            have hp : T.param (1 - t) t = T.b + t • (T.c - T.b) := by ext i; simp [Tri.param, Tri.e1, Tri.e2]; ring
            have hd : T.c - T.b = T.e2 - T.e1 := by simp [Tri.e1, Tri.e2]
            rw [hp, hd, dotProduct_sub]
  linarith [he_ab, he_bc, he_ca]
lemma windingNum_locally_constant {m : ℕ} {T : Fin m → Tri} (hc : IsClosedMesh T)
    (x : Space) (hx : x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ) :
    ∃ δ > 0, ∀ y : Space, eucNorm (y - x) < δ → windingNum T y = windingNum T x := by
  have hS_closed : IsClosed (⋃ i : Fin m, (T i).toSet) :=
    (isCompact_iUnion fun i => (T i).toSet_isCompact).isClosed
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl x hx
  refine ⟨δ, hδ, fun y hy => ?_⟩
  let v := y - x
  let γ (t : ℝ) : Space := x + t • v
  have hγ_U : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := by
    intro t ht
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, show γ t - x = t • v by dsimp [γ]; abel]
    calc ‖t • v‖ ≤ eucNorm (t • v) := pi_norm_le_eucNorm _
      _ = t * eucNorm v := by rw [eucNorm_smul, abs_of_nonneg ht.1]
      _ ≤ 1 * eucNorm v := mul_le_mul_of_nonneg_right ht.2 (eucNorm_nonneg v)
      _ < δ := by linarith
  have hderiv0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ => windingNum T (γ τ)) 0 t := by
    intro t ht
    have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
      solidAngle_deriv_eq_boundary (T i) (γ t) v (fun hi => hγ_U t ht (mem_iUnion.mpr ⟨i, hi⟩))
    have hF_cont : ContinuousOn (fun z : Space => vecPot v (z - γ t)) (⋃ i : Fin m, (T i).edgeSet) := by
      intro z hz
      have hne : z - γ t ≠ 0 := by
        intro h0
        apply hγ_U t ht
        have : z = γ t := sub_eq_zero.mp h0
        rw [← this]
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz
        refine mem_iUnion.mpr ⟨i, ?_⟩
        rcases hi with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
        · exact ⟨u, 0, hu.1, le_rfl, by linarith [hu.2], by simp [Tri.e1]⟩
        · exact ⟨1 - u, u, by linarith [hu.2], hu.1, by linarith, by ext j; simp [Tri.e1, Tri.e2]; ring⟩
        · exact ⟨0, 1 - u, le_rfl, by linarith [hu.2], by linarith [hu.1], by ext j; simp [Tri.e2]; ring⟩
      have hpar : Continuous (fun w : Space => w - γ t) := continuous_id.sub continuous_const
      have hn_c : ContinuousAt (fun w : Space => eucNorm (w - γ t)) z :=
        (continuousAt_eucNorm _).comp hpar.continuousAt
      exact (((hn_c.pow 3).inv₀ (pow_ne_zero 3 (eucNorm_pos hne).ne')).smul
        (continuous_pi fun i => by fin_cases i <;> simp [crossProduct] <;> fun_prop :
          Continuous fun w : Space => crossProduct v (w - γ t)).continuousAt).continuousWithinAt
    have hzero : (∑ i : Fin m,
        (segIntegral (fun z => vecPot v (z - γ t)) (T i).a (T i).b +
         segIntegral (fun z => vecPot v (z - γ t)) (T i).b (T i).c +
         segIntegral (fun z => vecPot v (z - γ t)) (T i).c (T i).a)) = 0 := hc _ hF_cont
    have hsm := hsum.const_mul (4 * Real.pi)⁻¹
    rw [hzero, mul_zero] at hsm
    have hsm_s : HasDerivAt (fun τ : ℝ => (4 * Real.pi)⁻¹ * ∑ i : Fin m, solidAngle (T i) (γ t + τ • v)) 0 0 := by
      simpa only [Finset.sum_apply] using hsm
    have heq_f : (fun τ : ℝ => (4 * Real.pi)⁻¹ * ∑ i : Fin m, solidAngle (T i) (γ t + τ • v)) =
        fun τ : ℝ => windingNum T (γ (t + τ)) := by
      ext τ; unfold windingNum; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ext j; simp [γ, v]; ring
    rw [heq_f] at hsm_s
    have hsm_t : HasDerivAt (fun τ : ℝ => windingNum T (γ (t + τ))) 0 0 := hsm_s
    refine (hsm_t.comp_of_eq t
      (show HasDerivAt (fun τ : ℝ => τ - t) 1 t from by simpa using (hasDerivAt_id t).sub_const t)
      (sub_self t).symm).congr_of_eventuallyEq
      (Eventually.of_forall fun τ => by simp) |>.congr_deriv (by simp)
  have hconst : windingNum T (γ 1) = windingNum T (γ 0) := by
    by_contra hne
    have hcont : ContinuousOn (fun t => windingNum T (γ t)) (Icc 0 1) :=
      fun t ht => (hderiv0 t ht).differentiableAt.continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun t => windingNum T (γ t)) t :=
      fun t ht => (hderiv0 t (Ioo_subset_Icc_self ht)).differentiableAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun t => windingNum T (γ t)) zero_lt_one hcont
      (fun t ht => (hdiff t ht).differentiableWithinAt)
    have h0 := (hderiv0 c (Ioo_subset_Icc_self hc_mem)).deriv
    rw [h0] at hc_eq
    have : windingNum T (γ 1) - windingNum T (γ 0) = 0 := by linarith
    exact hne (sub_eq_zero.mp this)
  have h1 : γ 1 = y := by ext i; simp [γ, v]
  have h0 : γ 0 = x := by simp [γ]
  simpa [h1, h0] using hconst
lemma abs_solidAngle_le (T : Tri) (x : Space) {R : ℝ} (hR : 0 < R)
    (hdist : ∀ p ∈ T.toSet, R ≤ eucNorm (p - x)) :
    |solidAngle T x| ≤ T.area / R ^ 2 := by
  have hpt : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      |dotProduct (coulomb (T.param s t - x)) T.normal| ≤ eucNorm T.normal / R ^ 2 := by
    intro s t hs ht hst
    have hmem : T.param s t ∈ T.toSet := ⟨s, t, hs, ht, hst, rfl⟩
    have hn : R ≤ eucNorm (T.param s t - x) := hdist _ hmem
    have hne : T.param s t - x ≠ 0 := eucNorm_eq_zero.not.mp (lt_of_lt_of_le hR hn).ne'
    calc |dotProduct (coulomb (T.param s t - x)) T.normal|
        ≤ eucNorm (coulomb (T.param s t - x)) * eucNorm T.normal := abs_dotProduct_le _ _
      _ = eucNorm T.normal / eucNorm (T.param s t - x) ^ 2 := by
          rw [eucNorm_coulomb hne]; ring
      _ ≤ eucNorm T.normal / R ^ 2 :=
          div_le_div_of_nonneg_left (eucNorm_nonneg _) (by positivity) (pow_le_pow_left₀ hR.le hn 2)
  have hinner : ∀ s ∈ Ioc (0 : ℝ) 1,
      |∫ t in (0 : ℝ)..(1 - s), dotProduct (coulomb (T.param s t - x)) T.normal| ≤
        (1 - s) * (eucNorm T.normal / R ^ 2) := by
    intro s hs
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := eucNorm T.normal / R ^ 2)
      (a := 0) (b := 1 - s) (f := fun t => dotProduct (coulomb (T.param s t - x)) T.normal)
      fun t ht => by
        rw [uIoc_of_le (by linarith [hs.2])] at ht
        simpa [Real.norm_eq_abs] using hpt s t hs.1.le ht.1.le (by linarith [ht.2])
    rw [Real.norm_eq_abs, sub_zero, show |1 - s| = 1 - s from abs_of_nonneg (by linarith [hs.2])] at h
    exact h.trans_eq (mul_comm _ _)
  have h := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1)
    (g := fun s => (1 - s) * (eucNorm T.normal / R ^ 2))
    (f := fun s => ∫ t in (0 : ℝ)..(1 - s), dotProduct (coulomb (T.param s t - x)) T.normal)
    zero_le_one
    (by filter_upwards with s hs
        rw [Real.norm_eq_abs]; exact hinner s hs)
    ((by fun_prop : Continuous fun s : ℝ => (1 - s) * (eucNorm T.normal / R ^ 2)).intervalIntegrable (μ := volume) 0 1)
  rw [Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
      (intervalIntegrable_const (μ := volume)) (continuous_id.intervalIntegrable (μ := volume) 0 1)]
  simp [Tri.area]; ring
lemma windingNum_tendsto_zero {m : ℕ} (T : Fin m → Tri) :
    ∀ ε > 0, ∃ R > 0, ∀ x : Space, R < eucNorm x → |windingNum T x| < ε := by
  intro ε hε
  let M : ℝ := ∑ i : Fin m, (eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c)
  let A : ℝ := ∑ i : Fin m, (T i).area
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ => (T i).area_nonneg
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => by
    linarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
  let D : ℝ := Real.sqrt (A / (4 * Real.pi * ε) + 1)
  refine ⟨M + D, by positivity, fun x hx => ?_⟩
  have hD_pos : 0 < D := by positivity
  have hdist : ∀ i : Fin m, ∀ p ∈ (T i).toSet, D ≤ eucNorm (p - x) := by
    intro i p ⟨s, t, hs, ht, hst, hp⟩
    rw [hp]
    have hp_le : eucNorm ((T i).a + s • (T i).e1 + t • (T i).e2) ≤ M := by
      have h1 : (T i).a + s • (T i).e1 + t • (T i).e2 =
          (1 - s - t) • (T i).a + s • (T i).b + t • (T i).c := by
        ext j; simp [Tri.e1, Tri.e2]; ring
      rw [h1]
      have hle_i : eucNorm ((1 - s - t) • (T i).a + s • (T i).b + t • (T i).c) ≤
          eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c := by
        calc _ ≤ eucNorm ((1 - s - t) • (T i).a + s • (T i).b) + eucNorm (t • (T i).c) := eucNorm_add_le _ _
          _ ≤ eucNorm ((1 - s - t) • (T i).a) + eucNorm (s • (T i).b) + eucNorm (t • (T i).c) := by
              linarith [eucNorm_add_le ((1 - s - t) • (T i).a) (s • (T i).b)]
          _ = (1 - s - t) * eucNorm (T i).a + s * eucNorm (T i).b + t * eucNorm (T i).c := by
              simp [eucNorm_smul, abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ 1 - s - t)]
          _ ≤ eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c := by
              nlinarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
      exact hle_i.trans (Finset.single_le_sum (f := fun j : Fin m => eucNorm (T j).a + eucNorm (T j).b + eucNorm (T j).c)
        (fun j _ => by linarith [eucNorm_nonneg (T j).a, eucNorm_nonneg (T j).b, eucNorm_nonneg (T j).c])
        (Finset.mem_univ i))
    have htri : eucNorm x ≤ eucNorm ((T i).a + s • (T i).e1 + t • (T i).e2) +
        eucNorm ((T i).a + s • (T i).e1 + t • (T i).e2 - x) := by
      have h := eucNorm_sub_le x ((T i).a + s • (T i).e1 + t • (T i).e2) 0
      simp only [sub_zero] at h
      have hsymm : eucNorm (x - ((T i).a + s • (T i).e1 + t • (T i).e2)) =
          eucNorm ((T i).a + s • (T i).e1 + t • (T i).e2 - x) := by
        have : x - ((T i).a + s • (T i).e1 + t • (T i).e2) =
            (-1 : ℝ) • ((T i).a + s • (T i).e1 + t • (T i).e2 - x) := by ext j; simp
        rw [this, eucNorm_smul]; simp
      linarith
    linarith
  have hsum : |∑ i : Fin m, solidAngle (T i) x| ≤ A / D ^ 2 := by
    calc _ ≤ ∑ i : Fin m, |solidAngle (T i) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, (T i).area / D ^ 2 :=
          Finset.sum_le_sum fun i _ => abs_solidAngle_le (T i) x hD_pos (hdist i)
      _ = A / D ^ 2 := (Finset.sum_div _ _ _).symm
  unfold windingNum
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  have hDsq : D ^ 2 = A / (4 * Real.pi * ε) + 1 := Real.sq_sqrt (by positivity)
  calc (4 * Real.pi)⁻¹ * |∑ i : Fin m, solidAngle (T i) x|
      ≤ (4 * Real.pi)⁻¹ * (A / D ^ 2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ < ε := by
        rw [hDsq, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
        have h1 : A / (A / (4 * Real.pi * ε) + 1) < 4 * Real.pi * ε := by
          rw [div_lt_iff₀ (by positivity)]
          have : (4 * Real.pi * ε) * (A / (4 * Real.pi * ε)) = A := by field_simp [Real.pi_pos.ne', hε.ne']
          have hpos' : 0 < 4 * Real.pi * ε := by positivity
          linarith
        linarith
lemma disk_integral_coulomb (d a : ℝ) (hd : d ≠ 0) (ha : 0 < a) :
    ∫ z in {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 < a ^ 2},
      d / (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ) =
    2 * Real.pi * (d / |d| - d / Real.sqrt (a ^ 2 + d ^ 2)) := by
  let D2 : Set (Fin 2 → ℝ) := {z | z 0 ^ 2 + z 1 ^ 2 < a ^ 2}
  let Dp : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < a ^ 2}
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hme := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
  have hpre : e ⁻¹' Dp = D2 := by ext z; simp [e, Dp, D2]
  have hDp_meas : MeasurableSet Dp := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hf_cont : Continuous (fun p : ℝ × ℝ => d / (p.1 ^ 2 + p.2 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) := by
    refine continuous_const.div ?_ fun p => (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 + d ^ 2).rpow_const fun p =>
      Or.inl (by positivity)
  have hrew : (∫ z in D2, d / (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) =
      ∫ p in Dp, d / (p.1 ^ 2 + p.2 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← hpre]
    have hsm := setIntegral_map (μ := (volume : Measure (Fin 2 → ℝ))) hDp_meas
      hf_cont.aestronglyMeasurable e.measurable.aemeasurable
    rw [hme.map_eq] at hsm
    exact hsm.symm
  rw [hrew, ← integral_indicator hDp_meas]
  rw [← integral_comp_polarCoord_symm]
  have hpol_eq : (∫ q in polarCoord.target,
        q.1 • Dp.indicator (fun p : ℝ × ℝ => d / (p.1 ^ 2 + p.2 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ))
          (polarCoord.symm q)) =
      ∫ q in Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi,
        q.1 * d / (q.1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ) := by
    have hsub : Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩; exact ⟨hr.1, hθ⟩
    have hpt_m : MeasurableSet polarCoord.target := measurableSet_Ioi.prod measurableSet_Ioo
    have hdiff_zero : ∀ q ∈ polarCoord.target \ (Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi),
        q.1 • Dp.indicator (fun p : ℝ × ℝ => d / (p.1 ^ 2 + p.2 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ))
          (polarCoord.symm q) = 0 := by
      rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hnot⟩
      have hge : a ≤ r := by
        by_contra hlt; push Not at hlt; exact hnot ⟨⟨hr, hlt⟩, hθ⟩
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ; nlinarith
      have hnmem : polarCoord.symm (r, θ) ∉ Dp := by
        simp only [polarCoord_symm_apply, Dp, mem_ofPred_eq, hsq, not_lt]
        exact pow_le_pow_left₀ ha.le hge 2
      rw [Set.indicator_of_notMem hnmem, smul_zero]
    have hrect_m : MeasurableSet (Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    rw [← integral_indicator hpt_m, ← integral_indicator hrect_m]
    congr 1; ext q
    by_cases hq : q ∈ Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem (hsub hq), Set.indicator_of_mem hq]
      rcases q with ⟨r, θ⟩
      rcases hq with ⟨⟨hr0, hra⟩, hθ⟩
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        have := Real.cos_sq_add_sin_sq θ; nlinarith
      have hmem : polarCoord.symm (r, θ) ∈ Dp := by
        simp only [polarCoord_symm_apply, Dp, mem_ofPred_eq, hsq]
        exact pow_lt_pow_left₀ hra hr0.le (by norm_num)
      rw [Set.indicator_of_mem hmem]
      simp only [polarCoord_symm_apply, hsq, smul_eq_mul, mul_div_assoc]
    · rw [Set.indicator_of_notMem hq]
      by_cases hp : q ∈ polarCoord.target
      · rw [Set.indicator_of_mem hp]; exact hdiff_zero q ⟨hp, hq⟩
      · rw [Set.indicator_of_notMem hp]
  have hprod : (∫ q in Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi,
        q.1 * d / (q.1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) =
      (∫ r in Ioo (0 : ℝ) a, r * d / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) *
      (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod_mul (f := fun r : ℝ => r * d / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ))
      (g := fun _ : ℝ => (1 : ℝ)) (Ioo 0 a) (Ioo (-Real.pi) Real.pi) |> fun h => by
        simpa only [mul_one] using h
  have hθ : (∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
  have hrad : (∫ r in Ioo (0 : ℝ) a, r * d / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) =
      d / |d| - d / Real.sqrt (a ^ 2 + d ^ 2) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le]
    have hder : ∀ r : ℝ, HasDerivAt (fun t : ℝ => -d / Real.sqrt (t ^ 2 + d ^ 2))
        (r * d / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) r := by
      intro r
      have hpos : 0 < r ^ 2 + d ^ 2 := by positivity
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + d ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (d ^ 2)
      have hsqrt := hsq.sqrt hpos.ne'
      have hdiv := (hasDerivAt_const r (-d)).div hsqrt (Real.sqrt_pos.mpr hpos).ne'
      refine hdiv.congr_deriv ?_
      have hpow : (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ) = (r ^ 2 + d ^ 2) * Real.sqrt (r ^ 2 + d ^ 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
      have hsq2 : Real.sqrt (r ^ 2 + d ^ 2) ^ 2 = r ^ 2 + d ^ 2 := Real.sq_sqrt hpos.le
      rw [hpow]; field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
      rw [show Real.sqrt (r ^ 2 + d ^ 2) ^ 2 = r ^ 2 + d ^ 2 from hsq2]; ring
    have hcont : Continuous (fun r : ℝ => r * d / (r ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) := by
      refine (continuous_id.mul continuous_const).div ?_ fun r => (Real.rpow_pos_of_pos (by positivity) _).ne'
      exact (by fun_prop : Continuous fun r : ℝ => r ^ 2 + d ^ 2).rpow_const fun r => Or.inl (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder r) (hcont.intervalIntegrable 0 a)]
    simp [Real.sqrt_sq_eq_abs]; ring
  rw [hpol_eq, hprod, hrad, hθ]; ring
lemma solidAngle_eq_plane_integral (T : Tri) (h : T.normal ≠ 0) (p : Space)
    (hp : dotProduct (p - T.a) T.unitN = 0) (d : ℝ) (hd : d ≠ 0) :
    solidAngle T (p + d • T.unitN) =
      (-1) * ∫ z in {z : Fin 2 → ℝ | p + z 0 • (orthoFrame T.unitN (T.unitN_dot_self h)).1 +
        z 1 • (orthoFrame T.unitN (T.unitN_dot_self h)).2 ∈ T.toSet},
        d / (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ) := by
  have hu := T.unitN_dot_self h
  set v₁ := (orthoFrame T.unitN hu).1
  set v₂ := (orthoFrame T.unitN hu).2
  rcases orthoFrame_props hu with ⟨hv₁, hv₂, hv₁v₂, huv₁, huv₂, hcr⟩
  have hv₂v₁ : dotProduct v₂ v₁ = 0 := by rw [dotProduct_comm]; exact hv₁v₂
  have hv₁u : dotProduct v₁ T.unitN = 0 := by rw [dotProduct_comm]; exact huv₁
  have hv₂u : dotProduct v₂ T.unitN = 0 := by rw [dotProduct_comm]; exact huv₂
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    ![![dotProduct T.e1 v₁, dotProduct T.e2 v₁],
      ![dotProduct T.e1 v₂, dotProduct T.e2 v₂]]
  let p0 : Fin 2 → ℝ := ![dotProduct (T.a - p) v₁, dotProduct (T.a - p) v₂]
  have h1u : dotProduct T.e1 T.unitN = 0 := by
    unfold Tri.unitN; rw [dotProduct_smul, smul_eq_mul,
      show dotProduct T.e1 T.normal = 0 by rw [dotProduct_comm]; exact cross_dot_left T.e1 T.e2, mul_zero]
  have h2u : dotProduct T.e2 T.unitN = 0 := by
    unfold Tri.unitN; rw [dotProduct_smul, smul_eq_mul,
      show dotProduct T.e2 T.normal = 0 by rw [dotProduct_comm]; exact cross_dot_right T.e1 T.e2, mul_zero]
  have hrec_a : T.a - p = dotProduct (T.a - p) v₁ • v₁ + dotProduct (T.a - p) v₂ • v₂ := by
    have hrec := frameEquiv_right_inv_eq hu (T.a - p)
    have h0 : dotProduct (T.a - p) T.unitN = 0 := by
      have : T.a - p = -(p - T.a) := by abel
      rw [this, neg_dotProduct, hp, neg_zero]
    rw [h0, zero_smul, add_zero] at hrec; exact hrec.symm
  have hrec_e1 : T.e1 = dotProduct T.e1 v₁ • v₁ + dotProduct T.e1 v₂ • v₂ := by
    have hrec := frameEquiv_right_inv_eq hu T.e1
    rw [h1u, zero_smul, add_zero] at hrec; exact hrec.symm
  have hrec_e2 : T.e2 = dotProduct T.e2 v₁ • v₁ + dotProduct T.e2 v₂ • v₂ := by
    have hrec := frameEquiv_right_inv_eq hu T.e2
    rw [h2u, zero_smul, add_zero] at hrec; exact hrec.symm
  have hdet_eq : |A.det| = eucNorm T.normal := by
    have hcross_eq : T.normal = A.det • T.unitN := by
      change crossProduct T.e1 T.e2 = A.det • T.unitN
      rw [hrec_e1, hrec_e2, show A.det = dotProduct T.e1 v₁ * dotProduct T.e2 v₂ -
          dotProduct T.e2 v₁ * dotProduct T.e1 v₂ by rw [Matrix.det_fin_two]; simp [A]]
      have hlin : crossProduct (dotProduct T.e1 v₁ • v₁ + dotProduct T.e1 v₂ • v₂)
          (dotProduct T.e2 v₁ • v₁ + dotProduct T.e2 v₂ • v₂) =
          (dotProduct T.e1 v₁ * dotProduct T.e2 v₂ - dotProduct T.e2 v₁ * dotProduct T.e1 v₂) •
            crossProduct v₁ v₂ := by ext i; fin_cases i <;> simp [crossProduct] <;> ring
      rw [hlin, hcr]
    have := congrArg eucNorm hcross_eq
    rw [eucNorm_smul, show eucNorm T.unitN = 1 by unfold eucNorm; rw [hu]; simp, mul_one] at this
    exact this.symm
  have hdet_ne : A.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet_eq; exact (eucNorm_pos h).ne' hdet_eq.symm
  let Δ : Set (Fin 2 → ℝ) := {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}
  let T2 : Set (Fin 2 → ℝ) := {z | p + z 0 • v₁ + z 1 • v₂ ∈ T.toSet}
  let φ (q : Fin 2 → ℝ) : Fin 2 → ℝ := Matrix.toLin' A q + p0
  have himg : φ '' Δ = T2 := by
    ext z; constructor
    · rintro ⟨q, ⟨h0, h1, h01⟩, rfl⟩
      refine ⟨q 0, q 1, h0, h1, h01, ?_⟩
      have hq0 : φ q 0 = q 0 * dotProduct T.e1 v₁ + q 1 * dotProduct T.e2 v₁ + dotProduct (T.a - p) v₁ := by
        simp only [φ, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_zero]
        change (∑ k : Fin 2, A 0 k * q k) + dotProduct (T.a - p) v₁ = _
        rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hq1 : φ q 1 = q 0 * dotProduct T.e1 v₂ + q 1 * dotProduct T.e2 v₂ + dotProduct (T.a - p) v₂ := by
        simp only [φ, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_one]
        change (∑ k : Fin 2, A 1 k * q k) + dotProduct (T.a - p) v₂ = _
        rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hq0, hq1]
      conv_rhs => rw [hrec_e1, hrec_e2]
      have hta : T.a = p + dotProduct (T.a - p) v₁ • v₁ + dotProduct (T.a - p) v₂ • v₂ := by
        ext i; have hi := congrFun hrec_a i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
      conv_rhs => rw [hta]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rintro ⟨s, t, hs, ht, hst, hz⟩
      refine ⟨![s, t], ⟨hs, ht, hst⟩, ?_⟩
      have hdiff : z 0 • v₁ + z 1 • v₂ =
          (dotProduct (T.a - p) v₁ + s * dotProduct T.e1 v₁ + t * dotProduct T.e2 v₁) • v₁ +
          (dotProduct (T.a - p) v₂ + s * dotProduct T.e1 v₂ + t * dotProduct T.e2 v₂) • v₂ := by
        have h1 : z 0 • v₁ + z 1 • v₂ = (T.a - p) + s • T.e1 + t • T.e2 := by
          ext i; have hi := congrFun hz i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
        rw [h1]; conv_lhs => rw [hrec_a, hrec_e1, hrec_e2]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      ext i
      have hi1 := congrArg (fun w => dotProduct w v₁) hdiff
      have hi2 := congrArg (fun w => dotProduct w v₂) hdiff
      have hv1' : dotProduct v₁ v₁ = 1 := hv₁
      have hv2' : dotProduct v₂ v₂ = 1 := hv₂
      have hv12' : dotProduct v₁ v₂ = 0 := hv₁v₂
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hv1', hv2', hv12', hv₂v₁,
        mul_one, mul_zero, add_zero, zero_add] at hi1 hi2
      fin_cases i
      · have h0 : φ ![s, t] 0 = s * dotProduct T.e1 v₁ + t * dotProduct T.e2 v₁ + dotProduct (T.a - p) v₁ := by
          simp only [φ, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_zero]
          change (∑ k : Fin 2, A 0 k * ![s, t] k) + dotProduct (T.a - p) v₁ = _
          rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        exact (by rw [h0]; linarith : φ ![s, t] 0 = z 0)
      · have h1 : φ ![s, t] 1 = s * dotProduct T.e1 v₂ + t * dotProduct T.e2 v₂ + dotProduct (T.a - p) v₂ := by
          simp only [φ, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_one]
          change (∑ k : Fin 2, A 1 k * ![s, t] k) + dotProduct (T.a - p) v₂ = _
          rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        exact (by rw [h1]; linarith : φ ![s, t] 1 = z 1)
  have hfn : ∀ q : Fin 2 → ℝ,
      dotProduct (coulomb (T.param (q 0) (q 1) - (p + d • T.unitN))) T.normal =
      (-eucNorm T.normal) * (d / ((φ q) 0 ^ 2 + (φ q) 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) := by
    intro q
    have hpt : T.param (q 0) (q 1) - (p + d • T.unitN) =
        (φ q) 0 • v₁ + (φ q) 1 • v₂ + (-d) • T.unitN := by
      unfold Tri.param
      have hsub : T.a + q 0 • T.e1 + q 1 • T.e2 - (p + d • T.unitN) =
          (T.a - p) + q 0 • T.e1 + q 1 • T.e2 + (-d) • T.unitN := by ext i; simp; ring
      have hq0 : φ q 0 = q 0 * dotProduct T.e1 v₁ + q 1 * dotProduct T.e2 v₁ + dotProduct (T.a - p) v₁ := by
        simp only [φ, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_zero]
        change (∑ k : Fin 2, A 0 k * q k) + dotProduct (T.a - p) v₁ = _
        rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hq1 : φ q 1 = q 0 * dotProduct T.e1 v₂ + q 1 * dotProduct T.e2 v₂ + dotProduct (T.a - p) v₂ := by
        simp only [φ, Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, p0, Matrix.cons_val_one]
        change (∑ k : Fin 2, A 1 k * q k) + dotProduct (T.a - p) v₂ = _
        rw [Fin.sum_univ_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hsub, hq0, hq1]; conv_lhs => rw [hrec_a, hrec_e1, hrec_e2]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsq : dotProduct (T.param (q 0) (q 1) - (p + d • T.unitN))
        (T.param (q 0) (q 1) - (p + d • T.unitN)) = (φ q) 0 ^ 2 + (φ q) 1 ^ 2 + d ^ 2 := by
      rw [hpt]
      have hv1' : dotProduct v₁ v₁ = 1 := hv₁
      have hv2' : dotProduct v₂ v₂ = 1 := hv₂
      have hv12' : dotProduct v₁ v₂ = 0 := hv₁v₂
      have huv1' : dotProduct T.unitN v₁ = 0 := huv₁
      have huv2' : dotProduct T.unitN v₂ = 0 := huv₂
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv1', hv2', hv12', hv₂v₁, huv1', huv2', hv₁u, hv₂u, hu]; ring
    have hcube : eucNorm (T.param (q 0) (q 1) - (p + d • T.unitN)) ^ 3 =
        ((φ q) 0 ^ 2 + (φ q) 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ) := by
      unfold eucNorm; rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hdp : dotProduct (T.param (q 0) (q 1) - (p + d • T.unitN)) T.normal =
        (-d) * eucNorm T.normal := by
      have hN : T.normal = eucNorm T.normal • T.unitN := by
        unfold Tri.unitN; rw [smul_smul, mul_inv_cancel₀ (eucNorm_pos h).ne', one_smul]
      nth_rw 1 [hpt]; nth_rw 1 [hN]
      simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv₁u, hv₂u, hu]
      ring
    unfold coulomb; rw [smul_dotProduct, smul_eq_mul, hcube, hdp]; ring
  have hL : solidAngle T (p + d • T.unitN) =
      ∫ q in Δ, dotProduct (coulomb (T.param (q 0) (q 1) - (p + d • T.unitN))) T.normal := by
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
    have hme := volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
    let Δp : Set (ℝ × ℝ) := {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 + r.2 ≤ 1}
    have hΔp_meas : MeasurableSet Δp :=
      (isClosed_le continuous_const continuous_fst).measurableSet.inter
        ((isClosed_le continuous_const continuous_snd).measurableSet.inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet)
    have hpre : e ⁻¹' Δp = Δ := by ext q; simp [e, Δp, Δ]
    have hg_cont : Continuous (fun r : ℝ × ℝ =>
        dotProduct (coulomb (T.param r.1 r.2 - (p + d • T.unitN))) T.normal) := by
      have : ∀ r : ℝ × ℝ, dotProduct (coulomb (T.param r.1 r.2 - (p + d • T.unitN))) T.normal =
          (-eucNorm T.normal) * (d / ((φ ![r.1, r.2]) 0 ^ 2 + (φ ![r.1, r.2]) 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) :=
        fun r => hfn ![r.1, r.2]
      simp_rw [this]
      refine continuous_const.mul (continuous_const.div ?_ fun r => (Real.rpow_pos_of_pos (by positivity) _).ne')
      exact (by simp [φ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fun_prop :
        Continuous fun r : ℝ × ℝ => (φ ![r.1, r.2]) 0 ^ 2 + (φ ![r.1, r.2]) 1 ^ 2 + d ^ 2).rpow_const
          fun r => Or.inl (by positivity)
    have hΔp_comp : IsCompact Δp :=
      IsCompact.of_isClosed_subset
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
        ((isClosed_le continuous_const continuous_fst).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
        fun r hr => ⟨⟨hr.1, by linarith [hr.2.1, hr.2.2]⟩, ⟨hr.2.1, by linarith [hr.1, hr.2.2]⟩⟩
    have hint : Integrable (Δp.indicator fun r : ℝ × ℝ =>
        dotProduct (coulomb (T.param r.1 r.2 - (p + d • T.unitN))) T.normal) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff hΔp_meas).mpr (hg_cont.continuousOn.integrableOn_compact hΔp_comp)
    have h1 : solidAngle T (p + d • T.unitN) =
        ∫ r in Δp, dotProduct (coulomb (T.param r.1 r.2 - (p + d • T.unitN))) T.normal := by
      rw [← integral_indicator hΔp_meas, Measure.volume_eq_prod, integral_prod _ hint]
      unfold solidAngle
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hs]
        rw [intervalIntegral.integral_of_le (by linarith [hs.2]), ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht0
        by_cases ht : t ∈ Ioc (0 : ℝ) (1 - s)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show (s, t) ∈ Δp from ⟨hs.1.le, ht.1.le, by linarith [ht.2]⟩)]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
          intro hm; exact ht ⟨lt_of_le_of_ne hm.2.1 (Ne.symm ht0), by linarith [hm.2.2]⟩
      · simp only [Set.indicator_of_notMem hs]; symm
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t => Set.indicator_of_notMem ?_ _)
        intro hm; exact hs ⟨lt_of_le_of_ne hm.1 (Ne.symm hs0), by linarith [hm.2.1, hm.2.2]⟩
    rw [h1, ← hpre, ← hme.setIntegral_preimage_emb e.measurableEmbedding]
    rfl
  have hcov : (∫ q in Δ, d / ((φ q) 0 ^ 2 + (φ q) 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) =
      |A.det|⁻¹ * ∫ z in T2, d / (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ) := by
    let g (z : Fin 2 → ℝ) : ℝ := d / (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)
    have hshift : (∫ z in T2, g z) = ∫ w in Matrix.toLin' A '' Δ, g (w + p0) := by
      have himg' : T2 = (fun w => w + p0) '' (Matrix.toLin' A '' Δ) := by
        rw [← himg]; ext z; simp only [φ, Set.mem_image, exists_exists_and_eq_and]
      rw [himg']
      have hpre' : (fun w => w + p0) '' (Matrix.toLin' A '' Δ) =
          (Homeomorph.subRight p0).toMeasurableEquiv ⁻¹' (Matrix.toLin' A '' Δ) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hz; exact ⟨z - p0, hz, by abel⟩
      have hms_im : MeasurableSet (Matrix.toLin' A '' Δ) := by
        have hΔ_comp : IsCompact Δ :=
          IsCompact.of_isClosed_subset
            (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))
            ((isClosed_le continuous_const (continuous_apply 0)).inter
              ((isClosed_le continuous_const (continuous_apply 1)).inter
                (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const)))
            fun q hq i _ => by
              have hq0 : 0 ≤ q 0 := hq.1
              have hq1 : 0 ≤ q 1 := hq.2.1
              have hq01 : q 0 + q 1 ≤ 1 := hq.2.2
              fin_cases i
              · exact ⟨by simpa using hq0, by simp; linarith⟩
              · exact ⟨by simpa using hq1, by simp; linarith⟩
        exact (hΔ_comp.image (Matrix.toLin' A).toContinuousLinearMap.continuous).isClosed.measurableSet
      rw [hpre']
      have hmp_sub := measurePreserving_sub_right (volume : Measure (Fin 2 → ℝ)) p0
      have hsub_eq := hmp_sub.setIntegral_preimage_emb
        (Homeomorph.subRight p0).toMeasurableEquiv.measurableEmbedding
        (fun w => g (w + p0)) (Matrix.toLin' A '' Δ)
      simpa [sub_add_cancel] using hsub_eq
    have hlin := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      (μ := volume) (s := Δ) (f := Matrix.toLin' A)
      (f' := fun _ => (Matrix.toLin' A).toContinuousLinearMap)
      ((isClosed_le continuous_const (continuous_apply 0)).measurableSet.inter
        ((isClosed_le continuous_const (continuous_apply 1)).measurableSet.inter
          (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const).measurableSet))
      (fun q _ => (Matrix.toLin' A).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
      (fun q₁ _ q₂ _ heq => by
        have h1 : Matrix.mulVec A (q₁ - q₂) = 0 := by
          change Matrix.mulVec A q₁ = Matrix.mulVec A q₂ at heq
          rw [Matrix.mulVec_sub, heq, sub_self]
        have hadj : A.det • (q₁ - q₂) = 0 := by
          have := (Matrix.mulVec_mulVec (q₁ - q₂) (Matrix.adjugate A) A).symm
          rw [Matrix.adjugate_mul, h1, Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at this
          exact this
        exact sub_eq_zero.mp ((smul_eq_zero.mp hadj).resolve_left hdet_ne))
      (fun w => g (w + p0))
    simp only [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap', LinearMap.det_toLin',
      smul_eq_mul, integral_const_mul] at hlin
    rw [hshift, hlin]
    have hdet_eq' : |LinearMap.det ((LinearMap.toContinuousLinearMap (Matrix.toLin' A)) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))| = |A.det| := by
      congr 1; exact LinearMap.det_toLin' A
    rw [hdet_eq', inv_mul_cancel_left₀ (abs_ne_zero.mpr hdet_ne)]
  rw [hL]
  simp_rw [hfn]
  rw [integral_const_mul, hcov]
  have hn_ne : eucNorm T.normal ≠ 0 := (eucNorm_pos h).ne'
  rw [hdet_eq, show (-eucNorm T.normal) * ((eucNorm T.normal)⁻¹ *
      ∫ z in T2, d / (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) =
    (-1) * ((eucNorm T.normal * (eucNorm T.normal)⁻¹) *
      ∫ z in T2, d / (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) ^ (3 / 2 : ℝ)) by ring,
    mul_inv_cancel₀ hn_ne, one_mul]
open scoped Classical in
set_option maxHeartbeats 600000 in
lemma solidAngle_jump_tendsto (T : Tri) (p u : Space) (hu : dotProduct u u = 1)
    (hp_not_edge : p ∉ T.edgeSet)
    (htransverse : T.normal ≠ 0 → crossProduct u T.unitN ≠ 0 → dotProduct (p - T.a) T.unitN ≠ 0) :
    Tendsto (fun δ : ℝ => solidAngle T (p + δ • u) - solidAngle T (p - δ • u))
      (𝓝[>] 0)
      (𝓝 (if p ∈ T.toSet then (-4 * Real.pi * dotProduct u T.unitN) else 0)) := by
  by_cases hmem : p ∈ T.toSet
  · have hnd : T.normal ≠ 0 := fun h0 => hp_not_edge (T.toSet_subset_edgeSet_of_normal_eq_zero h0 hmem)
    have hcr : crossProduct u T.unitN = 0 := by
      by_contra hne
      exact htransverse hnd hne (T.toSet_subset_unitPlane hmem)
    have hpar := (unit_cross_eq_zero_iff hu (T.unitN_dot_self hnd)).mp hcr
    have hp_plane : dotProduct (p - T.a) T.unitN = 0 := T.toSet_subset_unitPlane hmem
    obtain ⟨η, hη, hball⟩ := T.exists_ball_subset_toSet_of_not_edge hnd hmem hp_not_edge
    have huN := T.unitN_dot_self hnd
    set v₁ := (orthoFrame T.unitN huN).1
    set v₂ := (orthoFrame T.unitN huN).2
    have hpr := orthoFrame_props huN
    let T2 : Set (Fin 2 → ℝ) := {z | p + z 0 • v₁ + z 1 • v₂ ∈ T.toSet}
    let Bη : Set (Fin 2 → ℝ) := {z | z 0 ^ 2 + z 1 ^ 2 < η ^ 2}
    have hB_sub : Bη ⊆ T2 := by
      intro z hz
      refine hball (p + z 0 • v₁ + z 1 • v₂) ?_ ?_
      · have hv₁u : dotProduct v₁ T.unitN = 0 := by rw [dotProduct_comm]; exact hpr.2.2.2.1
        have hv₂u : dotProduct v₂ T.unitN = 0 := by rw [dotProduct_comm]; exact hpr.2.2.2.2.1
        have : p + z 0 • v₁ + z 1 • v₂ - T.a = (p - T.a) + z 0 • v₁ + z 1 • v₂ := by abel
        rw [this, add_dotProduct, add_dotProduct, hp_plane, smul_dotProduct, smul_dotProduct,
          hv₁u, hv₂u]; simp
      · have hdiff : p + z 0 • v₁ + z 1 • v₂ - p = z 0 • v₁ + z 1 • v₂ := by abel
        rw [hdiff]; unfold eucNorm
        have hv₂v₁ : dotProduct v₂ v₁ = 0 := by rw [dotProduct_comm]; exact hpr.2.2.1
        have hsq : dotProduct (z 0 • v₁ + z 1 • v₂) (z 0 • v₁ + z 1 • v₂) = z 0 ^ 2 + z 1 ^ 2 := by
          have hv1' : dotProduct v₁ v₁ = 1 := hpr.1
          have hv2' : dotProduct v₂ v₂ = 1 := hpr.2.1
          have hv12' : dotProduct v₁ v₂ = 0 := hpr.2.2.1
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            hv1', hv2', hv12', hv₂v₁]; ring
        rw [hsq, ← Real.sqrt_sq hη.le]
        exact Real.sqrt_lt_sqrt (by positivity) hz
    have hT2_fin : volume T2 ≠ ⊤ := by
      have heq_vol : volume T2 = ENNReal.ofReal T.area :=
        T.planeArea_toSet hnd huN (Or.inl rfl) (by
          have : T.a - p = -(p - T.a) := by abel
          rw [this, neg_dotProduct, hp_plane, neg_zero])
      rw [heq_vol]; exact ENNReal.ofReal_ne_top
    have hT2_meas : MeasurableSet T2 :=
      T.toSet_isCompact.isClosed.measurableSet.preimage
        (by fun_prop : Continuous fun z : Fin 2 → ℝ => p + z 0 • v₁ + z 1 • v₂).measurable
    have hB_meas : MeasurableSet Bη := (isOpen_lt (by fun_prop) continuous_const).measurableSet
    have hlim_half : Tendsto (fun δ : ℝ => ∫ z in T2, δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ))
        (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
      have hsplit : ∀ δ : ℝ, 0 < δ →
          (∫ z in T2, δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) =
          2 * Real.pi * (1 - δ / Real.sqrt (η ^ 2 + δ ^ 2)) +
          ∫ z in T2 \ Bη, δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) := by
        intro δ hδ
        have hint : IntegrableOn (fun z : Fin 2 → ℝ => δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) T2 volume := by
          refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hT2_fin) ?_ (δ / δ ^ 3) ?_
          · exact (continuous_const.div ((by fun_prop : Continuous fun z : Fin 2 → ℝ => z 0 ^ 2 + z 1 ^ 2 + δ ^ 2).rpow_const
              fun z => Or.inl (by positivity)) fun z => (Real.rpow_pos_of_pos (by positivity) _).ne').aestronglyMeasurable
          · filter_upwards with z
            rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
            have hpow : δ ^ 3 ≤ (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) := by
              have h1 : (δ ^ 2) ^ (3 / 2 : ℝ) = δ ^ 3 := by
                rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]; norm_num
              rw [← h1]
              exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]) (by norm_num)
            exact div_le_div_of_nonneg_left hδ.le (by positivity) hpow
        have hunion : T2 = Bη ∪ (T2 \ Bη) := (union_diff_cancel hB_sub).symm
        nth_rw 1 [hunion]
        rw [setIntegral_union disjoint_sdiff_self_right (hT2_meas.diff hB_meas)
          (hint.mono_set hB_sub) (hint.mono_set diff_subset)]
        congr 1
        have hd := disk_integral_coulomb δ η hδ.ne' hη
        rw [abs_of_pos hδ, div_self hδ.ne'] at hd; exact hd
      have htail : Tendsto (fun δ : ℝ => ∫ z in T2 \ Bη, δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ))
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero' (g := fun δ : ℝ => (δ / η ^ 3) * (volume (T2 \ Bη)).toReal)
            (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
        · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          refine norm_setIntegral_le_of_norm_le_const
            (lt_of_le_of_lt (measure_mono diff_subset) (lt_top_iff_ne_top.mpr hT2_fin)) fun z hz => ?_
          have hge : η ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 := not_lt.mp hz.2
          rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hpow : η ^ 3 ≤ (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) := by
            have h1 : (η ^ 2) ^ (3 / 2 : ℝ) = η ^ 3 := by
              rw [← Real.rpow_natCast η 2, ← Real.rpow_mul hη.le]; norm_num
            rw [← h1]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
          exact div_le_div_of_nonneg_left hδ.le (by positivity) hpow
        · have hc : Continuous (fun δ : ℝ => (δ / η ^ 3) * (volume (T2 \ Bη)).toReal) := by fun_prop
          simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      have hmain : Tendsto (fun δ : ℝ => 2 * Real.pi * (1 - δ / Real.sqrt (η ^ 2 + δ ^ 2)))
          (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
        have hc : ContinuousAt (fun δ : ℝ => 2 * Real.pi * (1 - δ / Real.sqrt (η ^ 2 + δ ^ 2))) 0 := by
          refine continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.div ?_ (by positivity)))
          exact ((by fun_prop : Continuous fun δ : ℝ => η ^ 2 + δ ^ 2).sqrt).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hmain.add htail).congr' (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact (hsplit δ hδ).symm)
    rw [if_pos hmem]
    have hdiff_eq : ∀ δ : ℝ, 0 < δ →
        solidAngle T (p + δ • u) - solidAngle T (p - δ • u) =
        (-2 * dotProduct u T.unitN) * ∫ z in T2, δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) := by
      intro δ hδ
      have h1 := solidAngle_eq_plane_integral T hnd p hp_plane δ hδ.ne'
      have h2 := solidAngle_eq_plane_integral T hnd p hp_plane (-δ) (neg_ne_zero.mpr hδ.ne')
      have hneg : (∫ z in T2, (-δ) / (z 0 ^ 2 + z 1 ^ 2 + (-δ) ^ 2) ^ (3 / 2 : ℝ)) =
          -(∫ z in T2, δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := by
        rw [← integral_neg]; congr 1; ext z; ring
      rw [hneg] at h2
      have h1' : solidAngle T (p + δ • T.unitN) =
          (-1) * ∫ z in T2, δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) := h1
      have h2' : solidAngle T (p + (-δ) • T.unitN) =
          (-1) * -(∫ z in T2, δ / (z 0 ^ 2 + z 1 ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) := h2
      rcases hpar with hu_eq | hu_eq
      · rw [hu_eq, show p - δ • T.unitN = p + (-δ) • T.unitN by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
          h1', h2', huN]; ring
      · rw [hu_eq, show p + δ • (-T.unitN) = p + (-δ) • T.unitN by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring,
          show p - δ • (-T.unitN) = p + δ • T.unitN by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring,
          h1', h2', neg_dotProduct, huN]; ring
    have hlim := hlim_half.const_mul (-2 * dotProduct u T.unitN)
    rw [show (-2 * dotProduct u T.unitN) * (2 * Real.pi) = -4 * Real.pi * dotProduct u T.unitN by ring] at hlim
    exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with δ hδ; exact (hdiff_eq δ hδ).symm)
  · rw [if_neg hmem]
    obtain ⟨δ, hδ, hdisj⟩ := Metric.isOpen_iff.mp T.toSet_isCompact.isClosed.isOpen_compl p hmem
    have hcont : ContinuousAt (solidAngle T) p := by
      have hlb : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → ∀ x : Space, eucNorm (x - p) ≤ δ / 2 →
          δ / 2 ≤ eucNorm (T.param s t - x) := by
        intro s t hs ht hst x hx
        have hpx : δ ≤ eucNorm (T.param s t - p) := by
          by_contra hlt; push Not at hlt
          exact hdisj (by rw [Metric.mem_ball, dist_eq_norm]; exact (pi_norm_le_eucNorm _).trans_lt hlt)
            ⟨s, t, hs, ht, hst, rfl⟩
        have := eucNorm_sub_le (T.param s t) x p; linarith
      have hjoint : ContinuousOn (fun q : Space × (ℝ × ℝ) =>
          dotProduct (coulomb (T.param q.2.1 q.2.2 - q.1)) T.normal)
          (Metric.closedBall p (δ / 4) ×ˢ {r : ℝ × ℝ | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 + r.2 ≤ 1}) := by
        intro ⟨x, s, t⟩ ⟨hx, hr⟩
        have hx' : eucNorm (x - p) ≤ δ / 2 := by
          have : ‖x - p‖ ≤ δ / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          linarith [eucNorm_le_two_pi_norm (x - p)]
        have hne : T.param s t - x ≠ 0 := eucNorm_eq_zero.not.mp (lt_of_lt_of_le (by linarith) (hlb s t hr.1 hr.2.1 hr.2.2 x hx')).ne'
        have hpar : Continuous (fun q : Space × (ℝ × ℝ) => T.param q.2.1 q.2.2 - q.1) :=
          continuous_pi fun i => by
            change Continuous (fun q : Space × (ℝ × ℝ) => T.a i + q.2.1 * T.e1 i + q.2.2 * T.e2 i - q.1 i); fun_prop
        have hcoul : ContinuousAt (fun q : Space × (ℝ × ℝ) => coulomb (T.param q.2.1 q.2.2 - q.1)) (x, s, t) :=
          ContinuousAt.comp (g := coulomb)
            (f := fun q : Space × (ℝ × ℝ) => T.param q.2.1 q.2.2 - q.1)
            (continuousOn_coulomb.continuousAt (isOpen_ne.mem_nhds hne))
            (hpar.continuousAt (x := (x, s, t)))
        have hdot : ContinuousAt (fun q : Space × (ℝ × ℝ) =>
            dotProduct (coulomb (T.param q.2.1 q.2.2 - q.1)) T.normal) (x, s, t) := by
          change ContinuousAt (fun q : Space × (ℝ × ℝ) =>
            ∑ i : Fin 3, coulomb (T.param q.2.1 q.2.2 - q.1) i * T.normal i) (x, s, t)
          simp_rw [Fin.sum_univ_three]
          exact ((((continuous_apply 0).continuousAt.comp hcoul).mul continuousAt_const).add
            (((continuous_apply 1).continuousAt.comp hcoul).mul continuousAt_const)).add
            (((continuous_apply 2).continuousAt.comp hcoul).mul continuousAt_const)
        exact hdot.continuousWithinAt
      have houter : ContinuousAt (solidAngle T) p := by
        let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
        have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) 1 := fun t =>
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        have hclamp_eq : ∀ t ∈ Icc (0 : ℝ) 1, clamp t = t := fun t ht => by
          simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
        have hclamp_c : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
        let projP : Space → Space := fun x =>
          if eucNorm (x - p) ≤ δ / 4 then x else p + (δ / 4 / eucNorm (x - p)) • (x - p)
        have hproj_mem : ∀ x : Space, projP x ∈ Metric.closedBall p (δ / 4) := by
          intro x; rw [Metric.mem_closedBall, dist_eq_norm]
          dsimp [projP]; split_ifs with h
          · exact (pi_norm_le_eucNorm _).trans h
          · have hpos : 0 < eucNorm (x - p) := by linarith
            rw [show p + (δ / 4 / eucNorm (x - p)) • (x - p) - p =
              (δ / 4 / eucNorm (x - p)) • (x - p) by abel]
            calc ‖(δ / 4 / eucNorm (x - p)) • (x - p)‖
                ≤ eucNorm ((δ / 4 / eucNorm (x - p)) • (x - p)) := pi_norm_le_eucNorm _
              _ = δ / 4 := by
                  rw [eucNorm_smul, abs_of_pos (by positivity), div_mul_cancel₀ _ hpos.ne']
        have hproj_eq : ∀ x : Space, eucNorm (x - p) ≤ δ / 4 → projP x = x := fun x hx => by
          dsimp [projP]; exact if_pos hx
        have hproj_c : Continuous projP := by
          refine continuous_if_le (continuous_iff_continuousAt.mpr continuousAt_eucNorm |>.comp (continuous_id.sub continuous_const))
            continuous_const continuousOn_id ?_ ?_
          · intro x hx
            have hx_le : δ / 4 ≤ eucNorm (x - p) := hx
            have hpos : 0 < eucNorm (x - p) := lt_of_lt_of_le (by linarith) hx_le
            have hcont_r : ContinuousAt (fun y : Space => p + (δ / 4 / eucNorm (y - p)) • (y - p)) x :=
              continuousAt_const.add ((continuousAt_const.div
                ((continuousAt_eucNorm _).comp (continuous_id.sub continuous_const).continuousAt) hpos.ne').smul
                (continuous_id.sub continuous_const).continuousAt)
            exact hcont_r.continuousWithinAt
          · intro x hx
            change eucNorm (x - p) = δ / 4 at hx
            simp [hx, div_self (show δ / 4 ≠ 0 by linarith)]
        let G : Space × ℝ × ℝ → ℝ := fun q =>
          (1 - clamp q.2.1) *
            dotProduct (coulomb (T.param (clamp q.2.1) (clamp q.2.2 * (1 - clamp q.2.1)) - projP q.1)) T.normal
        have hG_c : Continuous G := by
          let arg : Space × ℝ × ℝ → Space := fun q =>
            T.param (clamp q.2.1) (clamp q.2.2 * (1 - clamp q.2.1)) - projP q.1
          have harg_c : Continuous arg :=
            continuous_pi fun i => by
              change Continuous (fun q : Space × ℝ × ℝ =>
                T.a i + clamp q.2.1 * T.e1 i + clamp q.2.2 * (1 - clamp q.2.1) * T.e2 i - projP q.1 i)
              have hc1 : Continuous (fun q : Space × ℝ × ℝ => clamp q.2.1) :=
                hclamp_c.comp (continuous_fst.comp continuous_snd)
              have hc2 : Continuous (fun q : Space × ℝ × ℝ => clamp q.2.2) :=
                hclamp_c.comp (continuous_snd.comp continuous_snd)
              have hp1 : Continuous (fun q : Space × ℝ × ℝ => projP q.1 i) :=
                (continuous_apply i).comp (hproj_c.comp continuous_fst)
              exact (((continuous_const.add (hc1.mul continuous_const)).add
                ((hc2.mul (continuous_const.sub hc1)).mul continuous_const)).sub hp1)
          have harg_ne : ∀ q : Space × ℝ × ℝ, arg q ≠ 0 := fun q => by
            have hpm : ‖projP q.1 - p‖ ≤ δ / 4 := by
              simpa [Metric.mem_closedBall, dist_eq_norm] using hproj_mem q.1
            have hx' : eucNorm (projP q.1 - p) ≤ δ / 2 := by
              linarith [eucNorm_le_two_pi_norm (projP q.1 - p)]
            have hm1 : 0 ≤ clamp q.2.1 := (hclamp_mem q.2.1).1
            have hm2 : 0 ≤ clamp q.2.2 * (1 - clamp q.2.1) :=
              mul_nonneg (hclamp_mem q.2.2).1 (by linarith [(hclamp_mem q.2.1).2])
            have hm3 : clamp q.2.1 + clamp q.2.2 * (1 - clamp q.2.1) ≤ 1 := by
              nlinarith [(hclamp_mem q.2.1).2, (hclamp_mem q.2.2).2]
            exact eucNorm_eq_zero.not.mp
              (lt_of_lt_of_le (by linarith) (hlb _ _ hm1 hm2 hm3 (projP q.1) hx')).ne'
          have hcoul_c : Continuous (fun q : Space × ℝ × ℝ => coulomb (arg q)) :=
            continuous_iff_continuousAt.mpr fun q =>
              ContinuousAt.comp (g := coulomb) (f := arg)
                (continuousOn_coulomb.continuousAt (isOpen_ne.mem_nhds (harg_ne q)))
                (harg_c.continuousAt (x := q))
          have hdot_c : Continuous (fun q : Space × ℝ × ℝ => dotProduct (coulomb (arg q)) T.normal) := by
            change Continuous (fun q : Space × ℝ × ℝ => ∑ i : Fin 3, coulomb (arg q) i * T.normal i)
            simp_rw [Fin.sum_univ_three]
            exact ((((continuous_apply 0).comp hcoul_c).mul continuous_const).add
              (((continuous_apply 1).comp hcoul_c).mul continuous_const)).add
              (((continuous_apply 2).comp hcoul_c).mul continuous_const)
          exact (continuous_const.sub (hclamp_c.comp (continuous_fst.comp continuous_snd))).mul hdot_c
        have hinner_c : Continuous (fun q : Space × ℝ => ∫ v in (0 : ℝ)..1, G (q.1, q.2, v)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := volume) (f := fun (q : Space × ℝ) v => G (q.1, q.2, v))
            (hG_c.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))) 0 1
        have houter_c : Continuous (fun x : Space => ∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G (x, s, v)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (μ := volume) (f := fun x s => ∫ v in (0 : ℝ)..1, G (x, s, v)) hinner_c 0 1
        have heq_sa : ∀ x : Space, eucNorm (x - p) ≤ δ / 4 →
            solidAngle T x = ∫ s in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G (x, s, v) := by
          intro x hx
          unfold solidAngle
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le zero_le_one] at hs
          have hsub_eq : (∫ t in (0 : ℝ)..(1 - s), dotProduct (coulomb (T.param s t - x)) T.normal) =
              ∫ v in (0 : ℝ)..1, (1 - s) * dotProduct (coulomb (T.param s (v * (1 - s)) - x)) T.normal := by
            by_cases h1 : 1 - s = 0
            · simp [h1]
            · have hcomp := intervalIntegral.integral_comp_mul_right
                (fun t : ℝ => dotProduct (coulomb (T.param s t - x)) T.normal) h1 (a := 0) (b := 1)
              simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
              have := congrArg (fun r => (1 - s) * r) hcomp
              rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul] at this
              rw [← intervalIntegral.integral_const_mul] at this; exact this.symm
          rw [hsub_eq]
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [uIcc_of_le zero_le_one] at hv
          simp [G, hclamp_eq s hs, hclamp_eq v hv, hproj_eq x hx]
        exact houter_c.continuousAt.congr_of_eventuallyEq (by
          filter_upwards [Metric.ball_mem_nhds p (show 0 < δ / 8 by linarith)] with x hx
          exact heq_sa x (by
            have : ‖x - p‖ < δ / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
            linarith [eucNorm_le_two_pi_norm (x - p)]))
      exact houter
    have hc1 : ContinuousAt (fun t : ℝ => solidAngle T (p + t • u)) 0 :=
      ContinuousAt.comp (g := solidAngle T) (f := fun t : ℝ => p + t • u)
        (by simpa using hcont)
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hc2 : ContinuousAt (fun t : ℝ => solidAngle T (p - t • u)) 0 :=
      ContinuousAt.comp (g := solidAngle T) (f := fun t : ℝ => p - t • u)
        (by simpa using hcont)
        (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt
    have hsub_t : Tendsto (fun t : ℝ => solidAngle T (p + t • u) - solidAngle T (p - t • u))
        (𝓝[>] 0) (𝓝 (solidAngle T (p + (0 : ℝ) • u) - solidAngle T (p - (0 : ℝ) • u))) :=
      (hc1.sub hc2).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hsub_t
private lemma loc_const_eq_on {α : Type*} [PseudoMetricSpace α] (f : α → ℝ) (s : Set α)
    (hs : IsPreconnected s)
    (hloc : ∀ t ∈ s, ∃ ρ > 0, ∀ r ∈ s, dist r t < ρ → f r = f t)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  choose ρ hρ_pos hρ_eq using fun t : s => hloc t.val t.property
  let U : Set α := ⋃ (t : s) (_ : f t.val = f a), Metric.ball t.val (ρ t)
  let V : Set α := ⋃ (t : s) (_ : f t.val ≠ f a), Metric.ball t.val (ρ t)
  have hU_open : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hV_open : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hcov : s ⊆ U ∪ V := fun r hr => by
    by_cases h : f r = f a
    · exact Or.inl (mem_iUnion.mpr ⟨⟨r, hr⟩, mem_iUnion.mpr ⟨h, Metric.mem_ball_self (hρ_pos ⟨r, hr⟩)⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨r, hr⟩, mem_iUnion.mpr ⟨h, Metric.mem_ball_self (hρ_pos ⟨r, hr⟩)⟩⟩)
  have hdisj : ¬ (s ∩ (U ∩ V)).Nonempty := by
    rintro ⟨r, hr, hU, hV⟩
    obtain ⟨t₁, ht₁, hr₁⟩ := mem_iUnion₂.mp hU
    obtain ⟨t₂, ht₂, hr₂⟩ := mem_iUnion₂.mp hV
    have h1 := hρ_eq t₁ r hr (by simpa [Metric.mem_ball] using hr₁)
    have h2 := hρ_eq t₂ r hr (by simpa [Metric.mem_ball] using hr₂)
    exact ht₂ (h2.symm.trans (h1.trans ht₁))
  have hne : (s ∩ U).Nonempty :=
    ⟨a, ha, mem_iUnion.mpr ⟨⟨a, ha⟩, mem_iUnion.mpr ⟨rfl, Metric.mem_ball_self (hρ_pos ⟨a, ha⟩)⟩⟩⟩
  have hnotV : ¬ (s ∩ V).Nonempty := fun hVne => hdisj (hs U V hU_open hV_open hcov hne hVne)
  by_contra hne_ab
  exact hnotV ⟨b, hb, mem_iUnion.mpr ⟨⟨b, hb⟩, mem_iUnion.mpr ⟨Ne.symm hne_ab, Metric.mem_ball_self (hρ_pos ⟨b, hb⟩)⟩⟩⟩
open scoped Classical in
lemma windingNum_jump_eq {m : ℕ} {T : Fin m → Tri} (hc : IsClosedMesh T)
    (i₀ : Fin m) (hi₀ : (T i₀).normal ≠ 0) (p : Space)
    (hp_plane : dotProduct (p - (T i₀).a) (T i₀).unitN = 0)
    (hp_not_edge : ∀ i : Fin m, p ∉ (T i).edgeSet)
    (hcoplanar : ∀ j : Fin m, (T j).normal ≠ 0 →
      crossProduct (T i₀).unitN (T j).unitN = 0 →
      dotProduct (p - (T j).a) (T j).unitN = 0 →
      dotProduct ((T j).a - (T i₀).a) (T i₀).unitN = 0)
    (htransverse : ∀ j : Fin m, (T j).normal ≠ 0 →
      crossProduct (T i₀).unitN (T j).unitN ≠ 0 →
      dotProduct (p - (T j).a) (T j).unitN ≠ 0) :
    ∃ (jump : ℤ), jump.natAbs ≤ (Finset.univ.filter fun i : Fin m => p ∈ (T i).toSet).card ∧
      ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        p + δ • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ ∧
        p - δ • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ ∧
        windingNum T (p + δ • (T i₀).unitN) - windingNum T (p - δ • (T i₀).unitN) = (jump : ℝ) := by
  have hu := (T i₀).unitN_dot_self hi₀
  have hun : eucNorm (T i₀).unitN = 1 := by unfold eucNorm; rw [hu]; simp
  have htri_δ : ∀ i : Fin m, ∃ δi > 0, ∀ δ ∈ Ioo (0 : ℝ) δi,
      p + δ • (T i₀).unitN ∉ (T i).toSet ∧ p - δ • (T i₀).unitN ∉ (T i).toSet := by
    intro i
    by_cases hpi : p ∈ (T i).toSet
    · have hind : (T i).normal ≠ 0 := fun h0 => hp_not_edge i ((T i).toSet_subset_edgeSet_of_normal_eq_zero h0 hpi)
      have hcr : crossProduct (T i₀).unitN (T i).unitN = 0 := by
        by_contra hne; exact htransverse i hind hne ((T i).toSet_subset_unitPlane hpi)
      have hpar := (unit_cross_eq_zero_iff hu ((T i).unitN_dot_self hind)).mp hcr
      have hdot_ne : dotProduct (T i₀).unitN (T i).unitN ≠ 0 := by
        rcases hpar with h | h
        · rw [h, (T i).unitN_dot_self hind]; norm_num
        · rw [h, neg_dotProduct, (T i).unitN_dot_self hind]; norm_num
      refine ⟨1, zero_lt_one, fun δ hδ => ⟨fun hm => ?_, fun hm => ?_⟩⟩
      · have h0 : dotProduct (p + δ • (T i₀).unitN - (T i).a) (T i).unitN = 0 := (T i).toSet_subset_unitPlane hm
        rw [show p + δ • (T i₀).unitN - (T i).a = (p - (T i).a) + δ • (T i₀).unitN by abel,
          add_dotProduct, (T i).toSet_subset_unitPlane hpi, zero_add, smul_dotProduct, smul_eq_mul] at h0
        exact hdot_ne ((mul_eq_zero.mp h0).resolve_left hδ.1.ne')
      · have h0 : dotProduct (p - δ • (T i₀).unitN - (T i).a) (T i).unitN = 0 := (T i).toSet_subset_unitPlane hm
        rw [show p - δ • (T i₀).unitN - (T i).a = (p - (T i).a) - δ • (T i₀).unitN by abel,
          sub_dotProduct, (T i).toSet_subset_unitPlane hpi, zero_sub, smul_dotProduct, smul_eq_mul,
          neg_eq_zero] at h0
        exact hdot_ne ((mul_eq_zero.mp h0).resolve_left hδ.1.ne')
    · obtain ⟨δi, hδi, hdisj⟩ := Metric.isOpen_iff.mp (T i).toSet_isCompact.isClosed.isOpen_compl p hpi
      refine ⟨δi, hδi, fun δ hδ => ⟨fun hm => hdisj ?_ hm, fun hm => hdisj ?_ hm⟩⟩
      · rw [Metric.mem_ball, dist_eq_norm, show p + δ • (T i₀).unitN - p = δ • (T i₀).unitN by abel]
        calc ‖δ • (T i₀).unitN‖ ≤ eucNorm (δ • (T i₀).unitN) := pi_norm_le_eucNorm _
          _ = δ := by rw [eucNorm_smul, abs_of_pos hδ.1, hun, mul_one]
          _ < δi := hδ.2
      · rw [Metric.mem_ball, dist_eq_norm, show p - δ • (T i₀).unitN - p = (-δ) • (T i₀).unitN by ext j; simp]
        calc ‖(-δ) • (T i₀).unitN‖ ≤ eucNorm ((-δ) • (T i₀).unitN) := pi_norm_le_eucNorm _
          _ = δ := by rw [eucNorm_smul, abs_neg, abs_of_pos hδ.1, hun, mul_one]
          _ < δi := hδ.2
  choose δt hδt_pos hδt using htri_δ
  let δ₀ : ℝ := if hm : 0 < m then Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ δt else 1
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]; split_ifs with hm
    · exact (Finset.lt_inf'_iff _).mpr fun i _ => hδt_pos i
    · norm_num
  have hδ₀_le : ∀ i : Fin m, δ₀ ≤ δt i := fun i => by
    dsimp [δ₀]; rw [dif_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  have hU_mem : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      p + δ • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ ∧
      p - δ • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := fun δ hδ =>
    ⟨fun hm => let ⟨i, hi⟩ := mem_iUnion.mp hm; (hδt i δ ⟨hδ.1, hδ.2.trans_le (hδ₀_le i)⟩).1 hi,
     fun hm => let ⟨i, hi⟩ := mem_iUnion.mp hm; (hδt i δ ⟨hδ.1, hδ.2.trans_le (hδ₀_le i)⟩).2 hi⟩
  let sgnInt (i : Fin m) : ℤ :=
    if h : (T i).normal ≠ 0 ∧ p ∈ (T i).toSet then
      if dotProduct (T i₀).unitN (T i).unitN = 1 then -1 else 1
    else 0
  let jump : ℤ := ∑ i : Fin m, sgnInt i
  have hjump_bd : jump.natAbs ≤ (Finset.univ.filter fun i : Fin m => p ∈ (T i).toSet).card := by
    have h1 : (jump.natAbs : ℤ) ≤ ∑ i : Fin m, ((sgnInt i).natAbs : ℤ) := by
      have h := Finset.abs_sum_le_sum_abs (f := sgnInt) Finset.univ
      change |jump| ≤ _ at h
      simp_rw [Int.abs_eq_natAbs] at h; exact h
    have h2 : ∑ i : Fin m, (sgnInt i).natAbs ≤ (Finset.univ.filter fun i : Fin m => p ∈ (T i).toSet).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [sgnInt]
      by_cases h : (T i).normal ≠ 0 ∧ p ∈ (T i).toSet
      · simp only [if_pos h, if_pos h.2]; split_ifs <;> decide
      · rw [if_neg h, Int.natAbs_zero]; exact Nat.zero_le _
    exact (by exact_mod_cast h1 : jump.natAbs ≤ ∑ i : Fin m, (sgnInt i).natAbs).trans h2
  have hlim_sum : Tendsto (fun δ : ℝ => windingNum T (p + δ • (T i₀).unitN) - windingNum T (p - δ • (T i₀).unitN))
      (𝓝[>] 0) (𝓝 (jump : ℝ)) := by
    have hrew : ∀ δ : ℝ, windingNum T (p + δ • (T i₀).unitN) - windingNum T (p - δ • (T i₀).unitN) =
        (4 * Real.pi)⁻¹ * ∑ i : Fin m, (solidAngle (T i) (p + δ • (T i₀).unitN) - solidAngle (T i) (p - δ • (T i₀).unitN)) := by
      intro δ; unfold windingNum; rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hrew]
    have hterm : ∀ i : Fin m,
        Tendsto (fun δ : ℝ => solidAngle (T i) (p + δ • (T i₀).unitN) - solidAngle (T i) (p - δ • (T i₀).unitN))
          (𝓝[>] 0) (𝓝 (4 * Real.pi * (sgnInt i : ℝ))) := by
      intro i
      have ht := solidAngle_jump_tendsto (T i) p (T i₀).unitN hu (hp_not_edge i) (htransverse i)
      have heq_lim : (if p ∈ (T i).toSet then -4 * Real.pi * dotProduct (T i₀).unitN (T i).unitN else 0) =
          4 * Real.pi * (sgnInt i : ℝ) := by
        dsimp [sgnInt]
        by_cases hpi : p ∈ (T i).toSet
        · have hnd : (T i).normal ≠ 0 := fun h0 => hp_not_edge i ((T i).toSet_subset_edgeSet_of_normal_eq_zero h0 hpi)
          have hcr : crossProduct (T i₀).unitN (T i).unitN = 0 := by
            by_contra hne; exact htransverse i hnd hne ((T i).toSet_subset_unitPlane hpi)
          have hpar := (unit_cross_eq_zero_iff hu ((T i).unitN_dot_self hnd)).mp hcr
          simp only [if_pos hpi, if_pos (And.intro hnd hpi)]
          rcases hpar with h | h
          · rw [h, (T i).unitN_dot_self hnd, if_pos rfl]; norm_num
          · rw [h, neg_dotProduct, (T i).unitN_dot_self hnd, if_neg (by norm_num)]; norm_num
        · simp [hpi]
      rwa [heq_lim] at ht
    have hsum := tendsto_finset_sum Finset.univ fun i _ => hterm i
    have hmul := hsum.const_mul (4 * Real.pi)⁻¹
    rw [show (4 * Real.pi)⁻¹ * ∑ i : Fin m, 4 * Real.pi * (sgnInt i : ℝ) = (jump : ℝ) by
      rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      simp [jump]] at hmul
    exact hmul
  have hconst_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      windingNum T (p + (sgn * δ) • (T i₀).unitN) = windingNum T (p + (sgn * (δ₀ / 2)) • (T i₀).unitN) := by
    intro sgn hsgn δ hδ
    refine loc_const_eq_on (fun t => windingNum T (p + (sgn * t) • (T i₀).unitN))
      (Ioo (0 : ℝ) δ₀) isPreconnected_Ioo (fun t ht => ?_) hδ ⟨by linarith, by linarith⟩
    have htU : p + (sgn * t) • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := by
      rcases hsgn with rfl | rfl
      · simpa using (hU_mem t ht).1
      · simpa [sub_eq_add_neg] using (hU_mem t ht).2
    obtain ⟨ρ, hρ, hloc⟩ := windingNum_locally_constant hc _ htU
    refine ⟨ρ, hρ, fun s _ hs => hloc _ ?_⟩
    have hd : (p + (sgn * s) • (T i₀).unitN) - (p + (sgn * t) • (T i₀).unitN) =
        (sgn * (s - t)) • (T i₀).unitN := by ext j; simp; ring
    rw [hd, eucNorm_smul, hun, mul_one, abs_mul]
    rw [Real.dist_eq] at hs
    rcases hsgn with rfl | rfl <;> simpa using hs
  have hdiff_const : ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      windingNum T (p + δ • (T i₀).unitN) - windingNum T (p - δ • (T i₀).unitN) =
      windingNum T (p + (δ₀ / 2) • (T i₀).unitN) - windingNum T (p - (δ₀ / 2) • (T i₀).unitN) := by
    intro δ hδ
    have h1 := hconst_side 1 (Or.inl rfl) δ hδ
    have h2 := hconst_side (-1) (Or.inr rfl) δ hδ
    simp only [one_mul] at h1
    simp only [neg_one_mul, neg_smul, ← sub_eq_add_neg] at h2
    rw [h1, h2]
  have heq_jump : windingNum T (p + (δ₀ / 2) • (T i₀).unitN) - windingNum T (p - (δ₀ / 2) • (T i₀).unitN) = (jump : ℝ) := by
    have ht_const : Tendsto (fun _ : ℝ => windingNum T (p + (δ₀ / 2) • (T i₀).unitN) -
        windingNum T (p - (δ₀ / 2) • (T i₀).unitN)) (𝓝[>] 0) (𝓝 (jump : ℝ)) :=
      hlim_sum.congr' (by filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ; exact hdiff_const δ hδ)
    exact tendsto_nhds_unique tendsto_const_nhds ht_const
  refine ⟨jump, hjump_bd, δ₀, hδ₀_pos, fun δ hδ => ⟨(hU_mem δ hδ).1, (hU_mem δ hδ).2, ?_⟩⟩
  rw [hdiff_const δ hδ, heq_jump]
private lemma windingNum_const_on_segment {m : ℕ} {T : Fin m → Tri} (hc : IsClosedMesh T)
    (q₀ q₁ : Space)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • q₀ + t • q₁ ∈ (⋃ i : Fin m, (T i).toSet)ᶜ) :
    windingNum T q₀ = windingNum T q₁ := by
  have h := loc_const_eq_on (α := ℝ) (fun t => windingNum T ((1 - t) • q₀ + t • q₁))
    (Icc (0 : ℝ) 1) isPreconnected_Icc (fun t ht => by
      obtain ⟨η, hη, hloc⟩ := windingNum_locally_constant hc _ (hU t ht)
      have hq_pos : 0 < eucNorm (q₁ - q₀) + 1 := add_pos_of_nonneg_of_pos (eucNorm_nonneg _) one_pos
      refine ⟨η / (eucNorm (q₁ - q₀) + 1), div_pos hη hq_pos, fun s _ hs => hloc _ ?_⟩
      have hdiff_s : ((1 - s) • q₀ + s • q₁) - ((1 - t) • q₀ + t • q₁) = (s - t) • (q₁ - q₀) := by
        ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hdiff_s, eucNorm_smul]
      rw [Real.dist_eq] at hs
      calc |s - t| * eucNorm (q₁ - q₀) ≤ |s - t| * (eucNorm (q₁ - q₀) + 1) := by nlinarith [abs_nonneg (s - t)]
        _ < η / (eucNorm (q₁ - q₀) + 1) * (eucNorm (q₁ - q₀) + 1) := by nlinarith [eucNorm_nonneg (q₁ - q₀)]
        _ = η := div_mul_cancel₀ _ hq_pos.ne')
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa using h
set_option maxHeartbeats 800000 in
lemma windingNum_int_and_bound {m : ℕ} {T : Fin m → Tri} (hc : IsClosedMesh T)
    (x : Space) (hx : x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ) :
    ∃ z : ℤ, windingNum T x = (z : ℝ) ∧ z.natAbs ≤ m := by
  classical
  let Rbound : ℝ := 1 + ∑ i : Fin m, (eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c)
  have hRbound_nn : 0 ≤ Rbound := by
    have : 0 ≤ ∑ i : Fin m, (eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c) :=
      Finset.sum_nonneg fun i _ => by linarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
    linarith
  have hS_le : ∀ p ∈ ⋃ i : Fin m, (T i).toSet, eucNorm p ≤ Rbound := by
    intro p hp
    obtain ⟨i, s, t, hs, ht, hst, rfl⟩ := mem_iUnion.mp hp
    have h1 : (T i).a + s • (T i).e1 + t • (T i).e2 =
        (1 - s - t) • (T i).a + s • (T i).b + t • (T i).c := by ext j; simp [Tri.e1, Tri.e2]; ring
    rw [h1]
    have hle_i : eucNorm ((1 - s - t) • (T i).a + s • (T i).b + t • (T i).c) ≤
        eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c := by
      calc _ ≤ eucNorm ((1 - s - t) • (T i).a + s • (T i).b) + eucNorm (t • (T i).c) := eucNorm_add_le _ _
        _ ≤ eucNorm ((1 - s - t) • (T i).a) + eucNorm (s • (T i).b) + eucNorm (t • (T i).c) := by
            linarith [eucNorm_add_le ((1 - s - t) • (T i).a) (s • (T i).b)]
        _ = (1 - s - t) * eucNorm (T i).a + s * eucNorm (T i).b + t * eucNorm (T i).c := by
            simp [eucNorm_smul, abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ 1 - s - t)]
        _ ≤ eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c := by
            nlinarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
    have := Finset.single_le_sum (f := fun j : Fin m => eucNorm (T j).a + eucNorm (T j).b + eucNorm (T j).c)
      (fun j _ => by linarith [eucNorm_nonneg (T j).a, eucNorm_nonneg (T j).b, eucNorm_nonneg (T j).c])
      (Finset.mem_univ i)
    linarith
  let edgeSegs : Finset (Space × Space) :=
    Finset.univ.biUnion fun i : Fin m =>
      {((T i).a, (T i).b), ((T i).b, (T i).c), ((T i).c, (T i).a)}
  let interSeg (pq : Fin m × Fin m) : Finset (Space × Space) :=
    if h : (T pq.1).normal ≠ 0 ∧ (T pq.2).normal ≠ 0 ∧
        crossProduct (T pq.1).unitN (T pq.2).unitN ≠ 0 then
      let ex := plane_inter_subset_seg ((T pq.1).unitN_dot_self h.1)
        ((T pq.2).unitN_dot_self h.2.1) h.2.2 hRbound_nn (a₁ := (T pq.1).a) (a₂ := (T pq.2).a)
      {(Classical.choose ex, Classical.choose (Classical.choose_spec ex))}
    else ∅
  let segs : Finset (Space × Space) :=
    edgeSegs ∪ (Finset.univ : Finset (Fin m × Fin m)).biUnion interSeg
  have hex_normal_seg : ∀ sg : Space × Space, ∃ u : Space, dotProduct u u = 1 ∧
      dotProduct (sg.1 - x) u = 0 ∧ dotProduct (sg.2 - x) u = 0 := by
    intro ⟨p, q⟩
    by_cases hcr : crossProduct (p - x) (q - x) = 0
    · by_cases hp0 : p - x = 0
      · by_cases hq0 : q - x = 0
        · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
            by rw [hp0, zero_dotProduct], by rw [hq0, zero_dotProduct]⟩
        · let wn : Space := (eucNorm (q - x))⁻¹ • (q - x)
          have hwn : dotProduct wn wn = 1 := by
            simp only [wn, dotProduct_smul, smul_dotProduct, smul_eq_mul]
            rw [← eucNorm_sq (q - x)]; field_simp [(eucNorm_pos hq0).ne']
          refine ⟨(orthoFrame wn hwn).1, (orthoFrame_props hwn).1, by rw [hp0, zero_dotProduct], ?_⟩
          rw [show q - x = eucNorm (q - x) • wn by simp [wn, smul_smul, (eucNorm_pos hq0).ne'],
            smul_dotProduct, smul_eq_mul, (orthoFrame_props hwn).2.2.2.1, mul_zero]
      · let wn : Space := (eucNorm (p - x))⁻¹ • (p - x)
        have hwn : dotProduct wn wn = 1 := by
          simp only [wn, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          rw [← eucNorm_sq (p - x)]; field_simp [(eucNorm_pos hp0).ne']
        refine ⟨(orthoFrame wn hwn).1, (orthoFrame_props hwn).1, ?_, ?_⟩
        · rw [show p - x = eucNorm (p - x) • wn by simp [wn, smul_smul, (eucNorm_pos hp0).ne'],
            smul_dotProduct, smul_eq_mul, (orthoFrame_props hwn).2.2.2.1, mul_zero]
        · set a := p - x
          set b := q - x
          have hpos : 0 < dotProduct a a := by
            rw [← eucNorm_sq a]; exact pow_pos (eucNorm_pos hp0) 2
          have hlag := lagrange_identity a b
          rw [hcr] at hlag
          have h0 : dotProduct (0 : Space) 0 = 0 := by simp [dotProduct]
          rw [h0] at hlag
          have hsq_eq : dotProduct a a * dotProduct b b = dotProduct a b ^ 2 := by linarith [hlag]
          set α := dotProduct a b / dotProduct a a
          have hqeq : b = α • a := by
            have hd0 : dotProduct (b - α • a) (b - α • a) = 0 := by
              have hba : dotProduct b a = dotProduct a b := dotProduct_comm b a
              simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
                smul_eq_mul, hba]
              dsimp only [α]; field_simp [hpos.ne']; linarith [hsq_eq]
            exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hd0)
          have ha_wn : a = eucNorm a • wn := by
            show p - x = eucNorm (p - x) • ((eucNorm (p - x))⁻¹ • (p - x))
            rw [smul_smul, mul_inv_cancel₀ (eucNorm_pos hp0).ne', one_smul]
          rw [hqeq, smul_dotProduct, smul_eq_mul, ha_wn, smul_dotProduct, smul_eq_mul,
            (orthoFrame_props hwn).2.2.2.1, mul_zero, mul_zero]
    · let wn : Space := (eucNorm (crossProduct (p - x) (q - x)))⁻¹ • crossProduct (p - x) (q - x)
      have hwn : dotProduct wn wn = 1 := by
        dsimp only [wn]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← eucNorm_sq (crossProduct (p - x) (q - x))]
        field_simp [(eucNorm_pos hcr).ne']
        exact div_self (eucNorm_pos hcr).ne'
      refine ⟨wn, hwn, ?_, ?_⟩
      · dsimp only [wn]; rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (p - x) _, cross_dot_left, mul_zero]
      · dsimp only [wn]; rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (q - x) _, cross_dot_right, mul_zero]
  let badNormals : Finset Space :=
    (Finset.univ.filter fun i : Fin m => (T i).normal ≠ 0).image (fun i => (T i).unitN) ∪
    segs.image (fun sg => Classical.choose (hex_normal_seg sg))
  let badCone : Set Space := ⋃ u ∈ badNormals, {v : Space | dotProduct (v - 0) u = 0}
  have hbad_null : volume badCone = 0 := by
    refine (measure_biUnion_null_iff badNormals.countable_toSet).mpr fun u hu => ?_
    have hu1 : dotProduct u u = 1 := by
      rcases Finset.mem_union.mp hu with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        exact (T i).unitN_dot_self (Finset.mem_filter.mp hi).2
      · obtain ⟨sg, _, rfl⟩ := Finset.mem_image.mp h2
        exact (Classical.choose_spec (hex_normal_seg sg)).1
    exact volume_plane_eq_zero (a := 0) hu1
  have hball_pos : 0 < volume (eucBall 1) := by
    rw [volume_eucBall zero_lt_one]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hex_v : ∃ v ∈ eucBall 1, v ∉ badCone := by
    by_contra hall; push Not at hall
    exact hball_pos.ne' (measure_mono_null hall hbad_null)
  obtain ⟨v, _, hv_good⟩ := hex_v
  have hv_trans : ∀ i : Fin m, (T i).normal ≠ 0 → dotProduct v (T i).unitN ≠ 0 := fun i hi h0 =>
    hv_good (mem_biUnion (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩))
      (by simpa using h0))
  have hv_miss_seg : ∀ sg ∈ segs, ∀ t : ℝ, 0 < t → x + t • v ∉ seg sg.1 sg.2 := by
    intro sg hsg t ht ⟨s, _, hs⟩
    let u := Classical.choose (hex_normal_seg sg)
    have ⟨_, h1, h2⟩ := Classical.choose_spec (hex_normal_seg sg)
    have htv : dotProduct (t • v) u = 0 := by
      have heq : t • v = (1 - s) • (sg.1 - x) + s • (sg.2 - x) := by
        ext j; have hj := congrFun hs j; simp at hj ⊢; linarith
      rw [heq, add_dotProduct, smul_dotProduct, smul_dotProduct, h1, h2]; simp
    rw [smul_dotProduct, smul_eq_mul] at htv
    exact hv_good (mem_biUnion (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨sg, hsg, rfl⟩))
      (show dotProduct (v - 0) u = 0 by rw [sub_zero]; exact (mul_eq_zero.mp htv).resolve_left ht.ne'))
  have hv_miss_edge : ∀ t : ℝ, 0 < t → ∀ i : Fin m, x + t • v ∉ (T i).edgeSet := fun t ht i he => by
    rcases he with (h | h) | h
    · exact hv_miss_seg ((T i).a, (T i).b) (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩)) t ht h
    · exact hv_miss_seg ((T i).b, (T i).c) (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩)) t ht h
    · exact hv_miss_seg ((T i).c, (T i).a) (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp⟩)) t ht h
  have hv_miss_inter : ∀ t : ℝ, 0 < t → ∀ i j : Fin m, (T i).normal ≠ 0 → (T j).normal ≠ 0 →
      crossProduct (T i).unitN (T j).unitN ≠ 0 →
      dotProduct (x + t • v - (T i).a) (T i).unitN = 0 →
      dotProduct (x + t • v - (T j).a) (T j).unitN = 0 →
      eucNorm (x + t • v) ≤ Rbound → False := by
    intro t ht i j hi hj hnp h1 h2 hle
    have hcond : (T i).normal ≠ 0 ∧ (T j).normal ≠ 0 ∧ crossProduct (T i).unitN (T j).unitN ≠ 0 := ⟨hi, hj, hnp⟩
    have ex := plane_inter_subset_seg ((T i).unitN_dot_self hi) ((T j).unitN_dot_self hj) hnp hRbound_nn
      (a₁ := (T i).a) (a₂ := (T j).a)
    have hmem_seg := Classical.choose_spec (Classical.choose_spec ex) ⟨h1, h2, hle⟩
    have hsg_mem : (Classical.choose ex, Classical.choose (Classical.choose_spec ex)) ∈ segs :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, by
        rw [show interSeg (i, j) = _ from dif_pos hcond]; exact Finset.mem_singleton_self _⟩)
    exact hv_miss_seg _ hsg_mem t ht hmem_seg
  by_cases hnd_ex : ∃ i : Fin m, (T i).normal ≠ 0
  · have hv_ne : v ≠ 0 := by
      intro h0; subst h0; obtain ⟨i, hi⟩ := hnd_ex; exact hv_trans i hi (by simp [dotProduct])
    let hitTime (i : Fin m) : ℝ := -(dotProduct (x - (T i).a) (T i).unitN) / dotProduct v (T i).unitN
    let hits : Finset ℝ :=
      (Finset.univ.filter fun i : Fin m => (T i).normal ≠ 0 ∧ 0 < hitTime i ∧ x + hitTime i • v ∈ (T i).toSet).image hitTime
    have hhit_iff : ∀ t : ℝ, 0 < t → (x + t • v ∈ ⋃ i : Fin m, (T i).toSet ↔ t ∈ hits) := by
      intro t ht; constructor
      · intro hm
        obtain ⟨i, hi⟩ := mem_iUnion.mp hm
        have hnd : (T i).normal ≠ 0 := fun h0 => hv_miss_edge t ht i ((T i).toSet_subset_edgeSet_of_normal_eq_zero h0 hi)
        have h0 : dotProduct (x + t • v - (T i).a) (T i).unitN = 0 := (T i).toSet_subset_unitPlane hi
        rw [show x + t • v - (T i).a = (x - (T i).a) + t • v by abel,
          add_dotProduct, smul_dotProduct, smul_eq_mul] at h0
        have ht_eq : t = hitTime i := by
          dsimp [hitTime]; field_simp [hv_trans i hnd]; linarith
        rw [ht_eq] at ht hi ⊢
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd, ht, hi⟩, rfl⟩
      · intro hm
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
        exact mem_iUnion.mpr ⟨i, (Finset.mem_filter.mp hi).2.2.2⟩
    let ts : List ℝ := hits.sort (· ≤ ·)
    have hconst_ray : ∀ a b : ℝ, 0 ≤ a → a < b → (∀ t ∈ Ioo a b, t ∉ hits) →
        ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, windingNum T (x + t₁ • v) = windingNum T (x + t₂ • v) := by
      intro a b ha _ hdisj t₁ ht₁ t₂ ht₂
      refine loc_const_eq_on (fun t => windingNum T (x + t • v)) (Ioo a b) isPreconnected_Ioo
        (fun t ht => ?_) ht₁ ht₂
      have htU : x + t • v ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := fun hm =>
        hdisj t ht ((hhit_iff t (lt_of_le_of_lt ha ht.1)).mp hm)
      obtain ⟨ρ, hρ, hloc⟩ := windingNum_locally_constant hc _ htU
      have hv1_pos : 0 < eucNorm v + 1 := add_pos_of_nonneg_of_pos (eucNorm_nonneg v) one_pos
      refine ⟨ρ / (eucNorm v + 1), div_pos hρ hv1_pos, fun s _ hs => hloc _ ?_⟩
      rw [show (x + s • v) - (x + t • v) = (s - t) • v by ext j; simp; ring, eucNorm_smul]
      rw [Real.dist_eq] at hs
      calc |s - t| * eucNorm v ≤ |s - t| * (eucNorm v + 1) := by nlinarith [abs_nonneg (s - t)]
        _ < ρ / (eucNorm v + 1) * (eucNorm v + 1) := by nlinarith [eucNorm_nonneg v]
        _ = ρ := div_mul_cancel₀ _ hv1_pos.ne'
    have hconst_start : ∀ b : ℝ, 0 < b → (∀ t ∈ Ioo (0 : ℝ) b, t ∉ hits) →
        ∀ t₁ ∈ Ioo (0 : ℝ) b, windingNum T x = windingNum T (x + t₁ • v) := by
      intro b _ hdisj t₁ ht₁
      have h := loc_const_eq_on (fun t => windingNum T (x + t • v)) (Ico (0 : ℝ) b) isPreconnected_Ico
        (fun t ht => by
          have htU : x + t • v ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := by
            rcases eq_or_lt_of_le ht.1 with h0 | hpos
            · simpa [← h0] using hx
            · intro hm; exact hdisj t ⟨hpos, ht.2⟩ ((hhit_iff t hpos).mp hm)
          obtain ⟨ρ, hρ, hloc⟩ := windingNum_locally_constant hc _ htU
          have hv1_pos : 0 < eucNorm v + 1 := add_pos_of_nonneg_of_pos (eucNorm_nonneg v) one_pos
          refine ⟨ρ / (eucNorm v + 1), div_pos hρ hv1_pos, fun s _ hs => hloc _ ?_⟩
          rw [show (x + s • v) - (x + t • v) = (s - t) • v by ext j; simp; ring, eucNorm_smul]
          rw [Real.dist_eq] at hs
          calc |s - t| * eucNorm v ≤ |s - t| * (eucNorm v + 1) := by nlinarith [abs_nonneg (s - t)]
            _ < ρ / (eucNorm v + 1) * (eucNorm v + 1) := by nlinarith [eucNorm_nonneg v]
            _ = ρ := div_mul_cancel₀ _ hv1_pos.ne')
        ⟨le_rfl, ht₁.1.trans ht₁.2⟩ ⟨ht₁.1.le, ht₁.2⟩
      simpa using h
    have hhit_jump : ∀ t ∈ hits, ∃ δ₀ > 0, ∃ jmp : ℤ,
        jmp.natAbs ≤ (Finset.univ.filter fun i : Fin m => x + t • v ∈ (T i).toSet).card ∧
        ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          windingNum T (x + (t + δ) • v) - windingNum T (x + (t - δ) • v) = (jmp : ℝ) := by
      intro t ht
      obtain ⟨i₀, hi₀_mem, rfl⟩ := Finset.mem_image.mp ht
      have ⟨hi₀_nd, ht_pos, hp_mem⟩ := (Finset.mem_filter.mp hi₀_mem).2
      set p := x + hitTime i₀ • v
      have hpS : p ∈ ⋃ i : Fin m, (T i).toSet := mem_iUnion.mpr ⟨i₀, hp_mem⟩
      obtain ⟨jmp₀, hjmp_bd, δ₁, hδ₁, hjp⟩ := windingNum_jump_eq hc i₀ hi₀_nd p
        ((T i₀).toSet_subset_unitPlane hp_mem)
        (hv_miss_edge (hitTime i₀) ht_pos)
        (fun j hj hcr hjp' => by
          have hpar := (unit_cross_eq_zero_iff ((T i₀).unitN_dot_self hi₀_nd) ((T j).unitN_dot_self hj)).mp hcr
          have hsub : (T j).a - (T i₀).a = (p - (T i₀).a) - (p - (T j).a) := by abel
          rw [hsub, sub_dotProduct, (T i₀).toSet_subset_unitPlane hp_mem, zero_sub]
          rcases hpar with h | h
          · rw [h, hjp', neg_zero]
          · rw [h, dotProduct_neg, hjp', neg_zero, neg_zero])
        (fun j hj hcr hjp' => hv_miss_inter (hitTime i₀) ht_pos i₀ j hi₀_nd hj hcr
          ((T i₀).toSet_subset_unitPlane hp_mem) hjp' (hS_le p hpS))
      have hvdot : dotProduct v (T i₀).unitN ≠ 0 := hv_trans i₀ hi₀_nd
      let u := (T i₀).unitN
      have hu := (T i₀).unitN_dot_self hi₀_nd
      have htri_r : ∀ i : Fin m, ∃ r > 0, ∀ q : Space, eucNorm (q - p) < r →
          (p ∉ (T i).toSet → q ∉ (T i).toSet) ∧
          (p ∈ (T i).toSet → (q ∈ (T i).toSet ↔ dotProduct (q - p) u = 0)) := by
        intro i
        by_cases hpi : p ∈ (T i).toSet
        · have hind : (T i).normal ≠ 0 := fun h0 => hv_miss_edge (hitTime i₀) ht_pos i ((T i).toSet_subset_edgeSet_of_normal_eq_zero h0 hpi)
          have hcr : crossProduct u (T i).unitN = 0 := by
            by_contra hne; exact hv_miss_inter (hitTime i₀) ht_pos i₀ i hi₀_nd hind hne
              ((T i₀).toSet_subset_unitPlane hp_mem) ((T i).toSet_subset_unitPlane hpi) (hS_le p hpS)
          have hpar := (unit_cross_eq_zero_iff hu ((T i).unitN_dot_self hind)).mp hcr
          obtain ⟨ri, hri, hsub⟩ := (T i).exists_ball_subset_toSet_of_not_edge hind hpi (hv_miss_edge (hitTime i₀) ht_pos i)
          refine ⟨ri, hri, fun q hqd => ⟨fun h => absurd hpi h, fun _ => ⟨fun hqi => ?_, fun hqu => hsub q ?_ hqd⟩⟩⟩
          · have h0 := (T i).toSet_subset_unitPlane hqi
            have hsub' : q - p = (q - (T i).a) - (p - (T i).a) := by abel
            have hp0_u : dotProduct (p - (T i).a) u = 0 := by
              have h0p := (T i).toSet_subset_unitPlane hpi
              rcases hpar with h | h
              · have h1 : (T i).unitN = u := h.symm
                exact h1 ▸ h0p
              · have h1 : -(T i).unitN = u := h.symm
                rw [← h1, dotProduct_neg, h0p, neg_zero]
            rw [hsub', sub_dotProduct, hp0_u, sub_zero]
            rcases hpar with h | h
            · have h1 : (T i).unitN = u := h.symm
              exact h1 ▸ h0
            · have h1 : -(T i).unitN = u := h.symm
              rw [← h1, dotProduct_neg, h0, neg_zero]
          · have hsub' : q - (T i).a = (q - p) + (p - (T i).a) := by abel
            rw [hsub', add_dotProduct, (T i).toSet_subset_unitPlane hpi, add_zero]
            rcases hpar with h | h
            · rw [← h, hqu]
            · have hi' : (T i).unitN = -u := by
                have := congrArg Neg.neg h; simp only [neg_neg] at this; exact this.symm
              rw [hi', dotProduct_neg, hqu, neg_zero]
        · obtain ⟨ri, hri, hdisj⟩ := Metric.isOpen_iff.mp (T i).toSet_isCompact.isClosed.isOpen_compl p hpi
          exact ⟨ri, hri, fun q hqd => ⟨fun _ => hdisj (by rw [Metric.mem_ball, dist_eq_norm]; exact (pi_norm_le_eucNorm _).trans_lt hqd),
            fun h => absurd h hpi⟩⟩
      choose rr hrr_pos hrr using htri_r
      let ρ : ℝ := min δ₁ (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ rr)
      have hρ_pos : 0 < ρ := lt_min hδ₁ ((Finset.lt_inf'_iff _).mpr fun i _ => hrr_pos i)
      let δ₀ : ℝ := ρ / (2 * (eucNorm v + 1))
      have hv1_pos : 0 < eucNorm v + 1 := add_pos_of_nonneg_of_pos (eucNorm_nonneg v) one_pos
      have hδ₀_pos : 0 < δ₀ := div_pos hρ_pos (by linarith)
      have hseg_eq : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          windingNum T (p + (sgn * δ) • v) = windingNum T (p + (δ * (if 0 < sgn * dotProduct v u then 1 else -1)) • u) := by
        intro sgn hsgn δ hδ
        set s0 : ℝ := if 0 < sgn * dotProduct v u then 1 else -1
        let q₀ := p + (sgn * δ) • v
        let q₁ := p + (δ * s0) • u
        have hside0 : 0 < sgn * dotProduct v u * s0 := by
          dsimp [s0]; split_ifs with h
          · linarith
          · have hne : sgn * dotProduct v u ≠ 0 := mul_ne_zero (by rcases hsgn with rfl | rfl <;> norm_num) hvdot
            have hlt : sgn * dotProduct v u < 0 := lt_of_le_of_ne (not_lt.mp h) hne
            linarith
        have hseg_const : windingNum T q₀ = windingNum T q₁ := by
          have hseg_U : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • q₀ + t • q₁ ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := by
            intro t ht hm
            obtain ⟨i, hqi⟩ := mem_iUnion.mp hm
            have hq0d : eucNorm (q₀ - p) < ρ := by
              rw [show q₀ - p = (sgn * δ) • v by dsimp [q₀]; abel, eucNorm_smul, abs_mul,
                show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos hδ.1]
              calc δ * eucNorm v < δ₀ * (eucNorm v + 1) := by nlinarith [hδ.2, eucNorm_nonneg v]
                _ = ρ / 2 := by dsimp [δ₀]; field_simp [hv1_pos.ne']
                _ < ρ := by linarith
            have hq1d : eucNorm (q₁ - p) < ρ := by
              rw [show q₁ - p = (δ * s0) • u by dsimp [q₁]; abel, eucNorm_smul,
                show eucNorm u = 1 by unfold eucNorm; rw [hu]; simp, mul_one, abs_mul, abs_of_pos hδ.1,
                show |s0| = 1 by dsimp [s0]; split_ifs <;> norm_num, mul_one]
              calc δ < δ₀ := hδ.2
                _ ≤ ρ / 2 := by
                    dsimp [δ₀]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]
                    nlinarith [eucNorm_nonneg v, hρ_pos]
                _ < ρ := by linarith
            have hdist_q : eucNorm (((1 - t) • q₀ + t • q₁) - p) < rr i := by
              have heq_t : ((1 - t) • q₀ + t • q₁) - p =
                  (1 - t) • (q₀ - p) + t • (q₁ - p) := by ext j; simp; ring
              rw [heq_t]
              calc _ ≤ eucNorm ((1 - t) • (q₀ - p)) + eucNorm (t • (q₁ - p)) := eucNorm_add_le _ _
                _ = (1 - t) * eucNorm (q₀ - p) + t * eucNorm (q₁ - p) := by
                    simp [eucNorm_smul, abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
                _ < (1 - t) * ρ + t * ρ := by
                    by_cases ht0 : t = 0
                    · subst ht0; linarith
                    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
                      nlinarith [ht.2]
                _ = ρ := by ring
                _ ≤ rr i := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
            by_cases hpi : p ∈ (T i).toSet
            · have hqu := ((hrr i _ hdist_q).2 hpi).mp hqi
              have hval : dotProduct (((1 - t) • q₀ + t • q₁) - p) u =
                  (1 - t) * (sgn * δ * dotProduct v u) + t * (δ * s0) := by
                have heq_t : ((1 - t) • q₀ + t • q₁) - p =
                    ((1 - t) * (sgn * δ)) • v + (t * (δ * s0)) • u := by
                  ext j; simp [q₀, q₁]; ring
                rw [heq_t, add_dotProduct, smul_dotProduct, smul_dotProduct, hu, smul_eq_mul, smul_eq_mul, mul_one]; ring
              rw [hval] at hqu
              have hs_pos : 0 < sgn * δ * dotProduct v u * s0 := by
                rw [show sgn * δ * dotProduct v u * s0 = δ * (sgn * dotProduct v u * s0) by ring]
                exact mul_pos hδ.1 hside0
              have hmul0 : ((1 - t) * (sgn * δ * dotProduct v u) + t * (δ * s0)) * s0 = 0 := by
                rw [hqu, zero_mul]
              have hs0_sq : s0 * s0 = 1 := by dsimp [s0]; split_ifs <;> norm_num
              have : (1 - t) * (sgn * δ * dotProduct v u * s0) + t * δ = 0 := by
                have hexp : ((1 - t) * (sgn * δ * dotProduct v u) + t * (δ * s0)) * s0 =
                    (1 - t) * (sgn * δ * dotProduct v u * s0) + t * δ * (s0 * s0) := by ring
                rw [hs0_sq, mul_one] at hexp
                linarith [hmul0, hexp]
              have hm1 : 0 < min (sgn * δ * dotProduct v u * s0) δ := lt_min hs_pos hδ.1
              nlinarith [ht.1, ht.2, min_le_left (sgn * δ * dotProduct v u * s0) δ,
                min_le_right (sgn * δ * dotProduct v u * s0) δ]
            · exact (hrr i _ hdist_q).1 hpi hqi
          exact windingNum_const_on_segment hc q₀ q₁ hseg_U
        simpa [q₀, q₁] using hseg_const
      have hδ_lt_δ₁ : ∀ δ ∈ Ioo (0 : ℝ) δ₀, δ ∈ Ioo (0 : ℝ) δ₁ := fun δ hδ =>
        ⟨hδ.1, hδ.2.trans_le (by
          dsimp [δ₀]
          calc ρ / (2 * (eucNorm v + 1)) ≤ ρ := by
                rw [div_le_iff₀ (by linarith)]; nlinarith [eucNorm_nonneg v, hρ_pos]
            _ ≤ δ₁ := min_le_left _ _)⟩
      by_cases hpos : 0 < dotProduct v u
      · refine ⟨δ₀, hδ₀_pos, jmp₀, hjmp_bd, fun δ hδ => ?_⟩
        have h1 := hseg_eq 1 (Or.inl rfl) δ hδ
        have h2 := hseg_eq (-1) (Or.inr rfl) δ hδ
        simp only [one_mul, neg_one_mul, if_pos hpos, if_neg (by linarith : ¬ (0 < -dotProduct v u))] at h1 h2
        rw [show x + (hitTime i₀ + δ) • v = p + δ • v by ext j; simp [p]; ring,
            show x + (hitTime i₀ - δ) • v = p + ((-1 : ℝ) * δ) • v by ext j; simp [p]; ring]
        have h1' : windingNum T (p + δ • v) = windingNum T (p + δ • u) := by
          simpa [if_pos hpos] using h1
        have h2' : windingNum T (p + ((-1 : ℝ) * δ) • v) = windingNum T (p - δ • u) := by
          simpa [if_neg (by linarith : ¬ (0 < -dotProduct v u)), sub_eq_add_neg] using h2
        rw [h1', h2']
        exact (hjp δ (hδ_lt_δ₁ δ hδ)).2.2
      · have hneg : dotProduct v u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hvdot
        refine ⟨δ₀, hδ₀_pos, -jmp₀, by simpa using hjmp_bd, fun δ hδ => ?_⟩
        have h1 := hseg_eq 1 (Or.inl rfl) δ hδ
        have h2 := hseg_eq (-1) (Or.inr rfl) δ hδ
        rw [show x + (hitTime i₀ + δ) • v = p + δ • v by ext j; simp [p]; ring,
            show x + (hitTime i₀ - δ) • v = p + ((-1 : ℝ) * δ) • v by ext j; simp [p]; ring]
        have h1' : windingNum T (p + δ • v) = windingNum T (p - δ • u) := by
          simpa [if_neg hpos, sub_eq_add_neg] using h1
        have h2' : windingNum T (p + ((-1 : ℝ) * δ) • v) = windingNum T (p + δ • u) := by
          simpa [if_pos hneg] using h2
        rw [h1', h2']
        have := (hjp δ (hδ_lt_δ₁ δ hδ)).2.2
        push_cast; linarith
    have htel : ∀ (S_rem : Finset ℝ), S_rem ⊆ hits →
        ∀ a b : ℝ, 0 ≤ a → a < b → a ∉ hits → b ∉ hits →
        (∀ t ∈ hits, t ∈ Ioo a b ↔ t ∈ S_rem) →
        ∃ z : ℤ, windingNum T (x + a • v) - windingNum T (x + b • v) = (z : ℝ) ∧
          z.natAbs ≤ ∑ t ∈ S_rem, (Finset.univ.filter fun i : Fin m => x + t • v ∈ (T i).toSet).card := by
      intro S_rem
      refine Finset.strongInductionOn S_rem fun S_rem ih hsub a b ha hab han hbn hiff => ?_
      by_cases hemp : S_rem.Nonempty
      · let t0 := S_rem.min' hemp
        have ht0_S : t0 ∈ S_rem := Finset.min'_mem _ hemp
        have ht0_H : t0 ∈ hits := hsub ht0_S
        have ht0_ab : t0 ∈ Ioo a b := (hiff t0 ht0_H).mpr ht0_S
        obtain ⟨δ₀, hδ₀, jmp, hjmp_bd, hjp⟩ := hhit_jump t0 ht0_H
        have hno_left : ∀ t ∈ hits, t ∈ Ioo a t0 → False := fun t ht hlt => by
          have htS : t ∈ S_rem := (hiff t ht).mp ⟨hlt.1, hlt.2.trans ht0_ab.2⟩
          exact not_le_of_gt hlt.2 (Finset.min'_le _ _ htS)
        let others := S_rem.erase t0
        have hcard_lt : others.card < S_rem.card := Finset.card_erase_lt_of_mem ht0_S
        have hgap : ∃ g > 0, ∀ t ∈ others, t0 + g < t := by
          by_cases ho : others.Nonempty
          · let t1 := others.min' ho
            have ht1_o : t1 ∈ others := Finset.min'_mem _ ho
            have ht1_S : t1 ∈ S_rem := Finset.mem_of_mem_erase ht1_o
            have ht0_lt_t1 : t0 < t1 := lt_of_le_of_ne (Finset.min'_le _ _ ht1_S)
              (Ne.symm (Finset.ne_of_mem_erase ht1_o))
            exact ⟨(t1 - t0) / 2, by linarith, fun t ht => by
              linarith [Finset.min'_le others t ht]⟩
          · exact ⟨1, one_pos, fun t ht => (ho ⟨t, ht⟩).elim⟩
        obtain ⟨g, hg_pos, hg_lt⟩ := hgap
        let δ := min (δ₀ / 2) (min ((t0 - a) / 2) (min ((b - t0) / 2) (g / 2)))
        have hδ_pos : 0 < δ := lt_min (by linarith)
          (lt_min (by linarith [ht0_ab.1]) (lt_min (by linarith [ht0_ab.2]) (by linarith)))
        have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
        have hδ_a : a < t0 - δ := by
          have h1 : δ ≤ min ((t0 - a) / 2) (min ((b - t0) / 2) (g / 2)) := min_le_right _ _
          have h2 : min ((t0 - a) / 2) (min ((b - t0) / 2) (g / 2)) ≤ (t0 - a) / 2 := min_le_left _ _
          linarith
        have hδ_b : t0 + δ < b := by
          have h1 : δ ≤ min ((t0 - a) / 2) (min ((b - t0) / 2) (g / 2)) := min_le_right _ _
          have h2 : min ((t0 - a) / 2) (min ((b - t0) / 2) (g / 2)) ≤ min ((b - t0) / 2) (g / 2) := min_le_right _ _
          have h3 : min ((b - t0) / 2) (g / 2) ≤ (b - t0) / 2 := min_le_left _ _
          linarith
        have hδ_g : δ < g := by
          have h1 : δ ≤ min ((t0 - a) / 2) (min ((b - t0) / 2) (g / 2)) := min_le_right _ _
          have h2 : min ((t0 - a) / 2) (min ((b - t0) / 2) (g / 2)) ≤ min ((b - t0) / 2) (g / 2) := min_le_right _ _
          have h3 : min ((b - t0) / 2) (g / 2) ≤ g / 2 := min_le_right _ _
          linarith
        have hno_mid : ∀ t ∈ hits, t ∈ Ioo a (t0 + δ) → t = t0 := by
          intro t ht ⟨hgt, hlt⟩
          have htS : t ∈ S_rem := (hiff t ht).mp ⟨hgt, hlt.trans hδ_b⟩
          by_contra hne
          have hto : t ∈ others := Finset.mem_erase.mpr ⟨hne, htS⟩
          linarith [hg_lt t hto]
        have hl_nh : t0 - δ ∉ hits := fun hH =>
          by linarith [hno_mid _ hH ⟨hδ_a, by linarith⟩]
        have hr_nh : t0 + δ ∉ hits := fun hH => by
          have htS : t0 + δ ∈ S_rem := (hiff (t0 + δ) hH).mp ⟨by linarith [ht0_ab.1], hδ_b⟩
          have hto : t0 + δ ∈ others := Finset.mem_erase.mpr ⟨by linarith, htS⟩
          linarith [hg_lt (t0 + δ) hto]
        have hconst_l : windingNum T (x + a • v) = windingNum T (x + (t0 - δ) • v) := by
          refine loc_const_eq_on (fun t => windingNum T (x + t • v)) (Icc a (t0 - δ))
            isPreconnected_Icc (fun t ht => ?_) ⟨le_rfl, hδ_a.le⟩ ⟨hδ_a.le, le_rfl⟩
          have htU : x + t • v ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := fun hm => by
            rcases eq_or_lt_of_le (ha.trans ht.1) with h0 | htpos
            · exact hx (by simpa [← h0] using hm)
            · have hH := (hhit_iff t htpos).mp hm
              rcases eq_or_lt_of_le ht.1 with h_eq | hgt
              · exact han (h_eq.symm ▸ hH)
              · linarith [hno_mid _ hH ⟨hgt, by linarith [ht.2]⟩, ht.2, hδ_pos]
          obtain ⟨ρ, hρ, hloc⟩ := windingNum_locally_constant hc _ htU
          have hv1_pos : 0 < eucNorm v + 1 := add_pos_of_nonneg_of_pos (eucNorm_nonneg v) one_pos
          refine ⟨ρ / (eucNorm v + 1), div_pos hρ hv1_pos, fun s _ hs => hloc _ ?_⟩
          rw [show (x + s • v) - (x + t • v) = (s - t) • v by ext j; simp; ring, eucNorm_smul]
          rw [Real.dist_eq] at hs
          calc |s - t| * eucNorm v ≤ |s - t| * (eucNorm v + 1) := by nlinarith [abs_nonneg (s - t)]
            _ < ρ / (eucNorm v + 1) * (eucNorm v + 1) := by nlinarith [eucNorm_nonneg v]
            _ = ρ := div_mul_cancel₀ _ hv1_pos.ne'
        have hjp_δ := hjp δ ⟨hδ_pos, hδ_lt⟩
        have hiff_o : ∀ t ∈ hits, t ∈ Ioo (t0 + δ) b ↔ t ∈ others := by
          intro t ht
          constructor
          · intro ⟨hgt, hlt⟩
            have htS : t ∈ S_rem := (hiff t ht).mp ⟨by linarith [ht0_ab.1], hlt⟩
            exact Finset.mem_erase.mpr ⟨by linarith, htS⟩
          · intro hto
            have htS : t ∈ S_rem := Finset.mem_of_mem_erase hto
            exact ⟨by linarith [hg_lt t hto], ((hiff t ht).mpr htS).2⟩
        obtain ⟨z2, hz2_eq, hz2_bd⟩ := ih others (Finset.erase_ssubset ht0_S) (Finset.erase_subset _ _ |>.trans hsub)
          (t0 + δ) b (by linarith [ht0_ab.1]) hδ_b hr_nh hbn hiff_o
        refine ⟨z2 - jmp, ?_, ?_⟩
        · push_cast; linarith
        · have hsum_split : ∑ t ∈ S_rem, (Finset.univ.filter fun i : Fin m => x + t • v ∈ (T i).toSet).card =
              (Finset.univ.filter fun i : Fin m => x + t0 • v ∈ (T i).toSet).card +
              ∑ t ∈ others, (Finset.univ.filter fun i : Fin m => x + t • v ∈ (T i).toSet).card := by
            rw [← Finset.add_sum_erase _ _ ht0_S]
          rw [hsum_split]
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
        refine ⟨0, ?_, by simp⟩
        have hdisj : ∀ t ∈ Ioo a b, t ∉ hits := fun t ht hH => by
          have := (hiff t hH).mp ht; simp at this
        have hconst_end : ∀ s₁ ∈ Ioo a b, windingNum T (x + s₁ • v) = windingNum T (x + b • v) := fun s₁ hs₁ =>
          loc_const_eq_on (fun t => windingNum T (x + t • v)) (Ioc a b) isPreconnected_Ioc
            (fun t ht => by
              have htU : x + t • v ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := fun hm => by
                have hH := (hhit_iff t (lt_of_le_of_lt ha ht.1)).mp hm
                rcases eq_or_lt_of_le ht.2 with hb_eq | hlt
                · exact hbn (hb_eq ▸ hH)
                · exact hdisj t ⟨ht.1, hlt⟩ hH
              obtain ⟨ρ, hρ, hloc⟩ := windingNum_locally_constant hc _ htU
              have hv1_pos : 0 < eucNorm v + 1 := add_pos_of_nonneg_of_pos (eucNorm_nonneg v) one_pos
              refine ⟨ρ / (eucNorm v + 1), div_pos hρ hv1_pos, fun s _ hs => hloc _ ?_⟩
              rw [show (x + s • v) - (x + t • v) = (s - t) • v by ext j; simp; ring, eucNorm_smul]
              rw [Real.dist_eq] at hs
              calc |s - t| * eucNorm v ≤ |s - t| * (eucNorm v + 1) := by nlinarith [abs_nonneg (s - t)]
                _ < ρ / (eucNorm v + 1) * (eucNorm v + 1) := by nlinarith [eucNorm_nonneg v]
                _ = ρ := div_mul_cancel₀ _ hv1_pos.ne')
            ⟨hs₁.1, hs₁.2.le⟩ ⟨hab, le_rfl⟩
        have hconst_beg : ∀ s₁ ∈ Ioo a b, windingNum T (x + a • v) = windingNum T (x + s₁ • v) := fun s₁ hs₁ =>
          loc_const_eq_on (fun t => windingNum T (x + t • v)) (Ico a b) isPreconnected_Ico
            (fun t ht => by
              have htU : x + t • v ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := fun hm => by
                rcases eq_or_lt_of_le (ha.trans ht.1) with h0 | htpos
                · exact hx (by simpa [← h0] using hm)
                · rcases eq_or_lt_of_le ht.1 with ha_eq | hgt
                  · exact han (ha_eq.symm ▸ (hhit_iff t htpos).mp hm)
                  · exact hdisj t ⟨hgt, ht.2⟩ ((hhit_iff t htpos).mp hm)
              obtain ⟨ρ, hρ, hloc⟩ := windingNum_locally_constant hc _ htU
              have hv1_pos : 0 < eucNorm v + 1 := add_pos_of_nonneg_of_pos (eucNorm_nonneg v) one_pos
              refine ⟨ρ / (eucNorm v + 1), div_pos hρ hv1_pos, fun s _ hs => hloc _ ?_⟩
              rw [show (x + s • v) - (x + t • v) = (s - t) • v by ext j; simp; ring, eucNorm_smul]
              rw [Real.dist_eq] at hs
              calc |s - t| * eucNorm v ≤ |s - t| * (eucNorm v + 1) := by nlinarith [abs_nonneg (s - t)]
                _ < ρ / (eucNorm v + 1) * (eucNorm v + 1) := by nlinarith [eucNorm_nonneg v]
                _ = ρ := div_mul_cancel₀ _ hv1_pos.ne')
            ⟨le_rfl, hab⟩ ⟨hs₁.1.le, hs₁.2⟩
        have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
        rw [hconst_beg _ hmid, hconst_end _ hmid, sub_self]; simp
    obtain ⟨R0, _, _⟩ := windingNum_tendsto_zero T (1 / 2) (by norm_num)
    let t_max : ℝ := if hne : hits.Nonempty then hits.max' hne else 0
    let t_big : ℝ := max (t_max + 1) ((max R0 0 + eucNorm x + 1) / eucNorm v)
    have htb_pos : 0 < t_big := lt_of_lt_of_le
      (div_pos (by linarith [le_max_right R0 0, eucNorm_nonneg x]) (eucNorm_pos hv_ne)) (le_max_right _ _)
    have h0_nh : (0 : ℝ) ∉ hits := fun hH => by
      have : x ∈ ⋃ i : Fin m, (T i).toSet := by
        obtain ⟨i, hi1, hi2⟩ := Finset.mem_image.mp hH
        exact mem_iUnion.mpr ⟨i, by simpa [hi2] using (Finset.mem_filter.mp hi1).2.2.2⟩
      exact hx this
    have htb_gt : ∀ t ∈ hits, t < t_big := fun t ht => by
      have h1 : t ≤ t_max := by
        dsimp [t_max]; rw [dif_pos ⟨t, ht⟩]; exact Finset.le_max' _ _ ht
      linarith [le_max_left (t_max + 1) ((max R0 0 + eucNorm x + 1) / eucNorm v)]
    have htb_nh : t_big ∉ hits := fun hH => lt_irrefl _ (htb_gt t_big hH)
    have htail_zero : windingNum T (x + t_big • v) = 0 := by
      have hconst_tail : ∀ t : ℝ, t_big ≤ t → windingNum T (x + t • v) = windingNum T (x + t_big • v) :=
        fun t ht => loc_const_eq_on (fun s => windingNum T (x + s • v)) (Ici t_big) isPreconnected_Ici
          (fun s hs => by
            have htU : x + s • v ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := fun hm => by
              have hH := (hhit_iff s (lt_of_lt_of_le htb_pos hs)).mp hm
              change t_big ≤ s at hs
              exact not_lt_of_ge hs (htb_gt s hH)
            obtain ⟨ρ, hρ, hloc⟩ := windingNum_locally_constant hc _ htU
            have hv1_pos : 0 < eucNorm v + 1 := add_pos_of_nonneg_of_pos (eucNorm_nonneg v) one_pos
            refine ⟨ρ / (eucNorm v + 1), div_pos hρ hv1_pos, fun r _ hr => hloc _ ?_⟩
            rw [show (x + r • v) - (x + s • v) = (r - s) • v by ext j; simp; ring, eucNorm_smul]
            rw [Real.dist_eq] at hr
            calc |r - s| * eucNorm v ≤ |r - s| * (eucNorm v + 1) := by nlinarith [abs_nonneg (r - s)]
              _ < ρ / (eucNorm v + 1) * (eucNorm v + 1) := by nlinarith [eucNorm_nonneg v]
              _ = ρ := div_mul_cancel₀ _ hv1_pos.ne')
          ht (Set.mem_Ici.mpr le_rfl)
      have htend : Tendsto (fun t : ℝ => windingNum T (x + t • v)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨R1, _, hR1⟩ := windingNum_tendsto_zero T ε hε
        have hvn : 0 < eucNorm v := eucNorm_pos hv_ne
        refine ⟨max 0 ((R1 + eucNorm x + 1) / eucNorm v), fun t ht => ?_⟩
        have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
        have htv : R1 + eucNorm x + 1 ≤ t * eucNorm v :=
          (div_le_iff₀ hvn).mp ((le_max_right _ _).trans ht)
        have htri : eucNorm (t • v) ≤ eucNorm (x + t • v) + eucNorm x := by
          have : t • v = (x + t • v) + (-1 : ℝ) • x := by ext j; simp
          nth_rw 1 [this]
          calc _ ≤ eucNorm (x + t • v) + eucNorm ((-1 : ℝ) • x) := eucNorm_add_le _ _
            _ = eucNorm (x + t • v) + eucNorm x := by rw [eucNorm_smul]; simp
        rw [eucNorm_smul, abs_of_nonneg ht0] at htri
        rw [Real.dist_eq, sub_zero]
        exact hR1 (x + t • v) (by linarith)
      have htend_c : Tendsto (fun _ : ℝ => windingNum T (x + t_big • v)) atTop (𝓝 0) :=
        htend.congr' (eventually_atTop.mpr ⟨t_big, fun t ht => hconst_tail t ht⟩)
      exact tendsto_nhds_unique tendsto_const_nhds htend_c
    have hiff_all : ∀ t ∈ hits, t ∈ Ioo 0 t_big ↔ t ∈ hits := fun t ht =>
      ⟨fun _ => ht, fun _ => ⟨by
        obtain ⟨i, hi1, hi2⟩ := Finset.mem_image.mp ht
        rw [← hi2]; exact (Finset.mem_filter.mp hi1).2.2.1, htb_gt t ht⟩⟩
    obtain ⟨z, hz_eq, hz_bd⟩ := htel hits (Subset.refl _) 0 t_big le_rfl htb_pos h0_nh htb_nh hiff_all
    refine ⟨z, by simpa [htail_zero] using hz_eq, hz_bd.trans ?_⟩
    have hpw : (hits : Set ℝ).PairwiseDisjoint
        (fun t => Finset.univ.filter fun i : Fin m => x + t • v ∈ (T i).toSet) := by
      intro t1 ht1 t2 ht2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      by_cases hind : (T i).normal ≠ 0
      · have hp1 : dotProduct (x + t1 • v - (T i).a) (T i).unitN = 0 := (T i).toSet_subset_unitPlane h1
        have hp2 : dotProduct (x + t2 • v - (T i).a) (T i).unitN = 0 := (T i).toSet_subset_unitPlane h2
        have hd : (t1 - t2) * dotProduct v (T i).unitN = 0 := by
          have : (x + t1 • v - (T i).a) - (x + t2 • v - (T i).a) = (t1 - t2) • v := by
            ext j; simp; ring
          have := congrArg (fun w => dotProduct w (T i).unitN) this
          rw [sub_dotProduct, hp1, hp2, sub_self, smul_dotProduct, smul_eq_mul] at this
          exact this.symm
        exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (hv_trans i hind)))
      · push Not at hind
        have ht1_pos : 0 < t1 := by
          obtain ⟨j, hj1, hj2⟩ := Finset.mem_image.mp ht1
          rw [← hj2]; exact (Finset.mem_filter.mp hj1).2.2.1
        exact hv_miss_edge t1 ht1_pos i ((T i).toSet_subset_edgeSet_of_normal_eq_zero hind h1)
    calc ∑ t ∈ hits, (Finset.univ.filter fun i : Fin m => x + t • v ∈ (T i).toSet).card
        = (hits.biUnion fun t => Finset.univ.filter fun i : Fin m => x + t • v ∈ (T i).toSet).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  · push Not at hnd_ex
    refine ⟨0, ?_, Nat.zero_le m⟩
    unfold windingNum
    have h0 : ∀ i : Fin m, solidAngle (T i) x = 0 := fun i => by
      unfold solidAngle; simp [hnd_ex i, dotProduct]
    simp [h0]
lemma lintegral_inv_eucNorm_sq_eucBall {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in eucBall r, ENNReal.ofReal (eucNorm z ^ 2)⁻¹ ≤
      ENNReal.ofReal (32 * Real.pi / 3 * r) := by
  let ann : ℕ → Set Space := fun n =>
    {z | r / 2 ^ (n + 1) ≤ eucNorm z ∧ eucNorm z < r / 2 ^ n}
  have hcov : eucBall r ⊆ {0} ∪ ⋃ n : ℕ, ann n := by
    intro z hz
    by_cases h0 : z = 0
    · exact Or.inl h0
    · right
      have hzp : 0 < eucNorm z := eucNorm_pos h0
      have hzr : eucNorm z < r := by
        have := Real.sqrt_lt_sqrt (dotProduct_self_nonneg z) hz
        rwa [Real.sqrt_sq hr.le] at this
      have hex : ∃ n : ℕ, r / 2 ^ (n + 1) ≤ eucNorm z := by
        have ht : Tendsto (fun n : ℕ => r / 2 ^ (n + 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          have h2 := h1.const_mul (r / 2)
          simpa [pow_succ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
        obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hzp)).exists
        exact ⟨N, hN.le⟩
      classical
      let n := Nat.find hex
      refine mem_iUnion.mpr ⟨n, Nat.find_spec hex, ?_⟩
      cases hn : n with
      | zero => simpa using hzr
      | succ k =>
        have hk : ¬ r / 2 ^ (k + 1) ≤ eucNorm z := Nat.find_min hex (by omega)
        exact lt_of_not_ge hk
  have h0_null : volume ({0} : Set Space) = 0 := by simp
  calc ∫⁻ z in eucBall r, ENNReal.ofReal (eucNorm z ^ 2)⁻¹
      ≤ ∫⁻ z in {0} ∪ ⋃ n : ℕ, ann n, ENNReal.ofReal (eucNorm z ^ 2)⁻¹ :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ z in ({0} : Set Space), ENNReal.ofReal (eucNorm z ^ 2)⁻¹) +
        ∫⁻ z in ⋃ n : ℕ, ann n, ENNReal.ofReal (eucNorm z ^ 2)⁻¹ :=
        lintegral_union_le _ _ _
    _ = ∫⁻ z in ⋃ n : ℕ, ann n, ENNReal.ofReal (eucNorm z ^ 2)⁻¹ := by
        rw [setLIntegral_measure_zero _ _ h0_null, zero_add]
    _ ≤ ∑' n : ℕ, ∫⁻ z in ann n, ENNReal.ofReal (eucNorm z ^ 2)⁻¹ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (16 * Real.pi / 3 * r * (1 / 2 : ℝ) ^ n) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hpos_lo : 0 < r / 2 ^ (n + 1) := by positivity
        have hpos_hi : 0 < r / 2 ^ n := by positivity
        have hbd : ∀ z ∈ ann n,
            ENNReal.ofReal (eucNorm z ^ 2)⁻¹ ≤ ENNReal.ofReal ((r / 2 ^ (n + 1)) ^ 2)⁻¹ :=
          fun z hz => ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos hpos_lo 2)
            (pow_le_pow_left₀ hpos_lo.le hz.1 2))
        have hsub : ann n ⊆ eucBall (r / 2 ^ n) := fun z hz => by
          show dotProduct z z < (r / 2 ^ n) ^ 2
          rw [← eucNorm_sq]
          exact pow_lt_pow_left₀ hz.2 (eucNorm_nonneg z) (by norm_num)
        calc ∫⁻ z in ann n, ENNReal.ofReal (eucNorm z ^ 2)⁻¹
            ≤ ∫⁻ _ in ann n, ENNReal.ofReal ((r / 2 ^ (n + 1)) ^ 2)⁻¹ :=
              setLIntegral_mono' (measurableSet_le measurable_const
                (continuous_iff_continuousAt.mpr continuousAt_eucNorm).measurable |>.inter
                (measurableSet_lt (continuous_iff_continuousAt.mpr continuousAt_eucNorm).measurable
                  measurable_const)) hbd
          _ = ENNReal.ofReal ((r / 2 ^ (n + 1)) ^ 2)⁻¹ * volume (ann n) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal ((r / 2 ^ (n + 1)) ^ 2)⁻¹ * volume (eucBall (r / 2 ^ n)) :=
              mul_le_mul_right (measure_mono hsub) _
          _ = ENNReal.ofReal ((r / 2 ^ (n + 1)) ^ 2)⁻¹ *
              ENNReal.ofReal (4 * Real.pi / 3 * (r / 2 ^ n) ^ 3) := by
              rw [volume_eucBall hpos_hi]
          _ = ENNReal.ofReal (((r / 2 ^ (n + 1)) ^ 2)⁻¹ * (4 * Real.pi / 3 * (r / 2 ^ n) ^ 3)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
          _ = ENNReal.ofReal (16 * Real.pi / 3 * r * (1 / 2 : ℝ) ^ n) := by
              congr 1
              rw [one_div, inv_pow, pow_succ]
              field_simp [hr.ne', pow_ne_zero n (two_ne_zero' ℝ)]
              ring
    _ = ENNReal.ofReal (32 * Real.pi / 3 * r) := by
        have hsum : HasSum (fun n : ℕ => 16 * Real.pi / 3 * r * (1 / 2 : ℝ) ^ n)
            (32 * Real.pi / 3 * r) := by
          have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (16 * Real.pi / 3 * r)
          have hval : 16 * Real.pi / 3 * r * (1 - 1 / 2 : ℝ)⁻¹ = 32 * Real.pi / 3 * r := by ring
          rwa [hval] at h1
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq]
lemma integrableOn_coulomb_sub_eucBall {R : ℝ} (hR : 0 < R) (p : Space) (hp : eucNorm p ≤ R) :
    IntegrableOn (fun y : Space => coulomb (p - y)) (eucBall R) := by
  have hm : AEStronglyMeasurable (fun y : Space => coulomb (p - y)) (volume.restrict (eucBall R)) := by
    have hcont : ContinuousOn (fun y : Space => coulomb (p - y)) (eucBall R \ {p}) :=
      continuousOn_coulomb.comp (continuous_const.sub continuous_id).continuousOn
        (fun y hy => sub_ne_zero.mpr (Ne.symm hy.2))
    have hmeas_s : MeasurableSet (eucBall R \ {p}) :=
      (isOpen_lt (by fun_prop : Continuous fun y : Space => dotProduct y y) continuous_const).measurableSet.diff
        (measurableSet_singleton p)
    have hnull : volume ({p} : Set Space) = 0 := by simp
    have hdiff : volume.restrict (eucBall R) = volume.restrict (eucBall R \ {p}) :=
      Measure.restrict_congr_set (ae_eq_set.mpr
        ⟨measure_mono_null (fun y hy => by simp_all) hnull,
         measure_mono_null (fun y hy => by simp_all) measure_empty⟩)
    rw [hdiff]
    exact hcont.aestronglyMeasurable hmeas_s
  refine ⟨hm, ?_⟩
  have hsub : (fun y : Space => p - y) '' eucBall R ⊆ eucBall (2 * R) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyR : eucNorm y < R := by
      have := Real.sqrt_lt_sqrt (dotProduct_self_nonneg y) hy
      rwa [Real.sqrt_sq hR.le] at this
    show dotProduct (p - y) (p - y) < (2 * R) ^ 2
    rw [← eucNorm_sq]
    have hle : eucNorm (p - y) < 2 * R := by
      have : p - y = p + (-1 : ℝ) • y := by ext j; simp; ring
      rw [this]
      calc _ ≤ eucNorm p + eucNorm ((-1 : ℝ) • y) := eucNorm_add_le _ _
        _ = eucNorm p + eucNorm y := by rw [eucNorm_smul]; simp
        _ < R + R := by linarith
        _ = 2 * R := by ring
    exact pow_lt_pow_left₀ hle (eucNorm_nonneg _) (by norm_num)
  calc ∫⁻ y in eucBall R, ‖coulomb (p - y)‖ₑ
      ≤ ∫⁻ y in eucBall R, ENNReal.ofReal (eucNorm (p - y) ^ 2)⁻¹ := by
        refine lintegral_mono_ae ?_
        have hnull : (volume.restrict (eucBall R)) {y | ¬ y ≠ p} = 0 := by
          simp only [not_not]
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp : volume ({p} : Set Space) = 0).le) bot_le
        filter_upwards [ae_iff.mpr hnull] with y hy
        rw [← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖coulomb (p - y)‖ ≤ eucNorm (coulomb (p - y)) := pi_norm_le_eucNorm _
          _ = (eucNorm (p - y) ^ 2)⁻¹ := eucNorm_coulomb (sub_ne_zero.mpr (Ne.symm hy))
    _ ≤ ∫⁻ z in eucBall (2 * R), ENNReal.ofReal (eucNorm z ^ 2)⁻¹ := by
        have hmp := Measure.measurePreserving_sub_left volume p
        have hpre : eucBall R ⊆ (fun y => p - y) ⁻¹' eucBall (2 * R) :=
          fun y hy => hsub ⟨y, hy, rfl⟩
        calc ∫⁻ y in eucBall R, ENNReal.ofReal (eucNorm (p - y) ^ 2)⁻¹
            ≤ ∫⁻ y in (fun y => p - y) ⁻¹' eucBall (2 * R), ENNReal.ofReal (eucNorm (p - y) ^ 2)⁻¹ :=
              lintegral_mono_set hpre
          _ = ∫⁻ z in eucBall (2 * R), ENNReal.ofReal (eucNorm z ^ 2)⁻¹ := by
              have hmap := setLIntegral_map
                (μ := volume) (f := fun z : Space => ENNReal.ofReal (eucNorm z ^ 2)⁻¹)
                (g := fun y : Space => p - y) (s := eucBall (2 * R))
                (isOpen_lt (by fun_prop : Continuous fun z : Space => dotProduct z z)
                  continuous_const).measurableSet
                (ENNReal.measurable_ofReal.comp
                  (((continuous_iff_continuousAt.mpr continuousAt_eucNorm).measurable.pow_const 2).inv))
                (continuous_const.sub continuous_id).measurable
              rw [hmp.map_eq] at hmap
              exact hmap.symm
    _ ≤ ENNReal.ofReal (32 * Real.pi / 3 * (2 * R)) := lintegral_inv_eucNorm_sq_eucBall (by linarith)
    _ < ⊤ := ENNReal.ofReal_lt_top
lemma newton_shell {R : ℝ} (hR : 0 < R) (p : Space) (hp : eucNorm p < R) :
    ∫ y in eucBall R, coulomb (p - y) = (4 * Real.pi / 3) • p := by
  have hint := integrableOn_coulomb_sub_eucBall hR p hp.le
  have haxis : ∀ c : ℝ, 0 ≤ c → c < R →
      ∫ y in eucBall R, coulomb (![0, 0, c] - y) = (4 * Real.pi / 3) • ![0, 0, c] := by
    intro c hc0 hcR
    have hpc_norm : eucNorm ![0, 0, c] = c := by
      unfold eucNorm; simp [dotProduct, Fin.sum_univ_three, ← sq, Real.sqrt_sq hc0]
    have hint_c := integrableOn_coulomb_sub_eucBall hR ![0, 0, c] (hpc_norm.trans_lt hcR).le
    have hcomp : ∀ j : Fin 3, (∫ y in eucBall R, coulomb (![0, 0, c] - y)) j =
        ∫ y in eucBall R, coulomb (![0, 0, c] - y) j := fun j =>
      ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hint_c).symm
    have htrans : ∀ j : Fin 3, j ≠ 2 → ∫ y in eucBall R, coulomb (![0, 0, c] - y) j = 0 := by
      intro j hj
      let flip : Space → Space := fun y => Function.update y j (-y j)
      let refl : Space ≃ₗ[ℝ] Space :=
        { toFun := flip
          invFun := flip
          left_inv := fun y => by ext k; by_cases hk : k = j <;> simp [flip, hk]
          right_inv := fun y => by ext k; by_cases hk : k = j <;> simp [flip, hk]
          map_add' := fun y z => by ext k; by_cases hk : k = j <;> simp [flip, hk] <;> ring
          map_smul' := fun r y => by ext k; by_cases hk : k = j <;> simp [flip, hk] }
      have hmp : MeasurePreserving flip volume volume := by
        let lie : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
          { toLinearEquiv :=
              (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.trans
                (refl.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv)
            norm_map' := fun y => by
              rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
                EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : k = j <;> simp [refl, flip, hk, Real.norm_eq_abs] }
        exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).comp
          lie.measurePreserving).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
      let fe : Space ≃ᵐ Space := refl.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      have hball_eq : flip ⁻¹' eucBall R = eucBall R := by
        ext y; simp only [mem_preimage, eucBall, mem_ofPred_eq, dotProduct, Fin.sum_univ_three]
        fin_cases j <;> simp [flip]
      have hneg : ∀ y : Space, coulomb (![0, 0, c] - flip y) j = -coulomb (![0, 0, c] - y) j := by
        intro y
        have hn_eq : eucNorm (![0, 0, c] - flip y) = eucNorm (![0, 0, c] - y) := by
          unfold eucNorm; congr 1; simp only [dotProduct, Fin.sum_univ_three]
          fin_cases j
          · simp [flip]
          · simp [flip]
          · exact absurd rfl hj
        have hcoord : (![0, 0, c] - flip y) j = -(![0, 0, c] - y) j := by
          fin_cases j
          · simp [flip]
          · simp [flip]
          · exact absurd rfl hj
        simp only [coulomb, Pi.smul_apply, smul_eq_mul, hn_eq, hcoord, mul_neg]
      have heq_int : ∫ y in eucBall R, coulomb (![0, 0, c] - y) j =
          ∫ y in eucBall R, coulomb (![0, 0, c] - flip y) j := by
        have hpre := hmp.setIntegral_preimage_emb fe.measurableEmbedding
          (fun y => coulomb (![0, 0, c] - y) j) (eucBall R)
        change ∫ y in flip ⁻¹' eucBall R, coulomb (![0, 0, c] - flip y) j = _ at hpre
        rw [hball_eq] at hpre; exact hpre.symm
      simp_rw [hneg, integral_neg] at heq_int
      linarith
    ext j
    rw [hcomp j]
    fin_cases j
    · simpa using htrans 0 (by decide)
    · simpa using htrans 1 (by decide)
    · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      by_cases hc_zero : c = 0
      · subst hc_zero
        have hmp : MeasurePreserving (fun y : Space => -y) volume volume :=
          Measure.measurePreserving_neg volume
        let ne : Space ≃ᵐ Space := (Homeomorph.neg Space).toMeasurableEquiv
        have hball_eq : (fun y : Space => -y) ⁻¹' eucBall R = eucBall R := by
          ext y; simp [eucBall, dotProduct]
        have hneg : ∀ y : Space, coulomb (![0, 0, 0] - (-y)) 2 = -coulomb (![0, 0, 0] - y) 2 := by
          intro y
          have hn : eucNorm (![0, 0, 0] - (-y)) = eucNorm (![0, 0, 0] - y) := by
            unfold eucNorm; congr 1; simp [dotProduct, Fin.sum_univ_three]
          simp only [coulomb, Pi.smul_apply, smul_eq_mul, hn, Pi.sub_apply, Pi.neg_apply,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_sub, neg_neg, mul_neg]
        have heq_int : ∫ y in eucBall R, coulomb (![0, 0, 0] - y) 2 =
            -∫ y in eucBall R, coulomb (![0, 0, 0] - y) 2 := by
          have hpre := hmp.setIntegral_preimage_emb ne.measurableEmbedding
            (fun y => coulomb (![0, 0, 0] - y) 2) (eucBall R)
          change ∫ y in (fun y : Space => -y) ⁻¹' eucBall R, coulomb (![0, 0, 0] - (-y)) 2 = _ at hpre
          rw [hball_eq] at hpre
          simp_rw [hneg, integral_neg] at hpre; exact hpre.symm
        linarith
      · have hcp : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
        have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
        have hdom_eq : e '' eucBall R =
            {p : ℝ × (Fin 2 → ℝ) | p.1 ∈ Ioo (-R) R ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < R ^ 2 - p.1 ^ 2} := by
          ext ⟨t, z⟩; constructor
          · rintro ⟨y, hy, hye⟩
            have ht : y 2 = t := by simpa [e] using congrArg Prod.fst hye
            have hz0 : y 0 = z 0 := by simpa [e, Fin.removeNth, Fin.succAbove] using congrFun (congrArg Prod.snd hye) 0
            have hz1 : y 1 = z 1 := by simpa [e, Fin.removeNth, Fin.succAbove] using congrFun (congrArg Prod.snd hye) 1
            simp only [eucBall, mem_ofPred_eq, dotProduct, Fin.sum_univ_three, ht, hz0, hz1] at hy
            refine ⟨⟨?_, ?_⟩, by nlinarith⟩ <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
          · rintro ⟨⟨_, _⟩, hz⟩
            refine ⟨![z 0, z 1, t], ?_, Prod.ext (by simp [e]) (funext fun i => by fin_cases i <;> simp [e, Fin.removeNth, Fin.succAbove])⟩
            simp only [eucBall, mem_ofPred_eq, dotProduct, Fin.sum_univ_three,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]
            linarith
        have hpre_eq : e ⁻¹' (e '' eucBall R) = eucBall R := e.preimage_image (eucBall R)
        have hfub : ∫ y in eucBall R, coulomb (![0, 0, c] - y) 2 =
            ∫ p : ℝ × (Fin 2 → ℝ) in e '' eucBall R, coulomb (![0, 0, c] - e.symm p) 2 := by
          have hpre := hmp.setIntegral_preimage_emb e.measurableEmbedding
            (fun p => coulomb (![0, 0, c] - e.symm p) 2) (e '' eucBall R)
          rw [hpre_eq] at hpre
          rw [← hpre]; exact setIntegral_congr_fun
            (isOpen_lt (by fun_prop : Continuous fun y : Space => dotProduct y y) continuous_const).measurableSet
            fun y _ => by rw [e.symm_apply_apply]
        rw [hfub, hdom_eq]
        have hdom_m : MeasurableSet {p : ℝ × (Fin 2 → ℝ) | p.1 ∈ Ioo (-R) R ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < R ^ 2 - p.1 ^ 2} :=
          ((isOpen_Ioo.preimage continuous_fst).inter
            (isOpen_lt (by fun_prop : Continuous fun p : ℝ × (Fin 2 → ℝ) => p.2 0 ^ 2 + p.2 1 ^ 2)
              (by fun_prop : Continuous fun p : ℝ × (Fin 2 → ℝ) => R ^ 2 - p.1 ^ 2))).measurableSet
        have hint_p : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => coulomb (![0, 0, c] - e.symm p) 2)
            {p : ℝ × (Fin 2 → ℝ) | p.1 ∈ Ioo (-R) R ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < R ^ 2 - p.1 ^ 2} := by
          rw [← hdom_eq]
          have h0 : IntegrableOn (fun y : Space => coulomb (![0, 0, c] - y) 2) (eucBall R) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).integrable_comp hint_c
          refine (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp ?_
          rw [hpre_eq]
          exact h0.congr_fun (fun y _ => by change coulomb (![0, 0, c] - y) 2 = coulomb (![0, 0, c] - e.symm (e y)) 2; rw [e.symm_apply_apply])
            (isOpen_lt (by fun_prop : Continuous fun y : Space => dotProduct y y) continuous_const).measurableSet
        rw [← integral_indicator hdom_m, Measure.volume_eq_prod,
          integral_prod _ (by simpa [IntegrableOn, ← Measure.volume_eq_prod] using hint_p.integrable_indicator hdom_m)]
        let S_dom : Set (ℝ × (Fin 2 → ℝ)) := {p | p.1 ∈ Ioo (-R) R ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < R ^ 2 - p.1 ^ 2}
        have hslice : ∀ t ∈ Ioo (-R) R, t ≠ c →
            ∫ z : Fin 2 → ℝ,
              (S_dom.indicator (fun p => coulomb (![0, 0, c] - e.symm p) 2) (t, z)) =
              2 * Real.pi * ((c - t) / |c - t| - (c - t) / Real.sqrt (R ^ 2 + c ^ 2 - 2 * c * t)) := by
          intro t ht htc
          have ha_pos : 0 < Real.sqrt (R ^ 2 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
          have hd_ne : c - t ≠ 0 := sub_ne_zero.mpr (Ne.symm htc)
          have hrew : (fun z : Fin 2 → ℝ =>
              (S_dom.indicator (fun p => coulomb (![0, 0, c] - e.symm p) 2) (t, z))) =
              {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 < (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2}.indicator
                (fun z => (c - t) / (z 0 ^ 2 + z 1 ^ 2 + (c - t) ^ 2) ^ (3 / 2 : ℝ)) := by
            ext z
            rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
            by_cases hz : z 0 ^ 2 + z 1 ^ 2 < R ^ 2 - t ^ 2
            · have hm1 : (t, z) ∈ S_dom := ⟨ht, hz⟩
              have hm2 : z ∈ {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 < R ^ 2 - t ^ 2} := hz
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
              have h0 : (e.symm (t, z)) 0 = z 0 := by
                have := congrArg (fun p => p.2 0) (e.apply_symm_apply (t, z))
                change Fin.removeNth 2 (e.symm (t, z)) 0 = z 0 at this
                rw [Fin.removeNth_apply] at this; exact this
              have h1 : (e.symm (t, z)) 1 = z 1 := by
                have := congrArg (fun p => p.2 1) (e.apply_symm_apply (t, z))
                change Fin.removeNth 2 (e.symm (t, z)) 1 = z 1 at this
                rw [Fin.removeNth_apply] at this; exact this
              have h2 : (e.symm (t, z)) 2 = t := by simp [e]
              have hsq_z : dotProduct (![0, 0, c] - e.symm (t, z)) (![0, 0, c] - e.symm (t, z)) =
                  z 0 ^ 2 + z 1 ^ 2 + (c - t) ^ 2 := by
                simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, h0, h1, h2,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.tail_cons, Matrix.head_cons]; ring
              have hcube : eucNorm (![0, 0, c] - e.symm (t, z)) ^ 3 =
                  (z 0 ^ 2 + z 1 ^ 2 + (c - t) ^ 2) ^ (3 / 2 : ℝ) := by
                unfold eucNorm; rw [hsq_z, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by positivity)]; norm_num
              simp only [coulomb, Pi.smul_apply, smul_eq_mul, hcube, Pi.sub_apply, h2,
                Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, inv_mul_eq_div]
            · rw [Set.indicator_of_notMem (show (t, z) ∉ S_dom from fun h => hz h.2),
                Set.indicator_of_notMem (show z ∉ {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 < R ^ 2 - t ^ 2} from hz)]
          rw [hrew]
          have hball_m : MeasurableSet {z : Fin 2 → ℝ | z 0 ^ 2 + z 1 ^ 2 < (Real.sqrt (R ^ 2 - t ^ 2)) ^ 2} :=
            (isOpen_lt (by fun_prop : Continuous fun z : Fin 2 → ℝ => z 0 ^ 2 + z 1 ^ 2)
              continuous_const).measurableSet
          rw [integral_indicator hball_m]
          have hd := disk_integral_coulomb (c - t) (Real.sqrt (R ^ 2 - t ^ 2)) hd_ne ha_pos
          rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2]),
              show R ^ 2 - t ^ 2 + (c - t) ^ 2 = R ^ 2 + c ^ 2 - 2 * c * t by ring] at hd
          convert hd using 1; rw [Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
        have heq_t : ∫ t : ℝ, ∫ z : Fin 2 → ℝ,
            (S_dom.indicator (fun p => coulomb (![0, 0, c] - e.symm p) 2) (t, z)) =
            ∫ t in (-R)..R, 2 * Real.pi * ((c - t) / |c - t| - (c - t) / Real.sqrt (R ^ 2 + c ^ 2 - 2 * c * t)) := by
          rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
          rw [← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae ?_
          have hnull_c : ∀ᵐ t : ℝ, t ≠ c := by
            rw [ae_iff]; simp only [not_not]; exact measure_singleton c
          filter_upwards [hnull_c] with t htc
          by_cases ht : t ∈ Ioo (-R) R
          · rw [Set.indicator_of_mem ht]; exact hslice t ht htc
          · rw [Set.indicator_of_notMem ht]
            have hz0 : ∀ z : Fin 2 → ℝ, S_dom.indicator (fun p => coulomb (![0, 0, c] - e.symm p) 2) (t, z) = 0 :=
              fun z => Set.indicator_of_notMem (fun h => ht h.1) _
            simp_rw [hz0]; simp
        rw [heq_t, intervalIntegral.integral_const_mul]
        have hint_sgn1 : IntervalIntegrable (fun t : ℝ => (c - t) / |c - t|) volume (-R) c := by
          refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc,
            ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ c by rw [ae_iff]; simp only [not_not]; exact measure_singleton c)]
            with t ht htc
          rw [uIoc_of_le (by linarith)] at ht
          have hlt : 0 < c - t := by linarith [lt_of_le_of_ne ht.2 htc]
          rw [abs_of_pos hlt, div_self hlt.ne']
        have hint_sgn2 : IntervalIntegrable (fun t : ℝ => (c - t) / |c - t|) volume c R := by
          refine (intervalIntegrable_const (c := (-1 : ℝ))).congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [uIoc_of_le hcR.le] at ht
          have hlt : c - t < 0 := by linarith [ht.1]
          rw [abs_of_neg hlt, div_neg_eq_neg_div, div_self (by linarith : c - t ≠ 0)]
        have hpos_rad : ∀ t ∈ uIcc (-R) R, 0 < R ^ 2 + c ^ 2 - 2 * c * t := fun t ht => by
          rw [uIcc_of_le (by linarith)] at ht
          nlinarith [ht.1, ht.2, sq_pos_of_pos (sub_pos.mpr hcR)]
        have hint_rad : IntervalIntegrable (fun t : ℝ => (c - t) / Real.sqrt (R ^ 2 + c ^ 2 - 2 * c * t))
            volume (-R) R :=
          (ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
            ((by fun_prop : Continuous fun t : ℝ => R ^ 2 + c ^ 2 - 2 * c * t).sqrt.continuousOn)
            (fun t ht => (Real.sqrt_pos.mpr (hpos_rad t ht)).ne')).intervalIntegrable
        rw [intervalIntegral.integral_sub (hint_sgn1.trans hint_sgn2) hint_rad,
          ← intervalIntegral.integral_add_adjacent_intervals hint_sgn1 hint_sgn2]
        have hs1 : ∫ t in (-R)..c, (c - t) / |c - t| = c + R := by
          have := intervalIntegral.integral_congr_ae (μ := volume) (a := -R) (b := c)
            (f := fun t : ℝ => (c - t) / |c - t|) (g := fun _ => (1 : ℝ)) (by
              filter_upwards [show ∀ᵐ t : ℝ, t ≠ c by rw [ae_iff]; simp only [not_not]; exact measure_singleton c]
                with t htc ht
              rw [uIoc_of_le (by linarith)] at ht
              have hlt : 0 < c - t := by linarith [lt_of_le_of_ne ht.2 htc]
              rw [abs_of_pos hlt, div_self hlt.ne'])
          nth_rw 1 [this]; simp
        have hs2 : ∫ t in c..R, (c - t) / |c - t| = -(R - c) := by
          have := intervalIntegral.integral_congr_ae (μ := volume) (a := c) (b := R)
            (f := fun t : ℝ => (c - t) / |c - t|) (g := fun _ => (-1 : ℝ)) (by
              filter_upwards with t ht
              rw [uIoc_of_le hcR.le] at ht
              have hlt : c - t < 0 := by linarith [ht.1]
              rw [abs_of_neg hlt, div_neg_eq_neg_div, div_self (by linarith : c - t ≠ 0)])
          nth_rw 1 [this]; simp
        let F : ℝ → ℝ := fun t => (R ^ 2 - 2 * c ^ 2 + c * t) / (3 * c ^ 2) * Real.sqrt (R ^ 2 + c ^ 2 - 2 * c * t)
        have hF_deriv : ∀ t ∈ uIcc (-R) R, HasDerivAt F ((c - t) / Real.sqrt (R ^ 2 + c ^ 2 - 2 * c * t)) t := by
          intro t ht
          have hrad := hpos_rad t ht
          have hsqp := Real.sqrt_pos.mpr hrad
          have hd1 : HasDerivAt (fun t : ℝ => (R ^ 2 - 2 * c ^ 2 + c * t) / (3 * c ^ 2)) (c / (3 * c ^ 2)) t := by
            have := ((hasDerivAt_const t (R ^ 2 - 2 * c ^ 2)).add ((hasDerivAt_id t).const_mul c)).div_const (3 * c ^ 2)
            simpa using this
          have hd2 : HasDerivAt (fun t : ℝ => R ^ 2 + c ^ 2 - 2 * c * t) (-2 * c) t := by
            have h0 := (hasDerivAt_const t (R ^ 2 + c ^ 2)).sub ((hasDerivAt_id t).const_mul (2 * c))
            exact h0.congr_deriv (by ring)
          have hdsq := hd2.sqrt hrad.ne'
          refine (hd1.mul hdsq).congr_deriv ?_
          field_simp [hsqp.ne', hcp.ne']
          rw [show R ^ 2 + c ^ 2 - c * 2 * t = R ^ 2 + c ^ 2 - 2 * c * t by ring, Real.sq_sqrt hrad.le]; ring
        have hF_int := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_rad
        have hFR : F R = (R ^ 2 - 2 * c ^ 2 + c * R) / (3 * c ^ 2) * (R - c) := by
          dsimp [F]; congr 1
          rw [show R ^ 2 + c ^ 2 - 2 * c * R = (R - c) ^ 2 by ring, Real.sqrt_sq (by linarith)]
        have hFnR : F (-R) = (R ^ 2 - 2 * c ^ 2 - c * R) / (3 * c ^ 2) * (R + c) := by
          dsimp [F]
          rw [show R ^ 2 + c ^ 2 - 2 * c * (-R) = (R + c) ^ 2 by ring, Real.sqrt_sq (by linarith)]
          ring
        rw [hs1, hs2, hF_int, hFR, hFnR]
        field_simp [hcp.ne']; ring
  by_cases hp0 : p = 0
  · subst hp0
    have := haxis 0 le_rfl hR
    have heq : (![0, 0, 0] : Space) = 0 := by ext i; fin_cases i <;> simp
    simpa [heq] using this
  · set c := eucNorm p
    have hcp : 0 < c := eucNorm_pos hp0
    let u : Space := c⁻¹ • p
    have hu : dotProduct u u = 1 := by
      have : eucNorm u = 1 := by
        rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hcp), inv_mul_cancel₀ hcp.ne']
      rw [← eucNorm_sq, this]; norm_num
    let e := frameEquiv u hu
    have hmp := frameEquiv_preserves_volume u hu
    have he_dot : ∀ w : Space, dotProduct (e w) (e w) = dotProduct w w := by
      intro w
      rcases orthoFrame_props hu with ⟨h1, h2, h3, h4, h5, _⟩
      have h3' : dotProduct (orthoFrame u hu).2 (orthoFrame u hu).1 = 0 := by rw [dotProduct_comm]; exact h3
      have h4' : dotProduct (orthoFrame u hu).1 u = 0 := by rw [dotProduct_comm]; exact h4
      have h5' : dotProduct (orthoFrame u hu).2 u = 0 := by rw [dotProduct_comm]; exact h5
      change dotProduct (w 0 • (orthoFrame u hu).1 + w 1 • (orthoFrame u hu).2 + w 2 • u)
        (w 0 • (orthoFrame u hu).1 + w 1 • (orthoFrame u hu).2 + w 2 • u) = _
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h1, h2, h3, h3', h4, h4', h5, h5', hu]
      simp only [dotProduct, Fin.sum_univ_three]
      ring
    have he_norm : ∀ w : Space, eucNorm (e w) = eucNorm w := fun w => by
      unfold eucNorm; rw [he_dot]
    have he_c : e ![0, 0, c] = p := by
      change (0 : ℝ) • _ + (0 : ℝ) • _ + c • u = p
      simp [u, smul_smul, mul_inv_cancel₀ hcp.ne']
    have he_coul : ∀ w : Space, coulomb (e w) = e (coulomb w) := fun w => by
      simp [coulomb, he_norm, map_smul]
    have hball_eq : e ⁻¹' eucBall R = eucBall R := by
      ext w; simp [eucBall, he_dot]
    have hsub_int : ∫ y in eucBall R, coulomb (p - y) =
        ∫ w in eucBall R, e (coulomb (![0, 0, c] - w)) := by
      let em : Space ≃ᵐ Space := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      have hpre := hmp.setIntegral_preimage_emb em.measurableEmbedding
        (fun y => coulomb (p - y)) (eucBall R)
      change ∫ w in e ⁻¹' eucBall R, coulomb (p - e w) = _ at hpre
      rw [hball_eq] at hpre; rw [← hpre]
      refine setIntegral_congr_fun
        (isOpen_lt (by fun_prop : Continuous fun y : Space => dotProduct y y) continuous_const).measurableSet
        fun w _ => ?_
      rw [← he_c, ← map_sub, he_coul]
    rw [hsub_int]
    have hlin_comm : ∫ w in eucBall R, e (coulomb (![0, 0, c] - w)) =
        e (∫ w in eucBall R, coulomb (![0, 0, c] - w)) :=
      (e.toLinearMap.toContinuousLinearMap).integral_comp_comm
        (integrableOn_coulomb_sub_eucBall hR ![0, 0, c] (by
          unfold eucNorm; simp [dotProduct, Fin.sum_univ_three, ← sq, Real.sqrt_sq hcp.le, hp.le]))
    rw [hlin_comm, haxis c hcp.le hp, map_smul, he_c]
set_option maxHeartbeats 600000 in
lemma windingNum_integral_eq_volume {m : ℕ} (T : Fin m → Tri) {R : ℝ} (hR : 0 < R)
    (hinside : ∀ i : Fin m, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → eucNorm ((T i).param s t) < R) :
    ∫ y in eucBall R, windingNum T y =
      (1 / 6 : ℝ) * ∑ i : Fin m, dotProduct (T i).a (crossProduct (T i).b (T i).c) := by
  let Δ : Set (Fin 2 → ℝ) := {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}
  have hΔ_meas : MeasurableSet Δ :=
    (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
        (measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const))
  have hΔ_vol : volume Δ = ENNReal.ofReal (1 / 2) := by
    let Δ' : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (1 - p.1)}
    have hΔ'_eq : Δ' = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
      ext ⟨x, y⟩; simp only [Δ', mem_ofPred_eq, mem_Icc]
      exact ⟨fun ⟨⟨a, _⟩, ⟨c, d⟩⟩ => ⟨a, c, by linarith⟩,
        fun ⟨a, b, c⟩ => ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩⟩
    have hΔ'_m : MeasurableSet Δ' := by
      rw [hΔ'_eq]
      exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
    have heq_v : volume Δ = volume Δ' := by
      have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
      rw [← hmp.measure_preimage hΔ'_m.nullMeasurableSet]
      congr 1; ext q; simp only [mem_preimage, hΔ'_eq, mem_ofPred_eq, Δ, MeasurableEquiv.finTwoArrow_apply]
    rw [heq_v, Measure.volume_eq_prod, Measure.prod_apply hΔ'_m]
    have hslice_eq : ∀ x : ℝ, (Prod.mk x ⁻¹' Δ') = if x ∈ Icc 0 1 then Icc 0 (1 - x) else ∅ :=
      fun x => by
        ext y; by_cases hx : x ∈ Icc 0 1
        · simp only [mem_preimage, Δ', mem_ofPred_eq, if_pos hx]; exact and_iff_right hx
        · simp only [mem_preimage, Δ', mem_ofPred_eq, if_neg hx, mem_empty_iff_false, iff_false]
          rintro ⟨h1, _⟩; exact hx h1
    simp_rw [hslice_eq]
    have : ∫⁻ x : ℝ, volume (if x ∈ Icc 0 1 then Icc 0 (1 - x) else ∅) =
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 - x) := by
      rw [← lintegral_indicator measurableSet_Icc]
      congr 1; ext x; by_cases hx : x ∈ Icc 0 1 <;> simp [hx, Real.volume_Icc]
    rw [this, ← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => 1 - x)
      ((continuous_const.sub continuous_id).integrableOn_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => sub_nonneg.mpr hx.2)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have htri_int : ∀ i : Fin m,
      IntegrableOn (fun y : Space => solidAngle (T i) y) (eucBall R) ∧
      ∫ y in eucBall R, solidAngle (T i) y =
        (4 * Real.pi / 6 : ℝ) * dotProduct (T i).a (crossProduct (T i).b (T i).c) := by
    intro i
    let F : (Fin 2 → ℝ) × Space → ℝ := fun ⟨q, y⟩ =>
      dotProduct (coulomb ((T i).param (q 0) (q 1) - y)) (T i).normal
    have hF_meas : AEStronglyMeasurable F ((volume.restrict Δ).prod (volume.restrict (eucBall R))) := by
      have hcomp_c : ContinuousOn F {p : (Fin 2 → ℝ) × Space | (T i).param (p.1 0) (p.1 1) ≠ p.2} := by
        intro p hp
        have hparam : Continuous (fun p : (Fin 2 → ℝ) × Space => (T i).param (p.1 0) (p.1 1) - p.2) := by
          unfold Tri.param; fun_prop
        have hcoul : ContinuousWithinAt (fun p : (Fin 2 → ℝ) × Space =>
            coulomb ((T i).param (p.1 0) (p.1 1) - p.2))
            {p : (Fin 2 → ℝ) × Space | (T i).param (p.1 0) (p.1 1) ≠ p.2} p :=
          continuousOn_coulomb.comp hparam.continuousOn (fun _ h => sub_ne_zero.mpr h) p hp
        change ContinuousWithinAt (fun p : (Fin 2 → ℝ) × Space =>
          ∑ k : Fin 3, coulomb ((T i).param (p.1 0) (p.1 1) - p.2) k * (T i).normal k) _ p
        simp_rw [Fin.sum_univ_three]
        exact ((((continuous_apply 0).continuousAt.comp_continuousWithinAt hcoul).mul continuousWithinAt_const).add
          (((continuous_apply 1).continuousAt.comp_continuousWithinAt hcoul).mul continuousWithinAt_const)).add
          (((continuous_apply 2).continuousAt.comp_continuousWithinAt hcoul).mul continuousWithinAt_const)
      have hnull : ((volume.restrict Δ).prod (volume.restrict (eucBall R)))
          {p : (Fin 2 → ℝ) × Space | (T i).param (p.1 0) (p.1 1) = p.2} = 0 := by
        rw [Measure.prod_apply (isClosed_eq (by unfold Tri.param; fun_prop) continuous_snd).measurableSet]
        have : ∀ q : Fin 2 → ℝ,
            (volume.restrict (eucBall R)) {y | (T i).param (q 0) (q 1) = y} = 0 := fun q => by
          refine measure_mono_null (fun y (hy : (T i).param (q 0) (q 1) = y) => hy.symm) ?_
          have h0 : volume ({(T i).param (q 0) (q 1)} : Set Space) = 0 := by simp
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le
        simp [this]
      let good : Set ((Fin 2 → ℝ) × Space) := {p | (T i).param (p.1 0) (p.1 1) ≠ p.2}
      have hgood_m : MeasurableSet good :=
        (isOpen_ne_fun (by unfold Tri.param; fun_prop) continuous_snd).measurableSet
      have hres_eq : ((volume.restrict Δ).prod (volume.restrict (eucBall R))).restrict good =
          (volume.restrict Δ).prod (volume.restrict (eucBall R)) :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa [good] using hnull))
      rw [← hres_eq]
      exact hcomp_c.aestronglyMeasurable hgood_m
    have hF_int : Integrable F ((volume.restrict Δ).prod (volume.restrict (eucBall R))) := by
      refine ⟨hF_meas, ?_⟩
      change ∫⁻ p, ‖F p‖ₑ ∂((volume.restrict Δ).prod (volume.restrict (eucBall R))) < ⊤
      rw [lintegral_prod _ hF_meas.enorm]
      have hbound : ∀ q ∈ Δ,
          ∫⁻ y in eucBall R, ‖F (q, y)‖ₑ ≤
            ENNReal.ofReal (eucNorm (T i).normal * (32 * Real.pi / 3 * (2 * R))) := by
        intro q hq
        have hqp : eucNorm ((T i).param (q 0) (q 1)) < R := hinside i (q 0) (q 1) hq.1 hq.2.1 hq.2.2
        have hsub : (fun y : Space => (T i).param (q 0) (q 1) - y) '' eucBall R ⊆ eucBall (2 * R) := by
          rintro _ ⟨y, hy, rfl⟩
          have hyR : eucNorm y < R := by
            have := Real.sqrt_lt_sqrt (dotProduct_self_nonneg y) hy
            rwa [Real.sqrt_sq hR.le] at this
          show dotProduct _ _ < (2 * R) ^ 2; rw [← eucNorm_sq]
          have hle : eucNorm ((T i).param (q 0) (q 1) - y) < 2 * R := by
            have : (T i).param (q 0) (q 1) - y = (T i).param (q 0) (q 1) + (-1 : ℝ) • y := by ext j; simp; ring
            nth_rw 1 [this]
            calc _ ≤ eucNorm ((T i).param (q 0) (q 1)) + eucNorm ((-1 : ℝ) • y) := eucNorm_add_le _ _
              _ = eucNorm ((T i).param (q 0) (q 1)) + eucNorm y := by rw [eucNorm_smul]; simp
              _ < R + R := by linarith
              _ = 2 * R := by ring
          exact pow_lt_pow_left₀ hle (eucNorm_nonneg _) (by norm_num)
        calc ∫⁻ y in eucBall R, ‖F (q, y)‖ₑ
            ≤ ∫⁻ y in eucBall R,
                ENNReal.ofReal (eucNorm (T i).normal * (eucNorm ((T i).param (q 0) (q 1) - y) ^ 2)⁻¹) := by
              refine lintegral_mono_ae ?_
              have hnull_y : (volume.restrict (eucBall R)) {y | ¬ y ≠ (T i).param (q 0) (q 1)} = 0 := by
                simp only [not_not]
                exact le_antisymm ((Measure.restrict_apply_le _ _).trans
                  (by simp : volume ({(T i).param (q 0) (q 1)} : Set Space) = 0).le) bot_le
              filter_upwards [ae_iff.mpr hnull_y] with y hy
              rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              calc |dotProduct (coulomb ((T i).param (q 0) (q 1) - y)) (T i).normal|
                  ≤ eucNorm (coulomb ((T i).param (q 0) (q 1) - y)) * eucNorm (T i).normal := abs_dotProduct_le _ _
                _ = eucNorm (T i).normal * (eucNorm ((T i).param (q 0) (q 1) - y) ^ 2)⁻¹ := by
                    rw [eucNorm_coulomb (sub_ne_zero.mpr (Ne.symm hy)), mul_comm]
          _ = ENNReal.ofReal (eucNorm (T i).normal) *
              ∫⁻ y in eucBall R, ENNReal.ofReal (eucNorm ((T i).param (q 0) (q 1) - y) ^ 2)⁻¹ := by
              simp_rw [ENNReal.ofReal_mul (eucNorm_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ ≤ ENNReal.ofReal (eucNorm (T i).normal) *
              ∫⁻ z in eucBall (2 * R), ENNReal.ofReal (eucNorm z ^ 2)⁻¹ := by
              refine mul_le_mul_right ?_ _
              have hmp := Measure.measurePreserving_sub_left volume ((T i).param (q 0) (q 1))
              calc _ ≤ ∫⁻ y in (fun y => (T i).param (q 0) (q 1) - y) ⁻¹' eucBall (2 * R),
                    ENNReal.ofReal (eucNorm ((T i).param (q 0) (q 1) - y) ^ 2)⁻¹ :=
                  lintegral_mono_set (fun y hy => hsub ⟨y, hy, rfl⟩)
                _ = _ := by
                  have hmap := setLIntegral_map
                    (μ := volume) (f := fun z : Space => ENNReal.ofReal (eucNorm z ^ 2)⁻¹)
                    (g := fun y : Space => (T i).param (q 0) (q 1) - y) (s := eucBall (2 * R))
                    (isOpen_lt (by fun_prop : Continuous fun z : Space => dotProduct z z)
                      continuous_const).measurableSet
                    (ENNReal.measurable_ofReal.comp
                      (((continuous_iff_continuousAt.mpr continuousAt_eucNorm).measurable.pow_const 2).inv))
                    (continuous_const.sub continuous_id).measurable
                  rw [hmp.map_eq] at hmap
                  exact hmap.symm
          _ ≤ ENNReal.ofReal (eucNorm (T i).normal) * ENNReal.ofReal (32 * Real.pi / 3 * (2 * R)) :=
              mul_le_mul_right (lintegral_inv_eucNorm_sq_eucBall (by linarith)) _
          _ = ENNReal.ofReal (eucNorm (T i).normal * (32 * Real.pi / 3 * (2 * R))) := by
              rw [← ENNReal.ofReal_mul (eucNorm_nonneg _)]
      calc ∫⁻ q in Δ, ∫⁻ y in eucBall R, ‖F (q, y)‖ₑ
          ≤ ∫⁻ _ in Δ, ENNReal.ofReal (eucNorm (T i).normal * (32 * Real.pi / 3 * (2 * R))) :=
            setLIntegral_mono' hΔ_meas hbound
        _ = ENNReal.ofReal (eucNorm (T i).normal * (32 * Real.pi / 3 * (2 * R))) * volume Δ := by
            rw [setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [hΔ_vol]; exact ENNReal.ofReal_lt_top)
    have hsa_ae : (fun y : Space => solidAngle (T i) y) =ᵐ[volume.restrict (eucBall R)]
        fun y => ∫ q in Δ, F (q, y) := by
      have hbad : volume (T i).toSet = 0 := (T i).volume_toSet_eq_zero
      have hae : ∀ᵐ y ∂volume.restrict (eucBall R), y ∉ (T i).toSet := by
        rw [ae_iff]; simp only [not_not]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans hbad.le) bot_le
      filter_upwards [hae] with y hy
      unfold solidAngle
      have hcont_q : ContinuousOn (fun q : Fin 2 → ℝ => F (q, y)) Δ := by
        intro q hq
        have hparam : Continuous (fun q : Fin 2 → ℝ => (T i).param (q 0) (q 1) - y) := by
          unfold Tri.param; fun_prop
        have hcoul : ContinuousWithinAt (fun q : Fin 2 → ℝ =>
            coulomb ((T i).param (q 0) (q 1) - y)) Δ q :=
          continuousOn_coulomb.comp hparam.continuousOn
            (fun q' hq' => sub_ne_zero.mpr fun heq => hy ⟨q' 0, q' 1, hq'.1, hq'.2.1, hq'.2.2, heq.symm⟩) q hq
        change ContinuousWithinAt (fun q : Fin 2 → ℝ =>
          ∑ k : Fin 3, coulomb ((T i).param (q 0) (q 1) - y) k * (T i).normal k) Δ q
        simp_rw [Fin.sum_univ_three]
        exact ((((continuous_apply 0).continuousAt.comp_continuousWithinAt hcoul).mul continuousWithinAt_const).add
          (((continuous_apply 1).continuousAt.comp_continuousWithinAt hcoul).mul continuousWithinAt_const)).add
          (((continuous_apply 2).continuousAt.comp_continuousWithinAt hcoul).mul continuousWithinAt_const)
      have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
      have hq_eq : ∀ q : Fin 2 → ℝ, ![q 0, q 1] = q := fun q => funext fun j => by fin_cases j <;> rfl
      have hemb := hmp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
        (fun p : ℝ × ℝ => F (![p.1, p.2], y))
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
      change ∫ q in Δ, F (![q 0, q 1], y) = _ at hemb
      simp_rw [hq_eq] at hemb
      rw [hemb]
      have hpre : MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} = Δ := by
        ext q; rfl
      have hΔ_prod_int : IntegrableOn (fun p : ℝ × ℝ => F (![p.1, p.2], y))
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
        have hcomp : IsCompact Δ :=
          (isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
            (isClosed_Ici.preimage (continuous_apply 0) |>.inter
              ((isClosed_Ici.preimage (continuous_apply 1)).inter
                (isClosed_Iic.preimage ((continuous_apply 0).add (continuous_apply 1)))))
            (fun q hq j _ => by
              have hq0 : 0 ≤ q 0 := hq.1
              have hq1 : 0 ≤ q 1 := hq.2.1
              have hq01 : q 0 + q 1 ≤ 1 := hq.2.2
              fin_cases j
              · exact ⟨by simpa using hq0, by simp; linarith⟩
              · exact ⟨by simpa using hq1, by simp; linarith⟩)
        have hΔ_int : IntegrableOn (fun q : Fin 2 → ℝ => F (q, y)) Δ volume :=
          hcont_q.integrableOn_compact hcomp
        exact (hmp.integrableOn_comp_preimage MeasurableEquiv.finTwoArrow.measurableEmbedding).mp
          (hΔ_int.congr_fun (fun q _ => by
            dsimp only [Function.comp_apply]
            have h1 : (MeasurableEquiv.finTwoArrow q).1 = q 0 := rfl
            have h2 : (MeasurableEquiv.finTwoArrow q).2 = q 1 := rfl
            rw [h1, h2, hq_eq q]) hΔ_meas)
      let Δp : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
      have hΔp_m : MeasurableSet Δp :=
        (measurableSet_le measurable_const measurable_fst).inter
          ((measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
      have hΔp_int : Integrable (Δp.indicator fun p : ℝ × ℝ => F (![p.1, p.2], y)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hΔ_prod_int.integrable_indicator hΔp_m
      rw [← integral_indicator hΔp_m, Measure.volume_eq_prod, integral_prod _ hΔp_int]
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hs, intervalIntegral.integral_of_le (by linarith [hs.2]),
          ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        congr 1; ext t
        by_cases ht : t ∈ Icc (0 : ℝ) (1 - s)
        · rw [Set.indicator_of_mem ht,
            Set.indicator_of_mem (show (s, t) ∈ Δp from ⟨hs.1, ht.1, by linarith [ht.2]⟩)]
          rfl
        · rw [Set.indicator_of_notMem ht,
            Set.indicator_of_notMem (show (s, t) ∉ Δp from fun h => ht ⟨h.2.1, by linarith [h.2.2]⟩)]
      · rw [Set.indicator_of_notMem hs]
        have hz0 : ∀ t : ℝ, Δp.indicator (fun p : ℝ × ℝ => F (![p.1, p.2], y)) (s, t) = 0 :=
          fun t => Set.indicator_of_notMem (fun h => hs ⟨h.1, by linarith [h.2.1, h.2.2]⟩) _
        simp_rw [hz0]; simp
    refine ⟨(hF_int.integral_prod_right).congr hsa_ae.symm, ?_⟩
    rw [integral_congr_ae hsa_ae, ← MeasureTheory.integral_integral_swap hF_int]
    have hinner : ∀ q ∈ Δ, ∫ y in eucBall R, F (q, y) =
        (4 * Real.pi / 3 : ℝ) * dotProduct (T i).a (T i).normal := by
      intro q hq
      have hqp : eucNorm ((T i).param (q 0) (q 1)) < R := hinside i (q 0) (q 1) hq.1 hq.2.1 hq.2.2
      have hlin : ∫ y in eucBall R, dotProduct (coulomb ((T i).param (q 0) (q 1) - y)) (T i).normal =
          dotProduct (∫ y in eucBall R, coulomb ((T i).param (q 0) (q 1) - y)) (T i).normal := by
        have hint_q := integrableOn_coulomb_sub_eucBall hR ((T i).param (q 0) (q 1)) hqp.le
        have hpk : ∀ k : Fin 3, IntegrableOn (fun y : Space => coulomb ((T i).param (q 0) (q 1) - y) k * (T i).normal k) (eucBall R) :=
          fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).integrable_comp hint_q).mul_const _
        have hck : ∀ k : Fin 3, (∫ y in eucBall R, coulomb ((T i).param (q 0) (q 1) - y) k) =
            (∫ y in eucBall R, coulomb ((T i).param (q 0) (q 1) - y)) k :=
          fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).integral_comp_comm hint_q
        simp only [dotProduct, Fin.sum_univ_three]
        rw [integral_add (f := fun y : Space => coulomb ((T i).param (q 0) (q 1) - y) 0 * (T i).normal 0 +
            coulomb ((T i).param (q 0) (q 1) - y) 1 * (T i).normal 1)
            (g := fun y : Space => coulomb ((T i).param (q 0) (q 1) - y) 2 * (T i).normal 2)
            ((hpk 0).add (hpk 1)) (hpk 2),
          integral_add (hpk 0) (hpk 1),
          integral_mul_const, integral_mul_const, integral_mul_const, hck 0, hck 1, hck 2]
      rw [hlin, newton_shell hR _ hqp, smul_dotProduct, smul_eq_mul]
      congr 1
      have h1 : dotProduct (T i).e1 (T i).normal = 0 := by
        simp [Tri.normal, crossProduct, dotProduct, Fin.sum_univ_three]; ring
      have h2 : dotProduct (T i).e2 (T i).normal = 0 := by
        simp [Tri.normal, crossProduct, dotProduct, Fin.sum_univ_three]; ring
      simp [Tri.param, add_dotProduct, smul_dotProduct, h1, h2]
    rw [setIntegral_congr_fun hΔ_meas hinner, setIntegral_const, smul_eq_mul,
      Measure.real, hΔ_vol, ENNReal.toReal_ofReal (by norm_num)]
    have hdet : dotProduct (T i).a (T i).normal = dotProduct (T i).a (crossProduct (T i).b (T i).c) := by
      simp [Tri.normal, Tri.e1, Tri.e2, crossProduct, dotProduct, Fin.sum_univ_three]; ring
    rw [hdet]; ring
  unfold windingNum
  rw [integral_const_mul, integral_finset_sum _ fun i _ => (htri_int i).1]
  have hsum : ∑ i : Fin m, ∫ y in eucBall R, solidAngle (T i) y =
      ∑ i : Fin m, (4 * Real.pi / 6 : ℝ) * dotProduct (T i).a (crossProduct (T i).b (T i).c) :=
    Finset.sum_congr rfl fun i _ => (htri_int i).2
  rw [hsum, ← Finset.mul_sum]
  field_simp [Real.pi_ne_zero]
open scoped Classical in
theorem windingNum_polyhedral_isoperimetric {m : ℕ} (T : Fin m → Tri) (hclosed : IsClosedMesh T) :
    ((1 / 6 : ℝ) * ∑ i : Fin m, dotProduct (T i).a (crossProduct (T i).b (T i).c)) ^ 2 ≤
      (∑ i : Fin m, (T i).area) ^ 3 / (36 * Real.pi) := by
  let R : ℝ := 1 + ∑ i : Fin m, (eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c)
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ i : Fin m, (eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c) :=
      Finset.sum_nonneg fun i _ => by linarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
    linarith
  have hinside : ∀ i : Fin m, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      eucNorm ((T i).param s t) < R := by
    intro i s t hs ht hst
    have hcvx : (T i).param s t = (1 - s - t) • (T i).a + s • (T i).b + t • (T i).c := by
      ext j; simp [Tri.param, Tri.e1, Tri.e2]; ring
    rw [hcvx]
    have htri : eucNorm ((1 - s - t) • (T i).a + s • (T i).b + t • (T i).c) ≤
        (1 - s - t) * eucNorm (T i).a + s * eucNorm (T i).b + t * eucNorm (T i).c := by
      calc _ ≤ eucNorm ((1 - s - t) • (T i).a + s • (T i).b) + eucNorm (t • (T i).c) := eucNorm_add_le _ _
        _ ≤ eucNorm ((1 - s - t) • (T i).a) + eucNorm (s • (T i).b) + eucNorm (t • (T i).c) := by
            linarith [eucNorm_add_le ((1 - s - t) • (T i).a) (s • (T i).b)]
        _ = (1 - s - t) * eucNorm (T i).a + s * eucNorm (T i).b + t * eucNorm (T i).c := by
            simp [eucNorm_smul, abs_of_nonneg hs, abs_of_nonneg ht,
              abs_of_nonneg (by linarith : 0 ≤ 1 - s - t)]
    have hsum_i : eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c ≤
        ∑ j : Fin m, (eucNorm (T j).a + eucNorm (T j).b + eucNorm (T j).c) :=
      Finset.single_le_sum (f := fun j : Fin m => eucNorm (T j).a + eucNorm (T j).b + eucNorm (T j).c)
        (fun j _ => by linarith [eucNorm_nonneg (T j).a, eucNorm_nonneg (T j).b, eucNorm_nonneg (T j).c])
        (Finset.mem_univ i)
    have h1 : (1 - s - t) * eucNorm (T i).a + s * eucNorm (T i).b + t * eucNorm (T i).c ≤
        eucNorm (T i).a + eucNorm (T i).b + eucNorm (T i).c := by
      nlinarith [eucNorm_nonneg (T i).a, eucNorm_nonneg (T i).b, eucNorm_nonneg (T i).c]
    linarith
  let w : Space → ℤ := fun x =>
    if hx : x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ then
      Classical.choose (windingNum_int_and_bound hclosed x hx)
    else 0
  have hw_eq : ∀ x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ, windingNum T x = (w x : ℝ) := fun x hx => by
    dsimp [w]; rw [dif_pos hx]; exact (Classical.choose_spec (windingNum_int_and_bound hclosed x hx)).1
  have hw_bd : ∀ x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ, (w x).natAbs ≤ m := fun x hx => by
    dsimp [w]; rw [dif_pos hx]; exact (Classical.choose_spec (windingNum_int_and_bound hclosed x hx)).2
  have hw_loc : ∀ x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ,
      ∃ δ > 0, ∀ y : Space, eucNorm (y - x) < δ → w y = w x := by
    intro x hx
    obtain ⟨δ₁, hδ₁, hloc⟩ := windingNum_locally_constant hclosed x hx
    have hU_open : IsOpen (⋃ i : Fin m, (T i).toSet)ᶜ :=
      (isCompact_iUnion fun i : Fin m => (T i).toSet_isCompact).isClosed.isOpen_compl
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    let δ := min δ₁ (ρ / 2)
    refine ⟨δ, lt_min hδ₁ (by linarith), fun y hy => ?_⟩
    have hyU : y ∈ (⋃ i : Fin m, (T i).toSet)ᶜ := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖y - x‖ ≤ eucNorm (y - x) := pi_norm_le_eucNorm _
        _ < δ := hy
        _ ≤ ρ / 2 := min_le_right _ _
        _ < ρ := by linarith)
    have hcast : (w y : ℝ) = (w x : ℝ) := by
      calc (w y : ℝ) = windingNum T y := (hw_eq y hyU).symm
        _ = windingNum T x := hloc y (hy.trans_le (min_le_left _ _))
        _ = (w x : ℝ) := hw_eq x hx
    exact_mod_cast hcast
  have hw_supp : ∀ x ∈ (⋃ i : Fin m, (T i).toSet)ᶜ, R < eucNorm x → w x = 0 := by
    intro x hx hxR
    let ext_set : Set Space := {y : Space | R < eucNorm y}
    have hsub_U : ext_set ⊆ (⋃ i : Fin m, (T i).toSet)ᶜ := by
      intro y hy hm
      obtain ⟨i, s, t, hs, ht, hst, hye⟩ := mem_iUnion.mp hm
      have := hinside i s t hs ht hst
      change R < eucNorm y at hy
      have hpt_eq : (T i).param s t = y := hye.symm
      exact not_lt_of_ge (by rw [hpt_eq]; exact hy.le) this
    have hpre : IsPreconnected ext_set := by
      refine (IsPathConnected.isConnected ⟨![2 * R, 0, 0], by
        show R < eucNorm ![2 * R, 0, 0]
        unfold eucNorm; simp [dotProduct, Fin.sum_univ_three, ← sq, Real.sqrt_sq (by linarith : 0 ≤ 2 * R)]; linarith,
        fun y hy => ?_⟩).isPreconnected
      let M := max (eucNorm y) (2 * R)
      have hM : R < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      let u0 : Space := ![2 * R, 0, 0]
      let p : Space := if dotProduct y ![1, 0, 0] ≥ 0 then ![0, 2 * R, 0] else ![0, -2 * R, 0]
      have hrad : ∀ z : Space, R < eucNorm z → ∀ t : ℝ, 1 ≤ t → R < eucNorm (t • z) := fun z hz t ht => by
        rw [eucNorm_smul, abs_of_pos (by linarith)]; nlinarith
      let e0 : Space := ![1, 0, 0]
      have he0 : dotProduct e0 e0 = 1 := by simp [e0, dotProduct, Fin.sum_univ_three]
      have hy_pos : 0 < eucNorm y := lt_trans hR_pos hy
      let y_u : Space := (eucNorm y)⁻¹ • y
      have hy_u : dotProduct y_u y_u = 1 := by
        have : eucNorm y_u = 1 := by
          rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
        rw [← eucNorm_sq, this]; norm_num
      let v : Space := (orthoFrame y_u hy_u).1
      have hv1 : dotProduct v v = 1 := (orthoFrame_props hy_u).1
      have hvy : dotProduct v y_u = 0 := by rw [dotProduct_comm]; exact (orthoFrame_props hy_u).2.2.2.1
      let v' : Space := if 0 ≤ v 0 then v else -v
      have hv'1 : dotProduct v' v' = 1 := by dsimp [v']; split_ifs <;> simp [dotProduct_neg, hv1]
      have hv'y : dotProduct v' y = 0 := by
        have h0 : dotProduct v y = 0 := by
          have := congrArg (eucNorm y * ·) hvy
          simp only [y_u, dotProduct_smul, smul_eq_mul, mul_zero] at this
          rw [← mul_assoc, mul_inv_cancel₀ hy_pos.ne', one_mul] at this; exact this
        dsimp [v']; split_ifs <;> simp [neg_dotProduct, h0]
      have hv'0 : 0 ≤ v' 0 := by
        by_cases h : 0 ≤ v 0
        · simp [v', h]
        · simp [v', h]; linarith
      let seg_ok : ∀ a b : Space, (∀ t ∈ Icc (0 : ℝ) 1, R < eucNorm ((1 - t) • a + t • b)) →
          JoinedIn ext_set a b := fun a b hok =>
        ⟨⟨⟨fun t => (1 - t.val) • a + t.val • b,
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)⟩,
          by simp, by simp⟩, fun t => hok t.val t.property⟩
      have hJ1 : JoinedIn ext_set u0 (2 * R • v') := seg_ok _ _ fun t ht => by
        show R < eucNorm ((1 - t) • u0 + t • (2 * R • v'))
        have hsq : eucNorm ((1 - t) • u0 + t • (2 * R • v')) ^ 2 =
            4 * R ^ 2 * ((1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * v' 0) := by
          rw [show (1 - t) • u0 + t • (2 * R • v') = (1 - t) • u0 + (t * (2 * R)) • v' by
            ext j; simp; ring, eucNorm_sq]
          have hduv : dotProduct u0 v' = 2 * R * v' 0 := by simp [u0, dotProduct, Fin.sum_univ_three]
          have hdvu : dotProduct v' u0 = 2 * R * v' 0 := by rw [dotProduct_comm]; exact hduv
          have hduu : dotProduct u0 u0 = 4 * R ^ 2 := by simp [u0, dotProduct, Fin.sum_univ_three]; ring
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            hv'1, hduv, hdvu, hduu]
          ring
        have hmin : (1 / 2 : ℝ) ≤ (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
        have hterm : 0 ≤ 2 * t * (1 - t) * v' 0 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (by linarith [ht.2])) hv'0
        have hge : 2 * R ^ 2 ≤ eucNorm ((1 - t) • u0 + t • (2 * R • v')) ^ 2 := by
          rw [hsq]; nlinarith [sq_nonneg R, hmin, hterm]
        nlinarith [eucNorm_nonneg ((1 - t) • u0 + t • (2 * R • v'))]
      have hJ2 : JoinedIn ext_set (2 * R • v') (y + 2 * R • v') := seg_ok _ _ fun t ht => by
        show R < eucNorm ((1 - t) • (2 * R • v') + t • (y + 2 * R • v'))
        have hsq : eucNorm ((1 - t) • (2 * R • v') + t • (y + 2 * R • v')) ^ 2 =
            t ^ 2 * eucNorm y ^ 2 + 4 * R ^ 2 := by
          rw [show (1 - t) • (2 * R • v') + t • (y + 2 * R • v') = t • y + (2 * R) • v' by
            ext j; simp; ring, eucNorm_sq]
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            hv'1, hv'y, dotProduct_comm y v', ← eucNorm_sq]
          ring
        nlinarith [sq_nonneg (t * eucNorm y), sq_nonneg R,
          eucNorm_nonneg ((1 - t) • (2 * R • v') + t • (y + 2 * R • v'))]
      have hJ3 : JoinedIn ext_set (y + 2 * R • v') y := seg_ok _ _ fun t ht => by
        show R < eucNorm ((1 - t) • (y + 2 * R • v') + t • y)
        have hsq : eucNorm ((1 - t) • (y + 2 * R • v') + t • y) ^ 2 =
            eucNorm y ^ 2 + (1 - t) ^ 2 * (4 * R ^ 2) := by
          rw [show (1 - t) • (y + 2 * R • v') + t • y = y + (2 * R * (1 - t)) • v' by
            ext j; simp; ring, eucNorm_sq]
          simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            hv'1, hv'y, dotProduct_comm y v', ← eucNorm_sq]
          ring
        have hylt : R ^ 2 < eucNorm y ^ 2 := pow_lt_pow_left₀ hy hR_pos.le (by norm_num)
        nlinarith [sq_nonneg (1 - t), sq_nonneg R,
          eucNorm_nonneg ((1 - t) • (y + 2 * R • v') + t • y)]
      exact (hJ1.trans hJ2).trans hJ3
    obtain ⟨R1, _, hR1⟩ := windingNum_tendsto_zero T (1 / 2) (by norm_num)
    let big : Space := ![max R R1 + 1, 0, 0]
    have hbig_n : eucNorm big = max R R1 + 1 := by
      unfold eucNorm; simp [big, dotProduct, Fin.sum_univ_three, ← sq,
        Real.sqrt_sq (by linarith [le_max_left R R1] : 0 ≤ max R R1 + 1)]
    have hbig_ext : big ∈ ext_set := by change R < eucNorm big; rw [hbig_n]; linarith [le_max_left R R1]
    have heq_big : windingNum T x = windingNum T big :=
      loc_const_eq_on (windingNum T) ext_set hpre
        (fun y hy => by
          obtain ⟨ρ, hρ, hloc⟩ := windingNum_locally_constant hclosed y (hsub_U hy)
          refine ⟨ρ / 3, by linarith, fun z _ hz => hloc z ?_⟩
          rw [dist_eq_norm] at hz
          have hle := eucNorm_le_two_pi_norm (z - y)
          linarith [norm_nonneg (z - y)])
        hxR hbig_ext
    have hsmall : |windingNum T big| < 1 / 2 :=
      hR1 big (by rw [hbig_n]; linarith [le_max_right R R1])
    rw [hw_eq x hx] at heq_big
    rw [← heq_big] at hsmall
    have h1 : |(w x : ℝ)| < 1 := by linarith
    rw [← Int.cast_abs] at h1
    have h2 : |w x| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp h2
  have hw_jump : ∀ i₀ : Fin m, (T i₀).normal ≠ 0 →
      ∀ p : Space, dotProduct (p - (T i₀).a) (T i₀).unitN = 0 →
        (∀ i : Fin m, p ∉ (T i).edgeSet) →
        (∀ j : Fin m, (T j).normal ≠ 0 → crossProduct (T i₀).unitN (T j).unitN = 0 →
          dotProduct (p - (T j).a) (T j).unitN = 0 → dotProduct ((T j).a - (T i₀).a) (T i₀).unitN = 0) →
        (∀ j : Fin m, (T j).normal ≠ 0 → crossProduct (T i₀).unitN (T j).unitN ≠ 0 →
          dotProduct (p - (T j).a) (T j).unitN ≠ 0) →
        ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          p + δ • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ ∧
          p - δ • (T i₀).unitN ∈ (⋃ i : Fin m, (T i).toSet)ᶜ ∧
          |(w (p + δ • (T i₀).unitN) : ℝ) - (w (p - δ • (T i₀).unitN) : ℝ)| ≤
            ((Finset.univ.filter fun i : Fin m => p ∈ (T i).toSet).card : ℝ) := by
    intro i₀ hind p hp hne hco htr
    obtain ⟨jmp, hjmp_bd, δ₀, hδ₀, hjp⟩ := windingNum_jump_eq hclosed i₀ hind p hp hne hco htr
    refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hjp δ hδ
    refine ⟨h1, h2, ?_⟩
    rw [← hw_eq _ h1, ← hw_eq _ h2, h3, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hjmp_bd
  have hpi := polyhedral_isoperimetric T w R hR_pos.le m hw_loc hw_supp hw_bd hw_jump
  set S : Set Space := ⋃ i : Fin m, (T i).toSet
  set U : Set Space := Sᶜ
  have hS_null : volume S = 0 := measure_iUnion_null fun i => (T i).volume_toSet_eq_zero
  have hU_open : IsOpen U :=
    (isCompact_iUnion fun i : Fin m => (T i).toSet_isCompact).isClosed.isOpen_compl
  have hvol_eq : ∫ y in eucBall R, (w y : ℝ) =
      (1 / 6 : ℝ) * ∑ i : Fin m, dotProduct (T i).a (crossProduct (T i).b (T i).c) := by
    rw [← windingNum_integral_eq_volume T hR_pos hinside]
    refine integral_congr_ae ?_
    have hae_S : ∀ᵐ y ∂volume.restrict (eucBall R), y ∈ U := by
      rw [ae_iff]; simp only [U, mem_compl_iff, not_not]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans hS_null.le) bot_le
    filter_upwards [hae_S] with y hy
    exact (hw_eq y hy).symm
  have hlayer : |(∫ y in eucBall R, (w y : ℝ))| ≤
      ∑ k ∈ Finset.Icc 1 m,
        ((volume {x ∈ U | (k : ℤ) ≤ w x}).toReal +
         (volume {x ∈ U | w x ≤ -(k : ℤ)}).toReal) := by
    have hΩ_open : ∀ P : ℤ → Prop, IsOpen {x ∈ U | P (w x)} := fun P =>
      isOpen_iff_forall_mem_open.mpr fun x hx => by
        obtain ⟨δ₁, hδ₁, hloc⟩ := hw_loc x hx.1
        obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU_open x hx.1
        let δ := min (δ₁ / 3) (ρ / 2)
        refine ⟨Metric.ball x δ, fun y hy => ?_, Metric.isOpen_ball,
          Metric.mem_ball_self (lt_min (by linarith) (by linarith))⟩
        have hyn : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have hye : eucNorm (y - x) < δ₁ := by
          have hle := eucNorm_le_two_pi_norm (y - x)
          have h1 : δ ≤ δ₁ / 3 := min_le_left _ _
          linarith [norm_nonneg (y - x)]
        refine ⟨hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          exact hyn.trans_le ((min_le_right _ _).trans (by linarith))),
          by rw [hloc y hye]; exact hx.2⟩
    have hsub_ball : ∀ P : ℤ → Prop, (∀ z : ℤ, P z → z ≠ 0) →
        {x ∈ U | P (w x)} ⊆ Metric.closedBall 0 (R + 1) := by
      intro P hP x hx
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hgt : R < eucNorm x := by
        have h1 : ‖x‖ ≤ eucNorm x := pi_norm_le_eucNorm x
        linarith
      exact hP (w x) hx.2 (hw_supp x hx.1 hgt)
    have hpos_int : ∀ k ∈ Finset.Icc 1 m,
        IntegrableOn ({x ∈ U | (k : ℤ) ≤ w x}.indicator fun _ => (1 : ℝ)) (eucBall R) := fun k _ => by
      have hm_s : MeasurableSet {x ∈ U | (k : ℤ) ≤ w x} := (hΩ_open _).measurableSet
      refine (integrableOn_const (C := (1 : ℝ)) (hs := by
        rw [volume_eucBall hR_pos]; exact ENNReal.ofReal_ne_top)).mono'
        (aestronglyMeasurable_const.indicator hm_s) (ae_of_all _ fun x => ?_)
      by_cases h : x ∈ {x ∈ U | (k : ℤ) ≤ w x}
      · rw [Set.indicator_of_mem h]; norm_num
      · rw [Set.indicator_of_notMem h]; norm_num
    have hneg_int : ∀ k ∈ Finset.Icc 1 m,
        IntegrableOn ({x ∈ U | w x ≤ -(k : ℤ)}.indicator fun _ => (1 : ℝ)) (eucBall R) := fun k _ => by
      have hm_s : MeasurableSet {x ∈ U | w x ≤ -(k : ℤ)} := (hΩ_open fun z => z ≤ -(k : ℤ)).measurableSet
      refine (integrableOn_const (C := (1 : ℝ)) (hs := by
        rw [volume_eucBall hR_pos]; exact ENNReal.ofReal_ne_top)).mono'
        (aestronglyMeasurable_const.indicator hm_s) (ae_of_all _ fun x => ?_)
      by_cases h : x ∈ {x ∈ U | w x ≤ -(k : ℤ)}
      · rw [Set.indicator_of_mem h]; norm_num
      · rw [Set.indicator_of_notMem h]; norm_num
    have hpt : ∀ x ∈ U, |(w x : ℝ)| =
        ∑ k ∈ Finset.Icc 1 m,
          (({x ∈ U | (k : ℤ) ≤ w x}.indicator fun _ => (1 : ℝ)) x +
           ({x ∈ U | w x ≤ -(k : ℤ)}.indicator fun _ => (1 : ℝ)) x) := by
      intro x hx
      have hbd := hw_bd x hx
      have hsum_nat : ∀ n : ℕ, ∀ z : ℤ, z.natAbs ≤ n →
          (z.natAbs : ℝ) = ∑ k ∈ Finset.Icc 1 n,
            ((if (k : ℤ) ≤ z then (1 : ℝ) else 0) + (if z ≤ -(k : ℤ) then (1 : ℝ) else 0)) := by
        intro n z hz
        rw [Finset.sum_add_distrib]
        by_cases hpos : 0 ≤ z
        · have hneg_zero : ∑ k ∈ Finset.Icc 1 n, (if z ≤ -(k : ℤ) then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => if_neg (by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; omega)
          have hpos_eq : ∑ k ∈ Finset.Icc 1 n, (if (k : ℤ) ≤ z then (1 : ℝ) else 0) = (z.natAbs : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
            have : (Finset.Icc 1 n).filter (fun k : ℕ => (k : ℤ) ≤ z) = Finset.Icc 1 z.natAbs := by
              ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [this, Nat.card_Icc]; omega
          rw [hneg_zero, add_zero, hpos_eq]
        · have hpos_zero : ∑ k ∈ Finset.Icc 1 n, (if (k : ℤ) ≤ z then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun k hk => if_neg (by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; omega)
          have hneg_eq : ∑ k ∈ Finset.Icc 1 n, (if z ≤ -(k : ℤ) then (1 : ℝ) else 0) = (z.natAbs : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
            have : (Finset.Icc 1 n).filter (fun k : ℕ => z ≤ -(k : ℤ)) = Finset.Icc 1 z.natAbs := by
              ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
            rw [this, Nat.card_Icc]; omega
          rw [hpos_zero, zero_add, hneg_eq]
      rw [show |(w x : ℝ)| = ((w x).natAbs : ℝ) by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp, hsum_nat m (w x) hbd]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : (k : ℤ) ≤ w x <;> by_cases h2 : w x ≤ -(k : ℤ) <;>
        simp [Set.indicator, hx, h1, h2]
    have hnorm_bd : |(∫ y in eucBall R, (w y : ℝ))| ≤ ∫ y in eucBall R, |(w y : ℝ)| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => (w y : ℝ))
    have hae_eq : (fun y => |(w y : ℝ)|) =ᵐ[volume.restrict (eucBall R)]
        fun y => ∑ k ∈ Finset.Icc 1 m,
          (({x ∈ U | (k : ℤ) ≤ w x}.indicator fun _ => (1 : ℝ)) y +
           ({x ∈ U | w x ≤ -(k : ℤ)}.indicator fun _ => (1 : ℝ)) y) := by
      have hae_S : ∀ᵐ y ∂volume.restrict (eucBall R), y ∈ U := by
        rw [ae_iff]; simp only [U, mem_compl_iff, not_not]
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans hS_null.le) bot_le
      filter_upwards [hae_S] with y hy
      exact hpt y hy
    calc |(∫ y in eucBall R, (w y : ℝ))|
        ≤ ∫ y in eucBall R, |(w y : ℝ)| := hnorm_bd
      _ = ∫ y in eucBall R, ∑ k ∈ Finset.Icc 1 m,
            (({x ∈ U | (k : ℤ) ≤ w x}.indicator fun _ => (1 : ℝ)) y +
             ({x ∈ U | w x ≤ -(k : ℤ)}.indicator fun _ => (1 : ℝ)) y) := integral_congr_ae hae_eq
      _ = ∑ k ∈ Finset.Icc 1 m,
            ((∫ y in eucBall R, ({x ∈ U | (k : ℤ) ≤ w x}.indicator fun _ => (1 : ℝ)) y) +
             (∫ y in eucBall R, ({x ∈ U | w x ≤ -(k : ℤ)}.indicator fun _ => (1 : ℝ)) y)) := by
          rw [integral_finset_sum (s := Finset.Icc 1 m)
            (f := fun k y => ({x ∈ U | (k : ℤ) ≤ w x}.indicator fun _ => (1 : ℝ)) y +
              ({x ∈ U | w x ≤ -(k : ℤ)}.indicator fun _ => (1 : ℝ)) y)
            (fun k hk => (hpos_int k hk).add (hneg_int k hk))]
          refine Finset.sum_congr rfl fun k hk => integral_add (hpos_int k hk) (hneg_int k hk)
      _ ≤ ∑ k ∈ Finset.Icc 1 m,
            ((volume {x ∈ U | (k : ℤ) ≤ w x}).toReal +
             (volume {x ∈ U | w x ≤ -(k : ℤ)}).toReal) := by
          refine Finset.sum_le_sum fun k hk => add_le_add ?_ ?_
          · rw [setIntegral_indicator (hΩ_open fun z => (k : ℤ) ≤ z).measurableSet,
              setIntegral_const, smul_eq_mul, mul_one, Measure.real]
            exact ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono (hsub_ball (fun z => (k : ℤ) ≤ z) fun z hz => by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; omega))
              (isCompact_closedBall (0 : Space) (R + 1)).measure_lt_top).ne
              (measure_mono inter_subset_right)
          · rw [setIntegral_indicator (hΩ_open fun z => z ≤ -(k : ℤ)).measurableSet,
              setIntegral_const, smul_eq_mul, mul_one, Measure.real]
            exact ENNReal.toReal_mono (lt_of_le_of_lt (measure_mono (hsub_ball (fun z => z ≤ -(k : ℤ)) fun z hz => by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; omega))
              (isCompact_closedBall (0 : Space) (R + 1)).measure_lt_top).ne
              (measure_mono inter_subset_right)
  rw [← hvol_eq]
  calc (∫ y in eucBall R, (w y : ℝ)) ^ 2
      = |(∫ y in eucBall R, (w y : ℝ))| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ k ∈ Finset.Icc 1 m,
          ((volume {x ∈ U | (k : ℤ) ≤ w x}).toReal +
           (volume {x ∈ U | w x ≤ -(k : ℤ)}).toReal)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlayer 2
    _ ≤ (∑ i : Fin m, (T i).area) ^ 3 / (36 * Real.pi) := hpi
noncomputable def sphPt (θ φ : ℝ) : Space :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]
noncomputable def areaVec (u : Space → Space) (θ φ : ℝ) : Space :=
  crossProduct (deriv (fun t => u (sphPt t φ)) θ) (deriv (fun t => u (sphPt θ t)) φ)
noncomputable def surfArea (u : Space → Space) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), eucNorm (areaVec u θ φ)
noncomputable def algVol (u : Space → Space) : ℝ :=
  (1 / 3 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    dotProduct (u (sphPt θ φ)) (areaVec u θ φ)
private lemma sphPt_zero (φ : ℝ) : sphPt 0 φ = ![0, 0, 1] := by simp [sphPt]
private lemma sphPt_pi (φ : ℝ) : sphPt Real.pi φ = ![0, 0, -1] := by simp [sphPt]
private lemma sphPt_two_pi (θ : ℝ) : sphPt θ (2 * Real.pi) = sphPt θ 0 := by simp [sphPt]
private lemma contDiff_sphPt : ContDiff ℝ ∞ (fun p : ℝ × ℝ => sphPt p.1 p.2) := by
  rw [contDiff_pi]
  intro i; fin_cases i <;> simp only [sphPt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · exact Real.contDiff_cos.comp contDiff_fst
private lemma hasDerivAt_comp_fst {g : ℝ × ℝ → Space} (hg : Differentiable ℝ g) (θ φ : ℝ) :
    HasDerivAt (fun t => g (t, φ)) (fderiv ℝ g (θ, φ) (1, 0)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t, φ)) (1, 0) θ :=
    (hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ)
  exact (hg (θ, φ)).hasFDerivAt.comp_hasDerivAt θ h1
private lemma hasDerivAt_comp_snd {g : ℝ × ℝ → Space} (hg : Differentiable ℝ g) (θ φ : ℝ) :
    HasDerivAt (fun t => g (θ, t)) (fderiv ℝ g (θ, φ) (0, 1)) φ := by
  have h1 : HasDerivAt (fun t : ℝ => (θ, t)) (0, 1) φ :=
    (hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ)
  exact (hg (θ, φ)).hasFDerivAt.comp_hasDerivAt φ h1
private lemma eucNorm_sub_abs_le (x y : Space) : |eucNorm x - eucNorm y| ≤ eucNorm (x - y) := by
  rw [abs_le]
  have h1 : eucNorm x ≤ eucNorm y + eucNorm (x - y) := by
    have : x = y + (x - y) := by abel
    conv_lhs => rw [this]
    exact eucNorm_add_le y (x - y)
  have h2 : eucNorm y ≤ eucNorm x + eucNorm (x - y) := by
    have : y = x + (y - x) := by abel
    have hn : eucNorm (y - x) = eucNorm (x - y) := by
      have : y - x = (-1 : ℝ) • (x - y) := by ext i; simp
      rw [this, eucNorm_smul]; simp
    conv_lhs => rw [this]
    exact (eucNorm_add_le x (y - x)).trans_eq (by rw [hn])
  constructor <;> linarith
private lemma eucNorm_cross_mul_le (x y : Space) :
    eucNorm (crossProduct x y) ≤ eucNorm x * eucNorm y := by
  have hsq : eucNorm (crossProduct x y) ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
    calc eucNorm (crossProduct x y) ^ 2
        = dotProduct x x * dotProduct y y - dotProduct x y ^ 2 := by
          rw [eucNorm_sq]; exact lagrange_identity x y
      _ ≤ dotProduct x x * dotProduct y y := by linarith [sq_nonneg (dotProduct x y)]
      _ = (eucNorm x * eucNorm y) ^ 2 := by rw [mul_pow, eucNorm_sq, eucNorm_sq]
  exact (sq_le_sq₀ (eucNorm_nonneg _) (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))).mp hsq
private lemma eucNorm_intervalIntegral_le {f : ℝ → Space} {a b M : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hb : ∀ t ∈ Icc a b, eucNorm (f t) ≤ M) :
    eucNorm (∫ t in a..b, f t) ≤ M * (b - a) := by
  have hM : 0 ≤ M := (eucNorm_nonneg (f a)).trans (hb a ⟨le_rfl, hab⟩)
  by_cases h0 : ∫ t in a..b, f t = 0
  · rw [h0, eucNorm_eq_zero.mpr rfl]; positivity
  · set v := ∫ t in a..b, f t
    have hvn : 0 < eucNorm v := eucNorm_pos h0
    have hlin : dotProduct v v = ∫ t in a..b, dotProduct v (f t) := by
      have hck : ∀ k : Fin 3, (∫ t in a..b, f t) k = ∫ t in a..b, f t k :=
        fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).intervalIntegral_comp_comm
          (hf.intervalIntegrable a b)).symm
      have hpk : ∀ k : Fin 3, IntervalIntegrable (fun t => v k * f t k) volume a b :=
        fun k => (((continuous_apply k).comp hf).const_mul (v k)).intervalIntegrable a b
      simp only [dotProduct, Fin.sum_univ_three]
      rw [intervalIntegral.integral_add (f := fun t => v 0 * f t 0 + v 1 * f t 1) (g := fun t => v 2 * f t 2)
          ((hpk 0).add (hpk 1)) (hpk 2),
        intervalIntegral.integral_add (hpk 0) (hpk 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, ← hck 0, ← hck 1, ← hck 2]
    have hle : ∫ t in a..b, dotProduct v (f t) ≤ ∫ t in a..b, (eucNorm v * M) :=
      intervalIntegral.integral_mono_on hab
        (by
          have hc : Continuous (fun t => dotProduct v (f t)) := by
            simp only [dotProduct, Fin.sum_univ_three]
            exact ((continuous_const.mul ((continuous_apply 0).comp hf)).add
              (continuous_const.mul ((continuous_apply 1).comp hf))).add
              (continuous_const.mul ((continuous_apply 2).comp hf))
          exact hc.intervalIntegrable a b)
        intervalIntegrable_const fun t ht =>
          (le_abs_self _).trans ((abs_dotProduct_le v (f t)).trans
            (mul_le_mul_of_nonneg_left (hb t ht) hvn.le))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hsq : eucNorm v * eucNorm v ≤ eucNorm v * (M * (b - a)) := by
      calc eucNorm v * eucNorm v = dotProduct v v := by rw [← sq, eucNorm_sq]
        _ = ∫ t in a..b, dotProduct v (f t) := hlin
        _ ≤ (b - a) * (eucNorm v * M) := hle
        _ = eucNorm v * (M * (b - a)) := by ring
    exact le_of_mul_le_mul_left hsq hvn
private lemma tri_normal_eq_1 (a b c : Space) :
    (⟨a, b, c⟩ : Tri).normal = crossProduct (b - a) (c - b) := by
  ext i; fin_cases i <;> simp [Tri.normal, Tri.e1, Tri.e2, crossProduct] <;> ring
private lemma tri_normal_eq_2 (a b c : Space) :
    (⟨a, b, c⟩ : Tri).normal = crossProduct (b - c) (c - a) := by
  ext i; fin_cases i <;> simp [Tri.normal, Tri.e1, Tri.e2, crossProduct] <;> ring
private lemma eucNorm_sub_eq_int {f : ℝ → Space} {a b : ℝ} (hderiv : ∀ t, HasDerivAt f (deriv f t) t)
    (hcont : Continuous (deriv f)) :
    f b - f a = ∫ t in a..b, deriv f t := by
  ext i
  have h1 : ∀ t, HasDerivAt (fun s => f s i) (deriv f t i) t := fun t =>
    hasDerivAt_pi.mp (hderiv t) i
  have h2 : (∫ t in a..b, deriv f t) i = ∫ t in a..b, deriv f t i := by
    let L : Space →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
    exact (L.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) a b)).symm
  rw [h2, Pi.sub_apply]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (((continuous_apply i).comp hcont).intervalIntegrable (μ := volume) a b)).symm
private lemma det_eq_dot_normal (T : Tri) :
    dotProduct T.a (crossProduct T.b T.c) = dotProduct T.a T.normal := by
  simp [Tri.normal, Tri.e1, Tri.e2, crossProduct, dotProduct, Fin.sum_univ_three]; ring
noncomputable def sphMesh (u : Space → Space) (N : ℕ) : Fin (N * (2 * N) * 2) → Tri :=
  let h : ℝ := Real.pi / N
  let p : ℕ → ℕ → Space := fun j k => u (sphPt (j * h) (k * h))
  fun idx =>
    let cell := idx.val / 2
    let b := idx.val % 2
    let j := cell / (2 * N)
    let k := cell % (2 * N)
    if b = 0 then
      ⟨p j k, p (j + 1) k, p (j + 1) (k + 1)⟩
    else
      ⟨p j k, p (j + 1) (k + 1), p j (k + 1)⟩
private lemma sphMesh_sum_eq {α : Type*} [AddCommMonoid α] (N : ℕ)
    (f : Fin (N * (2 * N) * 2) → α)
    (g0 g1 : ℕ → ℕ → α)
    (hf0 : ∀ idx : Fin (N * (2 * N) * 2), idx.val % 2 = 0 →
      f idx = g0 ((idx.val / 2) / (2 * N)) ((idx.val / 2) % (2 * N)))
    (hf1 : ∀ idx : Fin (N * (2 * N) * 2), idx.val % 2 = 1 →
      f idx = g1 ((idx.val / 2) / (2 * N)) ((idx.val / 2) % (2 * N))) :
    ∑ idx : Fin (N * (2 * N) * 2), f idx =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N), (g0 j k + g1 j k) := by
  by_cases hN : N = 0
  · subst hN; simp
  have h2N : 0 < 2 * N := by omega
  let e : (Fin N × Fin (2 * N)) × Fin 2 ≃ Fin (N * (2 * N) * 2) :=
    { toFun := fun ⟨⟨j, k⟩, b⟩ =>
        ⟨(j.val * (2 * N) + k.val) * 2 + b.val, by nlinarith [j.isLt, k.isLt, b.isLt]⟩
      invFun := fun idx =>
        ⟨⟨⟨(idx.val / 2) / (2 * N), Nat.div_lt_of_lt_mul (
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (by ring)))⟩,
          ⟨(idx.val / 2) % (2 * N), Nat.mod_lt _ h2N⟩⟩,
         ⟨idx.val % 2, Nat.mod_lt _ (by omega)⟩⟩
      left_inv := fun ⟨⟨j, k⟩, b⟩ => by
        have h1 : ((j.val * (2 * N) + k.val) * 2 + b.val) / 2 = j.val * (2 * N) + k.val := by omega
        have h2 : ((j.val * (2 * N) + k.val) * 2 + b.val) % 2 = b.val := by omega
        have h3 : (j.val * (2 * N) + k.val) / (2 * N) = j.val := by
          rw [Nat.mul_comm j.val (2 * N), Nat.mul_add_div h2N, Nat.div_eq_of_lt k.isLt, add_zero]
        have h4 : (j.val * (2 * N) + k.val) % (2 * N) = k.val := by
          rw [Nat.mul_comm j.val (2 * N), Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
        ext <;> simp [h1, h2, h3, h4]
      right_inv := fun idx => by
        ext; dsimp
        have h1 := Nat.div_add_mod (idx.val / 2) (2 * N)
        have h2 := Nat.div_add_mod idx.val 2
        nlinarith }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcell_eq : ∀ (j : Fin N) (k : Fin (2 * N)),
      ∑ b : Fin 2, f (e ⟨⟨j, k⟩, b⟩) = g0 j.val k.val + g1 j.val k.val := fun j k => by
    rw [Fin.sum_univ_two]
    have h1 : ∀ b : Fin 2, ((e ⟨⟨j, k⟩, b⟩).val / 2) = j.val * (2 * N) + k.val := fun b => by
      dsimp [e]; omega
    have hmod : ∀ b : Fin 2, (e ⟨⟨j, k⟩, b⟩).val % 2 = b.val := fun b => by
      dsimp [e]; omega
    have hd : (j.val * (2 * N) + k.val) / (2 * N) = j.val := by
      rw [Nat.mul_comm j.val (2 * N), Nat.mul_add_div h2N, Nat.div_eq_of_lt k.isLt, add_zero]
    have hm : (j.val * (2 * N) + k.val) % (2 * N) = k.val := by
      rw [Nat.mul_comm j.val (2 * N), Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    congr 1
    · rw [hf0 _ (by rw [hmod]; rfl), h1, hd, hm]
    · rw [hf1 _ (by rw [hmod]; rfl), h1, hd, hm]
  calc ∑ j : Fin N, ∑ k : Fin (2 * N), ∑ b : Fin 2, f (e ⟨⟨j, k⟩, b⟩)
      = ∑ j : Fin N, ∑ k : Fin (2 * N), (g0 j.val k.val + g1 j.val k.val) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hcell_eq j k
    _ = ∑ j : Fin N, ∑ k ∈ Finset.range (2 * N), (g0 j.val k + g1 j.val k) :=
        Finset.sum_congr rfl fun j _ =>
          Fin.sum_univ_eq_sum_range (fun k => g0 j.val k + g1 j.val k) (2 * N)
    _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N), (g0 j k + g1 j k) :=
        Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range (2 * N), (g0 j k + g1 j k)) N
lemma sphMesh_isClosed (u : Space → Space) (N : ℕ) : IsClosedMesh (sphMesh u N) := by
  intro F _
  by_cases hN : N = 0
  · subst hN; simp
  let h : ℝ := Real.pi / N
  let p : ℕ → ℕ → Space := fun j k => u (sphPt (j * h) (k * h))
  let triB (T : Tri) : ℝ :=
    segIntegral F T.a T.b + segIntegral F T.b T.c + segIntegral F T.c T.a
  rw [sphMesh_sum_eq N (fun idx => triB (sphMesh u N idx))
    (fun j k => segIntegral F (p j k) (p (j + 1) k) +
      segIntegral F (p (j + 1) k) (p (j + 1) (k + 1)) +
      segIntegral F (p (j + 1) (k + 1)) (p j k))
    (fun j k => segIntegral F (p j k) (p (j + 1) (k + 1)) +
      segIntegral F (p (j + 1) (k + 1)) (p j (k + 1)) +
      segIntegral F (p j (k + 1)) (p j k))
    (fun idx h0 => by simp [sphMesh, triB, h0, h, p])
    (fun idx h1 => by simp [sphMesh, triB, h1, h, p])]
  have hcell : ∀ j k : ℕ,
      (segIntegral F (p j k) (p (j + 1) k) + segIntegral F (p (j + 1) k) (p (j + 1) (k + 1)) +
        segIntegral F (p (j + 1) (k + 1)) (p j k)) +
      (segIntegral F (p j k) (p (j + 1) (k + 1)) + segIntegral F (p (j + 1) (k + 1)) (p j (k + 1)) +
        segIntegral F (p j (k + 1)) (p j k)) =
      (segIntegral F (p j k) (p (j + 1) k) - segIntegral F (p j (k + 1)) (p (j + 1) (k + 1))) +
      (segIntegral F (p (j + 1) k) (p (j + 1) (k + 1)) - segIntegral F (p j k) (p j (k + 1))) := by
    intro j k
    rw [segIntegral_swap F (p j k) (p (j + 1) (k + 1)),
        segIntegral_swap F (p j (k + 1)) (p (j + 1) (k + 1)),
        segIntegral_swap F (p j k) (p j (k + 1))]
    ring
  simp_rw [hcell, Finset.sum_add_distrib]
  have hφ : ∀ j : ℕ, ∑ k ∈ Finset.range (2 * N),
      (segIntegral F (p j k) (p (j + 1) k) - segIntegral F (p j (k + 1)) (p (j + 1) (k + 1))) = 0 := by
    intro j
    rw [show (∑ k ∈ Finset.range (2 * N),
        (segIntegral F (p j k) (p (j + 1) k) - segIntegral F (p j (k + 1)) (p (j + 1) (k + 1)))) =
      -(∑ k ∈ Finset.range (2 * N),
        (segIntegral F (p j (k + 1)) (p (j + 1) (k + 1)) - segIntegral F (p j k) (p (j + 1) k))) by
      rw [← Finset.sum_neg_distrib]; congr 1; ext k; ring]
    rw [Finset.sum_range_sub (fun k => segIntegral F (p j k) (p (j + 1) k)) (2 * N)]
    have h2p : ∀ m : ℕ, p m (2 * N) = p m 0 := fun m => by
      dsimp [p, h]
      rw [show (2 * N : ℕ) * (Real.pi / N) = 2 * Real.pi by
        push_cast; field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN]]
      rw [sphPt_two_pi]; simp
    rw [h2p j, h2p (j + 1), sub_self, neg_zero]
  have hθ : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N),
      (segIntegral F (p (j + 1) k) (p (j + 1) (k + 1)) - segIntegral F (p j k) (p j (k + 1))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_range_sub (fun j => segIntegral F (p j k) (p j (k + 1))) N]
    have htop : p 0 k = p 0 (k + 1) := by simp [p, sphPt_zero]
    have hbot : p N k = p N (k + 1) := by
      dsimp [p, h]
      rw [show (N : ℝ) * (Real.pi / N) = Real.pi by
        field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast hN]]
      rw [sphPt_pi, sphPt_pi]
    rw [htop, hbot, segIntegral_self, segIntegral_self, sub_self]
  rw [Finset.sum_eq_zero (fun j _ => hφ j), zero_add, hθ]
set_option maxHeartbeats 600000 in
theorem smooth_sphere_isoperimetric (u : Space → Space) (hu : ContDiff ℝ ∞ u) :
    algVol u ^ 2 ≤ surfArea u ^ 3 / (36 * Real.pi) := by
  let g : ℝ × ℝ → Space := fun p => u (sphPt p.1 p.2)
  have hg_cd : ContDiff ℝ ∞ g := hu.comp contDiff_sphPt
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
  have hg_cont : Continuous g := hg_cd.continuous
  let gθ : ℝ × ℝ → Space := fun p => fderiv ℝ g p (1, 0)
  let gφ : ℝ × ℝ → Space := fun p => fderiv ℝ g p (0, 1)
  have hgθ_cont : Continuous gθ :=
    (hg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgφ_cont : Continuous gφ :=
    (hg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have harea_eq : ∀ θ φ : ℝ, areaVec u θ φ = crossProduct (gθ (θ, φ)) (gφ (θ, φ)) := fun θ φ => by
    unfold areaVec
    rw [(hasDerivAt_comp_fst hg_diff θ φ).deriv, (hasDerivAt_comp_snd hg_diff θ φ).deriv]
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩
  obtain ⟨Mg, hMg⟩ := hK_comp.exists_bound_of_continuousOn hg_cont.continuousOn
  obtain ⟨Md1, hMd1⟩ := hK_comp.exists_bound_of_continuousOn hgθ_cont.continuousOn
  obtain ⟨Md2, hMd2⟩ := hK_comp.exists_bound_of_continuousOn hgφ_cont.continuousOn
  let M : ℝ := max 1 (max (2 * Real.pi * Mg) (max (2 * Real.pi * Md1) (2 * Real.pi * Md2)))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hg_bd : ∀ p ∈ K, eucNorm (g p) ≤ M := fun p hp => by
    calc eucNorm (g p) ≤ 2 * ‖g p‖ := eucNorm_le_two_pi_norm _
      _ ≤ 2 * Real.pi * Mg := by nlinarith [hMg p hp, norm_nonneg (g p), Real.pi_gt_three]
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hgθ_bd : ∀ p ∈ K, eucNorm (gθ p) ≤ M := fun p hp => by
    calc eucNorm (gθ p) ≤ 2 * ‖gθ p‖ := eucNorm_le_two_pi_norm _
      _ ≤ 2 * Real.pi * Md1 := by nlinarith [hMd1 p hp, norm_nonneg (gθ p), Real.pi_gt_three]
      _ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hgφ_bd : ∀ p ∈ K, eucNorm (gφ p) ≤ M := fun p hp => by
    calc eucNorm (gφ p) ≤ 2 * ‖gφ p‖ := eucNorm_le_two_pi_norm _
      _ ≤ 2 * Real.pi * Md2 := by nlinarith [hMd2 p hp, norm_nonneg (gφ p), Real.pi_gt_three]
      _ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let AN (N : ℕ) : ℝ := ∑ idx : Fin (N * (2 * N) * 2), (sphMesh u N idx).area
  let VN (N : ℕ) : ℝ := (1 / 6 : ℝ) * ∑ idx : Fin (N * (2 * N) * 2),
    dotProduct (sphMesh u N idx).a (crossProduct (sphMesh u N idx).b (sphMesh u N idx).c)
  have hpoly : ∀ N : ℕ, VN N ^ 2 ≤ AN N ^ 3 / (36 * Real.pi) := fun N =>
    windingNum_polyhedral_isoperimetric (sphMesh u N) (sphMesh_isClosed u N)
  have happrox : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      |AN N - surfArea u| ≤ ε ∧ |VN N - algVol u| ≤ ε := by
    intro ε hε
    let η : ℝ := min 1 (ε / (100 * Real.pi ^ 2 * (M ^ 2 + M + 1)))
    have hη_pos : 0 < η := lt_min one_pos (by positivity)
    have hη_le1 : η ≤ 1 := min_le_left _ _
    have hη_le : η ≤ ε / (100 * Real.pi ^ 2 * (M ^ 2 + M + 1)) := min_le_right _ _
    have huc_g := hK_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn
    have huc_θ := hK_comp.uniformContinuousOn_of_continuous hgθ_cont.continuousOn
    have huc_φ := hK_comp.uniformContinuousOn_of_continuous hgφ_cont.continuousOn
    obtain ⟨δ1, hδ1, hdg⟩ := Metric.uniformContinuousOn_iff.mp huc_g (η / (2 * Real.pi + 1)) (by positivity)
    obtain ⟨δ2, hδ2, hdθ⟩ := Metric.uniformContinuousOn_iff.mp huc_θ (η / (2 * Real.pi + 1)) (by positivity)
    obtain ⟨δ3, hδ3, hdφ⟩ := Metric.uniformContinuousOn_iff.mp huc_φ (η / (2 * Real.pi + 1)) (by positivity)
    let δ := min δ1 (min δ2 δ3)
    have hδ_pos : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.pi / δ)
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_left _ _).trans hN)
    have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    let h : ℝ := Real.pi / N
    have hh_pos : 0 < h := by positivity
    have hh_lt : h < δ := by
      rw [div_lt_iff₀ hN_r]
      have h1 : Real.pi / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (le_max_right 1 N₀).trans hN)
      linarith [(div_lt_iff₀ hδ_pos).mp h1]
    have hdist_en : ∀ p q : ℝ × ℝ, p ∈ K → q ∈ K → |p.1 - q.1| ≤ h → |p.2 - q.2| ≤ h →
        eucNorm (g p - g q) ≤ η ∧ eucNorm (gθ p - gθ q) ≤ η ∧ eucNorm (gφ p - gφ q) ≤ η := by
      intro p q hp hq h1 h2
      have hd : dist p q < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (h1.trans_lt hh_lt) (h2.trans_lt hh_lt)
      have hconv : ∀ v : Space, ‖v‖ < η / (2 * Real.pi + 1) → eucNorm v ≤ η := fun v hv => by
        calc eucNorm v ≤ 2 * ‖v‖ := eucNorm_le_two_pi_norm v
          _ ≤ (2 * Real.pi + 1) * ‖v‖ := by nlinarith [norm_nonneg v, Real.pi_gt_three]
          _ ≤ (2 * Real.pi + 1) * (η / (2 * Real.pi + 1)) :=
              mul_le_mul_of_nonneg_left hv.le (by positivity)
          _ = η := mul_div_cancel₀ _ (by positivity)
      exact ⟨hconv _ (by simpa [dist_eq_norm] using hdg p hp q hq (hd.trans_le (min_le_left _ _))),
        hconv _ (by simpa [dist_eq_norm] using hdθ p hp q hq (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))),
        hconv _ (by simpa [dist_eq_norm] using hdφ p hp q hq (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))))⟩
    have hcell_err : ∀ j < N, ∀ k < 2 * N, ∀ θ ∈ Icc (j * h) ((j + 1) * h),
        ∀ φ ∈ Icc (k * h) ((k + 1) * h),
        let T1 : Tri := ⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩
        let T2 : Tri := ⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩
        eucNorm (T1.normal - h ^ 2 • areaVec u θ φ) ≤ h ^ 2 * (3 * M + η) * η ∧
        eucNorm (T2.normal - h ^ 2 • areaVec u θ φ) ≤ h ^ 2 * (3 * M + η) * η := by
      intro j hj k hk θ hθ φ hφ
      have hj_le : ((j + 1 : ℕ) : ℝ) * h ≤ Real.pi := by
        have hle := mul_le_mul_of_nonneg_right (show ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast (Nat.succ_le_of_lt hj)) hh_pos.le
        have hNpi : (N : ℝ) * h = Real.pi := by dsimp [h]; exact mul_div_cancel₀ _ hN_r.ne'
        linarith
      have hk_le : ((k + 1 : ℕ) : ℝ) * h ≤ 2 * Real.pi := by
        have hle := mul_le_mul_of_nonneg_right (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) by exact_mod_cast (Nat.succ_le_of_lt hk)) hh_pos.le
        have h2Npi : ((2 * N : ℕ) : ℝ) * h = 2 * Real.pi := by
          dsimp [h]; push_cast; field_simp [hN_r.ne']
        linarith
      have hp_K : (θ, φ) ∈ K :=
        ⟨⟨le_trans (by positivity) hθ.1, hθ.2.trans (by push_cast at hj_le; linarith)⟩,
         ⟨le_trans (by positivity) hφ.1, hφ.2.trans (by push_cast at hk_le; linarith)⟩⟩
      have hseg_θ : ∀ k' : ℕ, k' = k ∨ k' = k + 1 →
          eucNorm ((g ((j + 1) * h, k' * h) - g (j * h, k' * h)) - h • gθ (θ, φ)) ≤ h * η := by
        intro k' hk'
        have hsub_eq : g ((j + 1) * h, k' * h) - g (j * h, k' * h) - h • gθ (θ, φ) =
            ∫ s in (j * h)..((j + 1) * h), (gθ (s, k' * h) - gθ (θ, φ)) := by
          have hd_f : ∀ s : ℝ, HasDerivAt (fun t => g (t, k' * h) - t • gθ (θ, φ))
              (gθ (s, k' * h) - gθ (θ, φ)) s := fun s =>
            (hasDerivAt_comp_fst hg_diff s (k' * h)).sub
              (by simpa using (hasDerivAt_id s).smul_const (gθ (θ, φ)))
          have hc_f : Continuous (fun s : ℝ => gθ (s, k' * h) - gθ (θ, φ)) :=
            (hgθ_cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
          have hd_eq : deriv (fun t => g (t, k' * h) - t • gθ (θ, φ)) =
              fun s => gθ (s, k' * h) - gθ (θ, φ) := funext fun s => (hd_f s).deriv
          have heq := eucNorm_sub_eq_int (a := j * h) (b := (j + 1) * h)
            (f := fun t => g (t, k' * h) - t • gθ (θ, φ))
            (fun s => by rw [hd_eq]; exact hd_f s)
            (by rw [hd_eq]; exact hc_f)
          rw [hd_eq] at heq
          convert heq using 1; ext i; simp; ring
        rw [hsub_eq]
        have := eucNorm_intervalIntegral_le (a := j * h) (b := (j + 1) * h) (M := η) (by linarith)
          ((hgθ_cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const)
          fun s hs => by
            have hk'_le : (k' : ℝ) * h ≤ 2 * Real.pi := by
              rcases hk' with rfl | rfl
              · push_cast at hk_le; linarith
              · exact hk_le
            have hsK : (s, k' * h) ∈ K :=
              ⟨⟨le_trans (by positivity) hs.1, hs.2.trans (by push_cast at hj_le; linarith)⟩,
               ⟨by positivity, hk'_le⟩⟩
            exact (hdist_en _ _ hsK hp_K
              (abs_le.mpr ⟨by linarith [hs.1, hθ.2], by linarith [hs.2, hθ.1]⟩)
              (by rcases hk' with rfl | rfl
                  · exact abs_le.mpr ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
                  · exact abs_le.mpr ⟨by push_cast; linarith [hφ.2], by push_cast; linarith [hφ.1]⟩)).2.1
        calc eucNorm (∫ s in (j * h)..((j + 1) * h), (gθ (s, k' * h) - gθ (θ, φ)))
            ≤ η * (((j : ℝ) + 1) * h - (j : ℝ) * h) := this
          _ = h * η := by ring
      have hseg_φ : ∀ j' : ℕ, j' = j ∨ j' = j + 1 →
          eucNorm ((g (j' * h, (k + 1) * h) - g (j' * h, k * h)) - h • gφ (θ, φ)) ≤ h * η := by
        intro j' hj'
        have hsub_eq : g (j' * h, (k + 1) * h) - g (j' * h, k * h) - h • gφ (θ, φ) =
            ∫ t in (k * h)..((k + 1) * h), (gφ (j' * h, t) - gφ (θ, φ)) := by
          have hd_f : ∀ t : ℝ, HasDerivAt (fun s => g (j' * h, s) - s • gφ (θ, φ))
              (gφ (j' * h, t) - gφ (θ, φ)) t := fun t =>
            (hasDerivAt_comp_snd hg_diff (j' * h) t).sub
              (by simpa using (hasDerivAt_id t).smul_const (gφ (θ, φ)))
          have hc_f : Continuous (fun t : ℝ => gφ (j' * h, t) - gφ (θ, φ)) :=
            (hgφ_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const
          have hd_eq : deriv (fun s => g (j' * h, s) - s • gφ (θ, φ)) =
              fun t => gφ (j' * h, t) - gφ (θ, φ) := funext fun t => (hd_f t).deriv
          have heq := eucNorm_sub_eq_int (a := k * h) (b := (k + 1) * h)
            (f := fun s => g (j' * h, s) - s • gφ (θ, φ))
            (fun t => by rw [hd_eq]; exact hd_f t)
            (by rw [hd_eq]; exact hc_f)
          rw [hd_eq] at heq
          convert heq using 1; ext i; simp; ring
        rw [hsub_eq]
        have := eucNorm_intervalIntegral_le (a := k * h) (b := (k + 1) * h) (M := η) (by linarith)
          ((hgφ_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const)
          fun t ht => by
            have hj'_le : (j' : ℝ) * h ≤ Real.pi := by
              rcases hj' with rfl | rfl
              · push_cast at hj_le; linarith
              · exact hj_le
            have htK : (j' * h, t) ∈ K :=
              ⟨⟨by positivity, hj'_le⟩,
               ⟨le_trans (by positivity) ht.1, ht.2.trans (by push_cast at hk_le; linarith)⟩⟩
            exact (hdist_en _ _ htK hp_K
              (by rcases hj' with rfl | rfl
                  · exact abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
                  · exact abs_le.mpr ⟨by push_cast; linarith [hθ.2], by push_cast; linarith [hθ.1]⟩)
              (abs_le.mpr ⟨by linarith [ht.1, hφ.2], by linarith [ht.2, hφ.1]⟩)).2.2
        calc eucNorm (∫ t in (k * h)..((k + 1) * h), (gφ (j' * h, t) - gφ (θ, φ)))
            ≤ η * (((k : ℝ) + 1) * h - (k : ℝ) * h) := this
          _ = h * η := by ring
      have hcross_err : ∀ v w : Space,
          eucNorm (v - h • gθ (θ, φ)) ≤ h * η → eucNorm (w - h • gφ (θ, φ)) ≤ h * η →
          eucNorm (crossProduct v w - h ^ 2 • areaVec u θ φ) ≤ h ^ 2 * (3 * M + η) * η := by
        intro v w hv hw
        set dv := v - h • gθ (θ, φ)
        set dw := w - h • gφ (θ, φ)
        have hdecomp : crossProduct v w - h ^ 2 • areaVec u θ φ =
            crossProduct dv (h • gφ (θ, φ)) + crossProduct (h • gθ (θ, φ)) dw + crossProduct dv dw := by
          rw [harea_eq]
          have hv' : v = h • gθ (θ, φ) + dv := by dsimp [dv]; abel
          have hw' : w = h • gφ (θ, φ) + dw := by dsimp [dw]; abel
          rw [hv', hw']; ext i; fin_cases i <;> simp [crossProduct] <;> ring
        rw [hdecomp]
        have h1 : eucNorm (crossProduct dv (h • gφ (θ, φ))) ≤ h ^ 2 * M * η := by
          calc _ ≤ eucNorm dv * eucNorm (h • gφ (θ, φ)) := eucNorm_cross_mul_le _ _
            _ = eucNorm dv * (h * eucNorm (gφ (θ, φ))) := by rw [eucNorm_smul, abs_of_pos hh_pos]
            _ ≤ (h * η) * (h * M) := mul_le_mul hv (mul_le_mul_of_nonneg_left (hgφ_bd _ hp_K) hh_pos.le)
                (mul_nonneg hh_pos.le (eucNorm_nonneg _)) (by positivity)
            _ = h ^ 2 * M * η := by ring
        have h2 : eucNorm (crossProduct (h • gθ (θ, φ)) dw) ≤ h ^ 2 * M * η := by
          calc _ ≤ eucNorm (h • gθ (θ, φ)) * eucNorm dw := eucNorm_cross_mul_le _ _
            _ = (h * eucNorm (gθ (θ, φ))) * eucNorm dw := by rw [eucNorm_smul, abs_of_pos hh_pos]
            _ ≤ (h * M) * (h * η) := mul_le_mul (mul_le_mul_of_nonneg_left (hgθ_bd _ hp_K) hh_pos.le) hw
                (eucNorm_nonneg _) (by positivity)
            _ = h ^ 2 * M * η := by ring
        have h3 : eucNorm (crossProduct dv dw) ≤ h ^ 2 * η * η := by
          calc _ ≤ eucNorm dv * eucNorm dw := eucNorm_cross_mul_le _ _
            _ ≤ (h * η) * (h * η) := mul_le_mul hv hw (eucNorm_nonneg _) (by positivity)
            _ = h ^ 2 * η * η := by ring
        calc _ ≤ eucNorm (crossProduct dv (h • gφ (θ, φ)) + crossProduct (h • gθ (θ, φ)) dw) +
                eucNorm (crossProduct dv dw) := eucNorm_add_le _ _
          _ ≤ eucNorm (crossProduct dv (h • gφ (θ, φ))) + eucNorm (crossProduct (h • gθ (θ, φ)) dw) +
                eucNorm (crossProduct dv dw) := by
              linarith [eucNorm_add_le (crossProduct dv (h • gφ (θ, φ))) (crossProduct (h • gθ (θ, φ)) dw)]
          _ ≤ h ^ 2 * M * η + h ^ 2 * M * η + h ^ 2 * η * η := by linarith
          _ ≤ h ^ 2 * (3 * M + η) * η := by
              have : 0 ≤ h ^ 2 * M * η := by positivity
              linarith
      refine ⟨?_, ?_⟩
      · rw [tri_normal_eq_1]
        simpa [Nat.cast_add, Nat.cast_one] using hcross_err _ _ (hseg_θ k (Or.inl rfl)) (hseg_φ (j + 1) (Or.inr rfl))
      · rw [tri_normal_eq_2]
        simpa [Nat.cast_add, Nat.cast_one] using hcross_err _ _ (hseg_θ (k + 1) (Or.inr rfl)) (hseg_φ j (Or.inl rfl))
    have hsum_cells : ∀ (F : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => F p.1 p.2) →
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N),
          ∫ θ in (j * h)..((j + 1) * h), ∫ φ in (k * h)..((k + 1) * h), F θ φ := by
      intro F hF
      have hsplit_θ : ∀ n : ℕ, ∫ θ in (0 : ℝ)..(n * h), ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ =
          ∑ j ∈ Finset.range n, ∫ θ in (j * h)..((j + 1) * h), ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals]
          · congr 1; push_cast; ring
          · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0 (2 * Real.pi)).intervalIntegrable _ _
          · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF 0 (2 * Real.pi)).intervalIntegrable _ _
      have hsplit_φ : ∀ (θ : ℝ) (n : ℕ), ∫ φ in (0 : ℝ)..(n * h), F θ φ =
          ∑ k ∈ Finset.range n, ∫ φ in (k * h)..((k + 1) * h), F θ φ := by
        intro θ n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih, ← intervalIntegral.integral_add_adjacent_intervals]
          · congr 1; push_cast; ring
          · exact (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
          · exact (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hpi_eq : Real.pi = (N : ℝ) * h := by dsimp [h]; field_simp [hN_r.ne']
      have h2pi_eq : 2 * Real.pi = ((2 * N : ℕ) : ℝ) * h := by
        dsimp [h]; push_cast; field_simp [hN_r.ne']
      have h2pi_f : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ) =
          ∫ φ in (0 : ℝ)..(((2 * N : ℕ) : ℝ) * h), F θ φ := fun θ => by rw [h2pi_eq]
      refine (congrArg (fun x => ∫ θ in (0 : ℝ)..x, ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ) hpi_eq).trans ?_
      rw [hsplit_θ N]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [h2pi_f, hsplit_φ _ (2 * N)]
      exact intervalIntegral.integral_finset_sum fun k _ =>
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF (k * h) ((k + 1) * h)).intervalIntegrable _ _
    have hcont_area : Continuous (fun p : ℝ × ℝ => eucNorm (areaVec u p.1 p.2)) := by
      have : (fun p : ℝ × ℝ => eucNorm (areaVec u p.1 p.2)) =
          fun p => eucNorm (crossProduct (gθ p) (gφ p)) := by ext p; rw [harea_eq]
      rw [this]
      exact (continuous_iff_continuousAt.mpr continuousAt_eucNorm).comp (by
        rw [continuous_pi_iff]; intro i; fin_cases i <;> simp [crossProduct] <;> fun_prop)
    have hcont_vol : Continuous (fun p : ℝ × ℝ => dotProduct (u (sphPt p.1 p.2)) (areaVec u p.1 p.2)) := by
      have : (fun p : ℝ × ℝ => dotProduct (u (sphPt p.1 p.2)) (areaVec u p.1 p.2)) =
          fun p => dotProduct (g p) (crossProduct (gθ p) (gφ p)) := by ext p; rw [harea_eq]
      rw [this]
      simp only [dotProduct, Fin.sum_univ_three, crossProduct]
      fun_prop
    have hAN_eq : AN N = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N),
        ((⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩ : Tri).area +
         (⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩ : Tri).area) := by
      exact sphMesh_sum_eq N _ _ _ (fun _ h0 => by simp [sphMesh, h0, g, h]) (fun _ h1 => by simp [sphMesh, h1, g, h])
    have hVN_eq : VN N = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N),
        (1 / 6 : ℝ) *
        (dotProduct (⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩ : Tri).a
           (⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩ : Tri).normal +
         dotProduct (⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩ : Tri).a
           (⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩ : Tri).normal) := by
      dsimp [VN]; rw [Finset.mul_sum]; simp_rw [mul_add]
      refine sphMesh_sum_eq N _ _ _ ?_ ?_
      · intro idx hm; simp [sphMesh, hm, g, h]; exact det_eq_dot_normal ⟨_, _, _⟩
      · intro idx hm; simp [sphMesh, hm, g, h]; exact det_eq_dot_normal ⟨_, _, _⟩
    have hA_diff : |AN N - surfArea u| ≤ ε := by
      rw [hAN_eq, surfArea, hsum_cells _ hcont_area, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N),
              |((⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩ : Tri).area +
                (⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩ : Tri).area) -
               ∫ θ in (j * h)..((j + 1) * h), ∫ φ in (k * h)..((k + 1) * h), eucNorm (areaVec u θ φ)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N), h ^ 2 * ((3 * M + η) * η) := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
            set T1 : Tri := ⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩
            set T2 : Tri := ⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩
            have hconst_int : T1.area + T2.area =
                ∫ θ in (j * h)..((j + 1) * h), ∫ φ in (k * h)..((k + 1) * h), (T1.area + T2.area) / h ^ 2 := by
              simp [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hh_pos.ne']; ring
            rw [hconst_int, ← intervalIntegral.integral_sub
              intervalIntegrable_const
              ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hcont_area (k * h) ((k + 1) * h)).intervalIntegrable _ _)]
            have hbd_in : ∀ θ ∈ Icc (j * h) ((j + 1) * h),
                |(∫ φ in (k * h)..((k + 1) * h), (T1.area + T2.area) / h ^ 2) -
                  (∫ φ in (k * h)..((k + 1) * h), eucNorm (areaVec u θ φ))| ≤ h * ((3 * M + η) * η) := by
              intro θ hθ
              rw [← intervalIntegral.integral_sub (f := fun _ : ℝ => (T1.area + T2.area) / h ^ 2)
                (g := fun φ : ℝ => eucNorm (areaVec u θ φ))
                intervalIntegrable_const
                ((hcont_area.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
              have := intervalIntegral.norm_integral_le_of_norm_le_const (C := (3 * M + η) * η)
                (f := fun φ => (T1.area + T2.area) / h ^ 2 - eucNorm (areaVec u θ φ))
                (a := k * h) (b := (k + 1) * h) fun φ hφ => by
                  rw [uIoc_of_le (by linarith)] at hφ
                  obtain ⟨he1, he2⟩ := hcell_err j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
                    θ hθ φ ⟨hφ.1.le, hφ.2⟩
                  have hd1 : |eucNorm T1.normal - h ^ 2 * eucNorm (areaVec u θ φ)| ≤ h ^ 2 * (3 * M + η) * η := by
                    calc _ ≤ eucNorm (T1.normal - h ^ 2 • areaVec u θ φ) := by
                          have hs := eucNorm_sub_abs_le T1.normal (h ^ 2 • areaVec u θ φ)
                          rw [eucNorm_smul, abs_of_nonneg (sq_nonneg h)] at hs
                          exact hs
                      _ ≤ _ := he1
                  have hd2 : |eucNorm T2.normal - h ^ 2 * eucNorm (areaVec u θ φ)| ≤ h ^ 2 * (3 * M + η) * η := by
                    calc _ ≤ eucNorm (T2.normal - h ^ 2 • areaVec u θ φ) := by
                          have hs := eucNorm_sub_abs_le T2.normal (h ^ 2 • areaVec u θ φ)
                          rw [eucNorm_smul, abs_of_nonneg (sq_nonneg h)] at hs
                          exact hs
                      _ ≤ _ := he2
                  rw [Real.norm_eq_abs]
                  have heq : (T1.area + T2.area) / h ^ 2 - eucNorm (areaVec u θ φ) =
                      ((eucNorm T1.normal - h ^ 2 * eucNorm (areaVec u θ φ)) +
                       (eucNorm T2.normal - h ^ 2 * eucNorm (areaVec u θ φ))) / (2 * h ^ 2) := by
                    simp [Tri.area]; field_simp [hh_pos.ne']; ring
                  rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * h ^ 2)]
                  calc _ ≤ (|eucNorm T1.normal - h ^ 2 * eucNorm (areaVec u θ φ)| +
                            |eucNorm T2.normal - h ^ 2 * eucNorm (areaVec u θ φ)|) / (2 * h ^ 2) :=
                        div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
                    _ ≤ (2 * (h ^ 2 * (3 * M + η) * η)) / (2 * h ^ 2) :=
                        div_le_div_of_nonneg_right (by linarith) (by positivity)
                    _ = (3 * M + η) * η := by field_simp [hh_pos.ne']
              rw [Real.norm_eq_abs, show |(k + 1) * h - k * h| = h by
                rw [show (k + 1) * h - k * h = h by ring, abs_of_pos hh_pos]] at this
              linarith
            have houter := intervalIntegral.norm_integral_le_of_norm_le_const (C := h * ((3 * M + η) * η))
              (a := j * h) (b := (j + 1) * h) fun θ hθ => by
                rw [uIoc_of_le (by linarith)] at hθ
                rw [Real.norm_eq_abs]; exact hbd_in θ ⟨hθ.1.le, hθ.2⟩
            rw [Real.norm_eq_abs, show |(j + 1) * h - j * h| = h by
              rw [show (j + 1) * h - j * h = h by ring, abs_of_pos hh_pos]] at houter
            calc _ ≤ h * ((3 * M + η) * η) * h := houter
              _ = h ^ 2 * ((3 * M + η) * η) := by ring
        _ = 2 * Real.pi ^ 2 * ((3 * M + η) * η) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h]
            push_cast; field_simp [hN_r.ne']
        _ ≤ ε := by
            have hden : 0 < 100 * Real.pi ^ 2 * (M ^ 2 + M + 1) := by positivity
            have h3m : 3 * M + η ≤ 4 * (M ^ 2 + M + 1) := by nlinarith [hη_le1, hM_pos]
            calc 2 * Real.pi ^ 2 * ((3 * M + η) * η)
                ≤ 2 * Real.pi ^ 2 * (4 * (M ^ 2 + M + 1) * (ε / (100 * Real.pi ^ 2 * (M ^ 2 + M + 1)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h3m hη_le hη_pos.le (by positivity)) (by positivity)
              _ = 8 / 100 * ε := by field_simp [hden.ne']; ring
              _ ≤ ε := by linarith
    have hV_diff : |VN N - algVol u| ≤ ε := by
      rw [hVN_eq, algVol, hsum_cells _ hcont_vol, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N),
              |(1 / 6 : ℝ) * (dotProduct (⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩ : Tri).a
                  (⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩ : Tri).normal +
                dotProduct (⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩ : Tri).a
                  (⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩ : Tri).normal) -
               (1 / 3 : ℝ) * ∫ θ in (j * h)..((j + 1) * h), ∫ φ in (k * h)..((k + 1) * h),
                  dotProduct (u (sphPt θ φ)) (areaVec u θ φ)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (2 * N),
              h ^ 2 * ((M * (3 * M + η) + M ^ 2) * η) := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
            set T1 : Tri := ⟨g (j * h, k * h), g ((j + 1) * h, k * h), g ((j + 1) * h, (k + 1) * h)⟩
            set T2 : Tri := ⟨g (j * h, k * h), g ((j + 1) * h, (k + 1) * h), g (j * h, (k + 1) * h)⟩
            set Ccell := (1 / 6 : ℝ) * (dotProduct T1.a T1.normal + dotProduct T2.a T2.normal)
            have hconst_int : Ccell =
                ∫ θ in (j * h)..((j + 1) * h), ∫ φ in (k * h)..((k + 1) * h), Ccell / h ^ 2 := by
              simp [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hh_pos.ne']; ring
            have hvol_rhs : (1 / 3 : ℝ) * ∫ θ in (j * h)..((j + 1) * h), ∫ φ in (k * h)..((k + 1) * h),
                  dotProduct (u (sphPt θ φ)) (areaVec u θ φ) =
                ∫ θ in (j * h)..((j + 1) * h), ∫ φ in (k * h)..((k + 1) * h),
                  (1 / 3 : ℝ) * dotProduct (u (sphPt θ φ)) (areaVec u θ φ) := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun θ _ => (intervalIntegral.integral_const_mul _ _).symm
            rw [hconst_int, hvol_rhs, ← intervalIntegral.integral_sub intervalIntegrable_const
              (((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
                hcont_vol (k * h) ((k + 1) * h)).const_mul (1 / 3 : ℝ)).intervalIntegrable _ _ |> fun hi => by
                  simpa only [intervalIntegral.integral_const_mul] using hi)]
            have hbd_in : ∀ θ ∈ Icc (j * h) ((j + 1) * h),
                |(∫ φ in (k * h)..((k + 1) * h), Ccell / h ^ 2) -
                  (∫ φ in (k * h)..((k + 1) * h), (1 / 3 : ℝ) * dotProduct (u (sphPt θ φ)) (areaVec u θ φ))| ≤
                  h * ((M * (3 * M + η) + M ^ 2) * η) := by
              intro θ hθ
              rw [← intervalIntegral.integral_sub (f := fun _ : ℝ => Ccell / h ^ 2)
                (g := fun φ : ℝ => (1 / 3 : ℝ) * dotProduct (u (sphPt θ φ)) (areaVec u θ φ))
                intervalIntegrable_const
                (((hcont_vol.comp (continuous_const.prodMk continuous_id)).const_mul (1 / 3 : ℝ)).intervalIntegrable _ _)]
              have := intervalIntegral.norm_integral_le_of_norm_le_const
                (C := (M * (3 * M + η) + M ^ 2) * η)
                (f := fun φ => Ccell / h ^ 2 - (1 / 3 : ℝ) * dotProduct (u (sphPt θ φ)) (areaVec u θ φ))
                (a := k * h) (b := (k + 1) * h) fun φ hφ => by
                  rw [uIoc_of_le (by linarith)] at hφ
                  obtain ⟨he1, he2⟩ := hcell_err j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
                    θ hθ φ ⟨hφ.1.le, hφ.2⟩
                  have hj_le : ((j + 1 : ℕ) : ℝ) * h ≤ Real.pi := by
                    have hle := mul_le_mul_of_nonneg_right (show ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) hh_pos.le
                    have hNpi : (N : ℝ) * h = Real.pi := by dsimp [h]; exact mul_div_cancel₀ _ hN_r.ne'
                    linarith
                  have hk_le : ((k + 1 : ℕ) : ℝ) * h ≤ 2 * Real.pi := by
                    have hle := mul_le_mul_of_nonneg_right (show ((k + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) hh_pos.le
                    have h2Npi : ((2 * N : ℕ) : ℝ) * h = 2 * Real.pi := by
                      dsimp [h]; push_cast; field_simp [hN_r.ne']
                    linarith
                  have h0K : (j * h, k * h) ∈ K :=
                    ⟨⟨by positivity, by push_cast at hj_le; linarith⟩, ⟨by positivity, by push_cast at hk_le; linarith⟩⟩
                  have hpK : (θ, φ) ∈ K :=
                    ⟨⟨le_trans (by positivity) hθ.1, hθ.2.trans (by push_cast at hj_le; linarith)⟩,
                     ⟨le_trans (by positivity) hφ.1.le, hφ.2.trans (by push_cast at hk_le; linarith)⟩⟩
                  have hgp := (hdist_en _ _ h0K hpK
                    (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
                    (abs_le.mpr ⟨by linarith [hφ.2], by linarith [hφ.1.le]⟩)).1
                  have hav_bd : eucNorm (areaVec u θ φ) ≤ M ^ 2 := by
                    rw [harea_eq]
                    calc _ ≤ eucNorm (gθ (θ, φ)) * eucNorm (gφ (θ, φ)) := eucNorm_cross_mul_le _ _
                      _ ≤ M * M := mul_le_mul (hgθ_bd _ hpK) (hgφ_bd _ hpK) (eucNorm_nonneg _) hM_pos.le
                      _ = M ^ 2 := by ring
                  have hdot_err : ∀ n : Space, eucNorm (n - h ^ 2 • areaVec u θ φ) ≤ h ^ 2 * (3 * M + η) * η →
                      |dotProduct (g (j * h, k * h)) n - h ^ 2 * dotProduct (g (θ, φ)) (areaVec u θ φ)| ≤
                        h ^ 2 * (M * (3 * M + η) + M ^ 2) * η := fun n hn => by
                    have hsplit : dotProduct (g (j * h, k * h)) n - h ^ 2 * dotProduct (g (θ, φ)) (areaVec u θ φ) =
                        dotProduct (g (j * h, k * h)) (n - h ^ 2 • areaVec u θ φ) +
                        h ^ 2 * dotProduct (g (j * h, k * h) - g (θ, φ)) (areaVec u θ φ) := by
                      rw [dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_eq_mul]; ring
                    rw [hsplit]
                    calc _ ≤ |dotProduct (g (j * h, k * h)) (n - h ^ 2 • areaVec u θ φ)| +
                            |h ^ 2 * dotProduct (g (j * h, k * h) - g (θ, φ)) (areaVec u θ φ)| := abs_add_le _ _
                      _ ≤ eucNorm (g (j * h, k * h)) * eucNorm (n - h ^ 2 • areaVec u θ φ) +
                            h ^ 2 * (eucNorm (g (j * h, k * h) - g (θ, φ)) * eucNorm (areaVec u θ φ)) := by
                          rw [abs_mul, abs_of_pos (sq_pos_of_pos hh_pos)]
                          exact add_le_add (abs_dotProduct_le _ _)
                            (mul_le_mul_of_nonneg_left (abs_dotProduct_le _ _) (by positivity))
                      _ ≤ M * (h ^ 2 * (3 * M + η) * η) + h ^ 2 * (η * M ^ 2) :=
                          add_le_add (mul_le_mul (hg_bd _ h0K) hn (eucNorm_nonneg _) hM_pos.le)
                            (mul_le_mul_of_nonneg_left (mul_le_mul hgp hav_bd (eucNorm_nonneg _) hη_pos.le) (by positivity))
                      _ = h ^ 2 * (M * (3 * M + η) + M ^ 2) * η := by ring
                  rw [Real.norm_eq_abs]
                  have heq : Ccell / h ^ 2 - (1 / 3 : ℝ) * dotProduct (u (sphPt θ φ)) (areaVec u θ φ) =
                      ((dotProduct T1.a T1.normal - h ^ 2 * dotProduct (g (θ, φ)) (areaVec u θ φ)) +
                       (dotProduct T2.a T2.normal - h ^ 2 * dotProduct (g (θ, φ)) (areaVec u θ φ))) / (6 * h ^ 2) := by
                    dsimp [Ccell, g]; field_simp [hh_pos.ne']; ring
                  rw [heq, abs_div, abs_of_pos (by positivity : 0 < 6 * h ^ 2)]
                  calc _ ≤ (|dotProduct T1.a T1.normal - h ^ 2 * dotProduct (g (θ, φ)) (areaVec u θ φ)| +
                            |dotProduct T2.a T2.normal - h ^ 2 * dotProduct (g (θ, φ)) (areaVec u θ φ)|) / (6 * h ^ 2) :=
                        div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
                    _ ≤ (2 * (h ^ 2 * (M * (3 * M + η) + M ^ 2) * η)) / (6 * h ^ 2) :=
                        div_le_div_of_nonneg_right (by linarith [hdot_err T1.normal he1, hdot_err T2.normal he2]) (by positivity)
                    _ ≤ (M * (3 * M + η) + M ^ 2) * η := by
                        rw [div_le_iff₀ (by positivity)]
                        have hpos : 0 ≤ (M * (3 * M + η) + M ^ 2) * η * h ^ 2 := by positivity
                        linarith
              rw [Real.norm_eq_abs, show |(k + 1) * h - k * h| = h by
                rw [show (k + 1) * h - k * h = h by ring, abs_of_pos hh_pos]] at this
              linarith
            have houter := intervalIntegral.norm_integral_le_of_norm_le_const
              (C := h * ((M * (3 * M + η) + M ^ 2) * η))
              (a := j * h) (b := (j + 1) * h) fun θ hθ => by
                rw [uIoc_of_le (by linarith)] at hθ
                rw [Real.norm_eq_abs]; exact hbd_in θ ⟨hθ.1.le, hθ.2⟩
            rw [Real.norm_eq_abs, show |(j + 1) * h - j * h| = h by
              rw [show (j + 1) * h - j * h = h by ring, abs_of_pos hh_pos]] at houter
            calc _ ≤ h * ((M * (3 * M + η) + M ^ 2) * η) * h := houter
              _ = h ^ 2 * ((M * (3 * M + η) + M ^ 2) * η) := by ring
        _ = 2 * Real.pi ^ 2 * ((M * (3 * M + η) + M ^ 2) * η) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h]
            push_cast; field_simp [hN_r.ne']
        _ ≤ ε := by
            have hden : 0 < 100 * Real.pi ^ 2 * (M ^ 2 + M + 1) := by positivity
            have h5m : M * (3 * M + η) + M ^ 2 ≤ 5 * (M ^ 2 + M + 1) := by nlinarith [hη_le1, hM_pos]
            calc 2 * Real.pi ^ 2 * ((M * (3 * M + η) + M ^ 2) * η)
                ≤ 2 * Real.pi ^ 2 * (5 * (M ^ 2 + M + 1) * (ε / (100 * Real.pi ^ 2 * (M ^ 2 + M + 1)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h5m hη_le hη_pos.le (by positivity)) (by positivity)
              _ = 10 / 100 * ε := by field_simp [hden.ne']; ring
              _ ≤ ε := by linarith
    exact ⟨hA_diff, hV_diff⟩
  have hAt : Tendsto AN atTop (𝓝 (surfArea u)) := Metric.tendsto_atTop.mpr fun ε hε => by
    obtain ⟨N₀, hN₀⟩ := happrox (ε / 2) (by linarith)
    exact ⟨N₀, fun N hN => by rw [Real.dist_eq]; linarith [(hN₀ N hN).1]⟩
  have hVt : Tendsto VN atTop (𝓝 (algVol u)) := Metric.tendsto_atTop.mpr fun ε hε => by
    obtain ⟨N₀, hN₀⟩ := happrox (ε / 2) (by linarith)
    exact ⟨N₀, fun N hN => by rw [Real.dist_eq]; linarith [(hN₀ N hN).2]⟩
  exact le_of_tendsto_of_tendsto (hVt.pow 2) ((hAt.pow 3).div_const _) (Eventually.of_forall hpoly)
end MO372426
open scoped ContDiff
theorem OMA.solution : type_of% @OMA.S_mo_372426.main :=
  fun u hu _ => MO372426.smooth_sphere_isoperimetric u hu
