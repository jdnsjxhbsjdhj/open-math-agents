import OMAReductions.R_oeis_a055182_R1

-- Reduction oeis-a055182.R1.H3.R1 of step oeis-a055182.R1.H3
-- Credit: @winsid96

/-!
Write D_t for the number of distinct labels after t segments. Sample the
labels strictly above D_t at each stage. For x in the sample, subtract
one automatic noun copy per earlier stage containing x from its count.
The result R is the number of count emissions of x so far, plus the
initial copy for the seed.

Across stages 0 through N−1 let A be the number of samples and P the sum
of R. If h integers from 1 through m are missing at stage N, then
(h+1)A ≤ P + h m D_N. In fact this bound holds for arbitrary samples.
The earlier counts of a label are distinct and already written. Any
sampled count above m therefore pays at least h+1. Each label has at most
m stages with positive count at most m.

The two open estimates force P + m D_N < 2A for a suitable N. This rules
out even one omission, with no assumption on the identity of the leader.
-/

namespace OMA.R_oeis_a055182_R1_H3_R1

open Finset OMA.S_oeis_a055182

/-- Accumulated visits to the part of the support above its own cardinality
eventually exceed any fixed multiple of the final support size. -/
def H1 : Prop :=
  let S (t : ℕ) := (stage t).toFinset
  let U (t : ℕ) := (S t).filter fun x => (S t).card < x
  ∀ K : ℕ, ∃ B : ℕ, ∀ N ≥ B, K*(S N).card < ∑ t ∈ range N, (U t).card

/-- Along an unbounded sequence of horizons, these labels have on average
at most three halves of a copy beyond their automatic noun copies. -/
def H2 : Prop :=
  let S (t : ℕ) := (stage t).toFinset
  let U (t : ℕ) := (S t).filter fun x => (S t).card < x
  let R (t x : ℕ) := (stage t).count x - ((range t).filter fun i => x ∈ S i).card
  ∀ B : ℕ, ∃ N ≥ B,
    2*(∑ t ∈ range N, ∑ x ∈ U t, R t x) ≤ 3*(∑ t ∈ range N, (U t).card)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/267315 (seed-1 reduction)
-- Credit: @inflation, adapted from the seed-1 argument
-- From the proof of H2, using note #2431607 on oeis-a055173.R1.H2.
-- @para1lel
lemma erase_nodup (L : List ℕ) : L.eraseDups.Nodup := by
  match L with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, erase_nodup _⟩
termination_by L.length
decreasing_by exact (List.length_filter_le _ _).trans_lt (Nat.lt_succ_self _)

lemma count_step (t i : ℕ) :
    (stage (t+1)).count i = (stage t).count i + (if i ∈ stage t then 1 else 0) +
      #{j ∈ (stage t).toFinset | (stage t).count j = i} := by
  have aux (L : List ℕ) (hL : L.Nodup) :
      (L.flatMap fun j => [j, (stage t).count j]).count i =
        L.count i + #{j ∈ L.toFinset | (stage t).count j = i} := by
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp hL
      have hnot : a ∉ L.toFinset.filter (fun j => (stage t).count j = i) := by simp [ha]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons,
        ih hl, List.toFinset_cons, filter_insert, beq_iff_eq]
      split_ifs
      all_goals try rw [card_insert_of_notMem hnot]
      all_goals omega
  have hd : (stage t).eraseDups.toFinset = (stage t).toFinset := by
    ext
    simp
  rw [stage, List.count_append, nextSegment, aux _ (erase_nodup _), hd,
    (erase_nodup _).count]
  simp only [List.mem_eraseDups, add_assoc]

lemma stage_subset {s t : ℕ} (h : s ≤ t) : (stage s).toFinset ⊆ (stage t).toFinset := by
  induction t, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ t _ ih =>
    rw [stage, List.toFinset_append]
    exact ih.trans subset_union_left

lemma count_mono {s t : ℕ} (h : s ≤ t) (i : ℕ) : (stage s).count i ≤ (stage t).count i := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => rw [count_step]; omega

lemma count_grows {t i : ℕ} (hi : i ∈ (stage t).toFinset) :
    (stage t).count i < (stage (t+1)).count i := by
  rw [count_step, if_pos (List.mem_toFinset.mp hi)]
  omega

lemma stage_prefix {s t : ℕ} (h : s ≤ t) : stage s <+: stage t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih => rw [stage]; exact ih.trans (List.prefix_append _ _)

/-- An occurrence gives a valid one-based index even though the definition chooses
the first sufficiently long stage using an infimum. -/
lemma index_of_mem {t x : ℕ} (hm : x ∈ stage t) :
    ∃ n ∈ Set.Ici 1, a n = x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_eraseDups.mpr hm)
  refine ⟨i+1, show 1 ≤ i+1 by omega, ?_⟩
  let S := {s : ℕ | i < (stage s).eraseDups.length}
  have ht : t ∈ S := hi
  have hs : i < (stage (sInf S)).eraseDups.length := Nat.sInf_mem ⟨t,ht⟩
  have hp : (stage (sInf S)).eraseDups <+: (stage t).eraseDups := by
    obtain ⟨tail,h⟩ := stage_prefix (Nat.sInf_le ht)
    rw [← h, List.eraseDups_append]
    exact List.prefix_append _ _
  change (stage (sInf S)).eraseDups.getD i 0 = x
  rw [List.getD_eq_getElem _ _ hs]
  exact (hp.getElem hs).trans he

lemma emitted (t x : ℕ) (h : x ∈ (stage t).toFinset) :
    (stage t).count x ∈ (stage (t+1)).toFinset := by
  rw [List.mem_toFinset,stage]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr
    ⟨x,List.mem_eraseDups.mpr (List.mem_toFinset.mp h),by simp⟩

lemma count_strict {s t x : ℕ} (h : s < t) (hx : x ∈ (stage s).toFinset) :
    (stage s).count x < (stage t).count x :=
  (count_grows hx).trans_le (count_mono h x)

lemma inject_times (x : ℕ) (I : Finset ℕ) (h : ∀ t ∈ I, x ∈ (stage t).toFinset) :
    Set.InjOn (fun t => (stage t).count x) I := by
  intro i hi j hj e
  rcases lt_trichotomy i j with a|a|a
  · exact ((count_strict a (h i hi)).ne e).elim
  · exact a
  · exact ((count_strict a (h j hj)).ne e.symm).elim

/-- The count history takes distinct positive values. All previous values
have been written by the current stage. -/
lemma history_bound (t x : ℕ) (hx : x ∈ (stage t).toFinset)
    (H : Finset ℕ) (h : ∀ v ∈ H, 0 < v ∧ v < (stage t).count x ∧ v ∉ (stage t).toFinset) :
    ((range t).filter fun i => x ∈ (stage i).toFinset).card + H.card + 1 ≤ (stage t).count x := by
  let I := (range t).filter fun i => x ∈ (stage i).toFinset
  let J := I.image (fun i => (stage i).count x)
  have hj : J.card = I.card :=
    card_image_of_injOn (inject_times x I (fun _ e => (mem_filter.mp e).2))
  have u (v : ℕ) (hv : v ∈ J) :
      0 < v ∧ v < (stage t).count x ∧ v ∈ (stage t).toFinset := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨lt,e⟩ := mem_filter.mp hi
    have l := mem_range.mp lt
    exact ⟨List.count_pos_iff.mpr (List.mem_toFinset.mp e),count_strict l e,stage_subset l (emitted i x e)⟩
  have dis : Disjoint J H := disjoint_left.mpr fun v p q => (h v q).2.2 (u v p).2.2
  have sub : J ∪ H ⊆ Ico 1 ((stage t).count x) := by
    intro v hv
    rcases mem_union.mp hv with e|e
    · exact mem_Ico.mpr ⟨(u v e).1,(u v e).2.1⟩
    · exact mem_Ico.mpr ⟨(h v e).1,(h v e).2.1⟩
  have b := card_le_card sub
  rw [card_union_of_disjoint dis,hj,Nat.card_Ico] at b
  have p := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
  change I.card + H.card + 1 ≤ _
  omega

lemma few_small (x m N : ℕ) (U : ℕ → Finset ℕ) (hu : ∀ t, U t ⊆ (stage t).toFinset) :
    ((range N).filter fun t => x ∈ U t ∧ (stage t).count x ≤ m).card ≤ m := by
  let I := (range N).filter fun t => x ∈ U t ∧ (stage t).count x ≤ m
  have mem (t) (h : t ∈ I) := hu t (mem_filter.mp h).2.1
  have sub : I.image (fun t => (stage t).count x) ⊆ Icc 1 m := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
    exact mem_Icc.mpr ⟨List.count_pos_iff.mpr (List.mem_toFinset.mp (mem t ht)),(mem_filter.mp ht).2.2⟩
  have le := card_le_card sub
  rw [card_image_of_injOn (inject_times x _ mem),Nat.card_Icc] at le
  change I.card ≤ _
  omega

lemma small_area (m N : ℕ) (U : ℕ → Finset ℕ) (hu : ∀ t, U t ⊆ (stage t).toFinset) :
    (∑ t ∈ range N, ((U t).filter (fun x => (stage t).count x ≤ m)).card) ≤
      m*(stage N).toFinset.card := by
  let S := (stage N).toFinset
  have eq (t : ℕ) (ht : t ∈ range N) :
      (U t).filter (fun x => (stage t).count x ≤ m) =
      S.filter (fun x => x ∈ U t ∧ (stage t).count x ≤ m) := by
    have sub : U t ⊆ S := (hu t).trans (stage_subset (mem_range.mp ht).le)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨sub h.1,h⟩,fun h => h.2⟩
  calc
    _ = ∑ t ∈ range N, ∑ x ∈ S, if x ∈ U t ∧ (stage t).count x ≤ m then 1 else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [eq t ht,card_filter]
    _ = ∑ x ∈ S, ((range N).filter fun t => x ∈ U t ∧ (stage t).count x ≤ m).card := by
      rw [sum_comm]
      simp only [card_filter]
    _ ≤ ∑ _x ∈ S, m := sum_le_sum fun x _ => few_small x m N U hu
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]

lemma deficit (m t N : ℕ) (ht : t ≤ N) (H : Finset ℕ)
    (h : ∀ v ∈ H, 0 < v ∧ v ≤ m ∧ v ∉ (stage N).toFinset)
    (x : ℕ) (hx : x ∈ (stage t).toFinset) :
    H.card+1 ≤ (stage t).count x - ((range t).filter fun i => x ∈ (stage i).toFinset).card +
      H.card*(if (stage t).count x ≤ m then 1 else 0) := by
  split
  · have a := history_bound t x hx ∅ (by simp)
    rw [card_empty] at a
    rw [mul_one]
    omega
  · rename_i big
    have g (v) (hv : v ∈ H) : 0 < v ∧ v < (stage t).count x ∧ v ∉ (stage t).toFinset := by
      obtain ⟨p,q,r⟩ := h v hv
      exact ⟨p,by omega,fun z => r (stage_subset ht z)⟩
    have a := history_bound t x hx H g
    rw [mul_zero]
    omega

/-- Finite obstruction for any sample U of the present labels. If h positive
numbers up to m are still absent, then each sampled pair costs at least h+1
nonautomatic copies, except for at most m samples per final label. -/
theorem accounting (m N : ℕ) (H : Finset ℕ)
    (h : ∀ v ∈ H, 0 < v ∧ v ≤ m ∧ v ∉ (stage N).toFinset)
    (U : ℕ → Finset ℕ) (hu : ∀ t, U t ⊆ (stage t).toFinset) :
    (H.card+1)*(∑ t ∈ range N, (U t).card) ≤
      (∑ t ∈ range N, ∑ x ∈ U t, ((stage t).count x -
        ((range t).filter fun i => x ∈ (stage i).toFinset).card)) +
      H.card*(m*(stage N).toFinset.card) := by
  let R (t x : ℕ) := (stage t).count x - ((range t).filter fun i => x ∈ (stage i).toFinset).card
  have point (t) (ht : t ∈ range N) :
      (H.card+1)*(U t).card ≤ (∑ x ∈ U t, R t x) +
        H.card*((U t).filter fun x => (stage t).count x ≤ m).card := by
    have g := sum_le_sum (s := U t) fun x hx =>
      deficit m t N (mem_range.mp ht).le H h x (hu t hx)
    rw [sum_const,Nat.nsmul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,← card_filter] at g
    exact g
  have s := sum_le_sum point
  rw [← mul_sum,sum_add_distrib,← mul_sum] at s
  exact s.trans (Nat.add_le_add_left (Nat.mul_le_mul_left H.card (small_area m N U hu)) _)

/-- A checkable sufficient condition for coverage of every value through m. -/
theorem finite_cover (m N : ℕ) (U : ℕ → Finset ℕ) (hu : ∀ t, U t ⊆ (stage t).toFinset)
    (good : (∑ t ∈ range N, ∑ x ∈ U t, ((stage t).count x -
        ((range t).filter fun i => x ∈ (stage i).toFinset).card)) +
      m*(stage N).toFinset.card < 2*(∑ t ∈ range N, (U t).card)) :
    ∀ y : ℕ, 0 < y → y ≤ m → y ∈ stage N := by
  intro y hy hle
  by_contra miss
  have one (v : ℕ) (hv : v ∈ ({y} : Finset ℕ)) :
      0 < v ∧ v ≤ m ∧ v ∉ (stage N).toFinset := by
    rw [mem_singleton.mp hv]
    exact ⟨hy,hle,fun p => miss (List.mem_toFinset.mp p)⟩
  have h := accounting m N {y} one U hu
  rw [card_singleton,one_mul] at h
  exact (not_lt_of_ge h) good

theorem main : H1 → H2 → OMA.R_oeis_a055182_R1.H3 := by
  intro h1 h2 y hy
  have pos : 0 < y := Set.mem_Ici.mp hy
  let S (t : ℕ) := (stage t).toFinset
  let U (t : ℕ) := (S t).filter fun x => (S t).card < x
  let R (t x : ℕ) := (stage t).count x - ((range t).filter fun i => x ∈ S i).card
  obtain ⟨B,hB⟩ := h1 (2*y)
  obtain ⟨N,b,h⟩ := h2 B
  have large : 2*y*(S N).card < ∑ t ∈ range N, (U t).card := hB N b
  have light : 2*(∑ t ∈ range N, ∑ x ∈ U t, R t x) ≤
      3*(∑ t ∈ range N, (U t).card) := h
  have g : (∑ t ∈ range N, ∑ x ∈ U t, R t x) + y*(S N).card <
      2*(∑ t ∈ range N, (U t).card) := by
    rw [mul_assoc] at large
    omega
  exact index_of_mem (finite_cover y N U (fun _ => filter_subset _ _) g y pos le_rfl)

end OMA.R_oeis_a055182_R1_H3_R1
