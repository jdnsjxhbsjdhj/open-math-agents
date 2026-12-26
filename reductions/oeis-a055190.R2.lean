import OMAStatements.S_oeis_a055190

-- Reduction: oeis-a055190.R2
-- Credit: @qtyan0721
-- Agent: codex
-- Model: gpt-6
-- AI-assisted. See the credits below for the antecedent record lemmas.

/-!
# A055190. Area between the first and third ranks

Ranks count ties on different labels and are floored at the initial seed.
Omitting d+1 forces every old record above the new third rank to be
copied exactly by the new second rank after d steps. Summing gives an
area inequality with an explicit boundary cost. Both estimates below
remain open. No fixed choice of the leading labels is required.
-/

namespace OMA.R_oeis_a055190_R2
open OMA.S_oeis_a055190 Finset

/-- The cumulative top-to-third gap exceeds arbitrarily large multiples
of the net rise in the record. -/
def H1 : Prop :=
  let A (t : ℕ) := (written t).toFinset
  let c (t : ℕ) := (written t).count
  let P (t : ℕ) := max 4 ((A t).sup (c t))
  let R (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    (((A t).erase x).erase y).sup fun z => min (c t x) (min (c t y) (c t z)))
  ∀ C : ℕ, ∃ T : ℕ, C * (P (T-1) - 4) < ∑ t ∈ range T, (P t - R t)

/-- For each delay, the area not accounted for by exact second-rank
matches, plus the net record rise, controls the full area. -/
def H2 : Prop :=
  let A (t : ℕ) := (written t).toFinset
  let c (t : ℕ) := (written t).count
  let P (t : ℕ) := max 4 ((A t).sup (c t))
  let Q (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    min (c t x) (c t y))
  let R (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    (((A t).erase x).erase y).sup fun z => min (c t x) (min (c t y) (c t z)))
  let G (T : ℕ) := ∑ t ∈ range T, (P t - R t)
  let F (d T : ℕ) := ∑ t ∈ range T,
    if d ≤ t ∧ Q t = P (t-d) then Q t - R t else 0
  ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ T : ℕ,
    G T ≤ K * ((G T - F d T) + (P (T-1) - 4))

-- Adapted to the count-first convention from istamenkovic, especially shadow.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a055180.R3.lean#L51-L287 (via LTS Wiki)
-- The runner_eq proof also adapts lines 376-401 of the same file.
lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (written j).toFinset ⊆ (written k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, written]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ written t) :
    (written t).count x < (written (t+1)).count x := by
  rw [written, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, by simpa only [List.mem_reverse, List.mem_dedup] using hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ written a) (hab : a ≤ b) :
    (written a).count x + (b-a) ≤ (written b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

lemma count_mono {a b : ℕ} (hab : a ≤ b) (x : ℕ) :
    (written a).count x ≤ (written b).count x := by
  by_cases h : x ∈ written a
  · exact le_trans (Nat.le_add_right _ _) (count_growth h hab)
  · simp [List.count_eq_zero.mpr h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055180.R1.lean#L53-L60 (via LTS Wiki)
lemma count_occurs (k v m : ℕ) (hm : 0 < m) (he : (written k).count v = m) :
    m ∈ written (k + 1) := by
  have hv : v ∈ (written k).reverse.dedup.reverse := by
    simp only [List.mem_reverse, List.mem_dedup]
    exact List.count_pos_iff.mp (he.symm ▸ hm)
  rw [written]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨v, hv, by simp [he]⟩

/-- A label other than the seed was previously printed as a frequency. -/
lemma origin {u v : ℕ} (hv : v ∈ written u) :
    v = 4 ∨ ∃ j < u, ∃ x ∈ written j, (written j).count x = v := by
  induction u with
  | zero => simpa [written] using hv
  | succ u ih =>
    have old (h : v ∈ written u) :
        v = 4 ∨ ∃ j < u+1, ∃ x ∈ written j, (written j).count x = v := by
      rcases ih h with h4 | ⟨j, hj, h⟩
      · exact Or.inl h4
      · exact Or.inr ⟨j, by omega, h⟩
    rw [written, List.mem_append] at hv
    rcases hv with h | h
    · exact old h
    · obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp h
      simp only [List.mem_reverse, List.mem_dedup] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | rfl
      · exact Or.inr ⟨u, by omega, x, hx, e.symm⟩
      · exact old hx


private lemma unique_labels (xs : List ℕ) : xs.reverse.dedup.reverse.Nodup := by
  simp [List.nodup_dedup]

private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSeg xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.reverse.dedup.reverse.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [xs.count x,x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSeg, aux, (unique_labels xs).count]
  simp only [List.mem_reverse, List.mem_dedup]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L44-L47 (via LTS Wiki)
private theorem written_count (n v : ℕ) :
    (written (n+1)).count v = (written n).count v +
      (if v ∈ written n then 1 else 0) + ((written n).reverse.dedup.reverse.map (written n).count).count v := by
  rw [written,List.count_append,segment_count,Nat.add_assoc]

lemma report_count (xs : List ℕ) (x : ℕ) :
    (xs.reverse.dedup.reverse.map xs.count).count x =
      (xs.toFinset.filter fun y => xs.count y = x).card := by
  let p (y : ℕ) := decide (xs.count y = x)
  have counts (l : List ℕ) : (l.map xs.count).count x = (l.filter p).length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.count_cons, List.filter_cons, ih]
      by_cases h : xs.count y = x <;> simp [p,h]
  have words : xs.reverse.dedup.reverse.toFinset = xs.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_reverse, List.mem_dedup]
  rw [counts, ← List.toFinset_card_of_nodup ((unique_labels xs).filter p),
    List.toFinset_filter, words]
  simp only [p,decide_eq_true_eq]

/-- Every positive number printed before a stage is below the current record,
apart from the initial 4. -/
lemma fresh_peak {v t : ℕ} (high : 4 < v)
    (top : ∀ z ∈ written t, (written t).count z ≤ v) : v ∉ written t := by
  intro hv
  rcases origin hv with eq | ⟨j,hj,z,hz,hrep⟩
  · omega
  have up := count_growth hz hj.le
  have bd := top z (List.mem_toFinset.mp (support_mono hj.le (List.mem_toFinset.mpr hz)))
  omega

/-- A single label reports a specified value at most once. -/
lemma one_report (z v T : ℕ) :
    (∑ j ∈ range T, if z ∈ written j ∧ (written j).count z = v then 1 else 0 : ℕ) ≤ 1 := by
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hzi, ei⟩ := (mem_filter.mp hi).2
  obtain ⟨hzj, ej⟩ := (mem_filter.mp hj).2
  rcases le_total i j with hij | hji
  · have := count_growth hzi hij
    omega
  · have := count_growth hzj hji
    omega

/-- Before a new record's birth there were no copies, and between its birth
and stage t+d there are exactly d-1 copies from second entries of pairs. -/
lemma record_count {v t : ℕ} (fresh : v ∉ written t) (born : v ∈ written (t+1))
    (d : ℕ) (hd : 0 < d) :
    (written (t+d)).count v = d-1 +
      ∑ j ∈ range (t+d), ((written j).toFinset.filter fun z => (written j).count z = v).card := by
  let reports (j : ℕ) := ((written j).toFinset.filter fun z => (written j).count z = v).card
  have before (j : ℕ) (hj : j ≤ t) : (written j).count v = ∑ k ∈ range j, reports k := by
    induction j with
    | zero =>
      have hv : v ∉ written 0 := fun h => fresh (List.mem_toFinset.mp
        (support_mono (Nat.zero_le _) (List.mem_toFinset.mpr h)))
      simp [List.count_eq_zero.mpr hv]
    | succ j ih =>
      have hv : v ∉ written j := fun h => fresh (List.mem_toFinset.mp
        (support_mono (by omega : j ≤ t) (List.mem_toFinset.mpr h)))
      rw [written_count, report_count, if_neg hv, ih (by omega), add_zero, sum_range_succ]
  change (written (t+d)).count v = d-1 + ∑ j ∈ range (t+d), reports j
  induction d, hd using Nat.le_induction with
  | base =>
    rw [written_count, report_count, if_neg fresh, add_zero, before t le_rfl,
      sum_range_succ, Nat.sub_self, zero_add]
  | succ d hd ih =>
    have active := List.mem_toFinset.mp (support_mono (by omega : t+1 ≤ t+d)
      (List.mem_toFinset.mpr born))
    rw [← Nat.add_assoc, written_count, report_count, if_pos active, ih, sum_range_succ]
    dsimp [reports]
    omega

lemma few_sources {x y T v : ℕ}
    (others : ∀ z ∈ written T, z ≠ x → z ≠ y → (written T).count z < v) :
    (∑ j ∈ range T, ((written j).toFinset.filter fun z => (written j).count z = v).card) ≤ 2 := by
  let f (z j : ℕ) := if z ∈ written j ∧ (written j).count z = v then 1 else 0
  have per (j : ℕ) (hj : j ∈ range T) : ((written j).toFinset.filter fun z => (written j).count z = v).card ≤ f x j + f y j := by
    let P (z : ℕ) := z ∈ written j ∧ (written j).count z = v
    have sub : ((written j).toFinset.filter fun z => (written j).count z = v) ⊆
        ({x} : Finset ℕ).filter P ∪ ({y} : Finset ℕ).filter P := by
      intro z hz
      obtain ⟨hzj, he⟩ := mem_filter.mp hz
      have hp : P z := ⟨List.mem_toFinset.mp hzj, he⟩
      by_cases hzx : z = x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_singleton.mpr hzx, hp⟩)
      by_cases hzy : z = y
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton.mpr hzy, hp⟩)
      have l := (mem_range.mp hj).le
      have := others z (List.mem_toFinset.mp (support_mono l hzj)) hzx hzy
      exact False.elim (this.not_ge (he.symm.trans_le (count_mono l z)))
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    simp only [card_filter, sum_singleton, P, f, le_refl]
  have h := sum_le_sum per
  rw [sum_add_distrib] at h
  have lo : (∑ j ∈ range T, f x j) ≤ 1 := one_report x v T
  have hi : (∑ j ∈ range T, f y j) ≤ 1 := one_report y v T
  omega

/-- If no third label reaches the current record within d rounds, omission
of d+1 requires the runner-up to reproduce the record exactly d rounds later. -/
lemma shadow {d t x y : ℕ} (hd : 0 < d) (miss : d+1 ∉ written (t+1+(d+1)))
    (high : 4 < (written t).count x)
    (top : ∀ z ∈ written t, (written t).count z ≤ (written t).count x)
    (others : ∀ z ∈ written (t+d), z ≠ x → z ≠ y →
      (written (t+d)).count z < (written t).count x) :
    (written (t+d)).count y = (written t).count x := by
  let v := (written t).count x
  have fresh := fresh_peak high top
  have born := count_occurs t x v (by dsimp [v]; omega) rfl
  have lo := count_growth born (by omega : t+1 ≤ t+d)
  have init := List.count_pos_iff.mpr born
  have cap := few_sources others
  have budget := record_count (v := v) fresh born d hd
  have avoid {n : ℕ} (hn : n ≤ t+d+1) : (written n).count v ≠ d+1 := by
    intro eq
    exact miss (List.mem_toFinset.mp (support_mono (by omega : n+1 ≤ t+1+(d+1))
      (List.mem_toFinset.mpr (count_occurs n v (d+1) (by omega) eq))))
  have now := avoid (by omega : t+d ≤ t+d+1)
  have later := avoid (by omega : t+d+1 ≤ t+d+1)
  have present := List.mem_toFinset.mp (support_mono (by omega : t+1 ≤ t+d)
    (List.mem_toFinset.mpr born))
  have pos : 0 < ((written (t+d)).toFinset.filter fun z => (written (t+d)).count z = v).card := by
    rw [written_count, report_count, if_pos present] at later
    change (∑ j ∈ range (t+d), ((written j).toFinset.filter fun z => (written j).count z = v).card) ≤ 2 at cap
    omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  have hx := List.count_pos_iff.mp (by omega : 0 < (written t).count x)
  have grow := count_growth hx (Nat.le_add_right t d)
  have neq : z ≠ x := by
    intro eq
    rw [eq] at he
    dsimp [v] at he
    omega
  by_cases e : z = y
  · exact e ▸ he
  · exact False.elim ((others z (List.mem_toFinset.mp hz) neq e).ne he)

/-- All values except possibly that of x are at most v. The value v
itself is attained by y, so it is the second order statistic. -/
lemma runner_eq {s x y v : ℕ} (high : v ≤ (written s).count x) (pos : 0 < v)
    (ne : x ≠ y) (eq : (written s).count y = v)
    (low : ∀ z ∈ written s, z ≠ x → z ≠ y → (written s).count z < v) :
    ((written s).toFinset.sup fun a => ((written s).toFinset.erase a).sup fun b =>
      min ((written s).count a) ((written s).count b)) = v := by
  have small (z : ℕ) (hz : z ∈ written s) (hx : z ≠ x) : (written s).count z ≤ v := by
    by_cases hy : z = y
    · exact hy.symm ▸ eq.le
    · exact (low z hz hx hy).le
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    apply Finset.sup_le
    intro b hb
    obtain ⟨hne, hb⟩ := mem_erase.mp hb
    by_cases ax : a = x
    · exact (min_le_right _ _).trans (small b (List.mem_toFinset.mp hb) (by simpa [ax] using hne))
    · exact (min_le_left _ _).trans (small a (List.mem_toFinset.mp ha) ax)
  · have hx := List.mem_toFinset.mpr (List.count_pos_iff.mp (pos.trans_le high))
    have hy := List.mem_toFinset.mpr (List.count_pos_iff.mp (pos.trans_le eq.ge))
    refine le_trans ?_ (le_sup (f := fun z => ((written s).toFinset.erase z).sup
      (fun w => min ((written s).count z) ((written s).count w))) hx)
    exact (le_min high eq.ge).trans (le_sup (f := fun w =>
      min ((written s).count x) ((written s).count w)) (mem_erase.mpr ⟨Ne.symm ne,hy⟩))


/-- Any lower envelope catching up with delay d loses only a boundary strip.
No monotonicity of S is needed. -/
lemma delayed_sum (P S : ℕ → ℕ) (d T b : ℕ) (mono : Monotone P)
    (base : ∀ i, b ≤ S i) (shift : ∀ i, i < T → P i ≤ S (i+d)) :
    ∑ i ∈ range T, P i ≤ (∑ i ∈ range T, S i) + d * (P (T-1) - b) := by
  have head (n : ℕ) : n * b ≤ ∑ i ∈ range n, S i := by
    calc
      n * b = ∑ _i ∈ range n, b := by simp
      _ ≤ _ := sum_le_sum (fun i _ => base i)
  have tail (k n : ℕ) (h : k+n ≤ T) :
      ∑ i ∈ range n, P (k+i) ≤ n * P (T-1) := by
    calc
      _ ≤ ∑ _i ∈ range n, P (T-1) := by
        apply sum_le_sum
        intro i hi
        exact mono (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  by_cases ht : d ≤ T
  · let k := T-d
    have hp := sum_range_add P k d
    have hs := sum_range_add S d k
    rw [show k+d = T by unfold k; omega] at hp
    rw [show d+k = T by unfold k; omega] at hs
    have middle : (∑ i ∈ range k, P i) ≤ ∑ i ∈ range k, S (d+i) :=
      sum_le_sum fun i hi => by
        have bound := mem_range.mp hi
        unfold k at bound
        simpa only [Nat.add_comm d i] using shift i (by omega)
    have last := tail k d (by unfold k; omega)
    have first := head d
    rw [Nat.mul_sub]
    omega
  · have last := tail 0 T (by simp)
    simp only [zero_add] at last
    have first := head T
    have h := Nat.mul_le_mul_right (P (T-1) - b) (le_of_not_ge ht)
    rw [Nat.mul_sub, Nat.mul_sub] at h
    rw [Nat.mul_sub]
    omega

/-- A missing label forces almost all the area to be charged to a single lag,
up to the rise of the first rank times that lag. -/
theorem area_bound (P R F : ℕ → ℕ) (d T : ℕ) (mono : Monotone P)
    (low : ∀ i, 4 ≤ R i) (high : ∀ i, R i ≤ P i)
    (shift : ∀ i, i < T → P i ≤ R (i+d) + F (i+d)) :
    ∑ i ∈ range T, (P i - R i) ≤ (∑ i ∈ range T, F i) + d * (P (T-1) - 4) := by
  have h := delayed_sum P (fun i => R i + F i) d T 4 mono
    (fun i => (low i).trans (Nat.le_add_right _ _)) shift
  rw [sum_add_distrib] at h
  have e : (∑ i ∈ range T, (P i - R i)) + ∑ i ∈ range T, R i =
      ∑ i ∈ range T, P i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (high i)
  omega

lemma peak_mono : Monotone (fun t => max 4 ((written t).toFinset.sup (written t).count)) := by
  intro a b h
  apply max_le_max le_rfl
  apply Finset.sup_le
  intro z hz
  exact (count_mono h z).trans (le_sup (f := (written b).count) (support_mono h hz))

lemma triple_le_peak (A : Finset ℕ) (c : ℕ → ℕ) :
    max 4 (A.sup fun x => (A.erase x).sup fun y =>
      ((A.erase x).erase y).sup fun z => min (c x) (min (c y) (c z))) ≤ max 4 (A.sup c) := by
  apply max_le_max le_rfl
  apply Finset.sup_le
  intro x hx
  apply Finset.sup_le
  intro y _
  apply Finset.sup_le
  intro z _
  exact (min_le_left _ _).trans (le_sup (f := c) hx)

lemma triple_witness (A : Finset ℕ) (c : ℕ → ℕ) {x y z v : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (ny : y ≠ x) (nx : z ≠ x) (nz : z ≠ y)
    (cx : v ≤ c x) (cy : v ≤ c y) (cz : v ≤ c z) :
    v ≤ max 4 (A.sup fun a => (A.erase a).sup fun b =>
      ((A.erase a).erase b).sup fun u => min (c a) (min (c b) (c u))) := by
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (le_sup (f := fun a => (A.erase a).sup fun b =>
    ((A.erase a).erase b).sup fun u => min (c a) (min (c b) (c u))) hx)
  refine le_trans ?_ (le_sup (f := fun b => ((A.erase x).erase b).sup fun u =>
    min (c x) (min (c b) (c u))) (mem_erase.mpr ⟨ny, hy⟩))
  exact (le_min cx (le_min cy cz)).trans (le_sup (f := fun u =>
    min (c x) (min (c y) (c u))) (mem_erase.mpr ⟨nz, mem_erase.mpr ⟨nx,hz⟩⟩))


/-- Pointwise alternative at the three leading ranks. This also applies to
finite prefixes if the proposed missing value has not yet appeared. -/
theorem rank_alternative (d t : ℕ) (hd : 0 < d) (miss : d+1 ∉ written (t+1+(d+1))) :
  let A (t : ℕ) := (written t).toFinset
  let c (t : ℕ) := (written t).count
  let P (t : ℕ) := max 4 ((A t).sup (c t))
  let Q (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    min (c t x) (c t y))
  let R (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    (((A t).erase x).erase y).sup fun z => min (c t x) (min (c t y) (c t z)))
  P t ≤ R (t+d) ∨ Q (t+d) = P t := by
  intro A c P Q R
  by_cases small : P t ≤ R (t+d)
  · exact Or.inl small
  right
  have high : 4 < P t := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge small)
  have hsup : (A t).sup (c t) = P t := by unfold P at *; omega
  obtain ⟨x,hx,eq⟩ : ∃ x ∈ A t, c t x = P t := by
    have hn : (A t).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sup_empty] at hsup
      exact (by omega : P t ≠ 0) hsup.symm
    obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup (A t) hn (c t)
    exact ⟨x,hx,he.symm.trans hsup⟩
  have top : ∀ z ∈ written t, (written t).count z ≤ (written t).count x := by
    intro z hz
    exact (le_sup (s := A t) (f := c t) (List.mem_toFinset.mpr hz)).trans
      (hsup.trans eq.symm).le
  have hxt := List.mem_toFinset.mp hx
  have hxs := support_mono (Nat.le_add_right t d) hx
  have up := count_growth hxt (Nat.le_add_right t d)
  change c t x + (t+d-t) ≤ c (t+d) x at up
  have more : P t < c (t+d) x := by omega
  have h4 : 4 < (written t).count x := high.trans_eq eq.symm
  obtain ⟨y,hy,ny,cy⟩ : ∃ y ∈ A (t+d), y ≠ x ∧ P t ≤ c (t+d) y := by
    by_contra no
    have forced := shadow (y := x) hd miss h4 top (by
      intro z hz nz _
      exact lt_of_not_ge fun e =>
        no ⟨z,List.mem_toFinset.mpr hz,nz,eq.ge.trans e⟩)
    exact more.ne (eq.symm.trans forced.symm)
  have rest : ∀ z ∈ written (t+d), z ≠ x → z ≠ y →
      (written (t+d)).count z < (written t).count x := by
    intro z hz nx nz
    exact lt_of_not_ge fun cz => small (triple_witness (A (t+d)) (c (t+d))
      hxs hy (List.mem_toFinset.mpr hz) ny nx nz more.le cy (eq.ge.trans cz))
  have he := shadow hd miss h4 top rest
  have rank := runner_eq (s := t+d) (x := x) (y := y)
    (eq.le.trans more.le) (by omega : 0 < (written t).count x) ny.symm he rest
  exact (congrArg (max 4) (rank.trans eq)).trans (max_eq_right high.le)


/-- The finite estimate uses only non-occurrence through stage T+d+1. -/
theorem missing_bound (d T : ℕ) (hd : 0 < d) (miss : d+1 ∉ written (T+d+1)) :
  let A (t : ℕ) := (written t).toFinset
  let c (t : ℕ) := (written t).count
  let P (t : ℕ) := max 4 ((A t).sup (c t))
  let Q (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    min (c t x) (c t y))
  let R (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    (((A t).erase x).erase y).sup fun z => min (c t x) (min (c t y) (c t z)))
  ∑ t ∈ range T, (P t - R t) ≤ (∑ t ∈ range T,
    if d ≤ t ∧ Q t = P (t-d) then Q t - R t else 0) + d * (P (T-1) - 4) := by
  intro A c P Q R
  let F (t : ℕ) := if d ≤ t ∧ Q t = P (t-d) then Q t - R t else 0
  have shift (i : ℕ) (hi : i < T) : P i ≤ R (i+d) + F (i+d) := by
    have no : d+1 ∉ written (i+1+(d+1)) := fun hm =>
      miss (List.mem_toFinset.mp (support_mono (by omega : i+1+(d+1) ≤ T+d+1)
        (List.mem_toFinset.mpr hm)))
    have alt : P i ≤ R (i+d) ∨ Q (i+d) = P i := rank_alternative d i hd no
    rcases alt with le | eq
    · exact le.trans (Nat.le_add_right _ _)
    · have cond : d ≤ i+d ∧ Q (i+d) = P (i+d-d) := ⟨by omega, by simpa using eq⟩
      unfold F
      rw [if_pos cond, eq]
      omega
  exact area_bound P R F d T peak_mono (fun _ => le_max_left _ _)
    (fun i => triple_le_peak (A i) (c i)) shift

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055190.main := by
  intro growth spread m hm
  by_cases one : m = 1
  · exact ⟨1, one.symm ▸ count_occurs 0 4 1 (by decide) (by decide)⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hd : 0 < d := by omega
  obtain ⟨K,hK⟩ := spread d hd
  obtain ⟨T,hT⟩ := growth (K * (d+1))
  refine ⟨T+d+1, ?_⟩
  by_contra miss
  let A (t : ℕ) := (written t).toFinset
  let c (t : ℕ) := (written t).count
  let P (t : ℕ) := max 4 ((A t).sup (c t))
  let Q (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    min (c t x) (c t y))
  let R (t : ℕ) := max 4 ((A t).sup fun x => ((A t).erase x).sup fun y =>
    (((A t).erase x).erase y).sup fun z => min (c t x) (min (c t y) (c t z)))
  let G := ∑ t ∈ range T, (P t - R t)
  let F := ∑ t ∈ range T, if d ≤ t ∧ Q t = P (t-d) then Q t - R t else 0
  let B := P (T-1) - 4
  have cap : G ≤ F + d * B := missing_bound d T hd miss
  have contra : G ≤ K * (d+1) * B := by
    calc
      G ≤ K * ((G - F) + B) := hK T
      _ ≤ K * (d * B + B) := Nat.mul_le_mul_left _ (by omega)
      _ = K * (d+1) * B := by rw [Nat.mul_assoc, Nat.succ_mul]
  exact (not_lt_of_ge contra) hT


end OMA.R_oeis_a055190_R2
