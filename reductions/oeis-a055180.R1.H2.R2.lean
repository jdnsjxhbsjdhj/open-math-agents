import OMAReductions.R_oeis_a055180_R1

-- Reduction oeis-a055180.R1.H2.R2 of step oeis-a055180.R1.H2
-- Credit: @flash631


/-!
# A summatory criterion for A055180

Write A(t) for the count of 1, B(t) for the count of 2 and R(t) for
the largest count among labels other than 1. If m never occurs as a
count, then A(t) ≤ 4 + R(t+m). Indeed if the report A(t) is above the
seed and stays out of reach of every rival, the fresh label A(t)
gains exactly one copy a round and reaches m.

Summing that delay inequality leaves at most m boundary terms. Thus
it suffices that the accumulated lead of 1 over 2 outgrows the cost
of the boundary, while the accumulated excess of R over B stays
bounded on that scale. Both estimates concern the original sequence
and neither uses an assumed missing integer.
-/

namespace OMA.R_oeis_a055180_R1_H2_R2
open OMA.S_oeis_a055180 Finset

/-- The total lead over 2 has no uniform bound in units of the final count of 1
plus the number of stages. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ T : ℕ,
    (∑ t ∈ range T, (stage t).count 2) + N * ((stage T).count 1 + T + 1) <
      ∑ t ∈ range T, (stage t).count 1

/-- The total advantage of the strongest rival over 2 admits such a bound.
This allows other rivals to overtake 2 arbitrarily often. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ T : ℕ,
    (∑ t ∈ range T, ((stage t).toFinset.erase 1).sup (fun y => (stage t).count y)) ≤
      (∑ t ∈ range T, (stage t).count 2) + K * ((stage T).count 1 + T + 1)

-- Credit: @istamenkovic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a055180.R3.lean#L51-L79 (via LTS Wiki)
lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (stage j).toFinset ⊆ (stage k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, stage]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ stage t) :
    (stage t).count x < (stage (t+1)).count x := by
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ stage a) (hab : a ≤ b) :
    (stage a).count x + (b-a) ≤ (stage b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

lemma count_mono {a b : ℕ} (hab : a ≤ b) (x : ℕ) :
    (stage a).count x ≤ (stage b).count x := by
  by_cases h : x ∈ stage a
  · exact le_trans (Nat.le_add_right _ _) (count_growth h hab)
  · simp [List.count_eq_zero.mpr h]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a055180.R3.lean#L90-L221 (via LTS Wiki)
/-- A label other than the seed was previously printed as a frequency. -/
lemma origin {u v : ℕ} (hv : v ∈ stage u) :
    v = 4 ∨ ∃ j < u, ∃ x ∈ stage j, (stage j).count x = v := by
  induction u with
  | zero => simpa [stage] using hv
  | succ u ih =>
    have old (h : v ∈ stage u) :
        v = 4 ∨ ∃ j < u+1, ∃ x ∈ stage j, (stage j).count x = v := by
      rcases ih h with h4 | ⟨j, hj, h⟩
      · exact Or.inl h4
      · exact Or.inr ⟨j, by omega, h⟩
    rw [stage, List.mem_append] at hv
    rcases hv with h | h
    · exact old h
    · obtain ⟨x, hx, e⟩ := List.mem_flatMap.mp h
      rw [List.mem_eraseDups] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | e
      · exact old hx
      · exact Or.inr ⟨u, by omega, x, hx, e.symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L11-L27 (via LTS Wiki)
private lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (l acc : List ℕ) (ha : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using ha
    | cons x l ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih _ ha
      · rename_i hn
        apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_,ha⟩
        intro hx
        have h : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
        simp_all
  exact aux xs [] (by simp)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L29-L42 (via LTS Wiki)
private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSegment xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.eraseDups.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [x,xs.count x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSegment, aux, (unique_labels xs).count]
  simp only [List.mem_eraseDups]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L44-L47 (via LTS Wiki)
private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

lemma report_count (xs : List ℕ) (x : ℕ) :
    (xs.eraseDups.map xs.count).count x =
      (xs.toFinset.filter fun y => xs.count y = x).card := by
  let p (y : ℕ) := decide (xs.count y = x)
  have counts (l : List ℕ) : (l.map xs.count).count x = (l.filter p).length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.count_cons, List.filter_cons, ih]
      by_cases h : xs.count y = x <;> simp [p,h]
  have words : xs.eraseDups.toFinset = xs.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_eraseDups]
  rw [counts, ← List.toFinset_card_of_nodup ((unique_labels xs).filter p),
    List.toFinset_filter, words]
  simp only [p,decide_eq_true_eq]

/-- Every positive number printed before a stage is below the current record,
apart from the initial 4. -/
lemma fresh_peak {v t : ℕ} (high : 4 < v)
    (top : ∀ z ∈ stage t, (stage t).count z ≤ v) : v ∉ stage t := by
  intro hv
  rcases origin hv with eq | ⟨j,hj,z,hz,hrep⟩
  · omega
  have up := count_growth hz hj.le
  have bd := top z (List.mem_toFinset.mp (support_mono hj.le (List.mem_toFinset.mpr hz)))
  omega

/-- A single label reports a specified value at most once. -/
lemma one_report (z v T : ℕ) :
    (∑ j ∈ range T, if z ∈ stage j ∧ (stage j).count z = v then 1 else 0 : ℕ) ≤ 1 := by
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
and stage t+d there are exactly d-1 copies from first entries of pairs. -/
lemma record_count {v t : ℕ} (fresh : v ∉ stage t) (born : v ∈ stage (t+1))
    (d : ℕ) (hd : 0 < d) :
    (stage (t+d)).count v = d-1 +
      ∑ j ∈ range (t+d), ((stage j).toFinset.filter fun z => (stage j).count z = v).card := by
  let reports (j : ℕ) := ((stage j).toFinset.filter fun z => (stage j).count z = v).card
  have before (j : ℕ) (hj : j ≤ t) : (stage j).count v = ∑ k ∈ range j, reports k := by
    induction j with
    | zero =>
      have hv : v ∉ stage 0 := fun h => fresh (List.mem_toFinset.mp
        (support_mono (Nat.zero_le _) (List.mem_toFinset.mpr h)))
      simp [List.count_eq_zero.mpr hv]
    | succ j ih =>
      have hv : v ∉ stage j := fun h => fresh (List.mem_toFinset.mp
        (support_mono (by omega : j ≤ t) (List.mem_toFinset.mpr h)))
      rw [stage_count, report_count, if_neg hv, ih (by omega), add_zero, sum_range_succ]
  change (stage (t+d)).count v = d-1 + ∑ j ∈ range (t+d), reports j
  induction d, hd using Nat.le_induction with
  | base =>
    rw [stage_count, report_count, if_neg fresh, add_zero, before t le_rfl,
      sum_range_succ, Nat.sub_self, zero_add]
  | succ d hd ih =>
    have active := List.mem_toFinset.mp (support_mono (by omega : t+1 ≤ t+d)
      (List.mem_toFinset.mpr born))
    rw [← Nat.add_assoc, stage_count, report_count, if_pos active, ih, sum_range_succ]
    dsimp [reports]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a055180.R3.lean#L223-L248 (via LTS Wiki)
-- The estimate below specializes the source bound to a single reporter.
/-- If the count of x at t is higher than the seed and still higher than
every other count at t+m, then that number itself has count m at t+m. -/
lemma isolated_report {x t m : ℕ} (hm : 0 < m) (high : 4 < (stage t).count x)
    (sep : ∀ z ∈ stage (t+m), z ≠ x → (stage (t+m)).count z < (stage t).count x) :
    (stage (t+m)).count ((stage t).count x) = m := by
  let v := (stage t).count x
  have fresh : v ∉ stage t := by
    apply fresh_peak high
    intro z hz
    by_cases he : z = x
    · subst z; exact le_rfl
    have lt := sep z (OMA.R_oeis_a055180_R1.stage_mono (Nat.le_add_right t m) hz) he
    exact (count_mono (Nat.le_add_right t m) z).trans lt.le
  have born : v ∈ stage (t+1) :=
    OMA.R_oeis_a055180_R1.count_occurs t x v (lt_trans (by decide) high) rfl
  have per (j : ℕ) (hj : j ∈ range (t+m)) :
      ((stage j).toFinset.filter fun z => (stage j).count z = v).card ≤
        if x ∈ stage j ∧ (stage j).count x = v then 1 else 0 := by
    let P (z : ℕ) := z ∈ stage j ∧ (stage j).count z = v
    have sub : ((stage j).toFinset.filter fun z => (stage j).count z = v) ⊆
        ({x} : Finset ℕ).filter P := by
      intro z hz
      obtain ⟨hzj, he⟩ := mem_filter.mp hz
      have l := (mem_range.mp hj).le
      refine mem_filter.mpr ⟨mem_singleton.mpr ?_, List.mem_toFinset.mp hzj, he⟩
      by_contra hne
      have h := sep z (List.mem_toFinset.mp (support_mono l hzj)) hne
      exact h.not_ge (he.symm.trans_le (count_mono l z))
    exact (card_le_card sub).trans (by simp only [card_filter, sum_singleton, P, le_refl])
  have hi := (sum_le_sum per).trans (one_report x v (t+m))
  have lo := count_growth born (show t+1 ≤ t+m by omega)
  have hp := List.count_pos_iff.mpr born
  change (stage (t+m)).count v = m
  have hr := record_count fresh born m hm
  omega

/-- A missing count forces another label to reach at least the same height
within m more stages. The 4 covers the initial seed. -/
lemma delay {m : ℕ} (hm : 0 < m) (miss : ∀ k v, (stage k).count v ≠ m) (t : ℕ) :
    (stage t).count 1 ≤ 4 +
      ((stage (t+m)).toFinset.erase 1).sup (fun y => (stage (t+m)).count y) := by
  by_contra! h
  apply miss (t+m) ((stage t).count 1)
  apply isolated_report hm (by omega)
  intro z hz hne
  have hb := Finset.le_sup (f := fun y => (stage (t+m)).count y)
    (mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hz⟩)
  exact lt_of_le_of_lt hb (by omega)

/-- At most m summands are lost when removing the delay. -/
lemma lag_sum_bound (a b : ℕ → ℕ) (m T : ℕ) (ha : Monotone a)
    (h : ∀ j, a j ≤ 4 + b (j + m)) :
    (∑ j ∈ range T, a j) ≤ (∑ j ∈ range T, b j) + 4 * T + m * a T := by
  have tail (k r : ℕ) (e : k+r = T) : (∑ j ∈ range r, a (k+j)) ≤ r * a T := by
    calc
      _ ≤ ∑ _j ∈ range r, a T := by
        refine sum_le_sum fun j hj => ha ?_
        have := mem_range.mp hj
        omega
      _ = _ := by simp
  by_cases hm : T ≤ m
  · have hs := tail 0 T (by omega)
    simp only [zero_add] at hs
    exact (hs.trans (Nat.mul_le_mul_right (a T) hm)).trans (Nat.le_add_left _ _)
  obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le (show m ≤ T by omega)
  have ht := tail k m (by omega)
  have hfirst : (∑ j ∈ range k, a j) ≤ 4 * k + ∑ j ∈ range k, b (m+j) := by
    calc
      _ ≤ ∑ j ∈ range k, (4 + b (m+j)) :=
        sum_le_sum (fun j _ => by simpa only [Nat.add_comm j m] using h j)
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have ea := sum_range_add a k m
  have eb := sum_range_add b m k
  rw [show k+m = T by omega] at ea
  rw [← he] at eb
  omega

theorem main : H1 → H2 → OMA.R_oeis_a055180_R1.H2 := by
  intro lead rivals m hm _
  obtain ⟨K, hK⟩ := rivals
  obtain ⟨T, hT⟩ := lead (K + 4 + m)
  by_contra! miss
  have h := lag_sum_bound (fun t => (stage t).count 1)
    (fun t => ((stage t).toFinset.erase 1).sup (fun y => (stage t).count y))
    m T (fun _ _ hab => count_mono hab 1) (delay (by omega) miss)
  have he := hK T
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add m, Nat.mul_add m] at hT
  omega

end OMA.R_oeis_a055180_R1_H2_R2
