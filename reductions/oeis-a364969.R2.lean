import OMAStatements.S_oeis_a364969

/-!
A364969. Eventual parity of first passages.

At the first visit to a new global multiplicity k, let x be the winning
label. If this happens at an odd step, the previous even label has just
made its x-th visit, and x has already appeared k-1 times. The bounds
H1 and H2 put 4^x strictly between consecutive integers in this case.
The base 4 is a candidate separator suggested by finite experiments.
Neither asymptotic estimate is proved here.

Even first passages print the rank next. This gives a cofinite range.
The last occurrence argument upgrades that conclusion to all labels,
without having to know either threshold.
Credit: @alan008
Source: https://oeis.org/A364969
-/

namespace OMA.R_oeis_a364969_R2
open OMA.S_oeis_a364969

/-- For sufficiently high new records, the winning label is logarithmically
small in the record. The leader may change without any fixed bound. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, B ≤ (pre (n+1)).count (a (n+1)) →
    (∀ y, (pre n).count y < (pre (n+1)).count (a (n+1))) →
    4 ^ a (n+1) < (pre (n+1)).count (a (n+1))

/-- At sufficiently late even steps the output rank r has not yet been
seen 4^r times. Only its own multiplicity is tested. -/
def H2 : Prop := ∃ T : ℕ, ∀ n : ℕ, T ≤ n → 0 < n → n % 2 = 0 →
    let r := (pre n).count (a n)
    (pre n).count r < 4 ^ r

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7187e546694baf1c620290f2d5b2bee1eafc2b4a/reductions/oeis-a364969.R1.H2.R1.lean (via LTS Wiki)
theorem appended (index : ℕ) : ∃ value, pre (index + 1) = pre index ++ [value] := by
  rcases Nat.eq_zero_or_pos index with rfl | positive
  · exact ⟨1, rfl⟩
  · simp only [pre, if_neg (Nat.ne_of_gt positive)]
    split <;> exact ⟨_, rfl⟩

theorem prefix_size (index : ℕ) : (pre index).length = index := by
  induction index with
  | zero => rfl
  | succ index ih =>
    obtain ⟨value, step⟩ := appended index
    simp [step, ih]

theorem appended_value {index value : ℕ} (step : pre (index + 1) = pre index ++ [value]) :
    a (index + 1) = value := by
  rw [a, step, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by simp [prefix_size])]
  simp [prefix_size]

theorem prefix_step (index : ℕ) : pre (index + 1) = pre index ++ [a (index + 1)] := by
  obtain ⟨value, step⟩ := appended index
  rwa [appended_value step]

theorem prefix_list (index : ℕ) : pre index = (List.range index).map (fun offset => a (offset + 1)) := by
  induction index with
  | zero => rfl
  | succ index ih => rw [prefix_step, ih, List.range_succ, List.map_append]; rfl

theorem prefix_member {position index : ℕ} (positive : 0 < position) (bounded : position ≤ index) :
    a position ∈ pre index := by
  rw [prefix_list]
  exact List.mem_map.mpr ⟨position - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩

theorem previous_value {index : ℕ} (positive : 0 < index) : (pre index).getLastD 0 = a index := by
  obtain ⟨before, rfl⟩ : ∃ before, index = before + 1 := ⟨index - 1, by omega⟩
  rw [prefix_step]; simp

theorem even_lookup {index : ℕ} (positive : 0 < index) (even : (index + 1) % 2 = 0)
    (lower : 0 < a index) (upper : a index ≤ index) : a (index + 1) = a (a index) := by
  have step : pre (index + 1) = pre index ++ [(pre index).getD ((pre index).getLastD 0 - 1) 0] := by
    simp only [pre, if_neg (Nat.ne_of_gt positive), if_pos even]
  rw [appended_value step, previous_value positive, prefix_list]
  have offset : a index - 1 < index := by omega
  simp [List.getD_eq_getElem?_getD, offset, Nat.sub_add_cancel (by omega : 1 ≤ a index)]

theorem odd_rank {index : ℕ} (positive : 0 < index) (odd : (index + 1) % 2 = 1) :
    a (index + 1) = (pre index).count (a index) := by
  have step : pre (index + 1) = pre index ++ [(pre index).count ((pre index).getLastD 0)] := by
    simp only [pre, if_neg (Nat.ne_of_gt positive), if_neg (by omega : (index + 1) % 2 ≠ 0)]
  rw [appended_value step, previous_value positive]

theorem bounds (index : ℕ) (positive : 0 < index) :
    0 < a index ∧ a index ≤ max 1 (index - 1) := by
  induction index using Nat.strong_induction_on with
  | _ index ih =>
    rcases (show index = 1 ∨ 2 ≤ index by omega) with rfl | larger
    · decide
    obtain ⟨before, rfl⟩ : ∃ before, index = before + 1 := ⟨index - 1, by omega⟩
    obtain ⟨lower, upper⟩ := ih before (by omega) (by omega)
    have upper' : a before ≤ before := by omega
    by_cases even : (before + 1) % 2 = 0
    · rw [even_lookup (by omega) even lower upper']
      obtain ⟨pl, pu⟩ := ih (a before) (by omega) lower
      exact ⟨pl, by omega⟩
    · rw [odd_rank (by omega) (by omega)]
      have upperCount := List.count_le_length (l := pre before) (a := a before)
      rw [prefix_size] at upperCount
      exact ⟨List.count_pos_iff.mpr (prefix_member (by omega) le_rfl), by omega⟩

theorem read_even {index : ℕ} (positive : 0 < index) (even : (index + 1) % 2 = 0) :
    a (index + 1) = a (a index) := by
  obtain ⟨lower, upper⟩ := bounds index positive
  exact even_lookup positive even lower (by omega)

theorem rank_step (index label : ℕ) : (pre (index + 1)).count label =
    (pre index).count label + if a (index + 1) = label then 1 else 0 := by
  rw [prefix_step, List.count_append]
  by_cases equal : a (index + 1) = label <;> simp [equal]

theorem rank_monotone (label : ℕ) : Monotone (fun index => (pre index).count label) := by
  apply monotone_nat_of_le_succ
  intro index
  rw [rank_step]; omega

theorem ranks_unbounded {label : ℕ} (recurs : Set.Infinite {index : ℕ | a index = label})
    (target : ℕ) : ∃ index, target ≤ (pre index).count label := by
  induction target with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ target ih =>
    obtain ⟨index, count⟩ := ih
    obtain ⟨later, equal, grows⟩ := recurs.exists_gt index
    change a later = label at equal
    obtain ⟨before, rfl⟩ : ∃ before, later = before + 1 := ⟨later - 1, by omega⟩
    have comparison := rank_monotone label (show index ≤ before by omega)
    dsimp only at comparison
    exact ⟨before + 1, by rw [rank_step, if_pos equal]; omega⟩

theorem rank_hit {label : ℕ} (recurs : Set.Infinite {index : ℕ | a index = label})
    {target : ℕ} (positive : 0 < target) : ∃ index, a index = label ∧ (pre index).count label = target := by
  classical
  have possible := ranks_unbounded recurs target
  have first := Nat.find_spec possible
  have nonzero : Nat.find possible ≠ 0 := by
    intro eqzero
    rw [eqzero] at first; simp [pre] at first; omega
  obtain ⟨before, equation⟩ : ∃ before, Nat.find possible = before + 1 := ⟨Nat.find possible - 1, by omega⟩
  have small := Nat.find_min possible (show before < Nat.find possible by omega)
  rw [equation, rank_step] at first
  by_cases equal : a (before + 1) = label
  · rw [if_pos equal] at first
    exact ⟨before + 1, equal, by rw [rank_step, if_pos equal]; omega⟩
  · rw [if_neg equal] at first; omega

theorem recurrence_descends {label : ℕ} (large : 2 ≤ label)
    (recurs : Set.Infinite {index : ℕ | a index = label}) :
    Set.Infinite {index : ℕ | a index = a label} := by
  classical
  by_contra notRecurring
  have finite : Set.Finite {index : ℕ | a index = a label} := not_not.mp notRecurring
  obtain ⟨last, atLast, maximal⟩ := Set.exists_max_image _ id finite ⟨label, rfl⟩
  change a last = a label at atLast
  change ∀ position, a position = a label → position ≤ last at maximal
  have below := maximal label rfl
  have notFull : (pre last).count label < last := by
    apply (show (pre last).count label < (pre last).length → (pre last).count label < last by simp [prefix_size])
    apply List.count_lt_length_iff.mpr
    have one : a 1 = 1 := by decide
    exact ⟨a 1, prefix_member (by omega) (by omega), by omega⟩
  obtain ⟨position, atPosition, rank⟩ := rank_hit recurs (show 0 < last by omega)
  have past : last < position := by
    by_contra! earlier
    have h := rank_monotone label earlier
    dsimp only at h; omega
  have even : position % 2 = 0 := by
    by_contra odd
    have next := read_even (index := position) (by omega) (by omega)
    rw [atPosition] at next
    have tooLate := maximal (position + 1) next
    omega
  have next := odd_rank (index := position) (by omega) (by omega)
  rw [atPosition, rank] at next
  have again := read_even (index := position + 1) (by omega) (by omega)
  rw [next, atLast] at again
  have tooLate := maximal (position + 1 + 1) again
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7187e546694baf1c620290f2d5b2bee1eafc2b4a/reductions/oeis-a364969.R1.H2.R2.lean (via LTS Wiki)
theorem some_count_ge (B : ℕ) : ∃ n x : ℕ, B ≤ (pre n).count x := by
  by_contra! hbound
  have ha : ∀ n : ℕ, a n ≤ max B 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · simp [a, pre]
      by_cases hn : n = 0
      · subst n
        exact (show a 1 = 1 by rfl).le.trans (le_max_right _ _)
      have hn1 : 1 ≤ n := by omega
      by_cases he : (n + 1) % 2 = 0
      · obtain ⟨hc, hd⟩ := bounds n hn1
        rw [read_even hn1 he]
        exact ih _ (show a n < n + 1 by omega)
      · rw [odd_rank hn1 (by omega)]
        exact (hbound n (a n)).le.trans (le_max_left _ _)
  let n := (max B 1 + 1) * B + 1
  have hcard : (pre n).toFinset.card ≤ max B 1 + 1 := by
    rw [← Finset.card_range (max B 1 + 1)]
    apply Finset.card_le_card
    intro x hx
    rw [List.mem_toFinset, prefix_list] at hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (ha (i + 1)))
  have hs : (∑ x ∈ (pre n).toFinset, (pre n).count x) ≤ (pre n).toFinset.card * B := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (s := (pre n).toFinset) (f := (pre n).count)
        (n := B) fun x _ => (hbound n x).le)
  rw [List.sum_toFinset_count_eq_length, prefix_size] at hs
  exact Nat.not_succ_le_self _ (hs.trans (Nat.mul_le_mul_right B hcard))

theorem full_of_recurring_one (recurs : Set.Infinite {i | a i = 1}) :
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  intro k hk
  by_cases small : k = 1
  · exact ⟨1, le_rfl, small.symm⟩
  obtain ⟨j,hj,hcount⟩ := rank_hit recurs hk
  have two : 2 ≤ j := by
    by_contra! h
    have := List.count_le_length (a := 1) (l := pre j)
    rw [prefix_size, hcount] at this
    omega
  have ev : j % 2 = 0 := by
    by_contra he
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1+1 := ⟨j-2, by omega⟩
    have hi := bounds i (by omega)
    have earlier : a (i+1) ∈ pre i := by
      rw [read_even (by omega) (by omega)]
      exact prefix_member hi.1 (by omega)
    have pos := List.count_pos_iff.mpr earlier
    rw [odd_rank (by omega) (by omega), rank_step, if_pos rfl] at hj
    omega
  exact ⟨j+1, by omega, by rw [odd_rank (by omega) (by omega), hj, hcount]⟩

theorem finite_if_gap {r : ℕ} (hr : 1 ≤ r) (gap : ∀ j, 1 ≤ j → a j ≠ r) (x : ℕ) :
    Set.Finite {i | a i = x} := by
  by_contra recurs
  change Set.Infinite {i | a i = x} at recurs
  have pos : 1 ≤ x := by
    obtain ⟨i,hi,h⟩ := recurs.exists_gt 0
    exact (show a i = x from hi) ▸ (bounds i h).1
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases small : x = 1
    · subst x
      obtain ⟨n, hn, hit⟩ := full_of_recurring_one recurs r hr
      exact gap n hn hit
    have b := bounds x pos
    exact ih (a x) (by omega) (recurrence_descends (by omega) recurs) b.1

/-- Beyond both thresholds every first passage of a global count level
must be even, so the very next position writes the level. -/
theorem eventual_hits (h1 : H1) (h2 : H2) :
    ∃ B : ℕ, ∀ k ≥ B, ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  classical
  obtain ⟨B,hB⟩ := h1
  obtain ⟨T,hT⟩ := h2
  refine ⟨B+T+3, fun k hk => ?_⟩
  have ex := some_count_ge k
  obtain ⟨x,hx⟩ := Nat.find_spec ex
  have hlen := List.count_le_length (a := x) (l := pre (Nat.find ex))
  rw [prefix_size] at hlen
  obtain ⟨n, en⟩ : ∃ n, Nat.find ex = n+1 := ⟨Nat.find ex - 1, by omega⟩
  have prev (y : ℕ) : (pre n).count y < k := by
    exact Nat.lt_of_not_ge (fun h => Nat.find_min ex (show n < Nat.find ex by omega) ⟨y,h⟩)
  have htime := hx.trans hlen
  rw [en, rank_step] at hx
  have p := prev x
  have hit : a (n+1) = x := by
    by_contra h
    rw [if_neg h] at hx
    omega
  rw [if_pos hit] at hx
  have level : (pre (n+1)).count (a (n+1)) = k := by
    rw [hit, rank_step, if_pos hit]
    omega
  have ev : (n+1)%2 = 0 := by
    by_contra h
    have low := hB n (by omega) (by rw [level]; exact prev)
    have high := hT n (by omega) (by omega) (by omega)
    dsimp only at high
    rw [← odd_rank (by omega) (by omega : (n+1)%2 = 1)] at high
    rw [rank_step, if_pos rfl] at low
    omega
  exact ⟨n+1+1, by omega, by rw [odd_rank (by omega) (by omega), level]⟩

/-- Every attained index forces a strictly later copy of its entry. -/
theorem copy_later {j : ℕ} (h : ∃ n : ℕ, 1 ≤ n ∧ a n = j) :
    ∃ i, j < i ∧ a i = a j := by
  classical
  obtain ⟨pos, hit⟩ := Nat.find_spec h
  have bound := (bounds _ pos).2
  have odd : (Nat.find h + 1)%2 = 0 := by
    by_contra he
    obtain ⟨n,en⟩ : ∃ n, Nat.find h = n+1 := ⟨Nat.find h - 1, by omega⟩
    have bn := bounds n (by omega)
    rw [en, read_even (by omega) (by omega)] at hit
    exact Nat.find_min h (show a n < Nat.find h by omega) ⟨bn.1,hit⟩
  exact ⟨Nat.find h + 1, by omega, by rw [read_even pos odd, hit]⟩

/-- A cofinite range is already the full range. A finite fiber has a last
index, and that index must be missing by the copy property. -/
theorem cofinite_full (h : ∃ B : ℕ, ∀ k ≥ B, ∃ n : ℕ, 1 ≤ n ∧ a n = k) :
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  classical
  obtain ⟨B,hB⟩ := h
  by_contra! gap
  obtain ⟨r, hr, hgap⟩ := gap
  have fin := finite_if_gap hr hgap (a B)
  obtain ⟨j,hj,hmax⟩ := Set.exists_max_image _ id fin ⟨B,rfl⟩
  change a j = a B at hj
  change ∀ i, a i = a B → i ≤ j at hmax
  obtain ⟨i,hi,copy⟩ := copy_later (hB j (hmax B rfl))
  exact (Nat.not_le_of_lt hi) (hmax i (copy.trans hj))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364969.main := by
  intro h1 h2
  exact cofinite_full (eventual_hits h1 h2)

end OMA.R_oeis_a364969_R2

