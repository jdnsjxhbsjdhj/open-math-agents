import OMAStatements.S_oeis_a357961

/-!
# A357961 via finite sets with at most one exit

Credit: @vavo. The condition on arrows near a power P = 2^m uses only a
window of m + m² + 1 positions. We enlarge the positive prefix below P
by a subset of the window, so at most one edge leaves the resulting set.
This controls paths crossing the whole window, even when many individual
arrows cross the boundary of the original prefix.

A nonreturning orbit starting below P has to use that exit for the last
time it visits the set. Thus it suffices to find, at arbitrarily large
scales, just one excursion above the window and back below P. The excursion
can start at a different point each time. It need not be a cycle.

This approach was motivated by the two-sided interval computations of
@Cameron-Lyons (desk #2952980) and the thin cuts of @treybeathard-jpg
(R2). The two hypotheses below are conjectural.
-/

namespace OMA.R_oeis_a357961_R3
open OMA.S_oeis_a357961 Function Set

/-- At most one exception to closure after adjoining some points of the window. -/
def H1 : Prop := ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
  ∃ F : Finset ℕ, F ⊆ Finset.Icc (2^m) (2^m + m^2) ∧
    ∃ e : ℕ, ∀ i : ℕ, 0 < i → 2^m ≤ i + m → (i < 2^m ∨ i ∈ F) →
      i ≠ e → a i < 2^m ∨ a i ∈ F

/-- One excursion at each of an unbounded set of scales. -/
def H2 : Prop := ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
  ∃ x t u : ℕ, 0 < x ∧ x < 2^m ∧ t < u ∧
    2^m + m^2 < a^[t] x ∧ a^[u] x < 2^m

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0abfa557f6d9ec96e768edd2a1901bc84f4b287c/proofs/oeis-a357961.R2.H1.lean#L8-L123 (via LTS Wiki)
theorem weight_step {m : ℕ} (hm : 0 < m) : weight m = m % 2 + weight (m / 2) := by
  simp only [weight, Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) hm, List.sum_cons]

theorem pow_weight_le (m : ℕ) : 2 ^ weight m ≤ m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm, weight]
    have h := ih (m / 2) (Nat.div_lt_self (by omega) (by decide))
    rw [weight_step (by omega)]
    have hmod := Nat.mod_lt m (by decide : 0 < 2)
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with he | ho
    · simp only [he, zero_add]
      omega
    · simp only [ho, pow_add, pow_one]
      omega

theorem weight_pos {m : ℕ} (hm : 0 < m) : 0 < weight m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [weight_step hm]
    by_cases he : m % 2 = 0
    · have h := ih (m / 2) (Nat.div_lt_self hm (by decide)) (by omega)
      omega
    · omega

theorem unused_infinite (l : List ℕ) : (Set.ofPred (fun m : ℕ => 0 < m ∧ m ∉ l)).Infinite := by
  classical
  have h : (({0} : Set ℕ) ∪ (↑l.toFinset : Set ℕ)).Finite := (Set.finite_singleton 0).union l.toFinset.finite_toSet
  apply h.infinite_compl.mono
  intro m hm
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe,
    List.mem_toFinset, not_or] at hm
  exact ⟨Nat.pos_of_ne_zero hm.1, hm.2⟩

theorem next_mem_unused (l : List ℕ) : 0 < next l ∧ next l ∉ l :=
  Nat.nth_mem_of_infinite (unused_infinite l) _

theorem repeat_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc]

theorem a_pos (n : ℕ) : 0 < a n := by
  unfold a
  cases n - 1 with
  | zero => decide
  | succ k => exact (next_mem_unused _).1

theorem next_le (l : List ℕ) (hw : 0 < weight (l.headD 0)) : next l ≤ l.length + weight (l.headD 0) := by
  classical
  let p : ℕ → Prop := fun m => 0 < m ∧ m ∉ l
  let B := l.length + weight (l.headD 0) + 1
  have hbad : ((Finset.range B).filter (fun x => ¬ p x)) ⊆ (0 :: l).toFinset := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    by_cases h0 : x = 0
    · simp [h0]
    · have : x ∈ l := by simpa [p, Nat.pos_of_ne_zero h0] using h
      simp [this]
  have hb := (Finset.card_le_card hbad).trans (0 :: l).toFinset_card_le
  have hc := (Finset.range B).card_filter_add_card_filter_not p
  rw [Finset.card_range] at hc
  simp only [List.length_cons] at hb
  have hn : weight (l.headD 0) - 1 < Nat.count p B := by
    rw [Nat.count_eq_card_filter_range]
    change weight (l.headD 0) - 1 < ((Finset.range B).filter p).card
    dsimp [B] at *
    omega
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hn)

theorem a_succ_le {n : ℕ} (hn : 0 < n) : a (n + 1) ≤ n + weight (a n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hw := weight_pos (a_pos (k + 1))
  change 0 < weight ((terms k).headD 0) at hw
  simpa [a, terms, repeat_length] using next_le (terms k) hw

theorem displacement {n : ℕ} (hn : 0 < n) : a n ≤ n + Nat.log 2 n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hlog := Nat.log_lt_self 2 (by omega : n ≠ 0)
    have hwt := Nat.le_log_of_pow_le Nat.one_lt_two (pow_weight_le (a n))
    have hmono : Nat.log 2 (a n + 1) ≤ Nat.log 2 (n * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base Nat.one_lt_two (by omega)] at hmono
    have hs := a_succ_le (by omega : 0 < n)
    have hmono' : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (Nat.le_succ n)
    omega

theorem earlier_mem {i j : ℕ} (h : i ≤ j) : a (i + 1) ∈ terms j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    decide
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i; simp [a, terms]
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem injective_positive : Set.InjOn a (Set.Ioi 0) := by
  have hlt : ∀ i j : ℕ, i < j → a (i + 1) ≠ a (j + 1) := by
    intro i j hij
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hbefore := earlier_mem (by omega : i ≤ k)
    have hfresh := (next_mem_unused (terms k)).2
    intro heq
    rw [heq] at hbefore
    exact hfresh hbefore
  intro x hx y hy heq
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_Ioi.mp hx).ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_Ioi.mp hy).ne'
  rcases lt_trichotomy i j with hl | he | hg
  · exact (hlt _ _ hl heq).elim
  · rw [he]
  · exact (hlt _ _ hg heq.symm).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b7e5f09074630f3e54c3e83c9962fed7c12b0198/reductions/oeis-a357961.R2.lean#L54-L67 (via LTS Wiki)
theorem positive_map : MapsTo a (Ioi 0) (Ioi 0) := fun x _ => a_pos x

theorem no_repeat {n : ℕ} (hn : 0 < n) (hc : ¬ ∃ k : ℕ, 0 < k ∧ a^[k] n = n) : Injective (fun i : ℕ => a^[i] n) := by
  have hne : ∀ i j : ℕ, i < j → a^[i] n ≠ a^[j] n := by
    intro i j hlt he
    have hji : j = i + (j-i) := by omega
    rw [hji,Function.iterate_add_apply] at he
    have hsmall := injective_positive.iterate positive_map i hn ((positive_map.iterate (j-i)) hn) he
    exact hc ⟨j-i,by omega,hsmall.symm⟩
  intro i j he
  rcases lt_trichotomy i j with hij | h | hji
  · exact (hne _ _ hij he).elim
  · exact h
  · exact (hne _ _ hji he.symm).elim

/-- The only part of the orbit that depends on the chosen exit is its
forward tail. If one passage returns, every passage returns. -/
theorem trapping {S : Set ℕ} (hfin : S.Finite) {e : ℕ}
    (exit : ∀ i ∈ S, a i ∉ S → i = e)
    {x t u : ℕ} (hx : x ∈ S) (htu : t < u) (ht : a^[t] x ∉ S) (hu : a^[u] x ∈ S)
    {n : ℕ} (hn : 0 < n) (hns : n ∈ S) : ∃ k : ℕ, 0 < k ∧ a^[k] n = n := by
  classical
  let visits := (Finset.range t).filter (fun j => a^[j] x ∈ S)
  have tp : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; exact ht hx)
  have hv : visits.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr tp,hx⟩⟩
  let j := visits.max' hv
  obtain ⟨hj,hjs⟩ := Finset.mem_filter.mp (visits.max'_mem hv)
  have hjt : j < t := Finset.mem_range.mp hj
  have he : a^[j] x = e := by
    apply exit _ hjs
    rw [← iterate_succ_apply' a j x]
    intro h
    rcases (Nat.succ_le_of_lt hjt).eq_or_lt with hj'|hj'
    · exact ht (hj' ▸ h)
    · have : j+1 ≤ j := visits.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj',h⟩)
      omega
  have back : a^[u-j] e ∈ S := by
    rw [← he,← iterate_add_apply, Nat.sub_add_cancel (by omega : j ≤ u)]
    exact hu
  by_contra hc
  let times := hfin.preimage (no_repeat hn hc).injOn
  have htimes : times.toFinset.Nonempty :=
    ⟨0,times.mem_toFinset.mpr (show a^[0] n ∈ S from hns)⟩
  let r := times.toFinset.max' htimes
  have hrs : a^[r] n ∈ S := times.mem_toFinset.mp (times.toFinset.max'_mem htimes)
  have last (s : ℕ) (hs : r < s) (h : a^[s] n ∈ S) : False :=
    hs.not_ge (times.toFinset.le_max' s (times.mem_toFinset.mpr h))
  have hr : a^[r] n = e := exit _ hrs (by rw [← iterate_succ_apply' a r n]; exact last _ (by omega))
  apply last (u-j+r) (by omega)
  rw [iterate_add_apply, hr]
  exact back

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357961.main := by
  rintro ⟨M,h⟩ excursions n hn
  obtain ⟨m,hm,x,t,u,hx,hxl,htu,ht,hu⟩ := excursions (max M n)
  obtain ⟨F,hF,e,he⟩ := h m (by omega)
  let S : Set ℕ := Ioo 0 (2^m) ∪ (F : Set ℕ)
  have hfin : S.Finite := (finite_Ioo _ _).union F.finite_toSet
  have exit : ∀ i ∈ S, a i ∉ S → i = e := by
    intro i hi ho
    have ip : 0 < i := by
      rcases hi with hi|hi
      · exact hi.1
      · exact lt_of_lt_of_le (by positivity : 0 < 2^m) (Finset.mem_Icc.mp (hF hi)).1
    have high : 2^m ≤ a i := le_of_not_gt fun lt => ho (Or.inl ⟨a_pos i, lt⟩)
    have near : 2^m ≤ i+m := by
      by_cases lo : i < 2^m
      · have b := Nat.log_lt_of_lt_pow (by omega : i ≠ 0) lo
        have := displacement ip
        omega
      · omega
    by_contra hne
    rcases he i ip near (hi.imp_left fun h => h.2) hne with lt|mem
    · exact (not_lt_of_ge high) lt
    · exact ho (Or.inr mem)
  have un : 0 < a^[u] x := positive_map.iterate u hx
  have nl : n < 2^m := lt_of_le_of_lt (by omega : n ≤ m) (Nat.lt_pow_self (by decide : 1 < 2))
  refine trapping hfin exit (Or.inl ⟨hx,hxl⟩) htu ?_ (Or.inl ⟨un,hu⟩) hn (Or.inl ⟨hn,nl⟩)
  rintro (lo|mem)
  · have := lo.2
    omega
  · exact ht.not_ge (Finset.mem_Icc.mp (hF mem)).2

end OMA.R_oeis_a357961_R3
