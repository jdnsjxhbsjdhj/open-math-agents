import OMAStatements.S_oeis_a080070

/-!
# A080070 via gaps between final leaves

Mark index i when the final tree in the forest at i is a single leaf.
The reflected forest then starts with a leaf. The two open hypotheses
give lower and upper bounds on the cumulative number of marks.

Unconditional results for n > 0:

* `mark_by_double` gives a mark in (n, 2n].
* `gap_iff` characterizes symmetry by the absence of a mark in (n, 2n).
  The forward implication follows the final root through a symmetric
  return. For the converse, `step_loss` and `run` show that a run this
  long exhausts the initial forest with equality in every size bound.
* `separated` shows that two distinct positive symmetric indices differ
  by at least a factor of two.
* `baseline` bounds the count at powers of two from below and at every
  index from above, independently of H1 and H2.

The reflection lemmas and stack decoder build on my project note
#2551905. See also #287649 and #298290 for the local form of the decoder
and for other criteria. Credit: @NIGHTPURI.
-/

namespace OMA.R_oeis_a080070_R5
open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT

lemma appendR (x y : BT) : (x.fappend y).refl = (y.refl).fappend x.refl := by
  have assoc (a b c : BT) : (a.fappend b).fappend c = a.fappend (b.fappend c) := by
    induction a with
    | leaf => rfl
    | node _ _ _ ih => simp only [fappend, ih]
  induction x with
  | leaf =>
    change y.refl = y.refl.fappend leaf
    generalize y.refl = z
    induction z with
    | leaf => rfl
    | node _ _ _ ih => exact congrArg (node _) ih
  | node a b _ ih =>
    simp only [fappend, BT.refl, ih, assoc]

lemma plane_inv (x : BT) : x.refl.refl = x := by
  induction x with
  | leaf => rfl
  | node a b ha hb => simp only [BT.refl, appendR, fappend, ha, hb]

lemma binary_inv (x : BT) : x.mirror.mirror = x := by
  induction x with
  | leaf => rfl
  | node a b ha hb => simp only [mirror, ha, hb]

lemma turn_append (p t : BT) :
    (p.fappend (node t leaf)).refl.mirror = node p.refl.mirror t.refl.mirror := by
  rw [appendR]
  rfl

lemma small (n : ℕ) (hn : n ≤ 4) :
    ((seqT n).word.map not).reverse = (seqT n).word ↔ n ∈ ({0, 1, 2, 4} : Finset ℕ) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> decide

lemma word_injective : Function.Injective BT.word := by
  let read : Bool → List BT → List BT
    | false, s => leaf :: s
    | true, a :: b :: s => node a b :: s
    | true, s => s
  have parse (t : BT) (s : List BT) : t.word.foldr read (leaf :: s) = t :: s := by
    induction t generalizing s with
    | leaf => rfl
    | node a b ha hb =>
      simp only [word, List.cons_append, List.foldr_cons, List.foldr_append, hb, read, ha]
  intro a b h
  have p := parse a []
  rw [h, parse] at p
  exact (List.cons.inj p).1.symm

lemma word_append (x y : BT) : (x.fappend y).word = x.word ++ y.word := by
  induction x with
  | leaf => rfl
  | node a b _ ih => simp only [word, fappend, List.append_assoc, ih, List.cons_append]

lemma word_plane (x : BT) : (x.word.map not).reverse = x.refl.word := by
  induction x with
  | leaf => rfl
  | node a b ha hb =>
    simp only [word, BT.refl, word_append, List.map_append, List.map_cons, List.reverse_append,
      List.reverse_cons, Bool.not_true, Bool.not_false, ha, hb, List.append_assoc,
      List.cons_append, List.nil_append]

lemma mir (u : BT) : u.mirror.word.length = u.word.length := by
  induction u with
  | leaf => rfl
  | node a b ha hb =>
    simp only [mirror, word, List.length_append, List.length_cons, ha, hb]
    omega

lemma word_len (n : ℕ) : (seqT n).word.length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seqT, mir]
    simp only [word, ← word_plane, List.length_reverse, List.length_map,
      List.length_append, List.length_cons, List.length_nil, ih]
    omega

lemma snoc {t : BT} (h : t ≠ leaf) : ∃ p y : BT, t = p.fappend (node y leaf) := by
  cases t with
  | leaf => contradiction
  | node a b =>
    induction b generalizing a with
    | leaf => exact ⟨leaf,a,rfl⟩
    | node x y _ ih =>
      obtain ⟨p,z,hz⟩ := ih x (by intro e; cases e)
      exact ⟨node a p,z,congrArg (node a) hz⟩

/-- A mark is just the first leaf test on the reflected forest. -/
lemma test (p t : BT) :
    ((p.fappend (node t leaf)).refl matches node leaf _) = true ↔ t = leaf := by
  rw [appendR]
  have h := plane_inv t
  change (node t.refl p.refl matches node leaf _) = true ↔ t = leaf
  constructor
  · cases e : t.refl with
    | leaf =>
      rw [e] at h
      exact fun _ => h.symm
    | node => intro h; cases h
  · rintro rfl
    rfl

lemma singleton_tip (n : ℕ) (t : BT) (h : t = (seqT (n+1)).refl) :
    t.refl.mirror = node (seqT n).refl leaf := by
  rw [h, plane_inv, seqT, binary_inv]

lemma empty_iff (t : BT) : t.word.length = 0 ↔ t = leaf := by
  cases t <;> simp [word]

/-- Write the turned forest as a prefix and a last root. Its final child
    forest is strictly smaller. If it contains every node but one, the
    prefix must be empty, so we can reconstruct exactly one step. -/
lemma step_loss {x : BT} (hx : x ≠ leaf) :
    ∃ p y : BT, x.refl.mirror = p.fappend (node y leaf) ∧
      y.word.length + 2 ≤ x.word.length ∧
      (y.word.length + 2 = x.word.length →
        ∀ k, y = (seqT k).refl → x = (seqT (k+1)).refl) := by
  have e : x.refl.mirror.word.length = x.word.length := by
    rw [mir, ← word_plane, List.length_reverse, List.length_map]
  have h : x.refl.mirror ≠ leaf := fun he =>
    hx ((empty_iff _).mp (e.symm.trans ((empty_iff _).mpr he)))
  obtain ⟨p,y,hp⟩ := snoc h
  have he := e
  rw [hp, word_append] at he
  simp only [word, List.length_append, List.length_cons, List.length_nil] at he
  refine ⟨p,y,hp,by omega,?_⟩
  intro ht k hy
  have hp₀ := (empty_iff p).mp (by omega)
  rw [hp₀, fappend, hy] at hp
  rw [seqT, ← hp, binary_inv, plane_inv]

/-- A run of k terms with nonempty final child forests costs at least
    k nodes in the first such forest. Equality determines it uniquely. -/
lemma run (k n : ℕ) (p x : BT) (start : seqT n = p.fappend (node x leaf))
    (h : ∀ i, n ≤ i → i < n+k → ((seqT i).refl matches node leaf _) ≠ true) :
    2*k ≤ x.word.length ∧ (x.word.length ≤ 2*k → x = (seqT k).refl) := by
  induction k generalizing n p x with
  | zero =>
    refine ⟨by omega, fun hx => ?_⟩
    exact (empty_iff _).mp (by omega)
  | succ k ih =>
    have hx : x ≠ leaf := by
      have h₀ := h n le_rfl (by omega)
      rw [start] at h₀
      exact fun e => h₀ ((test p x).mpr e)
    obtain ⟨q,y,hy,hl,he⟩ := step_loss hx
    have hs : seqT (n+1) = (node leaf (node p.refl.mirror q)).fappend (node y leaf) := by
      change node leaf (seqT n).refl.mirror = _
      rw [start, turn_append, hy]
      rfl
    obtain ⟨h₁,h₂⟩ := ih (n+1) _ y hs (fun i hi hi' => h i (by omega) (by omega))
    exact ⟨by omega, fun _ => he (by omega) k (h₂ (by omega))⟩

/-- Equality in the time bound forces the starting tree itself. -/
lemma maximal_gap (n : ℕ) (hn : 0 < n)
    (h : ∀ i, n < i → i < 2*n → ((seqT i).refl matches node leaf _) ≠ true) :
    seqT n = (seqT n).refl := by
  have ht : seqT n ≠ leaf := fun e => by
    have := (empty_iff _).mpr e
    rw [word_len] at this
    omega
  obtain ⟨p,y,hy,hl,he⟩ := step_loss ht
  have hs : seqT (n+1) = (node leaf p).fappend (node y leaf) := by
    change node leaf (seqT n).refl.mirror = _
    rw [hy]
    rfl
  obtain ⟨h₁,h₂⟩ := run (n-1) (n+1) _ y hs (fun i hi hi' => h i (by omega) (by omega))
  rw [word_len] at hl he
  have e := he (by omega) (n-1) (h₂ (by omega))
  rwa [Nat.sub_add_cancel hn] at e

/-- During the run after a symmetric term the final roots reproduce
    the earlier terms, reflected, in reverse chronological order. -/
theorem trail {n : ℕ} (h : seqT n = (seqT n).refl) (j : ℕ) (hj : 0 < j) (hle : j ≤ n) :
    ∃ p : BT, seqT (n+j) = p.fappend (node (seqT (n-j)).refl leaf) := by
  induction j with
  | zero => omega
  | succ j ih =>
    change ∃ p : BT, node leaf (seqT (n+j)).refl.mirror = _
    cases j with
    | zero =>
      refine ⟨node leaf leaf, ?_⟩
      have he : seqT n = (seqT (n-1+1)).refl := by rwa [Nat.sub_add_cancel hle]
      rw [Nat.add_zero, singleton_tip _ _ he]
      rfl
    | succ j =>
      obtain ⟨p,hp⟩ := ih (by omega) (by omega)
      refine ⟨node leaf (node p.refl.mirror leaf), ?_⟩
      have he : (seqT (n-(j+1))).refl = (seqT (n-(j+1+1)+1)).refl := by
        rw [show n-(j+1) = n-(j+1+1)+1 by omega]
      rw [hp, turn_append, singleton_tip _ _ he]
      rfl

theorem gap_iff (n : ℕ) (hn : 0 < n) :
    ((seqT n).word.map not).reverse = (seqT n).word ↔
      ∀ i, n < i → i < 2*n → ((seqT i).refl matches node leaf _) ≠ true := by
  rw [word_plane, word_injective.eq_iff, eq_comm]
  refine ⟨?_, maximal_gap n hn⟩
  intro hs i h₁ h₂
  obtain ⟨p,hp⟩ := trail hs (i-n) (by omega) (by omega)
  rw [Nat.add_sub_of_le h₁.le] at hp
  intro hi
  rw [hp] at hi
  have h := (empty_iff _).mpr ((test p (seqT (n-(i-n))).refl).mp hi)
  rw [← word_plane, List.length_reverse, List.length_map, word_len] at h
  omega

theorem mark_by_double (n : ℕ) (hn : 0 < n) :
    ∃ i, n < i ∧ i ≤ 2*n ∧ ((seqT i).refl matches node leaf _) = true := by
  by_contra h
  have hs := maximal_gap n hn (fun i h₁ h₂ h₃ => h ⟨i,h₁,h₂.le,h₃⟩)
  obtain ⟨p,hp⟩ := trail hs n hn le_rfl
  rw [Nat.sub_self] at hp
  refine h ⟨n+n,by omega,by omega,?_⟩
  rw [hp]
  exact (test p _).mpr rfl

theorem mark_of_symmetry {n : ℕ} (hn : 0 < n)
    (hs : ((seqT n).word.map not).reverse = (seqT n).word) :
    ((seqT n).refl matches node leaf _) = true := by
  rw [word_plane, word_injective.eq_iff] at hs
  rw [hs]
  cases n with
  | zero => omega
  | succ n => rfl

theorem separated {n m : ℕ} (hn : 0 < n) (h : n < m)
    (sn : ((seqT n).word.map not).reverse = (seqT n).word)
    (sm : ((seqT m).word.map not).reverse = (seqT m).word) : 2*n ≤ m :=
  Nat.le_of_not_gt (fun e => (gap_iff n hn).mp sn m h e (mark_of_symmetry (hn.trans h) sm))

lemma no_neighbors (n : ℕ) (hn : 2 ≤ n)
    (h : ((seqT n).refl matches node leaf _) = true) :
    ((seqT (n+1)).refl matches node leaf _) ≠ true := by
  intro h'
  have hp : ∃ p : BT, (seqT n).refl = node leaf p := by
    cases e : (seqT n).refl with
    | leaf => rw [e] at h; cases h
    | node a b =>
      cases a with
      | leaf => exact ⟨b,rfl⟩
      | node => rw [e] at h; cases h
  obtain ⟨p,hp⟩ := hp
  rw [seqT, hp] at h'
  have e := (test (node leaf leaf) p.mirror).mp h'
  have he : p = leaf := by
    have := congrArg BT.mirror e
    rw [binary_inv] at this
    exact this
  have h₁ : (seqT n).refl.word.length = 2*n := by
    rw [← word_plane, List.length_reverse, List.length_map, word_len]
  rw [hp, he] at h₁
  change 2 = 2*n at h₁
  omega

lemma strict_count {P : ℕ → Prop} [DecidablePred P] {n m i : ℕ}
    (hn : n < i) (hm : i ≤ m) (hi : P i) :
    ((Finset.range (n+1)).filter P).card < ((Finset.range (m+1)).filter P).card := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega,hx.2⟩
  · intro h
    have hu : i ∈ (Finset.range (m+1)).filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hi⟩
    have hv := Finset.mem_range.mp (Finset.mem_filter.mp (h hu)).1
    omega

lemma coarse {P : ℕ → Prop} [DecidablePred P] (h₀ : ¬ P 0) (h₁ : P 1)
    (hgap : ∀ n : ℕ, 0 < n → ∃ i, n < i ∧ i ≤ 2*n ∧ P i)
    (hsep : ∀ n : ℕ, 2 ≤ n → P n → ¬ P (n+1)) :
    (∀ k : ℕ, k+1 ≤ ((Finset.range (2^k+1)).filter P).card) ∧
    (∀ n : ℕ, 2 * ((Finset.range (n+1)).filter P).card ≤ n+2) := by
  let B (t : ℕ) := ((Finset.range (t+1)).filter P).card
  have step (t : ℕ) : B (t+1) = B t + if P (t+1) then 1 else 0 := by
    unfold B
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : P (t+1)
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem]
      intro hx
      exact Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    · simp only [if_neg h, Nat.add_zero]
  have z : B 0 = 0 := by simp [B, Finset.range_one, h₀]
  have o : B 1 = 1 := by rw [step, z, if_pos h₁]
  constructor
  · intro k
    induction k with
    | zero => exact o.ge
    | succ k ih =>
      obtain ⟨m,hm,hm',h⟩ := hgap (2^k) (Nat.pow_pos (by decide))
      rw [Nat.pow_succ, Nat.mul_comm (2^k)]
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (strict_count hm hm' h))
  · have aux (n : ℕ) : 2*B n ≤ n+1 + if P n then 1 else 0 := by
      induction n with
      | zero => rw [z]; omega
      | succ n ih =>
        rw [step]
        by_cases hn : 2 ≤ n
        · by_cases h : P n
          · rw [if_pos h] at ih
            simp only [if_neg (hsep n hn h)]
            omega
          · rw [if_neg h] at ih
            split <;> omega
        · rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
          · rw [z, if_pos h₁]; decide
          · rw [o]
            split <;> omega
    intro n
    change 2*B n ≤ _
    have ht := aux n
    split at ht <;> omega

/-- Baseline bounds, independent of the two density hypotheses. -/
theorem baseline :
    (∀ k : ℕ, k+1 ≤ ((Finset.range (2^k+1)).filter
      (fun i => (seqT i).refl matches node leaf _)).card) ∧
    (∀ n : ℕ, 2 * ((Finset.range (n+1)).filter
      (fun i => (seqT i).refl matches node leaf _)).card ≤ n+2) := by
  exact coarse (P := fun i => (seqT i).refl matches node leaf _) (by decide) rfl
    mark_by_double no_neighbors

/-- At least one fifth of the indices through n have a final leaf. -/
def H1 : Prop := ∀ n : ℕ, 18 ≤ n → n ≤ 5 * ((Finset.range (n+1)).filter
  (fun i => (seqT i).refl matches node leaf _)).card

/-- At most one third of the indices through n have a final leaf. -/
def H2 : Prop := ∀ n : ℕ, 18 ≤ n → 3 * ((Finset.range (n+1)).filter
  (fun i => (seqT i).refl matches node leaf _)).card ≤ n

lemma short_range (n : ℕ) (hn : 4 < n) (hl : n < 18) :
    ∃ i, n < i ∧ i < 2*n ∧ ((seqT i).refl matches node leaf _) = true := by
  by_cases ha : n < 8
  · exact ⟨8,ha,by omega,by decide⟩
  by_cases hb : n < 10
  · exact ⟨10,hb,by omega,by decide⟩
  by_cases hc : n < 17
  · exact ⟨17,hc,by omega,by decide⟩
  exact ⟨23,by omega,by omega,by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080070.main := by
  intro h₁ h₂ n
  by_cases h : n ≤ 4
  · exact small n h
  have hn : 0 < n := by omega
  have he : n ∉ ({0, 1, 2, 4} : Finset ℕ) := by simp; omega
  rw [iff_false_intro he, iff_false]
  intro hs
  by_cases hl : n < 18
  · obtain ⟨m,hm,hm',hmk⟩ := short_range n (by omega) hl
    exact (gap_iff n hn).mp hs m hm hm' hmk
  let marked : ℕ → Prop := fun i => (seqT i).refl matches node leaf _
  let hits (u : ℕ) := (Finset.range (u+1)).filter marked
  have same : hits (2*n-1) ⊆ hits n := by
    intro i hi
    obtain ⟨hu,hm⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hu
    have hb : i ≤ n := Nat.le_of_not_gt (fun h' =>
      (gap_iff n hn).mp hs i h' (by omega) hm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hm⟩
  have lo : 2*n-1 ≤ 5 * (hits (2*n-1)).card := h₁ _ (by omega)
  have hi : 3 * (hits n).card ≤ n := h₂ n (by omega)
  have := Finset.card_le_card same
  omega

end OMA.R_oeis_a080070_R5
