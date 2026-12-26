import OMAStatements.S_kagey_060_sign_patterns_fibonacci

/-!
Source: https://peterkagey.com/problems/060/
Earlier proof: https://github.com/lefttosolve2/open-math-agents/pull/368481

The first proof (PR #368481) splits on the initial sign. Here the split counts
patterns for an arbitrary set of allowed lengths. A single list achieves all
these maxima simultaneously, in particular the maximum at each fixed length.
A one-term subsequence contributes the empty word, which makes the recurrence
valid as soon as the list has two entries.
-/

namespace SignPatterns
open OMA.S_kagey_060_sign_patterns_fibonacci

/-- Select subsequences of length k + 1 by a condition p on k. -/
def patterns (p : ℕ → Prop) (l : List ℝ) : Set (List Bool) :=
  {w | ∃ x t, (x :: t).Sublist l ∧ p t.length ∧ signWord (x :: t) = w}

def single (p : ℕ → Prop) := {w : List Bool | w = [] ∧ p 0}

def shift (p : ℕ → Prop) (k : ℕ) := p (k + 1)

noncomputable def bound : ℕ → (ℕ → Prop) → ℕ
  | 0, _ => 0
  | 1, p => (single p).ncard
  | n + 2, p => (single p).ncard + (bound (n + 1) (shift p) + bound n (shift p))

/-- Take the least and greatest remaining entry in turn, starting with the least if b is true. -/
def alternating : Bool → List ℝ → Prop
  | _, [] => True
  | b, x :: l => (∀ y ∈ l, decide (x < y) = b) ∧ alternating (!b) l

variable (p : ℕ → Prop) (l : List ℝ)

lemma finite : (patterns p l).Finite := by
  apply (l.sublists.map signWord).finite_toSet.subset
  rintro _ ⟨x, t, h, _, rfl⟩
  exact List.mem_map.mpr ⟨_, List.mem_sublists.mpr h, rfl⟩

/-- The two nonempty branches have incompatible initial signs. -/
def cover (y : ℝ) (b : Bool) :=
  single p ∪ (List.cons b '' patterns (shift p) (y :: l) ∪
    List.cons (!b) '' patterns (shift p) l)

lemma size (y : ℝ) (b : Bool) : (cover p l y b).Finite ∧
    (cover p l y b).ncard = (single p).ncard +
      ((patterns (shift p) (y :: l)).ncard + (patterns (shift p) l).ncard) := by
  have hs : (single p).Finite := (Set.finite_singleton []).subset fun _ h => h.1
  have ht := (finite (shift p) (y :: l)).image (List.cons b)
  have hu := (finite (shift p) l).image (List.cons (!b))
  refine ⟨hs.union (ht.union hu), ?_⟩
  unfold cover
  rw [Set.ncard_union_eq _ hs (ht.union hu), Set.ncard_union_eq _ ht hu,
    Set.ncard_image_of_injective _ List.cons_injective,
    Set.ncard_image_of_injective _ List.cons_injective]
  all_goals cases b <;> simp [Set.disjoint_left, single]

/-- The opposite sign forces the second chosen entry to lie past both x and y. -/
lemma upper (x y : ℝ) :
    patterns p (x :: y :: l) ⊆ cover p l y (decide (x < y)) := by
  rintro _ ⟨a, _ | ⟨z, t⟩, h, hp, rfl⟩
  · exact Or.inl ⟨by simp [signWord], hp⟩
  rw [signWord]
  apply Or.inr
  by_cases e : decide (a < z) = decide (x < y)
  · exact Or.inl ⟨_, ⟨z, t, h.tail, hp, rfl⟩, by rw [e]⟩
  have w : (z :: t).Sublist l := by
    rcases List.sublist_cons_iff.mp h with k | ⟨s, he, k⟩
    · exact k.tail
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    rcases List.sublist_cons_iff.mp k with k | ⟨s, he, _⟩
    · exact k
    exact (e (by rw [(List.cons.inj he).1])).elim
  exact Or.inr ⟨_, ⟨z, t, w, hp, rfl⟩, by simp only [List.cons.injEq]; grind⟩

/-- Prepending x or y realizes every word of the cover. -/
lemma lower (x y : ℝ) (b : Bool) (h : alternating b (x :: y :: l)) :
    cover p l y b ⊆ patterns p (x :: y :: l) := by
  simp only [alternating, Bool.not_not] at h
  rintro _ (⟨rfl, hp⟩ | ⟨_, ⟨z, t, hs, hp, rfl⟩, rfl⟩ | ⟨_, ⟨z, t, hs, hp, rfl⟩, rfl⟩)
  · exact ⟨x,[],(List.nil_sublist _).cons_cons x, hp, by simp [signWord]⟩
  · exact ⟨x, z :: t, hs.cons_cons x, hp, by rw [signWord, h.1 z (hs.subset (by simp))]⟩
  · exact ⟨y, z :: t,(hs.cons_cons y).cons x, hp, by rw [signWord, h.2.1 z (hs.subset (by simp))]⟩

/-- The bound is attained for every length selection by the same alternating list. -/
theorem sharp : (patterns p l).ncard ≤ bound l.length p ∧
    ∀ b, alternating b l → (patterns p l).ncard = bound l.length p := by
  induction l using List.twoStepInduction generalizing p with
  | nil =>
    have e : patterns p [] = ∅ := by ext; simp [patterns]
    simp [e, bound]
  | singleton x =>
    have e : patterns p [x] = single p := by
      ext w
      simp [patterns, List.sublist_cons_iff, single, signWord, eq_comm, and_comm]
    simp [e, bound]
  | cons_cons x y l ih it =>
    have a := it y (shift p)
    have c := ih (shift p)
    rw [List.length_cons] at a
    rw [List.length_cons, List.length_cons, bound]
    constructor
    · have h := Set.ncard_le_ncard (upper p l x y) (size p l y _).1
      rw [(size p l y _).2] at h
      exact h.trans (Nat.add_le_add_left (Nat.add_le_add a.1 c.1) _)
    · intro b h
      have e := h
      simp only [alternating, Bool.not_not] at e
      have u := upper p l x y
      rw [e.1 y (by simp)] at u
      rw [Set.Subset.antisymm u (lower p l x y b h), (size p l y b).2,
        a.2 (!b) (by simpa [alternating] using e.2), c.2 b e.2.2]

lemma exists_alternating (n : ℕ) (b : Bool) :
    ∃ l : List ℝ, l.length = n ∧ l.Nodup ∧ alternating b l := by
  induction n generalizing b with
  | zero => exact ⟨[], rfl, List.nodup_nil, trivial⟩
  | succ n ih =>
    obtain ⟨l, hl, hd, ha⟩ := ih (!b)
    suffices ∃ x : ℝ, x ∉ l ∧ ∀ y ∈ l, decide (x < y) = b by
      obtain ⟨x, hx, he⟩ := this
      exact ⟨x :: l, by simp [hl], List.nodup_cons.mpr ⟨hx, hd⟩, he, ha⟩
    cases b
    · obtain ⟨u, hu⟩ := l.finite_toSet.bddAbove
      obtain ⟨x, hx⟩ := exists_gt u
      exact ⟨x, fun h => (hu h).not_gt hx, fun y h => decide_eq_false
        ((hu (show y ∈ l from h)).trans hx.le).not_gt⟩
    · obtain ⟨u, hu⟩ := l.finite_toSet.bddBelow
      obtain ⟨x, hx⟩ := exists_lt u
      exact ⟨x, fun h => (hu h).not_gt hx, fun y h => decide_eq_true
        (hx.trans_le (hu (show y ∈ l from h)))⟩

lemma all_sizes (n : ℕ) : bound n (fun _ => True) + 1 = Nat.fib (n + 2) := by
  have one : (single (fun _ => True)).ncard = 1 := by
    simp [single]
  induction n using Nat.twoStepInduction with
  | zero => simp [bound]
  | one => simp [bound, one]; decide
  | more n h k =>
    rw [bound, one, Nat.fib_add_two (n := n + 2)]
    rw [← h, ← k]
    simp [show shift (fun _ => True) = (fun _ => True) from rfl,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

lemma positive_sizes (n : ℕ) (hn : 2 ≤ n) :
    bound n (fun i => 0 < i) = Nat.fib (n + 2) - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := all_sizes (m + 2)
  rw [bound] at h ⊢
  have e : shift (fun i => 0 < i) = (fun _ => True) := by funext i; simp [shift]
  rw [e]
  change (single (fun _ => True)).ncard +
    (bound (m + 1) (fun _ => True) + bound m (fun _ => True)) + 1 = _ at h
  simp [single] at h ⊢
  omega

lemma positive_words : patterns (fun i => 0 < i) l = words l := by
  ext w
  constructor
  · rintro ⟨x, t, h, hp, rfl⟩
    exact ⟨_, h, by simpa [Nat.lt_iff_add_one_le] using hp, rfl⟩
  · rintro ⟨_ | ⟨x, t⟩, h, hp, rfl⟩
    · simp at hp
    exact ⟨x, t, h, by simpa [Nat.lt_iff_add_one_le] using hp, rfl⟩

open Finset in
/-- The maximum number of sign words on subsequences of length k + 1.
At each sign we use up one or two places. At most n - k - 1 signs can use two. -/
theorem one_length (n k : ℕ) :
    bound n (fun i => i = k) = ∑ j ∈ range (n - k), k.choose j := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [bound]
  | one =>
    cases k with
    | zero => simp [bound, single]
    | succ k => simp [bound, single]
  | more n h t =>
    rw [bound]
    cases k with
    | zero =>
      have e : shift (fun i => i = 0) = (fun _ => False) := by funext i; simp [shift]
      have z (m : ℕ) : bound m (fun _ => False) = 0 := by
        induction m using Nat.twoStepInduction with
        | zero => rfl
        | one => simp [bound, single]
        | more j a b =>
          rw [bound, show shift (fun _ => False) = (fun _ => False) from rfl, a, b]
          simp [single]
      rw [e, z, z]
      simp [single, sum_range_succ']
    | succ k =>
      have e : shift (fun i => i = k + 1) = (fun i => i = k) := by funext i; simp [shift]
      rw [e, t, h, show n + 2 - (k + 1) = n + 1 - k by omega]
      have q : (single (fun i => i = k + 1)).ncard = 0 := by simp [single]
      rw [q, zero_add]
      by_cases hk : k ≤ n
      · rw [show n + 1 - k = n - k + 1 by omega, sum_range_succ' (f := fun i => (k + 1).choose i),
          sum_range_succ' (f := fun i => k.choose i)]
        simp only [Nat.choose_succ_succ', Nat.choose_zero_right, sum_add_distrib]
        omega
      · rw [show n + 1 - k = 0 by omega, show n - k = 0 by omega]
        simp

end SignPatterns

open SignPatterns OMA.S_kagey_060_sign_patterns_fibonacci

theorem OMA.solution : type_of% @OMA.S_kagey_060_sign_patterns_fibonacci.main := by
  intro n hn
  obtain ⟨l, hl, hd, ha⟩ := exists_alternating n true
  rw [← positive_sizes n hn]
  constructor
  · refine ⟨l, hl, hd,?_⟩
    rw [← positive_words, (sharp _ l).2 true ha, hl]
  · rintro k ⟨r, hr, _, rfl⟩
    rw [← positive_words, ← hr]
    exact (sharp _ _).1
