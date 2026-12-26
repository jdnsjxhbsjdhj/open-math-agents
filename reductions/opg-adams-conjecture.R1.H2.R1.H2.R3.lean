import OMAReductions.R_opg_adams_conjecture_R1_H2_R1

-- Reduction opg-adams-conjecture.R1.H2.R1.H2.R3 of step opg-adams-conjecture.R1.H2.R1.H2
-- Credit: @marksbuild

/-!
# Ádám's conjecture via paths between marked vertices

The two sufficient hypotheses are path inequalities, without cycle
counts or reversals. In a tournament on s, mark a subset u whose
members all beat at least |u| opponents. Compare nonconstant simple
paths with both endpoints marked to paths starting at a marked vertex
and ending at an unmarked vertex. Interior vertices are unrestricted
in s. We ask for strictly more paths of the second kind. The two
cases distinguish exact degrees and a strict surplus.

The pivot law is unconditional. Delete a. Weight each remaining pair
by all simple paths between them in both directions. The change on
reversing a → b is the weight of the intermediates a → i → b minus
that of b → i → a, using weights between i and b.

Choose a of minimum outdegree among all vertices on triangles. Remove
its terminal wins and a itself, marking the remaining wins. Theorem
obstruction shows that failure forces a strictly smaller tournament
violating the path inequality. Every marked vertex also has an incoming
marked edge of relatively large weight, with explicit factor (k+1)/k
when it has k losses within the marked set.

The cycle-path correspondence is adapted from the third root reduction
as indicated at the individual lemmas. Local definitions were inlined.
-/

namespace OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R3

open Finset OMA.S_opg_adams_conjecture

/-- Count paths by their endpoints, with the singleton paths counted
on the diagonal. The first case has outdegree exactly the size of the
marked set at every marked vertex. -/
def H1 : Prop :=
  ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r],
    (∀ x, ¬r x x) → (∀ i j, i ≠ j → (r i j ↔ ¬r j i)) →
    ∀ s u : Finset (Fin n), u ⊆ s → 3 ≤ u.card →
      (∀ b ∈ u, ∃ i ∈ u, r i b) →
      (∀ b ∈ u, (s.filter (r b)).card = u.card) →
      let p := fun x y => {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
        l.head? = some x ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s}.ncard
      (∑ i ∈ u, ∑ b ∈ u, p i b) < u.card + ∑ b ∈ u, ∑ j ∈ s \ u, p b j

/-- In the second case all marked vertices have the required outdegree,
and at least one has strictly more. -/
def H2 : Prop :=
  ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r],
    (∀ x, ¬r x x) → (∀ i j, i ≠ j → (r i j ↔ ¬r j i)) →
    ∀ s u : Finset (Fin n), u ⊆ s → 3 ≤ u.card →
      (∀ b ∈ u, ∃ i ∈ u, r i b) →
      (∀ b ∈ u, u.card ≤ (s.filter (r b)).card) →
      (∃ b ∈ u, u.card < (s.filter (r b)).card) →
      let p := fun x y => {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
        l.head? = some x ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s}.ncard
      (∑ i ∈ u, ∑ b ∈ u, p i b) < u.card + ∑ b ∈ u, ∑ j ∈ s \ u, p b j

section Bridge

/- The cycle-path correspondence below is adapted from the third root
reduction. Its two local definitions are expanded at each use. -/
/-! ## List facts -/

section ListFacts

variable {α : Type*}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L74-L79 (via LTS Wiki)
theorem zip_cons_append_singleton (y : α) : ∀ (x : α) (t : List α),
    (x :: t).zip (t ++ [y]) = (x :: t).zip t ++ [((x :: t).getLast (List.cons_ne_nil x t), y)]
  | x, [] => by simp
  | x, z :: t => by
    rw [List.cons_append, List.zip_cons_cons, zip_cons_append_singleton y z t, List.zip_cons_cons]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L81-L83 (via LTS Wiki)
theorem exists_eq_cons_of_head? {l : List α} {x : α} (hx : l.head? = some x) :
    ∃ t, l = x :: t :=
  List.head?_eq_some_iff.1 hx

/-- The arcs of the closed walk along `l` are the arcs of the path `l` and the closing arc. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L86-L94 (via LTS Wiki)
theorem mem_zip_rotate_one {l : List α} {x y : α} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ p ∈ l.zip l.tail ∨ p = (y, x) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  have hy' : (x :: t).getLast (List.cons_ne_nil x t) = y := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hy
    exact Option.some.inj hy
  have hrot : (x :: t).rotate 1 = t ++ [x] := by simp
  rw [hrot, zip_cons_append_singleton, List.mem_append, List.mem_singleton, hy', List.tail_cons]

/-- Rotating a list does not change the arcs of its closed walk. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L97-L102 (via LTS Wiki)
theorem mem_zip_rotate_rotate (l : List α) (k : ℕ) (p : α × α) :
    p ∈ (l.rotate k).zip ((l.rotate k).rotate 1) ↔ p ∈ l.zip (l.rotate 1) := by
  have h1 : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [h1, List.zip_eq_zipWith, List.zip_eq_zipWith,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp), List.mem_rotate]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L104-L110 (via LTS Wiki)
theorem isChain_iff_forall_zip_tail (R : α → α → Prop) : ∀ l : List α,
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    rw [List.isChain_cons_cons, isChain_iff_forall_zip_tail R (y :: t)]
    simp

/-- In a duplicate-free list, no arc of the path ends at its first vertex. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L113-L119 (via LTS Wiki)
theorem snd_ne_of_mem_zip_tail {l : List α} {x : α} (hl : l.Nodup) (hx : l.head? = some x)
    {p : α × α} (hp : p ∈ l.zip l.tail) : p.2 ≠ x := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  intro h
  have h2 : p.2 ∈ t := (List.of_mem_zip hp).2
  rw [h] at h2
  exact (List.nodup_cons.1 hl).1 h2

/-- A duplicate-free list is determined by its first vertex and its set of path arcs. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L122-L161 (via LTS Wiki)
theorem eq_of_head_of_zip_tail : ∀ (l l' : List α), l.Nodup → l'.Nodup → l.head? = l'.head? →
    (∀ p, p ∈ l.zip l.tail ↔ p ∈ l'.zip l'.tail) → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | [x], [x'], _, _, h, _ => by simpa using h
  | [x], x' :: y' :: t', _, _, _, H => by
    exfalso
    have := (H (x', y')).2 (by simp)
    simp at this
  | x :: y :: t, [x'], _, _, _, H => by
    exfalso
    have := (H (x, y)).1 (by simp)
    simp at this
  | x :: y :: t, x' :: y' :: t', hl, hl', h, H => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have hxy : y = y' := by
      have h1 := (H (x, y)).1 (by simp)
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (List.of_mem_zip h1).1 (List.nodup_cons.1 hl').1
    subst hxy
    have key : ∀ p, p ∈ (y :: t).zip (y :: t).tail ↔ p ∈ (y :: t').zip (y :: t').tail := by
      intro p
      have hp := H p
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢
      constructor
      · intro hp1
        rcases hp.1 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl).1
        · exact h2
      · intro hp1
        rcases hp.2 (Or.inr hp1) with h2 | h2
        · subst h2
          exact absurd (List.of_mem_zip hp1).1 (List.nodup_cons.1 hl').1
        · exact h2
    rw [eq_of_head_of_zip_tail (y :: t) (y :: t') hl.of_cons hl'.of_cons rfl key]

/-- A duplicate-free list from `a` to `b` whose path uses the arc `(a, b)` is `[a, b]`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L164-L179 (via LTS Wiki)
theorem eq_pair_of_mem_zip_tail {l : List α} {a b : α} (hl : l.Nodup) (ha : l.head? = some a)
    (hb : l.getLast? = some b) (hp : (a, b) ∈ l.zip l.tail) : l = [a, b] := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? ha
  rcases t with _ | ⟨y, t⟩
  · simp at hp
  · simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, true_and] at hp
    rcases hp with hy | hp
    · subst hy
      rcases t with _ | ⟨z, t⟩
      · rfl
      · exfalso
        have hmem : b ∈ z :: t := by
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
          exact List.mem_of_getLast? hb
        exact (List.nodup_cons.1 (List.nodup_cons.1 hl).2).1 hmem
    · exact absurd (List.of_mem_zip hp).1 (List.nodup_cons.1 hl).1

end ListFacts

/-! ## Finiteness -/

variable {n : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L187-L191 (via LTS Wiki)
theorem pathSet_finite (adj : Fin n → Fin n → Prop) (x y : Fin n) : (({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some y})).Finite := by
  apply (List.finite_length_le (Fin n) n).subset
  intro l hl
  have h := hl.1.length_le_card
  simpa using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L193-L194 (via LTS Wiki)
theorem cycles_finite (adj : Fin n → Fin n → Prop) : (cycles adj).Finite :=
  Set.toFinite _

/-! ## Cycles -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L198-L205 (via LTS Wiki)
theorem mem_cycles_iff (R : Fin n → Fin n → Prop) (C : Finset (Fin n × Fin n)) :
    C ∈ cycles R ↔ (∃ l : List (Fin n), l.Nodup ∧ 3 ≤ l.length ∧
      C = (l.zip (l.rotate 1)).toFinset) ∧ ∀ p ∈ C, R p.1 p.2 := by
  constructor
  · rintro ⟨l, hnd, hlen, hR, rfl⟩
    exact ⟨⟨l, hnd, hlen, rfl⟩, fun p hp => hR p (List.mem_toFinset.1 hp)⟩
  · rintro ⟨⟨l, hnd, hlen, rfl⟩, hR⟩
    exact ⟨l, hnd, hlen, fun p hp => hR p (List.mem_toFinset.2 hp), rfl⟩

/-- (i) The cycles avoiding the arc `(a, b)` are the cycles of the reversed digraph avoiding
`(b, a)`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L209-L233 (via LTS Wiki)
theorem cycles_sdiff_eq (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b)
    (hba : ¬ adj b a) :
    cycles adj \ {C | (a, b) ∈ C} = cycles (reverse adj a b) \ {C | (b, a) ∈ C} := by
  ext C
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_cycles_iff]
  constructor
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => Or.inl ⟨hR p hp, ?_⟩⟩, fun h => hba (hR _ h)⟩
    rintro ⟨h1, h2⟩
    apply hC
    have : p = (a, b) := Prod.ext h1 h2
    rw [← this]
    exact hp
  · rintro ⟨⟨hshape, hR⟩, hC⟩
    refine ⟨⟨hshape, fun p hp => ?_⟩, fun h => ?_⟩
    · rcases hR p hp with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · exfalso
        apply hC
        have : p = (b, a) := Prod.ext h1 h2
        rw [← this]
        exact hp
    · rcases hR _ h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ⟨rfl, rfl⟩
      · exact hne h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L235-L247 (via LTS Wiki)
theorem three_le_length (R : Fin n → Fin n → Prop) (u v : Fin n) (hne : u ≠ v) (hvu : ¬ R v u)
    {l : List (Fin n)} (hl : l ∈ ({l : List (Fin n) | l.Nodup ∧ l.IsChain R ∧ l.head? = some v ∧ l.getLast? = some u})) : 3 ≤ l.length := by
  obtain ⟨_, hch, hh, hlast⟩ := hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
  · simp at hh
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hlast
    exact absurd (hlast.symm.trans hh) hne
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at hh hlast
    subst hh
    subst hlast
    exact absurd (List.isChain_pair.1 hch) hvu
  · simp

/-- Closing a path from `v` to `u` into its arc set (path arcs and the arc `(u, v)`) is
injective on the paths from `v` to `u`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L251-L270 (via LTS Wiki)
theorem injOn_closing (R : Fin n → Fin n → Prop) (u v : Fin n) :
    Set.InjOn (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) (({l : List (Fin n) | l.Nodup ∧ l.IsChain R ∧ l.head? = some v ∧ l.getLast? = some u})) := by
  rintro l ⟨hnd, _, hh, hlast⟩ l' ⟨hnd', _, hh', hlast'⟩ heq
  apply eq_of_head_of_zip_tail l l' hnd hnd' (hh.trans hh'.symm)
  intro p
  have hp : p ∈ l.zip (l.rotate 1) ↔ p ∈ l'.zip (l'.rotate 1) := by
    rw [← List.mem_toFinset, ← List.mem_toFinset]
    exact Iff.of_eq (congrArg (p ∈ ·) heq)
  rw [mem_zip_rotate_one hh hlast, mem_zip_rotate_one hh' hlast'] at hp
  constructor
  · intro h
    rcases hp.1 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd hh h)
  · intro h
    rcases hp.2 (Or.inl h) with h' | h'
    · exact h'
    · subst h'
      exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hh' h)

/-- (ii) The cycles through the arc `(u, v)` are the closed paths from `v` to `u`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L273-L319 (via LTS Wiki)
theorem cycles_inter_eq_image (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) :
    cycles R ∩ {C | (u, v) ∈ C} =
      (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) '' ({l : List (Fin n) | l.Nodup ∧ l.IsChain R ∧ l.head? = some v ∧ l.getLast? = some u}) := by
  have hne : u ≠ v := by
    rintro rfl
    exact hvu huv
  ext C
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨l, hnd, -, hR, rfl⟩, huvC⟩
    have huvl : (u, v) ∈ l.zip (l.rotate 1) := List.mem_toFinset.1 huvC
    have hvl : v ∈ l := List.mem_rotate.1 (List.of_mem_zip huvl).2
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hvl
    have hrot : (s ++ v :: t).rotate s.length = v :: t ++ s := List.rotate_append_length_eq _ _
    have hmem : ∀ p, p ∈ (v :: t ++ s).zip ((v :: t ++ s).rotate 1) ↔
        p ∈ (s ++ v :: t).zip ((s ++ v :: t).rotate 1) := by
      intro p
      rw [← hrot]
      exact mem_zip_rotate_rotate _ _ _
    have hnd' : (v :: t ++ s).Nodup := by
      rw [← hrot]
      exact List.nodup_rotate.2 hnd
    have hhead : (v :: t ++ s).head? = some v := rfl
    obtain ⟨w, hw⟩ : ∃ w, (v :: t ++ s).getLast? = some w :=
      ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil v (t ++ s))⟩
    have hu : u = w := by
      rcases (mem_zip_rotate_one hhead hw (u, v)).1 ((hmem (u, v)).2 huvl) with h | h
      · exact absurd rfl (snd_ne_of_mem_zip_tail hnd' hhead h)
      · exact (Prod.ext_iff.1 h).1
    subst hu
    refine ⟨v :: t ++ s, ⟨hnd', ?_, hhead, hw⟩, ?_⟩
    · rw [isChain_iff_forall_zip_tail]
      intro p hp
      exact hR p ((hmem p).1 ((mem_zip_rotate_one hhead hw p).2 (Or.inl hp)))
    · ext p
      simp only [List.mem_toFinset]
      exact hmem p
  · rintro ⟨l, hl, rfl⟩
    have hl3 := three_le_length R u v hne hvu hl
    obtain ⟨hnd, hch, hh, hlast⟩ := hl
    refine ⟨⟨l, hnd, hl3, fun p hp => ?_, rfl⟩, ?_⟩
    · rcases (mem_zip_rotate_one hh hlast p).1 hp with h | h
      · exact (isChain_iff_forall_zip_tail R l).1 hch p h
      · subst h
        exact huv
    · exact List.mem_toFinset.2 ((mem_zip_rotate_one hh hlast (u, v)).2 (Or.inr rfl))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L321-L324 (via LTS Wiki)
theorem ncard_cycles_inter (R : Fin n → Fin n → Prop) (u v : Fin n) (huv : R u v)
    (hvu : ¬ R v u) : (cycles R ∩ {C | (u, v) ∈ C}).ncard = ({l : List (Fin n) | l.Nodup ∧ l.IsChain R ∧ l.head? = some v ∧ l.getLast? = some u}).ncard := by
  rw [cycles_inter_eq_image R u v huv hvu, (injOn_closing R u v).ncard_image]

/-- (iii) The paths from `a` to `b` after reversing `a -> b` are the paths from `a` to `b` other
than the single arc. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L328-L354 (via LTS Wiki)
theorem pathSet_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hne : a ≠ b) :
    ({l : List (Fin n) | l.Nodup ∧ l.IsChain (reverse adj a b) ∧ l.head? = some a ∧ l.getLast? = some b}) = ({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some a ∧ l.getLast? = some b}) \ {[a, b]} := by
  ext l
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnd, hch, hh, hlast⟩
    have hch' : l.IsChain adj := by
      rw [isChain_iff_forall_zip_tail] at hch ⊢
      intro p hp
      rcases hch p hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (snd_ne_of_mem_zip_tail hnd hh hp)
    refine ⟨⟨hnd, hch', hh, hlast⟩, ?_⟩
    rintro rfl
    rcases List.isChain_pair.1 hch with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact hne h1
  · rintro ⟨⟨hnd, hch, hh, hlast⟩, hne2⟩
    refine ⟨hnd, ?_, hh, hlast⟩
    rw [isChain_iff_forall_zip_tail] at hch ⊢
    intro p hp
    refine Or.inl ⟨hch p hp, ?_⟩
    rintro ⟨h1, h2⟩
    apply hne2
    have : p = (a, b) := Prod.ext h1 h2
    rw [this] at hp
    exact eq_pair_of_mem_zip_tail hnd hh hlast hp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L356-L359 (via LTS Wiki)
theorem pair_mem_pathSet (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : [a, b] ∈ ({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some a ∧ l.getLast? = some b}) := by
  refine ⟨?_, List.isChain_pair.2 hab, rfl, rfl⟩
  simp [hne]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L361-L367 (via LTS Wiki)
theorem one_le_pathCount (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i) (a b : Fin n)
    (hab : adj a b) : 1 ≤ ({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some a ∧ l.getLast? = some b}).ncard := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact Nat.one_le_iff_ne_zero.2
    ((Set.ncard_pos (pathSet_finite adj a b)).2 ⟨_, pair_mem_pathSet adj a b hab hne⟩).ne'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L369-L373 (via LTS Wiki)
theorem pathCount_reverse (adj : Fin n → Fin n → Prop) (a b : Fin n) (hab : adj a b)
    (hne : a ≠ b) : ({l : List (Fin n) | l.Nodup ∧ l.IsChain (reverse adj a b) ∧ l.head? = some a ∧ l.getLast? = some b}).ncard = ({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some a ∧ l.getLast? = some b}).ncard - 1 := by
  rw [pathSet_reverse adj a b hne,
    Set.ncard_sdiff_singleton_of_mem (pair_mem_pathSet adj a b hab hne)]

/-! ## The gain identity -/

/-- The gain identity for any digraph and any arc `a -> b` whose reverse `b -> a` is not an arc:
the cycles through `a -> b` match the paths from `b` to `a`, and after the reversal the cycles
through `b -> a` match the paths from `a` to `b` other than the single arc. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L380-L399 (via LTS Wiki)
theorem gain_identity_of_not_adj {n : ℕ} (adj : Fin n → Fin n → Prop) (a b : Fin n)
    (hab : adj a b) (hba : ¬ adj b a) :
    (cycles adj).ncard + (({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some a ∧ l.getLast? = some b}).ncard - 1) =
      (cycles (reverse adj a b)).ncard + ({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some b ∧ l.getLast? = some a}).ncard := by
  have hne : a ≠ b := by
    rintro rfl
    exact hba hab
  have hRba : reverse adj a b b a := Or.inr ⟨rfl, rfl⟩
  have hRab : ¬ reverse adj a b a b := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h ⟨rfl, rfl⟩
    · exact hne h
  have hA := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles adj) {C | (a, b) ∈ C}
    (cycles_finite adj)
  have hB := Set.ncard_inter_add_ncard_sdiff_eq_ncard (cycles (reverse adj a b)) {C | (b, a) ∈ C}
    (cycles_finite _)
  rw [ncard_cycles_inter adj a b hab hba] at hA
  rw [ncard_cycles_inter (reverse adj a b) b a hRba hRab, pathCount_reverse adj a b hab hne,
    ← cycles_sdiff_eq adj a b hne hba] at hB
  omega

/-- The gain identity: reversing the arc `a -> b` of a tournament, the number of cycles plus the
number of paths of length at least two from `a` to `b` equals the new number of cycles plus the
number of paths from `b` to `a`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/reductions/opg-adams-conjecture.R3.lean#L404-L411 (via LTS Wiki)
theorem gain_identity {n : ℕ} (adj : Fin n → Fin n → Prop) (hirr : ∀ i, ¬ adj i i)
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) (a b : Fin n) (hab : adj a b) :
    (cycles adj).ncard + (({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some a ∧ l.getLast? = some b}).ncard - 1) =
      (cycles (reverse adj a b)).ncard + ({l : List (Fin n) | l.Nodup ∧ l.IsChain adj ∧ l.head? = some b ∧ l.getLast? = some a}).ncard := by
  have hne : a ≠ b := by
    rintro rfl
    exact hirr a hab
  exact gain_identity_of_not_adj adj a b hab ((htour a b hne).1 hab)

end Bridge

lemma splitHead {n : ℕ} (T : Set (List (Fin n))) (hfin : T.Finite)
    (s : Finset (Fin n)) (ht : ∀ l ∈ T, ∃ u ∈ s, l.head? = some u) :
    T.ncard = ∑ u ∈ s, {l ∈ T | l.head? = some u}.ncard := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    have : T = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro l hl
      obtain ⟨_,h,_⟩ := ht l hl
      simp at h
    simp [this]
  | @insert a s ha ih =>
    let U := {l ∈ T | l.head? ≠ some a}
    have hus : U ⊆ T := fun _ h => h.1
    have hu : ∀ l ∈ U, ∃ u ∈ s, l.head? = some u := by
      intro l hl
      obtain ⟨u,hu,he⟩ := ht l hl.1
      exact ⟨u,(mem_insert.mp hu).resolve_left (by rintro rfl; exact hl.2 he),he⟩
    rw [sum_insert ha]
    have hsum : ∑ u ∈ s, {l ∈ T | l.head? = some u}.ncard = U.ncard := by
      rw [ih U (hfin.subset hus) hu]
      apply Finset.sum_congr rfl
      intro u hu'
      have hn : u ≠ a := fun e => ha (e ▸ hu')
      congr 1
      ext l
      simp only [U,Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.1,by rw [h.2]; simpa using hn⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [hsum]
    exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard T {l | l.head? = some a} hfin).symm

lemma takeHead {n : ℕ} (r : Fin n → Fin n → Prop) (s : Finset (Fin n))
    (x y : Fin n) (hx : x ∈ s) (hxy : x ≠ y) :
    {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧ l.head? = some x ∧
        l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s} =
    List.cons x '' {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
        (∀ z ∈ l.head?, r x z) ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s.erase x} := by
  ext l
  constructor
  · rintro ⟨hn,hc,hh,hl,hs⟩
    obtain ⟨t,rfl⟩ := exists_eq_cons_of_head? hh
    obtain ⟨hxt,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hc₁,hc₂⟩ := List.isChain_cons.mp hc
    refine ⟨t,⟨ht,hc₂,hc₁,?_,?_⟩,rfl⟩
    · cases t with
      | nil => simp [hxy] at hl
      | cons a t => simpa only [List.getLast?_cons_cons] using hl
    · intro i hi
      exact mem_erase.mpr ⟨fun e => hxt (e ▸ hi),hs i (List.mem_cons_of_mem _ hi)⟩
  · rintro ⟨t,⟨ht,hc,hxr,hl,hs⟩,rfl⟩
    refine ⟨List.nodup_cons.mpr ⟨?_,ht⟩,List.isChain_cons.mpr ⟨hxr,hc⟩,rfl,?_,?_⟩
    · intro h
      exact (mem_erase.mp (hs x h)).1 rfl
    · simp [List.getLast?_cons,hl]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact hx
      · exact (mem_erase.mp (hs i h)).2

section Counts
variable {n : ℕ} {r : Fin n → Fin n → Prop}
    {P : Finset (Fin n) → Fin n → Fin n → ℕ}
    (hp : ∀ s x y, P s x y = {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
      l.head? = some x ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s}.ncard)
include hp

lemma first [DecidableRel r] (s : Finset (Fin n))
    (x y : Fin n) (hx : x ∈ s) (hxy : x ≠ y) :
    P s x y = ∑ u ∈ s.erase x with r x u, P (s.erase x) u y := by
  let T := {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
        (∀ z ∈ l.head?, r x z) ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s.erase x}
  have fin : T.Finite := by
    apply (List.finite_length_le (Fin n) n).subset
    intro l hl
    simpa using hl.1.length_le_card
  have ht : ∀ l ∈ T, ∃ u ∈ (s.erase x).filter (r x), l.head? = some u := by
    intro l hl
    cases l with
    | nil => have := hl.2.2.2.1; simp at this
    | cons u l =>
      exact ⟨u,mem_filter.mpr ⟨hl.2.2.2.2 u (by simp),hl.2.2.1 u (by simp)⟩,rfl⟩
  rw [hp,takeHead r s x y hx hxy,Set.ncard_image_of_injective T (by
    intro a b h
    exact (List.cons.inj h).2),splitHead T fin _ ht]
  apply Finset.sum_congr rfl
  intro u hu
  rw [hp]
  congr 1
  ext l
  simp only [T,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hn,hc,_,hy,hs⟩,hh⟩
    exact ⟨hn,hc,hh,hy,hs⟩
  · rintro ⟨hn,hc,hh,hy,hs⟩
    refine ⟨⟨hn,hc,?_,hy,hs⟩,hh⟩
    rw [hh]
    simpa using (mem_filter.mp hu).2

lemma last [DecidableRel r] (s : Finset (Fin n))
    (x y : Fin n) (hy : y ∈ s) (hxy : x ≠ y) :
    P s x y = ∑ u ∈ s.erase y with r u y, P (s.erase y) x u := by
  let q := fun a b => r b a
  let Q := fun t a b => P t b a
  have hq : ∀ t a b, Q t a b = {l : List (Fin n) | l.Nodup ∧ l.IsChain q ∧
      l.head? = some a ∧ l.getLast? = some b ∧ ∀ i ∈ l, i ∈ t}.ncard := by
    intro t a b
    dsimp [Q]
    rw [hp]
    apply Set.ncard_congr (fun l _ => l.reverse)
    · intro l hl
      simpa only [Set.mem_ofPred_eq,q,List.nodup_reverse,List.isChain_reverse,
        List.head?_reverse,List.getLast?_reverse,List.mem_reverse] using
        And.intro hl.1 ⟨hl.2.1,hl.2.2.2.1,hl.2.2.1,hl.2.2.2.2⟩
    · intro a b _ _ h
      simpa using congrArg List.reverse h
    · intro l hl
      refine ⟨l.reverse,?_,List.reverse_reverse _⟩
      simp only [Set.mem_ofPred_eq,List.nodup_reverse,List.isChain_reverse,
        List.head?_reverse,List.getLast?_reverse,List.mem_reverse]
      exact ⟨hl.1,hl.2.1,hl.2.2.2.1,hl.2.2.1,hl.2.2.2.2⟩
  let : DecidableRel q := fun i j => inferInstanceAs (Decidable (r j i))
  exact first hq s y x hy hxy.symm

lemma singleton (s : Finset (Fin n)) (x : Fin n) (hx : x ∈ s) : P s x x = 1 := by
  rw [hp,Set.ncard_eq_one]
  refine ⟨[x],?_⟩
  ext l
  constructor
  · rintro ⟨hn,_,hh,hl,_⟩
    obtain ⟨t,rfl⟩ := exists_eq_cons_of_head? hh
    cases t with
    | nil => rfl
    | cons a t =>
      rw [List.getLast?_cons_cons] at hl
      obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp hl
      exact ((List.nodup_cons.mp hn).1 (by rw [hu]; simp)).elim
  · rintro (rfl : l = [x])
    simp [hx]

lemma direct (s : Finset (Fin n)) (x y : Fin n) (hx : x ∈ s) (hy : y ∈ s)
    (hne : x ≠ y) (h : r x y) : 1 ≤ P s x y := by
  rw [hp]
  apply Nat.one_le_of_lt
  apply (Set.ncard_pos ((pathSet_finite r x y).subset (by
    intro l hl
    exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1⟩))).mpr
  exact ⟨[x,y],by simp [hx,hy,hne,h]⟩

end Counts

section Counts
variable {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    {P : Finset (Fin n) → Fin n → Fin n → ℕ}
    (hp : ∀ s x y, P s x y = {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
      l.head? = some x ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s}.ncard)
include hp

/-- Count closed paths with a marked vertex by its incoming or outgoing arc. -/
lemma balance (hi : ∀ x, ¬r x x) (s : Finset (Fin n)) (b : Fin n) (hb : b ∈ s) :
    (∑ c ∈ s with r b c, P s c b) = ∑ c ∈ s with r c b, P s b c := by
  have he (f : Fin n → Prop) [DecidablePred f] (h : ¬f b) :
      s.filter f = (s.erase b).filter f := by
    ext x
    simp only [mem_filter,mem_erase]
    exact ⟨fun g => ⟨⟨by rintro rfl; exact h g.2,g.1⟩,g.2⟩,fun g => ⟨g.1.2,g.2⟩⟩
  rw [he (r b) (hi b),he (fun c => r c b) (hi b)]
  trans ∑ c ∈ s.erase b with r b c, ∑ v ∈ s.erase b with r v b, P (s.erase b) c v
  · apply Finset.sum_congr rfl
    intro c hc
    exact last hp s c b hb (mem_erase.mp (mem_filter.mp hc).1).1
  · rw [sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    exact (first hp s b c hb (mem_erase.mp (mem_filter.mp hc).1).1.symm).symm

/- A pivot can be deleted completely. Only asymmetric two-edge
configurations matter. Each is weighted by all paths in *both*
directions between its two surviving vertices. -/
set_option maxHeartbeats 850000 in
lemma comparePaths (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    (a b : Fin n) (hab : r a b) :
    let s := univ.erase a
    P univ a b + (∑ i ∈ s with r b i ∧ r i a, (P s i b + P s b i)) =
      P univ b a + 1 + ∑ i ∈ s with r a i ∧ r i b, (P s i b + P s b i) := by
  intro s
  have ne : a ≠ b := fun h => hi a (h ▸ hab)
  have hb : b ∈ s := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have f := first hp univ a b (mem_univ a) ne
  have l := last hp univ b a (mem_univ a) ne.symm
  have bal := balance hp hi s b hb
  have one : (1 : ℕ) = ∑ i ∈ s, if i = b then 1 else 0 := by simp [hb]
  rw [f,l,one]
  apply Nat.add_right_cancel (m := ∑ i ∈ s with r i b, P s b i)
  rw [← bal]
  conv_lhs => rw [bal]
  simp only [s,Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i h
  have hai := (mem_erase.mp h).1.symm
  by_cases hib : i = b
  · subst i
    have := singleton hp s b hb
    simp only [s] at this
    simp [this,hab,(ht a b ne).mp hab,hi]
  · have ia : r i a ↔ ¬r a i := ht i a hai.symm
    have ib : r i b ↔ ¬r b i := ht i b hib
    by_cases h₁ : r a i <;> by_cases h₂ : r b i <;>
      (simp [hib,h₁,h₂,ia,ib]; try omega)

end Counts

section Counts
variable {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    {P : Finset (Fin n) → Fin n → Fin n → ℕ}
    (hp : ∀ s x y, P s x y = {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
      l.head? = some x ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s}.ncard)
include hp

theorem pivotLaw (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    (a b : Fin n) (hab : r a b) :
    let s := univ.erase a
    (cycles (reverse r a b)).ncard + (∑ i ∈ s with r b i ∧ r i a, (P s i b + P s b i)) =
      (cycles r).ncard + ∑ i ∈ s with r a i ∧ r i b, (P s i b + P s b i) := by
  intro s
  have full (x y : Fin n) : P univ x y =
      {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧ l.head? = some x ∧ l.getLast? = some y}.ncard := by
    simp [hp]
  have change := gain_identity r hi ht a b hab
  rw [← full,← full] at change
  have pos := one_le_pathCount r hi a b hab
  rw [← full] at pos
  have he := comparePaths hp hi ht a b hab
  dsimp only [s] at he ⊢
  omega

omit hp [DecidableRel r] in
lemma stays (s t : Finset (Fin n)) (cl : ∀ x ∈ s, ∀ y ∈ t, r x y → x ∈ t)
    (y : Fin n) (hy : y ∈ t) (l : List (Fin n)) (hc : l.IsChain r)
    (hl : l.getLast? = some y) (hs : ∀ i ∈ l, i ∈ s) : ∀ i ∈ l, i ∈ t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.getLast?_singleton,Option.some.injEq] at hl
      simpa [hl] using hy
    | cons b l =>
      obtain ⟨hab,hc'⟩ := List.isChain_cons_cons.mp hc
      rw [List.getLast?_cons_cons] at hl
      have hh := ih hc' hl (fun i h => hs i (List.mem_cons_of_mem _ h))
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact cl _ (hs _ (by simp)) b (hh b (by simp)) hab
      · exact hh _ h

omit [DecidableRel r] in
lemma restrictPaths (s t : Finset (Fin n)) (sub : t ⊆ s)
    (cl : ∀ x ∈ s, ∀ y ∈ t, r x y → x ∈ t)
    (x y : Fin n) (hy : y ∈ t) : P s x y = P t x y := by
  rw [hp,hp]
  congr 1
  ext l
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
      stays s t cl y hy l h.2.1 h.2.2.2.1 h.2.2.2.2⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun i hi => sub (h.2.2.2.2 i hi)⟩⟩

end Counts

section Lead
variable {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]

lemma degreeCount (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    (a b : Fin n) (hab : r a b) :
    (univ.filter (r a)).card + ((univ.erase a).filter (fun i => r b i ∧ r i a)).card =
    (univ.filter (r b)).card + ((univ.erase a).filter (fun i => r a i ∧ r i b)).card + 1 := by
  have ne : a ≠ b := fun h => hi a (h ▸ hab)
  have no := (ht a b ne).mp hab
  have erase (f : Fin n → Prop) [DecidablePred f] (h : ¬f a) :
      (univ.erase a).filter f = univ.filter f := by
    ext x
    simp only [mem_filter,mem_erase,mem_univ,and_true,true_and]
    exact ⟨And.right,fun hx => ⟨by rintro rfl; exact h hx,hx⟩⟩
  rw [erase (fun i => r b i ∧ r i a) (by simp [hi]),erase (fun i => r a i ∧ r i b) (by simp [hi])]
  have one : (1 : ℕ) = ∑ i : Fin n, if i = b then 1 else 0 := by simp
  rw [one]
  simp only [Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hai : i = a
  · subst i
    simp [hi,ne,no]
  by_cases hbi : i = b
  · subst i
    simp [hi,hab,no]
  have ia := ht i a hai
  have ib := ht i b hbi
  by_cases h₁ : r a i <;> by_cases h₂ : r b i <;> simp [hbi,ia,ib,h₁,h₂]

/- Choose the pivot among vertices of directed triangles, minimizing
its outdegree in the original tournament. Wins outside triangles form
a terminal set and cannot interfere with the remaining path counts. -/
set_option maxHeartbeats 850000 in
lemma choosePivot (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    (hnt : ¬∀ x y z, r x y → r y z → r x z) :
    ∃ (a : Fin n) (s u : Finset (Fin n)), u.Nonempty ∧ u ⊆ s ∧ s ⊆ univ.erase a ∧
      (∀ i ∈ univ.erase a, ∀ j ∈ s, r i j → i ∈ s) ∧
      ∀ b ∈ u, r a b ∧
        (univ.erase a).filter (fun i => r a i ∧ r i b) = u.filter (fun i => r i b) ∧
        (univ.erase a).filter (fun i => r b i ∧ r i a) = (s \ u).filter (r b) ∧
        (u.filter (fun i => r i b)).card < ((s \ u).filter (r b)).card := by
  classical
  have ne {i j : Fin n} (h : r i j) : i ≠ j := by rintro rfl; exact hi _ h
  have anti {i j : Fin n} (h : r i j) : ¬ r j i := (ht i j (ne h)).mp h
  let t := univ.filter fun i => ∃ j k, r i j ∧ r j k ∧ r k i
  have non : t.Nonempty := by
    push Not at hnt
    obtain ⟨i,j,k,hij,hjk,hik⟩ := hnt
    have hki : k ≠ i := by rintro rfl; exact anti hij hjk
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,j,k,hij,hjk,(ht k i hki).mpr hik⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image t (fun i => (univ.filter (r i)).card) non
  let u := univ.filter (fun i => r a i ∧ ∃ c, r i c ∧ r c a)
  let v := univ.filter (fun i => r i a)
  have mem (i : Fin n) : i ∈ u ↔ r a i ∧ ∃ c, r i c ∧ r c a := by simp [u]
  have mv (i : Fin n) : i ∈ v ↔ r i a := by simp [v]
  have active (i : Fin n) (hw : r a i) (h : i ∈ t) : i ∈ u := by
    by_contra hn
    have sub : univ.filter (r i) ⊂ univ.filter (r a) := by
      constructor
      · intro j hj
        have hji := (mem_filter.mp hj).2
        have hja : j ≠ a := by rintro rfl; exact anti hw hji
        exact mem_filter.mpr ⟨mem_univ _,(ht a j hja.symm).mpr fun e =>
          hn ((mem i).mpr ⟨hw,j,hji,e⟩)⟩
      · intro H
        exact hi i (mem_filter.mp (H (mem_filter.mpr ⟨mem_univ i,hw⟩))).2
    exact (not_lt_of_ge (hm i h)) (card_lt_card sub)
  have hs : u ∪ v ⊆ univ.erase a := by
    intro i h
    rcases mem_union.mp h with h|h
    · exact mem_erase.mpr ⟨(ne ((mem i).mp h).1).symm,mem_univ _⟩
    · exact mem_erase.mpr ⟨ne ((mv i).mp h),mem_univ _⟩
  have prev (i j : Fin n) (hai : r a i) (hj : j ∈ u) (hij : r i j) : i ∈ u := by
    obtain ⟨_,c,hjc,hca⟩ := (mem j).mp hj
    by_cases hic : r i c
    · exact (mem i).mpr ⟨hai,c,hic,hca⟩
    have hci : c ≠ i := by rintro rfl; exact anti hai hca
    exact active i hai (mem_filter.mpr ⟨mem_univ _,j,c,hij,hjc,(ht c i hci).mpr hic⟩)
  have cl : ∀ i ∈ univ.erase a, ∀ j ∈ u ∪ v, r i j → i ∈ u ∪ v := by
    intro i hi' j hj hij
    by_cases hia : r i a
    · exact mem_union_right _ ((mv i).mpr hia)
    have hai := (ht a i (mem_erase.mp hi').1.symm).mpr hia
    apply mem_union_left
    rcases mem_union.mp hj with h|h
    · exact prev i j hai h hij
    · exact (mem i).mpr ⟨hai,j,hij,(mv j).mp h⟩
  have uv : (u ∪ v) \ u = v := by
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,
      fun g => anti ((mem i).mp g).1 ((mv i).mp h)⟩⟩
  obtain ⟨b,c,hab,hbc,hca⟩ := (mem_filter.mp ha).2
  refine ⟨a,u ∪ v,u,⟨b,(mem b).mpr ⟨hab,c,hbc,hca⟩⟩,subset_union_left,hs,cl,?_⟩
  intro b hb
  obtain ⟨ab,c,bc,ca⟩ := (mem b).mp hb
  have A : (univ.erase a).filter (fun i => r a i ∧ r i b) = u.filter (fun i => r i b) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨prev i b h.2.1 hb h.2.2,h.2.2⟩,
      fun h => ⟨hs (mem_union_left _ h.1),((mem i).mp h.1).1,h.2⟩⟩
  have B : (univ.erase a).filter (fun i => r b i ∧ r i a) = ((u ∪ v) \ u).filter (r b) := by
    rw [uv]
    ext i
    simp only [mem_filter,mv]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨hs (mem_union_right _ ((mv i).mpr h.1)),h.2,h.1⟩⟩
  have hdeg := hm b (mem_filter.mpr ⟨mem_univ _,c,a,bc,ca,ab⟩)
  have eq := degreeCount hi ht a b ab
  rw [A,B] at eq
  exact ⟨ab,A,B,by omega⟩

end Lead

section Rows
variable {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    {P : Finset (Fin n) → Fin n → Fin n → ℕ}
    (hp : ∀ s x y, P s x y = {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
      l.head? = some x ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s}.ncard)
include hp

set_option maxHeartbeats 850000 in
lemma row (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    {s u : Finset (Fin n)} (hs : u ⊆ s) (b : Fin n) (hb : b ∈ u) :
    (∑ i ∈ u with r i b, (P s i b + P s b i)) + 1 + (∑ j ∈ s \ u, P s b j) =
    (∑ j ∈ s \ u with r b j, (P s j b + P s b j)) + ∑ i ∈ u, P s i b := by
  have bal := balance hp hi s b (hs hb)
  have one : (1 : ℕ) = ∑ i ∈ s, if i = b then 1 else 0 := by simp [hs hb]
  have yes : s.filter (fun i => i ∈ u) = u := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩
  have no : s.filter (fun i => i ∉ u) = s \ u := by ext; simp
  rw [← yes,one]
  conv_lhs => arg 2; rw [yes,← no]
  conv_rhs => arg 1; rw [yes,← no]
  apply Nat.add_right_cancel (m := ∑ i ∈ s with r b i, P s i b)
  conv_rhs => rw [bal]
  simp only [Finset.filter_filter,Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i h
  by_cases hib : i = b
  · subst i
    simp [hi,hb,singleton hp s b (hs hb)]
  · have ib := ht i b hib
    by_cases h₁ : i ∈ u <;> by_cases h₂ : r b i <;>
      (simp [hib,h₁,h₂,ib]; try omega)

omit hp in
lemma outDegree (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    {s u : Finset (Fin n)} (hs : u ⊆ s) (b : Fin n) (hb : b ∈ u) :
    (s.filter (r b)).card + (u.filter (fun i => r i b)).card + 1 =
    u.card + ((s \ u).filter (r b)).card := by
  have e : u.filter (fun i => ¬r b i) = insert b (u.filter (fun i => r i b)) := by
    ext i
    by_cases h : i = b
    · simp [h,hi,hb]
    · simp [h,ht i b h]
  have c := card_filter_add_card_filter_not (s := u) (r b)
  rw [e,card_insert_of_notMem (by simp [hi])] at c
  have sub : u.filter (r b) ⊆ s.filter (r b) :=
    fun i h => mem_filter.mpr ⟨hs (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have d : s.filter (r b) \ u.filter (r b) = (s \ u).filter (r b) := by
    ext i
    by_cases h : r b i <;> simp [h]
  have e' := card_sdiff_add_card_eq_card sub
  rw [d] at e'
  omega

end Rows

/- In an unsuccessful row the weights cannot be close to constant.
An internal weight is at least (1 + 1/k) times an external one,
where k counts losses inside the distinguished subset. -/
lemma variation {n : ℕ} (f : Fin n → ℕ) {I J : Finset (Fin n)}
    (gap : I.card < J.card) (pos : ∀ j ∈ J, 0 < f j)
    (dom : (∑ j ∈ J, f j) ≤ ∑ i ∈ I, f i) :
    ∃ i ∈ I, ∃ j ∈ J, 0 < f j ∧ (I.card+1)*f j ≤ I.card*f i ∧ f j < f i := by
  obtain ⟨j,hj,hmin⟩ := J.exists_min_image f (Finset.card_pos.mp (by omega))
  have p := pos j hj
  have lower : (I.card+1)*f j ≤ ∑ i ∈ I, f i := by
    calc
      _ ≤ J.card*f j := Nat.mul_le_mul_right _ gap
      _ = ∑ _ ∈ J, f j := by simp
      _ ≤ ∑ a ∈ J, f a := sum_le_sum hmin
      _ ≤ _ := dom
  have hI : I.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at lower
    simp at lower
    omega
  obtain ⟨i,hi,hmax⟩ := I.exists_max_image f hI
  have e : (I.card+1)*f j ≤ I.card*f i := by
    refine le_trans lower ?_
    simpa using sum_le_sum (s := I) (f := f) (g := fun _ => f i) hmax
  refine ⟨i,hi,j,hj,p,e,?_⟩
  by_contra! h
  have := Nat.mul_le_mul_left I.card h
  rw [Nat.add_mul,one_mul] at e
  omega

lemma three {n : ℕ} {r : Fin n → Fin n → Prop}
    (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    {u : Finset (Fin n)} (hu : u.Nonempty) (h : ∀ b ∈ u, ∃ i ∈ u, r i b) :
    3 ≤ u.card := by
  obtain ⟨b,hb⟩ := hu
  obtain ⟨i,hi',hib⟩ := h b hb
  obtain ⟨j,hj,hji⟩ := h i hi'
  have ne : i ≠ b := by rintro rfl; exact hi _ hib
  have ne' : j ≠ i := by rintro rfl; exact hi _ hji
  have ne'' : j ≠ b := by rintro rfl; exact (ht i _ ne).mp hib hji
  have sub : ({j,i,b} : Finset (Fin n)) ⊆ u := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hj
    · exact hi'
    · exact hb
  simpa [ne,ne',ne''] using card_le_card sub

section Extreme
variable {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    {P : Finset (Fin n) → Fin n → Fin n → ℕ}
    (hp : ∀ s x y, P s x y = {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
      l.head? = some x ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s}.ncard)
include hp

/- An obstruction consists of a strictly smaller tournament with a
subset of high outdegree. Its internal nonconstant paths outnumber
or tie all paths leaving the subset, classified by their endpoints.
Moreover, each vertex must have a quantitatively heavy predecessor. -/
set_option maxHeartbeats 1300000 in
theorem obstruction (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    (hnt : ¬∀ x y z, r x y → r y z → r x z)
    (bad : ¬ ∃ a b, r a b ∧ (cycles (reverse r a b)).ncard < (cycles r).ncard) :
    ∃ (s u : Finset (Fin n)), s.card < n ∧ u ⊆ s ∧ 3 ≤ u.card ∧
      (∀ b ∈ u, u.card ≤ (s.filter (r b)).card) ∧
      (∀ b ∈ u, ∃ i ∈ u, r i b) ∧
      (u.card + ∑ b ∈ u, ∑ j ∈ s \ u, P s b j) ≤ (∑ i ∈ u, ∑ b ∈ u, P s i b) ∧
      ∀ b ∈ u, let k := (u.filter (fun i => r i b)).card
        ∃ i ∈ u, ∃ j ∈ s \ u, r i b ∧ r b j ∧
          0 < P s j b + P s b j ∧
          (k+1)*(P s j b + P s b j) ≤ k*(P s i b + P s b i) ∧
          P s j b + P s b j < P s i b + P s b i := by
  obtain ⟨a,s,u,non,hs,sub,cl,hb⟩ := choosePivot hi ht hnt
  have smaller : s.card < n := by
    have := card_le_card sub
    rw [card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin] at this
    have := a.isLt
    omega
  have high (b : Fin n) (h : b ∈ u) : u.card ≤ (s.filter (r b)).card := by
    have := (hb b h).2.2.2
    have := outDegree hi ht hs b h
    omega
  let W := fun b i => P s i b + P s b i
  have dom (b : Fin n) (h : b ∈ u) :
      (∑ j ∈ s \ u with r b j, W b j) ≤ ∑ i ∈ u with r i b, W b i := by
    obtain ⟨hab,hB,hG,_⟩ := hb b h
    have law := pivotLaw hp hi ht a b hab
    dsimp only at law
    rw [hB,hG] at law
    have swap (i : Fin n) (h' : i ∈ s) :
        P (univ.erase a) i b + P (univ.erase a) b i = W b i := by
      rw [restrictPaths hp _ s sub cl _ b (hs h),restrictPaths hp _ s sub cl _ i h']
    have B := Finset.sum_congr (s₁ := u.filter (fun i => r i b)) rfl
      (fun i h' => swap i (hs (mem_filter.mp h').1))
    have G := Finset.sum_congr (s₁ := (s \ u).filter (r b)) rfl
      (fun i h' => swap i (mem_sdiff.mp (mem_filter.mp h').1).1)
    rw [B,G] at law
    have hn : (cycles r).ncard ≤ (cycles (reverse r a b)).ncard :=
      le_of_not_gt fun g => bad ⟨a,b,hab,g⟩
    apply Nat.le_of_add_le_add_left (a := (cycles r).ncard)
    exact le_trans (Nat.add_le_add_right hn _) law.le
  have spread (b : Fin n) (h : b ∈ u) :
      ∃ i ∈ u.filter (fun i => r i b), ∃ j ∈ (s \ u).filter (r b), 0 < W b j ∧
        ((u.filter (fun i => r i b)).card+1)*W b j ≤
          (u.filter (fun i => r i b)).card*W b i ∧ W b j < W b i := by
    apply variation (W b) (hb b h).2.2.2 _ (dom b h)
    intro j hj
    obtain ⟨hj',hbi⟩ := mem_filter.mp hj
    have hne : b ≠ j := by rintro rfl; exact hi _ hbi
    have low := direct hp s b j (hs h) (mem_sdiff.mp hj').1 hne hbi
    dsimp [W]
    omega
  have prev (b : Fin n) (h : b ∈ u) : ∃ i ∈ u, r i b := by
    obtain ⟨i,h',_⟩ := spread b h
    exact ⟨i,mem_filter.mp h'⟩
  refine ⟨s,u,smaller,hs,three hi ht non prev,high,prev,?_,?_⟩
  · have key (b : Fin n) (h : b ∈ u) :
        1 + (∑ j ∈ s \ u, P s b j) ≤ ∑ i ∈ u, P s i b := by
      have hh := dom b h
      dsimp only [W] at hh
      have := row hp hi ht hs b h
      omega
    have bound := Finset.sum_le_sum key
    rw [Finset.sum_add_distrib,Finset.sum_comm (s := u) (t := u)] at bound
    simpa using bound
  · intro b h k
    obtain ⟨i,hi',j,hj,h1,h2,h3⟩ := spread b h
    exact ⟨i,(mem_filter.mp hi').1,j,(mem_filter.mp hj).1,
      (mem_filter.mp hi').2,(mem_filter.mp hj).2,h1,h2,h3⟩

end Extreme

/-- The reduction works even for tournaments without the extra cut
or degree restrictions of the assigned step. -/
theorem tournament (h1 : H1) (h2 : H2) (n : ℕ) (r : Fin n → Fin n → Prop)
    (hi : ∀ x, ¬r x x) (ht : ∀ i j, i ≠ j → (r i j ↔ ¬r j i))
    (hnt : ¬∀ x y z, r x y → r y z → r x z) :
    ∃ a b, r a b ∧ (cycles (reverse r a b)).ncard < (cycles r).ncard := by
  classical
  by_contra bad
  let P := fun (s : Finset (Fin n)) x y =>
    {l : List (Fin n) | l.Nodup ∧ l.IsChain r ∧
      l.head? = some x ∧ l.getLast? = some y ∧ ∀ i ∈ l, i ∈ s}.ncard
  obtain ⟨s,u,_,sub,hu,high,prev,gap,_⟩ :=
    obstruction (P := P) (r := r) (fun _ _ _ => rfl) hi ht hnt bad
  by_cases extra : ∃ b ∈ u, u.card < (s.filter (r b)).card
  · exact (not_lt_of_ge gap) (h2 n r hi ht s u sub hu prev high extra)
  · apply (not_lt_of_ge gap)
    apply h1 n r hi ht s u sub hu prev
    intro b hb
    exact le_antisymm (le_of_not_gt (fun e => extra ⟨b,hb,e⟩)) (high b hb)

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n r _ hi ht hnt _ _
  exact tournament h1 h2 n r hi ht hnt

end OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R3
