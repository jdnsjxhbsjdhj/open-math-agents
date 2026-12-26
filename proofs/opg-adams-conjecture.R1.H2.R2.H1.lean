import OMAReductions.R_opg_adams_conjecture_R1_H2_R2
import Mathlib

/-!
# Counting cycles created by a single new arc

Cut each new cycle at its unique occurrence of the added arc. Even if
the opposite arc is present, only paths with a nonempty interior count,
since the definition of a cycle requires at least three vertices.
-/

namespace AdamsInsertion

open OMA.S_opg_adams_conjecture (cycles)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/196615 (via LTS Wiki)
-- Credit: @zaileron. The list facts below are from the merged R3 proof,
-- as reused in reductions/opg-adams-conjecture.R3.H2.R2.lean on main.
section ListFacts

variable {α : Type*}

private theorem zip_cons_append_singleton (y : α) : ∀ (x : α) (t : List α),
    (x :: t).zip (t ++ [y]) = (x :: t).zip t ++ [((x :: t).getLast (List.cons_ne_nil x t), y)]
  | x, [] => by simp
  | x, z :: t => by
    rw [List.cons_append, List.zip_cons_cons, zip_cons_append_singleton y z t, List.zip_cons_cons]
    simp

private theorem exists_eq_cons_of_head? {l : List α} {x : α} (hx : l.head? = some x) :
    ∃ t, l = x :: t :=
  List.head?_eq_some_iff.1 hx

/-- The arcs of the closed walk along `l` are the arcs of the path `l` and the closing arc. -/
private theorem mem_zip_rotate_one {l : List α} {x y : α} (hx : l.head? = some x)
    (hy : l.getLast? = some y) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ p ∈ l.zip l.tail ∨ p = (y, x) := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  have hy' : (x :: t).getLast (List.cons_ne_nil x t) = y := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x t)] at hy
    exact Option.some.inj hy
  have hrot : (x :: t).rotate 1 = t ++ [x] := by simp
  rw [hrot, zip_cons_append_singleton, List.mem_append, List.mem_singleton, hy', List.tail_cons]

/-- Rotating a list does not change the arcs of its closed walk. -/
private theorem mem_zip_rotate_rotate (l : List α) (k : ℕ) (p : α × α) :
    p ∈ (l.rotate k).zip ((l.rotate k).rotate 1) ↔ p ∈ l.zip (l.rotate 1) := by
  have h1 : (l.rotate k).rotate 1 = (l.rotate 1).rotate k := by
    rw [List.rotate_rotate, List.rotate_rotate, Nat.add_comm]
  rw [h1, List.zip_eq_zipWith, List.zip_eq_zipWith,
    ← List.zipWith_rotate_distrib _ _ _ _ (by simp), List.mem_rotate]

private theorem isChain_iff_forall_zip_tail (R : α → α → Prop) : ∀ l : List α,
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [x] => by simp
  | x :: y :: t => by
    rw [List.isChain_cons_cons, isChain_iff_forall_zip_tail R (y :: t)]
    simp

/-- In a duplicate-free list, no arc of the path ends at its first vertex. -/
private theorem snd_ne_of_mem_zip_tail {l : List α} {x : α} (hl : l.Nodup) (hx : l.head? = some x)
    {p : α × α} (hp : p ∈ l.zip l.tail) : p.2 ≠ x := by
  obtain ⟨t, rfl⟩ := exists_eq_cons_of_head? hx
  intro h
  have h2 : p.2 ∈ t := (List.of_mem_zip hp).2
  rw [h] at h2
  exact (List.nodup_cons.1 hl).1 h2

/-- A duplicate-free list is determined by its first vertex and its set of path arcs. -/
private theorem eq_of_head_of_zip_tail : ∀ (l l' : List α), l.Nodup → l'.Nodup → l.head? = l'.head? →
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

end ListFacts

variable {n : ℕ}

private def longPaths (D : Fin n → Fin n → Prop) (x y : Fin n) : Set (List (Fin n)) :=
  {l | l.Nodup ∧ l.IsChain D ∧ l.head? = some x ∧ l.getLast? = some y ∧ 3 ≤ l.length}

-- The closing map and its injectivity are adapted from @zaileron's
-- injOn_closing in R3, restricting the domain to paths of length at least three.
private theorem injOn_closing (R : Fin n → Fin n → Prop) (u v : Fin n) :
    Set.InjOn (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) (longPaths R v u) := by
  rintro l ⟨hnd, _, hh, hlast, _⟩ l' ⟨hnd', _, hh', hlast', _⟩ heq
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

-- The rotation argument is adapted from @zaileron's cycles_inter_eq_image.
-- Here the graph need not be oriented. Length, rather than absence of the
-- reverse edge, rules out two-cycles.
private theorem new_cycles (D : Fin n → Fin n → Prop) (u v : Fin n) (huv : ¬ D u v) :
    cycles (fun x y => D x y ∨ (x = u ∧ y = v)) \ cycles D =
      (fun l : List (Fin n) => (l.zip (l.rotate 1)).toFinset) '' longPaths D v u := by
  ext C
  constructor
  · rintro ⟨⟨l, hnd, hlen, hR, rfl⟩, hold⟩
    have huvl : (u, v) ∈ l.zip (l.rotate 1) := by
      by_contra h
      apply hold
      refine ⟨l, hnd, hlen, ?_, rfl⟩
      intro p hp
      refine (hR p hp).resolve_right ?_
      intro he
      have heq : p = (u, v) := Prod.ext he.1 he.2
      apply h
      rw [← heq]
      exact hp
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
    refine ⟨v :: t ++ s, ⟨hnd', ?_, hhead, hw, ?_⟩, ?_⟩
    · rw [isChain_iff_forall_zip_tail]
      intro p hp
      have hr := hR p ((hmem p).1 ((mem_zip_rotate_one hhead hw p).2 (Or.inl hp)))
      exact hr.resolve_right fun he => snd_ne_of_mem_zip_tail hnd' hhead hp he.2
    · rw [← hrot, List.length_rotate]
      exact hlen
    · ext p
      simp only [List.mem_toFinset]
      exact hmem p
  · rintro ⟨l, ⟨hnd, hch, hh, hlast, hlen⟩, rfl⟩
    refine ⟨⟨l, hnd, hlen, fun p hp => ?_, rfl⟩, ?_⟩
    · rcases (mem_zip_rotate_one hh hlast p).1 hp with h | h
      · exact Or.inl ((isChain_iff_forall_zip_tail D l).1 hch p h)
      · subst h
        exact Or.inr ⟨rfl, rfl⟩
    · rintro ⟨m, _, _, hm, heq⟩
      have hmem : (u, v) ∈ (l.zip (l.rotate 1)).toFinset :=
        List.mem_toFinset.2 ((mem_zip_rotate_one hh hlast (u, v)).2 (Or.inr rfl))
      change (l.zip (l.rotate 1)).toFinset = (m.zip (m.rotate 1)).toFinset at heq
      rw [heq] at hmem
      exact huv (hm (u, v) (List.mem_toFinset.1 hmem))

private theorem path_interiors (D : Fin n → Fin n → Prop) (x y : Fin n) :
    longPaths D x y = (fun t : List (Fin n) => x :: (t ++ [y])) ''
      {t : List (Fin n) | t ≠ [] ∧ (x :: (t ++ [y])).Nodup ∧ (x :: (t ++ [y])).IsChain D} := by
  ext l
  constructor
  · rintro ⟨hnd, hch, hh, hlast, hlen⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
    have ht : t.getLast? = some y := by
      cases t with
      | nil => simp at hlen
      | cons a t => simpa only [List.getLast?_cons_cons] using hlast
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp ht
    refine ⟨q, ⟨?_, hnd, hch⟩, rfl⟩
    rintro rfl
    simp at hlen
  · rintro ⟨t, ⟨hne, hnd, hch⟩, rfl⟩
    refine ⟨hnd, hch, rfl, ?_, ?_⟩
    · exact List.getLast?_concat (l := x :: t)
    · cases t with
      | nil => exact False.elim (hne rfl)
      | cons a t =>
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega

theorem count_insertions : OMA.R_opg_adams_conjecture_R1_H2_R2.H1 := by
  intro n D a b _ hab
  have hinj : Function.Injective (fun t : List (Fin n) => b :: (t ++ [a])) := by
    intro x y heq
    exact List.append_cancel_right (List.cons.inj heq).2
  rw [new_cycles D a b hab, (injOn_closing D a b).ncard_image, path_interiors D b a]
  apply Set.InjOn.ncard_image
  exact hinj.injOn

end AdamsInsertion

theorem OMA.solution : OMA.R_opg_adams_conjecture_R1_H2_R2.H1 :=
  AdamsInsertion.count_insertions
