import OMAStatements.S_srs_gebhardt_19
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.WellFounded

-- Credit: @Qwert-ly (original proof and certificate), @winsid96 (shorter proof)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/352300

open OMA.S_srs_gebhardt_19

namespace Gebhardt19

abbrev Label := Fin 9
abbrev Score := ℕ × ℕ
abbrev Update := Label → Label × Score

-- Read from right to left. The first component is additive, while the
-- second doubles the weight of each successive bit. Keep the original
-- certificate's nine labels, numbered in the same order.
def cell0 : Label → Label → Score :=
  ![![(1, 5), (2, 3), (1, 2), (0, 6), (0, 7), (1, 3), (1, 2), (1, 1), (2, 1)],
    ![(1, 4), (2, 2), (1, 0), (0, 4), (0, 6), (0, 4), (1, 0), (1, 0), (2, 0)],
    ![(0, 5), (0, 6), (2, 8), (1, 8), (0, 4), (1, 0), (2, 8), (0, 7), (1, 0)],
    ![(0, 6), (1, 4), (2, 0), (1, 8), (0, 6), (1, 0), (2, 8), (1, 0), (1, 2)],
    ![(1, 8), (2, 8), (2, 8), (1, 8), (0, 8), (1, 3), (2, 8), (1, 1), (2, 8)],
    ![(1, 0), (1, 8), (2, 0), (1, 8), (0, 6), (1, 0), (2, 8), (0, 7), (2, 0)],
    ![(0, 6), (1, 4), (2, 0), (1, 8), (0, 6), (1, 0), (2, 0), (0, 6), (0, 4)],
    ![(1, 8), (2, 8), (2, 8), (1, 8), (0, 7), (1, 3), (2, 8), (1, 1), (2, 8)],
    ![(1, 6), (2, 4), (0, 6), (0, 6), (0, 8), (1, 4), (1, 2), (1, 2), (2, 2)]]

def cell1 : Label → Label → Score :=
  ![![(1, 4), (2, 2), (1, 0), (0, 4), (0, 6), (0, 4), (1, 0), (1, 0), (2, 0)],
    ![(0, 5), (1, 3), (1, 0), (0, 3), (0, 0), (0, 3), (0, 3), (0, 1), (1, 1)],
    ![(1, 8), (2, 8), (1, 8), (0, 8), (0, 8), (1, 4), (1, 8), (1, 8), (2, 8)],
    ![(1, 8), (2, 8), (1, 8), (0, 8), (0, 8), (1, 4), (1, 8), (1, 8), (2, 8)],
    ![(1, 8), (2, 8), (1, 2), (0, 6), (0, 7), (1, 3), (1, 2), (1, 8), (2, 8)],
    ![(1, 8), (2, 8), (0, 6), (0, 6), (0, 8), (1, 4), (1, 2), (1, 8), (2, 8)],
    ![(1, 8), (2, 0), (0, 8), (0, 8), (0, 0), (0, 6), (0, 8), (0, 8), (2, 0)],
    ![(1, 8), (2, 0), (1, 0), (0, 4), (0, 0), (0, 6), (0, 5), (0, 8), (2, 0)],
    ![(1, 8), (2, 8), (1, 8), (0, 8), (0, 1), (0, 5), (0, 8), (0, 8), (2, 8)]]

def cell (b : Fin 2) := if b = 0 then cell0 else cell1

def a1 : Update :=
  ![(4, 1, 2), (4, 1, 2), (5, 1, 0),
    (5, 1, 2), (4, 1, 3), (4, 1, 0),
    (5, 0, 3), (4, 1, 1), (4, 1, 0)]

def a2 : Update :=
  ![(2, 1, 1), (2, 1, 0), (3, 1, 0),
    (3, 1, 2), (3, 1, 1), (3, 1, 2),
    (3, 0, 4), (3, 1, 0), (2, 0, 3)]

def a3 : Update :=
  ![(0, 1, 1), (0, 1, 0), (1, 0, 3),
    (1, 1, 1), (0, 1, 1), (1, 1, 3),
    (1, 0, 3), (0, 1, 1), (0, 0, 3)]

def b1 : Update :=
  ![(5, 1, 0), (5, 0, 3), (7, 1, 1),
    (4, 1, 2), (4, 1, 4), (4, 1, 2),
    (4, 1, 2), (4, 1, 3), (5, 0, 3)]

def b2 : Update :=
  ![(3, 1, 1), (6, 1, 0), (2, 0, 2),
    (2, 1, 0), (3, 1, 1), (3, 0, 4),
    (2, 0, 2), (3, 1, 1), (3, 1, 2)]

def b3 : Update :=
  ![(1, 1, 0), (1, 0, 1), (0, 1, 1),
    (0, 1, 1), (0, 1, 0), (8, 1, 0),
    (0, 0, 3), (0, 0, 3), (1, 0, 2)]

def weigh (a s : Score) : Score := (a.1 + s.1, a.2 + 2 * s.2)

-- A path chooses one label at each cut. There is no terminal constraint.
def Path : Word → Label → Score → Prop
  | [], _, s => s = (0, 0)
  | b :: w, i, s => ∃ j t, Path w j t ∧ s = weigh (cell b i j) t

theorem inhabitedPath (w : Word) : ∃ s, Path w 0 s := by
  induction w with
  | nil => exact ⟨(0, 0), rfl⟩
  | cons b w ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨_, 0, t, ht, rfl⟩

-- The new score plus the cut correction d must be at most x.
abbrev Covers (x y d : Score) : Prop :=
  y.1 + d.1 < x.1 ∨ (y.1 + d.1 = x.1 ∧ y.2 + d.2 ≤ x.2)

def Sim (l : Update) (u v : Word) : Prop :=
  ∀ i s, Path u i s → ∃ t, Path v (l i).1 t ∧ Covers (s.1 + 1, s.2) t (l i).2

-- A single local inequality lets us prepend one cell. The correction at
-- the shared cut cancels, leaving only the new left boundary correction.
theorem prepend (l r : Update) {b c : Fin 2} {u v : Word}
    (localBound : ∀ i j, Covers (weigh (cell b i j) (r j).2)
      (cell c (l i).1 (r j).1) (l i).2)
    (tail : Sim r u v) : Sim l (b :: u) (c :: v) := by
  intro i s h
  obtain ⟨j, x, hx, rfl⟩ := h
  obtain ⟨y, hy, bound⟩ := tail j x hx
  refine ⟨_, ⟨(r j).1, y, hy, rfl⟩, ?_⟩
  have head := localBound i j
  simp only [Covers, weigh] at head bound ⊢
  omega

-- Both boundaries preserve labels. The right boundary permits equality.
-- The extra unit at the left boundary forces strict lexicographic descent.
def weak (i : Label) : Label × Score := (i, 1, 0)
def strict (i : Label) : Label × Score := (i, 1, 1)

theorem unchanged (u : Word) : Sim weak u u :=
  fun _ s h => ⟨s, h, Or.inr ⟨rfl, Nat.le_refl _⟩⟩

set_option maxHeartbeats 2000000 in
theorem descent {x y : Word} (h : Step x y) : Sim strict x.reverse y.reverse := by
  rcases h with ⟨u, v, a, b, hr, rfl, rfl⟩
  simp only [List.reverse_append]
  induction v.reverse with
  | cons c cs ih =>
    apply prepend strict strict _ ih
    intro i j
    refine Or.inr ⟨rfl, ?_⟩
    change (cell c i j).2 + 1 ≤ (cell c i j).2 + 2
    omega
  | nil =>
    simp only [List.nil_append]
    simp [rules] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine prepend strict a1 ?_ (prepend a1 a2 ?_ (prepend a2 a3 ?_
        (prepend a3 weak ?_ (unchanged u.reverse))))
      all_goals decide +kernel
    · refine prepend strict b1 ?_ (prepend b1 b2 ?_ (prepend b2 b3 ?_
        (prepend b3 weak ?_ (unchanged u.reverse))))
      all_goals decide +kernel

-- A hypothetical infinite derivation has a least path score among all
-- its words. The very next rewrite supplies a strictly smaller one.
theorem termination : ¬ ∃ f : ℕ → Word, ∀ n, Step (f n) (f (n + 1)) := by
  rintro ⟨f, h⟩
  obtain ⟨s, hs⟩ := inhabitedPath (f 0).reverse
  obtain ⟨x, ⟨n, hx⟩, minimal⟩ :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.has_min
      {t | ∃ k, Path (f k).reverse 0 t} ⟨s, 0, hs⟩
  obtain ⟨y, hy, bound⟩ := descent (h n) 0 x hx
  apply minimal y ⟨n + 1, hy⟩
  apply Prod.lex_def.mpr
  change y.1 < x.1 ∨ y.1 = x.1 ∧ y.2 < x.2
  simp only [Covers, strict] at bound
  omega

end Gebhardt19

theorem OMA.solution : type_of% @OMA.S_srs_gebhardt_19.main :=
  Gebhardt19.termination
