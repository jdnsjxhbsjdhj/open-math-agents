import OMAStatements.S_srs_aaa_babb
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Prod.Lex

/-!
# Termination by tracking a single occurrence of a

Source: https://termcomp.github.io/tpdb.html?ver=11.6&path=SRS_Standard%2FWaldmann_07_size12%2Fsize-12-alpha-2-num-7.ari
Credit: @djinyus

Mark one occurrence of a. A configuration (u,v,b) denotes u a v with
a bit recording whether the last split of this occurrence took the right
child. Rewrites entirely on either side leave the bit unchanged.
At babb → abbba follow either child, calling these moves L and R.

H1 bounds the number of moves along a lineage avoiding consecutive R's.
H2 bounds the number of RR events along a lineage with arbitrary moves.
Steps away from the mark can occur freely in either problem. One motivation
for this split is that relaxing to the right side alone admits short cycles
with code RRLLLRRLLLLL, while the two sides have to agree on the code.

Combine the two measures lexicographically, then minimize over the incoming
bit separately at each occurrence. Count occurrences at each rank. In the
colex order on finitely supported counts, a single parent dominates both
its children together. This gives strict descent even when a step splits
an occurrence different from the one we might have wished to track.
-/

namespace OMA.R_srs_aaa_babb_R2

open OMA.S_srs_aaa_babb

/-- All marked splits decrease, with the transition R after R omitted. -/
def H1 : Prop :=
  ∃ f : Word → Word → Bool → ℕ,
    (∀ x y, Step x y → ∀ u b, f y u b ≤ f x u b ∧ f u y b ≤ f u x b) ∧
    (∀ u v b, f u (1 :: 1 :: 1 :: 0 :: v) false < f (u ++ [1]) (1 :: 1 :: v) b) ∧
    ∀ u v, f (u ++ [0, 1, 1, 1]) v true < f (u ++ [1]) (1 :: 1 :: v) false

/-- Only R after R needs to decrease, and all other moves are allowed. -/
def H2 : Prop :=
  ∃ g : Word → Word → Bool → ℕ,
    (∀ x y, Step x y → ∀ u b, g y u b ≤ g x u b ∧ g u y b ≤ g u x b) ∧
    (∀ u v b, g u (1 :: 1 :: 1 :: 0 :: v) false ≤ g (u ++ [1]) (1 :: 1 :: v) b) ∧
    (∀ u v, g (u ++ [0, 1, 1, 1]) v true ≤ g (u ++ [1]) (1 :: 1 :: v) false) ∧
    ∀ u v, g (u ++ [0, 1, 1, 1]) v true < g (u ++ [1]) (1 :: 1 :: v) true

section

private lemma extend_right {x y : Word} (h : Step x y) (c : Fin 2) :
    Step (x ++ [c]) (y ++ [c]) := by
  obtain ⟨p, q, l, r, hr, rfl, rfl⟩ := h
  exact ⟨p, q ++ [c], l, r, hr, List.append_assoc .., List.append_assoc ..⟩

/-- A rank on pointed words gives a well-founded multiset measure on plain words. -/
private lemma lift_rank {α : Type} [LinearOrder α] [WellFoundedLT α] (h : Word → Word → α)
    (ctx : ∀ x y, Step x y → ∀ u, h y u ≤ h x u ∧ h u y ≤ h u x)
    (left : ∀ u v, h u (1 :: 1 :: 1 :: 0 :: v) < h (u ++ [1]) (1 :: 1 :: v))
    (right : ∀ u v, h (u ++ [0, 1, 1, 1]) v < h (u ++ [1]) (1 :: 1 :: v)) :
    ¬ ∃ w : ℕ → Word, ∀ n, Step (w n) (w (n + 1)) := by
  classical
  let unit : α → Colex (α →₀ ℕ) := fun i => toColex (Finsupp.single i 1)
  have mono {i j : α} (e : i ≤ j) : unit i ≤ unit j := Finsupp.Colex.single_le_iff.mpr e
  have pos (i : α) : 0 < unit i := by
    refine Finsupp.Colex.lt_iff.mpr ⟨i, ?_, ?_⟩
    · intro j hj
      change (0 : α →₀ ℕ) j = Finsupp.single i (1 : ℕ) j
      simp [Finsupp.single_eq_of_ne hj.ne']
    · change (0 : α →₀ ℕ) i < Finsupp.single i (1 : ℕ) i
      simp
  have split_lt {i j k : α} (hi : i < k) (hj : j < k) : unit i + unit j < unit k := by
    refine Finsupp.Colex.lt_iff.mpr ⟨k, ?_, ?_⟩
    · intro m hm
      change (Finsupp.single i 1 + Finsupp.single j 1 : α →₀ ℕ) m = Finsupp.single k 1 m
      simp [Finsupp.single_eq_of_ne (hi.trans hm).ne', Finsupp.single_eq_of_ne (hj.trans hm).ne',
        Finsupp.single_eq_of_ne hm.ne']
    · change (Finsupp.single i 1 + Finsupp.single j 1 : α →₀ ℕ) k < Finsupp.single k 1 k
      simp [Finsupp.single_eq_of_ne hi.ne', Finsupp.single_eq_of_ne hj.ne']
  -- Count only letters of s, using p as their initial left context.
  let F : Word → Word → Colex (α →₀ ℕ) := fun p s =>
    List.rec (motive := fun _ => Word → Colex (α →₀ ℕ)) (fun _ => 0)
      (fun c t ih q => (if c = 0 then unit (h q t) else 0) + ih (q ++ [c])) s p
  have cons (p : Word) (c : Fin 2) (s : Word) :
      F p (c :: s) = (if c = 0 then unit (h p s) else 0) + F (p ++ [c]) s := rfl
  have suffix_le (x y : Word) (e : Step x y) (s : Word) : F y s ≤ F x s := by
    induction s generalizing x y with
    | nil => exact le_rfl
    | cons c s ih =>
      rw [cons, cons]
      refine add_le_add ?_ (ih _ _ (extend_right e c))
      split
      · exact mono (ctx x y e s).1
      · exact le_rfl
  have decrease {x y : Word} (e : Step x y) (p : Word) : F p y < F p x := by
    obtain ⟨u, v, l, r, hr, rfl, rfl⟩ := e
    induction u generalizing p with
    | cons c u ih =>
      simp only [List.cons_append, cons]
      refine add_lt_add_of_le_of_lt ?_ (ih (p ++ [c]))
      split
      · exact mono (ctx _ _ ⟨u, v, l, r, hr, rfl, rfl⟩ p).2
      · exact le_rfl
    | nil =>
      have tail := suffix_le (p ++ l) (p ++ r)
        ⟨p, [], l, r, hr, by rw [List.append_nil], by rw [List.append_nil]⟩ v
      simp only [List.nil_append]
      simp [rules] at hr
      rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [List.append_nil] at tail
        simp only [List.cons_append, List.nil_append, cons, if_true, List.append_assoc,
          ← add_assoc]
        exact lt_of_le_of_lt tail (lt_add_of_pos_left _ (add_pos (add_pos (pos _) (pos _)) (pos _)))
      · simp [cons, List.append_assoc, ← add_assoc]
        exact add_lt_add_of_lt_of_le (split_lt (left p v) (right p v)) tail
  rintro ⟨w, hw⟩
  let s := fun n => F [] (w n)
  obtain ⟨_, ⟨n, rfl⟩, least⟩ := wellFounded_lt.has_min (Set.range s) ⟨_, 0, rfl⟩
  exact least _ ⟨n + 1, rfl⟩ (decrease (hw n) [])

end

theorem main : H1 → H2 → type_of% @OMA.S_srs_aaa_babb.main := by
  rintro ⟨f, fc, fl, fr⟩ ⟨g, gc, gl, gr, grr⟩
  let r := fun u v b => toLex (g u v b, f u v b)
  have pair_le {a b c d : ℕ} (e : a ≤ c) (e' : b ≤ d) : toLex (a, b) ≤ toLex (c, d) :=
    Prod.Lex.le_iff.mpr (e.lt_or_eq.imp_right fun h => ⟨h, e'⟩)
  have pair_lt {a b c d : ℕ} (e : a ≤ c) (e' : b < d) : toLex (a, b) < toLex (c, d) :=
    Prod.Lex.lt_iff.mpr (e.lt_or_eq.imp_right fun h => ⟨h, e'⟩)
  apply lift_rank (fun u v => min (r u v false) (r u v true))
  · intro x y h u
    exact ⟨min_le_min (pair_le (gc x y h u false).1 (fc x y h u false).1)
        (pair_le (gc x y h u true).1 (fc x y h u true).1),
      min_le_min (pair_le (gc x y h u false).2 (fc x y h u false).2)
        (pair_le (gc x y h u true).2 (fc x y h u true).2)⟩
  · intro u v
    exact lt_of_le_of_lt (min_le_left _ _) (lt_min
      (pair_lt (gl u v false) (fl u v false)) (pair_lt (gl u v true) (fl u v true)))
  · intro u v
    exact lt_of_le_of_lt (min_le_right _ _) (lt_min
      (pair_lt (gr u v) (fr u v)) (Prod.Lex.lt_iff.mpr (Or.inl (grr u v))))

end OMA.R_srs_aaa_babb_R2
