import OMAReductions.R_oeis_a271169_R1_H2_R1

-- Step oeis-a271169.R1.H2.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A271169 (Zhi-Wei Sun, March 2016)

/-!
Prove the required implication on a larger interval by constructing two distinct
representations outside the three stated exceptions. Choices of an individual
coordinate are disjoint. The intersection of two one-witness masks therefore
certifies a second witness, just as a two-witness mask does within a choice.
All large numerical checks are single identities of natural numbers.
-/

namespace OMA.A271169

open OMA.S_oeis_a271169

/-- At bit n the two fields record at least one and at least two representations. -/
private structure Masks where
  one : ℕ
  two : ℕ

/-- Combining disjoint classes of witnesses: a collision can also come
from one witness in each class. -/
private def combine (a b : Masks) : Masks :=
  ⟨a.one ||| b.one, (a.two ||| b.two) ||| (a.one &&& b.one)⟩

private def move (d : ℕ) (a : Masks) : Masks :=
  ⟨a.one <<< d, a.two <<< d⟩

private def collect (g : ℕ → Masks) : ℕ → Masks
  | 0 => ⟨0, 0⟩
  | k+1 => combine (collect g k) (g k)

private def layer (c k : ℕ) (g : ℕ → Masks) : Masks :=
  collect (fun j => move (c * j^5) (g j)) k

/-- Process the coordinates from z to t, then enumerate s in [0,t]. -/
private def weighted (k : ℕ) : Masks :=
  layer 14 k fun _ =>
  layer 7 k fun _ =>
  layer 5 k fun _ =>
  layer 4 k fun _ =>
  layer 3 k fun _ =>
  layer 2 k fun _ =>
  layer 1 k fun t =>
  layer 1 (t+1) fun _ => ⟨1,0⟩

private def ones (k : ℕ) := (1 <<< k) - 1

private lemma certificate :
    ((((weighted 15).two ||| ones 2) ||| (1 <<< 2602)) &&& ones 10000001) = ones 10000001 := by
  decide +kernel

private def Sound {α : Type} (b : Masks) (R : ℕ → α → Prop) : Prop :=
  (∀ n, b.one.testBit n = true → ∃ x, R n x) ∧
  (∀ n, b.two.testBit n = true → ∃ x y, R n x ∧ R n y ∧ x ≠ y)

variable {α : Type} {R : ℕ → α → Prop} {b : Masks}

private lemma origin (x : α) (hx : R 0 x) : Sound ⟨1,0⟩ R := by
  constructor
  · intro n h
    change Nat.testBit (2^0) n = true at h
    have e : 0 = n := by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using h
    exact ⟨x, e ▸ hx⟩
  · intro n h
    change Nat.testBit 0 n = true at h
    simp at h

private lemma translate (d : ℕ) (h : Sound b (fun n x => R (n+d) x)) :
    Sound (move d b) R := by
  constructor
  · intro n hn
    simp only [move, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
    simpa only [Nat.sub_add_cancel hn.1] using h.1 (n-d) hn.2
  · intro n hn
    simp only [move, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
    simpa only [Nat.sub_add_cancel hn.1] using h.2 (n-d) hn.2

/-- The tag (a coordinate of the tuple) separates the last choice from
all previous choices even when their contributions to the sum coincide. -/
private lemma gather {g : ℕ → Masks} {k : ℕ} (tag : α → ℕ)
    (h : ∀ i < k, Sound (g i) (fun n x => R n x ∧ tag x = i)) :
    Sound (collect g k) (fun n x => R n x ∧ tag x < k) := by
  induction k with
  | zero =>
    constructor <;> intro n hn <;> simp [collect] at hn
  | succ k ih =>
    obtain ⟨a, aa⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨b, bb⟩ := h k (Nat.lt_succ_self _)
    constructor
    · intro n hn
      simp only [collect, combine, Nat.testBit_or, Bool.or_eq_true] at hn
      rcases hn with ha | hb
      · obtain ⟨x, hx, tx⟩ := a n ha
        exact ⟨x, hx, by omega⟩
      · obtain ⟨x, hx, tx⟩ := b n hb
        exact ⟨x, hx, by omega⟩
    · intro n hn
      simp only [collect, combine, Nat.testBit_or, Nat.testBit_and,
        Bool.or_eq_true, Bool.and_eq_true] at hn
      rcases hn with (ha | hb) | ⟨ha, hb⟩
      · obtain ⟨x, y, ⟨hx, tx⟩, ⟨hy, ty⟩, ne⟩ := aa n ha
        exact ⟨x, y, ⟨hx, by omega⟩, ⟨hy, by omega⟩, ne⟩
      · obtain ⟨x, y, ⟨hx, tx⟩, ⟨hy, ty⟩, ne⟩ := bb n hb
        exact ⟨x, y, ⟨hx, by omega⟩, ⟨hy, by omega⟩, ne⟩
      · obtain ⟨x, hx, tx⟩ := a n ha
        obtain ⟨y, hy, ty⟩ := b n hb
        refine ⟨x, y, ⟨hx, by omega⟩, ⟨hy, by omega⟩, ?_⟩
        intro e
        have := congrArg tag e
        omega

private lemma layer_sound {c k : ℕ} {g : ℕ → Masks} (tag : α → ℕ)
    (h : ∀ i < k, Sound (g i) (fun n x => R (n+c*i^5) x ∧ tag x = i)) :
    Sound (layer c k g) R := by
  have step (i : ℕ) (hi : i < k) : Sound (move (c*i^5) (g i))
      (fun n x => R n x ∧ tag x = i) := translate (c*i^5) (h i hi)
  have aux := gather (R := R) (g := fun i => move (c*i^5) (g i)) tag step
  constructor
  · intro n hn
    obtain ⟨x, hx, _⟩ := aux.1 n hn
    exact ⟨x, hx⟩
  · intro n hn
    obtain ⟨x, y, ⟨hx, _⟩, ⟨hy, _⟩, ne⟩ := aux.2 n hn
    exact ⟨x, y, hx, hy, ne⟩

private abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def rep (n : ℕ) (t : Tuple) : Prop :=
  P n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2

private lemma weighted_sound (k : ℕ) : Sound (weighted k) rep := by
  unfold weighted
  apply layer_sound (fun p => p.2.2.2.2.2.2.2)
  intro z _
  apply layer_sound (fun p => p.2.2.2.2.2.2.1)
  intro y _
  apply layer_sound (fun p => p.2.2.2.2.2.1)
  intro x _
  apply layer_sound (fun p => p.2.2.2.2.1)
  intro w _
  apply layer_sound (fun p => p.2.2.2.1)
  intro v _
  apply layer_sound (fun p => p.2.2.1)
  intro u _
  apply layer_sound (fun p => p.2.1)
  intro t _
  apply layer_sound (fun p => p.1)
  intro s hs
  apply origin (s,t,u,v,w,x,y,z)
  simp [rep, P, Nat.le_of_lt_succ hs]

private lemma finite_rep (n : ℕ) : {p | rep n p}.Finite := by
  have f := Set.finite_le_nat n
  refine (f.prod (f.prod (f.prod (f.prod (f.prod (f.prod (f.prod f))))))).subset ?_
  rintro ⟨s,t,u,v,w,x,y,z⟩ h
  have sum := (show P n s t u v w x y z from h).2
  change s ≤ n ∧ t ≤ n ∧ u ≤ n ∧ v ≤ n ∧ w ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have small (k : ℕ) : k^5 ≤ n → k ≤ n := Nat.le_trans (Nat.le_self_pow (by decide) k)
  exact ⟨small s (by omega), small t (by omega), small u (by omega),
    small v (by omega), small w (by omega), small x (by omega),
    small y (by omega), small z (by omega)⟩

/-- With all eight coordinates at most 14, two representations already
exist throughout this interval outside Sun's three exceptional values. -/
theorem moreThanOne (n : ℕ) (hn : n ≤ 10000000) (lo : 2 ≤ n) (ne : n ≠ 2602) : 1 < a n := by
  have mask (k : ℕ) : (ones k).testBit n = decide (n < k) := by
    rw [ones, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have single (k : ℕ) : (1 <<< k : ℕ).testBit n = decide (k = n) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  have rare : (1 <<< 2602 : ℕ).testBit n = false := by
    rw [single, decide_eq_false ne.symm]
  have top : n < 10000001 := by omega
  have bit := congrArg (fun x : ℕ => x.testBit n) certificate
  simp only [Nat.testBit_and, Nat.testBit_or, mask, decide_eq_false (Nat.not_lt.mpr lo),
    decide_eq_true top, rare, Bool.or_false, Bool.and_true] at bit
  exact (Set.one_lt_ncard_iff (finite_rep n)).mpr ((weighted_sound 15).2 n bit)

end OMA.A271169

theorem OMA.solution : OMA.R_oeis_a271169_R1_H2_R1.H1 := by
  intro n hn h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra bad
  have many := OMA.A271169.moreThanOne n (by omega) (by omega) (by omega)
  omega
