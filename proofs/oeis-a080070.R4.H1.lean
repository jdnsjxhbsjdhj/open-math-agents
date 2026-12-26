import OMAReductions.R_oeis_a080070_R4

/-!
# Rotation of three counts on plane forests

The three-step argument uses a count related to the six-phase vertex
observation in project note 2477118. Include the outer sibling list when
counting. After three iterations of a nonempty forest each count has
increased by one, so the discrepancy at index three persists forever.
-/

section

open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT

/- The decoder and reflection identities follow PR 287649 by @para1lel and project
   note 2551905 by @NIGHTPURI. -/
theorem plane_word (t : BT) : (t.word.map not).reverse = t.refl.word := by
  have cat (a b : BT) : (a.fappend b).word = a.word ++ b.word := by
    induction a <;> simp [fappend, word, *]
  induction t <;> simp [word, BT.refl, *]

theorem faithful : Function.Injective BT.word := by
  let read : Bool → List BT → List BT
    | false, s => leaf :: s
    | _, a :: b :: s => node a b :: s
    | _, s => s
  have parse (t : BT) (s : List BT) : t.word.foldr read (leaf :: s) = t :: s := by
    induction t generalizing s <;> simp [word, read, *]
  intro a b h
  simpa [← h, parse] using parse b []

theorem plane_twice (x : BT) : x.refl.refl = x :=
  faithful <| by simp [← plane_word, Function.comp_def]

def empty : BT → ℕ
  | leaf => 1
  | node _ _ => 0

def first : BT → ℕ
  | leaf => 0
  | node l _ => empty l

def many : BT → ℕ
  | leaf => 0
  | node _ r => 1 - empty r

def sub (g : BT → ℕ) : BT → ℕ
  | leaf => 0
  | node l r => g l + sub g l + sub g r

/-- Leaves in first position in their sibling list. -/
def f (t : BT) := first t + sub first t

/-- Sibling lists of length at least two. -/
def p (t : BT) := many t + sub many t

/-- Leaves in last position in their sibling list. -/
def z : BT → ℕ
  | leaf => 0
  | node l r => empty l + empty r - 1 + z l + z r

lemma fend (g : BT → ℕ) (a b : BT) :
    sub g (a.fappend (node b leaf)) = sub g a + g b + sub g b := by
  induction a <;> simp [fappend, sub, *]; omega

lemma refl_all (t : BT) : f t.refl = z t ∧ many t.refl = many t ∧
    sub many t.refl = sub many t ∧ empty t.refl = empty t := by
  have e (a b : BT) : empty (a.fappend (node b leaf)) = 0 ∧
      many (a.fappend (node b leaf)) = 1 - empty a ∧
      first (a.fappend (node b leaf)) = first a + (empty b + empty a - 1) := by
    rcases a with _ | ⟨_, _ | _⟩ <;> cases b <;> exact ⟨rfl, rfl, rfl⟩
  induction t <;> simp only [BT.refl, f, z, sub, e, fend] at * <;>
    simp only [first, many, empty, and_true] at *; omega

lemma mirror_all (t : BT) : sub first t.mirror = p t ∧ p (node leaf t.mirror) = f t ∧
    first t.mirror + many t + empty t = 1 ∧ many t.mirror + first t + empty t = 1 ∧
    z t.mirror = z t ∧ empty t.mirror = empty t := by
  induction t <;> simp only [mirror, sub, p, f, many, first, empty, z, and_true] at *; omega

lemma rotate (m : ℕ) (hm : 1 ≤ m) :
    f (seqT m) = m / 3 + 1 ∧ p (seqT m) = (m + 1) / 3 ∧ z (seqT m) = (m + 2) / 3 :=
  Nat.le_induction ⟨rfl, rfl, rfl⟩ (fun m hm _ => by
    have := mirror_all (seqT m).refl
    have := refl_all (seqT m)
    have := refl_all (seqT m).refl
    have : empty (seqT m) = 0 := by cases m with | zero => omega | succ => rfl
    simp only [seqT, mirror, f, p, z, sub, first, many, empty, plane_twice] at *
    omega) m hm

theorem OMA.solution : OMA.R_oeis_a080070_R4.H1 := fun n h => by
  rw [plane_word] at h
  have := (refl_all (seqT (3 * (n + 1)))).1
  rw [faithful h] at this
  have := rotate (3 * (n + 1)) (by omega)
  omega

end
