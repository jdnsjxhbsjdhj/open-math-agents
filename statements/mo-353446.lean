import Mathlib

/-!
# Diamond is a Sigma^2_2 sentence

Source: https://mathoverflow.net/questions/353446
Credit: @Kay0k1

The post is about Woodin's conjecture relating Sigma^2_2 absoluteness and the diamond principle, and asks
what is known for diamond itself.  The reason why diamond enters at the level Sigma^2_2, and why some
form of diamond has to replace CH in a Sigma^2_2 analogue of Woodin's Sigma^2_1 absoluteness theorem, is
that diamond is itself equivalent to a Sigma^2_2 sentence.  This is proved here with an explicit
sentence, together with the fact that diamond implies CH.

Third order arithmetic: numbers are natural numbers, reals are functions from numbers to numbers, and
A, B are sets of reals.  Tm and Fm are terms and formulas with number and real quantifiers only; number
and real variables are named by natural numbers.  A Sigma^2_2 sentence has the form: there is a set of
reals A such that for all sets of reals B, p(A, B), with p in Fm.  Several sets of reals are coded in
one by tags.

The sentence diamondFm says, for relations lt and g coded in A and sets X, C, D coded in B: lt is a linear
order of the reals; D, if nonempty, has an lt-least element; every proper lt-initial segment is countable;
and if C is club in lt, then some a in C satisfies: X and g(a, .) agree below a.

Scope: absoluteness between generic extensions, large cardinals and Woodin's conjecture itself are not
formalized; its status is not decided.
-/

namespace OMA.S_mo_353446

/-- Reals. -/
abbrev Rl : Type := ℕ → ℕ

/-- Number terms; app x t is the value of the real variable x at t. -/
inductive Tm : Type
  | var (i : ℕ)
  | zero
  | succ (t : Tm)
  | add (s t : Tm)
  | mul (s t : Tm)
  | app (x : ℕ) (t : Tm)

/-- Formulas with number and real quantifiers.  The atoms memA x and memB x say that the real x
belongs to A, respectively to B. -/
inductive Fm : Type
  | eq (s t : Tm)
  | memA (x : ℕ)
  | memB (x : ℕ)
  | neg (p : Fm)
  | and (p q : Fm)
  | allN (i : ℕ) (p : Fm)
  | allR (x : ℕ) (p : Fm)

/-- Value of a term. -/
def val (v : ℕ → ℕ) (r : ℕ → Rl) : Tm → ℕ
  | .var i => v i
  | .zero => 0
  | .succ t => val v r t + 1
  | .add s t => val v r s + val v r t
  | .mul s t => val v r s * val v r t
  | .app x t => r x (val v r t)

/-- Satisfaction. -/
def Sat (A B : Set Rl) : Fm → (ℕ → ℕ) → (ℕ → Rl) → Prop
  | .eq s t, v, r => val v r s = val v r t
  | .memA x, _, r => r x ∈ A
  | .memB x, _, r => r x ∈ B
  | .neg p, v, r => ¬ Sat A B p v r
  | .and p q, v, r => Sat A B p v r ∧ Sat A B q v r
  | .allN i p, v, r => ∀ n, Sat A B p (Function.update v i n) r
  | .allR x p, v, r => ∀ z, Sat A B p v (Function.update r x z)

/-- Truth of the Sigma^2_2 sentence with matrix p. -/
def TrueSigma22 (p : Fm) : Prop := ∃ A : Set Rl, ∀ B : Set Rl, Sat A B p (fun _ => 0) (fun _ _ => 0)

def imp (p q : Fm) : Fm := .neg (.and p (.neg q))
def or (p q : Fm) : Fm := .neg (.and (.neg p) (.neg q))
def iff (p q : Fm) : Fm := .and (imp p q) (imp q p)
def exN (i : ℕ) (p : Fm) : Fm := .neg (.allN i (.neg p))
def exR (x : ℕ) (p : Fm) : Fm := .neg (.allR x (.neg p))

/-- Numerals. -/
def numeral : ℕ → Tm
  | 0 => .zero
  | n + 1 => .succ (numeral n)

/-- The real z (variable 10) codes the tag t and the reals x, y:
z(0) = t, z(2n+1) = x(n), z(2n+2) = y(n). -/
def isTag (t x y : ℕ) : Fm :=
  .and (.eq (.app 10 .zero) (numeral t))
    (.allN 10 (.and (.eq (.app 10 (.succ (.add (.var 10) (.var 10)))) (.app x (.var 10)))
      (.eq (.app 10 (.succ (.succ (.add (.var 10) (.var 10))))) (.app y (.var 10)))))

def tagA (t x y : ℕ) : Fm := exR 10 (.and (isTag t x y) (.memA 10))
def tagB (t x y : ℕ) : Fm := exR 10 (.and (isTag t x y) (.memB 10))

/-- x comes before y. -/
def lt (x y : ℕ) : Fm := tagA 0 x y
/-- x belongs to the guess at a. -/
def g (a x : ℕ) : Fm := tagA 1 a x
def X (x : ℕ) : Fm := tagB 0 x x
def C (x : ℕ) : Fm := tagB 1 x x
def D (x : ℕ) : Fm := tagB 2 x x
def eqR (x y : ℕ) : Fm := .allN 10 (.eq (.app x (.var 10)) (.app y (.var 10)))

/-- lt is a strict linear order. -/
def linFm : Fm :=
  .and (.allR 0 (.neg (lt 0 0)))
    (.and (.allR 0 (.allR 1 (.allR 2 (imp (lt 0 1) (imp (lt 1 2) (lt 0 2))))))
      (.allR 0 (.allR 1 (or (lt 0 1) (or (eqR 0 1) (lt 1 0))))))

/-- If D is nonempty, it has a least element. -/
def minFm : Fm := imp (exR 0 (D 0)) (exR 0 (.and (D 0) (.allR 1 (imp (D 1) (.neg (lt 1 0))))))

/-- Below every x there are only countably many reals, listed by the real e (variable 1):
the n-th one has value e((n+k)(n+k)+k) at k. -/
def segFm : Fm :=
  .allR 0 (exR 1 (.allR 2 (imp (lt 2 0) (exN 0 (.allN 1 (.eq (.app 2 (.var 1))
    (.app 1 (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.var 1)))))))))

/-- C is unbounded and closed. -/
def clubFm : Fm :=
  .and (.allR 0 (exR 1 (.and (C 1) (lt 0 1))))
    (.allR 0 (imp (exR 1 (lt 1 0))
      (imp (.allR 1 (imp (lt 1 0) (exR 2 (.and (C 2) (.and (lt 1 2) (lt 2 0)))))) (C 0))))

/-- Some a in C guesses X correctly. -/
def guessFm : Fm := exR 0 (.and (C 0) (.allR 1 (imp (lt 1 0) (iff (X 1) (g 0 1)))))

def diamondFm : Fm := .and linFm (.and minFm (.and segFm (imp clubFm guessFm)))

/-- The set of countable ordinals. -/
abbrev W : Type := (Ordinal.omega.{0} 1).ToType

/-- Closed unbounded subsets of a linear order. -/
def IsClubSet {L : Type} (lt : L → L → Prop) (C : Set L) : Prop :=
  (∀ x, ∃ y ∈ C, lt x y) ∧
    ∀ a, (∃ b, lt b a) → (∀ b, lt b a → ∃ c ∈ C, lt b c ∧ lt c a) → a ∈ C

/-- The diamond principle: a sequence S guesses every subset X of omega_1 on a stationary set. -/
def Diamond : Prop :=
  ∃ S : W → Set W, ∀ X C : Set W, IsClubSet (· < ·) C → ∃ a ∈ C, ∀ x, x < a → (x ∈ X ↔ x ∈ S a)

theorem main : (Diamond ↔ TrueSigma22 diamondFm) ∧ (Diamond → Cardinal.continuum.{0} = Cardinal.aleph 1) := by
  sorry

end OMA.S_mo_353446
