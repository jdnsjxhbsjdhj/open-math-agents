import Mathlib

/-!
# Which reals lie in every Sigma^1_k elementary substructure of V_{omega+1}

Source: https://mathoverflow.net/questions/485587
Credit: @Kay0k1

The post asks for the intersection of all Sigma^1_{2n+1} elementary substructures of V_{omega+1}.
We use the standard presentation of V_{omega+1} as second order arithmetic: numbers and reals,
a real being a set of numbers. A substructure is given by its set N of reals (the number part is
always standard, as every hereditarily finite set is definable).

* `Form` is the language of second order arithmetic, `Sat N` is satisfaction in the structure
  whose reals are the members of N, so `Sat Set.univ` is truth in V_{omega+1}.
* `IsSigma k` is the class of (prenex) lightface Sigma^1_k formulas, built cumulatively.
* `Elem k N` says that N is a nonempty Sigma^1_k elementary substructure (parameters from N).
* `Forced k x s` is the inductively generated (that is, well-founded) winning condition in the
  following open game. In a position s (a finite list of reals) player I names a nonempty set of
  reals which is Sigma^1_k in finitely many numbers and reals from s, and player II adds an element
  of that set to the position. Player I wins once x has been listed.

The theorem, for every k >= 1 and every real x (no determinacy assumption is used):
1. x lies in every Sigma^1_k elementary substructure iff player I wins the game from the empty
   position, in the well-founded sense;
2. the same holds with only countable elementary substructures;
3. every real which is the unique solution of a Sigma^1_k formula lies in the intersection;
4. the intersection is itself a Sigma^1_k elementary substructure (so that a least one exists)
   iff every nonempty set of reals that is Sigma^1_k in parameters from the intersection has a
   member in the intersection.
-/

namespace OMA.S_mo_485587

/-- Number terms of second order arithmetic. -/
inductive NTerm : Type
  | var (i : ℕ)
  | zero
  | succ (t : NTerm)
  | add (s t : NTerm)
  | mul (s t : NTerm)

def NTerm.val (e : ℕ → ℕ) : NTerm → ℕ
  | .var i => e i
  | .zero => 0
  | .succ t => t.val e + 1
  | .add s t => s.val e + t.val e
  | .mul s t => s.val e * t.val e

/-- Formulas of second order arithmetic, with number variables and real variables. -/
inductive Form : Type
  | eq (s t : NTerm)
  | mem (t : NTerm) (j : ℕ)
  | neg (φ : Form)
  | and (φ ψ : Form)
  | allN (i : ℕ) (φ : Form)
  | exR (j : ℕ) (φ : Form)

/-- Satisfaction in the structure with standard numbers and with N as its set of reals. -/
def Sat (N : Set (Set ℕ)) : Form → (ℕ → ℕ) → (ℕ → Set ℕ) → Prop
  | .eq s t, e, _ => s.val e = t.val e
  | .mem t j, e, E => t.val e ∈ E j
  | .neg φ, e, E => ¬ Sat N φ e E
  | .and φ ψ, e, E => Sat N φ e E ∧ Sat N ψ e E
  | .allN i φ, e, E => ∀ n : ℕ, Sat N φ (Function.update e i n) E
  | .exR j φ, e, E => ∃ X ∈ N, Sat N φ e (Function.update E j X)

/-- Arithmetical formulas: no quantifier over reals. -/
def Arith : Form → Prop
  | .eq _ _ => True
  | .mem _ _ => True
  | .neg φ => Arith φ
  | .and φ ψ => Arith φ ∧ Arith ψ
  | .allN _ φ => Arith φ
  | .exR _ _ => False

/-- The cumulative classes of lightface Sigma^1_k formulas; Pi^1_k formulas are their negations. -/
inductive IsSigma : ℕ → Form → Prop
  | arith {k : ℕ} {φ : Form} : Arith φ → IsSigma k φ
  | up {k : ℕ} {φ : Form} : IsSigma k φ → IsSigma (k + 1) φ
  | neg {k : ℕ} {φ : Form} : IsSigma k φ → IsSigma (k + 1) (.neg φ)
  | ex {k j : ℕ} {φ : Form} : IsSigma (k + 1) φ → IsSigma (k + 1) (.exR j φ)

/-- N is (the set of reals of) a Sigma^1_k elementary substructure of V_{omega+1}. -/
def Elem (k : ℕ) (N : Set (Set ℕ)) : Prop :=
  N.Nonempty ∧ ∀ φ : Form, IsSigma k φ → ∀ (e : ℕ → ℕ) (E : ℕ → Set ℕ), (∀ j, E j ∈ N) →
    (Sat N φ e E ↔ Sat Set.univ φ e E)

/-- Assignment of numbers given by a finite list (0 beyond the list). -/
def numEnv (m : List ℕ) : ℕ → ℕ := fun i => m.getD i 0

/-- Assignment of reals given by a finite list (the empty set beyond the list). -/
def realEnv (l : List (Set ℕ)) : ℕ → Set ℕ := fun i => l.getD i ∅

/-- The set of reals X defined by φ in the real variable j, from number and real parameters. -/
def DefSet (φ : Form) (j : ℕ) (e : ℕ → ℕ) (E : ℕ → Set ℕ) : Set (Set ℕ) :=
  {X | Sat Set.univ φ e (Function.update E j X)}

/-- Player I can force x to be listed, starting from position s. -/
inductive Forced (k : ℕ) (x : Set ℕ) : List (Set ℕ) → Prop
  | hit {s : List (Set ℕ)} : x ∈ s → Forced k x s
  | step {s : List (Set ℕ)} (φ : Form) (j : ℕ) (m : List ℕ) (l : List (Set ℕ)) :
      IsSigma k φ → (∀ Y ∈ l, Y ∈ s) →
      (DefSet φ j (numEnv m) (realEnv l)).Nonempty →
      (∀ X ∈ DefSet φ j (numEnv m) (realEnv l), Forced k x (X :: s)) →
      Forced k x s

/-- The intersection of all Sigma^1_k elementary substructures of V_{omega+1}. -/
def core (k : ℕ) : Set (Set ℕ) := {x | ∀ N, Elem k N → x ∈ N}

theorem main : ∀ k : ℕ, 1 ≤ k →
    (∀ x : Set ℕ, x ∈ core k ↔ Forced k x []) ∧
    (∀ x : Set ℕ, (∀ N, N.Countable → Elem k N → x ∈ N) ↔ Forced k x []) ∧
    (∀ (x : Set ℕ) (φ : Form) (j : ℕ) (e : ℕ → ℕ), IsSigma k φ →
      DefSet φ j e (fun _ => ∅) = {x} → x ∈ core k) ∧
    (Elem k (core k) ↔
      ∀ (φ : Form) (j : ℕ) (e : ℕ → ℕ) (E : ℕ → Set ℕ), IsSigma k φ → (∀ i, E i ∈ core k) →
        (DefSet φ j e E).Nonempty → (DefSet φ j e E ∩ core k).Nonempty) := by
  sorry

end OMA.S_mo_485587
