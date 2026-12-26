import Mathlib

/-!
# A theory of ordinal numbers extending arithmetic that interprets ZF* + V = OD

Source: https://mathoverflow.net/questions/133684
Credit: @Kay0k1

Takeuti interpreted ZF + V=L in a first order theory of ordinal numbers that extends Peano arithmetic.
The post asks for the same with ZF* + V=OD, where ZF* is ZF with large cardinal axioms: is there a theory
ORD(OD) of ordinal numbers which extends arithmetic, and which has a formula in y, z saying that the set
G(y) is an element of the set G(z)? Here G(x) is the set correlated to the ordinal x by the definable
well-ordering of the universe.

The theorem gives such a theory for every extension T of ZF in which a formula G defines a
one-to-one correspondence between the ordinals and the universe. The language has symbols for the
order, for addition and multiplication, and a binary symbol `el`. The axioms are those of T with
membership replaced by `el`, together with finitely many axioms which depend only on G.
-/

namespace OMA.S_mo_133684

/-- First order formulas with variables `x₀, x₁, …` and atomic formulas from `A`. -/
inductive Fm (A : Type) : Type
  | atom (a : A) : Fm A
  | eq (i j : ℕ) : Fm A
  | neg (φ : Fm A) : Fm A
  | and (φ ψ : Fm A) : Fm A
  | all (i : ℕ) (φ : Fm A) : Fm A

/-- Satisfaction, where `I` says which atomic formulas hold. -/
def Sat {A M : Type} (I : A → (ℕ → M) → Prop) : Fm A → (ℕ → M) → Prop
  | .atom a, e => I a e
  | .eq i j, e => e i = e j
  | .neg φ, e => ¬ Sat I φ e
  | .and φ ψ, e => Sat I φ e ∧ Sat I ψ e
  | .all i φ, e => ∀ x, Sat I φ (Function.update e i x)

/-- All formulas in `T` are valid in the structure. -/
def Models {A M : Type} (I : A → (ℕ → M) → Prop) (T : Set (Fm A)) : Prop :=
  ∀ φ ∈ T, ∀ e, Sat I φ e

/-! ### Set theory -/

/-- The atomic formula `(i, j)` of set theory says that `x_i` is an element of `x_j`. -/
abbrev SetFm := Fm (ℕ × ℕ)

section

variable {M : Type} (E : M → M → Prop)

def mem : ℕ × ℕ → (ℕ → M) → Prop := fun p e => E (e p.1) (e p.2)

/-- The axioms of ZF for a structure with membership `E`, which need not be well-founded. -/
structure ZF : Prop where
  ext : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  foundation : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  pairing : ∀ x y, ∃ p, ∀ q, E q p ↔ q = x ∨ q = y
  union : ∀ a, ∃ u, ∀ q, E q u ↔ ∃ z, E z a ∧ E q z
  power : ∀ a, ∃ u, ∀ q, E q u ↔ ∀ x, E x q → E x a
  separation : ∀ (φ : SetFm) (e : ℕ → M) (i : ℕ) (a : M),
    ∃ b, ∀ q, E q b ↔ E q a ∧ Sat (mem E) φ (Function.update e i q)
  replacement : ∀ (φ : SetFm) (e : ℕ → M) (i j : ℕ), i ≠ j → ∀ a : M,
    (∀ x, E x a → ∃! y, Sat (mem E) φ (Function.update (Function.update e i x) j y)) →
    ∃ b, ∀ y, E y b ↔
      ∃ x, E x a ∧ Sat (mem E) φ (Function.update (Function.update e i x) j y)
  infinity : ∃ w, (∃ z, E z w ∧ ∀ x, ¬ E x z) ∧
    ∀ x, E x w → ∃ s, E s w ∧ ∀ q, E q s ↔ E q x ∨ q = x

/-- `a` is an ordinal: a transitive set linearly ordered by membership. -/
def Ord (a : M) : Prop :=
  (∀ b, E b a → ∀ c, E c b → E c a) ∧ ∀ b c, E b a → E c a → E b c ∨ b = c ∨ E c b

/-- The formula `G` says that the set `x` is correlated to `a`. Here `x₀ = a`, and all other variables
have the value `x`. -/
def Rep (G : SetFm) (a x : M) : Prop := Sat (mem E) G (fun n => if n = 0 then a else x)

/-- `G` defines a one-to-one correspondence between the ordinals and the universe. -/
def Correlates (G : SetFm) : Prop :=
  (∀ a, Ord E a → ∃! x, Rep E G a x) ∧ ∀ x, ∃! a, Ord E a ∧ Rep E G a x

end

/-! ### Ordinal numbers -/

/-- Atomic formulas about ordinals: `x_i < x_j`, `x_i + x_j = x_k`, `x_i * x_j = x_k`, and
`el x_i x_j`. -/
inductive OAt : Type
  | lt (i j : ℕ) : OAt
  | add (i j k : ℕ) : OAt
  | mul (i j k : ℕ) : OAt
  | el (i j : ℕ) : OAt

/-- Structures for this language. -/
structure OStr (N : Type) where
  lt : N → N → Prop
  add : N → N → N → Prop
  mul : N → N → N → Prop
  el : N → N → Prop

section

variable {N : Type} (S : OStr N)

def OStr.I : OAt → (ℕ → N) → Prop
  | .lt i j, e => S.lt (e i) (e j)
  | .add i j k, e => S.add (e i) (e j) (e k)
  | .mul i j k, e => S.mul (e i) (e j) (e k)
  | .el i j, e => S.el (e i) (e j)

def OStr.Zero (z : N) : Prop := ∀ x, ¬ S.lt x z

/-- `y` is the least element above `x`. -/
def OStr.Succ (x y : N) : Prop := S.lt x y ∧ ∀ u, S.lt x u → u = y ∨ S.lt y u

/-- `x` is a finite ordinal: every `y ≤ x` is zero or a successor. -/
def OStr.Fin (x : N) : Prop := ∀ y, S.lt y x ∨ y = x → S.Zero y ∨ ∃ u, S.Succ u y

/-- The structure is a model of a theory of ordinals extending Peano arithmetic. The order is
linear, every nonempty definable class has a least element, and the finite ordinals satisfy the axioms
of Peano arithmetic, with induction for all formulas of the language and all parameters. There
are also infinite ordinals. -/
structure OrdinalArithmetic : Prop where
  irrefl : ∀ x, ¬ S.lt x x
  trans : ∀ x y z, S.lt x y → S.lt y z → S.lt x z
  total : ∀ x y, S.lt x y ∨ x = y ∨ S.lt y x
  least : ∀ (φ : Fm OAt) (e : ℕ → N) (i : ℕ), (∃ x, Sat S.I φ (Function.update e i x)) →
    ∃ x, Sat S.I φ (Function.update e i x) ∧
      ∀ y, S.lt y x → ¬ Sat S.I φ (Function.update e i y)
  zero : ∃ z, S.Zero z ∧ S.Fin z
  succ : ∀ x, ∃ y, S.Succ x y ∧ (S.Fin x → S.Fin y)
  succ_ne_zero : ∀ x y, S.Succ x y → ¬ S.Zero y
  succ_inj : ∀ x x' y, S.Succ x y → S.Succ x' y → x = x'
  add_total : ∀ x y, S.Fin x → S.Fin y → ∃ z, S.Fin z ∧ ∀ z', S.add x y z' ↔ z' = z
  add_zero : ∀ x z, S.Fin x → S.Zero z → S.add x z x
  add_succ : ∀ x y y' u v, S.Fin x → S.Fin y → S.Succ y y' → S.add x y u → S.Succ u v →
    S.add x y' v
  mul_total : ∀ x y, S.Fin x → S.Fin y → ∃ z, S.Fin z ∧ ∀ z', S.mul x y z' ↔ z' = z
  mul_zero : ∀ x z, S.Fin x → S.Zero z → S.mul x z z
  mul_succ : ∀ x y y' u v, S.Fin x → S.Fin y → S.Succ y y' → S.mul x y u → S.add u x v →
    S.mul x y' v
  induction : ∀ (φ : Fm OAt) (e : ℕ → N) (i : ℕ),
    (∀ z, S.Zero z → Sat S.I φ (Function.update e i z)) →
    (∀ x y, S.Fin x → Sat S.I φ (Function.update e i x) → S.Succ x y →
      Sat S.I φ (Function.update e i y)) →
    ∀ x, S.Fin x → Sat S.I φ (Function.update e i x)
  infinite : ∃ x, ¬ S.Fin x

end

/-- Replace membership by `el`. -/
def tr : SetFm → Fm OAt
  | .atom p => .atom (.el p.1 p.2)
  | .eq i j => .eq i j
  | .neg φ => .neg (tr φ)
  | .and φ ψ => .and (tr φ) (tr ψ)
  | .all i φ => .all i (tr φ)

/-- The theory of ordinals: the axioms of `T` for `el`, and the axioms in `B`. -/
def ORD (T : Set SetFm) (B : Set (Fm OAt)) : Set (Fm OAt) := tr '' T ∪ B

theorem main : ∀ G : SetFm, ∃ B : Set (Fm OAt), B.Finite ∧ ∀ T : Set SetFm,
    (∀ (M : Type) (E : M → M → Prop), Nonempty M → Models (mem E) T → ZF E ∧ Correlates E G) →
    -- models of the theory: they extend arithmetic, `el` gives a model of `T`, and `el y z` says that the
    -- set correlated to the ordinal with number `y` is an element of the one with number `z`
    (∀ (N : Type) (S : OStr N), Nonempty N → Models S.I (ORD T B) →
      OrdinalArithmetic S ∧ Models (mem S.el) T ∧
      ∃ o : N → N, (∀ y, Ord S.el (o y) ∧ Rep S.el G (o y) y) ∧
        (∀ a, Ord S.el a → ∃ y, o y = a) ∧ ∀ x y, S.lt x y ↔ S.el (o x) (o y)) ∧
    -- the ordinals of every model of `T` form a model of the theory, where `el a b` says that the
    -- set `G a` is an element of the set `G b`
    (∀ (M : Type) (E : M → M → Prop), Nonempty M → Models (mem E) T →
      ∃ S : OStr {a // Ord E a}, Models S.I (ORD T B) ∧ (∀ a b, S.lt a b ↔ E a.1 b.1) ∧
        ∀ a b, S.el a b ↔ ∃ x y, Rep E G a.1 x ∧ Rep E G b.1 y ∧ E x y) ∧
    -- the interpretation of `T` is faithful
    ∀ φ : SetFm,
      (∀ (M : Type) (E : M → M → Prop), Nonempty M → Models (mem E) T → ∀ e, Sat (mem E) φ e) ↔
      ∀ (N : Type) (S : OStr N), Nonempty N → Models S.I (ORD T B) → ∀ e, Sat S.I (tr φ) e := by
  sorry

end OMA.S_mo_133684
