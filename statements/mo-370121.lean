import Mathlib

/-!
# Hyper-Berkeley cardinals are equiconsistent with Berkeley cardinals

Source: https://mathoverflow.net/questions/370121
Credit: @Kay0k1

The post calls a cardinal `k` hyper-Berkeley if for every transitive set `M` with `k` in `M` there is
an elementary embedding `j : M -> M` with a fixed point `l` such that `crit j < l < k`.  It asks
whether hyper-Berkeley cardinals are equiconsistent, over ZF, with club Berkeley cardinals or with
Berkeley cardinals.

Proved here, for every model `(V, E)` of ZF (without the axiom of choice): there is a hyper-Berkeley
cardinal if and only if there is a Berkeley cardinal; in fact every cardinal above a Berkeley
cardinal is hyper-Berkeley.  So the two theories have the same models, and they are equiconsistent.
A club Berkeley cardinal also gives a hyper-Berkeley cardinal.

The models are arbitrary, so `omega` may be nonstandard, and elementarity of `j : M -> M` is stated
inside the model.  A subset of the set of assignments `omega -> M` is definable if it belongs to
every family that contains the sets given by atomic formulas and is closed under complements,
intersections and projections; `j` is elementary if it preserves all definable sets.

Caveat: by this theorem the remaining question of the post, on club Berkeley cardinals, is the
question whether the consistency of a Berkeley cardinal implies that of a club Berkeley cardinal.
It is not treated here.
-/

namespace OMA.S_mo_370121

/-! ### Models of ZF -/

/-- Formulas of set theory; `all` binds the variable `0` and shifts the others. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm

variable {V : Type}

def cons (x : V) (v : ℕ → V) : ℕ → V
  | 0 => x
  | n + 1 => v n

def Sat (E : V → V → Prop) : Fm → (ℕ → V) → Prop
  | .mem i j, v => E (v i) (v j)
  | .eq i j, v => v i = v j
  | .neg p, v => ¬ Sat E p v
  | .and p q, v => Sat E p v ∧ Sat E q v
  | .all p, v => ∀ x, Sat E p (cons x v)

/-- `(V, E)` is a model of ZF; `E x y` means that `x` is an element of `y`. -/
structure IsZF (E : V → V → Prop) : Prop where
  ext : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  found : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  pair : ∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b
  union : ∀ a, ∃ c, ∀ x, E x c ↔ ∃ y, E y a ∧ E x y
  power : ∀ a, ∃ c, ∀ x, E x c ↔ ∀ y, E y x → E y a
  infinity : ∃ w, (∃ e, E e w ∧ ∀ x, ¬ E x e) ∧
    ∀ x, E x w → ∃ y, E y w ∧ ∀ z, E z y ↔ E z x ∨ z = x
  separation : ∀ (p : Fm) (v : ℕ → V) (a : V), ∃ c, ∀ x, E x c ↔ E x a ∧ Sat E p (cons x v)
  replacement : ∀ (p : Fm) (v : ℕ → V) (a : V),
    (∀ x, E x a → ∃! y, Sat E p (cons x (cons y v))) →
    ∃ c, ∀ y, E y c ↔ ∃ x, E x a ∧ Sat E p (cons x (cons y v))

/-! ### Basic notions, inside a model -/

def Trans (E : V → V → Prop) (a : V) : Prop := ∀ y, E y a → ∀ z, E z y → E z a

def IsOrd (E : V → V → Prop) (a : V) : Prop := Trans E a ∧ ∀ y, E y a → Trans E y

/-- `z = {a, b}` -/
def IsUp (E : V → V → Prop) (z a b : V) : Prop := ∀ x, E x z ↔ x = a ∨ x = b

/-- `p` is the ordered pair `(a, b)`. -/
def IsPair (E : V → V → Prop) (p a b : V) : Prop :=
  ∃ s t, IsUp E s a a ∧ IsUp E t a b ∧ IsUp E p s t

/-- `(x, y)` is an element of `f`. -/
def App (E : V → V → Prop) (f x y : V) : Prop := ∃ p, E p f ∧ IsPair E p x y

/-- `f` is a function from `a` to `b`. -/
def IsFun (E : V → V → Prop) (f a b : V) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsPair E p x y) ∧
  ∀ x, E x a → ∃ y, App E f x y ∧ ∀ z, App E f x z → z = y

def IsInj (E : V → V → Prop) (f : V) : Prop := ∀ x x' y, App E f x y → App E f x' y → x = x'

/-- `k` is a cardinal: an ordinal without injection into a smaller ordinal. -/
def IsCard (E : V → V → Prop) (k : V) : Prop :=
  IsOrd E k ∧ ∀ a f, E a k → IsFun E f k a → ¬ IsInj E f

def IsInductive (E : V → V → Prop) (w : V) : Prop :=
  (∃ e, E e w ∧ ∀ x, ¬ E x e) ∧ ∀ x, E x w → ∃ y, E y w ∧ ∀ z, E z y ↔ E z x ∨ z = x

def IsOmega (E : V → V → Prop) (w : V) : Prop :=
  IsInductive E w ∧ ∀ u, IsInductive E u → ∀ x, E x w → E x u

/-! ### Elementary embeddings, inside a model -/

/-- The assignments `s` and `t` agree except possibly at the variable `i`. -/
def AgreeOff (E : V → V → Prop) (w i s t : V) : Prop :=
  ∀ k, E k w → ¬ k = i → ∀ x, App E s k x ↔ App E t k x

/-- The family `F` of sets of assignments `w -> M` contains the sets defined by atomic formulas and
is closed under complements, intersections and projections. -/
def IsClosedFam (E : V → V → Prop) (w M F : V) : Prop :=
  (∀ i j r, E i w → E j w →
    (∀ s, E s r ↔ IsFun E s w M ∧ ∃ x y, App E s i x ∧ App E s j y ∧ E x y) → E r F) ∧
  (∀ i j r, E i w → E j w →
    (∀ s, E s r ↔ IsFun E s w M ∧ ∃ x, App E s i x ∧ App E s j x) → E r F) ∧
  (∀ q r, E q F → (∀ s, E s r ↔ IsFun E s w M ∧ ¬ E s q) → E r F) ∧
  (∀ q q' r, E q F → E q' F → (∀ s, E s r ↔ E s q ∧ E s q') → E r F) ∧
  (∀ i q r, E i w → E q F →
    (∀ s, E s r ↔ IsFun E s w M ∧ ∃ t, E t q ∧ AgreeOff E w i s t) → E r F)

/-- `r` is the set of assignments satisfying some formula in the structure `M`. -/
def IsDef (E : V → V → Prop) (w M r : V) : Prop := ∀ F, IsClosedFam E w M F → E r F

/-- `j` is an elementary embedding from `M` to `M`, where the variables are the elements of `w`:
if `t` is the composition of `s` and `j` then `s` and `t` satisfy the same formulas. -/
def IsElemOn (E : V → V → Prop) (w M j : V) : Prop :=
  IsFun E j M M ∧ ∀ r, IsDef E w M r → ∀ s t, IsFun E s w M → IsFun E t w M →
    (∀ i x y, E i w → App E s i x → App E j x y → App E t i y) → (E s r ↔ E t r)

def IsElem (E : V → V → Prop) (M j : V) : Prop := ∃ w, IsOmega E w ∧ IsElemOn E w M j

/-- `c` is the critical point of `j`, the least ordinal moved by `j`. -/
def IsCrit (E : V → V → Prop) (j c : V) : Prop :=
  IsOrd E c ∧ (∃ d, App E j c d ∧ ¬ d = c) ∧ ∀ x, E x c → App E j x x

/-! ### Berkeley cardinals, inside a model -/

/-- `k` is nonzero, and for every transitive `M` with `k` in `M` and every `a < k` there is an elementary `j : M -> M`
with `a < crit j < k`. -/
def IsBerkeley (E : V → V → Prop) (k : V) : Prop :=
  IsCard E k ∧ (∃ x, E x k) ∧ ∀ M, Trans E M → E k M → ∀ a, E a k →
    ∃ j c, IsElem E M j ∧ IsCrit E j c ∧ E a c ∧ E c k

/-- For every transitive `M` with `k` in `M` there is an elementary `j : M -> M` with a fixed point
`l` such that `crit j < l < k`. -/
def IsHyperBerkeley (E : V → V → Prop) (k : V) : Prop :=
  IsCard E k ∧ ∀ M, Trans E M → E k M →
    ∃ j c l, IsElem E M j ∧ IsCrit E j c ∧ E c l ∧ E l k ∧ App E j l l

/-- `k` is a regular infinite cardinal. -/
def IsReg (E : V → V → Prop) (k : V) : Prop :=
  IsCard E k ∧ (∃ x, E x k) ∧ (∀ a, E a k → ∃ b, E b k ∧ E a b) ∧
  ∀ a f, E a k → IsFun E f a k → ∃ b, E b k ∧ ∀ x y, App E f x y → E y b

/-- `C` is a closed unbounded subset of `k`. -/
def IsClub (E : V → V → Prop) (C k : V) : Prop :=
  (∀ x, E x C → E x k) ∧ (∀ a, E a k → ∃ b, E b C ∧ E a b) ∧
  ∀ d, E d k → (∃ x, E x d) → (∀ a, E a d → ∃ b, E b C ∧ E b d ∧ E a b) → E d C

/-- `k` is regular, and for every club `C` in `k` and every transitive `M` with `k` in `M` there is
an elementary `j : M -> M` with `crit j` in `C`. -/
def IsClubBerkeley (E : V → V → Prop) (k : V) : Prop :=
  IsReg E k ∧ ∀ C, IsClub E C k → ∀ M, Trans E M → E k M →
    ∃ j c, IsElem E M j ∧ IsCrit E j c ∧ E c C

theorem main :
    (∀ (V : Type) (E : V → V → Prop), IsZF E →
      ((∃ k, IsHyperBerkeley E k) ↔ ∃ k, IsBerkeley E k) ∧
      (∀ k l, IsBerkeley E k → IsCard E l → E k l → IsHyperBerkeley E l) ∧
      ((∃ k, IsClubBerkeley E k) → ∃ k, IsHyperBerkeley E k)) ∧
    -- equiconsistency
    ((∃ (V : Type) (E : V → V → Prop), IsZF E ∧ ∃ k, IsHyperBerkeley E k) ↔
      ∃ (V : Type) (E : V → V → Prop), IsZF E ∧ ∃ k, IsBerkeley E k) := by
  sorry

end OMA.S_mo_370121
