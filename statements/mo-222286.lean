import Mathlib

/-!
# Uniformly Sigma-1 functions over n-admissible sets do not raise hereditary cardinality

Source: https://mathoverflow.net/questions/222286
Credit: @Kay0k1

A function f from sets to sets is (E, n)-recursive if one Sigma-1 formula defines the graph of
the restriction of f to A inside every n-admissible set A. The post asks how these classes grow
with n and how messy they are. The theorem defines the classes from scratch and proves three
facts. The classes increase with n. All of them satisfy one common bound: if x is hereditarily of
size at most kappa, for an infinite cardinal kappa, then so is f(x). Hence, for every n, the power
set function is not (E, n)-recursive, and no (E, n)-recursive function sends a hereditarily
countable set to a set with uncountably many elements. The union function shows that the
definition is not empty: it is (E, n)-recursive for all n.
-/

namespace OMA.S_mo_222286

/-- Formulas of set theory with `n` free variables. Quantifiers bind the new variable `0`. The
constructor `bex i` is the quantifier bounded by the variable `i`. -/
inductive Fm : ℕ → Type
  | mem {n : ℕ} (i j : Fin n) : Fm n
  | eq {n : ℕ} (i j : Fin n) : Fm n
  | neg {n : ℕ} (φ : Fm n) : Fm n
  | and {n : ℕ} (φ ψ : Fm n) : Fm n
  | bex {n : ℕ} (i : Fin n) (φ : Fm (n + 1)) : Fm n
  | ex {n : ℕ} (φ : Fm (n + 1)) : Fm n

/-- Satisfaction in the structure `A` with the true membership relation. -/
def Sat (A : ZFSet.{0}) : {n : ℕ} → Fm n → (Fin n → ZFSet.{0}) → Prop
  | _, .mem i j, v => v i ∈ v j
  | _, .eq i j, v => v i = v j
  | _, .neg φ, v => ¬ Sat A φ v
  | _, .and φ ψ, v => Sat A φ v ∧ Sat A ψ v
  | _, .bex i φ, v => ∃ x ∈ A, x ∈ v i ∧ Sat A φ (Fin.cons x v)
  | _, .ex φ, v => ∃ x ∈ A, Sat A φ (Fin.cons x v)

/-- Formulas without unbounded quantifiers. -/
def Delta0 : {n : ℕ} → Fm n → Prop
  | _, .mem _ _ => True
  | _, .eq _ _ => True
  | _, .neg φ => Delta0 φ
  | _, .and φ ψ => Delta0 φ ∧ Delta0 ψ
  | _, .bex _ φ => Delta0 φ
  | _, .ex _ => False

/-- The Levy hierarchy: a Sigma-(k+1) formula is a block of existential quantifiers in front of
a bounded formula or of the negation of a Sigma-k formula. -/
inductive Sigma : ℕ → {n : ℕ} → Fm n → Prop
  | delta0 {k n : ℕ} {φ : Fm n} : Delta0 φ → Sigma k φ
  | neg {k n : ℕ} {φ : Fm n} : Sigma k φ → Sigma (k + 1) (.neg φ)
  | ex {k n : ℕ} {φ : Fm (n + 1)} : Sigma (k + 1) φ → Sigma (k + 1) (.ex φ)

/-- `A` is `n`-admissible: a nonempty transitive set closed under pairs and unions that satisfies
bounded separation and Sigma-n collection, with parameters. -/
structure Admissible (n : ℕ) (A : ZFSet.{0}) : Prop where
  nonempty : ∃ x, x ∈ A
  trans : A.IsTransitive
  pair : ∀ x ∈ A, ∀ y ∈ A, ({x, y} : ZFSet.{0}) ∈ A
  union : ∀ x ∈ A, (ZFSet.sUnion x) ∈ A
  sep : ∀ (m : ℕ) (φ : Fm (m + 1)), Delta0 φ → ∀ v : Fin m → ZFSet.{0}, (∀ i, v i ∈ A) →
    ∀ a ∈ A, ∃ b ∈ A, ∀ x, x ∈ b ↔ x ∈ a ∧ Sat A φ (Fin.cons x v)
  coll : ∀ (m : ℕ) (φ : Fm (m + 2)), Sigma n φ → ∀ v : Fin m → ZFSet.{0}, (∀ i, v i ∈ A) →
    ∀ a ∈ A, (∀ x ∈ a, ∃ y ∈ A, Sat A φ (Fin.cons y (Fin.cons x v))) →
      ∃ b ∈ A, ∀ x ∈ a, ∃ y ∈ b, Sat A φ (Fin.cons y (Fin.cons x v))

/-- `f` is `(E, n)`-recursive: uniformly Sigma-1 over the `n`-admissible sets. -/
def ERec (n : ℕ) (f : ZFSet.{0} → ZFSet.{0}) : Prop :=
  ∃ φ : Fm 2, Sigma 1 φ ∧ ∀ A, Admissible n A → ∀ x ∈ A,
    f x ∈ A ∧ ∀ y ∈ A, Sat A φ ![x, y] ↔ y = f x

/-- `x` and all sets in its transitive closure have at most `κ` elements. -/
def HerCard (κ : Cardinal.{0}) (x : ZFSet.{0}) : Prop :=
  ZFSet.Hereditarily (fun y => y.card ≤ κ) x

theorem main :
    (∀ m n f, m ≤ n → ERec m f → ERec n f) ∧
    (∀ n f, ERec n f → ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ →
      ∀ x, HerCard κ x → HerCard κ (f x)) ∧
    (∀ n, ¬ ERec n ZFSet.powerset) ∧
    (∀ n f, ERec n f → ∀ x, HerCard Cardinal.aleph0 x → (f x).card ≤ Cardinal.aleph0) ∧
    (∀ n, ERec n ZFSet.sUnion) := by
  sorry

end OMA.S_mo_222286
