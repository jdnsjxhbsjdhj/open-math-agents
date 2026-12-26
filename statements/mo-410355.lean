import Mathlib

/-!
# Models with an amenable truth predicate and the restricted inner model hypothesis

Source: https://mathoverflow.net/questions/410355
Credit: @Kay0k1

For a class K of countable transitive models (ctms), M in K satisfies the K-IMH if each sentence true in some A in K
compatible with M is true in an inner model of M belonging to K.  The post asks about K = KT, the ctms whose elementary
diagram may be used in the separation and replacement schemes.

main proves:
1. if M is in KT, then each x in M belongs to a transitive set N in M which is an elementary submodel of M, and
   N is itself a ctm.  This is the precise reason why the weird reals of Beller and David cannot occur in KT;
2. assume the theorem of Beller and David, in the form BD below.  Then a model of the IMH for all ctms contains a real
   lying in no transitive model of ZFC which belongs to it, and it is not in KT.  So the IMH for all
   ctms and the KT-IMH have no model in common, and the sentence used for all ctms is false in each member of KT;
3. a criterion for a negative answer to the first question: if some sentence q holds in a KT outer model of each
   member of KT, and each model of q in KT has a real which lies in no smaller transitive set belonging to KT, then
   each model of the KT-IMH has a real which lies in none of its elements which are transitive and in KT.  Whether
   such a sentence q exists is not known to us.

Conventions.  Formulas are a data type with de Bruijn indices, sentences have no free variables.  ZFC is stated for
transitive classes, with the collection scheme, which is equivalent to replacement over the other axioms.  The elementary
diagram is a binary predicate Truth of a formula code and a tuple code.  BD is a cited hypothesis, not proved here.
Scope: whether models of the KT-IMH exist, may have inaccessible cardinals, or real parameters, is not decided.
-/

namespace OMA.S_mo_410355

open ZFSet

universe u

/-- Formulas with n free variables in the language of membership with extra binary predicates indexed by r. -/
inductive Fm (r : Type) : ℕ → Type
  | mem {n : ℕ} (i j : Fin n) : Fm r n
  | eq {n : ℕ} (i j : Fin n) : Fm r n
  | ext {n : ℕ} (a : r) (i j : Fin n) : Fm r n
  | neg {n : ℕ} (p : Fm r n) : Fm r n
  | and {n : ℕ} (p q : Fm r n) : Fm r n
  | all {n : ℕ} (p : Fm r (n + 1)) : Fm r n

/-- Satisfaction in the class M with extra predicates T.  The variable 0 is bound by all. -/
def Sat {r : Type} (M : Set ZFSet.{u}) (T : r → ZFSet.{u} → ZFSet.{u} → Prop) :
    {n : ℕ} → (Fin n → ZFSet.{u}) → Fm r n → Prop
  | _, v, .mem i j => v i ∈ v j
  | _, v, .eq i j => v i = v j
  | _, v, .ext a i j => T a (v i) (v j)
  | _, v, .neg p => ¬ Sat M T v p
  | _, v, .and p q => Sat M T v p ∧ Sat M T v q
  | _, v, .all p => ∀ x ∈ M, Sat M T (Matrix.vecCons x v) p

/-- The transitive class M satisfies ZFC, with separation and collection for formulas using the predicates T. -/
structure ZFC {r : Type} (M : Set ZFSet.{u}) (T : r → ZFSet.{u} → ZFSet.{u} → Prop) : Prop where
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{u}) ∈ M
  union : ∀ x ∈ M, ⋃₀ x ∈ M
  power : ∀ x ∈ M, ∃ p ∈ M, ∀ y ∈ M, y ∈ p ↔ y ⊆ x
  infinity : Ordinal.omega0.toZFSet ∈ M
  choice : ∀ x ∈ M, (∀ y ∈ x, ∃ z, z ∈ y) → (∀ y ∈ x, ∀ w ∈ x, ∀ z, z ∈ y → z ∈ w → y = w) →
    ∃ c ∈ M, ∀ y ∈ x, ∃ z ∈ y, z ∈ c ∧ ∀ w ∈ y, w ∈ c → w = z
  separation : ∀ (n : ℕ) (p : Fm r (n + 1)) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ M) → ∀ a ∈ M,
    ∃ b ∈ M, ∀ y, y ∈ b ↔ y ∈ a ∧ Sat M T (Matrix.vecCons y v) p
  collection : ∀ (n : ℕ) (p : Fm r (n + 2)) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ M) → ∀ a ∈ M,
    (∀ x ∈ a, ∃ y ∈ M, Sat M T (Matrix.vecCons y (Matrix.vecCons x v)) p) →
      ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, Sat M T (Matrix.vecCons y (Matrix.vecCons x v)) p

/-- No extra predicates. -/
def none : Empty → ZFSet.{u} → ZFSet.{u} → Prop := fun a => a.elim

/-- M is closed under elements. -/
def Trans (M : Set ZFSet.{u}) : Prop := ∀ x ∈ M, ∀ y ∈ x, y ∈ M

/-- M is a countable transitive model of ZFC. -/
def CTM (M : Set ZFSet.{u}) : Prop := M.Countable ∧ Trans M ∧ ZFC M none

/-- A code for formulas. -/
def gn : {n : ℕ} → Fm Empty n → ℕ
  | _, .mem i j => 5 * Nat.pair i j
  | _, .eq i j => 5 * Nat.pair i j + 1
  | _, .ext a _ _ => a.elim
  | _, .neg p => 5 * gn p + 2
  | _, .and p q => 5 * Nat.pair (gn p) (gn q) + 3
  | _, .all p => 5 * gn p + 4

/-- A code for tuples. -/
noncomputable def tup : {n : ℕ} → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | _ + 1, v => pair (v 0) (tup (Matrix.vecTail v))

/-- The natural number k as a set. -/
noncomputable def num (k : ℕ) : ZFSet.{u} := ((k : Ordinal.{u})).toZFSet

/-- The elementary diagram of M: c codes a formula with n free variables, which is true of the tuple coded by x. -/
def Truth (M : Set ZFSet.{u}) (c x : ZFSet.{u}) : Prop :=
  ∃ (n : ℕ) (p : Fm Empty n) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ M) ∧ c = num (Nat.pair n (gn p)) ∧
    x = tup v ∧ Sat M none v p

/-- The class T of the post: ctms which satisfy separation and collection with their elementary diagram. -/
def KT (M : Set ZFSet.{u}) : Prop := CTM M ∧ ZFC (r := Unit) M fun _ => Truth M

/-- B is an inner model of A. -/
def Inner (B A : Set ZFSet.{u}) : Prop := B ⊆ A ∧ ∀ o : Ordinal.{u}, o.toZFSet ∈ A → o.toZFSet ∈ B

/-- The K-IMH for M. -/
def IMH (K : Set ZFSet.{u} → Prop) (M : Set ZFSet.{u}) : Prop :=
  K M ∧ ∀ (q : Fm Empty 0) (A : Set ZFSet.{u}), K A → Sat A none ![] q →
    (∃ C, CTM C ∧ Inner A C ∧ Inner M C) → ∃ B, K B ∧ Inner B M ∧ Sat B none ![] q

/-- The set x as a class. -/
def cl (x : ZFSet.{u}) : Set ZFSet.{u} := {y | y ∈ x}

/-- r is a real of A which lies in no transitive set N of smaller height than A such that N is in K. -/
def Weird (K : Set ZFSet.{u} → Prop) (A : Set ZFSet.{u}) (r : ZFSet.{u}) : Prop :=
  r ∈ A ∧ r ⊆ Ordinal.omega0.toZFSet ∧
    ∀ N : ZFSet.{u}, r ∈ N → K (cl N) → ∀ o : Ordinal.{u}, o.toZFSet ∈ A → o.toZFSet ∈ N

/-- The sentence q produces weird reals in K, by outer models: for K the class of all ctms, a sentence saying that
some real r has no level L_a[r] satisfying ZFC is of this kind, by the theorem of Beller and David. -/
def BDFor (K : Set ZFSet.{u} → Prop) (q : Fm Empty 0) : Prop :=
  (∀ M, K M → ∃ A, K A ∧ Inner M A ∧ Sat A none ![] q) ∧
    ∀ A, K A → Sat A none ![] q → ∃ r, Weird K A r

theorem main :     (∀ M : Set ZFSet.{u}, KT M →
      (∀ x ∈ M, ∃ N ∈ M, x ∈ N ∧ CTM (cl N) ∧
        ∀ (n : ℕ) (p : Fm Empty n) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ N) →
          (Sat (cl N) none v p ↔ Sat M none v p)) ∧
      ¬ ∃ r, Weird CTM M r) ∧
    (∀ q : Fm Empty 0, BDFor.{u} CTM q →
      (∀ A : Set ZFSet.{u}, KT A → ¬ Sat A none ![] q) ∧
      ∀ M : Set ZFSet.{u}, IMH CTM M →
        (∃ r ∈ M, r ⊆ Ordinal.omega0.toZFSet ∧ ∀ N ∈ M, r ∈ N → ¬ CTM (cl N)) ∧ ¬ KT M ∧ ¬ IMH KT M) ∧
    (∀ q : Fm Empty 0, BDFor.{u} KT q → ∀ M : Set ZFSet.{u}, IMH KT M →
      ∃ r ∈ M, r ⊆ Ordinal.omega0.toZFSet ∧ ∀ N ∈ M, r ∈ N → ¬ KT (cl N)) := by
  sorry

end OMA.S_mo_410355
