import Mathlib

/-!
# Forcing with a closed poset neither creates nor destroys Mahlo cardinals

Source: https://mathoverflow.net/questions/506018
Credit: @Kay0k1

The post collapses kappa^+ by P = Coll(kappa, kappa^+) and asks (Question 2) whether, under V = L, P forces
that kappa is Mahlo if and only if kappa is Mahlo.  The answer is yes, in ZFC and without V = L, and it holds
for every forcing P which has lower bounds for descending sequences of length below kappa.  In particular
it holds for Coll(kappa, lam) for every lam, the posets used in Question 3.

main proves, for kappa regular and uncountable:
1. for a nonempty P closed under descending sequences of length < kappa and any ground model set S of ordinals,
   S is stationary in kappa if and only if P forces that S is stationary in kappa;
2. for such P, kappa is Mahlo if and only if P forces that kappa is Mahlo;
3. for every lam, Coll(kappa, lam) is such a poset, so kappa is Mahlo if and only if Coll(kappa, lam) forces
   it, and for lam >= kappa the generic function is a map from kappa onto lam.

Conventions.  Mahlo means strongly inaccessible with stationarily many regular cardinals below.  Forcing is
written out by names: a name for a set of ordinals is a persistent relation between conditions and ordinals,
smaller conditions are stronger, and forced statements are unfolded in the usual way by density.
Scope: Questions 1, 3 and 4 on consistency strength are not decided here.
-/

namespace OMA.S_mo_506018

open Cardinal Order

universe u v

/-- C is closed and unbounded in the ordinal o. -/
def Club (C : Set Ordinal.{u}) (o : Ordinal.{u}) : Prop :=
  (∀ a < o, ∃ b ∈ C, a < b ∧ b < o) ∧
    ∀ d < o, d ≠ 0 → (∀ a < d, ∃ b ∈ C, a < b ∧ b < d) → d ∈ C

/-- S is stationary in the ordinal o. -/
def Stat (S : Set Ordinal.{u}) (o : Ordinal.{u}) : Prop :=
  ∀ C, Club C o → ∃ d ∈ S, d < o ∧ d ∈ C

/-- The cardinal k is strongly inaccessible and the regular cardinals below k are stationary in k. -/
def Mahlo (k : Cardinal.{u}) : Prop :=
  k.IsInaccessible ∧ Stat {a | ∃ m : Cardinal.{u}, m.IsRegular ∧ m.ord = a} k.ord

/-- Every descending sequence in P of length less than k has a lower bound. -/
def ClosedBelow (k : Cardinal.{u}) (P : Type v) [Preorder P] : Prop :=
  ∀ d < k.ord, ∀ f : Ordinal.{u} → P, (∀ a b, a < b → b < d → f b ≤ f a) → ∃ q, ∀ a < d, q ≤ f a

/-- A name for a set of ordinals: rel p a reads that p puts a into the set. -/
structure SetName (P : Type v) [Preorder P] where
  rel : P → Ordinal.{u} → Prop
  mono : ∀ p q a, q ≤ p → rel p a → rel q a

/-- A name for a binary relation on ordinals. -/
structure RelName (P : Type v) [Preorder P] where
  rel : P → Ordinal.{u} → Ordinal.{u} → Prop
  mono : ∀ p q a b, q ≤ p → rel p a b → rel q a b

variable {P : Type v} [Preorder P]

/-- p forces that C is closed and unbounded in o. -/
def ForcesClub (p : P) (C : SetName.{u} P) (o : Ordinal.{u}) : Prop :=
  (∀ a < o, ∀ q ≤ p, ∃ r ≤ q, ∃ b, C.rel r b ∧ a < b ∧ b < o) ∧
    ∀ d < o, d ≠ 0 → ∀ q ≤ p, (∀ a < d, ∀ r ≤ q, ∃ s ≤ r, ∃ b, C.rel s b ∧ a < b ∧ b < d) →
      ∀ r ≤ q, ∃ s ≤ r, C.rel s d

/-- p forces that the ground model set S is stationary in o. -/
def ForcesStat (p : P) (S : Set Ordinal.{u}) (o : Ordinal.{u}) : Prop :=
  ∀ q ≤ p, ∀ C : SetName.{u} P, ForcesClub q C o → ∃ r ≤ q, ∃ d ∈ S, d < o ∧ C.rel r d

/-- p forces that F is a function from c to d. -/
def ForcesFun (p : P) (F : RelName.{u} P) (c d : Ordinal.{u}) : Prop :=
  (∀ q ≤ p, ∀ i y z, F.rel q i y → F.rel q i z → y = z) ∧
    ∀ i < c, ∀ q ≤ p, ∃ r ≤ q, ∃ y < d, F.rel r i y

/-- p forces that d is an infinite regular cardinal: every function from a smaller ordinal to d
is bounded. -/
def ForcesReg (p : P) (d : Ordinal.{u}) : Prop :=
  Ordinal.omega0 ≤ d ∧ ∀ c < d, ∀ q ≤ p, ∀ F : RelName.{u} P, ForcesFun q F c d →
    ∃ r ≤ q, ∃ b < d, ∀ i < c, ∀ s ≤ r, ∀ y, F.rel s i y → y < b

/-- p forces that o is a strong limit: a sequence of length o of subsets of a smaller ordinal c
has a repetition. -/
def ForcesStrongLimit (p : P) (o : Ordinal.{u}) : Prop :=
  ∀ c < o, ∀ X : RelName.{u} P, ∀ q ≤ p, ∃ r ≤ q, ∃ i j, i < j ∧ j < o ∧
    ∀ a < c, ∀ s ≤ r, (X.rel s i a → ∃ t ≤ s, X.rel t j a) ∧ (X.rel s j a → ∃ t ≤ s, X.rel t i a)

/-- p forces that the ordinal o is a Mahlo cardinal. -/
def ForcesMahlo (p : P) (o : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < o ∧ ForcesReg p o ∧ ForcesStrongLimit p o ∧
    ∀ q ≤ p, ∀ C : SetName.{u} P, ForcesClub q C o → ∃ r ≤ q, ∃ d < o, C.rel r d ∧ ForcesReg r d

/-- Coll(k, l): partial functions from k to l with domain of size less than k. -/
structure Coll (k l : Cardinal.{u}) where
  fn : k.ord.ToType → Option l.ord.ToType
  small : #{i // fn i ≠ none} < k

instance (k l : Cardinal.{u}) : Preorder (Coll k l) where
  le q p := ∀ i y, p.fn i = some y → q.fn i = some y
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 i y h := h1 i y (h2 i y h)

theorem main : ∀ k : Cardinal.{u}, k.IsRegular → ℵ₀ < k →
    -- 1, 2: posets with lower bounds for descending sequences of length below k
    (∀ (P : Type v) [Preorder P] [Nonempty P], ClosedBelow k P →
      (∀ S : Set Ordinal.{u}, Stat S k.ord ↔ ∀ p : P, ForcesStat p S k.ord) ∧
      (Mahlo k ↔ ∀ p : P, ForcesMahlo p k.ord)) ∧
    -- 3: the collapse Coll(k, l)
    (∀ l : Cardinal.{u}, ClosedBelow k (Coll k l) ∧
      (Mahlo k ↔ ∀ p : Coll k l, ForcesMahlo p k.ord) ∧
      (k ≤ l → (∀ (i : k.ord.ToType) (p : Coll k l), ∃ q ≤ p, ∃ y, q.fn i = some y) ∧
        ∀ (y : l.ord.ToType) (p : Coll k l), ∃ q ≤ p, ∃ i, q.fn i = some y)) := by
  sorry

end OMA.S_mo_506018
