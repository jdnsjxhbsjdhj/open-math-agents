import Mathlib

/-!
# Weakly compact cardinals are downward absolute to inner models such as L

Source: https://mathoverflow.net/questions/487284
Credit: @Kay0k1

The post asks for a uniform reason why the common large cardinals below 0-sharp are downward absolute to L.  main isolates
one such reason and proves the case of weakly compact cardinals.

Let k be an inaccessible cardinal.  Its weak compactness is used in the form of the extension property of Keisler: for each
subset R of V_k the structure (V_k, membership, R) has an elementary extension (X, membership, S), where X is transitive
and has k as a member.  Let M be a transitive class.
1. For every M, the cardinal k is regular and a strong limit in M.
2. Suppose that M is locally Sigma_1 at k: membership in M is given by the existence of a witness w for a formula with
   bounded quantifiers and a parameter in V_k, and members of M in V_k have a witness in V_k.  Then M contains
   each subset A of k all of whose initial segments are in M.
3. Under the same assumption the branch property goes down to M: each tree in M which consists of subsets of ordinals below k
   and has members on all levels below k has a cofinal branch in M.  This holds for the universe itself too.

For inaccessible k the branch property is equivalent to weak compactness.  The class L satisfies the assumption: a witness for x
in L is an initial segment of the constructible hierarchy, and it can be found in V_k for x in V_k.  So by 1 and 3 weakly
compact cardinals are weakly compact in L.

The uniform reason.  A large cardinal property gives a solution (here a branch) for a problem given in M, and the initial segments of
the solution are in M because they are coded in the problem.  By 2 the solution itself is in M.  Only the simple definition of M is
used, and not the choice of L: M may be L[a] for a in V_k.

Conventions.  Sat M R p v is satisfaction in (M, membership, R); the constructor ball is the bounded quantifier, and D0 p says that
p has only bounded quantifiers and does not mention R.  The set V_k consists of the sets of rank below k.
Scope: the facts about L in the third paragraph and the equivalences for weak compactness are classical and not formalized.  Other large
cardinals, such as ineffable or Erdos cardinals, and the counterexamples mentioned in the post are not treated.
-/

namespace OMA.S_mo_487284

open Cardinal

/-- Formulas with membership and one unary predicate, in de Bruijn style; ball j binds the variable 0, which ranges over the
members of the variable j. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | pred (i : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm
  | ball (j : ℕ) (p : Fm) : Fm

/-- The assignment v shifted by one, with the value x for the variable 0. -/
def cons (x : ZFSet.{0}) (v : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => x
  | n + 1 => v n

/-- Satisfaction in the structure (M, membership, R). -/
def Sat (M R : Set ZFSet.{0}) : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .pred i, v => v i ∈ R
  | .neg p, v => ¬ Sat M R p v
  | .and p q, v => Sat M R p v ∧ Sat M R q v
  | .all p, v => ∀ x ∈ M, Sat M R p (cons x v)
  | .ball j p, v => ∀ x ∈ M, x ∈ v j → Sat M R p (cons x v)

/-- All quantifiers of the formula are bounded, and it does not contain the predicate. -/
def D0 : Fm → Prop
  | .mem _ _ => True
  | .eq _ _ => True
  | .pred _ => False
  | .neg p => D0 p
  | .and p q => D0 p ∧ D0 q
  | .all _ => False
  | .ball _ p => D0 p

/-- The class M is transitive. -/
def Trans (M : Set ZFSet.{0}) : Prop := ∀ x ∈ M, ∀ y ∈ x, y ∈ M

/-- The sets of rank below k. -/
def Vk (k : Ordinal.{0}) : Set ZFSet.{0} := {x | x.rank < k}

/-- The extension property of Keisler. -/
def Extension (k : Ordinal.{0}) : Prop :=
  ∀ R ⊆ Vk k, ∃ X S : Set ZFSet.{0}, Trans X ∧ Vk k ⊆ X ∧ k.toZFSet ∈ X ∧
    ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ Vk k) → (Sat (Vk k) R p v ↔ Sat X S p v)

/-- M is Sigma_1 with a parameter q in V_k, and members of M in V_k have a witness in V_k. -/
def LocallySigma1 (M : Set ZFSet.{0}) (k : Ordinal.{0}) : Prop :=
  ∃ p : Fm, D0 p ∧ ∃ q ∈ Vk k,
    (∀ x w, Sat Set.univ ∅ p (cons w (cons x fun _ => q)) → x ∈ M) ∧
    ∀ x ∈ M, x ∈ Vk k → ∃ w ∈ Vk k, Sat Set.univ ∅ p (cons w (cons x fun _ => q))

/-- k is regular in M: each function in M from a smaller ordinal to k is bounded. -/
def RegularIn (M : Set ZFSet.{0}) (k : Ordinal.{0}) : Prop :=
  ∀ n < k, ∀ F : Ordinal.{0} → Ordinal.{0},
    (∃ w ∈ M, ∀ z, z ∈ w ↔ ∃ x < n, z = ZFSet.pair x.toZFSet (F x).toZFSet) → (∀ x < n, F x < k) →
    ∃ b < k, ∀ x < n, F x < b

/-- k is a strong limit in M: no function in M maps the subsets of a smaller ordinal in M onto k. -/
def StrongLimitIn (M : Set ZFSet.{0}) (k : Ordinal.{0}) : Prop :=
  ∀ n < k, ¬ ∃ f ∈ M, (∀ x y z, ZFSet.pair x y ∈ f → ZFSet.pair x z ∈ f → y = z) ∧
    ∀ b < k, ∃ x ∈ M, x ⊆ n.toZFSet ∧ ZFSet.pair x b.toZFSet ∈ f

/-- T is a tree of height at least k: a pair (a, x) in T with x included in a is a node on the level a, restrictions of nodes
are nodes, and each level below k has a node. -/
def Tree (k : Ordinal.{0}) (T : ZFSet.{0}) : Prop :=
  (∀ a < k, ∃ x, x ⊆ a.toZFSet ∧ ZFSet.pair a.toZFSet x ∈ T) ∧
  ∀ a < k, ∀ b < a, ∀ x, x ⊆ a.toZFSet → ZFSet.pair a.toZFSet x ∈ T → ZFSet.pair b.toZFSet (x ∩ b.toZFSet) ∈ T

/-- The branch property of k in M. -/
def BranchIn (M : Set ZFSet.{0}) (k : Ordinal.{0}) : Prop :=
  ∀ T ∈ M, Tree k T → ∃ B ∈ M, B ⊆ k.toZFSet ∧ ∀ a < k, ZFSet.pair a.toZFSet (B ∩ a.toZFSet) ∈ T

theorem main :
    ∀ c : Cardinal.{0}, ℵ₀ < c → c.IsRegular → (∀ x < c, 2 ^ x < c) →
      (∀ M, Trans M → RegularIn M c.ord ∧ StrongLimitIn M c.ord) ∧
      (Extension c.ord →
        BranchIn Set.univ c.ord ∧
        ∀ M, Trans M → LocallySigma1 M c.ord →
          (∀ A, A ⊆ c.ord.toZFSet → (∀ a < c.ord, A ∩ a.toZFSet ∈ M) → A ∈ M) ∧ BranchIn M c.ord) := by
  sorry

end OMA.S_mo_487284
