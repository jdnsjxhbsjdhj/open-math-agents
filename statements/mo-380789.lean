import Mathlib

/-!
# Lifting embeddings through collapse iterations: Silver's criterion, products and master conditions

Source: https://mathoverflow.net/questions/380789
Credit: @Kay0k1

The post asks which very large cardinals, for instance n-huge cardinals and the wholeness axiom WA_0, are
preserved by Woodin's iteration of collapses which forces choice.  To show this one lifts an elementary
embedding j to the generic extension.  This file isolates the general facts that decide whether j lifts.

1. Silver's criterion.  Let j map conditions of P to conditions of Q, and names to names, and preserve the
   forcing relations.  Then the map val(t) -> val(j t) is a well defined elementary embedding from the
   extension by G to the extension by H as soon as j maps G into H.  If the languages have a predicate for
   the generic filter, this is also necessary.
2. The obstacle for n-huge cardinals with n >= 2, and for WA_0.  With the critical sequence k0 < k1 < k2,
   j maps the part P of the forcing between k0 and k1 to the part Q between k1 and k2, and both are used in
   the extension.  If the two parts are combined as a product, then it is dense to have (a, b) with b
   incompatible with j(a), so no generic filter satisfies the criterion for the given j.
3. For an iteration this is different.  Let Q consist of partial functions from I to X with small domain.
   If the union of the domains of all j(p), p in P, is small, then there is a P-name m for an element of
   Q, the union of the j(p) for p in the generic filter, such that each filter K of the iteration that
   contains some (p0, m) contains (p, j(p)) for each p in its first projection.  So below the master
   condition (p0, m) the criterion holds for these two parts.

Scope: part 3 treats two consecutive parts, conditions j(p) in the ground model, and an abstract notion of
small set, in place of Easton supports.  That Woodin's iteration has these properties for a given
large cardinal is not formalized, so no preservation theorem is claimed.
-/

namespace OMA.S_mo_380789

open FirstOrder

universe u

/-- The structure M is the extension by G: each element is the value of a name, and a formula is true for
the values of names iff some condition in G forces it.  F p f t means that p forces f(t). -/
def IsExt (L : FirstOrder.Language.{0, 0}) {P N M : Type u} [L.Structure M]
    (F : P → ∀ n : ℕ, L.Formula (Fin n) → (Fin n → N) → Prop) (G : Set P) (val : N → M) : Prop :=
  Function.Surjective val ∧
    ∀ (n : ℕ) (f : L.Formula (Fin n)) (t : Fin n → N), f.Realize (val ∘ t) ↔ ∃ p ∈ G, F p n f t

/-- Incompatible conditions. -/
def Incomp {P : Type u} [PartialOrder P] (a b : P) : Prop := ¬ ∃ c, c ≤ a ∧ c ≤ b

/-- Filters. -/
def IsFilt {P : Type u} [PartialOrder P] (K : Set P) : Prop :=
  (∀ a ∈ K, ∀ b, a ≤ b → b ∈ K) ∧ ∀ a ∈ K, ∀ b ∈ K, ∃ c ∈ K, c ≤ a ∧ c ≤ b

/-- A P-name for a partial function from I to X with small domain: (p, i, x) in rel means that p forces
the value at i to be x.  The domain is covered by a small set of the ground model. -/
structure PName (P I X : Type u) [PartialOrder P] (Small : Set I → Prop) where
  rel : Set (P × I × X)
  mono : ∀ p q i x, (p, i, x) ∈ rel → q ≤ p → (q, i, x) ∈ rel
  coherent : ∀ p i x y, (p, i, x) ∈ rel → (p, i, y) ∈ rel → x = y
  small : ∃ A, Small A ∧ ∀ p i x, (p, i, x) ∈ rel → i ∈ A

/-- The order of the iteration of P and the poset of small partial functions: (r, s) is below (p, q) if r
is below p and r forces s to extend q. -/
def ItLe {P I X : Type u} [PartialOrder P] {Small : Set I → Prop} (a b : P × PName P I X Small) : Prop :=
  a.1 ≤ b.1 ∧ ∀ r ≤ a.1, ∀ i x, (r, i, x) ∈ b.2.rel → ∃ r' ≤ r, (r', i, x) ∈ a.2.rel

/-- Filters of the iteration. -/
def IsItFilt {P I X : Type u} [PartialOrder P] {Small : Set I → Prop} (K : Set (P × PName P I X Small)) :
    Prop :=
  (∀ a ∈ K, ∀ b, ItLe a b → b ∈ K) ∧ ∀ a ∈ K, ∀ b ∈ K, ∃ c ∈ K, ItLe c a ∧ ItLe c b

/-- q is the canonical name for the partial function g of the ground model. -/
def IsCheck {P I X : Type u} [PartialOrder P] {Small : Set I → Prop} (q : PName P I X Small)
    (g : I → Option X) : Prop :=
  ∀ p i x, (p, i, x) ∈ q.rel ↔ g i = some x

theorem main :
    -- (1) Silver's criterion
    (∀ (L : FirstOrder.Language.{0, 0}) (P Q N N' M M' : Type u) [L.Structure M] [L.Structure M']
      (F : P → ∀ n : ℕ, L.Formula (Fin n) → (Fin n → N) → Prop)
      (F' : Q → ∀ n : ℕ, L.Formula (Fin n) → (Fin n → N') → Prop)
      (G : Set P) (H : Set Q) (val : N → M) (val' : N' → M') (j : P → Q) (jN : N → N'),
      IsExt L F G val → IsExt L F' H val' → (∀ p n f t, F p n f t → F' (j p) n f (jN ∘ t)) →
      ((∀ p ∈ G, j p ∈ H) → ∃! e : M ↪ₑ[L] M', ∀ t, e (val t) = val' (jN t)) ∧
      ∀ (g : L.Formula (Fin 1)) (c : P → N) (c' : Q → N'), (∀ p, jN (c p) = c' (j p)) →
        (∀ p, g.Realize (fun _ => val (c p)) ↔ p ∈ G) → (∀ q, g.Realize (fun _ => val' (c' q)) ↔ q ∈ H) →
        ((∀ p ∈ G, j p ∈ H) ↔ ∃ e : M ↪ₑ[L] M', ∀ t, e (val t) = val' (jN t))) ∧
    -- (2) products never satisfy the criterion
    (∀ (P Q : Type u) [PartialOrder P] [PartialOrder Q] (j : P → Q),
      (∀ p : P, ∃ a b, a ≤ p ∧ b ≤ p ∧ Incomp a b) → (∀ a b : Q, ¬ a ≤ b → ∃ c ≤ a, Incomp c b) →
      (∀ a b, Incomp a b → Incomp (j a) (j b)) →
      (∀ d : P × Q, ∃ d' ≤ d, Incomp d'.2 (j d'.1)) ∧
      ∀ K : Set (P × Q), IsFilt K → (∃ d ∈ K, Incomp d.2 (j d.1)) →
        ∃ p, (∃ q, (p, q) ∈ K) ∧ ¬ ∃ r, (r, j p) ∈ K) ∧
    -- (3) master conditions for iterations
    ∀ (P I X : Type u) [PartialOrder P] (Small : Set I → Prop) (j : P → I → Option X),
      (∀ p q, p ≤ q → ∀ i x, j q i = some x → j p i = some x) →
      (∀ A B, A ⊆ B → Small B → Small A) → Small {i | ∃ p x, j p i = some x} →
      (∀ p, ∃ q : PName P I X Small, IsCheck q (j p)) ∧
      ∃ m : PName P I X Small, ∀ K : Set (P × PName P I X Small), IsItFilt K → (∃ p0, (p0, m) ∈ K) →
        ∀ p, (∃ q, (p, q) ∈ K) → ∀ q, IsCheck q (j p) → (p, q) ∈ K := by
  sorry

end OMA.S_mo_380789
