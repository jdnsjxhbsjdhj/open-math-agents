import Mathlib

/-!
# How a Cohen real destroys uniformization in Laver's axiom

Source: https://mathoverflow.net/questions/76461
Credit: @Kay0k1

Laver's axiom (L) says that some `j : V_{λ+1} ≺ V_{λ+1}` extends to a non-trivial elementary embedding of
`HOD(ord^λ)`, where `HOD(ord^λ) ⊨ ZF + DC_λ + Unif(V_{λ+1})`.  The post asks why small forcing which adds a
real destroys (L), and what kind of damage a `HOD`-like model takes.

The theorem gives the combinatorial core of an argument for one Cohen real.  The damage is that
uniformization in the extension gives too much choice in the ground model.

Let `g ⊆ ω` be the generic real and `z` a sequence in `(λ^ω) ∩ V`.  Two such `z, w` that agree on `g` differ
only at finitely many places.  In `V[g]` let `R` be the relation of `z|g` and `w`, where `w ∈ (λ^ω) ∩ V` and
`w|g = z|g`.  Suppose that `f` uniformizes `R`.  If `f` is in `HOD(ord^λ)` of the extension, then `f` has a name
which is definable from an element of `ord^λ` in `V`.
* `Cond` is Cohen forcing: a condition decides that finitely many `n` are in `g`, or not in `g`.
* `Agree p z w` says that `p ⊩ z|g = w|g`.
* `IsName Dec` lists what is used about `Dec p z w`, which stands for `p ⊩ f(z|g) = w`: it is monotone and
  single valued, it depends only on `z|g`, it respects `R`, and for each `z` it is decided densely.
* `Tail z w`: `z n = w n` for all but finitely many `n`.

(1) `Sel Dec lt` is defined explicitly from `Dec` and a well order `lt` of the finite data `Key`.  It chooses
    one element from each class of `Tail`.  So it is in `HOD(ord^λ)` of `V`, since `Dec` is, and
    no choice is used in its definition.
(2) (Erdős-Hajnal) From each choice `S` of representatives, the explicit function `jonsson S` is
    `ω`-Jonsson on some `A ⊆ λ` of size `λ`: it maps `Y^ω` onto a set containing `A` for each `Y ⊆ A` of size `λ`.
(3) (Kunen) There is no elementary embedding above a model that contains such a function.  In detail: if
    `j` is injective on `λ`, `j(F) = F'`, so that `F'(j ∘ z) = j(F(z))`, and `F'` is `ω`-Jonsson on `λ`, then `j`
    is onto.  But the critical point of `j` is not in the range of `j`.

So a Cohen real makes `Unif(V_{λ+1})` and the embedding incompatible.

Caveats: the metamathematical steps are not formalized and only sketched here: the forcing theorem, that
the name and `Dec` are in `HOD(ord^λ)` of `V`, that `V` is definable in the extension, and that the embedding
of the extension restricts to the ground model.  Parts (2) and (3) are proved in Lean with the axiom of
choice; in `HOD(ord^λ)` they need `DC_λ`.  Only Cohen forcing is treated, not each small forcing that adds a
real.
-/

namespace OMA.S_mo_76461

open Cardinal

variable {Λ : Type}

/-- A Cohen condition: the numbers in `pos` are in `g`, the numbers in `neg` are not. -/
structure Cond where
  pos : Finset ℕ
  neg : Finset ℕ
  disj : Disjoint pos neg

/-- `q` is stronger than `p`. -/
def Stronger (q p : Cond) : Prop := p.pos ⊆ q.pos ∧ p.neg ⊆ q.neg

/-- `p` forces that `z` and `w` agree on the generic real. -/
def Agree (p : Cond) (z w : ℕ → Λ) : Prop := ∀ n, n ∉ p.neg → z n = w n

/-- Equality at all but finitely many places. -/
def Tail (z w : ℕ → Λ) : Prop := {n | z n ≠ w n}.Finite

/-- `Dec p z w` behaves like `p ⊩ f(z|g) = w`, where `f` is a uniformizing function. -/
structure IsName (Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop) : Prop where
  mono : ∀ p q z w, Stronger q p → Dec p z w → Dec q z w
  unique : ∀ p z w w', Dec p z w → Dec p z w' → w = w'
  congr : ∀ p z z' w, Agree p z z' → Dec p z w → Dec p z' w
  uniformizes : ∀ p z w, Dec p z w → Agree p z w
  dense : ∀ p z, ∃ q, Stronger q p ∧ ∃ w, Dec q z w

/-- A condition and finitely many pairs `(n, a)`. -/
abbrev Key (Λ : Type) := Cond × Multiset (ℕ × Λ)

/-- `z` has the values recorded in `k` on the positive part of the condition. -/
def Matches (k : Key Λ) (z : ℕ → Λ) : Prop := k.2 = k.1.pos.val.map fun n => (n, z n)

/-- The key `k` decides the value `w` for some element of the class of `z`. -/
def Yields (Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop) (z : ℕ → Λ) (k : Key Λ) (w : ℕ → Λ) : Prop :=
  ∃ z', Tail z z' ∧ Matches k z' ∧ Dec k.1 z' w

/-- `w` is the value at the least key that yields a value. -/
def Sel (Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop) (lt : Key Λ → Key Λ → Prop) (z w : ℕ → Λ) : Prop :=
  ∃ k, Yields Dec z k w ∧ ∀ k' w', Yields Dec z k' w' → ¬ lt k' k

open Classical in
/-- The value of `S z` at the last place where `z` and `S z` differ. -/
noncomputable def jonsson (S : (ℕ → Λ) → ℕ → Λ) (z : ℕ → Λ) : Λ :=
  if h : ∃ n, z n ≠ S z n ∧ ∀ m, n < m → z m = S z m then S z h.choose else z 0

theorem main :
    ∀ Λ : Type, Infinite Λ →
      -- (1)
      (∀ (Dec : Cond → (ℕ → Λ) → (ℕ → Λ) → Prop) (lt : Key Λ → Key Λ → Prop), IsName Dec →
        IsWellOrder (Key Λ) lt →
          (∀ z, ∃! w, Sel Dec lt z w) ∧ (∀ z w, Sel Dec lt z w → Tail z w) ∧
            ∀ z z' w, Tail z z' → (Sel Dec lt z w ↔ Sel Dec lt z' w)) ∧
      -- (2)
      (∀ S : (ℕ → Λ) → ℕ → Λ, (∀ z, Tail z (S z)) → (∀ z z', Tail z z' → S z = S z') →
        ∃ A : Set Λ, #A = #Λ ∧ ∀ Y ⊆ A, #Y = #Λ →
          ∀ a ∈ A, ∃ z : ℕ → Λ, (∀ n, z n ∈ Y) ∧ jonsson S z = a) ∧
      -- (3)
      (∀ (F F' : (ℕ → Λ) → Λ) (j : Λ → Λ), Function.Injective j → (∀ z, F' (j ∘ z) = j (F z)) →
        (∀ Y : Set Λ, #Y = #Λ → ∀ a, ∃ z : ℕ → Λ, (∀ n, z n ∈ Y) ∧ F' z = a) →
          Function.Surjective j) := by
  sorry

end OMA.S_mo_76461
