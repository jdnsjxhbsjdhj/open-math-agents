import Mathlib

/-!
# Laver-like algebras: joint embedding, failure of linearity, and an obstruction

Source: https://mathoverflow.net/questions/323968
Credit: @Kay0k1

For a finite self-distributive algebra X, LC(X) says that X is isomorphic to a subalgebra of one of
the algebras EE_γ of germs of elementary embeddings. The post asks whether the axioms LC(X) are
linearly ordered by consistency strength, why there is no visible linear ordering on the algebras,
and whether for X and Y with LC(X), LC(Y) consistent some algebra Z contains both.

`Laver` collects the algebraic laws which a finite subalgebra (with the identity) of EE_γ has:
self-distributivity, a two sided behaviour of the identity e, the fact that iterated left products
eventually become the identity, and the comparison of critical points, where crit x ≤ crit y is
expressed by x * (x * ... (x * y)) = e. It is a total and transitive relation, preserved by left
multiplication.

The theorem:
1. if X embeds in Y and Y is Laver then X is Laver (LC(Y) implies LC(X) for such pairs, so
   embeddability is the visible comparison between these axioms);
2. joint embedding: any two finite Laver algebras X, Y embed in a finite Laver algebra Z, in such a
   way that the images generate nothing new, meet only in e, and every critical point of X
   other than that of e lies below those of Y (x * y = e for all x ≠ e);
3. obstruction: the direct union of X and Y in which the elements fix each other
   (x * y = y and y * x = x) is never contained in a Laver algebra, unless x = e or y = e;
4. the chain algebras of the post, on {0, ..., n} with x * y = n for x ≤ y and x * y = y for y < x,
   are Laver;
5. embeddability is not linear: there are finite Laver algebras X, Y neither of which embeds in the
   other.
-/

namespace OMA.S_mo_323968

/-- crit x ≤ crit y, in algebraic terms. -/
def CritLE {X : Type} (op : X → X → X) (e : X) (x y : X) : Prop := ∃ n : ℕ, (op x)^[n] y = e

structure Laver {X : Type} (op : X → X → X) (e : X) : Prop where
  ld : ∀ x y z, op x (op y z) = op (op x y) (op x z)
  one_op : ∀ x, op e x = x
  op_one : ∀ x, op x e = e
  /-- every sequence of left-associated products reaches the identity -/
  nilp : ∀ (x : X) (y : ℕ → X), ∃ n, ((List.range n).map y).foldl op x = e
  crit_total : ∀ x y, CritLE op e x y ∨ CritLE op e y x
  crit_trans : ∀ x y z, CritLE op e x y → CritLE op e y z → CritLE op e x z
  crit_left : ∀ z x y, CritLE op e x y → CritLE op e (op z x) (op z y)

/-- Embeddings of algebras with identity. -/
def IsEmb {X Y : Type} (op : X → X → X) (e : X) (op' : Y → Y → Y) (e' : Y) (f : X → Y) : Prop :=
  Function.Injective f ∧ f e = e' ∧ ∀ x y, f (op x y) = op' (f x) (f y)

/-- The chain algebra on {0, ..., n}. -/
def chainOp (n : ℕ) (x y : Fin (n + 1)) : Fin (n + 1) := if x ≤ y then Fin.last n else y

theorem main :
    (∀ (X Y : Type) (op : X → X → X) (e : X) (op' : Y → Y → Y) (e' : Y) (f : X → Y),
      IsEmb op e op' e' f → Laver op' e' → Laver op e) ∧
    (∀ (X Y : Type) [Finite X] [Finite Y] (op : X → X → X) (e : X) (op' : Y → Y → Y) (e' : Y),
      Laver op e → Laver op' e' →
      ∃ (Z : Type) (opZ : Z → Z → Z) (u : Z) (f : X → Z) (g : Y → Z), Finite Z ∧ Laver opZ u ∧
        IsEmb op e opZ u f ∧ IsEmb op' e' opZ u g ∧
        (∀ z, (∃ x, f x = z) ∨ ∃ y, g y = z) ∧ (∀ x y, f x = g y → f x = u) ∧
        ∀ x y, x ≠ e → opZ (f x) (g y) = u) ∧
    (∀ (Z : Type) (op : Z → Z → Z) (e x y : Z), Laver op e → op x y = y → op y x = x →
      x = e ∨ y = e) ∧
    (∀ n : ℕ, Laver (chainOp n) (Fin.last n)) ∧
    (∃ (X Y : Type) (op : X → X → X) (e : X) (op' : Y → Y → Y) (e' : Y), Finite X ∧ Finite Y ∧
      Laver op e ∧ Laver op' e' ∧ (¬ ∃ f, IsEmb op e op' e' f) ∧ ¬ ∃ f, IsEmb op' e' op e f) := by
  sorry

end OMA.S_mo_323968
