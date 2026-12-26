import Mathlib
/-!
# Buss bounded arithmetic hierarchy separation

Source: https://arxiv.org/abs/2602.19934 (TCS500 catalog, problem bounded-arithmetic-hierarchy).
Formalization adapted from vaclavrozhon/TCS500 Atlas500/GroupC/BoundedArithmetic.lean (commit b8c7c68), published uncompiled and unreviewed.

Question: are there i > j >= 1 and a first-order sentence theta in the language of bounded arithmetic
such that T_2^i proves theta but T_2^j does not?

Encoding: Term = bounded-arithmetic terms (variables, constants, add, mul, smash, half, length);
Fml = first-order formulas with bounded quantifiers; Model A interprets them in a structure with order le;
Class r p f marks level-r formulas; theory r p says p holds in every model of the basic axioms
whenever every level-r formula holds for all inputs; TCS1099 is the separation statement.
-/namespace OMA.S_bounded_arithmetic_hierarchy
namespace BA
inductive Term where
  | v (i : ℕ) | zero | one | add (a b : Term) | mul (a b : Term)
  | smash (a b : Term) | half (a : Term) | len (a : Term)
inductive Fml where
  | atom (order : Bool) (s t : Term) | neg (p : Fml) | conj (p q : Fml) | disj (p q : Fml)
  | quant (existsQ : Bool) (bound : Option Term) (body : Fml)
structure Model (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  smash : A → A → A
  len : A → A
  half : A → A
  le : A → A → Prop
def subst {A : Type} (M : Model A) (v : ℕ → A) : Term → A
  | .v i => v i | .zero => M.zero | .one => M.one | .add a b => M.add (subst M v a) (subst M v b)
  | .mul a b => M.mul (subst M v a) (subst M v b) | .smash a b => M.smash (subst M v a) (subst M v b)
  | .half a => M.half (subst M v a) | .len a => M.len (subst M v a)
def push {A : Type} (x : A) (v : ℕ → A) : ℕ → A | 0 => x | n+1 => v n
def holds {A : Type} (M : Model A) : Fml → (ℕ → A) → Prop
  | .atom o s t,v => if o then M.le (subst M v s) (subst M v t) else subst M v s=subst M v t
  | .neg p,v => ¬holds M p v
  | .conj p q,v => holds M p v ∧ holds M q v
  | .disj p q,v => holds M p v ∨ holds M q v
  | .quant isEx b p,v =>
    let ok (x : A) := ∀ t, b=some t → M.le x (subst M v t)
    if isEx then ∃ x, ok x ∧ holds M p (push x v) else ∀ x, ok x → holds M p (push x v)
inductive Class : ℕ → Bool → Fml → Prop
  | atom (r p o s t) : Class r p (.atom o s t)
  | conj {r p a b} : Class r p a → Class r p b → Class r p (.conj a b)
  | disj {r p a b} : Class r p a → Class r p b → Class r p (.disj a b)
  | neg {r p a} : Class r (!p) a → Class r p (.neg a)
  | sharp {r p q t a} : Class r p a → Class r p (.quant q (some (.len t)) a)
  | raise {r p q a} : Class r p a → Class (r+1) q a
  | bound {r p t a} : Class (r+1) p a → Class (r+1) p (.quant p (some t) a)
def basic {A : Type} (M : Model A) : Prop :=
  let l := M.le; let z := M.zero; let o := M.one; let h := M.half; let lg := M.len
  let u := M.add; let m := M.mul; let sm := M.smash; let s x := u x o; let dbl x := m (u o o) x
  ∀ a b c d : A,
  (l a b → l a (s b)) ∧ a ≠ s a ∧ l z a ∧ (l a b → a ≠ b → l (s a) b) ∧
  (a ≠ z → dbl a ≠ z) ∧ (l a b ∨ l b a) ∧ (l a b → l b a → a=b) ∧
  (l a b → l b c → l a c) ∧ l a (u a b) ∧ (l a b → a ≠ b → l (s (dbl a)) (dbl b) ∧ s (dbl a) ≠ dbl b) ∧
  u a b=u b a ∧ u a z=a ∧ u a (s b)=s (u a b) ∧ u (u a b) c=u a (u b c) ∧
  (l (u a b) (u a c) → l b c) ∧ m a z=z ∧ m a (s b)=u (m a b) a ∧ m a b=m b a ∧
  m a (u b c)=u (m a b) (m a c) ∧ (l o a → (l (m a b) (m a c) ↔ l b c)) ∧
  lg z=z ∧ lg o=o ∧ (l a b → l (lg a) (lg b)) ∧
  (a ≠ z → lg (dbl a)=s (lg a) ∧ lg (s (dbl a))=s (lg a)) ∧
  lg (sm a b)=s (m (lg a) (lg b)) ∧ sm z a=o ∧
  (a ≠ z → sm o (dbl a)=dbl (sm o a) ∧ sm o (s (dbl a))=dbl (sm o a)) ∧
  sm a b=sm b a ∧ (lg a=lg b → sm a c=sm b c) ∧
  (lg a=u (lg b) (lg c) → sm a d=m (sm b d) (sm c d)) ∧
  (a ≠ z → lg a=s (lg (h a))) ∧ (a=h b ↔ dbl a=b ∨ s (dbl a)=b)
def Term.scoped (depth : ℕ) : Term → Prop
  | .v i => i < depth
  | .zero | .one => True
  | .add a b | .mul a b | .smash a b => a.scoped depth ∧ b.scoped depth
  | .len a | .half a => a.scoped depth
def Fml.scoped (depth : ℕ) : Fml → Prop
  | .atom _ s t => s.scoped depth ∧ t.scoped depth
  | .neg p => p.scoped depth
  | .conj p q | .disj p q => p.scoped depth ∧ q.scoped depth
  | .quant _ b p => (∀ t, b=some t → t.scoped depth) ∧ p.scoped (depth+1)

def theory (r : ℕ) (p : Fml) : Prop := ∀ (A : Type) (M : Model A), basic M →
  (∀ f, Class r true f → ∀ v : ℕ → A, holds M f (push M.zero v) →
    (∀ x, holds M f (push x v) → holds M f (push (M.add x M.one) v)) → ∀ x, holds M f (push x v)) →
  ∀ v, holds M p v
end BA
def TCS1099 : Prop := ∃ (i j : ℕ) (p : BA.Fml), 1 ≤ j ∧ j < i ∧ p.scoped 0 ∧ BA.theory i p ∧ ¬BA.theory j p
theorem main : TCS1099 := by sorry
end OMA.S_bounded_arithmetic_hierarchy