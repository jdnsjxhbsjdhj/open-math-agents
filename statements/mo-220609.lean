import Mathlib

/-!
# NFU from an automorphism, and the axiom of Cantorian sets as an axiom about the automorphism

Source: https://mathoverflow.net/questions/220609
Credit: @Kay0k1

The post asks for model-theoretic large cardinal axioms over NFU, in the style of the existence of
an elementary embedding of the universe.  The theorem makes precise how an elementary embedding is
present in the usual models of NFU, and what the best known strong axiom, the axiom of Cantorian
sets, says about it.

`N` is a model of a weak set theory, `j` an automorphism of `N`, and `U` a set of `N` such that all
subsets of `j U` in `N` are elements of `U`; for instance `U = V_α` with `j α < α`.  The new
structure `Mod j U` has as its universe the elements of `U`, and `x` is a member of `y` if
`j x ∈ y` and `y ⊆ j U`.

* `Strat ta tb φ`: `φ` is stratified, with types `ta`, `tb` of its variables.
* `NFU M`: extensionality for sets with elements, and stratified comprehension with parameters.
* `UP z x y`, `OP p x y`, `PI f x y`: `z = {x, y}`, `p = (x, y)`, `(x, y) ∈ f`.
* `Bij f a b`: `f` restricts to a bijection from `a` to `b`.
* `Cantorian a`: there is a bijection from `a` to the set of singletons of elements of `a`.
* `SCantorian a`: the map `x ↦ {x}` on `a` is given by a set.
-/

namespace OMA.S_mo_220609

open FirstOrder

inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language of set theory. -/
def Lset : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemRel⟩

/-- The structure given by a binary relation. -/
def str {A : Type} (E : A → A → Prop) : Lset.Structure A where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r v => match r, v with | .mem, v => E (v 0) (v 1)

def ty {n : ℕ} (ta : ℕ → ℤ) (tb : Fin n → ℤ) : Lset.Term (ℕ ⊕ Fin n) → ℤ
  | .var x => Sum.elim ta tb x
  | .func f _ => Empty.elim f

def Strat (ta : ℕ → ℤ) : {n : ℕ} → (Fin n → ℤ) → Lset.BoundedFormula ℕ n → Prop
  | _, _, .falsum => True
  | _, tb, .equal s u => ty ta tb s = ty ta tb u
  | _, tb, .rel r ts => match r, ts with
    | .mem, ts => ty ta tb (ts 1) = ty ta tb (ts 0) + 1
  | _, tb, .imp φ ψ => Strat ta tb φ ∧ Strat ta tb ψ
  | n, tb, .all φ => ∃ k : ℤ, Strat ta (Fin.snoc tb k : Fin (n + 1) → ℤ) φ

section

variable {M : Type} [Lset.Structure M]

/-- Membership in M. -/
def me (x y : M) : Prop := FirstOrder.Language.Structure.RelMap (L := Lset) MemRel.mem ![x, y]

def UP (z x y : M) : Prop := ∀ w, me w z ↔ w = x ∨ w = y

def OP (p x y : M) : Prop := ∀ z, me z p ↔ UP z x x ∨ UP z x y

def PI (f x y : M) : Prop := ∃ p, OP p x y ∧ me p f

def Bij (f x y : M) : Prop :=
  (∀ u, me u x → ∃ v, me v y ∧ PI f u v) ∧ (∀ v, me v y → ∃ u, me u x ∧ PI f u v) ∧
  ∀ u u' v v', me u x → me u' x → me v y → me v' y → PI f u v → PI f u' v' → (u = u' ↔ v = v')

def Cantorian (a : M) : Prop :=
  ∃ b f, (∀ y, me y b ↔ ∃ x, me x a ∧ UP y x x) ∧ Bij f a b

def SCantorian (a : M) : Prop := ∃ f, ∀ x y, me x a → (PI f x y ↔ UP y x x)

end

structure NFU (M : Type) [Lset.Structure M] : Prop where
  ext : ∀ x y : M, (∃ z, me z x) → (∀ z, me z x ↔ me z y) → x = y
  comp : ∀ (φ : Lset.BoundedFormula ℕ 1) (ta : ℕ → ℤ) (tb : Fin 1 → ℤ), Strat ta tb φ →
    ∀ v : ℕ → M, ∃ b, ∀ x, me x b ↔ φ.Realize v fun _ => x

/-- The axioms used for `N`: a fragment of Zermelo set theory. -/
structure Base (N : Type) [Lset.Structure N] : Prop where
  ext : ∀ x y : N, (∀ z, me z x ↔ me z y) → x = y
  pair : ∀ x y : N, ∃ z, UP z x y
  union : ∀ a : N, ∃ b, ∀ z, me z b ↔ ∃ x, me x a ∧ me z x
  pow : ∀ a : N, ∃ b, ∀ x, me x b ↔ ∀ z, me z x → me z a
  sep : ∀ S : Set N, Set.Definable₁ (Set.univ : Set N) Lset S →
    ∀ a, ∃ b, ∀ z, me z b ↔ me z a ∧ z ∈ S

/-- The structure on the elements of `U`. -/
def Mod {N : Type} [Lset.Structure N] (j : N ≃ N) (U : N) : Lset.Structure {x : N // me x U} :=
  str fun x y => me (j x.1) y.1 ∧ ∀ z, me z y.1 → me z (j U)

theorem main :
    ∀ (N : Type) [Lset.Structure N], Base N →
    ∀ j : N ≃ N, (∀ x y, me (j x) (j y) ↔ me x y) →
    ∀ U : N, (∀ y, (∀ z, me z y → me z (j U)) → me y U) →
      -- the new structure is a model of NFU
      @NFU {x : N // me x U} (Mod j U) ∧
      -- `a` is Cantorian iff `N` has a bijection from `a` to `j a`, and
      -- `a` is strongly Cantorian iff the restriction of `j` to `a` belongs to `N`
      (∀ a : {x : N // me x U}, (∀ z, me z a.1 → me z (j U)) →
        (@Cantorian _ (Mod j U) a ↔ ∃ h : N, Bij h a.1 (j a.1)) ∧
        (@SCantorian _ (Mod j U) a ↔ ∃ h : N, ∀ x y, me x a.1 → (PI h x y ↔ y = j x))) ∧
      -- the axiom of Cantorian sets, as a statement about `j`
      ((∀ a, @Cantorian _ (Mod j U) a → @SCantorian _ (Mod j U) a) ↔
        ∀ a : N, (∀ z, me z a → me z (j U)) → (∃ h : N, Bij h a (j a)) →
          ∃ h : N, ∀ x y, me x a → (PI h x y ↔ y = j x)) := by
  sorry

end OMA.S_mo_220609
