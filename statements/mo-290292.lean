import Mathlib

/-!
# Well-orderability along the critical sequence of an embedding of V_{λ+2}

Source: https://mathoverflow.net/questions/290292
Credit: @Kay0k1

The post concerns the claim that, by an iterated collapse forcing, ZF with a non-trivial elementary
embedding `j : V_{λ+2} → V_{λ+2}` is equiconsistent with the same theory with the additional statement that
`V_λ` is well-orderable.

The theorem shows how much of the additional statement has to be forced. Let `κ` be the critical point of `j`
and let `μ` be the supremum of `κ`, `j(κ)`, `j(j(κ))`, …. If `V_α` is well-orderable for each `α < κ`, then
`V_κ` is well-orderable and `V_μ` is well-orderable. This is proved in ZF, in arbitrary models.

In the statement `N` stands for `V_{λ+2}` and `v` for `V_κ`. Only the following properties are used: `N` is
transitive and contains all subsets of its elements; `v` is transitive, contains all families of subsets
of its elements, and is an element of `j(v)`. The union of `v`, `j(v)`, `j(j(v))`, … is `V_μ`.
-/

namespace OMA.S_mo_290292

open Function

/-- Formulas of set theory with variables `x₀, x₁, …`. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (φ : Fm) : Fm
  | and (φ ψ : Fm) : Fm
  | all (i : ℕ) (φ : Fm) : Fm

/-- Satisfaction in a structure with membership `E`. -/
def Sat {M : Type} (E : M → M → Prop) : Fm → (ℕ → M) → Prop
  | .mem i j, e => E (e i) (e j)
  | .eq i j, e => e i = e j
  | .neg φ, e => ¬ Sat E φ e
  | .and φ ψ, e => Sat E φ e ∧ Sat E ψ e
  | .all i φ, e => ∀ x, Sat E φ (update e i x)

section

variable {M : Type} (E : M → M → Prop)

/-- The axioms of ZF, without choice, for a structure which need not be well-founded. -/
structure ZF : Prop where
  ext : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  foundation : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  pairing : ∀ x y, ∃ p, ∀ q, E q p ↔ q = x ∨ q = y
  union : ∀ a, ∃ u, ∀ q, E q u ↔ ∃ z, E z a ∧ E q z
  power : ∀ a, ∃ u, ∀ q, E q u ↔ ∀ x, E x q → E x a
  separation : ∀ (φ : Fm) (e : ℕ → M) (i : ℕ) (a : M),
    ∃ b, ∀ q, E q b ↔ E q a ∧ Sat E φ (update e i q)
  replacement : ∀ (φ : Fm) (e : ℕ → M) (i j : ℕ), i ≠ j → ∀ a : M,
    (∀ x, E x a → ∃! y, Sat E φ (update (update e i x) j y)) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Sat E φ (update (update e i x) j y)
  infinity : ∃ w, (∃ z, E z w ∧ ∀ x, ¬ E x z) ∧
    ∀ x, E x w → ∃ s, E s w ∧ ∀ q, E q s ↔ E q x ∨ q = x

/-- `p` is the unordered pair of `x` and `y`. -/
def IsP (x y p : M) : Prop := ∀ q, E q p ↔ q = x ∨ q = y

/-- `z` is the ordered pair of `x` and `y`. -/
def OP (x y z : M) : Prop := ∃ u v, IsP E x x u ∧ IsP E x y v ∧ IsP E u v z

/-- The ordered pair of `x` and `y` is an element of `r`. -/
def In (r x y : M) : Prop := ∃ z, OP E x y z ∧ E z r

/-- The set `u` is well-orderable: there is a relation `r` which is a strict linear order of `u` such that
each nonempty subset of `u` has a least element. -/
def WellOrderable (u : M) : Prop :=
  ∃ r, (∀ x, E x u → ¬ In E r x x) ∧
    (∀ x y z, E x u → E y u → E z u → In E r x y → In E r y z → In E r x z) ∧
    (∀ x y, E x u → E y u → In E r x y ∨ x = y ∨ In E r y x) ∧
    ∀ s, (∃ x, E x s) → (∀ x, E x s → E x u) → ∃ x, E x s ∧ ∀ y, E y s → ¬ In E r y x

/-- `O` is the least set that contains `v` and is closed under the function with graph `J`. -/
def Orbit (J v O : M) : Prop :=
  E v O ∧ (∀ x y, E x O → In E J x y → E y O) ∧
    ∀ A, E v A → (∀ x y, E x A → In E J x y → E y A) → ∀ x, E x O → E x A

/-- The structure formed by the elements of `N`. -/
def Rel (N : M) : {x // E x N} → {x // E x N} → Prop := fun x y => E x.1 y.1

/-- `j` is an elementary embedding of the structure into itself. -/
def Elementary (j : M → M) : Prop := ∀ (φ : Fm) (e : ℕ → M), Sat E φ (j ∘ e) ↔ Sat E φ e

end

theorem main : ∀ (M : Type) (E : M → M → Prop), ZF E →
    ∀ (N J : M) (j : {x // E x N} → {x // E x N}),
    (∀ x, E x N → ∀ y, E y x → E y N) →
    (∀ x y, E x N → (∀ z, E z y → E z x) → E y N) →
    (∀ x y, In E J x y ↔ ∃ (hx : E x N) (hy : E y N), j ⟨x, hx⟩ = ⟨y, hy⟩) →
    Elementary (Rel E N) j →
    ∀ v : {x // E x N},
    (∀ x, E x v.1 → ∀ y, E y x → E y v.1) →
    (∀ u c, E u v.1 → (∀ a, E a c → ∀ x, E x a → E x u) → E c v.1) →
    E v.1 (j v).1 →
    (∀ u, E u v.1 → WellOrderable E u) →
    WellOrderable E v.1 ∧
      ∃ O U, Orbit E J v.1 O ∧ (∀ x, E x U ↔ ∃ y, E y O ∧ E x y) ∧ WellOrderable E U := by
  sorry

end OMA.S_mo_290292
