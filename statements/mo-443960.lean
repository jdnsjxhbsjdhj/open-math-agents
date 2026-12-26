import Mathlib

/-!
# Log Structures on Commutative Rings, Sharpening, and Strict Pullbacks

Source: https://mathoverflow.net/q/443960 (question body).

The question asks about extending log schemes and Olsson's log stacks to log prestacks
(functors from `Aff^{op}` to groupoids carrying log structures). Every log scheme, log
stack, and log prestack is built on Fontaine–Illusie–Kato **log structures**: a monoid
homomorphism `α : M →* R` (where `R` is a commutative ring viewed as a multiplicative
monoid) such that `α` restricts to an isomorphism `α⁻¹(Rˣ) ≃* Rˣ`.

We formalize the exact foundational theorems of log geometry over any commutative ring `R`:
1. **Log-structure predicate `IsLogStr α`:** `∀ u : Rˣ, ∃! m : M, α m = (u : R)`.
   (Equivalently, `α` induces a bijection from `α⁻¹(Rˣ)` onto `Rˣ`!)
2. **Trivial log structure:** `Units.coeHom R : Rˣ →* R` satisfies `IsLogStr`, and its
   characteristic monoid (sharpening) `M ⧸ Mˣ` is trivial!
3. **Standard log point `M = Multiplicative ℕ × Rˣ`:** `stdLogMap (n, u) = 0 ^ (Multiplicative.toAdd n) * u`
   is a **genuine log structure** on **every** commutative ring `R` (when `Nontrivial R`),
   with `α(n, u) ∈ Rˣ ↔ n = 1` (`toAdd n = 0`) and exact unit group `(Multiplicative ℕ × Rˣ)ˣ ≃* Rˣ`!
4. **Unit reflection of log structures:** for every log structure `α : M →* R`, if
   `IsUnit (α m)` then `IsUnit m` (and the restriction `α_units : Mˣ →* Rˣ` is a **group
   isomorphism**, i.e., `Function.Bijective`!), so `α⁻¹(Rˣ) = Mˣ`!
5. **Exact characteristic-monoid sharpening `stdLogMap`:** for `stdLogMap` on any
   nontrivial ring `R`, the preimage of `0` is `{ (n, u) | toAdd n ≥ 1 }` (the nontrivial
   log ideal!), giving a canonical multiplicative isomorphism `M ⧸ Mˣ ≃* Multiplicative ℕ`!
6. **Functorial pullback of pre-log structures:** for any ring homomorphism `f : R →+* S`,
   the composition `f.toMonoidHom.comp α : M →* S` is a pre-log structure on `S`, strictly
   respecting `id` and composition `g.comp f` (the presheaf axiom on `Aff^{op}`!).

Not formalized: Olsson's stack `Log_X`, logarithmic cotangent complexes, or
Gaitsgory–Rozenblyum's `IndCoh` / `QCoh` / crystals on derived prestacks.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_443960

/-- Fontaine–Illusie–Kato log structure: every unit of `R` has a unique preimage in `M`. -/
def IsLogStr {M : Type u} [CommMonoid M] {R : Type v} [CommRing R] (α : M →* R) : Prop :=
  ∀ u : Rˣ, ∃! m : M, α m = (u : R)

/-- Standard log point homomorphism `(n, u) ↦ 0^n * u` on `Multiplicative ℕ × Rˣ`. -/
def stdLogMap (R : Type v) [CommRing R] : Multiplicative ℕ × Rˣ →* R where
  toFun p := (0 : R) ^ Multiplicative.toAdd p.1 * (p.2 : R)
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, pow_add, Units.val_mul]
    ring

/-- Strict pre-log pullback along a ring homomorphism `f : R →+* S`. -/
def pullbackPreLog {M : Type u} [CommMonoid M] {R : Type v} {S : Type w}
    [CommRing R] [CommRing S] (f : R →+* S) (α : M →* R) : M →* S :=
  f.toMonoidHom.comp α

/-- Characteristic quotient monoid condition `p₁ ~ p₂ ↔ ∃ u : Rˣ, p₂ = p₁ * (1, u)`. -/
def StdUnitEq {R : Type v} [CommRing R] (p q : Multiplicative ℕ × Rˣ) : Prop :=
  ∃ u : Rˣ, q = p * (1, u)

theorem main : ∀ (M : Type u) [CommMonoid M] (R : Type v) [CommRing R] [Nontrivial R] (S : Type w) [CommRing S] (T : Type w) [CommRing T] (α : M →* R) (f : R →+* S) (g : S →+* T) (m : M) (p q : Multiplicative ℕ × Rˣ), IsLogStr (Units.coeHom R) ∧ IsLogStr (stdLogMap R) ∧ (IsUnit (stdLogMap R p) ↔ p.1 = 1) ∧ (stdLogMap R p = 0 ↔ 1 ≤ Multiplicative.toAdd p.1) ∧ (IsLogStr α → (IsUnit (α m) ↔ IsUnit m) ∧ Function.Bijective (Units.map α)) ∧ (StdUnitEq p q ↔ p.1 = q.1) ∧ (pullbackPreLog (RingHom.id R) α = α ∧ pullbackPreLog (g.comp f) α = pullbackPreLog g (pullbackPreLog f α)) := by sorry

end OMA.S_mo_443960
