import Mathlib

/-!
# The integers are definable from the set of Cohen reals together with the ground model reals

Source: https://mathoverflow.net/questions/314988
Credit: @Kay0k1

The post asks whether Z is definable in (R, +, *, <, 0, 1, C), where R is the set of reals of a
Cohen (or random) extension and C is the set of reals that are Cohen (random) over the ground model.

The theorem treats the Cohen case. A real is Cohen over the ground model iff it avoids every nowhere
dense set coded there, so C is the complement of a union of nowhere dense sets. K stands for the
set of ground model reals. The set `W n` is dense open, so its complement is one of the sets that a
Cohen real avoids, as soon as W is coded in the ground model.

The theorem gives dense open sets W n, for n in Z, and a nonempty closed set P in the plane:
1. for every (a, b) in P and every integer n, the real a + n b is not in W n, hence is not Cohen;
2. for k not an integer, the map (a, b) ↦ a + k b on P has nowhere dense preimages of nowhere dense
   sets, so at a generic point of P the real a + k b is Cohen for every non-integer k in K;
3. (transfer) whenever K contains Z, C misses the complements of the W n, and P has such a generic
   point, Z is definable without parameters in (R, +, *, <, 0, 1, C, K);
4. if the set of translations x with x + C ⊆ C has such a generic point (in the place of K), then Z
   is definable without parameters in (R, +, *, <, 0, 1, C);
5. a generic point exists whenever C is the set of reals avoiding countably many nowhere dense sets
   and K is countable, i.e. for Cohen reals over a countable ground model. So in this case Z is
   definable in (R, +, *, <, 0, 1, C, K).
-/

namespace OMA.S_mo_314988

open FirstOrder

inductive Fn : ℕ → Type
  | zero : Fn 0
  | one : Fn 0
  | add : Fn 2
  | mul : Fn 2

inductive Rl (ι : Type) : ℕ → Type
  | lt : Rl ι 2
  | pred (i : ι) : Rl ι 1

/-- The language of ordered rings with a unary predicate for each i in ι. -/
def Lang (ι : Type) : FirstOrder.Language := ⟨Fn, Rl ι⟩

/-- The ordered field of real numbers with predicates for the sets S i. -/
def realStr {ι : Type} (S : ι → Set ℝ) : (Lang ι).Structure ℝ where
  funMap {n} (f : Fn n) := match n, f with
    | _, .zero => fun _ => 0
    | _, .one => fun _ => 1
    | _, .add => fun v => v 0 + v 1
    | _, .mul => fun v => v 0 * v 1
  RelMap {n} (r : Rl ι n) := match n, r with
    | _, .lt => fun v => v 0 < v 1
    | _, .pred i => fun v => v 0 ∈ S i

/-- X is definable without parameters in the ordered field of reals with the sets S i. -/
def DefinableFrom {ι : Type} (S : ι → Set ℝ) (X : Set ℝ) : Prop :=
  @Set.Definable₁ ℝ ∅ (Lang ι) (realStr S) X

def Zset : Set ℝ := Set.range ((↑) : ℤ → ℝ)

/-- The reals which avoid all sets of the family 𝓓. -/
def Avoid (𝓓 : Set (Set ℝ)) : Set ℝ := {x | ∀ D ∈ 𝓓, x ∉ D}

/-- p is a point of P such that p.1 + k p.2 is in C for all k in K which are not integers. -/
def GenericPoint (P : Set (ℝ × ℝ)) (C K : Set ℝ) (p : ℝ × ℝ) : Prop :=
  p ∈ P ∧ ∀ k ∈ K, k ∉ Zset → p.1 + k * p.2 ∈ C

theorem main :
    ∃ (W : ℤ → Set ℝ) (P : Set (ℝ × ℝ)),
      (∀ n, IsOpen (W n) ∧ Dense (W n)) ∧ IsClosed P ∧ P.Nonempty ∧
      (∀ p ∈ P, ∀ n : ℤ, p.1 + n * p.2 ∉ W n) ∧
      (∀ k : ℝ, k ∉ Zset → ∀ D : Set ℝ, IsNowhereDense D →
        IsNowhereDense {p : P | p.1.1 + k * p.1.2 ∈ D}) ∧
      (∀ C K : Set ℝ, Zset ⊆ K → (∀ n, C ⊆ W n) → (∃ p, GenericPoint P C K p) →
        DefinableFrom ![C, K] Zset) ∧
      (∀ C : Set ℝ, (∀ n, C ⊆ W n) → Zset ⊆ {x | ∀ c ∈ C, x + c ∈ C} →
        (∃ p, GenericPoint P C {x | ∀ c ∈ C, x + c ∈ C} p) → DefinableFrom ![C] Zset) ∧
      (∀ 𝓓 : Set (Set ℝ), 𝓓.Countable → (∀ D ∈ 𝓓, IsNowhereDense D) → (∀ n, (W n)ᶜ ∈ 𝓓) →
        ∀ K : Set ℝ, K.Countable → Zset ⊆ K →
          (∃ p, GenericPoint P (Avoid 𝓓) K p) ∧ DefinableFrom ![Avoid 𝓓, K] Zset) := by
  sorry

end OMA.S_mo_314988
