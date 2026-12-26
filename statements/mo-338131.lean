import Mathlib

/-!
# Cohomology of Lubin-Tate spaces with level structure at ℓ = p (Carayol's conjecture & completed cohomology)

Source: https://mathoverflow.net/questions/338131

This file formalizes three core algebraic/structural phenomena underlying the `ℓ = p` case of
Carayol's conjecture and Chojecki–Knight's completed cohomology of Lubin-Tate / Shimura towers:

1. **Strict gap between naive colimit and completed cohomology (even after inverting `p`)**:
   Modeling the level-`m` mod-`p^s` cohomology tower by finitely-supported sequences
   `ℕ → ZMod (p ^ s)`, the canonical map from the naive direct limit of `p`-adic limits
   (`colim_m lim_s`) to the completed cohomology (`lim_s colim_m`) is injective, yet fails to be
   surjective — and the explicit completed class `x_s(k) = p^k (mod p^s)` remains outside the
   image even after multiplying by any power `p^r` (i.e., after inverting `p` / passing to `ℚ_p`).
2. **`p`-torsion-freeness of completed cohomology**:
   Even though every finite precision layer `ZMod (p ^ s)` is `p^s`-torsion, the completed
   cohomology `lim_s colim_m` is `p`-torsion-free.
3. **Equicharacteristic (`ℓ = p`) vs. `ℓ ≠ p` semisimplicity dichotomy for level covers**:
   For the regular representation of a finite group `H` (modeling finite level quotients
   `K_m / K_{m'}`) over a field `K`, an `H`-equivariant `K`-linear retraction onto the
   `H`-invariant norm line `K · (∑_{h ∈ H} e_h)` exists if and only if `(card H : K) ≠ 0`.
   In particular, when `char K = p` and `p ∣ |H|`, the norm line admits no `H`-invariant
   complement, obstructing semisimple decomposition at `ℓ = p`.
-/

namespace OMA.S_mo_338131

/-- Canonical transition homomorphism `ZMod (p ^ (s + 1)) →+* ZMod (p ^ s)`. -/
def projMod (p s : ℕ) : ZMod (p ^ (s + 1)) →+* ZMod (p ^ s) :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p ^ s))

/-- Completed cohomology `lim_s colim_m H^*(Y_{h,m}, ℤ/p^sℤ)` modeled on a growing tower
indexed by `ℕ`: at each precision `s`, the class lives at some finite level `m(s)`. -/
structure CompletedCohomology (p : ℕ) where
  val : (s : ℕ) → ℕ → ZMod (p ^ s)
  compat : ∀ s k, projMod p s (val (s + 1) k) = val s k
  finiteLevel : ∀ s, ∃ m, ∀ k ≥ m, val s k = 0

/-- Naive `p`-adic colimit `colim_m lim_s H^*(Y_{h,m}, ℤ/p^sℤ)`: a single finite level `m`
bounds the support uniformly across all precisions `s`. -/
structure NaiveColimit (p : ℕ) where
  val : (s : ℕ) → ℕ → ZMod (p ^ s)
  compat : ∀ s k, projMod p s (val (s + 1) k) = val s k
  uniformLevel : ∃ m, ∀ s k, k ≥ m → val s k = 0

/-- Canonical comparison map `colim_m lim_s → lim_s colim_m`. -/
def naiveToCompleted (p : ℕ) (x : NaiveColimit p) : CompletedCohomology p where
  val := x.val
  compat := x.compat
  finiteLevel := fun s =>
    let ⟨m, hm⟩ := x.uniformLevel
    ⟨m, fun k hk => hm s k hk⟩

/-- Scalar multiplication by a natural number on completed cohomology. -/
def smulCompleted (p n : ℕ) (x : CompletedCohomology p) : CompletedCohomology p where
  val := fun s k => (n : ZMod (p ^ s)) * x.val s k
  compat := fun s k => by
    rw [map_mul, map_natCast, x.compat s k]
  finiteLevel := fun s => by
    rcases x.finiteLevel s with ⟨m, hm⟩
    exact ⟨m, fun k hk => by rw [hm k hk, mul_zero]⟩

/-- Zero element of completed cohomology. -/
def zeroCompleted (p : ℕ) : CompletedCohomology p where
  val := fun _ _ => 0
  compat := fun s _ => map_zero (projMod p s)
  finiteLevel := fun _ => ⟨0, fun _ _ => rfl⟩

/-- Left regular action of a finite group `H` on `H → K`. -/
def regAct {H K : Type*} [Group H] (h : H) (f : H → K) : H → K :=
  fun x => f (h⁻¹ * x)

/-- The `H`-invariant norm vector `∑_{h ∈ H} e_h` represented as the constant-1 function. -/
def normVec (H K : Type*) [One K] : H → K :=
  fun _ => 1

/-- An `H`-equivariant `K`-linear retraction onto the norm line `K · normVec`. -/
def HasEquivariantNormRetraction (H K : Type*) [Group H] [Field K] : Prop :=
  ∃ φ : (H → K) →ₗ[K] K,
    (∀ h f, φ (regAct h f) = φ f) ∧ φ (normVec H K) = 1

theorem main :
    (∀ p : ℕ, Function.Injective (naiveToCompleted p)) ∧
    (∀ p : ℕ, Nat.Prime p →
      ∃ x : CompletedCohomology p, ∀ r : ℕ, ∀ y : NaiveColimit p,
        naiveToCompleted p y ≠ smulCompleted p (p ^ r) x) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ x : CompletedCohomology p,
      smulCompleted p p x = zeroCompleted p → x = zeroCompleted p) ∧
    (∀ (H K : Type) [Group H] [Fintype H] [Field K],
      HasEquivariantNormRetraction H K ↔ (Fintype.card H : K) ≠ 0) := by
  sorry

end OMA.S_mo_338131
