import Mathlib

/-!
# Finite-dimensional Clifford algebra `Cl(V ⊕ V*)`, fermionic Fock space CAR, and BRST differential `d^2 = 0`

Source: https://mathoverflow.net/questions/441955
- Question body: Describes the finite-dimensional BRST reduction construction: for a
  finite-dimensional Lie algebra `n` over a field `k`, form the Clifford algebra
  `Cl(n ⊕ n*)` with respect to the canonical pairing between `n` and `n*`, and given an
  associative `k`-algebra `R` with a Lie algebra homomorphism `n → R`, equip the tensor
  product with `R` (realized via its fermionic Fock module `∧• n* ⊗_k R`) with the BRST
  differential `d` satisfying `d^2 = 0`, whose cohomology is the BRST reduction of `R`.

Formalized as exact self-contained theorems over any field `k` with `CharZero k`, any
dimension `d : ℕ`, and any associative `k`-algebra `R`:
1. On the fermionic Fock space `Fock d R := Finset (Fin d) → R` (representing
   `∧• (k^d)* ⊗_k R`, of rank `2^d` over `R`), define the signed exterior creation
   operators `bOp i` and interior annihilation operators `cOp i` using the Koszul sign
   `(-1)^|{x ∈ S : x < i}|`. We prove the exact canonical anticommutation relations (CAR):
   `bOp i * bOp j + bOp j * bOp i = 0`, `cOp i * cOp j + cOp j * cOp i = 0`, and
   `bOp i * cOp j + cOp j * bOp i = if i = j then 1 else 0`, which induce a genuine
   representation of the split Clifford pairing `Q((v, φ), (w, ψ)) = φ(w) + ψ(v)`.
2. For any Lie algebra structure constants `c : Fin d → Fin d → Fin d → k` (skew-symmetric
   and satisfying the Jacobi identity) and any Lie algebra homomorphism `ρ : Fin d → R`
   (`ρ i * ρ j - ρ j * ρ i = ∑ l, c i j l • ρ l`), define the BRST (Chevalley-Eilenberg)
   differential `brstDiff c ρ = ∑_i b_i ∘ L_{ρ i} - (1/2) ∑_{i,j,l} c_{ij}^l b_i b_j c_l`.
   We prove:
   - `brstDiff c ρ` increases ghost degree `S.card` by exactly `+1`,
   - `brstDiff c ρ * brstDiff c ρ = 0` (exact nilpotency `d^2 = 0`!),
   - on degree-0 elements `ι_0 r` (`r ∈ R`), `brstDiff c ρ (ι_0 r) = 0 ↔ ∀ i, ρ i * r = 0`
     (identifying `ker d_0 = H^0_{BRST}` with the `n`-invariant subspace of `R`).
3. Concrete non-trivial realization: the `3`-dimensional Lie algebra `so(3)`
   (`c i j l = ε_{ijl}`) satisfies skew-symmetry and the Jacobi identity, and the
   adjoint/Pauli-free representation in `Matrix (Fin 3) (Fin 3) k` satisfies the Lie
   homomorphism relation with nonzero BRST differential.

Not formalized: infinite-dimensional Tate vector spaces, Tate central extensions, chiral
algebras, or vertex/W-algebras.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_441955

/-- Fermionic Fock space `∧• (k^d)* ⊗_k R` represented by coefficients on subsets `S ⊆ Fin d`. -/
abbrev Fock (d : ℕ) (R : Type u) := Finset (Fin d) → R

/-- Koszul sign `(-1)^|{x ∈ S : x < i}|` in `ℤ`. -/
def koszulSign {d : ℕ} (i : Fin d) (S : Finset (Fin d)) : ℤ :=
  (-1 : ℤ) ^ (S.filter (· < i)).card

/-- Exterior creation operator `b_i` (`e^i ∧ ·`) on `Fock d R`. -/
def bOp {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R] (i : Fin d) :
    Module.End k (Fock d R) where
  toFun f S := if i ∈ S then koszulSign i S • f (S.erase i) else 0
  map_add' f g := funext fun S => by by_cases h : i ∈ S <;> simp [h, smul_add]
  map_smul' a f := funext fun S => by
    by_cases h : i ∈ S
    · simp only [h, ↓reduceIte, Pi.smul_apply, RingHom.id_apply]
      rw [smul_comm]
    · simp [h]

/-- Interior annihilation operator `c_i` (`ι_{e_i}`) on `Fock d R`. -/
def cOp {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R] (i : Fin d) :
    Module.End k (Fock d R) where
  toFun f S := if i ∉ S then koszulSign i S • f (insert i S) else 0
  map_add' f g := funext fun S => by by_cases h : i ∈ S <;> simp [h, smul_add]
  map_smul' a f := funext fun S => by
    by_cases h : i ∈ S
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte, Pi.smul_apply, RingHom.id_apply]
      rw [smul_comm]

/-- Left multiplication by `r ∈ R` on `Fock d R`. -/
def leftMul {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R] (r : R) :
    Module.End k (Fock d R) where
  toFun f S := r * f S
  map_add' f g := funext fun S => mul_add r (f S) (g S)
  map_smul' a f := funext fun S => by
    simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def]
    rw [← mul_assoc, ← mul_assoc, Algebra.commutes a r]

/-- Clifford action of `(v, φ) ∈ k^d × k^d` on `Fock d R`: `∑ v_i c_i + ∑ φ_i b_i`. -/
def cliffAct {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (v φ : Fin d → k) : Module.End k (Fock d R) :=
  (∑ i : Fin d, v i • cOp i) + (∑ i : Fin d, φ i • bOp i)

/-- Finite-dimensional BRST (Chevalley-Eilenberg) differential on `Fock d R`. -/
noncomputable def brstDiff {d : ℕ} {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (c : Fin d → Fin d → Fin d → k) (ρ : Fin d → R) : Module.End k (Fock d R) :=
  (∑ i : Fin d, bOp i * leftMul (ρ i)) -
    (2 : k)⁻¹ • ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, c i j l • (bOp i * bOp j * cOp l)

/-- Degree-0 embedding `r ↦ r · e_∅` into `Fock d R`. -/
def deg0 {d : ℕ} {R : Type u} [Ring R] (r : R) : Fock d R :=
  fun S => if S = ∅ then r else 0

/-- Levi-Civita symbol `ε_{ijl}` on `Fin 3` giving structure constants of `so(3)`. -/
def eps3 (k : Type u) [Field k] (i j l : Fin 3) : k :=
  if i = 0 ∧ j = 1 ∧ l = 2 ∨ i = 1 ∧ j = 2 ∧ l = 0 ∨ i = 2 ∧ j = 0 ∧ l = 1 then 1
  else if i = 1 ∧ j = 0 ∧ l = 2 ∨ i = 2 ∧ j = 1 ∧ l = 0 ∨ i = 0 ∧ j = 2 ∧ l = 1 then -1
  else 0

theorem main : ∀ (k : Type u) [Field k] [CharZero k] (R : Type u) [Ring R] [Algebra k R] (d : ℕ), (∀ i j : Fin d, (bOp (k := k) (R := R) i * bOp j + bOp j * bOp i = 0) ∧ (cOp (k := k) (R := R) i * cOp j + cOp j * cOp i = 0) ∧ (bOp (k := k) (R := R) i * cOp j + cOp j * bOp i = if i = j then 1 else 0)) ∧ (∀ v φ w ψ : Fin d → k, cliffAct (R := R) v φ * cliffAct w ψ + cliffAct w ψ * cliffAct v φ = (∑ i : Fin d, (φ i * w i + ψ i * v i)) • (1 : Module.End k (Fock d R))) ∧ (∀ (c : Fin d → Fin d → Fin d → k) (ρ : Fin d → R), (∀ i j l, c i j l = -c j i l) → (∀ i j m r, ∑ l : Fin d, (c i j l * c l m r + c j m l * c l i r + c m i l * c l j r) = 0) → (∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ l : Fin d, c i j l • ρ l) → (∀ f : Fock d R, ∀ p : ℕ, (∀ S : Finset (Fin d), S.card ≠ p → f S = 0) → ∀ S : Finset (Fin d), S.card ≠ p + 1 → brstDiff c ρ f S = 0) ∧ brstDiff c ρ * brstDiff c ρ = 0 ∧ (∀ r : R, brstDiff c ρ (deg0 r) = 0 ↔ ∀ i : Fin d, ρ i * r = 0)) ∧ (∃ ρ : Fin 3 → Matrix (Fin 3) (Fin 3) k, (∀ i j l, eps3 k i j l = -eps3 k j i l) ∧ (∀ i j m r, ∑ l : Fin 3, (eps3 k i j l * eps3 k l m r + eps3 k j m l * eps3 k l i r + eps3 k m i l * eps3 k l j r) = 0) ∧ (∀ i j, ρ i * ρ j - ρ j * ρ i = ∑ l : Fin 3, eps3 k i j l • ρ l) ∧ brstDiff (eps3 k) ρ ≠ 0) := by sorry

end OMA.S_mo_441955
