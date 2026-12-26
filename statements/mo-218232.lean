import Mathlib

/-!
# Hochschild cohomology of the Kronecker algebra, the Fukaya-Seidel category of a mirror of P^1

Source: https://mathoverflow.net/questions/218232
Credit: @Kay0k1

A m K is the path algebra of the quiver with two vertices and m parallel arrows. For m = 2 its
derived category is the Fukaya-Seidel category of (C^*, z + 1/z), by homological mirror symmetry
for P^1 (external input). We compute HH^0, HH^1 and HH^2 in terms of the Hochschild cochains.
-/

namespace OMA.S_mo_218232

abbrev A (m : ℕ) (K : Type) : Type := (K × K) × (Fin m → K)

variable {m : ℕ} {K : Type} [Field K]

def mul (a b : A m K) : A m K :=
  ((a.1.1 * b.1.1, a.1.2 * b.1.2), fun i => a.1.1 * b.2 i + a.2 i * b.1.2)

def one : A m K := ((1, 1), 0)

def Der (m : ℕ) (K : Type) [Field K] : Submodule K (A m K →ₗ[K] A m K) where
  carrier := {D | ∀ a b, D (mul a b) = mul a (D b) + mul (D a) b}
  zero_mem' := by
    intro a b
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul]
  add_mem' := by
    intro D E hD hE a b
    rw [LinearMap.add_apply, hD a b, hE a b]
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring
  smul_mem' := by
    intro c D hD a b
    rw [LinearMap.smul_apply, hD a b]
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_) <;> simp [mul] <;> ring

def Inner (m : ℕ) (K : Type) [Field K] : Submodule K (Der m K) :=
  Submodule.span K {D : Der m K | ∃ z : A m K, ∀ a, D.1 a = mul z a - mul a z}

instance : AddCommGroup (Der m K) := Submodule.addCommGroup (Der m K)

theorem main :
    ∀ (K : Type) [Field K] (m : ℕ), 0 < m →
      (∀ a b c : A m K, mul (mul a b) c = mul a (mul b c)) ∧
      (∀ a : A m K, mul one a = a ∧ mul a one = a) ∧
      (∀ z : A m K, (∀ a, mul z a = mul a z) ↔ ∃ t : K, z = t • one) ∧
      Module.finrank K (Der m K ⧸ Inner m K) = m ^ 2 - 1 ∧
      (∀ c : A m K →ₗ[K] A m K →ₗ[K] A m K,
        (∀ a b d, mul a (c b d) - c (mul a b) d + c a (mul b d) - mul (c a b) d = 0) →
        ∃ f : A m K →ₗ[K] A m K, ∀ a b, c a b = mul a (f b) - f (mul a b) + mul (f a) b) := by
  sorry

end OMA.S_mo_218232
