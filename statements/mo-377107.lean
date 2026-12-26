import Mathlib.Init

/-!
# Whither Kronecker's Jugendtraum?

Source: https://mathoverflow.net/questions/377107

Partial formalization capturing the conceptual reason why the multiplicative
torus `𝔾_m` (roots of unity) produces abelian Galois extensions of `ℚ`:
for every modulus `n ≥ 1`, the multiplicative unit group `(ℤ/nℤ)ˣ` (the
automorphism group of the `n`-torsion subgroup of the torus) is commutative,
and any group admitting an injective homomorphism into `(ℤ/nℤ)ˣ` (in
particular, the Galois group of the `n`-th cyclotomic extension) must be
abelian.
-/

namespace OMA.S_mo_377107

/-- Elements of `(ℤ/nℤ)ˣ` represented as natural numbers `< n` coprime to `n`. -/
structure UnitMod (n : Nat) where
  val : Nat
  lt : val < n
  coprime : Nat.gcd val n = 1

/-- Multiplication in `(ℤ/nℤ)ˣ`. -/
def UnitMod.mul {n : Nat} (a b : UnitMod n) : UnitMod n :=
  ⟨(a.val * b.val) % n,
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.lt),
    by
      rw [← Nat.gcd_rec n (a.val * b.val), Nat.gcd_comm]
      exact Nat.Coprime.mul_left a.coprime b.coprime⟩

/-- Identity element `1` in `(ℤ/nℤ)ˣ` for `n > 1`. -/
def UnitMod.one {n : Nat} (hn : 1 < n) : UnitMod n :=
  ⟨1, hn, Nat.gcd_one_left n⟩

/-- Abstract group structure. -/
structure Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

theorem main :
    (∀ (n : Nat) (a b : UnitMod n), UnitMod.mul a b = UnitMod.mul b a) ∧
    (∀ (n : Nat) (a b c : UnitMod n),
      UnitMod.mul (UnitMod.mul a b) c = UnitMod.mul a (UnitMod.mul b c)) ∧
    (∀ (n : Nat) (hn : 1 < n) (a : UnitMod n),
      UnitMod.mul (UnitMod.one hn) a = a ∧ UnitMod.mul a (UnitMod.one hn) = a) ∧
    (∀ (n : Nat) (G : Type) (g : Grp G) (φ : G → UnitMod n),
      (∀ x y, φ (g.mul x y) = UnitMod.mul (φ x) (φ y)) →
      (∀ x y, φ x = φ y → x = y) →
      ∀ x y : G, g.mul x y = g.mul y x) := by
  sorry

end OMA.S_mo_377107
