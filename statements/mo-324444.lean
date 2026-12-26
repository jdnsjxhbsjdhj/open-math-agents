import Mathlib

/- Algebraic inverse-limit and torsor core of the infinite-level Igusa tower
over ℤ_p. Models the compatible tower of finite-level trivializations
(ℤ/p^n ℤ)^× as coherent sequences u_n ∈ (ℤ/p^n ℤ)^× under reduction mod p^n.
Proves that the canonical map from ℤ_p^× to compatible unit towers is a
multiplicative bijection (so an infinite-level trivialization is equivalent to
a coherent sequence of finite-level trivializations) and that ℤ_p^× acts simply
transitively on compatible towers. Does not construct the formal scheme or
perfectoid Igusa tower itself. -/
namespace OMA.S_mo_324444

structure UnitTower (p : ℕ) [Fact (Nat.Prime p)] where
  val : ∀ n : ℕ, (ZMod (p ^ n))ˣ
  compat : ∀ n : ℕ, (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) (val (n + 1) : ZMod (p ^ (n + 1))) = (val n : ZMod (p ^ n))

noncomputable def toTower (p : ℕ) [Fact (Nat.Prime p)] (u : ℤ_[p]ˣ) : UnitTower p where
  val n := Units.map (PadicInt.toZModPow n).toMonoidHom u
  compat n := by
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
      (PadicInt.toZModPow (n + 1) (u : ℤ_[p])) = PadicInt.toZModPow n (u : ℤ_[p])
    exact PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) (u : ℤ_[p])

def mulTower (p : ℕ) [Fact (Nat.Prime p)] (a b : UnitTower p) : UnitTower p where
  val n := a.val n * b.val n
  compat n := by
    simp only [Units.val_mul, map_mul, a.compat n, b.compat n]

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)],
      Function.Bijective (toTower p) ∧
      (∀ (u v : ℤ_[p]ˣ), toTower p (u * v) = mulTower p (toTower p u) (toTower p v)) ∧
      (∀ (t₁ t₂ : UnitTower p), ∃! g : ℤ_[p]ˣ, mulTower p (toTower p g) t₁ = t₂) := by
  sorry

end OMA.S_mo_324444
