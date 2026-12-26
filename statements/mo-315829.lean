import Mathlib

namespace OMA.S_mo_315829

/-!
# Cobordism groups Omega_H^{d+1}(S^1 x BG) and Z_{m/nu} torsion classes for nu | m

Source: https://mathoverflow.net/q/315829 (question body considers a torsion factor Z_m in a
cobordism group Omega_H^d(BG) and a divisor nu | m, asking whether Omega_Spin^{d+1}(S^1 x BG)
contains a derived Z_{m/nu} subclass).

Formalized here are the exact cyclic-group, order-division, and S^1-splitting identities:
(1) exact multiplication-by-nu structure on ZMod m (for m > 0 and nu | m, nu > 0):
    the additive homomorphism phi(x) = nu * x on ZMod m has kernel cardinality exactly nu,
    range cardinality exactly m / nu, and |ker phi| * |range phi| = m, with an explicit
    additive isomorphism (ZMod m).range phi ≃+ ZMod (m / nu);
(2) exact element-order division in any additive group A: if x : A has exact additive order m
    (addOrderOf x = m > 0) and nu | m (nu > 0), then nu • x has exact additive order m / nu
    (generating a Z_{m/nu} subgroup inside A!);
(3) exact S^1-splitting direct sum property: for any abelian groups A (modeling Omega^{d+1}(BG))
    and B (modeling Omega^d(BG)), the short exact sequence 0 -> A -> A x B -> B -> 0 splits,
    and if B contains an element x of order m with nu | m, then A x B contains (0, nu • x) of
    exact order m / nu!

Not formalized: existence of a nontrivial spin-cobordism class in Omega_Spin^{d+1}(S^1 x BG)
constructed geometrically from a given nu in Z_m.

Credit: @yhay81
-/

universe u v

def mulByHom (m ν : ℕ) : ZMod m →+ ZMod m where
  toFun x := (ν : ZMod m) * x
  map_zero' := mul_zero _
  map_add' x y := mul_add _ x y

theorem main : (∀ (m ν : ℕ), 0 < m → 0 < ν → ν ∣ m → let φ := mulByHom m ν; Nat.card φ.ker = ν ∧ Nat.card φ.range = m / ν ∧ Nat.card φ.ker * Nat.card φ.range = m ∧ Nonempty (φ.range ≃+ ZMod (m / ν))) ∧ (∀ (A : Type u) [AddCommGroup A] (x : A) (m ν : ℕ), 0 < m → 0 < ν → ν ∣ m → addOrderOf x = m → addOrderOf (ν • x) = m / ν) ∧ (∀ (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] (x : B) (m ν : ℕ), 0 < m → 0 < ν → ν ∣ m → addOrderOf x = m → addOrderOf (((0 : A), ν • x) : A × B) = m / ν) := by sorry

end OMA.S_mo_315829
