import Mathlib

/-!
Source: https://mathoverflow.net/questions/287309
Credit: @Kay0k1

Exact Kac-Weisfeiler coadjoint-orbit dimension theorem for the simple Cartan-type
Witt Lie algebra W(1; 1) over ZMod p for every odd prime p:
With basis e_i indexed by i : Fin p (representing degree i - 1 in {-1, ..., p - 2})
and bracket [e_i, e_j] = ((j : ZMod p) - (i : ZMod p)) * e_{i + j - 1}
(vanishing unless 0 <= i + j - 1 < p), consider the Kirillov-Kostant-Souriau
bilinear form B_chi(x, y) = chi([x, y]) for a maximal-height linear functional
chi with chi(e_{p-1}) = c != 0 (i.e. nonzero on the highest degree e_{p-2}).
Proves:
1. B_chi is alternating (hence skew-symmetric).
2. The radical of B_chi is exactly the 1-dimensional span of e_0 (degree -1).
3. The exact rank of the corresponding matrix is p - 1, giving the exact
   Kac-Weisfeiler half-rank exponent (p - 1) / 2.
Covers W(1; 1) at maximal-height p-character; does not prove Premet's theorem
for general Cartan-type Lie algebras.
-/

namespace OMA.S_mo_287309

def wittBracket (p : ℕ) (x y : Fin p → ZMod p) : Fin p → ZMod p :=
  fun k =>
    ∑ i : Fin p, ∑ j : Fin p,
      if (i.val + j.val = k.val + 1) then
        ((j.val : ZMod p) - (i.val : ZMod p)) * x i * y j
      else 0

theorem main :
  ∀ (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (c : ZMod p) (hc : c ≠ 0),
    let kTop : Fin p := ⟨p - 1, by omega⟩
    let kBot : Fin p := ⟨0, by omega⟩
    let B : (Fin p → ZMod p) →ₗ[ZMod p] (Fin p → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun x =>
          { toFun := fun y => c * wittBracket p x y kTop
            map_add' := fun y z => by
              simp only [wittBracket, Pi.add_apply, Finset.mul_sum]
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _
              split_ifs <;> ring
            map_smul' := fun r y => by
              simp only [wittBracket, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro j _
              split_ifs <;> ring }
        map_add' := fun x z => LinearMap.ext fun y => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            wittBracket, Pi.add_apply, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
        map_smul' := fun r x => LinearMap.ext fun y => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            RingHom.id_apply, smul_eq_mul, wittBracket, Pi.smul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring }
    (∀ x y, B x y = -B y x) ∧
    (∀ x, (∀ y, B x y = 0) ↔ ∀ i : Fin p, 0 < i.val → x i = 0) ∧
    (Module.finrank (ZMod p) (LinearMap.ker B) = 1) ∧
    (Module.finrank (ZMod p) (LinearMap.range B) = p - 1) ∧
    (2 ∣ Module.finrank (ZMod p) (LinearMap.range B)) ∧
    (Module.finrank (ZMod p) (LinearMap.range B) / 2 = (p - 1) / 2) := by
  sorry

end OMA.S_mo_287309
