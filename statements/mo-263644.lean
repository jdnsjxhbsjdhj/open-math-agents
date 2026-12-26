import Mathlib

/-!
Source: https://mathoverflow.net/questions/263644
Credit: @Kay0k1

Tits quadratic form classification underlying Gabriel's theorem for
representation-finite hereditary (in particular 1-Gorenstein) quiver algebras:
(1) Type A_{n+1} (all n): exact sum-of-squares formula and strict positive definiteness;
(2) Type D_{m+4} (all m): exact sum-of-squares formula and strict positive definiteness;
(3) Type E_6: exact sum-of-squares formula and strict positive definiteness;
(4) Affine obstructions: nonzero positive isotropic vectors for tilde-D_4 and every
    cycle tilde-A_{n+1}.
Covers the quadratic-form ADE core for hereditary 1-Gorenstein quivers; does not
classify arbitrary non-hereditary representation-finite 1-Gorenstein algebras.
-/

namespace OMA.S_mo_263644

open scoped BigOperators

theorem main :
  (∀ (n : ℕ) (v : Fin (n + 1) → ℝ),
    let qA := ∑ i : Fin (n + 1), v i ^ 2 - ∑ i : Fin n, v i.castSucc * v i.succ
    2 * qA = v 0 ^ 2 + ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 + v (Fin.last n) ^ 2 ∧
    (v ≠ 0 → 0 < qA)) ∧
  (∀ (m : ℕ) (v : Fin (m + 4) → ℝ),
    let i0 : Fin (m + 4) := ⟨0, by omega⟩
    let i1 : Fin (m + 4) := ⟨1, by omega⟩
    let i2 : Fin (m + 4) := ⟨2, by omega⟩
    let qD := ∑ i : Fin (m + 4), v i ^ 2 - v i0 * v i2 - v i1 * v i2 -
      ∑ k : Fin (m + 1), v ⟨k.val + 2, by omega⟩ * v ⟨k.val + 3, by omega⟩
    2 * qD = 2 * (v i0 - v i2 / 2) ^ 2 + 2 * (v i1 - v i2 / 2) ^ 2 +
      ∑ k : Fin (m + 1), (v ⟨k.val + 2, by omega⟩ - v ⟨k.val + 3, by omega⟩) ^ 2 +
      v (Fin.last (m + 3)) ^ 2 ∧
    (v ≠ 0 → 0 < qD)) ∧
  (∀ (v : Fin 6 → ℝ),
    let qE6 := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 -
      (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 + v 2 * v 5)
    qE6 = (v 0 - v 1 / 2) ^ 2 + 3 / 4 * (v 1 - 2 / 3 * v 2) ^ 2 +
          (v 4 - v 3 / 2) ^ 2 + 3 / 4 * (v 3 - 2 / 3 * v 2) ^ 2 +
          (v 5 - v 2 / 2) ^ 2 + 1 / 12 * v 2 ^ 2 ∧
    (v ≠ 0 → 0 < qE6)) ∧
  ((let v : Fin 5 → ℝ := ![2, 1, 1, 1, 1]
    (∀ i, 0 < v i) ∧
    ∑ i : Fin 5, v i ^ 2 - (v 0 * v 1 + v 0 * v 2 + v 0 * v 3 + v 0 * v 4) = 0) ∧
   (∀ (n : ℕ),
    let v : Fin (n + 1) → ℝ := fun _ => 1
    ∑ i : Fin (n + 1), v i ^ 2 -
      ∑ i : Fin (n + 1), v i * v ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ = 0)) := by
  sorry

end OMA.S_mo_263644
