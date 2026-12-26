import Mathlib

/-!
# Cartan geometries modeled on quaternionic projective space `ℍℙ^m`: `sp(m+1)` and `sp(m, 1)`

Source: https://mathoverflow.net/questions/277959
- Question body: Asks for a description of Cartan geometries modeled on quaternionic projective
  space `ℍℙ^m`, and how positive-curvature quaternionic-Kähler `4m`-manifolds relate to them.
- Comments [2], [1], [1]: Distinguish the Riemannian isometric model `Sp(m+1)/(Sp(m)×Sp(1))`
  (and its hyperbolic dual `Sp(m, 1)/(Sp(m)×Sp(1))`) from the larger quaternionic projective
  linear group `PGL(m+1, ℍ)` (`SL(m+1, ℍ)`).

Formalized as exact self-contained theorems using `Quaternion ℝ`:
1. The compact symplectic Lie algebra `spQ n = {A ∈ M_n(ℍ) | ∀ i j, star (A j i) = -A i j}`
   is closed under addition, real scalar multiplication, and the matrix commutator `[A, B]`,
   and has exact real dimension `Module.finrank ℝ (spQ n) = n * (2 * n + 1)`.
2. The indefinite symplectic Lie algebra `spPQ m` (`sp(m, 1)`) defined by
   `∀ i j, (signM m i * signM m j) • star (A j i) = -A i j` (with `signM m i = 1` for `i < m`
   and `-1` at `i = m`) is closed under the matrix commutator `[A, B]`, admits the exact
   Cartan `ℤ_2`-decomposition `spPQ m = kPart ⊕ pPart` (`[k, k] ⊆ k`, `[k, p] ⊆ p`,
   `[p, p] ⊆ k`), and satisfies:
   - `Module.finrank ℝ (kPart m) = m * (2 * m + 1) + 3` (`≅ sp(m) ⊕ sp(1)`),
   - `Module.finrank ℝ (pPart m) = 4 * m` (`= dim_ℝ ℍℙ^m`),
   - `Module.finrank ℝ (spPQ m) = (m + 1) * (2 * m + 3) = dim sp(m+1)`,
   - `Module.finrank ℝ (spQ (m + 1)) - (Module.finrank ℝ (spQ m) + Module.finrank ℝ (spQ 1)) = 4 * m`.
3. Comparison with the larger projective Lie algebra `sl(m+1, ℍ)` (real dimension
   `4 * (m + 1)^2 - 1`): for all `m : ℕ`, `4 * (m + 1)^2 - 1 - (m + 1) * (2 * m + 3) = m * (2 * m + 3)`,
   which is strictly positive for every `m ≥ 1` (so `Sp(m+1) ⊊ SL(m+1, ℍ)` strictly).

Not formalized: principal-bundle Cartan connections, curvature/torsion forms, or
Salamon-LeBrun theorems on positive-curvature quaternionic-Kähler manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_277959

/-- Sign vector `(+, ..., +, -)` on `Fin (m + 1)` defining `sp(m, 1)`. -/
def signM (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  if i.1 < m then 1 else -1

/-- Compact quaternionic symplectic Lie algebra `sp(n) ⊂ M_n(ℍ)`. -/
def spQ (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) where
  carrier := {A | ∀ i j, star (A j i) = -A i j}
  zero_mem' := by simp
  add_mem' ha hb i j := by simp [ha i j, hb i j, add_comm]
  smul_mem' c A ha i j := by
    have hst : star (c • A j i) = c • star (A j i) := by
      change (star (c • A j i) : Quaternion ℝ) = c • star (A j i)
      ext <;> simp
    rw [Matrix.smul_apply, Matrix.smul_apply, hst, ha i j, smul_neg]

/-- Indefinite quaternionic symplectic Lie algebra `sp(m, 1) ⊂ M_{m+1}(ℍ)`. -/
def spPQ (m : ℕ) : Submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) (Quaternion ℝ)) where
  carrier := {A | ∀ i j, (signM m i * signM m j) • star (A j i) = -A i j}
  zero_mem' := by simp
  add_mem' ha hb i j := by
    simp only [Matrix.add_apply, star_add, smul_add, ha i j, hb i j, neg_add]
  smul_mem' c A ha i j := by
    have hst : star (c • A j i) = c • star (A j i) := by
      change (star (c • A j i) : Quaternion ℝ) = c • star (A j i)
      ext <;> simp
    rw [Matrix.smul_apply, Matrix.smul_apply, hst, smul_comm (signM m i * signM m j) c,
      ha i j, smul_neg]

/-- Compact part `k ≅ sp(m) ⊕ sp(1)` (block-diagonal matrices) in `sp(m, 1)`. -/
def kPart (m : ℕ) : Submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) (Quaternion ℝ)) where
  carrier := {A | A ∈ spPQ m ∧ ∀ i j, signM m i ≠ signM m j → A i j = 0}
  zero_mem' := ⟨(spPQ m).zero_mem, fun _ _ _ => rfl⟩
  add_mem' ha hb := ⟨(spPQ m).add_mem ha.1 hb.1, fun i j h => by simp [ha.2 i j h, hb.2 i j h]⟩
  smul_mem' c A ha := ⟨(spPQ m).smul_mem c ha.1, fun i j h => by simp [ha.2 i j h]⟩

/-- Noncompact tangent part `p ≅ ℍ^m` (off-diagonal blocks) in `sp(m, 1)`. -/
def pPart (m : ℕ) : Submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) (Quaternion ℝ)) where
  carrier := {A | A ∈ spPQ m ∧ ∀ i j, signM m i = signM m j → A i j = 0}
  zero_mem' := ⟨(spPQ m).zero_mem, fun _ _ _ => rfl⟩
  add_mem' ha hb := ⟨(spPQ m).add_mem ha.1 hb.1, fun i j h => by simp [ha.2 i j h, hb.2 i j h]⟩
  smul_mem' c A ha := ⟨(spPQ m).smul_mem c ha.1, fun i j h => by simp [ha.2 i j h]⟩

theorem main : (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)), A ∈ spQ n → B ∈ spQ n → A * B - B * A ∈ spQ n) ∧ (∀ n : ℕ, Module.finrank ℝ (spQ n) = n * (2 * n + 1)) ∧ (∀ (m : ℕ) (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) (Quaternion ℝ)), A ∈ spPQ m → B ∈ spPQ m → A * B - B * A ∈ spPQ m) ∧ (∀ (m : ℕ) (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) (Quaternion ℝ)), (A ∈ kPart m → B ∈ kPart m → A * B - B * A ∈ kPart m) ∧ (A ∈ kPart m → B ∈ pPart m → A * B - B * A ∈ pPart m) ∧ (A ∈ pPart m → B ∈ pPart m → A * B - B * A ∈ kPart m)) ∧ (∀ m : ℕ, Module.finrank ℝ (kPart m) = m * (2 * m + 1) + 3 ∧ Module.finrank ℝ (pPart m) = 4 * m ∧ Module.finrank ℝ (spQ (m + 1)) - (Module.finrank ℝ (spQ m) + Module.finrank ℝ (spQ 1)) = 4 * m) ∧ (∀ m : ℕ, 4 * (m + 1) ^ 2 - 1 - (m + 1) * (2 * m + 3) = m * (2 * m + 3) ∧ (1 ≤ m → (m + 1) * (2 * m + 3) < 4 * (m + 1) ^ 2 - 1)) := by sorry

end OMA.S_mo_277959
