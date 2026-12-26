import Mathlib

/-!
# Centralizers of completely reducible subgroups and a non-reductive counterexample

Source: https://mathoverflow.net/q/387368
- Question body: discusses completely reducible (`G`-cr) and irreducible (`G`-ir) subgroups
  `Γ ⊂ G(k)` of a connected reductive group `G` and their centralizers `C_Γ` (citing
  Bate-Martin-Röhrle, Proposition 3.12, on reductivity of `C_Γ^0`).

Conventions:
- For any field `k`, finite-dimensional vector space `V` (modeled as `Fin n → k`), and subgroup
  `Γ ≤ Matrix.GeneralLinearGroup (Fin n) k`, we define the centralizer algebra
  `centAlg k Γ := {A : Matrix (Fin n) (Fin n) k | ∀ g ∈ Γ, A * g.val = g.val * A}` and the
  centralizer subgroup `centGrp k Γ := {h : GL (Fin n) k | ∀ g ∈ Γ, h * g = g * h}`.
- We prove:
  1. `centAlg k Γ` is a `k`-subalgebra of `Matrix (Fin n) (Fin n) k` whose group of units is
     canonically isomorphic to `centGrp k Γ`.
  2. Schur's lemma (`G`-ir case for `G = GL_n`): if `Γ` acts irreducibly on `Fin n → k`
     (i.e. `n ≥ 1` and the only `Γ`-invariant subspaces are `⊥` and `⊤`), then every nonzero
     element of `centAlg k Γ` is invertible (so `centAlg k Γ` is a division ring); if moreover
     `IsAlgClosed k`, then `centAlg k Γ = k • 1` and `centGrp k Γ = kˣ • 1` (isomorphic to `kˣ`).
  3. Completely reducible multiplicity-free case (`G`-cr in `GL_n` over an algebraically closed
     field): if `Fin n → k` decomposes as a direct sum of `m` pairwise non-isomorphic irreducible
     `Γ`-submodules `W_i`, then `centAlg k Γ ≃ₐ[k] (Fin m → k)` and `centGrp k Γ ≃* (Fin m → kˣ)`
     (a split torus, in particular commutative and reductive, with `dim_k centAlg k Γ = m`).
  4. Negative contrast (non-`GL₂`-cr unipotent subgroup): for `Γ = {[[1, a], [0, 1]] | a ∈ k}`,
     `Γ` stabilizes `span {e₀}` with no `Γ`-invariant complement, and `centGrp k Γ` consists of
     all `[[λ, b], [0, λ]]` (`λ ∈ kˣ, b ∈ k`), containing the non-trivial normal unipotent
     subgroup `{[[1, b], [0, 1]]}` (so `C_Γ` is not reductive).
- Not stated: the isotypic `GL_m` case, BMR Proposition 3.12 for arbitrary connected reductive
  groups `G` in good characteristic, or the non-connected component group `C_Γ / C_Γ^0`.

Credit: @yhay81
-/

namespace OMA.S_mo_387368

/-- Centralizer subalgebra `End_Γ(k^n)` inside `M_n(k)`. -/
def centAlg (k : Type) [Field k] {n : ℕ}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    Subalgebra k (Matrix (Fin n) (Fin n) k) where
  carrier := {A | ∀ g ∈ Γ, A * g.val = g.val * A}
  mul_mem' {A B} hA hB g hg := by
    rw [mul_assoc, hB g hg, ← mul_assoc, hA g hg, mul_assoc]
  one_mem' _ _ := by simp
  add_mem' {A B} hA hB g hg := by
    rw [add_mul, mul_add, hA g hg, hB g hg]
  zero_mem' _ _ := by simp
  algebraMap_mem' r g _ := by
    simp [Algebra.algebraMap_eq_smul_one]

/-- Centralizer subgroup `C_Γ = {h ∈ GL_n(k) | ∀ g ∈ Γ, h g = g h}`. -/
def centGrp (k : Type) [Field k] {n : ℕ}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) k) where
  carrier := {h | ∀ g ∈ Γ, h * g = g * h}
  mul_mem' {a b} ha hb g hg := by
    rw [mul_assoc, hb g hg, ← mul_assoc, ha g hg, mul_assoc]
  one_mem' _ _ := by simp
  inv_mem' {a} ha g hg := by
    have h := congr_arg (fun x => a⁻¹ * x * a⁻¹) (ha g hg)
    simp only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] at h
    exact h.symm

/-- Predicate that a subspace `W ≤ k^n` is `Γ`-invariant. -/
def IsGammaInv {k : Type} [Field k] {n : ℕ}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
    (W : Submodule k (Fin n → k)) : Prop :=
  ∀ g ∈ Γ, ∀ v ∈ W, g.val.mulVec v ∈ W

/-- Predicate that a subspace `W` is irreducible under `Γ`. -/
def IsGammaIrred {k : Type} [Field k] {n : ℕ}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
    (W : Submodule k (Fin n → k)) : Prop :=
  W ≠ ⊥ ∧ IsGammaInv Γ W ∧ ∀ U : Submodule k (Fin n → k), U ≤ W → IsGammaInv Γ U → U = ⊥ ∨ U = W

/-- The unipotent subgroup `U = {[[1, a], [0, 1]] | a ∈ k} ≤ GL₂(k)`. -/
def unipSubgrp (k : Type) [Field k] : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := {g | g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  one_mem' := by simp
  inv_mem' {a} ha := by
    have h1 := congr_fun (congr_fun a.val_inv 0) 0
    have h2 := congr_fun (congr_fun a.val_inv 1) 0
    have h3 := congr_fun (congr_fun a.val_inv 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ha.1, ha.2.1, ha.2.2,
      one_mul, zero_mul, zero_add, ite_true, one_ne_zero, ite_false] at h1 h2 h3
    rw [h2, mul_zero, add_zero] at h1
    exact ⟨h1, h2, h3⟩

/-- Units of `centAlg`, Schur's lemma, multiplicity-free torus centralizer, isotypic `M_m`/`GL_m`
centralizer, and the non-`GL₂`-cr unipotent centralizer contrast. -/
theorem main : (∀ (k : Type) [Field k] (n : ℕ) (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)), Nonempty ((centAlg k Γ)ˣ ≃* centGrp k Γ) ∧ (IsGammaIrred Γ ⊤ → (∀ A ∈ centAlg k Γ, A ≠ 0 → IsUnit A) ∧ (IsAlgClosed k → (∀ A ∈ centAlg k Γ, ∃ c : k, A = c • 1) ∧ Nonempty (centGrp k Γ ≃* kˣ)))) ∧ (∀ (k : Type) [Field k] [IsAlgClosed k] (n m : ℕ) (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) (W : Fin m → Submodule k (Fin n → k)) (hW : ∀ i, IsGammaIrred Γ (W i)), iSupIndep W → (⨆ i, W i) = ⊤ → (∀ i j, i ≠ j → ¬ ∃ f : W i ≃ₗ[k] W j, ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ) (v : W i), (f ⟨g.val.mulVec v.val, (hW i).2.1 g hg v.val v.prop⟩).val = g.val.mulVec (f v).val) → Nonempty (centAlg k Γ ≃ₐ[k] (Fin m → k)) ∧ Nonempty (centGrp k Γ ≃* (Fin m → kˣ))) ∧ (∀ (k : Type) [Field k], (∃ L : Submodule k (Fin 2 → k), L ≠ ⊥ ∧ L ≠ ⊤ ∧ IsGammaInv (unipSubgrp k) L ∧ ¬ ∃ M : Submodule k (Fin 2 → k), IsGammaInv (unipSubgrp k) M ∧ IsCompl L M) ∧ (∀ h : Matrix.GeneralLinearGroup (Fin 2) k, h ∈ centGrp k (unipSubgrp k) ↔ h.val 0 0 = h.val 1 1 ∧ h.val 1 0 = 0) ∧ (unipSubgrp k ≤ centGrp k (unipSubgrp k))) := by sorry

end OMA.S_mo_387368
