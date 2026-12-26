import OMAStatements.S_mo_258910

open OMA.S_mo_258910

namespace OMA.P258910

open Polynomial

variable {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem pow_inter (α : M →ₗ[R] N) (c : N →ₗ[R] M) (n : ℕ) (x : M) :
    α (((c ∘ₗ α) ^ n) x) = ((α ∘ₗ c) ^ n) (α x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

theorem inter (α : M →ₗ[R] N) (c : N →ₗ[R] M) (P : R[X]) (x : M) :
    α (aeval (c ∘ₗ α) P x) = aeval (α ∘ₗ c) P (α x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, pow_inter]

theorem dec {L : Type} [AddCommGroup L] [Module R L] (φ : Module.End R L) (Q : R[X]) (x : L) :
    aeval φ Q x = φ (aeval φ Q.divX x) + Q.coeff 0 • x := by
  have h : aeval φ (X * Q.divX + C (Q.coeff 0)) x = aeval φ Q x := by rw [X_mul_divX_add]
  rw [← h, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply]

theorem dec' {L : Type} [AddCommGroup L] [Module R L] (φ : Module.End R L) (Q : R[X]) (x : L) :
    aeval φ Q x = aeval φ Q.divX (φ x) + Q.coeff 0 • x := by
  have h : aeval φ (Q.divX * X + C (Q.coeff 0)) x = aeval φ Q x := by rw [divX_mul_X_add]
  rw [← h, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply]

theorem comm_apply {L : Type} [AddCommGroup L] [Module R L] (φ : Module.End R L) (P1 P2 : R[X]) (x : L) :
    aeval φ P1 (aeval φ P2 x) = aeval φ P2 (aeval φ P1 x) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]

theorem link_iso (α : M →ₗ[R] N) (c : N →ₗ[R] M) (Q : R[X]) (hQ : IsUnit (Q.coeff 0)) :
    ∃ e : LinearMap.ker (aeval (c ∘ₗ α) Q) ≃ₗ[R] LinearMap.ker (aeval (α ∘ₗ c) Q),
      (∀ x, (e x : N) = α x) ∧ (∀ y, (c ∘ₗ α) (e.symm y : M) = c y) := by
  have hmap : ∀ x ∈ LinearMap.ker (aeval (c ∘ₗ α) Q), α x ∈ LinearMap.ker (aeval (α ∘ₗ c) Q) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← inter, hx, map_zero]
  have hinj : Function.Injective (α.restrict hmap) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : α (x : M) = 0 := congrArg Subtype.val hx
    have hx2 := x.2
    rw [LinearMap.mem_ker, dec'] at hx2
    have hf : (c ∘ₗ α) (x : M) = 0 := by rw [LinearMap.comp_apply, h0, map_zero]
    rw [hf, map_zero, zero_add] at hx2
    exact Subtype.ext (hQ.smul_eq_zero.1 hx2)
  have hsurj : Function.Surjective (α.restrict hmap) := by
    intro y
    obtain ⟨u, hu⟩ := hQ
    have hy : aeval (α ∘ₗ c) Q (y : N) = 0 := LinearMap.mem_ker.1 y.2
    have h1 : (α ∘ₗ c) (aeval (α ∘ₗ c) Q.divX (y : N)) = -((u : R) • (y : N)) := by
      have h := dec (α ∘ₗ c) Q (y : N)
      rw [hy, ← hu] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have hz : (α ∘ₗ c) (-(((u⁻¹ : Rˣ) : R) • aeval (α ∘ₗ c) Q.divX (y : N))) = (y : N) := by
      rw [map_neg, map_smul, h1, smul_neg, neg_neg, smul_smul, Units.inv_mul, one_smul]
    have hk : aeval (α ∘ₗ c) Q (-(((u⁻¹ : Rˣ) : R) • aeval (α ∘ₗ c) Q.divX (y : N))) = 0 := by
      rw [map_neg, map_smul, comm_apply, hy, map_zero, smul_zero, neg_zero]
    have hmem : c (-(((u⁻¹ : Rˣ) : R) • aeval (α ∘ₗ c) Q.divX (y : N))) ∈
        LinearMap.ker (aeval (c ∘ₗ α) Q) := by
      rw [LinearMap.mem_ker, ← inter c α, hk, map_zero]
    exact ⟨⟨_, hmem⟩, Subtype.ext hz⟩
  refine ⟨LinearEquiv.ofBijective (α.restrict hmap) ⟨hinj, hsurj⟩, fun x => rfl, fun y => ?_⟩
  have h := congrArg Subtype.val
    ((LinearEquiv.ofBijective (α.restrict hmap) ⟨hinj, hsurj⟩).apply_symm_apply y)
  exact congrArg c h

theorem det_comm (m n : ℕ) (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    (1 - (X : R[X]) • (B * A).map C).det = (1 - (X : R[X]) • (A * B).map C).det := by
  have h := Matrix.det_one_sub_mul_comm ((X : R[X]) • B.map C) (A.map C)
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul] at h
  exact h

end OMA.P258910

theorem OMA.solution : type_of% @OMA.S_mo_258910.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ M N _ _ _ _ α c Q hQ
    exact OMA.P258910.link_iso α c Q hQ
  · intro R _ m n A B
    exact OMA.P258910.det_comm m n A B
  · intro R _ M _ _ U Q1 Q2 h
    exact ⟨Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime U h,
      Polynomial.disjoint_ker_aeval_of_isCoprime U h⟩
