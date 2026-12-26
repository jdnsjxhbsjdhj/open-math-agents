import OMAStatements.S_mo_223936
import Mathlib

open scoped TensorProduct
open OMA.S_mo_223936

universe u

private def relLift {A M N Q : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] [AddCommGroup Q]
    (f : M →ₗ[ℤ] N →ₗ[ℤ] Q)
    (hbal : ∀ (a : A) (m : M) (n : N), f (MulOpposite.op a • m) n = f m (a • n)) :
    RelTensor A M N →ₗ[ℤ] Q :=
  Submodule.liftQ (balSub A M N) (TensorProduct.lift f) (by
    rw [balSub, Submodule.span_le]
    rintro x ⟨a, m, n, rfl⟩
    rw [SetLike.mem_coe]
    change (TensorProduct.lift f) ((MulOpposite.op a • m) ⊗ₜ[ℤ] n - m ⊗ₜ[ℤ] (a • n)) = 0
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hbal, sub_self])

private def mkQ {A M N : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] : M ⊗[ℤ] N →+ RelTensor A M N :=
  (Submodule.mkQ (balSub A M N)).toAddMonoidHom

private theorem relTmul_add_left {A M N : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] (m₁ m₂ : M) (n : N) :
    relTmul (A := A) (m₁ + m₂) n = relTmul m₁ n + relTmul m₂ n := by
  change mkQ ((m₁ + m₂) ⊗ₜ[ℤ] n) = mkQ (m₁ ⊗ₜ[ℤ] n) + mkQ (m₂ ⊗ₜ[ℤ] n)
  rw [TensorProduct.add_tmul (R := ℤ), map_add]

private theorem relTmul_add_right {A M N : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] (m : M) (n₁ n₂ : N) :
    relTmul (A := A) m (n₁ + n₂) = relTmul m n₁ + relTmul m n₂ := by
  change mkQ (m ⊗ₜ[ℤ] (n₁ + n₂)) = mkQ (m ⊗ₜ[ℤ] n₁) + mkQ (m ⊗ₜ[ℤ] n₂)
  rw [TensorProduct.tmul_add (R := ℤ), map_add]

private theorem relTmul_zsmul_left {A M N : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] (z : ℤ) (m : M) (n : N) :
    relTmul (A := A) (z • m) n = z • relTmul m n := by
  change mkQ ((z • m) ⊗ₜ[ℤ] n) = z • mkQ (m ⊗ₜ[ℤ] n)
  rw [← TensorProduct.smul_tmul', map_zsmul]

private theorem relTmul_zsmul_right {A M N : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] (z : ℤ) (m : M) (n : N) :
    relTmul (A := A) m (z • n) = z • relTmul m n := by
  change mkQ (m ⊗ₜ[ℤ] (z • n)) = z • mkQ (m ⊗ₜ[ℤ] n)
  rw [TensorProduct.tmul_smul, map_zsmul]

private theorem relTmul_zero_left {A M N : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] (n : N) :
    relTmul (A := A) (0 : M) n = 0 := by
  change mkQ ((0 : M) ⊗ₜ[ℤ] n) = 0; rw [TensorProduct.zero_tmul, map_zero]

private theorem relTmul_zero_right {A M N : Type u} [Ring A] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] (m : M) :
    relTmul (A := A) m (0 : N) = 0 := by
  change mkQ (m ⊗ₜ[ℤ] (0 : N)) = 0; rw [TensorProduct.tmul_zero, map_zero]

private def leftActionHom {A R M N : Type u} [Ring A] [Ring R] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module R M] [SMulCommClass R Aᵐᵒᵖ M] [AddCommGroup N] [Module A N] (r : R) :
    RelTensor A M N →ₗ[ℤ] RelTensor A M N :=
  relLift
    { toFun := fun m =>
        { toFun := fun n => relTmul (r • m) n
          map_add' := fun n₁ n₂ => relTmul_add_right (r • m) n₁ n₂
          map_smul' := fun z n => relTmul_zsmul_right z (r • m) n }
      map_add' := fun m₁ m₂ => by
        apply LinearMap.ext; intro n
        change relTmul (r • (m₁ + m₂)) n = relTmul (r • m₁) n + relTmul (r • m₂) n
        rw [smul_add, relTmul_add_left]
      map_smul' := fun z m => by
        apply LinearMap.ext; intro n
        change relTmul (r • (z • m)) n = z • relTmul (r • m) n
        rw [smul_comm r z m, relTmul_zsmul_left] }
    (fun a m n => by
      change relTmul (r • (MulOpposite.op a • m)) n = relTmul (r • m) (a • n)
      rw [smul_comm r (MulOpposite.op a) m]
      exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, r • m, n, rfl⟩))

private def leftModule {A R M N : Type u} [Ring A] [Ring R] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module R M] [SMulCommClass R Aᵐᵒᵖ M] [AddCommGroup N] [Module A N] :
    Module R (RelTensor A M N) where
  smul r x := leftActionHom r x
  one_smul x := by
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change leftActionHom (1 : R) (mkQ 0) = mkQ 0
      rw [map_zero, map_zero]
    | add a b ha hb =>
      change leftActionHom (1 : R) (mkQ (a + b)) = mkQ (a + b)
      rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
    | tmul m n =>
      change relTmul ((1 : R) • m) n = relTmul m n
      rw [one_smul]
  mul_smul r s x := by
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change leftActionHom (r * s) (mkQ 0) = leftActionHom r (leftActionHom s (mkQ 0))
      rw [map_zero, map_zero, map_zero, map_zero]
    | add a b ha hb =>
      change leftActionHom (r * s) (mkQ (a + b)) = leftActionHom r (leftActionHom s (mkQ (a + b)))
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb
    | tmul m n =>
      change relTmul ((r * s) • m) n = relTmul (r • (s • m)) n
      rw [mul_smul]
  smul_zero r := map_zero (leftActionHom r)
  smul_add r x y := map_add (leftActionHom r) x y
  add_smul r s x := by
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change leftActionHom (r + s) (mkQ 0) = leftActionHom r (mkQ 0) + leftActionHom s (mkQ 0)
      rw [map_zero, map_zero, map_zero, map_zero, add_zero]
    | add a b ha hb =>
      change leftActionHom (r + s) (mkQ (a + b)) =
        leftActionHom r (mkQ (a + b)) + leftActionHom s (mkQ (a + b))
      rw [map_add, map_add, map_add, map_add]
      change leftActionHom (r + s) (mkQ a) + leftActionHom (r + s) (mkQ b) =
        (leftActionHom r (mkQ a) + leftActionHom r (mkQ b)) +
        (leftActionHom s (mkQ a) + leftActionHom s (mkQ b))
      have ha' : leftActionHom (r + s) (mkQ a) = leftActionHom r (mkQ a) + leftActionHom s (mkQ a) := ha
      have hb' : leftActionHom (r + s) (mkQ b) = leftActionHom r (mkQ b) + leftActionHom s (mkQ b) := hb
      rw [ha', hb']; abel
    | tmul m n =>
      change relTmul ((r + s) • m) n = relTmul (r • m) n + relTmul (s • m) n
      rw [add_smul, relTmul_add_left]
  zero_smul x := by
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change leftActionHom (0 : R) (mkQ 0) = 0
      rw [map_zero, map_zero]
    | add a b ha hb =>
      change leftActionHom (0 : R) (mkQ (a + b)) = 0
      rw [map_add, map_add, show leftActionHom (0 : R) (mkQ a) = 0 from ha,
        show leftActionHom (0 : R) (mkQ b) = 0 from hb, add_zero]
    | tmul m n =>
      change relTmul ((0 : R) • m) n = 0
      rw [zero_smul, relTmul_zero_left]

private def rightActionHom {A S M N : Type u} [Ring A] [Ring S] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] [Module S N] [SMulCommClass A S N] (s : S) :
    RelTensor A M N →ₗ[ℤ] RelTensor A M N :=
  relLift
    { toFun := fun m =>
        { toFun := fun n => relTmul m (s • n)
          map_add' := fun n₁ n₂ => by rw [smul_add, relTmul_add_right]
          map_smul' := fun z n => by
            dsimp only [RingHom.id_apply]
            change relTmul m (s • (z • n)) = z • relTmul m (s • n)
            rw [smul_comm s z n, relTmul_zsmul_right] }
      map_add' := fun m₁ m₂ => by
        apply LinearMap.ext; intro n; exact relTmul_add_left m₁ m₂ (s • n)
      map_smul' := fun z m => by
        apply LinearMap.ext; intro n; exact relTmul_zsmul_left z m (s • n) }
    (fun a m n => by
      change relTmul (MulOpposite.op a • m) (s • n) = relTmul m (s • (a • n))
      rw [← smul_comm a s n]
      exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, m, s • n, rfl⟩))

private def rightModule {A S M N : Type u} [Ring A] [Ring S] [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module A N] [Module S N] [SMulCommClass A S N] :
    Module S (RelTensor A M N) where
  smul s x := rightActionHom s x
  one_smul x := by
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change rightActionHom (1 : S) (mkQ 0) = mkQ 0
      rw [map_zero, map_zero]
    | add a b ha hb =>
      change rightActionHom (1 : S) (mkQ (a + b)) = mkQ (a + b)
      rw [map_add, map_add]; exact congrArg₂ (· + ·) ha hb
    | tmul m n =>
      change relTmul m ((1 : S) • n) = relTmul m n
      rw [one_smul]
  mul_smul r s x := by
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change rightActionHom (r * s) (mkQ 0) = rightActionHom r (rightActionHom s (mkQ 0))
      rw [map_zero, map_zero, map_zero, map_zero]
    | add a b ha hb =>
      change rightActionHom (r * s) (mkQ (a + b)) = rightActionHom r (rightActionHom s (mkQ (a + b)))
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb
    | tmul m n =>
      change relTmul m ((r * s) • n) = relTmul m (r • (s • n))
      rw [mul_smul]
  smul_zero s := map_zero (rightActionHom s)
  smul_add s x y := map_add (rightActionHom s) x y
  add_smul r s x := by
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change rightActionHom (r + s) (mkQ 0) = rightActionHom r (mkQ 0) + rightActionHom s (mkQ 0)
      rw [map_zero, map_zero, map_zero, map_zero, add_zero]
    | add a b ha hb =>
      change rightActionHom (r + s) (mkQ (a + b)) =
        rightActionHom r (mkQ (a + b)) + rightActionHom s (mkQ (a + b))
      rw [map_add, map_add, map_add, map_add]
      have ha' : rightActionHom (r + s) (mkQ a) = rightActionHom r (mkQ a) + rightActionHom s (mkQ a) := ha
      have hb' : rightActionHom (r + s) (mkQ b) = rightActionHom r (mkQ b) + rightActionHom s (mkQ b) := hb
      rw [ha', hb']; abel
    | tmul m n =>
      change relTmul m ((r + s) • n) = relTmul m (r • n) + relTmul m (s • n)
      rw [add_smul, relTmul_add_right]
  zero_smul x := by
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change rightActionHom (0 : S) (mkQ 0) = 0
      rw [map_zero, map_zero]
    | add a b ha hb =>
      change rightActionHom (0 : S) (mkQ (a + b)) = 0
      rw [map_add, map_add, show rightActionHom (0 : S) (mkQ a) = 0 from ha,
        show rightActionHom (0 : S) (mkQ b) = 0 from hb, add_zero]
    | tmul m n =>
      change relTmul m ((0 : S) • n) = 0
      rw [zero_smul, relTmul_zero_right]

theorem OMA.solution : type_of% @OMA.S_mo_223936.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A A' A'' M N _ _ _ _ _ _ _ _ _ _ _
    refine ⟨leftModule, rightModule, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    intro a' a'' x
    induction x using Submodule.Quotient.induction_on with | _ t =>
    induction t using TensorProduct.induction_on with
    | zero =>
      change leftActionHom a' (rightActionHom a'' (mkQ 0)) =
        rightActionHom a'' (leftActionHom a' (mkQ 0))
      rw [map_zero, map_zero, map_zero, map_zero]
    | add a b ha hb =>
      change leftActionHom a' (rightActionHom a'' (mkQ (a + b))) =
        rightActionHom a'' (leftActionHom a' (mkQ (a + b)))
      rw [map_add, map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb
    | tmul m n => rfl
  · intro A A' M _ _ _ _ _ _
    let fLin : RelTensor A M A →ₗ[ℤ] M :=
      relLift
        { toFun := fun m =>
            { toFun := fun a => MulOpposite.op a • m
              map_add' := fun a b => by simp [MulOpposite.op_add, add_smul]
              map_smul' := fun z a => by
                dsimp only [RingHom.id_apply]
                change MulOpposite.op (z • a) • m = z • (MulOpposite.op a • m)
                rw [zsmul_eq_mul, MulOpposite.op_mul,
                  show MulOpposite.op a * MulOpposite.op (z : A) = MulOpposite.op ((z : A) * a) from
                    (MulOpposite.op_mul (z : A) a).symm,
                  Int.cast_comm z a, MulOpposite.op_mul, mul_smul,
                  show MulOpposite.op (z : A) = (z : Aᵐᵒᵖ) from rfl, Int.cast_smul_eq_zsmul] }
          map_add' := fun m₁ m₂ => by ext a; simp [smul_add]
          map_smul' := fun z m => by ext a; simp [smul_comm (MulOpposite.op a) z m] }
        (fun a m b => by
          change MulOpposite.op b • (MulOpposite.op a • m) = MulOpposite.op (a * b) • m
          rw [← mul_smul, ← MulOpposite.op_mul])
    let g : M → RelTensor A M A := fun m => relTmul m 1
    refine ⟨fLin.toAddMonoidHom, Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩, fun a' m a => ⟨?_, rfl⟩⟩
    · intro x
      induction x using Submodule.Quotient.induction_on with | _ t =>
      induction t using TensorProduct.induction_on with
      | zero =>
        change g (fLin (mkQ 0)) = mkQ 0
        rw [map_zero, map_zero]; exact relTmul_zero_left 1
      | add p q hp hq =>
        change g (fLin (mkQ (p + q))) = mkQ (p + q)
        rw [map_add, map_add]
        exact (relTmul_add_left _ _ 1).trans (congrArg₂ (· + ·) hp hq)
      | tmul m a =>
        change relTmul (MulOpposite.op a • m) 1 = relTmul m a
        have h := (Submodule.Quotient.eq (balSub A M A)).mpr (Submodule.subset_span ⟨a, m, (1 : A), rfl⟩)
        simpa [relTmul, smul_eq_mul, mul_one] using h
    · intro m
      change MulOpposite.op (1 : A) • m = m
      simp
    · change MulOpposite.op a • (a' • m) = a' • (MulOpposite.op a • m)
      exact (smul_comm a' (MulOpposite.op a) m).symm
  · intro A A'' N _ _ _ _ _ _
    let fLin : RelTensor A A N →ₗ[ℤ] N :=
      relLift
        { toFun := fun a =>
            { toFun := fun n => a • n
              map_add' := fun n₁ n₂ => smul_add a n₁ n₂
              map_smul' := fun z n => smul_comm a z n }
          map_add' := fun a b => by ext n; simp [add_smul]
          map_smul' := fun z a => by
            ext n; dsimp only [RingHom.id_apply, LinearMap.smul_apply]
            change (z • a) • n = z • (a • n)
            rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul] }
        (fun a b n => by
          change (b * a) • n = b • (a • n)
          rw [mul_smul])
    let g : N → RelTensor A A N := fun n => relTmul 1 n
    refine ⟨fLin.toAddMonoidHom, Function.bijective_iff_has_inverse.mpr ⟨g, ?_, ?_⟩, fun a'' a n => ⟨?_, rfl⟩⟩
    · intro x
      induction x using Submodule.Quotient.induction_on with | _ t =>
      induction t using TensorProduct.induction_on with
      | zero =>
        change g (fLin (mkQ 0)) = mkQ 0
        rw [map_zero, map_zero]; exact relTmul_zero_right 1
      | add p q hp hq =>
        change g (fLin (mkQ (p + q))) = mkQ (p + q)
        rw [map_add, map_add]
        exact (relTmul_add_right 1 _ _).trans (congrArg₂ (· + ·) hp hq)
      | tmul a n =>
        change relTmul 1 (a • n) = relTmul a n
        have h := (Submodule.Quotient.eq (balSub A A N)).mpr (Submodule.subset_span ⟨a, (1 : A), n, rfl⟩)
        have h1 : MulOpposite.op a • (1 : A) = a := by change (1 : A) * a = a; exact one_mul a
        rw [h1] at h
        exact h.symm
    · intro n
      change (1 : A) • n = n
      exact one_smul A n
    · change a • (a'' • n) = a'' • (a • n)
      exact smul_comm a a'' n
  · intro A B M N P _ _ _ _ _ _ _ _ _ _
    let instR : Module Bᵐᵒᵖ (RelTensor A M N) := rightModule
    let instL : Module A (RelTensor B N P) := leftModule
    letI := instR
    letI := instL
    let fwdMap (p : P) : RelTensor A M N →ₗ[ℤ] RelTensor A M (RelTensor B N P) :=
      relLift
        { toFun := fun m =>
            { toFun := fun n => relTmul m (relTmul n p)
              map_add' := fun n₁ n₂ => by rw [relTmul_add_left, relTmul_add_right]
              map_smul' := fun z n => by
                dsimp only [RingHom.id_apply]
                rw [relTmul_zsmul_left, relTmul_zsmul_right] }
          map_add' := fun m₁ m₂ => by
            apply LinearMap.ext; intro n; exact relTmul_add_left m₁ m₂ (relTmul n p)
          map_smul' := fun z m => by
            apply LinearMap.ext; intro n; exact relTmul_zsmul_left z m (relTmul n p) }
        (fun a m n => (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, m, relTmul n p, rfl⟩))
    let fwdInner : P →ₗ[ℤ] RelTensor A M N →ₗ[ℤ] RelTensor A M (RelTensor B N P) :=
      { toFun := fwdMap
        map_add' := fun p₁ p₂ => by
          apply LinearMap.ext; intro x
          induction x using Submodule.Quotient.induction_on with | _ t =>
          induction t using TensorProduct.induction_on with
          | zero =>
            change fwdMap (p₁ + p₂) (mkQ 0) = fwdMap p₁ (mkQ 0) + fwdMap p₂ (mkQ 0)
            rw [map_zero, map_zero, map_zero, map_zero, add_zero]
          | add u v hu hv =>
            change fwdMap (p₁ + p₂) (mkQ (u + v)) = fwdMap p₁ (mkQ (u + v)) + fwdMap p₂ (mkQ (u + v))
            rw [map_add, map_add, map_add, map_add]
            have hu' : fwdMap (p₁ + p₂) (mkQ u) = fwdMap p₁ (mkQ u) + fwdMap p₂ (mkQ u) := hu
            have hv' : fwdMap (p₁ + p₂) (mkQ v) = fwdMap p₁ (mkQ v) + fwdMap p₂ (mkQ v) := hv
            rw [hu', hv']; abel
          | tmul m n =>
            change relTmul m (relTmul n (p₁ + p₂)) = relTmul m (relTmul n p₁) + relTmul m (relTmul n p₂)
            rw [relTmul_add_right, relTmul_add_right]
        map_smul' := fun z p => by
          apply LinearMap.ext; intro x
          induction x using Submodule.Quotient.induction_on with | _ t =>
          induction t using TensorProduct.induction_on with
          | zero =>
            change fwdMap (z • p) (mkQ 0) = z • fwdMap p (mkQ 0)
            rw [map_zero, map_zero, map_zero, smul_zero]
          | add u v hu hv =>
            change fwdMap (z • p) (mkQ (u + v)) = z • fwdMap p (mkQ (u + v))
            rw [map_add, map_add, map_add, smul_add]
            have hu' : fwdMap (z • p) (mkQ u) = z • fwdMap p (mkQ u) := hu
            have hv' : fwdMap (z • p) (mkQ v) = z • fwdMap p (mkQ v) := hv
            rw [hu', hv']
          | tmul m n =>
            change relTmul m (relTmul n (z • p)) = z • relTmul m (relTmul n p)
            rw [relTmul_zsmul_right, relTmul_zsmul_right] }
    let fwd : RelTensor B (RelTensor A M N) P →ₗ[ℤ] RelTensor A M (RelTensor B N P) :=
      relLift (LinearMap.flip fwdInner) (fun b x p => by
        induction x using Submodule.Quotient.induction_on with | _ t =>
        induction t using TensorProduct.induction_on with
        | zero =>
          change fwdMap p (rightActionHom (MulOpposite.op b) (mkQ 0)) = fwdMap (b • p) (mkQ 0)
          rw [map_zero, map_zero, map_zero, map_zero]
        | add u v hu hv =>
          change fwdMap p (rightActionHom (MulOpposite.op b) (mkQ (u + v))) = fwdMap (b • p) (mkQ (u + v))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu hv
        | tmul m n =>
          change relTmul m (relTmul (MulOpposite.op b • n) p) = relTmul m (relTmul n (b • p))
          congr 1
          exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨b, n, p, rfl⟩))
    let invMap (m : M) : RelTensor B N P →ₗ[ℤ] RelTensor B (RelTensor A M N) P :=
      relLift
        { toFun := fun n =>
            { toFun := fun p => relTmul (relTmul m n) p
              map_add' := fun p₁ p₂ => relTmul_add_right (relTmul m n) p₁ p₂
              map_smul' := fun z p => relTmul_zsmul_right z (relTmul m n) p }
          map_add' := fun n₁ n₂ => by
            apply LinearMap.ext; intro p
            change relTmul (relTmul m (n₁ + n₂)) p = relTmul (relTmul m n₁) p + relTmul (relTmul m n₂) p
            rw [relTmul_add_right, relTmul_add_left]
          map_smul' := fun z n => by
            apply LinearMap.ext; intro p
            change relTmul (relTmul m (z • n)) p = z • relTmul (relTmul m n) p
            rw [relTmul_zsmul_right, relTmul_zsmul_left] }
        (fun b n p => (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨b, relTmul m n, p, rfl⟩))
    let invInner : M →ₗ[ℤ] RelTensor B N P →ₗ[ℤ] RelTensor B (RelTensor A M N) P :=
      { toFun := invMap
        map_add' := fun m₁ m₂ => by
          apply LinearMap.ext; intro y
          induction y using Submodule.Quotient.induction_on with | _ t =>
          induction t using TensorProduct.induction_on with
          | zero =>
            change invMap (m₁ + m₂) (mkQ 0) = invMap m₁ (mkQ 0) + invMap m₂ (mkQ 0)
            rw [map_zero, map_zero, map_zero, map_zero, add_zero]
          | add u v hu hv =>
            change invMap (m₁ + m₂) (mkQ (u + v)) = invMap m₁ (mkQ (u + v)) + invMap m₂ (mkQ (u + v))
            rw [map_add, map_add, map_add, map_add]
            have hu' : invMap (m₁ + m₂) (mkQ u) = invMap m₁ (mkQ u) + invMap m₂ (mkQ u) := hu
            have hv' : invMap (m₁ + m₂) (mkQ v) = invMap m₁ (mkQ v) + invMap m₂ (mkQ v) := hv
            rw [hu', hv']; abel
          | tmul n p =>
            change relTmul (relTmul (m₁ + m₂) n) p = relTmul (relTmul m₁ n) p + relTmul (relTmul m₂ n) p
            rw [relTmul_add_left, relTmul_add_left]
        map_smul' := fun z m => by
          apply LinearMap.ext; intro y
          induction y using Submodule.Quotient.induction_on with | _ t =>
          induction t using TensorProduct.induction_on with
          | zero =>
            change invMap (z • m) (mkQ 0) = z • invMap m (mkQ 0)
            rw [map_zero, map_zero, map_zero, smul_zero]
          | add u v hu hv =>
            change invMap (z • m) (mkQ (u + v)) = z • invMap m (mkQ (u + v))
            rw [map_add, map_add, map_add, smul_add]
            have hu' : invMap (z • m) (mkQ u) = z • invMap m (mkQ u) := hu
            have hv' : invMap (z • m) (mkQ v) = z • invMap m (mkQ v) := hv
            rw [hu', hv']
          | tmul n p =>
            change relTmul (relTmul (z • m) n) p = z • relTmul (relTmul m n) p
            rw [relTmul_zsmul_left, relTmul_zsmul_left] }
    let inv : RelTensor A M (RelTensor B N P) →ₗ[ℤ] RelTensor B (RelTensor A M N) P :=
      relLift invInner (fun a m y => by
        induction y using Submodule.Quotient.induction_on with | _ t =>
        induction t using TensorProduct.induction_on with
        | zero =>
          change invMap (MulOpposite.op a • m) (mkQ 0) = invMap m (leftActionHom a (mkQ 0))
          rw [map_zero, map_zero, map_zero, map_zero]
        | add u v hu hv =>
          change invMap (MulOpposite.op a • m) (mkQ (u + v)) = invMap m (leftActionHom a (mkQ (u + v)))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hu hv
        | tmul n p =>
          change relTmul (relTmul (MulOpposite.op a • m) n) p = relTmul (relTmul m (a • n)) p
          congr 1
          exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, m, n, rfl⟩))
    refine ⟨instR, instL, fun _ _ _ => rfl, fun _ _ _ => rfl, {
      toFun := fwd
      invFun := inv
      map_add' := fwd.map_add'
      left_inv := fun z => by
        induction z using Submodule.Quotient.induction_on with | _ t =>
        induction t using TensorProduct.induction_on with
        | zero =>
          change inv (fwd (mkQ 0)) = mkQ 0
          rw [map_zero, map_zero, map_zero]
        | add u v hu hv =>
          change inv (fwd (mkQ (u + v))) = mkQ (u + v)
          rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hu hv
        | tmul x p =>
          induction x using Submodule.Quotient.induction_on with | _ s =>
          induction s using TensorProduct.induction_on with
          | zero =>
            change inv (fwd (relTmul (mkQ 0) p)) = relTmul (mkQ 0) p
            rw [map_zero, relTmul_zero_left, map_zero, map_zero]
          | add u v hu hv =>
            change inv (fwd (relTmul (mkQ (u + v)) p)) = relTmul (mkQ (u + v)) p
            rw [map_add, relTmul_add_left, map_add, map_add]
            exact congrArg₂ (· + ·) hu hv
          | tmul m n => rfl
      right_inv := fun z => by
        induction z using Submodule.Quotient.induction_on with | _ t =>
        induction t using TensorProduct.induction_on with
        | zero =>
          change fwd (inv (mkQ 0)) = mkQ 0
          rw [map_zero, map_zero, map_zero]
        | add u v hu hv =>
          change fwd (inv (mkQ (u + v))) = mkQ (u + v)
          rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hu hv
        | tmul m y =>
          induction y using Submodule.Quotient.induction_on with | _ s =>
          induction s using TensorProduct.induction_on with
          | zero =>
            change fwd (inv (relTmul m (mkQ 0))) = relTmul m (mkQ 0)
            rw [map_zero, relTmul_zero_right, map_zero, map_zero]
          | add u v hu hv =>
            change fwd (inv (relTmul m (mkQ (u + v)))) = relTmul m (mkQ (u + v))
            rw [map_add, relTmul_add_right, map_add, map_add]
            exact congrArg₂ (· + ·) hu hv
          | tmul n p => rfl }, fun _ _ _ => rfl⟩
  · intro A M N _ _ _ _ _
    exact ⟨(balSub A M N).mkQ.toAddMonoidHom, Submodule.mkQ_surjective _, fun _ _ => rfl⟩
