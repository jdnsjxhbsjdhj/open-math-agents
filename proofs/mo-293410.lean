import OMAStatements.S_mo_293410

open SymmetricAlgebra
open scoped TensorProduct

namespace OMA.S_mo_293410

noncomputable section

variable {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

-- 截断到零次和一次项，再投影到一次项。
private def linearPart (R Y : Type) [CommRing R] [AddCommGroup Y] [Module R Y] :
    SymmetricAlgebra R Y →ₗ[R] Y := by
  letI : Module Rᵐᵒᵖ Y := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  haveI : IsCentralScalar R Y := ⟨fun _ _ => rfl⟩
  exact (TrivSqZeroExt.sndHom R Y).comp
    (SymmetricAlgebra.lift (TrivSqZeroExt.inrHom R Y)).toLinearMap

private theorem linearPart_ι (y : Y) : linearPart R Y (ι R Y y) = y := by
  simp [linearPart]

-- 将余乘法的两个分量相乘，所得代数自同态把每个生成元加倍。
private def doubling (R Y : Type) [CommRing R] [AddCommGroup Y] [Module R Y] :
    SymmetricAlgebra R Y →ₐ[R] SymmetricAlgebra R Y :=
  (Algebra.TensorProduct.lmul' R).comp (Bialgebra.comulAlgHom R _)

private theorem double_primitive {z : SymmetricAlgebra R Y}
    (h : Coalgebra.comul (R := R) z = z ⊗ₜ[R] 1 + 1 ⊗ₜ[R] z) :
    doubling R Y z = z + z := by
  change Algebra.TensorProduct.lmul' R (Coalgebra.comul (R := R) z) = _
  rw [h, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul]

private theorem monomial_degree {a : SymmetricAlgebra R Y}
    (ha : a ∈ Submonoid.closure (Set.range (ι R Y))) :
    ∃ n : ℕ, doubling R Y a = (2 : R) ^ n • a ∧
      (n = 0 → a = 1) ∧ (n = 1 → a ∈ LinearMap.range (ι R Y)) := by
  induction ha using Submonoid.closure_induction_left with
  | one => exact ⟨0, by simp, fun _ => rfl, by simp⟩
  | mul_left b hb a _ ih =>
    obtain ⟨y, rfl⟩ := hb
    obtain ⟨n, hn, hzero, _⟩ := ih
    refine ⟨n + 1, ?_, by simp, ?_⟩
    · have hy : doubling R Y (ι R Y y) = (2 : R) • ι R Y y := by
        rw [double_primitive (comul_ι R Y y), two_smul]
      rw [map_mul, hy, hn, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']
    · intro h
      rw [hzero (by omega), mul_one]
      exact LinearMap.mem_range_self _ _

private theorem span_monomials (z : SymmetricAlgebra R Y) :
    z ∈ Submodule.span R (Submonoid.closure (Set.range (ι R Y)) :
      Set (SymmetricAlgebra R Y)) := by
  rw [← Algebra.adjoin_eq_span]
  let A := Algebra.adjoin R (Set.range (ι R Y))
  change z ∈ A
  induction z using SymmetricAlgebra.induction with
  | algebraMap r => exact A.algebraMap_mem r
  | ι y => exact Algebra.subset_adjoin ⟨y, rfl⟩
  | mul _ _ ha hb => exact A.mul_mem ha hb
  | add _ _ ha hb => exact A.add_mem ha hb

-- 在 ℚ 上分离特征值，无需假定 R 为整环，也无需为 Y 选基。
private theorem primitive_linear [Algebra ℚ R] {z : SymmetricAlgebra R Y}
    (h : Coalgebra.comul (R := R) z = z ⊗ₜ[R] 1 + 1 ⊗ₜ[R] z) :
    ι R Y (linearPart R Y z) = z := by
  let : Module ℚ (SymmetricAlgebra R Y) :=
    Module.compHom _ (algebraMap ℚ R)
  have := IsScalarTower.of_compHom ℚ R (SymmetricAlgebra R Y)
  let D : Module.End ℚ (SymmetricAlgebra R Y) :=
    (doubling R Y).toLinearMap.restrictScalars ℚ
  let P := ⨆ (q : ℚ) (_ : q ≠ 2), D.eigenspace q
  have split (a : SymmetricAlgebra R Y) : ∃ y : Y, a - ι R Y y ∈ P := by
    induction span_monomials a using Submodule.closure_induction with
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      refine ⟨u + v, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact P.add_mem hu hv
    | smul_mem r b hb =>
      obtain ⟨n, hd, _, h1⟩ := monomial_degree hb
      by_cases hn : n = 1
      · obtain ⟨y, rfl⟩ := h1 hn
        exact ⟨r • y, by simp⟩
      · have hne : (2 : ℚ) ^ n ≠ 2 := by
          intro he
          apply hn
          apply (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
          simpa using he
        refine ⟨0, ?_⟩
        rw [map_zero, sub_zero]
        refine Submodule.mem_iSup_of_mem ((2 : ℚ) ^ n)
          (Submodule.mem_iSup_of_mem hne (Module.End.mem_eigenspace_iff.mpr ?_))
        change doubling R Y (r • b) = algebraMap ℚ R ((2 : ℚ) ^ n) • (r • b)
        rw [map_smul, hd, map_pow, map_ofNat, smul_comm]
  obtain ⟨y, hy⟩ := split z
  have hz : z - ι R Y y ∈ D.eigenspace 2 := by
    apply (D.eigenspace 2).sub_mem
    · rw [Module.End.mem_eigenspace_iff, two_smul]
      exact double_primitive h
    · rw [Module.End.mem_eigenspace_iff, two_smul]
      exact double_primitive (comul_ι R Y y)
  have he := Submodule.disjoint_def.mp (D.eigenspaces_iSupIndep 2) _ hz hy
  rw [sub_eq_zero.mp he, linearPart_ι]

private theorem lift_unique [Algebra ℚ R] (g : X →ₗ[R] SymmetricAlgebra R Y) :
    (∀ x, Coalgebra.comul (R := R) (g x) = g x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g x) ↔
      ∃! f : X →ₗ[R] Y, (ι R Y).comp f = g := by
  constructor
  · intro hg
    refine ⟨(linearPart R Y).comp g, LinearMap.ext fun x => primitive_linear (hg x), ?_⟩
    rintro f rfl
    ext x
    simp [linearPart_ι]
  · rintro ⟨f, rfl, _⟩ x
    exact comul_ι R Y (f x)

private def onSym (f : X →ₗ[R] Y) :
    SymmetricAlgebra R X →ₐc[R] SymmetricAlgebra R Y :=
  BialgHom.ofAlgHom (SymmetricAlgebra.lift ((ι R Y).comp f))
    (by ext x; simp [algebraMapInv_ι])
    (by ext x; simp)

private theorem onSym_ι (f : X →ₗ[R] Y) (x : X) :
    onSym f (ι R X x) = ι R Y (f x) :=
  lift_ι_apply ((ι R Y).comp f) x

private theorem onSym_bijective [Algebra ℚ R] :
    Function.Bijective (onSym (R := R) (X := X) (Y := Y)) := by
  constructor
  · intro f g h
    ext x
    have hx := congrArg (fun F : SymmetricAlgebra R X →ₐc[R] SymmetricAlgebra R Y =>
      linearPart R Y (F (ι R X x))) h
    simpa only [onSym_ι, linearPart_ι] using hx
  · intro F
    let g := F.toLinearMap.comp (ι R X)
    have hg (x : X) : Coalgebra.comul (R := R) (g x) = g x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] g x := by
      change Coalgebra.comul (R := R) (F (ι R X x)) =
        F (ι R X x) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] F (ι R X x)
      rw [← CoalgHomClass.map_comp_comul_apply F, comul_ι, map_add]
      simp
    obtain ⟨f, hf, _⟩ := (lift_unique g).mp hg
    refine ⟨f, BialgHom.coe_toAlgHom_injective ?_⟩
    apply SymmetricAlgebra.algHom_ext
    ext x
    exact (onSym_ι f x).trans (LinearMap.congr_fun hf x)

end
end OMA.S_mo_293410

open OMA.S_mo_293410

theorem OMA.solution : type_of% @OMA.S_mo_293410.main := by
  intro R _ _ X Y _ _ _ _
  exact ⟨lift_unique, ⟨Equiv.ofBijective onSym onSym_bijective, onSym_ι⟩⟩
