import OMAStatements.S_mo_8706

open scoped TensorProduct
open Finsupp

namespace OMA.S_mo_8706

noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup P] [Module ℂ P]

private lemma mono_ext {a b : ((ℤ →₀ M) ⊗[ℂ] (ℤ →₀ N)) →ₗ[ℂ] P}
    (h : ∀ (i j : ℤ) (m : M) (n : N),
      a (single i m ⊗ₜ[ℂ] single j n) = b (single i m ⊗ₜ[ℂ] single j n)) :
    a = b := by
  apply TensorProduct.ext'
  intro u v
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | single i m =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | single j n => exact h i j m n

private lemma shift_single (i : ℤ) (m : M) :
    shift M (single i m) = single (i + 1) m := by
  simp [shift]

private lemma graphT_single (f : M →ₗ[ℂ] M) (i : ℤ) (m : M) :
    graphT f (single i m) = single i (f m) - (i : ℂ) • single (i - 1) m := by
  rw [graphT, Finsupp.lsum_single]
  rfl

private def joinPowers (M N : Type) [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] :
    ((ℤ →₀ M) ⊗[ℂ] (ℤ →₀ N)) →ₗ[ℂ] (ℤ →₀ (M ⊗[ℂ] N)) :=
  lmapDomain (M ⊗[ℂ] N) ℂ (fun p : ℤ × ℤ => p.1 + p.2) ∘ₗ
    (finsuppTensorFinsupp ℂ ℂ M N ℤ ℤ).toLinearMap

private lemma join_single (i j : ℤ) (m : M) (n : N) :
    joinPowers M N (single i m ⊗ₜ[ℂ] single j n) = single (i + j) (m ⊗ₜ[ℂ] n) := by
  simp [joinPowers]

private lemma join_surjective : Function.Surjective (joinPowers M N) := by
  have h : Function.Surjective (fun p : ℤ × ℤ => p.1 + p.2) :=
    fun k => ⟨(0, k), zero_add k⟩
  exact (Finsupp.mapDomain_surjective h).comp (finsuppTensorFinsupp ℂ ℂ M N ℤ ℤ).surjective

-- 两个平移若相等，非空支撑中第一坐标最大的项就会产生矛盾。
private lemma no_period {V : Type} [AddCommGroup V] (z : ℤ × ℤ →₀ V)
    (h : mapDomain (fun p => (p.1 + 1, p.2)) z =
         mapDomain (fun p => (p.1, p.2 + 1)) z) : z = 0 := by
  by_contra hz
  obtain ⟨⟨i, j⟩, hp, hmax⟩ := z.support.exists_max_image Prod.fst
    (Finsupp.support_nonempty_iff.mpr hz)
  have hl : Function.Injective (fun p : ℤ × ℤ => (p.1 + 1, p.2)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa using e
  have hr : Function.Injective (fun p : ℤ × ℤ => (p.1, p.2 + 1)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simpa using e
  have he : z (i, j) = z (i + 1, j - 1) := by
    rw [← Finsupp.mapDomain_apply hl z (i, j), h, ← Finsupp.mapDomain_apply hr z (i + 1, j - 1)]
    simp
  have hp' := Finsupp.mem_support_iff.mp hp
  rw [he] at hp'
  have hk : i + 1 ≤ i := hmax (i + 1, j - 1) (Finsupp.mem_support_iff.mpr hp')
  omega

private lemma diff_injective :
    Function.Injective ⇑((shift M).rTensor (ℤ →₀ N) - (shift N).lTensor (ℤ →₀ M)) := by
  let E := (finsuppTensorFinsupp ℂ ℂ M N ℤ ℤ).toLinearMap
  have hl : E ∘ₗ (shift M).rTensor (ℤ →₀ N) =
      lmapDomain (M ⊗[ℂ] N) ℂ (fun p : ℤ × ℤ => (p.1 + 1, p.2)) ∘ₗ E := by
    apply mono_ext
    intro i j m n
    simp [E, shift_single]
  have hr : E ∘ₗ (shift N).lTensor (ℤ →₀ M) =
      lmapDomain (M ⊗[ℂ] N) ℂ (fun p : ℤ × ℤ => (p.1, p.2 + 1)) ∘ₗ E := by
    apply mono_ext
    intro i j m n
    simp [E, shift_single]
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  apply (finsuppTensorFinsupp ℂ ℂ M N ℤ ℤ).injective
  rw [map_zero]
  apply no_period
  rw [LinearMap.sub_apply, sub_eq_zero] at hz
  exact (LinearMap.congr_fun hl z).symm.trans
    ((congrArg E hz).trans (LinearMap.congr_fun hr z))

private lemma join_left :
    joinPowers M N ∘ₗ (shift M).rTensor (ℤ →₀ N) =
      shift (M ⊗[ℂ] N) ∘ₗ joinPowers M N := by
  apply mono_ext
  intro i j m n
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, shift_single, join_single,
    add_right_comm i 1 j]

private lemma join_right :
    joinPowers M N ∘ₗ (shift N).lTensor (ℤ →₀ M) =
      shift (M ⊗[ℂ] N) ∘ₗ joinPowers M N := by
  apply mono_ext
  intro i j m n
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, shift_single, join_single,
    add_assoc]

-- 沿总次数不变的直线移动。负次幂需要反向使用同一关系。
private lemma slide {A : Type} (F : ℤ → ℤ → A)
    (step : ∀ a b, F (a + 1) b = F a (b + 1)) (i j : ℤ) :
    F i j = F 0 (i + j) := by
  induction i using Int.induction_on generalizing j with
  | zero => rw [zero_add]
  | succ k ih =>
    rw [step, ih, show (k : ℤ) + (j + 1) = k + 1 + j by omega]
  | pred k ih =>
    have e : F (-(k : ℤ) - 1) j = F (-(k : ℤ)) (j - 1) := by
      simpa using (step (-(k : ℤ) - 1) (j - 1)).symm
    rw [e, ih, show -(k : ℤ) + (j - 1) = -k - 1 + j by omega]

private lemma join_kernel :
    LinearMap.ker (joinPowers M N) =
      LinearMap.range ((shift M).rTensor (ℤ →₀ N) - (shift N).lTensor (ℤ →₀ M)) := by
  let D := (shift M).rTensor (ℤ →₀ N) - (shift N).lTensor (ℤ →₀ M)
  let Q := (LinearMap.range D).mkQ
  let S := (finsuppTensorFinsupp ℂ ℂ M N ℤ ℤ).symm.toLinearMap ∘ₗ
    lmapDomain (M ⊗[ℂ] N) ℂ (fun k : ℤ => (0, k))
  have hs (k : ℤ) (m : M) (n : N) :
      S (single k (m ⊗ₜ[ℂ] n)) = single (0 : ℤ) m ⊗ₜ[ℂ] single k n := by
    simp [S]
  have hQ : Q = Q ∘ₗ S ∘ₗ joinPowers M N := by
    apply mono_ext
    intro i j m n
    simp only [LinearMap.comp_apply, join_single, hs]
    refine slide (fun a b => Q (single a m ⊗ₜ[ℂ] single b n)) ?_ i j
    intro a b
    apply (Submodule.Quotient.eq (LinearMap.range D)).mpr
    refine ⟨single a m ⊗ₜ[ℂ] single b n, ?_⟩
    simp [D, shift_single]
  apply le_antisymm
  · intro x hx
    have hx' := LinearMap.mem_ker.mp hx
    have hz : Q x = 0 := by
      rw [hQ, LinearMap.comp_apply, LinearMap.comp_apply, hx', map_zero, map_zero]
    have hm : x ∈ LinearMap.ker (LinearMap.range D).mkQ := LinearMap.mem_ker.mpr hz
    rw [Submodule.ker_mkQ] at hm
    exact hm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun (join_left.trans join_right.symm) x

private lemma join_coordinate (f : M →ₗ[ℂ] M) (g : N →ₗ[ℂ] N) :
    joinPowers M N ∘ₗ boxSum (graphT f) (graphT g) =
      graphT (boxSum f g) ∘ₗ joinPowers M N := by
  apply mono_ext
  intro i j m n
  simp only [LinearMap.comp_apply, boxSum, LinearMap.add_apply, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, graphT_single, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_sub, map_smul,
    join_single, Finsupp.single_add, Int.cast_add, add_smul,
    show i - 1 + j = i + j - 1 by omega, show i + (j - 1) = i + j - 1 by omega]
  abel

private lemma join_euler (f : M →ₗ[ℂ] M) (g : N →ₗ[ℂ] N) :
    joinPowers M N ∘ₗ boxSum (shift M ∘ₗ graphT f) (shift N ∘ₗ graphT g) =
      (shift (M ⊗[ℂ] N) ∘ₗ graphT (boxSum f g)) ∘ₗ joinPowers M N := by
  have h₁ (z) := LinearMap.congr_fun (join_left (M := M) (N := N)) z
  have h₂ (z) := LinearMap.congr_fun (join_right (M := M) (N := N)) z
  have ht (z) := LinearMap.congr_fun (join_coordinate f g) z
  simp only [LinearMap.comp_apply] at h₁ h₂ ht
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, ← ht]
  simp only [boxSum, LinearMap.add_apply,
    LinearMap.rTensor_comp_apply, LinearMap.lTensor_comp_apply, map_add, h₁, h₂]

end

end OMA.S_mo_8706

open OMA.S_mo_8706

theorem OMA.solution : type_of% @OMA.S_mo_8706.main := by
  intro M N _ _ _ _
  let D := (shift M).rTensor (ℤ →₀ N) - (shift N).lTensor (ℤ →₀ M)
  let e := (Submodule.quotEquivOfEq _ _ (join_kernel (M := M) (N := N)).symm).trans
    ((joinPowers M N).quotKerEquivOfSurjective join_surjective)
  have he : e.toLinearMap ∘ₗ (LinearMap.range D).mkQ = joinPowers M N := by
    apply LinearMap.ext
    intro x
    rfl
  refine ⟨diff_injective, e, ?_⟩
  dsimp only
  rw [he]
  exact ⟨join_single, join_left, join_right, fun f g => ⟨join_coordinate f g, join_euler f g⟩⟩
