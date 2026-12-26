import OMAStatements.S_mo_336616

open OMA.S_mo_336616
open scoped TensorProduct

namespace WeightSplitting

variable {K V U : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]
  {P : ℤ → Set K} {F : Module.End K V} {G : Module.End K U}
  {W : ℤ → Submodule K V} {L : ℤ → Submodule K U}

-- 对广义特征向量沿 F - μ 递降，不要求 F 半单。
private lemma genInduction {μ : K} {x : V} (hx : x ∈ F.maxGenEigenspace μ)
    {Q : V → Prop} (zero : Q 0) (step : ∀ z, Q (F z - μ • z) → Q z) : Q x := by
  obtain ⟨k, hk⟩ := (F.mem_maxGenEigenspace μ x).mp hx
  clear hx
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hk
    exact hk.symm ▸ zero
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply] at hk
    exact step x (ih hk)

private lemma genLift {μ : K} {x : V} (h : F x - μ • x ∈ F.maxGenEigenspace μ) :
    x ∈ F.maxGenEigenspace μ := by
  obtain ⟨k, hk⟩ := (F.mem_maxGenEigenspace μ _).mp h
  refine (F.mem_maxGenEigenspace μ x).mpr ⟨k + 1, ?_⟩
  rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, hk]

-- 非零向量 x 第一次出现的层，其商空间中含有特征值 μ。
private lemma firstWeight (hW : HasPureGraded P F W) {μ : K} {x : V}
    (hx : x ∈ F.maxGenEigenspace μ) (hne : x ≠ 0) :
    ∃ i, μ ∈ P i ∧ ∀ n, x ∈ W n ↔ i ≤ n := by
  obtain ⟨mono, ⟨a, ha⟩, ⟨b, hb⟩, stable, pure⟩ := hW
  let S := {n : ℤ | x ∈ W n}
  have hS : S.Nonempty := ⟨b, show x ∈ W b by rw [hb]; exact Submodule.mem_top⟩
  have low : BddBelow S := by
    refine ⟨a, ?_⟩
    intro n hn
    by_contra! h
    have hz : x ∈ W a := mono h.le hn
    rw [ha, Submodule.mem_bot] at hz
    exact hne hz
  let i := sInf S
  have hi : x ∈ W i := Int.csInf_mem hS low
  have hmin : ∀ n, x ∈ W n ↔ i ≤ n :=
    fun _ => ⟨fun hn => csInf_le low hn, fun hn => mono hn hi⟩
  refine ⟨i, ?_, hmin⟩
  by_contra hμ
  have down : x ∈ W i → x ∈ W (i - 1) := by
    refine genInduction hx (Q := fun y => y ∈ W i → y ∈ W (i - 1))
      (fun _ => (W _).zero_mem) ?_
    intro y ih hy
    by_contra h
    exact hμ (pure i μ y hy h (ih ((W i).sub_mem (stable i y hy) ((W i).smul_mem μ hy))))
  have := (hmin (i - 1)).mp (down hi)
  omega

private lemma independent (sep : ∀ i j μ, μ ∈ P i → μ ∈ P j → i = j)
    (F : Module.End K V) : iSupIndep (weightSpace P F) := by
  intro i
  have hd : Disjoint (P i) (P i)ᶜ := disjoint_compl_right
  refine (F.independent_maxGenEigenspace.disjoint_biSup_biSup hd).mono_right ?_
  refine iSup₂_le fun j hji => ?_
  exact biSup_mono fun μ hμ hi => hji (sep j i μ hμ hi)

private lemma inWeight (F : Module.End K V) {μ : K} {i : ℤ} (hμ : μ ∈ P i) :
    F.maxGenEigenspace μ ≤ weightSpace P F i :=
  le_iSup₂ (f := fun a (_ : a ∈ P i) => F.maxGenEigenspace a) μ hμ

private lemma splitFiltration [IsAlgClosed K] [FiniteDimensional K V]
    (sep : ∀ i j μ, μ ∈ P i → μ ∈ P j → i = j) (hW : HasPureGraded P F W) (n : ℤ) :
    W n = ⨆ i ≤ n, weightSpace P F i := by
  apply le_antisymm
  · have h := Submodule.eq_iSup_inf_genEigenspace ⊤ (hW.2.2.2.1 n)
      F.iSup_maxGenEigenspace_eq_top
    refine h.le.trans (iSup_le fun μ => ?_)
    intro x hx
    by_cases hz : x = 0
    · exact hz.symm ▸ Submodule.zero_mem _
    obtain ⟨i, hμ, hi⟩ := firstWeight hW (μ := μ) hx.2 hz
    have hle : F.maxGenEigenspace μ ≤ ⨆ i ≤ n, weightSpace P F i :=
      le_iSup₂_of_le i ((hi n).mp hx.1) (inWeight F hμ)
    exact hle hx.2
  · refine iSup₂_le fun i hin => iSup₂_le fun μ hμ => ?_
    intro x hx
    by_cases hz : x = 0
    · exact hz.symm ▸ (W n).zero_mem
    obtain ⟨j, hj, hmem⟩ := firstWeight hW (μ := μ) hx hz
    exact (hmem n).mpr ((sep j i μ hj hμ).le.trans hin)

private lemma total [IsAlgClosed K] [FiniteDimensional K V]
    (sep : ∀ i j μ, μ ∈ P i → μ ∈ P j → i = j) (hW : HasPureGraded P F W) :
    (⨆ i, weightSpace P F i) = ⊤ := by
  obtain ⟨b, hb⟩ := hW.2.2.1
  apply top_unique
  rw [← hb, splitFiltration sep hW b]
  exact iSup₂_le fun i _ => le_iSup _ i

private lemma natural (P : ℤ → Set K) (f : V →ₗ[K] U)
    (hf : ∀ x, f (F x) = G (f x)) (i : ℤ) :
    (weightSpace P F i).map f ≤ weightSpace P G i := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup₂_le fun μ hμ => ?_
  intro x hx
  change f x ∈ weightSpace P G i
  apply inWeight G hμ
  refine genInduction hx (Q := fun y => f y ∈ G.maxGenEigenspace μ) ?_ ?_
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y ih
    rw [map_sub, hf, map_smul] at ih
    exact genLift ih

-- 对保分次的映射，像中低权部分的原像可以去掉所有高权分量。
private lemma strictImage {A : ℤ → Submodule K V} {B : ℤ → Submodule K U}
    (spanA : (⨆ i, A i) = ⊤) (indB : iSupIndep B)
    (f : V →ₗ[K] U) (hf : ∀ i, (A i).map f ≤ B i) (n : ℤ) :
    (⨆ i ≤ n, A i).map f = (⨆ i ≤ n, B i) ⊓ LinearMap.range f := by
  have cut (s : Set ℤ) : (⨆ i ∈ s, A i).map f ≤ ⨆ i ∈ s, B i := by
    simp only [Submodule.map_iSup]
    exact iSup₂_mono fun i _ => hf i
  have low : (⨆ i ≤ n, A i).map f ≤ ⨆ i ≤ n, B i := cut (Set.Iic n)
  refine le_antisymm (le_inf low LinearMap.map_le_range) ?_
  have cover : (⊤ : Submodule K V) ≤ (⨆ i ≤ n, A i) ⊔ (⨆ i > n, A i) := by
    rw [← spanA]
    refine iSup_le fun i => ?_
    rcases le_or_gt i n with h | h
    · exact le_sup_of_le_left (le_iSup₂_of_le i h le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le i h le_rfl)
  have disj : Disjoint (⨆ i ≤ n, B i) (⨆ i > n, B i) :=
    indB.disjoint_biSup_biSup (s := Set.Iic n) (t := Set.Ioi n)
      (Set.disjoint_left.mpr fun i h₁ h₂ => not_lt_of_ge (show i ≤ n from h₁) h₂)
  rintro _ ⟨hy, x, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (cover (show x ∈ ⊤ from Submodule.mem_top))
  have hfu := low (Submodule.mem_map_of_mem (f := f) hu)
  have hfv : f v ∈ ⨆ i > n, B i := cut (Set.Ioi n) (Submodule.mem_map_of_mem hv)
  have hz : f v = 0 := by
    apply Submodule.disjoint_def.mp disj _ _ hfv
    rw [map_add] at hy
    simpa only [add_sub_cancel_left] using (⨆ i ≤ n, B i).sub_mem hy hfu
  rw [map_add, hz, add_zero]
  exact Submodule.mem_map_of_mem hu

-- 两次沿广义特征向量递降，处理张量积上的非半单作用。
private lemma tensorGen {μ ν : K} {x : V} {y : U}
    (hx : x ∈ F.maxGenEigenspace μ) (hy : y ∈ G.maxGenEigenspace ν) :
    x ⊗ₜ[K] y ∈ Module.End.maxGenEigenspace (TensorProduct.map F G) (μ * ν) := by
  let E := Module.End.maxGenEigenspace (TensorProduct.map F G) (μ * ν)
  suffices h : ∀ z ∈ G.maxGenEigenspace ν, x ⊗ₜ[K] z ∈ E from h y hy
  refine genInduction hx (Q := fun v => ∀ z ∈ G.maxGenEigenspace ν, v ⊗ₜ[K] z ∈ E) ?_ ?_
  · intro z _
    rw [TensorProduct.zero_tmul]
    exact E.zero_mem
  intro v ih z hz
  refine genInduction hz (Q := fun w => w ∈ G.maxGenEigenspace ν → v ⊗ₜ[K] w ∈ E) ?_ ?_ hz
  · intro _
    rw [TensorProduct.tmul_zero]
    exact E.zero_mem
  intro w hw hmem
  have hgw : G w ∈ G.maxGenEigenspace ν :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl G) ν hmem
  have hd := (G.maxGenEigenspace ν).sub_mem hgw ((G.maxGenEigenspace ν).smul_mem ν hmem)
  apply genLift
  have hid : TensorProduct.map F G (v ⊗ₜ[K] w) - (μ * ν) • (v ⊗ₜ[K] w) =
      (F v - μ • v) ⊗ₜ[K] (G w) + μ • (v ⊗ₜ[K] (G w - ν • w)) := by
    rw [TensorProduct.map_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub, mul_smul,
      sub_add_sub_cancel]
  rw [hid]
  exact E.add_mem (ih (G w) hgw) (E.smul_mem μ (hw hd))

private lemma tensorPiece
    (mult : ∀ i j μ ν, μ ∈ P i → ν ∈ P j → μ * ν ∈ P (i + j))
    (F : Module.End K V) (G : Module.End K U) (i j : ℤ) :
    Submodule.map₂ (TensorProduct.mk K V U) (weightSpace P F i) (weightSpace P G j) ≤
      weightSpace P (TensorProduct.map F G) (i + j) := by
  simp only [weightSpace, Submodule.map₂_iSup_left]
  simp only [Submodule.map₂_iSup_right]
  refine iSup₂_le fun μ hμ => iSup₂_le fun ν hν => ?_
  refine le_trans ?_ (inWeight (TensorProduct.map F G) (mult i j μ ν hμ hν))
  exact Submodule.map₂_le.mpr fun _ hx _ hy => tensorGen hx hy

-- 张量积由齐次纯张量生成。目标权空间的独立性将逐层包含提升为相等。
private lemma tensorGrading
    (sep : ∀ i j μ, μ ∈ P i → μ ∈ P j → i = j)
    (mult : ∀ i j μ ν, μ ∈ P i → ν ∈ P j → μ * ν ∈ P (i + j))
    (hF : (⨆ i, weightSpace P F i) = ⊤) (hG : (⨆ i, weightSpace P G i) = ⊤)
    (n : ℤ) : weightSpace P (TensorProduct.map F G) n =
      ⨆ i : ℤ, Submodule.map₂ (TensorProduct.mk K V U)
        (weightSpace P F i) (weightSpace P G (n - i)) := by
  let D := fun k : ℤ => ⨆ i : ℤ, Submodule.map₂ (TensorProduct.mk K V U)
    (weightSpace P F i) (weightSpace P G (k - i))
  have spanD : (⨆ k, D k) = ⊤ := by
    apply top_unique
    calc
      ⊤ = Submodule.map₂ (TensorProduct.mk K V U)
          (⨆ i, weightSpace P F i) (⨆ j, weightSpace P G j) := by
            rw [hF, hG, TensorProduct.map₂_mk_top_top_eq_top]
      _ ≤ ⨆ k, D k := by
        simp only [Submodule.map₂_iSup_left]
        simp only [Submodule.map₂_iSup_right]
        refine iSup_le fun i => iSup_le fun j => le_iSup_of_le (i + j) ?_
        unfold D
        refine le_iSup_of_le i ?_
        rw [add_sub_cancel_left]
  have sub : D ≤ weightSpace P (TensorProduct.map F G) := by
    intro k
    refine iSup_le fun i => ?_
    simpa only [add_sub_cancel] using tensorPiece mult F G i (k - i)
  have eqD := ((independent sep (TensorProduct.map F G)).le_iff_eq_of_iSup_eq_top spanD).mp sub
  exact (congrFun eqD n).symm

-- 将张量积的权截断改写为两边过滤的卷积。
private lemma convolution (A : ℤ → Submodule K V) (B : ℤ → Submodule K U) (n : ℤ) :
    (⨆ i : ℤ, Submodule.map₂ (TensorProduct.mk K V U)
       (⨆ a ≤ i, A a) (⨆ b ≤ n - i, B b)) =
    ⨆ k ≤ n, ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K V U) (A a) (B (k - a)) := by
  apply le_antisymm
  · simp only [Submodule.map₂_iSup_left]
    simp only [Submodule.map₂_iSup_right]
    refine iSup_le fun i => iSup₂_le fun a ha => iSup₂_le fun b hb => ?_
    refine le_iSup₂_of_le (a + b) (show a + b ≤ n by omega) (le_iSup_of_le a ?_)
    rw [add_sub_cancel_left]
  · refine iSup₂_le fun k hk => iSup_le fun a => le_iSup_of_le a ?_
    exact Submodule.map₂_le_map₂ (le_iSup₂_of_le a le_rfl le_rfl)
      (le_iSup₂_of_le (k - a) (sub_le_sub_right hk a) le_rfl)

end WeightSplitting

open WeightSplitting

theorem OMA.solution : type_of% @OMA.S_mo_336616.main := by
  intro K _ _ P sep mult V _ _ _ F W hW
  have hF := total sep hW
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (independent sep F) hF, splitFiltration sep hW, ?_⟩
  intro U _ _ _ G L hL
  have tens := tensorGrading sep mult hF (total sep hL)
  refine ⟨?_, tens, ?_⟩
  · intro f hf n
    refine ⟨natural P f hf n, ?_⟩
    rw [splitFiltration sep hW, splitFiltration sep hL]
    exact strictImage hF (independent sep G) f (natural P f hf) n
  · intro n
    simp only [splitFiltration sep hW, splitFiltration sep hL, tens]
    exact convolution (weightSpace P F) (weightSpace P G) n
