import OMAStatements.S_mo_44938
import Mathlib

namespace OMA_Helpers
open TensorProduct OMA.S_mo_44938

theorem part1 (K L V G : Type) [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] [Group G] (ρ : G →* Module.End K V) (χ : G → K)
      (B : LinearMap.BilinForm K V) (C : (L ⊗[K] V) →ₗ[L] (L ⊗[K] V))
      (hr : B.IsRefl) (hi : ∀ g x y, B (ρ g x) (ρ g y) = χ g * B x y)
      (hC : ∀ W : Submodule K V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
        ∀ z ∈ W.baseChange L, C z ∈ W.baseChange L)
      (hp : ∀ x : V, x ≠ 0 → B.baseChange L (1 ⊗ₜ x) (C (1 ⊗ₜ x)) ≠ 0) :
      Semisimple fun g => ρ g := by
  intro W hW
  refine ⟨B.orthogonal W, ?_, ?_⟩
  · intro g y hy x hx
    have h1 : ρ g (ρ g⁻¹ x) = x := by
      rw [← Module.End.mul_apply, ← map_mul]; simp
    have h2 := hi g (ρ g⁻¹ x) y
    rw [h1] at h2
    change B x (ρ g y) = 0
    rw [h2, show B (ρ g⁻¹ x) y = 0 from hy _ (hW _ _ hx), mul_zero]
  · rw [LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hr, Submodule.disjoint_def]
    intro x hx hx'
    by_contra h0
    refine hp x h0 ?_
    have h1 := hC W hW (1 ⊗ₜ x) (Submodule.tmul_mem_baseChange_of_mem 1 hx)
    have h2 : W.baseChange L ≤ LinearMap.ker (B.baseChange L (1 ⊗ₜ x)) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      have : B x w = 0 := hr _ _ (hx' w hw)
      simp [LinearMap.BilinForm.baseChange_tmul, this]
    exact h2 h1

theorem part2 (K G : Type) [Field K] [Group G] (a : G →* Multiplicative K) (ha : ∃ g, a g ≠ 1)
      (ε : K) (hε : ε = 1 ∨ ε = -1) :
      ∃ (ρ : G →* Module.End K (Fin 4 → K)) (B : LinearMap.BilinForm K (Fin 4 → K)),
        (∀ g x, ρ g x = ![x 0 + (a g).toAdd * x 1, x 1, x 2, x 3 - (a g).toAdd * x 2]) ∧
        B.Nondegenerate ∧ (∀ x y, B y x = ε * B x y) ∧ (ε = -1 → B.IsAlt) ∧
        (∀ g x y, B (ρ g x) (ρ g y) = B x y) ∧ ¬ Semisimple fun g => ρ g := by
  let ρ : G →* Module.End K (Fin 4 → K) :=
    { toFun := fun g =>
        { toFun := fun x => ![x 0 + (a g).toAdd * x 1, x 1, x 2, x 3 - (a g).toAdd * x 2]
          map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
          map_smul' := by intro c x; ext i; fin_cases i <;> simp <;> ring }
      map_one' := by ext x i; fin_cases i <;> simp
      map_mul' := by
        intro g h
        refine LinearMap.ext fun x => ?_
        ext i; fin_cases i <;> simp <;> ring }
  have hρ : ∀ g x, ρ g x = ![x 0 + (a g).toAdd * x 1, x 1, x 2, x 3 - (a g).toAdd * x 2] :=
    fun _ _ => rfl
  let B : LinearMap.BilinForm K (Fin 4 → K) := LinearMap.mk₂ K
    (fun x y => x 0 * y 2 + x 1 * y 3 + ε * (x 2 * y 0 + x 3 * y 1))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring)
  have hB : ∀ x y, B x y = x 0 * y 2 + x 1 * y 3 + ε * (x 2 * y 0 + x 3 * y 1) :=
    fun _ _ => rfl
  clear_value ρ B
  have h2 : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
  have h0 : ε ≠ 0 := by rintro rfl; simp at h2
  have hs : ∀ x y, B y x = ε * B x y := by
    intro x y; rw [hB, hB]; linear_combination (-(x 2 * y 0 + x 3 * y 1)) * h2
  have hl : ∀ x, (∀ y, B x y = 0) → x = 0 := by
    intro x h
    have e0 := h (Pi.single 0 1)
    have e1 := h (Pi.single 1 1)
    have e2 := h (Pi.single 2 1)
    have e3 := h (Pi.single 3 1)
    simp [hB, h0] at e0 e1 e2 e3
    ext i
    fin_cases i
    exacts [e2, e3, e0, e1]
  refine ⟨ρ, B, hρ, ⟨hl, ?_⟩, hs, ?_, ?_, ?_⟩
  · intro y h
    exact hl y fun x => by rw [hs, h, mul_zero]
  · rintro rfl x
    rw [hB]; ring
  · intro g x y
    rw [hB, hB, hρ, hρ]; simp; ring
  · intro H
    obtain ⟨g, hg⟩ := ha
    let W : Submodule K (Fin 4 → K) :=
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 4 => K) 1) ⊓
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 4 => K) 2)
    have hW : ∀ x, x ∈ W ↔ x 1 = 0 ∧ x 2 = 0 := by intro x; simp [W]
    obtain ⟨W', hi, hc⟩ := H W (by
      intro g x hx
      rw [hW] at hx ⊢
      simpa [hρ] using hx)
    obtain ⟨w, hw, w', hw', e⟩ := Submodule.mem_sup.mp
      (hc.sup_eq_top ▸ Submodule.mem_top : (Pi.single 1 1 : Fin 4 → K) ∈ W ⊔ W')
    rw [hW] at hw
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    simp [hw.1, hw.2] at e1 e2
    have h3 : ρ g w' - w' ∈ W' := W'.sub_mem (hi g w' hw') hw'
    have h4 : ρ g w' - w' ∈ W := by rw [hW]; simp [hρ]
    have h5 := congrFun (Submodule.disjoint_def.mp hc.disjoint _ h4 h3) 0
    simp [hρ, e1] at h5
    exact hg h5

/-- A family whose generated algebra has nondegenerate trace form is semisimple. -/
theorem semisimple_of_trace {K M G : Type} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (S : G → M →ₗ[K] M)
    (h : ∀ x ∈ Algebra.adjoin K (Set.range S : Set (Module.End K M)),
      (∀ y ∈ Algebra.adjoin K (Set.range S : Set (Module.End K M)),
        LinearMap.trace K M (x * y) = 0) → x = 0) : Semisimple S := by
  let E : Subalgebra K (Module.End K M) := Algebra.adjoin K (Set.range S)
  have : IsArtinianRing E := IsArtinianRing.of_finite K E
  have hJ : Ring.jacobson E = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := E)
    have : x.1 = 0 := by
      refine h x.1 x.2 fun y hy => ?_
      have h1 : x * ⟨y, hy⟩ ∈ Ring.jacobson E := Ideal.mul_mem_right _ _ hx
      have h2 : (x * ⟨y, hy⟩) ^ n = 0 := by
        have := Ideal.pow_mem_pow h1 n
        rw [hn] at this
        simpa using this
      have h3 : IsNilpotent (x.1 * y) := ⟨n, by simpa using congrArg E.val h2⟩
      exact (LinearMap.isNilpotent_trace_of_isNilpotent h3).eq_zero
    simpa using Subtype.ext this
  have hss : IsSemisimpleRing E := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hJ
  intro W hW
  have hWE : ∀ x ∈ E, ∀ w ∈ W, x w ∈ W := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hW g
    | algebraMap r => intro w hw; simpa using W.smul_mem r hw
    | add x y _ _ h1 h2 => intro w hw; exact W.add_mem (h1 w hw) (h2 w hw)
    | mul x y _ _ h1 h2 => intro w hw; exact h1 _ (h2 w hw)
  let WE : Submodule E M :=
    { W.toAddSubmonoid with smul_mem' := fun e w hw => hWE e.1 e.2 w hw }
  obtain ⟨U, hU⟩ := exists_isCompl WE
  let U' : Submodule K M :=
    { U.toAddSubmonoid with
      smul_mem' := fun k w hw => by
        have := U.smul_mem (algebraMap K E k) hw
        have e : algebraMap K E k • w = k • w := by
          change (algebraMap K (Module.End K M) k) w = _
          simp
        rwa [e] at this }
  refine ⟨U', fun g x hx => U.smul_mem (⟨S g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : E) hx, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    exact fun x h1 h2 => Submodule.disjoint_def.mp hU.disjoint x h1 h2
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨w, hw, u, hu, e⟩ := Submodule.mem_sup.mp
      (hU.sup_eq_top ▸ Submodule.mem_top : x ∈ WE ⊔ U)
    exact Submodule.mem_sup.mpr ⟨w, hw, u, hu, e⟩

section
variable {V G : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Group G]
  (ρ : G →* Module.End ℚ V) (B : LinearMap.BilinForm ℚ V)

theorem adj (hi : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (x : Module.End ℚ V)
    (hx : x ∈ Algebra.adjoin ℚ (Set.range ρ)) :
    ∃ y ∈ Algebra.adjoin ℚ (Set.range ρ), ∀ u v, B (x u) v = B u (y v) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    refine ⟨ρ g⁻¹, Algebra.subset_adjoin ⟨_, rfl⟩, fun u v => ?_⟩
    rw [← hi g u, ← Module.End.mul_apply, ← map_mul]; simp
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, fun u v => by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨a, ha, h1⟩ := h1
    obtain ⟨b, hb, h2⟩ := h2
    exact ⟨a + b, add_mem ha hb, fun u v => by simp [h1, h2]⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨a, ha, h1⟩ := h1
    obtain ⟨b, hb, h2⟩ := h2
    exact ⟨b * a, mul_mem hb ha, fun u v => by simp [h1, h2]⟩

theorem pos (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (x y : Module.End ℚ V) (h : ∀ u v, B (x u) v = B u (y v))
    (ht : LinearMap.trace ℚ V (x * y) = 0) : x = 0 := by
  have hsym : LinearMap.IsSymm B := ⟨fun x y => by simpa using hs x y⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsym
  have hvp : ∀ i, 0 < B (v i) (v i) := fun i => hp _ (v.ne_zero i)
  have hrep : ∀ w i, v.repr w i = B w (v i) / B (v i) (v i) := by
    intro w i
    rw [eq_div_iff (hvp i).ne']
    conv_rhs => rw [← v.sum_repr w]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have : B (v j) (v i) = 0 := hv hj
      simp [this]
    · simp
  have hn : ∀ w, 0 ≤ B w w := fun w => by
    by_cases h : w = 0
    · simp [h]
    · exact (hp w h).le
  rw [LinearMap.trace_eq_matrix_trace ℚ v, Matrix.trace] at ht
  simp only [Matrix.diag, LinearMap.toMatrix_apply, hrep, Module.End.mul_apply, h] at ht
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg (hn _) (hvp i).le)] at ht
  have hy : y = 0 := v.ext fun i => by
    by_contra h0
    exact (div_pos (hp _ h0) (hvp i)).ne' (ht i (Finset.mem_univ i))
  ext u
  by_contra h0
  have := hp _ h0
  rw [h, hy] at this
  simp at this

theorem part3 (K : Type) [Field K] [Algebra ℚ K]
      (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
      (hi : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
      Semisimple fun g => (ρ g).baseChange K := by
  let A := Algebra.adjoin ℚ (Set.range ρ)
  let S : G → Module.End K (K ⊗[ℚ] V) := fun g => (ρ g).baseChange K
  let E := Algebra.adjoin K (Set.range S)
  let T : LinearMap.BilinForm ℚ A :=
    (LinearMap.mul ℚ A).compr₂ (LinearMap.trace ℚ V ∘ₗ A.val.toLinearMap)
  have hT : ∀ x y : A, T x y = LinearMap.trace ℚ V (x.1 * y.1) := fun _ _ => rfl
  have hTs : ∀ x y, T x y = T y x := fun x y => by
    rw [hT, hT, LinearMap.trace_mul_comm]
  have hl : ∀ x, (∀ y, T x y = 0) → x = 0 := by
    intro x hx
    obtain ⟨y, hy, h⟩ := adj ρ B hi x.1 x.2
    exact Subtype.ext (pos B hs hp x.1 y h (hx ⟨y, hy⟩))
  have hTn : T.Nondegenerate := ⟨hl, fun y h => hl y fun x => by rw [hTs, h]⟩
  let b := Module.finBasis ℚ A
  let b' := T.dualBasis hTn b
  have hbb : ∀ i j, T (b i) (b' j) = if i = j then 1 else 0 := fun i j => by
    rw [hTs]; exact LinearMap.BilinForm.apply_dualBasis_left hTn b j i
  have hAE : ∀ y ∈ A, y.baseChange K ∈ E := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨g, rfl⟩
    | algebraMap r =>
      have : (algebraMap ℚ (Module.End ℚ V) r).baseChange K
          = algebraMap K (Module.End K (K ⊗[ℚ] V)) (algebraMap ℚ K r) := by
        ext v
        simp [TensorProduct.smul_tmul', Algebra.smul_def]
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ h1 h2 => rw [LinearMap.baseChange_add]; exact add_mem h1 h2
    | mul x y _ _ h1 h2 => rw [LinearMap.baseChange_mul]; exact mul_mem h1 h2
  have hspan : ∀ x ∈ E, x ∈ Submodule.span K (Set.range fun i => (b i).1.baseChange K) := by
    intro x hx
    have hx : x ∈ Subalgebra.toSubmodule E := hx
    rw [Algebra.adjoin_eq_span] at hx
    refine Submodule.span_le.mpr ?_ hx
    intro z hz
    have : ∃ g, S g = z := by
      induction hz using Submonoid.closure_induction with
      | mem x hx => exact hx
      | one => exact ⟨1, by simp only [S, map_one]; exact LinearMap.baseChange_one ..⟩
      | mul x y _ _ h1 h2 =>
        obtain ⟨g, rfl⟩ := h1
        obtain ⟨h, rfl⟩ := h2
        exact ⟨g * h, by simp only [S, map_mul]; exact LinearMap.baseChange_mul ..⟩
    obtain ⟨g, rfl⟩ := this
    have hg : ρ g = ∑ i, b.repr ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ i • (b i).1 := by
      have := congrArg A.val (b.sum_repr ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩)
      rw [map_sum] at this
      simpa using this.symm
    have hg2 : S g = ∑ i, algebraMap ℚ K (b.repr ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ i) •
        (b i).1.baseChange K := by
      refine TensorProduct.AlgebraTensorModule.curry_injective ?_
      ext v
      have := congrArg (fun f : Module.End ℚ V => f v) hg
      simp only [LinearMap.sum_apply, LinearMap.smul_apply] at this
      simp [S, this, TensorProduct.tmul_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← eq_ratCast (algebraMap ℚ K), algebraMap_smul]
    rw [hg2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine semisimple_of_trace S fun x hx hnil => ?_
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan x hx)
  have hc0 : ∀ j, c j = 0 := by
    intro j
    have h1 := hnil ((b' j).1.baseChange K) (hAE _ (b' j).2)
    simp only [← hc, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
      ← LinearMap.baseChange_mul, LinearMap.trace_baseChange, ← hT, hbb] at h1
    simpa using h1
  rw [← hc]; simp [hc0]
end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_44938.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K L V G _ _ _ _ _ _ _ ρ χ B C h1 h2 h3 h4
    exact OMA_Helpers.part1 K L V G ρ χ B C h1 h2 h3 h4
  · intro K G _ _ a ha ε hε
    exact OMA_Helpers.part2 K G a ha ε hε
  · intro V G K _ _ _ _ _ _ ρ B h1 h2 h3
    exact OMA_Helpers.part3 ρ B K h1 h2 h3
