import OMAStatements.S_mo_322442
import Mathlib

open Matrix ComplexConjugate OMA.S_mo_322442

namespace Aux322442

lemma metric_ext {E : Type} [AddCommGroup E] [Module ℂ E] {h h' : HMetric E} (e : h.form = h'.form) : h = h' := by
  cases h; cases h'; cases e; rfl

lemma form_inj {E : Type} [AddCommGroup E] [Module ℂ E] (h : HMetric E) {x y : E} (H : ∀ z, h.form z x = h.form z y) : x = y := by
  by_contra hne
  have h1 := h.pos (x - y) (sub_ne_zero.2 hne)
  rw [map_sub (h.form (x - y)), H, sub_self] at h1
  simp at h1

variable {E0 E1 : Type} [AddCommGroup E0] [Module ℂ E0] [AddCommGroup E1] [Module ℂ E1]

lemma adj_unique {h0 : HMetric E0} {h1 : HMetric E1} {D : E0 →ₗ[ℂ] E1} {D' D'' : E1 →ₗ[ℂ] E0} (H : IsAdj h0 h1 D D') (H' : IsAdj h0 h1 D D'') : D' = D'' :=
  LinearMap.ext fun y => form_inj h0 fun z => (H z y).symm.trans (H' z y)

lemma harm {h0 : HMetric E0} {h1 : HMetric E1} {D : E0 →ₗ[ℂ] E1} {D' : E1 →ₗ[ℂ] E0} (H : IsAdj h0 h1 D D') {y : E1} (h : D' y = 0) (hy : y ∈ LinearMap.range D) : y = 0 := by
  obtain ⟨x, rfl⟩ := hy
  by_contra hne
  have h2 := h1.pos _ hne
  rw [H, h, map_zero] at h2
  simp at h2

lemma unique (Z : (ℂ → ℕ) → ℝ) (h0 : HMetric E0) (h1 : HMetric E1) (D : E0 →ₗ[ℂ] E1) {p q : ℕ} (e : Fin p → E0) (f : Fin q → E1) (v w : ℝ)
    (hv : IsNorm Z h0 h1 D e f v) (hw : IsNorm Z h0 h1 D e f w) : v = w := by
  obtain ⟨D', f', h1, h2, rfl⟩ := hv
  obtain ⟨D'', f'', h1', h2', rfl⟩ := hw
  obtain rfl := adj_unique h1 h1'
  have : f' = f'' := by
    ext j
    refine sub_eq_zero.1 (harm h1 (by rw [map_sub, (h2 j).1, (h2' j).1, sub_zero]) ?_)
    have := Submodule.sub_mem _ (h2' j).2 (h2 j).2
    convert this using 1; abel
  rw [this]

lemma eig {F : Type} [AddCommGroup F] [Module ℂ F] (g : E0 ≃ₗ[ℂ] F) (S : Module.End ℂ E0) (T : Module.End ℂ F) (h : ∀ x, T (g x) = g (S x)) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace S μ) = Module.finrank ℂ (Module.End.eigenspace T μ) := by
  have : Module.End.eigenspace T μ = (Module.End.eigenspace S μ).map g.toLinearMap := by
    ext y
    rw [Submodule.mem_map, Module.End.mem_eigenspace_iff]
    constructor
    · intro hy
      refine ⟨g.symm y, ?_, by simp⟩
      rw [Module.End.mem_eigenspace_iff]
      apply g.injective
      rw [← h]; simpa using hy
    · rintro ⟨x, hx, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hx
      show T (g x) = μ • g x
      rw [h, hx, map_smul]
  rw [this]
  exact (LinearEquiv.finrank_map_eq g _).symm

variable (g0 : E0 ≃ₗ[ℂ] E0) (g1 : E1 ≃ₗ[ℂ] E1)

lemma act_apply (D : E0 →ₗ[ℂ] E1) (x : E0) : act g0 g1 D (g0 x) = g1 (D x) := by simp [act]

lemma mem_act (D : E0 →ₗ[ℂ] E1) (y : E1) : g1 y ∈ LinearMap.range (act g0 g1 D) ↔ y ∈ LinearMap.range D := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨g0.symm x, g1.injective ?_⟩
    rw [← act_apply g0, g0.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    exact ⟨g0 x, act_apply g0 g1 D x⟩

lemma act_symm (D : E0 →ₗ[ℂ] E1) : act g0.symm g1.symm (act g0 g1 D) = D := by
  ext x; simp [act]

lemma norm_fwd (Z : (ℂ → ℕ) → ℝ) (h0 : HMetric E0) (h1 : HMetric E1) (D : E0 →ₗ[ℂ] E1) {p q : ℕ} (e : Fin p → E0) (f : Fin q → E1) (v : ℝ)
    (h : IsNorm Z (h0.pull g0) (h1.pull g1) D e f v) : IsNorm Z h0 h1 (act g0 g1 D) (g0 ∘ e) (g1 ∘ f) v := by
  obtain ⟨D', f', ha, hf, rfl⟩ := h
  refine ⟨g0.toLinearMap ∘ₗ D' ∘ₗ g1.symm.toLinearMap, g1 ∘ f', ?_, ?_, ?_⟩
  · intro x y
    have := ha (g0.symm x) (g1.symm y)
    have h2 : h1.form (g1 (D (g0.symm x))) (g1 (g1.symm y)) = h0.form (g0 (g0.symm x)) (g0 (D' (g1.symm y))) := this
    simpa [act] using h2
  · intro j
    refine ⟨by simp [(hf j).1], ?_⟩
    simp only [Function.comp_apply, ← map_sub]
    exact (mem_act g0 g1 D _).2 (hf j).2
  · congr 1
    congr 1
    ext μ
    exact eig g0 _ _ (fun x => by simp [act]) μ

lemma norm_bwd (Z : (ℂ → ℕ) → ℝ) (h0 : HMetric E0) (h1 : HMetric E1) (D : E0 →ₗ[ℂ] E1) {p q : ℕ} (e : Fin p → E0) (f : Fin q → E1) (v : ℝ)
    (h : IsNorm Z h0 h1 (act g0 g1 D) (g0 ∘ e) (g1 ∘ f) v) : IsNorm Z (h0.pull g0) (h1.pull g1) D e f v := by
  obtain ⟨D', f', ha, hf, rfl⟩ := h
  refine ⟨g0.symm.toLinearMap ∘ₗ D' ∘ₗ g1.toLinearMap, g1.symm ∘ f', ?_, ?_, ?_⟩
  · intro x y
    have := ha (g0 x) (g1 y)
    rw [act_apply] at this
    show h1.form (g1 (D x)) (g1 y) = h0.form (g0 x) (g0 (g0.symm (D' (g1 y))))
    rw [this, g0.apply_symm_apply]
  · intro j
    refine ⟨by simp [(hf j).1], ?_⟩
    rw [← mem_act g0 g1, map_sub]
    simpa using (hf j).2
  · congr 1
    · congr 3
      ext i j
      show _ = h1.form (g1 (g1.symm (f' i))) (g1 (g1.symm (f' j)))
      simp [gramMx]
    · congr 1
      ext μ
      exact (eig g0 _ _ (fun x => by simp [act_apply]) μ).symm

lemma elt_fwd (D : E0 →ₗ[ℂ] E1) {p q : ℕ} (e : Fin p → E0) (f : Fin q → E1) (h : IsElt D e f) : IsElt (act g0 g1 D) (g0 ∘ e) (g1 ∘ f) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hr : (LinearMap.range D).map g1.toLinearMap = LinearMap.range (act g0 g1 D) := by
    ext y
    rw [← g1.apply_symm_apply y, mem_act]
    simp
  refine ⟨⟨h1.map' g0.toLinearMap g0.ker, ?_⟩, ?_, ?_⟩
  · have : LinearMap.ker (act g0 g1 D) = (LinearMap.ker D).map g0.toLinearMap := by
      ext y
      rw [← g0.apply_symm_apply y, LinearMap.mem_ker, act_apply]
      simp
    rw [this, ← h2, Submodule.map_span, ← Set.range_comp]; rfl
  · have h5 := h3.map' (Submodule.Quotient.equiv _ _ g1 hr).toLinearMap (LinearEquiv.ker _)
    exact h5
  · have h6 := congrArg (Submodule.map g1.toLinearMap) h4
    rw [Submodule.map_sup, hr, Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at h6
    exact h6

lemma elt (D : E0 →ₗ[ℂ] E1) {p q : ℕ} (e : Fin p → E0) (f : Fin q → E1) : IsElt D e f ↔ IsElt (act g0 g1 D) (g0 ∘ e) (g1 ∘ f) := by
  refine ⟨elt_fwd g0 g1 D e f, fun h => ?_⟩
  have := elt_fwd g0.symm g1.symm _ _ _ h
  rw [act_symm] at this
  convert this using 1 <;> ext <;> simp

lemma gram_map {E : Type} [AddCommGroup E] [Module ℂ E] (h : HMetric E) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ E) (g : E →ₗ[ℂ] E) :
    (gramMx h (g ∘ b)).det = (‖LinearMap.det g‖ ^ 2 : ℝ) * (gramMx h b).det := by
  have e : gramMx h (g ∘ b) = (LinearMap.toMatrix b b g)ᴴ * gramMx h b * LinearMap.toMatrix b b g := by
    ext i j
    have hi : ∀ i, g (b i) = ∑ k, LinearMap.toMatrix b b g k i • b k := fun i => by
      simp only [LinearMap.toMatrix_apply]; exact (b.sum_repr _).symm
    simp only [gramMx, Matrix.of_apply, Function.comp_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hi i, hi j]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [starRingEnd_apply]; ring
  rw [e, det_mul, det_mul, det_conjTranspose, LinearMap.det_toMatrix]
  have : star (LinearMap.det g) * LinearMap.det g = ((‖LinearMap.det g‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
  rw [← this]; ring

lemma gram_adj {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ E0) (h0 : HMetric E0) (h1 : HMetric E1) (D : E0 →ₗ[ℂ] E1) (D' : E1 →ₗ[ℂ] E0) (H : IsAdj h0 h1 D D') :
    (gramMx h1 (D ∘ b)).det = (gramMx h0 b).det * LinearMap.det (D' ∘ₗ D) := by
  rw [← LinearMap.det_toMatrix b, ← det_mul]
  congr 1
  ext i j
  simp only [gramMx, Matrix.of_apply, Function.comp_apply, Matrix.mul_apply, LinearMap.toMatrix_apply]
  rw [H]
  have := (b.sum_repr ((D' ∘ₗ D) (b j))).symm
  conv_lhs => rw [show D' (D (b j)) = (D' ∘ₗ D) (b j) from rfl, this]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma gram_ne {E : Type} [AddCommGroup E] [Module ℂ E] (h : HMetric E) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ E) : (gramMx h b).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hx : (∑ j, v j • b j) = 0 := by
    apply form_inj h
    intro z
    rw [map_zero, ← b.sum_repr z]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [smul_comm _ (starRingEnd ℂ _)]
    rw [← Finset.smul_sum]
    have := congrFun hv0 i
    simp only [mulVec, dotProduct, gramMx, Matrix.of_apply, Pi.zero_apply] at this
    have h2 : (∑ x, (RingHom.id ℂ) (v x) • (h.form (b i)) (b x)) = 0 := by
      rw [← this]; exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    simp only [RingHom.id_apply] at h2 ⊢
    rw [h2, smul_zero]
  exact hv (funext fun j => (Fintype.linearIndependent_iff.1 b.linearIndependent v hx j))

lemma anomaly [Module.Finite ℂ E0] (h0 : HMetric E0) (h1 : HMetric E1) (D : E0 ≃ₗ[ℂ] E1) (D' D'' : E1 →ₗ[ℂ] E0)
    (H : IsAdj h0 h1 D.toLinearMap D') (H' : IsAdj (h0.pull g0) (h1.pull g1) D.toLinearMap D'') :
    LinearMap.det (D'' ∘ₗ D.toLinearMap) = (‖LinearMap.det g1.toLinearMap‖ ^ 2 / ‖LinearMap.det g0.toLinearMap‖ ^ 2 : ℝ) * LinearMap.det (D' ∘ₗ D.toLinearMap) := by
  have b := Module.finBasis ℂ E0
  have e1 := gram_adj b h0 h1 _ _ H
  have e2 := gram_adj b _ _ _ _ H'
  have e3 : (gramMx (h0.pull g0) b).det = _ := gram_map h0 b g0.toLinearMap
  have e4 : (gramMx (h1.pull g1) (D.toLinearMap ∘ b)).det = _ := gram_map h1 (b.map D) g1.toLinearMap
  have e5 : gramMx h1 (b.map D) = gramMx h1 (D.toLinearMap ∘ b) := by ext i j; simp [gramMx]
  rw [e3, e4, e5, e1] at e2
  have n0 := gram_ne h0 b
  have n1 : ((‖LinearMap.det g0.toLinearMap‖ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
    exact (LinearEquiv.isUnit_det' g0).ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 n1) n0)
  push_cast at e2 ⊢
  rw [← e2]
  field_simp

end Aux322442

theorem OMA.solution : type_of% @OMA.S_mo_322442.main := by
  refine ⟨fun E0 E1 _ _ _ _ Z h0 h1 D p q e f => ⟨Aux322442.unique Z h0 h1 D e f, fun g0 g1 => ?_⟩,
    fun E0 E1 _ _ _ _ _ h0 h1 D g0 g1 D' D'' H H' => Aux322442.anomaly g0 g1 h0 h1 D D' D'' H H'⟩
  have key := fun v => (⟨Aux322442.norm_fwd g0 g1 Z h0 h1 D e f v, Aux322442.norm_bwd g0 g1 Z h0 h1 D e f v⟩ :
    IsNorm Z (h0.pull g0) (h1.pull g1) D e f v ↔ IsNorm Z h0 h1 (act g0 g1 D) (g0 ∘ e) (g1 ∘ f) v)
  refine ⟨Aux322442.elt g0 g1 D e f, key, fun u0 u1 v => ?_⟩
  have ext' : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (h : HMetric E) (g : E ≃ₗ[ℂ] E), (∀ x y, h.form (g x) (g y) = h.form x y) → h.pull g = h := by
    intro E _ _ h g hg
    exact Aux322442.metric_ext (LinearMap.ext fun x => LinearMap.ext fun y => hg x y)
  rw [← key v, ext' h0 g0 u0, ext' h1 g1 u1]
