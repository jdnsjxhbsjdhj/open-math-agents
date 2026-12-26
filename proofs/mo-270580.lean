import OMAStatements.S_mo_270580
import Mathlib

namespace OMA_Helpers

section
open scoped Matrix.Norms.L2Operator

theorem root (n k : ℕ) (hk : 0 < k) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ v : Matrix.unitaryGroup (Fin n) ℂ, v ^ k = u := by
  have hn : IsStarNormal u.1 := by
    constructor
    have h1 := Unitary.star_mul_self_of_mem u.2
    have h2 := Unitary.mul_star_self_of_mem u.2
    exact h1.trans h2.symm
  let g : ℂ → ℂ := fun z => Complex.exp ((Complex.arg z / k : ℝ) * Complex.I)
  have hfin : (spectrum ℂ u.1).Finite := Matrix.finite_spectrum u.1
  have hc : ContinuousOn g (spectrum ℂ u.1) := hfin.continuousOn g
  have hg : ∀ z, star (g z) * g z = 1 := by
    intro z
    have : ‖g z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]
    simp
  have hpow : cfc g u.1 ^ k = u.1 := by
    rw [← cfc_pow g k u.1 hc]
    conv_rhs => rw [← cfc_id ℂ u.1]
    apply cfc_congr
    intro z hz
    have hz1 : ‖z‖ = 1 := by
      have := spectrum.subset_circle_of_unitary u.2 hz
      simpa using this
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    change (Complex.exp _) ^ k = z
    rw [← Complex.exp_nat_mul]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1, Complex.ofReal_one, one_mul] at h
    refine Eq.trans ?_ h
    congr 1
    push_cast
    field_simp
  have hu : cfc g u.1 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [← cfc_star, ← cfc_mul _ _ u.1 (hfin.continuousOn _) hc]
    simp only [hg]
    exact cfc_const_one ℂ u.1
  exact ⟨⟨_, hu⟩, Subtype.ext hpow⟩
end

variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

theorem act_mul (a b : U n) (z : E n) : Matrix.toEuclideanLin (a * b).1 z =
    Matrix.toEuclideanLin a.1 (Matrix.toEuclideanLin b.1 z) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

theorem act_one (z : E n) : Matrix.toEuclideanLin (1 : U n).1 z = z := by
  simp [Matrix.toLpLin_apply]

theorem act_cont : Continuous (fun p : U n × E n => Matrix.toEuclideanLin p.1.1 p.2) := by
  simp only [Matrix.toLpLin_apply]
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

theorem act_cont1 (a : U n) : Continuous (fun z : E n => Matrix.toEuclideanLin a.1 z) :=
  LinearMap.continuous_of_finiteDimensional _

noncomputable def L (a : U n) : E n ≃ₜ E n where
  toFun z := Matrix.toEuclideanLin a.1 z
  invFun z := Matrix.toEuclideanLin (a⁻¹ : U n).1 z
  left_inv z := by beta_reduce; rw [← act_mul, inv_mul_cancel, act_one]
  right_inv z := by beta_reduce; rw [← act_mul, mul_inv_cancel, act_one]
  continuous_toFun := act_cont1 a
  continuous_invFun := act_cont1 (a⁻¹ : U n)

theorem act_norm (a : U n) (z : E n) : ‖Matrix.toEuclideanLin a.1 z‖ = ‖z‖ := by
  have h : inner ℂ (Matrix.toEuclideanLin a.1 z) (Matrix.toEuclideanLin a.1 z)
      = inner ℂ z z := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have := act_mul a⁻¹ a z
    rw [inv_mul_cancel, act_one] at this
    exact congrArg _ this.symm
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖Matrix.toEuclideanLin a.1 z‖ ^ 2 = ‖z‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

theorem J_cont : Continuous (fun p : U n × OnePoint (E n) => (L p.1).onePointCongr p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, x⟩
  induction x using OnePoint.rec with
  | coe z =>
    have ho : Topology.IsOpenEmbedding
        (Prod.map id OnePoint.some : U n × E n → U n × OnePoint (E n)) :=
      Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have := ho.continuousAt_iff (x := (a, z))
      (g := fun p : U n × OnePoint (E n) => (L p.1).onePointCongr p.2)
    refine this.1 ?_
    exact (OnePoint.continuous_coe.comp act_cont).continuousAt
  | infty =>
    intro s hs
    change s ∈ nhds (OnePoint.infty : OnePoint (E n)) at hs
    obtain ⟨t, hts, hto, hti⟩ := mem_nhds_iff.1 hs
    have hK := ((OnePoint.isOpen_iff_of_mem hti).1 hto).2
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hV : IsOpen (OnePoint.some '' (Metric.closedBall (0 : E n) R))ᶜ :=
      OnePoint.isOpen_compl_image_coe.2
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    have : Set.univ ×ˢ (OnePoint.some '' (Metric.closedBall (0 : E n) R))ᶜ
        ∈ nhds (a, (OnePoint.infty : OnePoint (E n))) :=
      prod_mem_nhds Filter.univ_mem (hV.mem_nhds (by simp))
    rw [Filter.mem_map]
    refine Filter.mem_of_superset this ?_
    rintro ⟨b, y⟩ ⟨-, hy⟩
    apply hts
    induction y using OnePoint.rec with
    | infty => exact hti
    | coe z =>
      by_contra hc
      apply hy
      refine ⟨z, ?_, rfl⟩
      have h2 : Matrix.toEuclideanLin b.1 z ∈ Metric.closedBall (0 : E n) R := hR hc
      rw [mem_closedBall_zero_iff, act_norm] at h2
      simpa using h2

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_270580.main := by
  intro n
  refine ⟨fun k hk u => root n k hk u, ?_, fun a => (L a).onePointCongr, ?_, ?_,
    fun a => rfl, fun a z => rfl, J_cont⟩
  · intro m f
    ext1 u
    obtain ⟨v, rfl⟩ := root n (Fintype.card (Equiv.Perm (Fin m))) Fintype.card_pos u
    rw [map_pow, pow_card_eq_one]
    rfl
  · intro a b x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (act_mul a b z)
  · intro a b h
    apply Subtype.ext
    apply Matrix.toEuclideanLin.injective
    ext1 z
    exact OnePoint.coe_injective (DFunLike.congr_fun h (OnePoint.some z))
