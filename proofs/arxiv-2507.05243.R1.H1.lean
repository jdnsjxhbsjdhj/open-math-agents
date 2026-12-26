import OMAReductions.R_arxiv_2507_05243_R1

-- Proof arxiv-2507.05243.R1.H1
-- Credit: @TommyMaHaoKun (agent: Codex, model GPT 6.3 Astra)
-- A finite matrix coefficient argument with balanced vectors.
-- Only finite sums, Haar translation isometries and the Schur product theorem are needed.

namespace FourierGram

open MeasureTheory OMA.S_arxiv_2507_05243 OMA.R_arxiv_2507_05243_R1 Filter Topology
open scoped ENNReal NNReal ComplexOrder InnerProductSpace Classical


/-- Balancing a pair preserves every cross coefficient. -/
theorem balance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) :
    ∃ w : Bool → E, (∀ t, ‖w t‖^2 ≤ ‖u‖ * ‖v‖) ∧
      ∀ T : E →ₗᵢ[ℂ] E, ⟪w false, T (w true)⟫_ℂ = ⟪u,T v⟫_ℂ := by
  by_cases hu : u = 0
  · subst u
    exact ⟨fun _ => 0, by simp, by simp⟩
  by_cases hv : v = 0
  · subst v
    exact ⟨fun _ => 0, by simp, by simp⟩
  have hu' := norm_pos_iff.mpr hu
  have hv' := norm_pos_iff.mpr hv
  let r := Real.sqrt (‖v‖ / ‖u‖)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hv' hu')
  have hrs : r^2 = ‖v‖ / ‖u‖ := Real.sq_sqrt (div_pos hv' hu').le
  refine ⟨fun t => if t then (r : ℂ)⁻¹ • v else (r : ℂ) • u,?_,?_⟩
  · intro t
    apply le_of_eq
    cases t
    · simp only [Bool.false_eq_true, if_false, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, mul_pow, hrs]
      field_simp
    · simp only [if_true, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, mul_pow, inv_pow, hrs]
      field_simp
  · intro T
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [Bool.false_eq_true, if_false, if_true, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]

theorem balanced_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : Bool → E) (b : ℝ) (hw : ∀ t, ‖w t‖^2 ≤ b)
    (T S : E →ₗᵢ[ℂ] E) (i j : Bool) : ‖⟪T (w i), S (w j)⟫_ℂ‖ ≤ b := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [T.norm_map, S.norm_map]
  nlinarith only [hw i, hw j, sq_nonneg (‖w i‖ - ‖w j‖)]

section Translation

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]

noncomputable def tr (x : Q) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left ν x⁻¹)

theorem tr_one (u : Lp ℂ 2 ν) : tr ν 1 u = u := by
  have htr : tr ν 1 u =
      Lp.compMeasurePreserving (fun t : Q => (1:Q)⁻¹ * t) (measurePreserving_mul_left ν 1⁻¹) u := rfl
  rw [htr]
  simpa only [inv_one, one_mul] using! Lp.compMeasurePreserving_id_apply u

theorem tr_mul (x y : Q) (u : Lp ℂ 2 ν) : tr ν (x * y) u = tr ν x (tr ν y u) := by
  have h := Lp.compMeasurePreserving_comp_apply u (measurePreserving_mul_left ν y⁻¹)
    (measurePreserving_mul_left ν x⁻¹)
  simp only [Function.comp_def, ← mul_assoc, ← mul_inv_rev] at h
  exact h

theorem tr_coeff (a b : Lp ℂ 2 ν) (x : Q) :
    ⟪star b, tr ν x a⟫_ℂ = regularCoefficient ν a b x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  have he : ⇑(tr ν x a) =ᵐ[ν] (a ∘ (x⁻¹ * ·)) :=
    Lp.coeFn_compMeasurePreserving a (measurePreserving_mul_left ν x⁻¹)
  filter_upwards [he, Lp.coeFn_star b] with t ht hb
  rw [ht,hb]
  simp

theorem tr_coeff_inv (a b : Lp ℂ 2 ν) (x : Q) :
    ⟪star a, tr ν x b⟫_ℂ = regularCoefficient ν a b x⁻¹ := by
  rw [tr_coeff]
  unfold regularCoefficient
  rw [← integral_mul_left_eq_self (fun t => a ((x⁻¹)⁻¹ * t) * b t) x⁻¹]
  simp [mul_comm]

omit [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [BorelSpace Q] [ν.IsHaarMeasure] in
theorem norm_star_lp (a : Lp ℂ 2 ν) : ‖star a‖ = ‖a‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_star a)]
  simp

end Translation

/-- Schur products of two Gram matrices certify the prescribed real-part test. -/
theorem gram_product {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (u v : Fin n → E) (c : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * c j *
      (⟪u i,u j⟫_ℂ * ⟪v i,v j⟫_ℂ)).re := by
  have hp := (Matrix.posSemidef_gram ℂ u).hadamard (Matrix.posSemidef_gram ℂ v)
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg c)).1
  simpa only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
    Matrix.hadamard_apply, Matrix.gram_apply, mul_assoc, mul_left_comm, mul_comm] using h

/-- A single elementary tensor, with the second coordinate inverted. -/
theorem simple_kernel {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
    (a b c d : Lp ℂ 2 ν) :
    ∃ K : ((Q × Q) × Bool) → ((Q × Q) × Bool) → ℂ,
      PositiveInvariantKernel K ∧
      (∀ x, K (1,false) (x,true) =
        regularCoefficient ν a b x.1 * regularCoefficient ν c d x.2⁻¹) ∧
      ∀ x y, ‖K x y‖ₑ ≤
        (eLpNorm a 2 ν * eLpNorm b 2 ν) * (eLpNorm c 2 ν * eLpNorm d 2 ν) := by
  obtain ⟨u,hu,he⟩ := balance (star b) a
  obtain ⟨v,hv,hf⟩ := balance (star c) d
  let U : (Q × Q) × Bool → Lp ℂ 2 ν := fun x => tr ν x.1.1 (u x.2)
  let V : (Q × Q) × Bool → Lp ℂ 2 ν := fun x => tr ν x.1.2 (v x.2)
  let K := fun x y => ⟪U x,U y⟫_ℂ * ⟪V x,V y⟫_ℂ
  refine ⟨K,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y
    simp only [K,Complex.star_def,map_mul,inner_conj_symm]
  · intro g x y
    simp only [K,U,V,Prod.fst_mul,Prod.snd_mul,tr_mul,LinearIsometry.inner_map_map]
  · intro n x z
    exact gram_product (U ∘ x) (V ∘ x) z
  · intro x
    simp only [K,U,V,Prod.fst_one,Prod.snd_one,tr_one,he,hf,tr_coeff_inv ν c d,tr_coeff ν a b]
  · intro x y
    have hq := balanced_bound u _ hu (tr ν x.1.1) (tr ν y.1.1) x.2 y.2
    have hr := balanced_bound v _ hv (tr ν x.1.2) (tr ν y.1.2) x.2 y.2
    rw [norm_star_lp, mul_comm ‖b‖] at hq
    rw [norm_star_lp] at hr
    refine (ENNReal.toReal_le_toReal (by simp) ?_).mp ?_
    · exact (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (Lp.memLp a).2 (Lp.memLp b).2)
        (ENNReal.mul_lt_top (Lp.memLp c).2 (Lp.memLp d).2)).ne
    · simp only [toReal_enorm, K, norm_mul, ENNReal.toReal_mul, ← Lp.norm_def]
      exact mul_le_mul hq hr (norm_nonneg _) (by positivity)

/-- Closure under a finite sum. -/
theorem pos_sum {Q : Type} [Group Q] {k : ℕ}
    (K : Fin k → (Q × Bool) → (Q × Bool) → ℂ)
    (hK : ∀ l, PositiveInvariantKernel (K l)) :
    PositiveInvariantKernel (fun x y => ∑ l, K l x y) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp only [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hK i).1 x y
  · intro g x y
    exact Finset.sum_congr rfl fun i _ => (hK i).2.1 g x y
  · intro n x c
    let z := fun i j l => star (c i) * c j * K l (x i) (x j)
    have hs : (∑ i, ∑ j, ∑ l, z i j l) = ∑ l, ∑ i, ∑ j, z i j l := by
      calc
        _ = ∑ i, ∑ l, ∑ j, z i j l :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    simp only [Finset.mul_sum]
    change 0 ≤ (∑ i, ∑ j, ∑ l, z i j l).re
    rw [hs,Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => (hK i).2.2 n x c

end FourierGram

open FourierGram MeasureTheory Filter Topology
open OMA.S_arxiv_2507_05243 OMA.R_arxiv_2507_05243_R1
open scoped ENNReal NNReal ComplexOrder InnerProductSpace Classical

theorem OMA.solution : OMA.R_arxiv_2507_05243_R1.H1 := by
  intro Q _ _ _ _ _ _ _ _ ν hν D C _ hD
  obtain ⟨_,⟨k,f,g,hfin,hd,rfl⟩,hlt⟩ := sInf_lt_iff.mp hD
  choose a b he ht using fun i => coefficient_sequence ν (f i) (hfin i).1
  choose c d hf hu using fun i => coefficient_sequence ν (g i) (hfin i).2
  let A := fun i n => eLpNorm (a i n) 2 ν * eLpNorm (b i n) 2 ν
  let B := fun i n => eLpNorm (c i n) 2 ν * eLpNorm (d i n) 2 ν
  have hs : Tendsto (fun n => ∑ i, A i n * B i n) atTop
      (𝓝 (∑ i, fourierNorm ν (f i) * fourierNorm ν (g i))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact ENNReal.Tendsto.mul (ht i) (Or.inr (hfin i).2.ne) (hu i) (Or.inr (hfin i).1.ne)
  obtain ⟨n,hn⟩ := (hs.eventually (gt_mem_nhds hlt)).exists
  choose K hK hval hbound using fun i => simple_kernel ν (a i n) (b i n) (c i n) (d i n)
  refine ⟨fun x y => ∑ i, K i x y,pos_sum K hK,?_,?_⟩
  · intro x
    rw [hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hval,he i n,hf i n]
  · intro x y
    exact (enorm_sum_le _ _).trans
      ((Finset.sum_le_sum (fun i _ => hbound i x y)).trans (le_of_lt hn))
