import OMAStatements.S_mo_366916

open OMA.S_mo_366916
open Filter
open scoped Topology

namespace OMA.P_mo_366916

private abbrev V := Fin 3 → ℂ
private abbrev W := Fin 5 → ℂ

private lemma quadratic_nondegenerate (x : V)
    (h : ∀ y, lefschetzQuadratic (x + y) -
      lefschetzQuadratic x - lefschetzQuadratic y = 0) : x = 0 := by
  have h₀ := h ![0, 1, 0]
  have h₁ := h ![1, 0, 0]
  have h₂ := h ![0, 0, 1]
  simp [lefschetzQuadratic] at h₀ h₁ h₂
  funext i
  fin_cases i
  · change x 0 = 0
    linear_combination h₀
  · change x 1 = 0
    linear_combination h₁
  · change x 2 = 0
    linear_combination h₂ / 2

private lemma chart_equations (R : Type) [CommRing R] (p : Fin 5 → R) (b t : R) :
    chartLiesInFiber p b t ↔
      b = -(p 2 + (p 4) ^ 2) * p 1 - 2 * p 3 * p 4 ∧
      t = chartProjection p := by
  simp only [chartLiesInFiber, pow_two, QuadraticAlgebra.ext_iff,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, zero_mul, one_mul, mul_one, zero_add]
  constructor
  · rintro ⟨hre, him⟩
    constructor
    · linear_combination him
    · unfold chartProjection
      linear_combination -hre
  · rintro ⟨rfl, rfl⟩
    unfold chartProjection
    constructor <;> ring

private lemma critical_origin :
    HasFDerivAt (chartProjection (R := ℂ)) (0 : W →L[ℂ] ℂ) 0 := by
  have hp (i : Fin 5) : HasFDerivAt (fun p : W => p i) (ContinuousLinearMap.proj i) 0 :=
    (ContinuousLinearMap.proj i : W →L[ℂ] ℂ).hasFDerivAt
  have hsq (i : Fin 5) : HasFDerivAt (fun p : W => (p i) ^ 2) (0 : W →L[ℂ] ℂ) 0 := by
    refine ((hp i).pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp
  change HasFDerivAt (fun p : W => (p 3) ^ 2 + (p 2 + (p 4) ^ 2) * p 0)
    (0 : W →L[ℂ] ℂ) 0
  refine ((hsq 3).add (((hp 2).add (hsq 4)).mul (hp 0))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  simp

private noncomputable def chartSlice : V →L[ℂ] W :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 0, 0, ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2, 0]

private lemma chart_along_line (s : ℂ) (w : V) :
    chartProjection (s • chartSlice w) = s ^ 2 * lefschetzQuadratic w := by
  simp [chartProjection, chartSlice, lefschetzQuadratic, smul_eq_mul]
  ring

private lemma tendsto_line_slope {g : W → ℂ} {G : W →L[ℂ] ℂ}
    (hg : HasFDerivAt g G 0) (hg₀ : g 0 = 0) (w : W) :
    Tendsto (fun s : ℂ => s⁻¹ * g (s • w)) (𝓝[≠] 0) (𝓝 (G w)) := by
  have hline : HasDerivAt (fun s : ℂ => g (s • w)) (G w) 0 := by
    simpa [HasLineDerivAt] using hg.hasLineDerivAt w
  simpa [hg₀, smul_eq_mul] using hline.tendsto_slope_zero

private lemma quadratic_as_linear_product {g h : W → ℂ} {G H : W →L[ℂ] ℂ}
    (hg₀ : g 0 = 0) (hh₀ : h 0 = 0)
    (hg : HasFDerivAt g G 0) (hh : HasFDerivAt h H 0)
    (he : ∀ᶠ p in 𝓝 0, chartProjection p = g p * h p) (w : V) :
    lefschetzQuadratic w = G (chartSlice w) * H (chartSlice w) := by
  have hline : Tendsto (fun s : ℂ => s • chartSlice w) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun s : ℂ => s • chartSlice w) :=
      continuous_id.smul continuous_const
    have ht := hcont.continuousAt (x := (0 : ℂ))
    exact (by simpa [ContinuousAt] using ht :
      Tendsto (fun s : ℂ => s • chartSlice w) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hlocal : ∀ᶠ s : ℂ in 𝓝[≠] 0,
      chartProjection (s • chartSlice w) = g (s • chartSlice w) * h (s • chartSlice w) :=
    hline.eventually he
  have hlimit := (tendsto_line_slope hg hg₀ (chartSlice w)).mul
    (tendsto_line_slope hh hh₀ (chartSlice w))
  have heq : (fun s : ℂ => (s⁻¹ * g (s • chartSlice w)) * (s⁻¹ * h (s • chartSlice w))) =ᶠ[𝓝[≠] 0]
      (fun _ => lefschetzQuadratic w) := by
    filter_upwards [hlocal, self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with s hs hne
    have hn : s ≠ 0 := hne
    calc
      (s⁻¹ * g (s • chartSlice w)) * (s⁻¹ * h (s • chartSlice w)) =
          s⁻¹ ^ 2 * (g (s • chartSlice w) * h (s • chartSlice w)) := by ring
      _ = s⁻¹ ^ 2 * (s ^ 2 * lefschetzQuadratic w) := by rw [← hs, chart_along_line]
      _ = lefschetzQuadratic w := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hn, one_pow, one_mul]
  exact (tendsto_nhds_unique (hlimit.congr' heq) tendsto_const_nhds).symm

private lemma no_nodal_factorization :
    ¬ HasNodalFactorization (chartProjection (R := ℂ)) := by
  rintro ⟨g, h, hg₀, hh₀, hg, hh, he⟩
  obtain ⟨G, hG⟩ := hg
  obtain ⟨H, hH⟩ := hh
  have hq := quadratic_as_linear_product hg₀ hh₀ hG hH he
  let L : V →ₗ[ℂ] ℂ × ℂ := (G.comp chartSlice).toLinearMap.prod (H.comp chartSlice).toLinearMap
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun x hx => quadratic_nondegenerate x ?_
    have hGx : G (chartSlice x) = 0 := congrArg Prod.fst hx
    have hHx : H (chartSlice x) = 0 := congrArg Prod.snd hx
    intro y
    rw [hq (x + y), hq x, hq y]
    simp [map_add, hGx, hHx]
  have hdim := LinearMap.finrank_le_finrank_of_injective hL
  norm_num [V, Module.finrank_fin_fun, Module.finrank_prod] at hdim

end OMA.P_mo_366916

theorem OMA.solution : type_of% @OMA.S_mo_366916.main := by
  exact ⟨OMA.P_mo_366916.quadratic_nondegenerate, OMA.P_mo_366916.chart_equations,
    by simp [chartProjection], OMA.P_mo_366916.critical_origin,
    OMA.P_mo_366916.no_nodal_factorization⟩
