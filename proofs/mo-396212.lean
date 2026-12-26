import OMAStatements.S_mo_396212
import Mathlib

namespace OMA_H_S
open OMA.S_mo_396212

theorem solve (q : ℕ → ℕ → ℂ) (δ : ℝ) (hδ : 0 < δ) (hq : ∀ i j, δ ≤ ‖1 - q i j‖)
    (b : ℕ → ℕ → ℂ) (hb : IsLocalClass b) :
    ∃! a, IsLocalClass a ∧ ∀ i j, a i j - q i j * a i j = b i j := by
  have h0 : ∀ i j, (1 - q i j) ≠ 0 := fun i j h => by
    have := hq i j; rw [h, norm_zero] at this; linarith
  refine ⟨fun i j => b i j / (1 - q i j), ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) ((hb r hr).mul_left δ⁻¹)
    rw [norm_div, ← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (norm_nonneg _) hδ (hq _ _)) (by positivity)
  · intro i j
    have := h0 i j
    field_simp
  · rintro a ⟨_, ha⟩
    funext i j
    rw [eq_div_iff (h0 i j), ← ha i j]; ring

theorem rho_smul (c : ℂ) (hc : c ≠ 0) (p : ℂ × ℂ) (hp : p ≠ 0) :
    rho (c • p) = Real.log (‖c‖ ^ 2) + rho p := by
  have h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by
    intro h
    have h1 : ‖p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    have h2 : ‖p.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    exact hp (Prod.ext (by simpa using h1) (by simpa using h2))
  unfold rho
  rw [← Real.log_mul (by simpa using hc) h]
  congr 1
  simp [mul_pow]; ring

theorem rho_cd (p : ℂ × ℂ) (hp : p ≠ 0) : ContDiffAt ℝ 2 rho p := by
  have h : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by
    intro h
    have h1 : ‖p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    have h2 : ‖p.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    exact hp (Prod.ext (by simpa using h1) (by simpa using h2))
  unfold rho
  exact ((contDiffAt_fst.norm_sq ℂ).add (contDiffAt_snd.norm_sq ℂ)).log h

theorem noddb (c : ℂ) (hc : 1 < ‖c‖) (u : ℂ × ℂ → ℂ) (hu : ContDiffOn ℝ 2 u {0}ᶜ)
    (hi : ∀ p, p ≠ 0 → u (c • p) = u p)
    (hl : ∀ p, p ≠ 0 → ∀ v, levi u p v = levi (fun q => (rho q : ℂ)) p v) : False := by
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hc; linarith
  have hK : IsCompact (Metric.closedBall (0 : ℂ × ℂ) ‖c‖ ∩ {q | 1 ≤ ‖q‖}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : Metric.closedBall (0 : ℂ × ℂ) ‖c‖ ∩ {q | 1 ≤ ‖q‖} ⊆ {0}ᶜ := by
    rintro q ⟨_, hq⟩ rfl
    simp at hq; linarith
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn.mono hsub)
  have hpow : ∀ (k : ℕ) (q : ℂ × ℂ), q ≠ 0 → u (c ^ k • q) = u q := by
    intro k q hq
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, hi _ (smul_ne_zero (pow_ne_zero _ hc0) hq), ih]
  have hb : ∀ p : ℂ × ℂ, 1 ≤ ‖p‖ → ‖u p‖ ≤ M := by
    intro p hp
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hp hc
    have hp0 : p ≠ 0 := by
      rintro rfl; simp at hp; linarith
    have hq0 : (c ^ k)⁻¹ • p ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero _ hc0)) hp0
    have e := hpow k _ hq0
    rw [smul_inv_smul₀ (pow_ne_zero _ hc0)] at e
    rw [e]
    have hpos : 0 < ‖c‖ ^ k := by positivity
    refine hM _ ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ hpos]
      rw [pow_succ] at hk2; exact hk2.le
    · show 1 ≤ ‖(c ^ k)⁻¹ • p‖
      rw [norm_smul, norm_inv, norm_pow, le_inv_mul_iff₀ hpos, mul_one]
      exact hk1
  let P : ℂ → ℂ × ℂ := fun ζ => (ζ, 1)
  have hP0 : ∀ ζ, P ζ ≠ 0 := fun ζ h => one_ne_zero (congrArg Prod.snd h)
  have hPc : ContDiff ℝ 2 P := contDiff_id.prodMk contDiff_const
  let f : ℂ → ℂ := fun ζ => u (P ζ)
  let g : ℂ → ℂ := fun ζ => (rho (P ζ) : ℂ)
  have hf : ∀ ζ, ContDiffAt ℝ 2 f ζ := fun ζ =>
    (hu.contDiffAt (isOpen_compl_singleton.mem_nhds (hP0 ζ))).comp ζ hPc.contDiffAt
  have hg : ∀ ζ, ContDiffAt ℝ 2 g ζ := fun ζ =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp ζ ((rho_cd _ (hP0 ζ)).comp ζ hPc.contDiffAt)
  have htr : ∀ (F : ℂ → ℂ) (a : ℂ), Laplacian.laplacian (fun z => F (a + z)) 0
      = Laplacian.laplacian F a := by
    intro F a
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_comp_add_left, add_zero]
  have hfg : ∀ ζ, Laplacian.laplacian f ζ = Laplacian.laplacian g ζ := by
    intro ζ
    have h := hl (P ζ) (hP0 ζ) (1, 0)
    unfold levi at h
    have e : ∀ z : ℂ, P ζ + z • ((1 : ℂ), (0 : ℂ)) = P (ζ + z) := by
      intro z; simp [P]
    simp only [e] at h
    rw [← htr f ζ, ← htr g ζ]; exact h
  have hharm : ∀ ζ, InnerProductSpace.HarmonicAt (f - g) ζ := by
    intro ζ
    refine ⟨(hf ζ).sub (hg ζ), Filter.Eventually.of_forall fun z => ?_⟩
    have := (hf z).laplacian_add (hg z).neg
    have e1 : (fun x => -g x) = -g := rfl
    rw [e1, ← sub_eq_add_neg, InnerProductSpace.laplacian_neg, Pi.neg_apply, hfg z] at this
    rw [this]
    simp
  have key : ∀ R : ℝ, 0 < R → ((f - g) 0).re ≤ M - Real.log (R ^ 2 + 1) := by
    intro R hR
    have hh : InnerProductSpace.HarmonicOnNhd (Complex.reCLM ∘ (f - g))
        (Metric.closedBall 0 |R|) := fun z _ => (hharm z).comp_CLM Complex.reCLM
    have h1 := hh.circleAverage_eq
    change _ = ((f - g) 0).re at h1
    rw [← h1]
    refine Real.circleAverage_mono_on_of_le_circle ?_ ?_
    · refine ContinuousOn.circleIntegrable' ?_
      exact fun z _ => (Complex.reCLM.continuous.continuousAt.comp
        ((hharm z).1.continuousAt)).continuousWithinAt
    · intro z hz
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR] at hz
      have h2 : ‖u (P z)‖ ≤ M := hb _ (by simp [P, Prod.norm_def])
      have h3 : (u (P z)).re ≤ M := (Complex.re_le_norm _).trans h2
      have h4 : rho (P z) = Real.log (R ^ 2 + 1) := by simp [rho, P, hz]
      simp [f, g, h4]
      linarith
  set A := ((f - g) 0).re with hA
  have hR : 0 < Real.exp (|M - A| + 1) := Real.exp_pos _
  have h1 := key _ hR
  have h2 : Real.log (Real.exp (|M - A| + 1)) ≤ Real.log (Real.exp (|M - A| + 1) ^ 2 + 1) := by
    refine Real.log_le_log hR ?_
    nlinarith [sq_nonneg (Real.exp (|M - A| + 1) - 1)]
  rw [Real.log_exp] at h2
  linarith [le_abs_self (M - A)]

end OMA_H_S

open OMA.S_mo_396212 in
theorem OMA.solution : type_of% @OMA.S_mo_396212.main := by
  refine ⟨fun c hc => ⟨fun b hb => ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · refine OMA_H_S.solve (fun i j => c ^ (i + j + 3)) (‖c‖ - 1) (by linarith) (fun i j => ?_) b hb
    have h1 : ‖c‖ ≤ ‖c ^ (i + j + 3)‖ := by
      rw [norm_pow]; exact le_self_pow₀ hc.le (by omega)
    have h2 := norm_sub_norm_le (c ^ (i + j + 3)) 1
    rw [norm_one, norm_sub_rev] at h2
    linarith
  · refine OMA_H_S.solve (fun i j => (c ^ (i + j + 3))⁻¹) (1 - ‖c‖⁻¹)
      (sub_pos.2 (inv_lt_one_of_one_lt₀ hc)) (fun i j => ?_) b hb
    have h1 : ‖c‖ ≤ ‖c ^ (i + j + 3)‖ := by
      rw [norm_pow]; exact le_self_pow₀ hc.le (by omega)
    have h2 := norm_sub_norm_le (1 : ℂ) (c ^ (i + j + 3))⁻¹
    rw [norm_one, norm_inv] at h2
    have h3 := inv_anti₀ (by linarith : (0 : ℝ) < ‖c‖) h1
    linarith
  · intro p hp v
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; linarith
    have h1 : HasFDerivAt (fun q => rho (c • q))
        ((fderiv ℝ rho (c • p)).comp (c • ContinuousLinearMap.id ℝ (ℂ × ℂ))) p :=
      (((OMA_H_S.rho_cd _ (smul_ne_zero hc0 hp)).differentiableAt (by norm_num)).hasFDerivAt).comp p
        ((c • ContinuousLinearMap.id ℝ (ℂ × ℂ)).hasFDerivAt)
    have h2 : HasFDerivAt (fun q => rho (c • q)) (fderiv ℝ rho p) p := by
      refine ((((OMA_H_S.rho_cd p hp).differentiableAt (by norm_num)).hasFDerivAt).const_add
        (Real.log (‖c‖ ^ 2))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
      exact OMA_H_S.rho_smul c hc0 q hq
    exact congrArg (fun L => L v) (h1.unique h2)
  · rintro ⟨u, hu, hi, hl⟩
    exact OMA_H_S.noddb c hc u hu hi hl
  · intro V V' _ _ _ _
    have hz : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (w : W),
        exteriorPower.ιMulti ℂ 2 ![(0 : W), w] = 0 := fun W _ _ w =>
      (exteriorPower.ιMulti ℂ 2).map_coord_zero (0 : Fin 2) rfl
    refine ⟨⟨fun x => ?_, fun x y z => ?_⟩, fun ψ hψ => ?_, fun h => ?_⟩
    · have : exteriorPower.ιMulti ℂ 2 ![x.1, x.1] = 0 :=
        (exteriorPower.ιMulti ℂ 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
      exact Prod.ext rfl this
    · exact Prod.ext rfl (hz V z.1)
    · let I : V' →ₗ[ℂ] Free2 V' := LinearMap.inl ℂ V' (⋀[ℂ]^2 V')
      let F : Free2 V →ₗ[ℂ] V := LinearMap.fst ℂ V (⋀[ℂ]^2 V)
      let J : ⋀[ℂ]^2 V →ₗ[ℂ] Free2 V := LinearMap.inr ℂ V (⋀[ℂ]^2 V)
      let S : Free2 V' →ₗ[ℂ] ⋀[ℂ]^2 V' := LinearMap.snd ℂ V' (⋀[ℂ]^2 V')
      let f : V' →ₗ[ℂ] V := F ∘ₗ ψ ∘ₗ I
      let χ : Free2 V' →ₗ[ℂ] Free2 V := J ∘ₗ exteriorPower.map 2 f ∘ₗ S
      have hψ1 : ∀ x : Free2 V', ψ x = ψ (I x.1) := by
        let K : ⋀[ℂ]^2 V' →ₗ[ℂ] Free2 V' := LinearMap.inr ℂ V' (⋀[ℂ]^2 V')
        have h0 : ψ ∘ₗ K = 0 := by
          apply exteriorPower.linearMap_ext
          ext m
          have e : m = ![m 0, m 1] := by
            ext i; fin_cases i <;> rfl
          have := hψ (I (m 0)) (I (m 1))
          simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
            LinearMap.zero_apply]
          rw [e]; exact this
        intro x
        have hx : x = I x.1 + K x.2 := by
          exact Prod.ext (add_zero x.1).symm (zero_add x.2).symm
        have h1 := LinearMap.congr_fun h0 x.2
        rw [LinearMap.comp_apply, LinearMap.zero_apply] at h1
        conv_lhs => rw [hx]
        rw [map_add, h1, add_zero]
      refine ⟨χ, fun t x y => ?_⟩
      have hfst : ∀ z : Free2 V', ((t • ψ + t ^ 2 • χ) z).1 = t • f z.1 := by
        intro z
        show t • (ψ z).1 + t ^ 2 • (0 : V) = t • (ψ (I z.1)).1
        rw [smul_zero, add_zero, ← hψ1]
      have hL : (t • ψ + t ^ 2 • χ) (Free2.br x y) = t ^ 2 • χ (Free2.br x y) := by
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hψ, smul_zero, zero_add]
      rw [hL]
      refine Prod.ext ?_ ?_
      · show t ^ 2 • (0 : V) = 0
        rw [smul_zero]
      · show t ^ 2 • exteriorPower.map 2 f (exteriorPower.ιMulti ℂ 2 ![x.1, y.1])
          = exteriorPower.ιMulti ℂ 2 ![((t • ψ + t ^ 2 • χ) x).1, ((t • ψ + t ^ 2 • χ) y).1]
        rw [hfst, hfst, exteriorPower.map_apply_ιMulti]
        have e : (![t • f x.1, t • f y.1] : Fin 2 → V) = fun i => t • (f ∘ ![x.1, y.1]) i := by
          ext i; fin_cases i <;> rfl
        rw [e]
        have := (exteriorPower.ιMulti ℂ 2).toMultilinearMap.map_smul_univ (fun _ => t)
          (f ∘ ![x.1, y.1])
        simp only [Fin.prod_const, AlternatingMap.coe_multilinearMap] at this
        rw [this]
    · have : ∃ v w : V, exteriorPower.ιMulti ℂ 2 ![v, w] ≠ 0 := by
        obtain ⟨s, hs, hli⟩ := (Module.le_rank_iff (R := ℂ) (M := V) (n := 2)).1 (by exact_mod_cast h) |>
          fun ⟨g, hg⟩ => (⟨g, trivial, hg⟩ : ∃ g : Fin 2 → V, True ∧ LinearIndependent ℂ g)
        have hne := (exteriorPower.ιMulti_family_linearIndependent_field (n := 2) hli)
        refine ⟨s 0, s 1, ?_⟩
        have h1 := hne.ne_zero ⟨Finset.univ, by simp⟩
        intro h0
        apply h1
        unfold exteriorPower.ιMulti_family
        have e : (s ∘ Set.powersetCard.ofFinEmbEquiv.symm
            (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin 2) 2)) = ![s 0, s 1] := by
          have : ∀ o : Fin 2 ↪o Fin 2, ⇑o = id := by
            intro o
            have h01 : o 0 < o 1 := o.strictMono (by decide)
            funext i
            have a := (o 0).isLt
            have b := (o 1).isLt
            rw [Fin.lt_def] at h01
            fin_cases i <;> apply Fin.ext <;> simp <;> omega
          rw [this]
          ext i; fin_cases i <;> rfl
        rw [e]; exact h0
      obtain ⟨v, w, hvw⟩ := this
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hvw
      exact ⟨φ ∘ₗ (LinearMap.snd ℂ V (⋀[ℂ]^2 V) : Free2 V →ₗ[ℂ] ⋀[ℂ]^2 V),
        ((v, 0) : V × ⋀[ℂ]^2 V), ((w, 0) : V × ⋀[ℂ]^2 V), hφ⟩
