import OMAReductions.R_mo_283568_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568.R1.H4.R1.H2` (compact embedding of `H⁴(S²)` in `C¹`, limits in `C²`).

- `H1`: `C²` bound on a shell for the radial extension, uniform on `H⁴` balls.
- `H2`: Hölder `1/2` bound for the second derivative, uniform on `H⁴` balls.

The Arzelà-Ascoli argument for 2-jets, the regularity of the limit and the homogeneity argument
are proved here.
-/

namespace OMA.R_mo_283568_R1_H4_R1_H2_R1

open OMA.S_mo_283568 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-- `C²` a priori bound for polynomial functions with bounded `H⁴` norm, on a shell. -/
def H1 : Prop :=
  ∀ C : ℝ, ∃ M : ℝ, ∀ P : MvPolynomial (Fin 3) ℝ,
    sphereH4NormSq (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P) ≤ C →
    ∀ y : E3, 1 / 4 < ‖y‖ → ‖y‖ < 4 →
      ‖radialExtend (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P) y‖ ≤ M ∧
      ‖fderiv ℝ (radialExtend (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P)) y‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ
        (radialExtend (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P))) y‖ ≤ M

/-- Hölder `1/2` a priori bound for the second derivative, on a shell. -/
def H2 : Prop :=
  ∀ C : ℝ, ∃ M : ℝ, ∀ P : MvPolynomial (Fin 3) ℝ,
    sphereH4NormSq (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P) ≤ C →
    ∀ y z : E3, 1 / 4 < ‖y‖ → ‖y‖ < 4 → 1 / 4 < ‖z‖ → ‖z‖ < 4 →
      ‖fderiv ℝ (fderiv ℝ
          (radialExtend (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P))) y -
        fderiv ℝ (fderiv ℝ
          (radialExtend (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P))) z‖ ≤
        M * Real.sqrt ‖y - z‖

section Helpers

private lemma contDiffOn_eval {s : Set E3} {g : Fin 3 → E3 → ℝ}
    (hg : ∀ k, ContDiffOn ℝ 2 (g k) s) (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (fun y => MvPolynomial.eval (fun k => g k y) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (hg n)

private lemma radial_poly {f : S2 → ℝ} (P : MvPolynomial (Fin 3) ℝ)
    (hP : ∀ x : S2, f x = MvPolynomial.eval (fun k => (x : E3) k) P) :
    ContDiffOn ℝ 2 (radialExtend f) {0}ᶜ := by
  have h : ContDiffOn ℝ 2 (fun y : E3 =>
      MvPolynomial.eval (fun k => ‖y‖⁻¹ * y k) P) {0}ᶜ := by
    refine contDiffOn_eval (fun k => ?_) P
    refine ContDiffOn.mul (ContDiffOn.inv ?_ ?_) (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    · exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
    · exact fun y hy => norm_ne_zero_iff.mpr hy
  refine h.congr fun y hy => ?_
  unfold radialExtend
  rw [dif_neg (show ¬ y = 0 from hy), hP]
  simp

private lemma radial_val (f : S2 → ℝ) (x : S2) : radialExtend f (x : E3) = f x := by
  have hx : ‖(x : E3)‖ = 1 := by simp
  have h0 : (x : E3) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx
  unfold radialExtend
  rw [dif_neg h0]
  congr 1
  apply Subtype.ext
  simp [hx]

private lemma radial_point {y : E3} (hy : y ≠ 0) :
    ∃ x : S2, (x : E3) = ‖y‖⁻¹ • y ∧ ∀ f : S2 → ℝ, radialExtend f y = f x := by
  refine ⟨⟨‖y‖⁻¹ • y, ?_⟩, rfl, fun f => ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)
  · unfold radialExtend
    rw [dif_neg hy]

private lemma radial_smul (f : S2 → ℝ) {c : ℝ} (hc : 0 < c) (y : E3) :
    radialExtend f (c • y) = radialExtend f y := by
  by_cases hy : y = 0
  · rw [hy, smul_zero]
  · have hcy : c • y ≠ 0 := smul_ne_zero hc.ne' hy
    obtain ⟨x, hx, hfx⟩ := radial_point hy
    obtain ⟨x', hx', hfx'⟩ := radial_point hcy
    rw [hfx, hfx']
    congr 1
    apply Subtype.ext
    rw [hx, hx', norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
    congr 1
    have := norm_ne_zero_iff.mpr hy
    field_simp

private lemma shell_compact : IsCompact {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} := by
  refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro y hy
    simpa using hy.2

/-- Arzelà-Ascoli for three sequences at the same time. -/
private lemma jet_ascoli {F0 F1 F2 : Type*}
    [NormedAddCommGroup F0] [NormedSpace ℝ F0] [FiniteDimensional ℝ F0]
    [NormedAddCommGroup F1] [NormedSpace ℝ F1] [FiniteDimensional ℝ F1]
    [NormedAddCommGroup F2] [NormedSpace ℝ F2] [FiniteDimensional ℝ F2]
    {K : Set E3} (hKc : IsCompact K) (a : ℕ → E3 → F0) (b : ℕ → E3 → F1) (c : ℕ → E3 → F2) (M : ℝ)
    (ha : ∀ n, ContinuousOn (a n) K) (hb : ∀ n, ContinuousOn (b n) K)
    (hc : ∀ n, ContinuousOn (c n) K)
    (hM : ∀ n, ∀ y ∈ K, ‖a n y‖ ≤ M ∧ ‖b n y‖ ≤ M ∧ ‖c n y‖ ≤ M)
    (heq : ∀ x : K, ∀ ε : ℝ, 0 < ε → ∀ᶠ y : K in 𝓝 x, ∀ n,
      ‖a n x - a n y‖ < ε ∧ ‖b n x - b n y‖ < ε ∧ ‖c n x - c n y‖ < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (G : E3 → F0) (G1 : E3 → F1) (G2 : E3 → F2),
      ContinuousOn G2 K ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ K, ‖G y - a (φ n) y‖ < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ K, ‖G1 y - b (φ n) y‖ < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ K, ‖G2 y - c (φ n) y‖ < ε) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have : ProperSpace (F0 × F1 × F2) := FiniteDimensional.proper ℝ _
  have hcont : ∀ n, Continuous (fun y : K => ((a n y, b n y, c n y) : F0 × F1 × F2)) := by
    intro n
    exact (continuousOn_iff_continuous_domRestrict.mp (ha n)).prodMk
      ((continuousOn_iff_continuous_domRestrict.mp (hb n)).prodMk
        (continuousOn_iff_continuous_domRestrict.mp (hc n)))
  let Φ : ℕ → BoundedContinuousFunction K (F0 × F1 × F2) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨_, hcont n⟩
  have hequi : Equicontinuous (fun n => (Φ n : K → F0 × F1 × F2)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [heq x₀ ε hε] with y hy n
    have h := hy n
    change dist ((a n x₀, b n x₀, c n x₀) : F0 × F1 × F2) (a n y, b n y, c n y) < ε
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [dist_eq_norm]; exact h.1
    · rw [dist_eq_norm]; exact h.2.1
    · rw [dist_eq_norm]; exact h.2.2
  have hcomp : IsCompact (closure (Set.range Φ)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : F0 × F1 × F2) M)
      (isCompact_closedBall _ _) (Set.range Φ) ?_ ?_
    · rintro f x ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff]
      have h := hM n x x.2
      change ‖((a n x, b n x, c n x) : F0 × F1 × F2)‖ ≤ M
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le h.1 (max_le h.2.1 h.2.2)
    · intro x₀ U hU
      filter_upwards [hequi x₀ U hU] with x hx
      rintro ⟨_, n, rfl⟩
      exact hx n
  obtain ⟨Ψ, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := Φ) fun n => subset_closure ⟨n, rfl⟩
  have hU := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  classical
  let J : E3 → F0 × F1 × F2 := fun y => if h : y ∈ K then Ψ ⟨y, h⟩ else 0
  have hJ : ∀ y : K, J y = Ψ y := fun y => dif_pos y.2
  have hUJ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ K,
      dist (J y) ((a (φ n) y, b (φ n) y, c (φ n) y) : F0 × F1 × F2) < ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hU ε hε] with n hn y hy
    have h := hn ⟨y, hy⟩
    rw [← hJ ⟨y, hy⟩] at h
    exact h
  refine ⟨φ, hφ, fun y => (J y).1, fun y => (J y).2.1, fun y => (J y).2.2, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : K.domRestrict (fun y => (J y).2.2) = fun y : K => (Ψ y).2.2 := by
      funext y
      exact congrArg (fun q : F0 × F1 × F2 => q.2.2) (hJ y)
    rw [h]
    exact (Ψ.continuous.snd).snd
  · intro ε hε
    filter_upwards [hUJ ε hε] with n hn y hy
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (le_max_left _ _) (hn y hy)
  · intro ε hε
    filter_upwards [hUJ ε hε] with n hn y hy
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hn y hy)
  · intro ε hε
    filter_upwards [hUJ ε hε] with n hn y hy
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (hn y hy)

private lemma tuo_of_norm {F : Type*} [NormedAddCommGroup F] {K : Set E3} {f : ℕ → E3 → F}
    {G : E3 → F} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ K, ‖G y - f n y‖ < ε) :
    TendstoUniformlyOn f G atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h ε hε] with n hn y hy
  rw [dist_eq_norm]
  exact hn y hy

/-- Compactness of a sequence with uniform `C^{2,1/2}` bounds on a shell. -/
private lemma jet_compact (g : ℕ → E3 → ℝ) (M N : ℝ)
    (hg : ∀ n, ContDiffOn ℝ 2 (g n) {0}ᶜ)
    (hM : ∀ n (y : E3), 1 / 4 < ‖y‖ → ‖y‖ < 4 →
      ‖g n y‖ ≤ M ∧ ‖fderiv ℝ (g n) y‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ (g n)) y‖ ≤ M)
    (hN : ∀ n (y z : E3), 1 / 4 < ‖y‖ → ‖y‖ < 4 → 1 / 4 < ‖z‖ → ‖z‖ < 4 →
      ‖fderiv ℝ (fderiv ℝ (g n)) y - fderiv ℝ (fderiv ℝ (g n)) z‖ ≤ N * Real.sqrt ‖y - z‖) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (G : E3 → ℝ) (G1 : E3 → E3 →L[ℝ] ℝ)
      (G2 : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ),
      ContinuousOn G2 {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} ∧
      TendstoUniformlyOn (fun n => g (φ n)) G atTop {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (g (φ n))) G1 atTop
        {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (g (φ n)))) G2 atTop
        {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} := by
  set K : Set E3 := {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} with hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp shell_compact
  have hopen : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hg1 : ∀ n, ContDiffOn ℝ 1 (fderiv ℝ (g n)) {0}ᶜ := fun n =>
    (hg n).fderiv_of_isOpen hopen (by norm_num)
  have hg2 : ∀ n, ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ (g n))) {0}ᶜ := fun n =>
    (hg1 n).fderiv_of_isOpen hopen (by norm_num)
  have hK0 : K ⊆ ({0}ᶜ : Set E3) := by
    intro y hy h0
    have h0' : y = 0 := h0
    have := hy.1
    rw [h0', norm_zero] at this
    norm_num at this
  have hKs : ∀ y ∈ K, 1 / 4 < ‖y‖ ∧ ‖y‖ < 4 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have heq : ∀ x₀ : K, ∀ ε : ℝ, 0 < ε → ∀ᶠ y : K in 𝓝 x₀, ∀ n,
      ‖g n x₀ - g n y‖ < ε ∧ ‖fderiv ℝ (g n) x₀ - fderiv ℝ (g n) y‖ < ε ∧
        ‖fderiv ℝ (fderiv ℝ (g n)) x₀ - fderiv ℝ (fderiv ℝ (g n)) y‖ < ε := by
    intro x₀ ε hε
    have hball : ∀ z ∈ Metric.ball (x₀ : E3) (1 / 4), 1 / 4 < ‖z‖ ∧ ‖z‖ < 4 := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 := x₀.2.1
      have h2 := x₀.2.2
      have h3 := norm_sub_norm_le (x₀ : E3) z
      have h4 := norm_sub_norm_le z (x₀ : E3)
      rw [norm_sub_rev] at h3
      constructor <;> linarith
    have hball0 : ∀ z ∈ Metric.ball (x₀ : E3) (1 / 4), z ∈ ({0}ᶜ : Set E3) := by
      intro z hz h0
      have h0' : z = 0 := h0
      have := (hball z hz).1
      rw [h0', norm_zero] at this
      norm_num at this
    have hlim : Tendsto (fun y : K => |M| * ‖(x₀ : E3) - y‖ + |N| * Real.sqrt ‖(x₀ : E3) - y‖)
        (𝓝 x₀) (𝓝 0) := by
      have hcont : Continuous (fun y : K =>
          |M| * ‖(x₀ : E3) - y‖ + |N| * Real.sqrt ‖(x₀ : E3) - y‖) := by fun_prop
      have h := hcont.tendsto x₀
      simpa using h
    have hnear : ∀ᶠ y : K in 𝓝 x₀, (y : E3) ∈ Metric.ball (x₀ : E3) (1 / 4) :=
      continuous_subtype_val.continuousAt.eventually (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [hnear, hlim.eventually (gt_mem_nhds hε)] with y hy hyε n
    have hx0 : (x₀ : E3) ∈ Metric.ball (x₀ : E3) (1 / 4) := Metric.mem_ball_self (by norm_num)
    have hconv := convex_ball (x₀ : E3) (1 / 4 : ℝ)
    have hs0 : 0 ≤ |N| * Real.sqrt ‖(x₀ : E3) - y‖ := by positivity
    have hs1 : 0 ≤ |M| * ‖(x₀ : E3) - y‖ := by positivity
    have e0 : ‖g n x₀ - g n y‖ ≤ |M| * ‖(x₀ : E3) - y‖ :=
      hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => ((hg n).contDiffAt (hopen.mem_nhds (hball0 z hz))).differentiableAt (by norm_num))
        (fun z hz => ((hM n z (hball z hz).1 (hball z hz).2).2.1).trans (le_abs_self M)) hy hx0
    have e1 : ‖fderiv ℝ (g n) x₀ - fderiv ℝ (g n) y‖ ≤ |M| * ‖(x₀ : E3) - y‖ :=
      hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => ((hg1 n).contDiffAt (hopen.mem_nhds (hball0 z hz))).differentiableAt (by norm_num))
        (fun z hz => ((hM n z (hball z hz).1 (hball z hz).2).2.2).trans (le_abs_self M)) hy hx0
    have e2 : ‖fderiv ℝ (fderiv ℝ (g n)) x₀ - fderiv ℝ (fderiv ℝ (g n)) y‖ ≤
        |N| * Real.sqrt ‖(x₀ : E3) - y‖ :=
      (hN n x₀ y (hball _ hx0).1 (hball _ hx0).2 (hball _ hy).1 (hball _ hy).2).trans
        (mul_le_mul_of_nonneg_right (le_abs_self N) (Real.sqrt_nonneg _))
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨φ, hφ, G, G1, G2, h0, h1, h2, h3⟩ := jet_ascoli shell_compact g
    (fun n => fderiv ℝ (g n)) (fun n => fderiv ℝ (fderiv ℝ (g n))) M
    (fun n => (hg n).continuousOn.mono hK0) (fun n => (hg1 n).continuousOn.mono hK0)
    (fun n => (hg2 n).continuousOn.mono hK0)
    (fun n y hy => hM n y (hKs y hy).1 (hKs y hy).2) heq
  exact ⟨φ, hφ, G, G1, G2, h0, tuo_of_norm h1, tuo_of_norm h2, tuo_of_norm h3⟩

end Helpers

theorem main : H1 → H2 → OMA.R_mo_283568_R1_H4_R1.H2 := by
  intro h1 h2 f C hP hC
  choose P hP using hP
  have hfP : ∀ n, f n = fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) (P n) :=
    fun n => funext (hP n)
  obtain ⟨M, hM⟩ := h1 C
  obtain ⟨N, hN⟩ := h2 C
  have hbd : ∀ n, sphereH4NormSq (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) (P n)) ≤ C :=
    fun n => by rw [← hfP n]; exact hC n
  have hg : ∀ n, ContDiffOn ℝ 2 (radialExtend (f n)) {0}ᶜ := fun n => radial_poly (P n) (hP n)
  obtain ⟨φ, hφ, G, G1, G2, hG2c, hu0, hu1, hu2⟩ := jet_compact (fun n => radialExtend (f n)) M N hg
    (fun n => by rw [hfP n]; exact hM (P n) (hbd n))
    (fun n => by rw [hfP n]; exact hN (P n) (hbd n))
  set V : Set E3 := {y : E3 | 1 / 2 < ‖y‖ ∧ ‖y‖ < 2} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hVK : V ⊆ {y : E3 | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 2} := fun y hy => ⟨hy.1.le, hy.2.le⟩
  have hopen : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hV0 : ∀ y ∈ V, y ≠ 0 := by
    intro y hy h0
    have := hy.1
    rw [h0, norm_zero] at this
    norm_num at this
  have hSV : ∀ x : S2, (x : E3) ∈ V := by
    intro x
    have hx : ‖(x : E3)‖ = 1 := by simp
    exact ⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩
  have hd0 : ∀ y ∈ V, HasFDerivAt G (G1 y) y := by
    intro y hy
    refine hasFDerivAt_of_tendstoUniformlyOn hVo (hu1.mono hVK) (fun n z hz => ?_)
      (fun z hz => hu0.tendsto_at (hVK hz)) hy
    exact (((hg (φ n)).contDiffAt (hopen.mem_nhds (hV0 z hz))).differentiableAt
      (by norm_num)).hasFDerivAt
  have hd1 : ∀ y ∈ V, HasFDerivAt G1 (G2 y) y := by
    intro y hy
    refine hasFDerivAt_of_tendstoUniformlyOn hVo (hu2.mono hVK) (fun n z hz => ?_)
      (fun z hz => hu1.tendsto_at (hVK hz)) hy
    exact ((((hg (φ n)).fderiv_of_isOpen (m := 1) hopen (by norm_num)).contDiffAt
      (hopen.mem_nhds (hV0 z hz))).differentiableAt (by norm_num)).hasFDerivAt
  have hG1C : ContDiffOn ℝ 1 G1 V := by
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 0) (f := G1) hVo).mpr
      ⟨fun y hy => (hd1 y hy).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.mpr ((hG2c.mono hVK).congr fun y hy => (hd1 y hy).fderiv)⟩
    rwa [zero_add] at h
  have hGC : ContDiffOn ℝ 2 G V := by
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 1) (f := G) hVo).mpr
      ⟨fun y hy => (hd0 y hy).differentiableAt.differentiableWithinAt, by simp,
        hG1C.congr fun y hy => (hd0 y hy).fderiv⟩
    have h12 : (1 : WithTop ℕ∞) + 1 = 2 := one_add_one_eq_two
    rwa [h12] at h
  let u : S2 → ℝ := fun x => G x
  have huG : ∀ y ∈ V, radialExtend u y = G y := by
    intro y hy
    obtain ⟨x, hx, hfx⟩ := radial_point (hV0 y hy)
    rw [hfx]
    have ha := hu0.tendsto_at (hVK (hSV x))
    have hb := hu0.tendsto_at (hVK hy)
    refine tendsto_nhds_unique ha (hb.congr fun n => ?_)
    rw [hfx, radial_val]
  refine ⟨φ, hφ, u, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    have hy0 : y₀ ≠ 0 := hy₀
    have hn : 0 < ‖y₀‖ := norm_pos_iff.mpr hy0
    have hc : 0 < ‖y₀‖⁻¹ := inv_pos.mpr hn
    have hmem : ‖y₀‖⁻¹ • y₀ ∈ V := by
      have h1 : ‖‖y₀‖⁻¹ • y₀‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hn.ne'
      exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
    have h1 : ContDiffAt ℝ 2 (radialExtend u) (‖y₀‖⁻¹ • y₀) :=
      (hGC.contDiffAt (hVo.mem_nhds hmem)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVo.mem_nhds hmem) huG)
    have h2 : ContDiffAt ℝ 2 (fun y : E3 => radialExtend u (‖y₀‖⁻¹ • y)) y₀ :=
      h1.comp y₀ (contDiff_const_smul _).contDiffAt
    have h3 : (fun y : E3 => radialExtend u (‖y₀‖⁻¹ • y)) = radialExtend u :=
      funext fun y => radial_smul u hc y
    rw [h3] at h2
    exact h2.contDiffWithinAt
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu0 ε hε] with n hn x
    have h := hn x (hVK (hSV x))
    rw [radial_val] at h
    exact h
  · intro i x
    have h1 : fderiv ℝ (radialExtend u) (x : E3) = G1 x := by
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hVo.mem_nhds (hSV x)) huG)]
      exact (hd0 x (hSV x)).fderiv
    unfold partialDeriv3
    rw [h1]
    have h2 := hu1.tendsto_at (hVK (hSV x))
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)).continuous.tendsto _).comp h2

end OMA.R_mo_283568_R1_H4_R1_H2_R1
