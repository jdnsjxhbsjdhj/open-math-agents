import OMAReductions.R_mo_294500_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H2_R1_H2

open OMA.S_mo_294500 MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

private noncomputable abbrev eVec {d : ℕ} (j : Fin d) : Space d :=
  EuclideanSpace.single j (1 : ℝ)

private noncomputable def partDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : Space d → E) (x : Space d) : E :=
  fderiv ℝ f x (eVec j)

private noncomputable def wordDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (Fin d) → (Space d → E) → (Space d → E)
  | [], f => f
  | j :: α, f => wordDeriv α (partDeriv j f)

private lemma norm_eVec {d : ℕ} (j : Fin d) : ‖eVec j‖ = 1 := by
  simp [eVec]

private lemma inner_eVec_right {d : ℕ} (v : Space d) (j : Fin d) : ⟪v, eVec j⟫ = v j := by
  simp [eVec, EuclideanSpace.inner_single_right]

private lemma partDeriv_contDiffOn {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (Space d)} (hW : IsOpen W) {f : Space d → E} (hf : ContDiffOn ℝ ∞ f W) (j : Fin d) :
    ContDiffOn ℝ ∞ (partDeriv j f) W := by
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) W := (contDiffOn_infty_iff_fderiv_of_isOpen hW).mp hf |>.2
  exact ((ContinuousLinearMap.apply ℝ E (eVec j)).contDiff).comp_contDiffOn hdf

private lemma wordDeriv_contDiffOn {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (Space d)} (hW : IsOpen W) {f : Space d → E} (hf : ContDiffOn ℝ ∞ f W)
    (α : List (Fin d)) :
    ContDiffOn ℝ ∞ (wordDeriv α f) W := by
  induction α generalizing f with
  | nil => exact hf
  | cons j α ih => exact ih (partDeriv_contDiffOn hW hf j)

private lemma partDeriv_contDiff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space d → E} (hf : ContDiff ℝ ∞ f) (j : Fin d) :
    ContDiff ℝ ∞ (partDeriv j f) := by
  rw [← contDiffOn_univ] at hf ⊢
  exact partDeriv_contDiffOn isOpen_univ hf j

private lemma wordDeriv_contDiff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space d → E} (hf : ContDiff ℝ ∞ f) (α : List (Fin d)) :
    ContDiff ℝ ∞ (wordDeriv α f) := by
  rw [← contDiffOn_univ] at hf ⊢
  exact wordDeriv_contDiffOn isOpen_univ hf α

private lemma partDeriv_congrOn {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (Space d)} (hW : IsOpen W) {f g : Space d → E} (hfg : Set.EqOn f g W) (j : Fin d) :
    Set.EqOn (partDeriv j f) (partDeriv j g) W := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hW.mem_nhds hx) hfg
  simp only [partDeriv, hev.fderiv_eq]

private lemma wordDeriv_congrOn {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (Space d)} (hW : IsOpen W) {f g : Space d → E} (hfg : Set.EqOn f g W)
    (α : List (Fin d)) :
    Set.EqOn (wordDeriv α f) (wordDeriv α g) W := by
  induction α generalizing f g with
  | nil => exact hfg
  | cons j α ih => exact ih (partDeriv_congrOn hW hfg j)

private lemma tsupport_partDeriv_subset {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : Space d → E) :
    tsupport (partDeriv j f) ⊆ tsupport f := by
  intro x hx
  by_contra hnot
  have hmem : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hnot
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hmem] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hfev : partDeriv j f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev.eventually_nhds] with y hy
    have hy' : f =ᶠ[𝓝 y] 0 := hy
    simp [partDeriv, hy'.fderiv_eq]
  have : x ∉ tsupport (partDeriv j f) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    exact hfev
  exact this hx

private lemma tsupport_wordDeriv_subset {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : List (Fin d)) (f : Space d → E) :
    tsupport (wordDeriv α f) ⊆ tsupport f := by
  induction α generalizing f with
  | nil => exact Subset.rfl
  | cons j α ih => exact (ih (partDeriv j f)).trans (tsupport_partDeriv_subset j f)

private lemma differentiableAt_of_contDiffOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set (Space d)} (hW : IsOpen W) {f : Space d → E}
    (hf : ContDiffOn ℝ ∞ f W) {x : Space d} (hx : x ∈ W) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hx)

private lemma partDeriv_add_on {d : ℕ} {W : Set (Space d)} (hW : IsOpen W)
    {f g : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) (j : Fin d) :
    Set.EqOn (partDeriv j (fun x => f x + g x)) (fun x => partDeriv j f x + partDeriv j g x) W := by
  intro x hx
  simp only [partDeriv]
  rw [fderiv_fun_add (differentiableAt_of_contDiffOn hW hf hx) (differentiableAt_of_contDiffOn hW hg hx)]
  simp

private lemma wordDeriv_add_on {d : ℕ} {W : Set (Space d)} (hW : IsOpen W)
    {f g : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) (α : List (Fin d)) :
    Set.EqOn (wordDeriv α (fun x => f x + g x)) (fun x => wordDeriv α f x + wordDeriv α g x) W := by
  induction α generalizing f g with
  | nil => intro x _; rfl
  | cons j α ih =>
    have h1 := wordDeriv_congrOn hW (partDeriv_add_on hW hf hg j) α
    have h2 := ih (partDeriv_contDiffOn hW hf j) (partDeriv_contDiffOn hW hg j)
    exact h1.trans h2

private lemma partDeriv_const_mul_on {d : ℕ} {W : Set (Space d)} (hW : IsOpen W)
    (a : ℝ) {f : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f W) (j : Fin d) :
    Set.EqOn (partDeriv j (fun x => a * f x)) (fun x => a * partDeriv j f x) W := by
  intro x hx
  simp only [partDeriv]
  rw [fderiv_const_mul (differentiableAt_of_contDiffOn hW hf hx)]
  simp

private lemma wordDeriv_const_mul_on {d : ℕ} {W : Set (Space d)} (hW : IsOpen W)
    (a : ℝ) {f : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f W) (α : List (Fin d)) :
    Set.EqOn (wordDeriv α (fun x => a * f x)) (fun x => a * wordDeriv α f x) W := by
  induction α generalizing f with
  | nil => intro x _; rfl
  | cons j α ih =>
    have h1 := wordDeriv_congrOn hW (partDeriv_const_mul_on hW a hf j) α
    have h2 := ih (partDeriv_contDiffOn hW hf j)
    exact h1.trans h2

private lemma partDeriv_mul_on {d : ℕ} {W : Set (Space d)} (hW : IsOpen W)
    {f g : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) (j : Fin d) :
    Set.EqOn (partDeriv j (fun x => f x * g x))
      (fun x => partDeriv j f x * g x + f x * partDeriv j g x) W := by
  intro x hx
  simp only [partDeriv]
  rw [fderiv_fun_mul (differentiableAt_of_contDiffOn hW hf hx) (differentiableAt_of_contDiffOn hW hg hx)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma partDeriv_sum_on {d : ℕ} {ι : Type*} {W : Set (Space d)} (hW : IsOpen W)
    (s : Finset ι) (F : ι → Space d → ℝ) (hF : ∀ i ∈ s, ContDiffOn ℝ ∞ (F i) W) (j : Fin d) :
    Set.EqOn (partDeriv j (fun x => ∑ i ∈ s, F i x))
      (fun x => ∑ i ∈ s, partDeriv j (F i) x) W := by
  intro x hx
  simp only [partDeriv]
  rw [fderiv_fun_sum (fun i hi => differentiableAt_of_contDiffOn hW (hF i hi) hx)]
  simp

private lemma wordDeriv_sum_on {d : ℕ} {ι : Type*} {W : Set (Space d)} (hW : IsOpen W)
    (s : Finset ι) (F : ι → Space d → ℝ) (hF : ∀ i ∈ s, ContDiffOn ℝ ∞ (F i) W)
    (α : List (Fin d)) :
    Set.EqOn (wordDeriv α (fun x => ∑ i ∈ s, F i x))
      (fun x => ∑ i ∈ s, wordDeriv α (F i) x) W := by
  induction α generalizing F with
  | nil => intro x _; rfl
  | cons j α ih =>
    have h1 := wordDeriv_congrOn hW (partDeriv_sum_on hW s F hF j) α
    have h2 := ih (fun i => partDeriv j (F i)) (fun i hi => partDeriv_contDiffOn hW (hF i hi) j)
    exact h1.trans h2

private lemma partDeriv_comp_affine {d : ℕ} (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ₀ : Space d) (a : ℝ) (j : Fin d) (x : Space d) :
    partDeriv j (fun ξ => f (a • (ξ - ξ₀))) x = a * partDeriv j f (a • (x - ξ₀)) := by
  let L : Space d → Space d := fun ξ => a • (ξ - ξ₀)
  have hL : HasFDerivAt L (a • ContinuousLinearMap.id ℝ (Space d)) x := by
    have hsub : HasFDerivAt (fun ξ => ξ - ξ₀) (ContinuousLinearMap.id ℝ (Space d)) x :=
      (hasFDerivAt_id x).sub_const ξ₀
    exact hsub.const_smul a
  have hf' : HasFDerivAt f (fderiv ℝ f (L x)) (L x) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hf'.comp x hL
  have heq := hcomp.fderiv
  simp only [partDeriv]
  change fderiv ℝ (f ∘ L) x (eVec j) = _
  rw [heq]
  simp [L]

private lemma wordDeriv_comp_affine {d : ℕ} (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (ξ₀ : Space d) (a : ℝ) (α : List (Fin d)) (x : Space d) :
    wordDeriv α (fun ξ => f (a • (ξ - ξ₀))) x = a ^ α.length * wordDeriv α f (a • (x - ξ₀)) := by
  induction α generalizing f with
  | nil => simp [wordDeriv]
  | cons j α ih =>
    have hcongr : Set.EqOn (partDeriv j (fun ξ => f (a • (ξ - ξ₀))))
        (fun ξ => a * partDeriv j f (a • (ξ - ξ₀))) Set.univ := fun ξ _ =>
      partDeriv_comp_affine f hf ξ₀ a j ξ
    have hcd_comp : ContDiff ℝ ∞ (fun ξ => partDeriv j f (a • (ξ - ξ₀))) := by
      have hL : ContDiff ℝ ∞ (fun ξ : Space d => a • (ξ - ξ₀)) :=
        ContDiff.smul (f := fun _ : Space d => a) (g := fun ξ : Space d => ξ - ξ₀)
          contDiff_const (contDiff_id.sub contDiff_const)
      exact (partDeriv_contDiff hf j).comp hL
    calc wordDeriv (j :: α) (fun ξ => f (a • (ξ - ξ₀))) x
        = wordDeriv α (partDeriv j (fun ξ => f (a • (ξ - ξ₀)))) x := rfl
      _ = wordDeriv α (fun ξ => a * partDeriv j f (a • (ξ - ξ₀))) x :=
          wordDeriv_congrOn isOpen_univ hcongr α (Set.mem_univ x)
      _ = a * wordDeriv α (fun ξ => partDeriv j f (a • (ξ - ξ₀))) x :=
          wordDeriv_const_mul_on isOpen_univ a hcd_comp.contDiffOn α (Set.mem_univ x)
      _ = a * (a ^ α.length * wordDeriv α (partDeriv j f) (a • (x - ξ₀))) := by
          rw [ih (partDeriv j f) (partDeriv_contDiff hf j)]
      _ = a ^ (j :: α).length * wordDeriv (j :: α) f (a • (x - ξ₀)) := by
          simp only [List.length_cons, pow_succ', wordDeriv]
          ring

private lemma wordDeriv_one_sub_cons {d : ℕ} (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (j : Fin d) (α : List (Fin d)) (x : Space d) :
    wordDeriv (j :: α) (fun ξ => 1 - f ξ) x = - wordDeriv (j :: α) f x := by
  have h1 : Set.EqOn (partDeriv j (fun ξ => 1 - f ξ)) (fun ξ => (-1 : ℝ) * partDeriv j f ξ) Set.univ := by
    intro ξ _
    simp only [partDeriv]
    rw [fderiv_const_sub]
    simp
  have h2 := wordDeriv_congrOn isOpen_univ h1 α (Set.mem_univ x)
  have h3 := wordDeriv_const_mul_on isOpen_univ (-1 : ℝ) (partDeriv_contDiff hf j).contDiffOn α (Set.mem_univ x)
  calc wordDeriv (j :: α) (fun ξ => 1 - f ξ) x
      = wordDeriv α (partDeriv j (fun ξ => 1 - f ξ)) x := rfl
    _ = wordDeriv α (fun ξ => (-1 : ℝ) * partDeriv j f ξ) x := h2
    _ = (-1 : ℝ) * wordDeriv α (partDeriv j f) x := h3
    _ = - wordDeriv (j :: α) f x := by simp [wordDeriv]

/-! ### Polynomial-decay derivative bounds `PolyBound` -/

private def PolyBound {d : ℕ} (W Ω : Set (Space d)) (ξ₀ : Space d) (p N : ℕ) (B : ℕ → ℝ)
    (f : Space d → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f W ∧
  ∀ α : List (Fin d), α.length ≤ N → ∀ ξ ∈ Ω,
    |wordDeriv α f ξ| ≤ B α.length * ‖ξ - ξ₀‖ ^ (-((p + α.length : ℕ) : ℝ))

private def mulBound : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, B₁, B₂ => B₁ 0 * B₂ 0
  | m + 1, B₁, B₂ =>
      mulBound m (fun k => B₁ (k + 1)) B₂ + mulBound m B₁ (fun k => B₂ (k + 1))

private lemma mulBound_nonneg (m : ℕ) {B₁ B₂ : ℕ → ℝ}
    (h1 : ∀ k, 0 ≤ B₁ k) (h2 : ∀ k, 0 ≤ B₂ k) :
    0 ≤ mulBound m B₁ B₂ := by
  induction m generalizing B₁ B₂ with
  | zero => exact mul_nonneg (h1 0) (h2 0)
  | succ m ih =>
    exact add_nonneg (ih (fun k => h1 (k + 1)) h2) (ih h1 (fun k => h2 (k + 1)))

private lemma PolyBound.mono_N {d : ℕ} {W Ω : Set (Space d)} {ξ₀ : Space d}
    {p N₁ N₂ : ℕ} {B : ℕ → ℝ} {f : Space d → ℝ}
    (h : PolyBound W Ω ξ₀ p N₂ B f) (hN : N₁ ≤ N₂) :
    PolyBound W Ω ξ₀ p N₁ B f :=
  ⟨h.1, fun α hα => h.2 α (hα.trans hN)⟩

private lemma PolyBound.partDeriv {d : ℕ} {W Ω : Set (Space d)} (hW : IsOpen W)
    {ξ₀ : Space d} {p N : ℕ} {B : ℕ → ℝ} {f : Space d → ℝ}
    (h : PolyBound W Ω ξ₀ p (N + 1) B f) (j : Fin d) :
    PolyBound W Ω ξ₀ (p + 1) N (fun k => B (k + 1)) (partDeriv j f) := by
  refine ⟨partDeriv_contDiffOn hW h.1 j, fun α hα ξ hξ => ?_⟩
  have hlen : (j :: α).length ≤ N + 1 := by simp [hα]
  have hstep := h.2 (j :: α) hlen ξ hξ
  simp only [List.length_cons, wordDeriv] at hstep
  have hexp : ((p + (α.length + 1) : ℕ) : ℝ) = ((p + 1 + α.length : ℕ) : ℝ) := by
    push_cast; ring
  rwa [hexp] at hstep

private lemma PolyBound.add {d : ℕ} {W Ω : Set (Space d)} (hW : IsOpen W) (hΩ : Ω ⊆ W)
    {ξ₀ : Space d} {p N : ℕ} {B₁ B₂ : ℕ → ℝ} {f g : Space d → ℝ}
    (hf : PolyBound W Ω ξ₀ p N B₁ f) (hg : PolyBound W Ω ξ₀ p N B₂ g) :
    PolyBound W Ω ξ₀ p N (fun k => B₁ k + B₂ k) (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun α hα ξ hξ => ?_⟩
  rw [wordDeriv_add_on hW hf.1 hg.1 α (hΩ hξ)]
  calc |wordDeriv α f ξ + wordDeriv α g ξ|
      ≤ |wordDeriv α f ξ| + |wordDeriv α g ξ| := abs_add_le _ _
    _ ≤ B₁ α.length * ‖ξ - ξ₀‖ ^ (-((p + α.length : ℕ) : ℝ)) +
        B₂ α.length * ‖ξ - ξ₀‖ ^ (-((p + α.length : ℕ) : ℝ)) :=
        add_le_add (hf.2 α hα ξ hξ) (hg.2 α hα ξ hξ)
    _ = (B₁ α.length + B₂ α.length) * ‖ξ - ξ₀‖ ^ (-((p + α.length : ℕ) : ℝ)) := by ring

private lemma PolyBound.const_mul {d : ℕ} {W Ω : Set (Space d)} (hW : IsOpen W) (hΩ : Ω ⊆ W)
    {ξ₀ : Space d} {p N : ℕ} {B : ℕ → ℝ} (a : ℝ) {f : Space d → ℝ}
    (hf : PolyBound W Ω ξ₀ p N B f) :
    PolyBound W Ω ξ₀ p N (fun k => |a| * B k) (fun x => a * f x) := by
  refine ⟨contDiffOn_const.mul hf.1, fun α hα ξ hξ => ?_⟩
  rw [wordDeriv_const_mul_on hW a hf.1 α (hΩ hξ), abs_mul]
  calc |a| * |wordDeriv α f ξ|
      ≤ |a| * (B α.length * ‖ξ - ξ₀‖ ^ (-((p + α.length : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hf.2 α hα ξ hξ) (abs_nonneg a)
    _ = (|a| * B α.length) * ‖ξ - ξ₀‖ ^ (-((p + α.length : ℕ) : ℝ)) := by ring

private lemma PolyBound.sum {d : ℕ} {ι : Type*} {W Ω : Set (Space d)} (hW : IsOpen W) (hΩ : Ω ⊆ W)
    {ξ₀ : Space d} {p N : ℕ} {B : ℕ → ℝ} (s : Finset ι) (F : ι → Space d → ℝ)
    (hF : ∀ i ∈ s, PolyBound W Ω ξ₀ p N B (F i)) :
    PolyBound W Ω ξ₀ p N (fun k => (s.card : ℝ) * B k) (fun x => ∑ i ∈ s, F i x) := by
  refine ⟨ContDiffOn.sum fun i hi => (hF i hi).1, fun α hα ξ hξ => ?_⟩
  rw [wordDeriv_sum_on hW s F (fun i hi => (hF i hi).1) α (hΩ hξ)]
  calc |∑ i ∈ s, wordDeriv α (F i) ξ|
      ≤ ∑ i ∈ s, |wordDeriv α (F i) ξ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, B α.length * ‖ξ - ξ₀‖ ^ (-((p + α.length : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i hi => (hF i hi).2 α hα ξ hξ
    _ = (s.card : ℝ) * B α.length * ‖ξ - ξ₀‖ ^ (-((p + α.length : ℕ) : ℝ)) := by
        simp [mul_assoc]

private lemma polyBound_mul_at {d : ℕ} {W Ω : Set (Space d)} (hW : IsOpen W) (hΩ : Ω ⊆ W)
    {ξ₀ : Space d} (hRpos : ∀ ξ ∈ Ω, 0 < ‖ξ - ξ₀‖) (m : ℕ) :
    ∀ {p₁ p₂ : ℕ} {B₁ B₂ : ℕ → ℝ} {f g : Space d → ℝ},
      (∀ k, 0 ≤ B₁ k) → (∀ k, 0 ≤ B₂ k) →
      PolyBound W Ω ξ₀ p₁ m B₁ f → PolyBound W Ω ξ₀ p₂ m B₂ g →
      ∀ α : List (Fin d), α.length = m → ∀ ξ ∈ Ω,
        |wordDeriv α (fun x => f x * g x) ξ| ≤
          mulBound m B₁ B₂ * ‖ξ - ξ₀‖ ^ (-((p₁ + p₂ + m : ℕ) : ℝ)) := by
  induction m with
  | zero =>
    intro p₁ p₂ B₁ B₂ f g hB₁ hB₂ hf hg α hα ξ hξ
    cases α with
    | nil =>
      simp only [wordDeriv, mulBound, add_zero]
      have h1 := hf.2 [] (le_refl 0) ξ hξ
      have h2 := hg.2 [] (le_refl 0) ξ hξ
      simp only [wordDeriv, List.length_nil, add_zero] at h1 h2
      have hpos := hRpos ξ hξ
      rw [abs_mul]
      calc |f ξ| * |g ξ|
          ≤ (B₁ 0 * ‖ξ - ξ₀‖ ^ (-(p₁ : ℝ))) * (B₂ 0 * ‖ξ - ξ₀‖ ^ (-(p₂ : ℝ))) :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (hB₁ 0) (Real.rpow_nonneg hpos.le _))
        _ = (B₁ 0 * B₂ 0) * (‖ξ - ξ₀‖ ^ (-(p₁ : ℝ)) * ‖ξ - ξ₀‖ ^ (-(p₂ : ℝ))) := by ring
        _ = (B₁ 0 * B₂ 0) * ‖ξ - ξ₀‖ ^ (-((p₁ + p₂ : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hpos]
            congr 2; push_cast; ring
    | cons _ _ => simp at hα
  | succ m ih =>
    intro p₁ p₂ B₁ B₂ f g hB₁ hB₂ hf hg α hα ξ hξ
    cases α with
    | nil => simp at hα
    | cons j β =>
      have hβ : β.length = m := by simpa using hα
      have hmul_eq : Set.EqOn (partDeriv j (fun x => f x * g x))
          (fun x => partDeriv j f x * g x + f x * partDeriv j g x) W :=
        partDeriv_mul_on hW hf.1 hg.1 j
      have h1_cd : ContDiffOn ℝ ∞ (fun x => partDeriv j f x * g x) W :=
        (partDeriv_contDiffOn hW hf.1 j).mul hg.1
      have h2_cd : ContDiffOn ℝ ∞ (fun x => f x * partDeriv j g x) W :=
        hf.1.mul (partDeriv_contDiffOn hW hg.1 j)
      have heq : wordDeriv (j :: β) (fun x => f x * g x) ξ =
          wordDeriv β (fun x => partDeriv j f x * g x) ξ +
          wordDeriv β (fun x => f x * partDeriv j g x) ξ := by
        calc wordDeriv (j :: β) (fun x => f x * g x) ξ
            = wordDeriv β (partDeriv j (fun x => f x * g x)) ξ := rfl
          _ = wordDeriv β (fun x => partDeriv j f x * g x + f x * partDeriv j g x) ξ :=
              wordDeriv_congrOn hW hmul_eq β (hΩ hξ)
          _ = wordDeriv β (fun x => partDeriv j f x * g x) ξ +
              wordDeriv β (fun x => f x * partDeriv j g x) ξ :=
              wordDeriv_add_on hW h1_cd h2_cd β (hΩ hξ)
      rw [heq]
      have hb1 := ih (fun k => hB₁ (k + 1)) hB₂ (hf.partDeriv hW j) (hg.mono_N (Nat.le_succ m)) β hβ ξ hξ
      have hb2 := ih hB₁ (fun k => hB₂ (k + 1)) (hf.mono_N (Nat.le_succ m)) (hg.partDeriv hW j) β hβ ξ hξ
      have hexp1 : ((p₁ + 1 + p₂ + m : ℕ) : ℝ) = ((p₁ + p₂ + (m + 1) : ℕ) : ℝ) := by
        push_cast; ring
      have hexp2 : ((p₁ + (p₂ + 1) + m : ℕ) : ℝ) = ((p₁ + p₂ + (m + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp1] at hb1
      rw [hexp2] at hb2
      calc |wordDeriv β (fun x => partDeriv j f x * g x) ξ +
              wordDeriv β (fun x => f x * partDeriv j g x) ξ|
          ≤ |wordDeriv β (fun x => partDeriv j f x * g x) ξ| +
            |wordDeriv β (fun x => f x * partDeriv j g x) ξ| := abs_add_le _ _
        _ ≤ mulBound m (fun k => B₁ (k + 1)) B₂ * ‖ξ - ξ₀‖ ^ (-((p₁ + p₂ + (m + 1) : ℕ) : ℝ)) +
            mulBound m B₁ (fun k => B₂ (k + 1)) * ‖ξ - ξ₀‖ ^ (-((p₁ + p₂ + (m + 1) : ℕ) : ℝ)) :=
            add_le_add hb1 hb2
        _ = mulBound (m + 1) B₁ B₂ * ‖ξ - ξ₀‖ ^ (-((p₁ + p₂ + (m + 1) : ℕ) : ℝ)) := by
            simp only [mulBound]; ring

private lemma PolyBound.mul {d : ℕ} {W Ω : Set (Space d)} (hW : IsOpen W) (hΩ : Ω ⊆ W)
    {ξ₀ : Space d} (hRpos : ∀ ξ ∈ Ω, 0 < ‖ξ - ξ₀‖)
    {p₁ p₂ N : ℕ} {B₁ B₂ : ℕ → ℝ} {f g : Space d → ℝ}
    (hB₁ : ∀ k, 0 ≤ B₁ k) (hB₂ : ∀ k, 0 ≤ B₂ k)
    (hf : PolyBound W Ω ξ₀ p₁ N B₁ f) (hg : PolyBound W Ω ξ₀ p₂ N B₂ g) :
    PolyBound W Ω ξ₀ (p₁ + p₂) N (fun k => mulBound k B₁ B₂) (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun α hα ξ hξ =>
    polyBound_mul_at hW hΩ hRpos α.length hB₁ hB₂ (hf.mono_N hα) (hg.mono_N hα) α rfl ξ hξ⟩

/-! ### Uniform derivative bounds on compact sets -/

private lemma exists_wordDeriv_bound_on_compact {d : ℕ} {U K : Set (Space d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Space d → ℝ} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ α : List (Fin d), α.length = m → ∀ ξ ∈ K, |wordDeriv α f ξ| ≤ M := by
  have heach : ∀ v : Fin m → Fin d, ∃ M : ℝ, 0 ≤ M ∧
      ∀ ξ ∈ K, |wordDeriv (List.ofFn v) f ξ| ≤ M := by
    intro v
    have hcont : ContinuousOn (fun ξ => |wordDeriv (List.ofFn v) f ξ|) K :=
      ((wordDeriv_contDiffOn hU hf (List.ofFn v)).continuousOn.mono hKU).abs
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨max M 0, le_max_right _ _, fun ξ hξ => ?_⟩
    have h1 := hM ξ hξ
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans (le_max_left _ _)
  choose M hM0 hMb using heach
  refine ⟨∑ v : Fin m → Fin d, M v, Finset.sum_nonneg fun v _ => hM0 v, fun α hα ξ hξ => ?_⟩
  let v : Fin m → Fin d := fun i => α.get ⟨i.1, by omega⟩
  have hof : List.ofFn v = α := by
    apply List.ext_getElem (by simp [hα])
    intro i h1 h2
    simp [v]
  rw [← hof]
  exact (hMb v ξ hξ).trans (Finset.single_le_sum (fun u _ => hM0 u) (Finset.mem_univ v))

private lemma exists_wordDeriv_bound_compactSupport {d : ℕ}
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ α : List (Fin d), α.length = m → ∀ ξ : Space d, |wordDeriv α f ξ| ≤ M := by
  obtain ⟨M, hM0, hMb⟩ := exists_wordDeriv_bound_on_compact isOpen_univ hsupp (subset_univ _)
    hf.contDiffOn m
  refine ⟨M, hM0, fun α hα ξ => ?_⟩
  by_cases hξ : ξ ∈ tsupport f
  · exact hMb α hα ξ hξ
  · have h0 : wordDeriv α f ξ = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hmem => hξ (tsupport_wordDeriv_subset α f hmem))
    rw [h0, abs_zero]
    exact hM0

/-! ### Recursive bounds for `Q = ‖g‖⁻²`, `V i = g i / ‖g‖²`, and `stepOp` -/

private noncomputable def QVBound (d : ℕ) (c : ℝ) (BD : ℕ → ℝ) : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun _ => (2 / c) ^ 2, fun _ => 2 / c)
  | m + 1 =>
    let p := QVBound d c BD m
    let BQ := p.1
    let BV := p.2
    let bQ_next := 2 * (d : ℝ) * mulBound m BQ (fun t => mulBound t BV BD)
    let bV_next := mulBound m BQ BD + 2 * (d : ℝ) * mulBound m BV (fun t => mulBound t BV BD)
    (fun k => if k ≤ m then BQ k else bQ_next,
     fun k => if k ≤ m then BV k else bV_next)

private lemma QVBound_nonneg (d : ℕ) {c : ℝ} (hc : 0 < c) {BD : ℕ → ℝ} (hBD : ∀ k, 0 ≤ BD k)
    (m : ℕ) :
    (∀ k, 0 ≤ (QVBound d c BD m).1 k) ∧ (∀ k, 0 ≤ (QVBound d c BD m).2 k) := by
  induction m with
  | zero =>
    constructor <;> intro k <;> simp [QVBound] <;> positivity
  | succ m ih =>
    rcases ih with ⟨hQ, hV⟩
    have hmul1 : ∀ t, 0 ≤ mulBound t (QVBound d c BD m).2 BD :=
      fun t => mulBound_nonneg t hV hBD
    have hbQ : 0 ≤ 2 * (d : ℝ) * mulBound m (QVBound d c BD m).1
        (fun t => mulBound t (QVBound d c BD m).2 BD) :=
      mul_nonneg (by positivity) (mulBound_nonneg m hQ hmul1)
    have hbV : 0 ≤ mulBound m (QVBound d c BD m).1 BD +
        2 * (d : ℝ) * mulBound m (QVBound d c BD m).2
          (fun t => mulBound t (QVBound d c BD m).2 BD) :=
      add_nonneg (mulBound_nonneg m hQ hBD)
        (mul_nonneg (by positivity) (mulBound_nonneg m hV hmul1))
    constructor <;> intro k <;> simp only [QVBound] <;> split_ifs
    · exact hQ k
    · exact hbQ
    · exact hV k
    · exact hbV

private lemma QVBound_zero_fst (d : ℕ) (c : ℝ) (BD : ℕ → ℝ) (k : ℕ) :
    (QVBound d c BD 0).1 k = (2 / c) ^ 2 := rfl

private lemma QVBound_zero_snd (d : ℕ) (c : ℝ) (BD : ℕ → ℝ) (k : ℕ) :
    (QVBound d c BD 0).2 k = 2 / c := rfl

private lemma QVBound_succ_fst_of_le (d : ℕ) (c : ℝ) (BD : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    (QVBound d c BD (m + 1)).1 k = (QVBound d c BD m).1 k := by
  simp only [QVBound, hk, ite_true]

private lemma QVBound_succ_fst_gt (d : ℕ) (c : ℝ) (BD : ℕ → ℝ) {m k : ℕ} (hk : ¬ k ≤ m) :
    (QVBound d c BD (m + 1)).1 k =
      2 * (d : ℝ) * mulBound m (QVBound d c BD m).1 (fun t => mulBound t (QVBound d c BD m).2 BD) := by
  simp only [QVBound, hk, ite_false]

private lemma QVBound_succ_snd_of_le (d : ℕ) (c : ℝ) (BD : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    (QVBound d c BD (m + 1)).2 k = (QVBound d c BD m).2 k := by
  simp only [QVBound, hk, ite_true]

private lemma QVBound_succ_snd_gt (d : ℕ) (c : ℝ) (BD : ℕ → ℝ) {m k : ℕ} (hk : ¬ k ≤ m) :
    (QVBound d c BD (m + 1)).2 k =
      mulBound m (QVBound d c BD m).1 BD +
      2 * (d : ℝ) * mulBound m (QVBound d c BD m).2 (fun t => mulBound t (QVBound d c BD m).2 BD) := by
  simp only [QVBound, hk, ite_false]

private noncomputable def iterBound (d : ℕ) (BV B₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => B₀
  | k + 1 => fun t => (d : ℝ) * mulBound (t + 1) BV (iterBound d BV B₀ k)

private lemma iterBound_nonneg (d : ℕ) {BV B₀ : ℕ → ℝ}
    (hBV : ∀ t, 0 ≤ BV t) (hB₀ : ∀ t, 0 ≤ B₀ t) (k : ℕ) :
    ∀ t, 0 ≤ iterBound d BV B₀ k t := by
  induction k with
  | zero => exact hB₀
  | succ k ih =>
    intro t
    exact mul_nonneg (Nat.cast_nonneg d) (mulBound_nonneg (t + 1) hBV ih)

private noncomputable def stepOp {d : ℕ} (V : Fin d → Space d → ℝ) (h : Space d → ℝ)
    (x : Space d) : ℝ :=
  ∑ j : Fin d, partDeriv j (fun ξ => V j ξ * h ξ) x

/-! ### Integration by parts via translation invariance and DCT -/

private lemma integral_partDeriv_eq_zero {d : ℕ} (j : Fin d) (F : Space d → ℂ)
    (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F) :
    ∫ ξ : Space d, partDeriv j F ξ = 0 := by
  let v : Space d := eVec j
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n => inv_pos.mpr (by positivity)
  have ht_le : ∀ n, t n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let G : ℕ → Space d → ℂ := fun n ξ => (t n)⁻¹ • (F (ξ + t n • v) - F ξ)
  have hF_int : Integrable F volume := hF.continuous.integrable_of_hasCompactSupport hsupp
  have hG_int_zero : ∀ n, ∫ ξ : Space d, G n ξ = 0 := by
    intro n
    have hshift_int : Integrable (fun ξ => F (ξ + t n • v)) volume :=
      hF_int.comp_add_right (t n • v)
    have hsub_int : ∫ ξ : Space d, (F (ξ + t n • v) - F ξ) = 0 := by
      rw [integral_sub hshift_int hF_int, integral_add_right_eq_self, sub_self]
    simp only [G, integral_smul, hsub_int, smul_zero]
  obtain ⟨R, hR⟩ := (hsupp.isBounded).subset_ball (0 : Space d)
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp_ball : tsupport F ⊆ Metric.ball 0 (max R 1) :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hdf_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hdf_supp : HasCompactSupport (fderiv ℝ F) := hsupp.fderiv ℝ
  obtain ⟨M, hM⟩ := hdf_supp.exists_bound_of_continuousOn hdf_cont.continuousOn
  let M' : ℝ := max M 0
  have hM'_bound : ∀ x : Space d, ‖fderiv ℝ F x‖ ≤ M' := by
    intro x
    by_cases hx : x ∈ tsupport (fderiv ℝ F)
    · exact (hM x hx).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_right M 0
  let bound : Space d → ℝ := Set.indicator (Metric.ball (0 : Space d) (max R 1 + 2)) (fun _ => M')
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (measure_ball_lt_top.ne)).integrable_indicator Metric.isOpen_ball.measurableSet
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    have hcont : Continuous (G n) :=
      Continuous.const_smul
        ((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous) (t n)⁻¹
    exact hcont.aestronglyMeasurable
  have hG_bound : ∀ n, ∀ᵐ ξ ∂volume, ‖G n ξ‖ ≤ bound ξ := by
    intro n
    refine Filter.Eventually.of_forall fun ξ => ?_
    by_cases hξ : ξ ∈ Metric.ball (0 : Space d) (max R 1 + 2)
    · simp only [bound, Set.indicator_of_mem hξ]
      have hmvt : ‖F (ξ + t n • v) - F ξ‖ ≤ M' * ‖(ξ + t n • v) - ξ‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => (hF.differentiable (by simp)).differentiableAt)
          (fun z _ => hM'_bound z) convex_univ (Set.mem_univ ξ) (Set.mem_univ (ξ + t n • v))
      have hdiff : ‖(ξ + t n • v) - ξ‖ = t n := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos n).le, norm_eVec, mul_one]
      rw [hdiff] at hmvt
      simp only [G, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
      calc (t n)⁻¹ * ‖F (ξ + t n • v) - F ξ‖
          ≤ (t n)⁻¹ * (M' * t n) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (ht_pos n).le)
        _ = M' := by field_simp [(ht_pos n).ne']
    · simp only [bound, Set.indicator_of_notMem hξ]
      have hnorm : max R 1 + 2 ≤ ‖ξ‖ := by
        simpa [Metric.mem_ball, dist_zero_right] using hξ
      have h1 : F ξ = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have := hsupp_ball hmem
        rw [Metric.mem_ball, dist_zero_right] at this
        linarith
      have h2 : F (ξ + t n • v) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hlt := hsupp_ball hmem
        rw [Metric.mem_ball, dist_zero_right] at hlt
        have htri : ‖ξ‖ ≤ ‖ξ + t n • v‖ + ‖t n • v‖ := by
          have := norm_sub_le (ξ + t n • v) (t n • v)
          simpa using this
        have htn : ‖t n • v‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le, norm_eVec, mul_one]
          exact ht_le n
        linarith
      simp [G, h1, h2]
  have hG_lim : ∀ᵐ ξ ∂volume, Tendsto (fun n => G n ξ) atTop (𝓝 (partDeriv j F ξ)) := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    have hγ : HasDerivAt (fun s : ℝ => ξ + s • v) v 0 := by
      have := (hasDerivAt_id (0 : ℝ)).smul_const v
      simpa using this.const_add ξ
    have hFξ : HasFDerivAt F (fderiv ℝ F ξ) (ξ + (0 : ℝ) • v) := by
      simpa using (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => F (ξ + s • v)) (partDeriv j F ξ) 0 :=
      hFξ.comp_hasDerivAt 0 hγ
    have hslope := hcomp.tendsto_slope_zero_right
    have ht_nhds : Tendsto t atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tendsto
        (Filter.Eventually.of_forall ht_pos)
    have hlim := hslope.comp ht_nhds
    refine hlim.congr fun n => ?_
    simp [G]
  have hlim_int := tendsto_integral_of_dominated_convergence bound hG_meas hbound_int hG_bound hG_lim
  have hzero_lim : Tendsto (fun n => ∫ ξ : Space d, G n ξ) atTop (𝓝 0) := by
    simp only [hG_int_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_int hzero_lim

/-! ### Extracted helper lemmas for clean elaboration -/

private lemma qv_polyBound {d : ℕ} {W Ω : Set (Space d)} (hW_open : IsOpen W) (hΩ_sub_W : Ω ⊆ W)
    {ξ₀ : Space d} (hΩ_Rpos_strict : ∀ ξ ∈ Ω, 0 < ‖ξ - ξ₀‖)
    {c : ℝ} (hc : 0 < c) {BD : ℕ → ℝ} (hBD_nonneg : ∀ k, 0 ≤ BD k)
    (g gφ : Space d → Space d) (Q : Space d → ℝ) (V : Fin d → Space d → ℝ)
    (hQ_def : ∀ ξ ∈ Ω, Q ξ = (‖g ξ‖ ^ 2)⁻¹)
    (hV_def : ∀ i, ∀ ξ ∈ Ω, V i ξ = g ξ i * Q ξ)
    (hQ_cd : ContDiffOn ℝ ∞ Q W) (hV_cd : ∀ i, ContDiffOn ℝ ∞ (V i) W)
    (hg_lower : ∀ ξ ∈ Ω, (c / 2) * ‖ξ - ξ₀‖ ≤ ‖g ξ‖)
    (hpart_Q : ∀ j : Fin d, Set.EqOn (partDeriv j Q)
      (fun ξ => (-2 : ℝ) * ∑ k : Fin d, Q ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ)) W)
    (hpart_V : ∀ j i : Fin d, Set.EqOn (partDeriv j (V i))
      (fun ξ => Q ξ * partDeriv j (fun z => gφ z i) ξ +
        (-2 : ℝ) * ∑ k : Fin d, V i ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ)) W)
    (hDφ_pb : ∀ (N : ℕ) (j k : Fin d), PolyBound W Ω ξ₀ 0 N BD (partDeriv j (fun z => gφ z k)))
    (m : ℕ) :
    PolyBound W Ω ξ₀ 2 m (QVBound d c BD m).1 Q ∧
    ∀ i : Fin d, PolyBound W Ω ξ₀ 1 m (QVBound d c BD m).2 (V i) := by
  induction m with
  | zero =>
    refine ⟨⟨hQ_cd, fun α hα ξ hξ => ?_⟩, fun i => ⟨hV_cd i, fun α hα ξ hξ => ?_⟩⟩
    · cases α with
      | nil =>
        rw [QVBound_zero_fst]
        simp only [wordDeriv, List.length_nil, add_zero]
        have hRpos := hΩ_Rpos_strict ξ hξ
        have hglow := hg_lower ξ hξ
        have hgpos : 0 < ‖g ξ‖ := by linarith [mul_pos (by positivity : 0 < c / 2) hRpos]
        have hinv_le : ‖g ξ‖⁻¹ ≤ (2 / c) * ‖ξ - ξ₀‖⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hgpos]
          have h1 : (2 / c) * ‖ξ - ξ₀‖⁻¹ * ((c / 2) * ‖ξ - ξ₀‖) ≤ (2 / c) * ‖ξ - ξ₀‖⁻¹ * ‖g ξ‖ :=
            mul_le_mul_of_nonneg_left hglow (by positivity)
          have hcancel : (2 / c) * ‖ξ - ξ₀‖⁻¹ * ((c / 2) * ‖ξ - ξ₀‖) = 1 := by
            field_simp [hc.ne', hRpos.ne']
          linarith
        rw [hQ_def ξ hξ, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖g ξ‖)), ← inv_pow]
        calc (‖g ξ‖⁻¹) ^ 2
            ≤ ((2 / c) * ‖ξ - ξ₀‖⁻¹) ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv_le 2
          _ = (2 / c) ^ 2 * (‖ξ - ξ₀‖ ^ (-((2 : ℕ) : ℝ))) := by
              rw [mul_pow, Real.rpow_neg hRpos.le, Real.rpow_natCast, inv_pow]
      | cons _ _ => simp at hα
    · cases α with
      | nil =>
        rw [QVBound_zero_snd]
        simp only [wordDeriv, List.length_nil, add_zero]
        have hRpos := hΩ_Rpos_strict ξ hξ
        have hglow := hg_lower ξ hξ
        have hgpos : 0 < ‖g ξ‖ := by linarith [mul_pos (by positivity : 0 < c / 2) hRpos]
        have hcoord : |g ξ i| ≤ ‖g ξ‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g ξ) i
        have hinv_le : ‖g ξ‖⁻¹ ≤ (2 / c) * ‖ξ - ξ₀‖⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ hgpos]
          have h1 : (2 / c) * ‖ξ - ξ₀‖⁻¹ * ((c / 2) * ‖ξ - ξ₀‖) ≤ (2 / c) * ‖ξ - ξ₀‖⁻¹ * ‖g ξ‖ :=
            mul_le_mul_of_nonneg_left hglow (by positivity)
          have hcancel : (2 / c) * ‖ξ - ξ₀‖⁻¹ * ((c / 2) * ‖ξ - ξ₀‖) = 1 := by
            field_simp [hc.ne', hRpos.ne']
          linarith
        rw [hV_def i ξ hξ, hQ_def ξ hξ, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖g ξ‖))]
        calc |g ξ i| * (‖g ξ‖ ^ 2)⁻¹
            ≤ ‖g ξ‖ * (‖g ξ‖ ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hcoord (inv_nonneg.mpr (sq_nonneg ‖g ξ‖))
          _ = ‖g ξ‖⁻¹ := by field_simp [hgpos.ne']
          _ ≤ (2 / c) * ‖ξ - ξ₀‖⁻¹ := hinv_le
          _ = (2 / c) * ‖ξ - ξ₀‖ ^ (-((1 : ℕ) : ℝ)) := by
              rw [Real.rpow_neg hRpos.le, Real.rpow_natCast, pow_one]
      | cons _ _ => simp at hα
  | succ m ih =>
    rcases ih with ⟨hQ_ih, hV_ih⟩
    rcases QVBound_nonneg d hc hBD_nonneg m with ⟨hBQ_nn, hBV_nn⟩
    have hmul_VD_nn : ∀ t, 0 ≤ mulBound t (QVBound d c BD m).2 BD :=
      fun t => mulBound_nonneg t hBV_nn hBD_nonneg
    refine ⟨⟨hQ_cd, fun α hα ξ hξ => ?_⟩, fun i => ⟨hV_cd i, fun α hα ξ hξ => ?_⟩⟩
    · by_cases hle : α.length ≤ m
      · rw [QVBound_succ_fst_of_le d c BD hle]
        exact hQ_ih.2 α hle ξ hξ
      · have hlen : α.length = m + 1 := by omega
        cases α with
        | nil => simp at hlen
        | cons j β =>
          have hβ : β.length = m := by simpa using hlen
          have hterm_pb : ∀ k ∈ (Finset.univ : Finset (Fin d)),
              PolyBound W Ω ξ₀ 3 m (fun t => mulBound t (QVBound d c BD m).1
                (fun s => mulBound s (QVBound d c BD m).2 BD))
                (fun z => Q z * (V k z * partDeriv j (fun u => gφ u k) z)) := by
            intro k _
            have hVD : PolyBound W Ω ξ₀ 1 m (fun s => mulBound s (QVBound d c BD m).2 BD)
                (fun z => V k z * partDeriv j (fun u => gφ u k) z) := by
              simpa only [add_zero] using
                (hV_ih k).mul hW_open hΩ_sub_W hΩ_Rpos_strict hBV_nn hBD_nonneg (hDφ_pb m j k)
            simpa only [show 2 + 1 = 3 from rfl] using
              hQ_ih.mul hW_open hΩ_sub_W hΩ_Rpos_strict hBQ_nn hmul_VD_nn hVD
          have hsum_pb := PolyBound.sum hW_open hΩ_sub_W Finset.univ _ hterm_pb
          have htot_pb := hsum_pb.const_mul hW_open hΩ_sub_W (-2 : ℝ)
          have hstep := htot_pb.2 β (by omega) ξ hξ
          have hcongr := wordDeriv_congrOn hW_open (hpart_Q j) β (hΩ_sub_W hξ)
          rw [QVBound_succ_fst_gt d c BD hle]
          change |wordDeriv β (partDeriv j Q) ξ| ≤ _
          rw [hcongr]
          have hexp : ((3 + β.length : ℕ) : ℝ) = ((2 + (j :: β).length : ℕ) : ℝ) := by
            simp only [List.length_cons]; push_cast; ring
          rw [hexp] at hstep
          simpa only [hβ, Finset.card_univ, Fintype.card_fin, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc] using hstep
    · by_cases hle : α.length ≤ m
      · rw [QVBound_succ_snd_of_le d c BD hle]
        exact (hV_ih i).2 α hle ξ hξ
      · have hlen : α.length = m + 1 := by omega
        cases α with
        | nil => simp at hlen
        | cons j β =>
          have hβ : β.length = m := by simpa using hlen
          have h1_pb : PolyBound W Ω ξ₀ 2 m (fun t => mulBound t (QVBound d c BD m).1 BD)
              (fun z => Q z * partDeriv j (fun u => gφ u i) z) := by
            simpa only [add_zero] using
              hQ_ih.mul hW_open hΩ_sub_W hΩ_Rpos_strict hBQ_nn hBD_nonneg (hDφ_pb m j i)
          have hterm_pb : ∀ k ∈ (Finset.univ : Finset (Fin d)),
              PolyBound W Ω ξ₀ 2 m (fun t => mulBound t (QVBound d c BD m).2
                (fun s => mulBound s (QVBound d c BD m).2 BD))
                (fun z => V i z * (V k z * partDeriv j (fun u => gφ u k) z)) := by
            intro k _
            have hVD : PolyBound W Ω ξ₀ 1 m (fun s => mulBound s (QVBound d c BD m).2 BD)
                (fun z => V k z * partDeriv j (fun u => gφ u k) z) := by
              simpa only [add_zero] using
                (hV_ih k).mul hW_open hΩ_sub_W hΩ_Rpos_strict hBV_nn hBD_nonneg (hDφ_pb m j k)
            simpa only [show 1 + 1 = 2 from rfl] using
              (hV_ih i).mul hW_open hΩ_sub_W hΩ_Rpos_strict hBV_nn hmul_VD_nn hVD
          have h2_pb := (PolyBound.sum hW_open hΩ_sub_W Finset.univ _ hterm_pb).const_mul
            hW_open hΩ_sub_W (-2 : ℝ)
          have htot_pb := h1_pb.add hW_open hΩ_sub_W h2_pb
          have hstep := htot_pb.2 β (by omega) ξ hξ
          have hcongr := wordDeriv_congrOn hW_open (hpart_V j i) β (hΩ_sub_W hξ)
          rw [QVBound_succ_snd_gt d c BD hle]
          change |wordDeriv β (partDeriv j (V i)) ξ| ≤ _
          rw [hcongr]
          have hexp : ((2 + β.length : ℕ) : ℝ) = ((1 + (j :: β).length : ℕ) : ℝ) := by
            simp only [List.length_cons]; push_cast; ring
          rw [hexp] at hstep
          simpa only [hβ, Finset.card_univ, Fintype.card_fin, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc] using hstep

private lemma stepOp_smooth_supp {d : ℕ} {W Ω : Set (Space d)}
    (hW_open : IsOpen W) (hΩ_closed : IsClosed Ω) (hΩ_sub_W : Ω ⊆ W)
    {V : Fin d → Space d → ℝ} (hV_cd : ∀ j, ContDiffOn ℝ ∞ (V j) W)
    {h : Space d → ℝ} (hh : ContDiff ℝ ∞ h) (hsupp_h : tsupport h ⊆ Ω) :
    ContDiff ℝ ∞ (stepOp V h) ∧ tsupport (stepOp V h) ⊆ Ω := by
  have hVh_cd : ∀ j : Fin d, ContDiff ℝ ∞ (fun ξ => V j ξ * h ξ) := by
    intro j
    refine contDiff_of_contDiffOn_union_of_isOpen (s := W) (t := Ωᶜ) ?_ ?_ ?_ hW_open hΩ_closed.isOpen_compl
    · exact (hV_cd j).mul hh.contDiffOn
    · refine (contDiffOn_const (c := (0 : ℝ))).congr fun ξ hξ => ?_
      have h0 : h ξ = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hξ (hsupp_h hm))
      simp [h0]
    · ext ξ; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hξ : ξ ∈ Ω
      · exact Or.inl (hΩ_sub_W hξ)
      · exact Or.inr hξ
  have hVh_supp : ∀ j : Fin d, tsupport (fun ξ => V j ξ * h ξ) ⊆ Ω :=
    fun j => tsupport_mul_subset_right.trans hsupp_h
  refine ⟨ContDiff.sum fun j _ => partDeriv_contDiff (hVh_cd j) j, ?_⟩
  intro ξ hξ
  by_contra hnot
  have hev : stepOp V h =ᶠ[𝓝 ξ] 0 := by
    filter_upwards [hΩ_closed.isOpen_compl.mem_nhds hnot] with z hz
    simp only [stepOp, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact image_eq_zero_of_notMem_tsupport (fun hm => hz (hVh_supp j (tsupport_partDeriv_subset j _ hm)))
  exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hξ

private lemma stepOp_iter_polyBound {d : ℕ} {W Ω : Set (Space d)}
    (hW_open : IsOpen W) (hΩ_sub_W : Ω ⊆ W)
    {ξ₀ : Space d} (hΩ_Rpos_strict : ∀ ξ ∈ Ω, 0 < ‖ξ - ξ₀‖)
    {V : Fin d → Space d → ℝ} {BV B₀ : ℕ → ℝ}
    (hBV_nn : ∀ k, 0 ≤ BV k) (hB₀_nn : ∀ k, 0 ≤ B₀ k)
    (hV_pb : ∀ i : Fin d, PolyBound W Ω ξ₀ 1 d BV (V i))
    {g₀ : Space d → ℝ} (hg₀_pb : PolyBound W Ω ξ₀ 0 d B₀ g₀)
    (k : ℕ) (hk : k ≤ d) :
    PolyBound W Ω ξ₀ (2 * k) (d - k) (iterBound d BV B₀ k) ((stepOp V)^[k] g₀) := by
  induction k with
  | zero => simpa [iterBound] using hg₀_pb
  | succ k ih =>
    have hprev := ih (by omega)
    have hdk : d - k = (d - (k + 1)) + 1 := by omega
    rw [hdk] at hprev
    rw [Function.iterate_succ_apply']
    have hB_prev_nn : ∀ t, 0 ≤ iterBound d BV B₀ k t :=
      iterBound_nonneg d hBV_nn hB₀_nn k
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        PolyBound W Ω ξ₀ (2 * (k + 1)) (d - (k + 1))
          (fun t => mulBound (t + 1) BV (iterBound d BV B₀ k))
          (partDeriv j (fun ξ => V j ξ * ((stepOp V)^[k] g₀) ξ)) := by
      intro j _
      have hmul := ((hV_pb j).mono_N (by omega)).mul hW_open hΩ_sub_W hΩ_Rpos_strict
        hBV_nn hB_prev_nn hprev
      have hpd := hmul.partDeriv hW_open j
      have hp_eq : 1 + 2 * k + 1 = 2 * (k + 1) := by omega
      rwa [hp_eq] at hpd
    have hsum := PolyBound.sum hW_open hΩ_sub_W Finset.univ _ hterm
    change PolyBound W Ω ξ₀ (2 * (k + 1)) (d - (k + 1))
      (fun t => (d : ℝ) * mulBound (t + 1) BV (iterBound d BV B₀ k))
      (fun x => ∑ j : Fin d, partDeriv j (fun ξ => V j ξ * ((stepOp V)^[k] g₀) ξ) x)
    simpa only [Finset.card_univ, Fintype.card_fin] using hsum

private lemma ibp_step_norm {d : ℕ} {W Ω : Set (Space d)}
    (hW_open : IsOpen W) (hΩ_closed : IsClosed Ω) (hΩ_compact : IsCompact Ω) (hΩ_sub_W : Ω ⊆ W)
    {τ : ℝ} {ψ : Space d → ℝ} {g : Space d → Space d} {e_raw : Space d → ℂ}
    {V : Fin d → Space d → ℝ}
    (hψ_cd : ContDiffOn ℝ ∞ ψ W)
    (he_eq : ∀ ξ : Space d, e_raw ξ = Complex.exp (↑(2 * Real.pi * τ * ψ ξ) * Complex.I))
    (hg_deriv : ∀ ξ ∈ W, ∀ j : Fin d, fderiv ℝ ψ ξ (eVec j) = g ξ j)
    (hV_cd : ∀ j, ContDiffOn ℝ ∞ (V j) W)
    (hsum_gV : ∀ ξ ∈ W, ∑ j : Fin d, g ξ j * V j ξ = 1)
    (hInt : ∀ h : Space d → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ Ω →
      Integrable (fun ξ => e_raw ξ * (h ξ : ℂ)) volume)
    {h : Space d → ℝ} (hh : ContDiff ℝ ∞ h) (hsupp_h : tsupport h ⊆ Ω) :
    (2 * Real.pi * |τ|) * ‖∫ ξ : Space d, e_raw ξ * (h ξ : ℂ)‖ =
      ‖∫ ξ : Space d, e_raw ξ * (stepOp V h ξ : ℂ)‖ := by
  let F : Fin d → Space d → ℂ := fun j ξ => e_raw ξ * ((V j ξ * h ξ : ℝ) : ℂ)
  have he_cd : ContDiffOn ℝ ∞ e_raw W := by
    have h1 : ContDiffOn ℝ ∞ (fun ξ => (↑(2 * Real.pi * τ * ψ ξ) * Complex.I : ℂ)) W :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hψ_cd)).mul contDiffOn_const
    exact (Complex.contDiff_exp.comp_contDiffOn h1).congr fun ξ _ => he_eq ξ
  have hF_cd : ∀ j : Fin d, ContDiff ℝ ∞ (F j) := by
    intro j
    refine contDiff_of_contDiffOn_union_of_isOpen (s := W) (t := Ωᶜ) ?_ ?_ ?_ hW_open hΩ_closed.isOpen_compl
    · exact he_cd.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ((hV_cd j).mul hh.contDiffOn))
    · refine (contDiffOn_const (c := (0 : ℂ))).congr fun ξ hξ => ?_
      have h0 : h ξ = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hξ (hsupp_h hm))
      simp [F, h0]
    · ext ξ; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hξ : ξ ∈ Ω
      · exact Or.inl (hΩ_sub_W hξ)
      · exact Or.inr hξ
  have hF_supp : ∀ j : Fin d, HasCompactSupport (F j) := by
    intro j
    refine hΩ_compact.of_isClosed_subset (isClosed_tsupport _) ?_
    intro ξ hξ
    by_contra hnot
    have hev : F j =ᶠ[𝓝 ξ] 0 := by
      filter_upwards [hΩ_closed.isOpen_compl.mem_nhds hnot] with z hz
      have h0 : h z = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hz (hsupp_h hm))
      simp [F, h0]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hξ
  have hdiv_eq : ∀ ξ : Space d,
      ∑ j : Fin d, partDeriv j (F j) ξ =
        (↑(2 * Real.pi * τ) * Complex.I) * (e_raw ξ * (h ξ : ℂ)) +
        e_raw ξ * (stepOp V h ξ : ℂ) := by
    intro ξ
    by_cases hξW : ξ ∈ W
    · have he_fderiv : ∀ j : Fin d,
          partDeriv j e_raw ξ = (↑(2 * Real.pi * τ * g ξ j) * Complex.I) * e_raw ξ := by
        intro j
        have hψ_diff : DifferentiableAt ℝ ψ ξ := differentiableAt_of_contDiffOn hW_open hψ_cd hξW
        have h1 : HasFDerivAt (fun z => (2 * Real.pi * τ) * ψ z)
            ((2 * Real.pi * τ) • fderiv ℝ ψ ξ) ξ :=
          hψ_diff.hasFDerivAt.const_mul (2 * Real.pi * τ)
        have h2 : HasFDerivAt (fun z => ((2 * Real.pi * τ * ψ z : ℝ) : ℂ))
            (Complex.ofRealCLM.comp ((2 * Real.pi * τ) • fderiv ℝ ψ ξ)) ξ :=
          Complex.ofRealCLM.hasFDerivAt.comp ξ h1
        have hexp := (h2.mul_const Complex.I).cexp
        have hev : e_raw =ᶠ[𝓝 ξ] (fun z => Complex.exp (↑(2 * Real.pi * τ * ψ z) * Complex.I)) :=
          Filter.Eventually.of_forall he_eq
        simp only [partDeriv, hev.fderiv_eq, hexp.fderiv, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          hg_deriv ξ hξW j, smul_eq_mul]
        rw [he_eq ξ]
        push_cast
        ring
      have hterm : ∀ j : Fin d, partDeriv j (F j) ξ =
          (↑(2 * Real.pi * τ) * Complex.I) * (e_raw ξ * (h ξ : ℂ)) * (g ξ j * V j ξ : ℝ) +
          e_raw ξ * Complex.ofReal (partDeriv j (fun z => V j z * h z) ξ) := by
        intro j
        have he_diff : DifferentiableAt ℝ e_raw ξ := differentiableAt_of_contDiffOn hW_open he_cd hξW
        have hVh_diff : DifferentiableAt ℝ (fun z => V j z * h z) ξ :=
          differentiableAt_of_contDiffOn hW_open ((hV_cd j).mul hh.contDiffOn) hξW
        have hVhC_diff : DifferentiableAt ℝ (fun z => ((V j z * h z : ℝ) : ℂ)) ξ :=
          Complex.ofRealCLM.differentiableAt.comp ξ hVh_diff
        have hVhC_pd : partDeriv j (fun z => ((V j z * h z : ℝ) : ℂ)) ξ =
            Complex.ofReal (partDeriv j (fun z => V j z * h z) ξ) := by
          have hc := (Complex.ofRealCLM.hasFDerivAt.comp ξ hVh_diff.hasFDerivAt).fderiv
          simp only [partDeriv]
          change fderiv ℝ (Complex.ofRealCLM ∘ fun z => V j z * h z) ξ (eVec j) = _
          rw [hc]
          simp [Complex.ofRealCLM_apply]
        simp only [partDeriv, F]
        rw [fderiv_fun_mul he_diff hVhC_diff]
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        change e_raw ξ * partDeriv j (fun z => ((V j z * h z : ℝ) : ℂ)) ξ +
          ((V j ξ * h ξ : ℝ) : ℂ) * partDeriv j e_raw ξ = _
        rw [hVhC_pd, he_fderiv j]
        dsimp only [partDeriv]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Complex.ofReal_sum, hsum_gV ξ hξW, Complex.ofReal_one, mul_one,
        ← Complex.ofReal_sum]
      rfl
    · have hnotΩ : ξ ∉ Ω := fun hm => hξW (hΩ_sub_W hm)
      have h0 : h ξ = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hnotΩ (hsupp_h hm))
      have hF0 : ∀ j : Fin d, partDeriv j (F j) ξ = 0 := by
        intro j
        have hev : F j =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [hΩ_closed.isOpen_compl.mem_nhds hnotΩ] with z hz
          have hz0 : h z = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hz (hsupp_h hm))
          simp [F, hz0]
        simp [partDeriv, hev.fderiv_eq]
      have hstep0 : stepOp V h ξ = 0 := by
        simp only [stepOp]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hev : (fun z => V j z * h z) =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [hΩ_closed.isOpen_compl.mem_nhds hnotΩ] with z hz
          have hz0 : h z = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hz (hsupp_h hm))
          simp [hz0]
        simp [partDeriv, hev.fderiv_eq]
      simp [h0, hF0, hstep0]
  have hLHS_zero : ∫ ξ : Space d, ∑ j : Fin d, partDeriv j (F j) ξ = 0 := by
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (partDeriv j (F j)) volume := by
      intro j _
      exact (partDeriv_contDiff (hF_cd j) j).continuous.integrable_of_hasCompactSupport
        ((hF_supp j).of_isClosed_subset (isClosed_tsupport _) (tsupport_partDeriv_subset j (F j)))
    rw [integral_finset_sum _ hint_j]
    exact Finset.sum_eq_zero fun j _ => integral_partDeriv_eq_zero j (F j) (hF_cd j) (hF_supp j)
  have hstep_ss := stepOp_smooth_supp hW_open hΩ_closed hΩ_sub_W hV_cd hh hsupp_h
  have hint1 : Integrable (fun ξ => (↑(2 * Real.pi * τ) * Complex.I) * (e_raw ξ * (h ξ : ℂ))) volume :=
    (hInt h hh hsupp_h).const_mul _
  have hint2 : Integrable (fun ξ => e_raw ξ * (stepOp V h ξ : ℂ)) volume :=
    hInt (stepOp V h) hstep_ss.1 hstep_ss.2
  have hsum_zero : (↑(2 * Real.pi * τ) * Complex.I) * (∫ ξ : Space d, e_raw ξ * (h ξ : ℂ)) +
      (∫ ξ : Space d, e_raw ξ * (stepOp V h ξ : ℂ)) = 0 := by
    rw [← integral_const_mul, ← integral_add hint1 hint2]
    simpa [hdiv_eq] using hLHS_zero
  have heq_neg : ∫ ξ : Space d, e_raw ξ * (stepOp V h ξ : ℂ) =
      -((↑(2 * Real.pi * τ) * Complex.I) * (∫ ξ : Space d, e_raw ξ * (h ξ : ℂ))) :=
    eq_neg_of_add_eq_zero_right hsum_zero
  rw [heq_neg, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private lemma outer_integral_bound {d : ℕ} {Ω : Set (Space d)} {ξ₀ : Space d}
    {τ ρ B_final : ℝ} (hτ_pos : 0 < |τ|) (hρ_eq : ρ = |τ| ^ (-(1 : ℝ) / 2))
    (hB_nn : 0 ≤ B_final) (hΩ_Rpos : ∀ ξ ∈ Ω, ρ ≤ ‖ξ - ξ₀‖)
    {e_raw : Space d → ℂ} (he_norm : ∀ ξ, ‖e_raw ξ‖ = 1)
    {g₀ h_d : Space d → ℝ}
    (hh_d_supp : tsupport h_d ⊆ Ω)
    (hh_d_int : Integrable (fun ξ => e_raw ξ * (h_d ξ : ℂ)) volume)
    (hh_d_bound : ∀ ξ ∈ Ω, |h_d ξ| ≤ B_final * ‖ξ - ξ₀‖ ^ (-((2 * d : ℕ) : ℝ)))
    (hibp_d : (2 * Real.pi * |τ|) ^ d * ‖∫ ξ : Space d, e_raw ξ * (g₀ ξ : ℂ)‖ =
      ‖∫ ξ : Space d, e_raw ξ * (h_d ξ : ℂ)‖)
    (hJ_int : Integrable (fun u : Space d => ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2)) volume) :
    ‖∫ ξ : Space d, e_raw ξ * (g₀ ξ : ℂ)‖ ≤
      ((2 * Real.pi) ^ (-(d : ℝ)) * (B_final * (2 : ℝ) ^ d *
        ∫ u : Space d, ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2))) * |τ| ^ (-(d : ℝ) / 2) := by
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact Real.rpow_pos_of_pos hτ_pos _
  let I_d : ℝ := ∫ u : Space d, ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2)
  let Jξ : Space d → ℝ := fun ξ =>
    ((1 : ℝ) + ‖ρ⁻¹ • (ξ - ξ₀)‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2)
  have hJξ_int : Integrable Jξ volume :=
    (hJ_int.comp_smul (inv_ne_zero hρ_pos.ne')).comp_sub_right ξ₀
  have hJξ_eval : ∫ ξ : Space d, Jξ ξ = ρ ^ d * I_d := by
    have h1 : ∫ ξ : Space d, Jξ ξ =
        ∫ ξ : Space d, ((1 : ℝ) + ‖ρ⁻¹ • ξ‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2) :=
      integral_sub_right_eq_self
        (fun ξ => ((1 : ℝ) + ‖ρ⁻¹ • ξ‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2)) ξ₀
    rw [h1, Measure.integral_comp_smul volume
      (fun u : Space d => ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2)) ρ⁻¹]
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hρ_pos d), smul_eq_mul]
  have hpw_hd : ∀ ξ : Space d,
      ‖e_raw ξ * (h_d ξ : ℂ)‖ ≤ (B_final * (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ)))) * Jξ ξ := by
    intro ξ
    rw [norm_mul, he_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hξ : ξ ∈ Ω
    · have hb := hh_d_bound ξ hξ
      have hRge := hΩ_Rpos ξ hξ
      let u : Space d := ρ⁻¹ • (ξ - ξ₀)
      have hu_norm : ‖u‖ = ρ⁻¹ * ‖ξ - ξ₀‖ := by
        simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      have hu_ge1 : 1 ≤ ‖u‖ := by
        rw [hu_norm, le_inv_mul_iff₀ hρ_pos, mul_one]
        exact hRge
      have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu_ge1
      have h1u : 1 + ‖u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 := by nlinarith
      have hpow_u : ‖u‖ ^ (-(2 * (d : ℝ))) ≤ (2 : ℝ) ^ d * Jξ ξ := by
        have hstep1 : ((1 : ℝ) + ‖u‖ ^ 2) ^ d ≤ (2 * ‖u‖ ^ 2) ^ d :=
          pow_le_pow_left₀ (by positivity) h1u d
        have hstep2 : ((2 * ‖u‖ ^ 2) ^ d)⁻¹ ≤ (((1 : ℝ) + ‖u‖ ^ 2) ^ d)⁻¹ :=
          inv_anti₀ (by positivity) hstep1
        have hLHS : ‖u‖ ^ (-(2 * (d : ℝ))) = ((‖u‖ ^ 2) ^ d)⁻¹ := by
          rw [show -(2 * (d : ℝ)) = -((2 * d : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hu_pos.le, Real.rpow_natCast, pow_mul]
        have hRHS : Jξ ξ = (((1 : ℝ) + ‖u‖ ^ 2) ^ d)⁻¹ := by
          dsimp [Jξ, u]
          rw [show -(2 * (d : ℝ)) / 2 = -((d : ℝ)) by ring,
            Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [hLHS, hRHS]
        have hmul : ((‖u‖ ^ 2) ^ d)⁻¹ = (2 : ℝ) ^ d * ((2 * ‖u‖ ^ 2) ^ d)⁻¹ := by
          rw [mul_pow, mul_inv]
          field_simp
        rw [hmul]
        exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
      have hRsplit : ‖ξ - ξ₀‖ ^ (-((2 * d : ℕ) : ℝ)) =
          ρ ^ (-(2 * (d : ℝ))) * ‖u‖ ^ (-(2 * (d : ℝ))) := by
        have hnorm_eq : ‖ξ - ξ₀‖ = ρ * ‖u‖ := by
          rw [hu_norm]; field_simp [hρ_pos.ne']
        rw [hnorm_eq, Real.mul_rpow hρ_pos.le hu_pos.le]
        congr 1 <;> push_cast <;> ring
      calc |h_d ξ|
          ≤ B_final * ‖ξ - ξ₀‖ ^ (-((2 * d : ℕ) : ℝ)) := hb
        _ = B_final * (ρ ^ (-(2 * (d : ℝ))) * ‖u‖ ^ (-(2 * (d : ℝ)))) := by rw [hRsplit]
        _ ≤ B_final * (ρ ^ (-(2 * (d : ℝ))) * ((2 : ℝ) ^ d * Jξ ξ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_u (Real.rpow_nonneg hρ_pos.le _)) hB_nn
        _ = (B_final * (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ)))) * Jξ ξ := by ring
    · have h0 : h_d ξ = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hξ (hh_d_supp hm))
      rw [h0, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hB_nn (by positivity))
        (Real.rpow_nonneg hρ_pos.le _)) (Real.rpow_nonneg (by positivity) _)
  have hint_hd : ‖∫ ξ : Space d, e_raw ξ * (h_d ξ : ℂ)‖ ≤
      (B_final * (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ)))) * (ρ ^ d * I_d) := by
    calc ‖∫ ξ : Space d, e_raw ξ * (h_d ξ : ℂ)‖
        ≤ ∫ ξ : Space d, ‖e_raw ξ * (h_d ξ : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : Space d, (B_final * (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ)))) * Jξ ξ :=
          integral_mono hh_d_int.norm (hJξ_int.const_mul _) hpw_hd
      _ = (B_final * (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ)))) * (ρ ^ d * I_d) := by
          rw [integral_const_mul, hJξ_eval]
  have h2πτ_pos : 0 < (2 * Real.pi * |τ|) ^ d := pow_pos (by positivity) d
  have hsolve : ‖∫ ξ : Space d, e_raw ξ * (g₀ ξ : ℂ)‖ =
      ((2 * Real.pi * |τ|) ^ d)⁻¹ * ‖∫ ξ : Space d, e_raw ξ * (h_d ξ : ℂ)‖ := by
    rw [← hibp_d]
    field_simp [h2πτ_pos.ne']
  rw [hsolve]
  calc ((2 * Real.pi * |τ|) ^ d)⁻¹ * ‖∫ ξ : Space d, e_raw ξ * (h_d ξ : ℂ)‖
      ≤ ((2 * Real.pi * |τ|) ^ d)⁻¹ *
          ((B_final * (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ)))) * (ρ ^ d * I_d)) :=
        mul_le_mul_of_nonneg_left hint_hd (inv_nonneg.mpr h2πτ_pos.le)
    _ = ((2 * Real.pi) ^ (-(d : ℝ)) * (B_final * (2 : ℝ) ^ d * I_d)) * |τ| ^ (-(d : ℝ) / 2) := by
        have hpow_alg : ((2 * Real.pi * |τ|) ^ d)⁻¹ * (ρ ^ (-(2 * (d : ℝ))) * ρ ^ d) =
            (2 * Real.pi) ^ (-(d : ℝ)) * |τ| ^ (-(d : ℝ) / 2) := by
          have hρ_comb : ρ ^ (-(2 * (d : ℝ))) * ρ ^ d = |τ| ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast ρ d, ← Real.rpow_add hρ_pos, hρ_eq, ← Real.rpow_mul hτ_pos.le]
            congr 1; ring
          have hinv_split : ((2 * Real.pi * |τ|) ^ d)⁻¹ =
              (2 * Real.pi) ^ (-(d : ℝ)) * |τ| ^ (-(d : ℝ)) := by
            rw [mul_pow, mul_inv, Real.rpow_neg (by positivity), Real.rpow_natCast,
              Real.rpow_neg hτ_pos.le, Real.rpow_natCast]
          rw [hρ_comb, hinv_split, mul_assoc, ← Real.rpow_add hτ_pos]
          congr 2; ring
        calc ((2 * Real.pi * |τ|) ^ d)⁻¹ *
                ((B_final * (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ)))) * (ρ ^ d * I_d))
            = (((2 * Real.pi * |τ|) ^ d)⁻¹ * (ρ ^ (-(2 * (d : ℝ))) * ρ ^ d)) *
                (B_final * (2 : ℝ) ^ d * I_d) := by ring
          _ = ((2 * Real.pi) ^ (-(d : ℝ)) * |τ| ^ (-(d : ℝ) / 2)) *
                (B_final * (2 : ℝ) ^ d * I_d) := by rw [hpow_alg]
          _ = ((2 * Real.pi) ^ (-(d : ℝ)) * (B_final * (2 : ℝ) ^ d * I_d)) *
                |τ| ^ (-(d : ℝ) / 2) := by ring

private lemma inner_integral_bound {d : ℕ} {K : Set (Space d)} {ξ₀ : Space d}
    {τ ρ M₀ : ℝ} (hτ_pos : 0 < |τ|) (hρ_eq : ρ = |τ| ^ (-(1 : ℝ) / 2)) (hM₀_nn : 0 ≤ M₀)
    {χ : Space d → ℝ} (hχ_supp_K : tsupport χ ⊆ K) (hχ_bound : ∀ ξ ∈ K, |χ ξ| ≤ M₀)
    (η : ContDiffBump (0 : Space d)) (hη_rOut : η.rOut = 3 / 2)
    {e_raw : Space d → ℂ} (he_norm : ∀ ξ, ‖e_raw ξ‖ = 1)
    (hInt_in : Integrable (fun ξ => e_raw ξ * ((χ ξ * η (ρ⁻¹ • (ξ - ξ₀)) : ℝ) : ℂ)) volume) :
    ‖∫ ξ : Space d, e_raw ξ * ((χ ξ * η (ρ⁻¹ • (ξ - ξ₀)) : ℝ) : ℂ)‖ ≤
      (M₀ * (2 : ℝ) ^ d * volume.real (Metric.ball (0 : Space d) 1)) * |τ| ^ (-(d : ℝ) / 2) := by
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact Real.rpow_pos_of_pos hτ_pos _
  let ind : Space d → ℝ := Set.indicator (Metric.closedBall ξ₀ (2 * ρ)) (fun _ => M₀)
  have hind_int : Integrable ind volume :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  have hpw : ∀ ξ : Space d, ‖e_raw ξ * ((χ ξ * η (ρ⁻¹ • (ξ - ξ₀)) : ℝ) : ℂ)‖ ≤ ind ξ := by
    intro ξ
    rw [norm_mul, he_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hξ : ξ ∈ Metric.closedBall ξ₀ (2 * ρ)
    · simp only [ind, Set.indicator_of_mem hξ, abs_mul]
      have hη_le : |η (ρ⁻¹ • (ξ - ξ₀))| ≤ 1 := by
        rw [abs_of_nonneg η.nonneg]
        exact η.le_one
      by_cases hξK : ξ ∈ K
      · calc |χ ξ| * |η (ρ⁻¹ • (ξ - ξ₀))| ≤ M₀ * 1 := mul_le_mul (hχ_bound ξ hξK) hη_le (abs_nonneg _) hM₀_nn
          _ = M₀ := mul_one _
      · have hχ0 : χ ξ = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hξK (hχ_supp_K hm))
        simp [hχ0, hM₀_nn]
    · simp only [ind, Set.indicator_of_notMem hξ]
      have hdist : 2 * ρ < ‖ξ - ξ₀‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
      have harg : η.rOut ≤ dist (ρ⁻¹ • (ξ - ξ₀)) 0 := by
        rw [hη_rOut, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
        have h1 : (2 : ℝ) < ρ⁻¹ * ‖ξ - ξ₀‖ := by
          rw [lt_inv_mul_iff₀ hρ_pos]; linarith
        linarith
      have hη0 : η (ρ⁻¹ • (ξ - ξ₀)) = 0 := η.zero_of_le_dist harg
      simp [hη0]
  have hint_ind : ∫ ξ : Space d, ind ξ = M₀ * (2 * ρ) ^ d * volume.real (Metric.ball (0 : Space d) 1) := by
    simp only [ind, integral_indicator isClosed_closedBall.measurableSet, integral_const,
      MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter, smul_eq_mul]
    rw [Measure.addHaar_real_closedBall volume ξ₀ (by positivity), finrank_euclideanSpace_fin]
    ring
  have hρ_pow : ρ ^ d = |τ| ^ (-(d : ℝ) / 2) := by
    rw [hρ_eq, ← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le]
    congr 1; ring
  calc ‖∫ ξ : Space d, e_raw ξ * ((χ ξ * η (ρ⁻¹ • (ξ - ξ₀)) : ℝ) : ℂ)‖
      ≤ ∫ ξ : Space d, ‖e_raw ξ * ((χ ξ * η (ρ⁻¹ • (ξ - ξ₀)) : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Space d, ind ξ := integral_mono hInt_in.norm hind_int hpw
    _ = M₀ * (2 * ρ) ^ d * volume.real (Metric.ball (0 : Space d) 1) := hint_ind
    _ = (M₀ * (2 : ℝ) ^ d * volume.real (Metric.ball (0 : Space d) 1)) * |τ| ^ (-(d : ℝ) / 2) := by
        rw [mul_pow, hρ_pow]; ring

private lemma qv_deriv_identities {d : ℕ} {W : Set (Space d)} (hW_open : IsOpen W)
    (g gφ : Space d → Space d)
    (hg_coord_cd : ∀ k : Fin d, ContDiffOn ℝ ∞ (fun ξ => g ξ k) W)
    (hS_cd : ContDiffOn ℝ ∞ (fun ξ => ‖g ξ‖ ^ 2) W)
    (hS_ne_zero : ∀ ξ ∈ W, ‖g ξ‖ ^ 2 ≠ 0)
    (hpart_g : ∀ j k : Fin d, Set.EqOn (partDeriv j (fun z => g z k))
      (partDeriv j (fun z => gφ z k)) W) :
    let Q : Space d → ℝ := fun ξ => (‖g ξ‖ ^ 2)⁻¹
    let V : Fin d → Space d → ℝ := fun i ξ => g ξ i * Q ξ
    (∀ j : Fin d, Set.EqOn (partDeriv j Q)
      (fun ξ => (-2 : ℝ) * ∑ k : Fin d, Q ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ)) W) ∧
    (∀ j i : Fin d, Set.EqOn (partDeriv j (V i))
      (fun ξ => Q ξ * partDeriv j (fun z => gφ z i) ξ +
        (-2 : ℝ) * ∑ k : Fin d, V i ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ)) W) := by
  intro Q V
  have hQ_cd : ContDiffOn ℝ ∞ Q W := hS_cd.inv hS_ne_zero
  have hpart_Q : ∀ j : Fin d, Set.EqOn (partDeriv j Q)
      (fun ξ => (-2 : ℝ) * ∑ k : Fin d, Q ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ)) W := by
    intro j ξ hξ
    dsimp only
    have hS_eq : (fun z => ‖g z‖ ^ 2) = fun z => ∑ k : Fin d, g z k * g z k := by
      ext z
      rw [EuclideanSpace.norm_sq_eq]
      congr 1; ext k; rw [Real.norm_eq_abs, sq_abs, sq]
    have hdiff_S : DifferentiableAt ℝ (fun z => ‖g z‖ ^ 2) ξ :=
      differentiableAt_of_contDiffOn hW_open hS_cd hξ
    have hpart_S : partDeriv j (fun z => ‖g z‖ ^ 2) ξ =
        2 * ∑ k : Fin d, g ξ k * partDeriv j (fun z => gφ z k) ξ := by
      rw [hS_eq]
      have hsum_cd : ∀ k ∈ Finset.univ, ContDiffOn ℝ ∞ (fun z => g z k * g z k) W :=
        fun k _ => (hg_coord_cd k).mul (hg_coord_cd k)
      rw [partDeriv_sum_on hW_open Finset.univ _ hsum_cd j hξ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [partDeriv_mul_on hW_open (hg_coord_cd k) (hg_coord_cd k) j hξ]
      dsimp only
      rw [hpart_g j k hξ]
      ring
    have hinv : HasFDerivAt (fun z => (‖g z‖ ^ 2)⁻¹)
        ((-((‖g ξ‖ ^ 2) ^ 2)⁻¹) • fderiv ℝ (fun z => ‖g z‖ ^ 2) ξ) ξ :=
      (hasDerivAt_inv (hS_ne_zero ξ hξ)).comp_hasFDerivAt ξ hdiff_S.hasFDerivAt
    have hQ_eq : partDeriv j Q ξ = -((‖g ξ‖ ^ 2) ^ 2)⁻¹ * partDeriv j (fun z => ‖g z‖ ^ 2) ξ := by
      simp only [partDeriv, Q, hinv.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hQ_eq, hpart_S, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Q, V]
    ring
  refine ⟨hpart_Q, fun j i ξ hξ => ?_⟩
  have h1 := partDeriv_mul_on hW_open (hg_coord_cd i) hQ_cd j hξ
  dsimp only at h1 ⊢
  change partDeriv j (fun z => g z i * Q z) ξ = _
  rw [h1, hpart_g j i hξ, hpart_Q j hξ]
  have hmul_sum : g ξ i * ((-2 : ℝ) * ∑ k : Fin d, Q ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ)) =
      (-2 : ℝ) * ∑ k : Fin d, V i ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ) := by
    rw [show g ξ i * ((-2 : ℝ) * ∑ k : Fin d, Q ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ)) =
        (-2 : ℝ) * (g ξ i * ∑ k : Fin d, Q ξ * (V k ξ * partDeriv j (fun z => gφ z k) ξ)) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [V]; ring
  rw [hmul_sum]
  ring

private lemma cutoff_polyBound {d : ℕ} {W Ω : Set (Space d)} {ξ₀ : Space d} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hΩ_Rpos_strict : ∀ ξ ∈ Ω, 0 < ‖ξ - ξ₀‖)
    (η : ContDiffBump (0 : Space d)) (hη_rOut : η.rOut = 3 / 2)
    (M_η : ℕ → ℝ) (hM_η_bound : ∀ m : ℕ, ∀ α : List (Fin d), α.length = m →
      ∀ z : Space d, |wordDeriv α (η : Space d → ℝ) z| ≤ M_η m) :
    PolyBound W Ω ξ₀ 0 d (fun m => max 1 ((2 : ℝ) ^ m * M_η m))
      (fun ξ => 1 - η (ρ⁻¹ • (ξ - ξ₀))) := by
  have hηρ_cd : ContDiff ℝ ∞ (fun ξ : Space d => η (ρ⁻¹ • (ξ - ξ₀))) :=
    η.contDiff.comp (ContDiff.smul (f := fun _ : Space d => ρ⁻¹)
      (g := fun ξ : Space d => ξ - ξ₀) contDiff_const (contDiff_id.sub contDiff_const))
  refine ⟨(contDiff_const.sub hηρ_cd).contDiffOn, fun α _ ξ hξ => ?_⟩
  have hRpos := hΩ_Rpos_strict ξ hξ
  cases α with
  | nil =>
    simp only [wordDeriv, List.length_nil, add_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    have h1 : 0 ≤ 1 - η (ρ⁻¹ • (ξ - ξ₀)) := sub_nonneg.mpr η.le_one
    have h2 : 1 - η (ρ⁻¹ • (ξ - ξ₀)) ≤ 1 := sub_le_self 1 η.nonneg
    rw [abs_of_nonneg h1]
    exact h2.trans (le_max_left _ _)
  | cons j β =>
    rw [wordDeriv_one_sub_cons (fun z => η (ρ⁻¹ • (z - ξ₀))) hηρ_cd j β ξ, abs_neg]
    rw [wordDeriv_comp_affine (η : Space d → ℝ) η.contDiff ξ₀ ρ⁻¹ (j :: β) ξ, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ_pos.le) _)]
    by_cases hfar : 2 * ρ ≤ ‖ξ - ξ₀‖
    · have hout : ρ⁻¹ • (ξ - ξ₀) ∉ tsupport (η : Space d → ℝ) := by
        rw [η.tsupport_eq, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), hη_rOut]
        have h2 : (2 : ℝ) ≤ ρ⁻¹ * ‖ξ - ξ₀‖ := by
          rw [le_inv_mul_iff₀ hρ_pos]; linarith
        linarith
      have h0 : wordDeriv (j :: β) (η : Space d → ℝ) (ρ⁻¹ • (ξ - ξ₀)) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun hm => hout (tsupport_wordDeriv_subset (j :: β) (η : Space d → ℝ) hm))
      rw [h0, abs_zero, mul_zero]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hRpos.le _)
    · push Not at hfar
      have hinv_le : ρ⁻¹ ≤ 2 * ‖ξ - ξ₀‖⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hρ_pos]
        have : 1 < 2 * ‖ξ - ξ₀‖⁻¹ * ρ := by
          rw [show 2 * ‖ξ - ξ₀‖⁻¹ * ρ = (2 * ρ) / ‖ξ - ξ₀‖ by ring, one_lt_div hRpos]
          exact hfar
        linarith
      have hpow : (ρ⁻¹) ^ (j :: β).length ≤
          (2 : ℝ) ^ (j :: β).length * ‖ξ - ξ₀‖ ^ (-((0 + (j :: β).length : ℕ) : ℝ)) := by
        calc (ρ⁻¹) ^ (j :: β).length
            ≤ (2 * ‖ξ - ξ₀‖⁻¹) ^ (j :: β).length :=
              pow_le_pow_left₀ (inv_nonneg.mpr hρ_pos.le) hinv_le _
          _ = (2 : ℝ) ^ (j :: β).length * ‖ξ - ξ₀‖ ^ (-((0 + (j :: β).length : ℕ) : ℝ)) := by
              rw [mul_pow, zero_add, Real.rpow_neg hRpos.le, Real.rpow_natCast, inv_pow]
      have hM := hM_η_bound (j :: β).length (j :: β) rfl (ρ⁻¹ • (ξ - ξ₀))
      calc (ρ⁻¹) ^ (j :: β).length * |wordDeriv (j :: β) (η : Space d → ℝ) (ρ⁻¹ • (ξ - ξ₀))|
          ≤ ((2 : ℝ) ^ (j :: β).length * ‖ξ - ξ₀‖ ^ (-((0 + (j :: β).length : ℕ) : ℝ))) *
              M_η (j :: β).length :=
            mul_le_mul hpow hM (abs_nonneg _) (by positivity)
        _ = ((2 : ℝ) ^ (j :: β).length * M_η (j :: β).length) *
              ‖ξ - ξ₀‖ ^ (-((0 + (j :: β).length : ℕ) : ℝ)) := by ring
        _ ≤ max 1 ((2 : ℝ) ^ (j :: β).length * M_η (j :: β).length) *
              ‖ξ - ξ₀‖ ^ (-((0 + (j :: β).length : ℕ) : ℝ)) := by
            gcongr
            exact le_max_right _ _

/-! ### Main stationary phase decay theorem -/

private theorem h2_proof : OMA.R_mo_294500_R1_H4_R1_H2_R1.H2 := by
  intro d hd r c hr hc φ χ hφ_cd hφ_mono hχ_cd hχ_supp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2r_open : IsOpen (Metric.ball (0 : Space d) (2 * r)) := Metric.isOpen_ball
  let K : Set (Space d) := Metric.closedBall 0 r
  have hK_compact : IsCompact K := isCompact_closedBall 0 r
  have hK_sub : K ⊆ Metric.ball (0 : Space d) (2 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hχ_supp_K : tsupport χ ⊆ K := hχ_supp.trans Metric.ball_subset_closedBall
  have hχ_compact : HasCompactSupport χ :=
    hK_compact.of_isClosed_subset (isClosed_tsupport χ) hχ_supp_K

  -- Gradient of φ as a vector in Space d
  let gφ : Space d → Space d := fun ξ => (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ φ ξ)
  have hgφ_cd : ContDiffOn ℝ ∞ gφ (Metric.ball 0 (2 * r)) := by
    have hdf : ContDiffOn ℝ ∞ (fderiv ℝ φ) (Metric.ball 0 (2 * r)) :=
      (contDiffOn_infty_iff_fderiv_of_isOpen h2r_open).mp hφ_cd |>.2
    exact (InnerProductSpace.toDual ℝ (Space d)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hdf
  have hgφ_coord_cd : ∀ k : Fin d, ContDiffOn ℝ ∞ (fun ξ => gφ ξ k) (Metric.ball 0 (2 * r)) := by
    intro k
    have heval : ContDiff ℝ ∞ (fun v : Space d => v k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    exact heval.comp_contDiffOn hgφ_cd

  -- Uniform bounds on derivatives of partDeriv j (gφ k) and of χ on K
  let R₀ : ℝ := max (2 * r) 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_right _ _

  have hDφ_exists : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ j k : Fin d, ∀ α : List (Fin d), α.length = m → ∀ ξ ∈ K,
        |wordDeriv α (partDeriv j (fun z => gφ z k)) ξ| ≤ M := by
    intro m
    have hpair : ∀ p : Fin d × Fin d, ∃ M : ℝ, 0 ≤ M ∧
        ∀ α : List (Fin d), α.length = m → ∀ ξ ∈ K,
          |wordDeriv α (partDeriv p.1 (fun z => gφ z p.2)) ξ| ≤ M := fun p =>
      exists_wordDeriv_bound_on_compact h2r_open hK_compact hK_sub
        (partDeriv_contDiffOn h2r_open (hgφ_coord_cd p.2) p.1) m
    choose M hM0 hMb using hpair
    refine ⟨∑ p : Fin d × Fin d, M p, Finset.sum_nonneg fun p _ => hM0 p,
      fun j k α hα ξ hξ => ?_⟩
    exact (hMb (j, k) α hα ξ hξ).trans
      (Finset.single_le_sum (fun p _ => hM0 p) (Finset.mem_univ (j, k)))
  choose M_Dφ hM_Dφ_nonneg hM_Dφ_bound using hDφ_exists
  let BD : ℕ → ℝ := fun m => M_Dφ m * R₀ ^ m
  have hBD_nonneg : ∀ m, 0 ≤ BD m := fun m => mul_nonneg (hM_Dφ_nonneg m) (pow_nonneg hR₀_pos.le m)

  have hχ_exists : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ α : List (Fin d), α.length = m → ∀ ξ ∈ K, |wordDeriv α χ ξ| ≤ M := fun m =>
    exists_wordDeriv_bound_on_compact isOpen_univ hK_compact (subset_univ _) hχ_cd.contDiffOn m
  choose M_χ hM_χ_nonneg hM_χ_bound using hχ_exists
  let Bχ : ℕ → ℝ := fun m => M_χ m * R₀ ^ m
  have hBχ_nonneg : ∀ m, 0 ≤ Bχ m := fun m => mul_nonneg (hM_χ_nonneg m) (pow_nonneg hR₀_pos.le m)

  -- Fixed smooth bump η with rIn = 1, rOut = 3/2
  let η : ContDiffBump (0 : Space d) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  have hη_exists : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ α : List (Fin d), α.length = m → ∀ z : Space d, |wordDeriv α (η : Space d → ℝ) z| ≤ M :=
    fun m => exists_wordDeriv_bound_compactSupport η.contDiff η.hasCompactSupport m
  choose M_η hM_η_nonneg hM_η_bound using hη_exists
  let Bη : ℕ → ℝ := fun m => max 1 ((2 : ℝ) ^ m * M_η m)
  have hBη_nonneg : ∀ m, 0 ≤ Bη m := fun m => le_trans zero_le_one (le_max_left _ _)

  -- Global constants independent of y and τ
  let BV : ℕ → ℝ := (QVBound d c BD d).2
  have hBV_nonneg : ∀ k, 0 ≤ BV k := (QVBound_nonneg d hc hBD_nonneg d).2
  let B₀ : ℕ → ℝ := fun k => mulBound k Bχ Bη
  have hB₀_nonneg : ∀ k, 0 ≤ B₀ k := fun k => mulBound_nonneg k hBχ_nonneg hBη_nonneg
  let B_final : ℝ := iterBound d BV B₀ d 0
  have hB_final_nonneg : 0 ≤ B_final := iterBound_nonneg d hBV_nonneg hB₀_nonneg d 0

  -- Integrability of Japanese bracket (1 + ‖u‖²)^{-d} on Space d
  have hJ_int : Integrable (fun u : Space d => ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2)) volume := by
    apply integrable_rpow_neg_one_add_norm_sq
    rw [finrank_euclideanSpace_fin]
    linarith
  let I_d : ℝ := ∫ u : Space d, ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(2 * (d : ℝ)) / 2)
  have hI_d_nonneg : 0 ≤ I_d :=
    integral_nonneg fun u => Real.rpow_nonneg (by positivity) _

  -- L^1 norm of χ and unit ball volume
  let C_L1 : ℝ := ∫ ξ : Space d, |χ ξ|
  have hC_L1_nonneg : 0 ≤ C_L1 := integral_nonneg fun _ => abs_nonneg _
  let V_ball : ℝ := volume.real (Metric.ball (0 : Space d) 1)
  have hV_ball_nonneg : 0 ≤ V_ball := ENNReal.toReal_nonneg
  let C_inner : ℝ := M_χ 0 * (2 : ℝ) ^ d * V_ball
  let C_outer : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (B_final * (2 : ℝ) ^ d * I_d)
  let C_big : ℝ := max 1 (max (C_L1 * (2 : ℝ) ^ ((d : ℝ) / 2))
    ((C_inner + C_outer) * (2 : ℝ) ^ ((d : ℝ) / 2)))
  have hC_big_pos : 0 < C_big := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

  refine ⟨C_big, hC_big_pos, fun y τ => ?_⟩
  let e_raw : Space d → ℂ := fun ξ =>
    Complex.exp (↑(2 * Real.pi * (⟪y, ξ⟫ + τ * φ ξ)) * Complex.I)
  have he_raw_norm : ∀ ξ, ‖e_raw ξ‖ = 1 := fun ξ => Complex.norm_exp_ofReal_mul_I _
  have hχ_int : Integrable (fun ξ : Space d => |χ ξ|) volume :=
    hχ_cd.continuous.abs.integrable_of_hasCompactSupport hχ_compact.abs

  -- Case 1: |τ| ≤ 1
  by_cases hτ_small : |τ| ≤ 1
  · have hbound1 : ‖∫ ξ : Space d, e_raw ξ * (χ ξ : ℂ)‖ ≤ C_L1 := by
      calc ‖∫ ξ : Space d, e_raw ξ * (χ ξ : ℂ)‖
          ≤ ∫ ξ : Space d, ‖e_raw ξ * (χ ξ : ℂ)‖ := norm_integral_le_integral_norm _
        _ = ∫ ξ : Space d, |χ ξ| := by
            congr 1; ext ξ
            rw [norm_mul, he_raw_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpow_ge : (2 : ℝ) ^ (-(d : ℝ) / 2) ≤ (1 + |τ|) ^ (-(d : ℝ) / 2) := by
      have h1 : (1 + |τ|) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have h2 : (1 + |τ|) ^ (-(d : ℝ) / 2) = ((1 + |τ|) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
      have h3 : (2 : ℝ) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
      rw [h2, h3]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) h1
    have h2pow_cancel : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc ‖∫ ξ : Space d, e_raw ξ * (χ ξ : ℂ)‖
        ≤ C_L1 := hbound1
      _ = C_L1 * (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) := by
          rw [mul_assoc, h2pow_cancel, mul_one]
      _ ≤ C_L1 * (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + |τ|) ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ ≤ C_big * (1 + |τ|) ^ (-(d : ℝ) / 2) := by
          gcongr
          exact (le_max_left _ _).trans (le_max_right _ _)

  -- Case 2: 1 < |τ|
  · push Not at hτ_small
    have hτ_pos : 0 < |τ| := lt_trans zero_lt_one hτ_small
    have hτ_ne : τ ≠ 0 := abs_pos.mp hτ_pos
    let w : Space d := τ⁻¹ • y
    let ψ : Space d → ℝ := fun ξ => ⟪w, ξ⟫ + φ ξ
    have hphase_eq : ∀ ξ : Space d, 2 * Real.pi * (⟪y, ξ⟫ + τ * φ ξ) = 2 * Real.pi * τ * ψ ξ := by
      intro ξ
      simp only [ψ, w, inner_smul_left, RCLike.conj_to_real]
      field_simp [hτ_ne]
    have hψ_cd : ContDiffOn ℝ ∞ ψ (Metric.ball 0 (2 * r)) :=
      ((innerSL ℝ w).contDiff.contDiffOn).add hφ_cd
    let g : Space d → Space d := fun ξ => (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ ψ ξ)
    have hfderiv_ψ : ∀ ξ ∈ Metric.ball (0 : Space d) (2 * r),
        fderiv ℝ ψ ξ = innerSL ℝ w + fderiv ℝ φ ξ := by
      intro ξ hξ
      have h1 : DifferentiableAt ℝ (fun z : Space d => ⟪w, z⟫) ξ := (innerSL ℝ w).differentiableAt
      have h2 : DifferentiableAt ℝ φ ξ := differentiableAt_of_contDiffOn h2r_open hφ_cd hξ
      change fderiv ℝ (fun z => ⟪w, z⟫ + φ z) ξ = _
      rw [fderiv_fun_add h1 h2]
      congr 1
      exact (innerSL ℝ w).fderiv
    have hg_eq : ∀ ξ ∈ Metric.ball (0 : Space d) (2 * r), g ξ = w + gφ ξ := by
      intro ξ hξ
      simp only [g, gφ, hfderiv_ψ ξ hξ, map_add]
      congr 1
      apply (InnerProductSpace.toDual ℝ (Space d)).injective
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    have hg_cd : ContDiffOn ℝ ∞ g (Metric.ball 0 (2 * r)) :=
      (contDiffOn_const.add hgφ_cd).congr hg_eq
    have hg_coord_cd : ∀ k : Fin d, ContDiffOn ℝ ∞ (fun ξ => g ξ k) (Metric.ball 0 (2 * r)) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hg_cd
    have hg_sub : ∀ u ∈ Metric.ball (0 : Space d) (2 * r),
        ∀ v ∈ Metric.ball (0 : Space d) (2 * r),
        c * ‖u - v‖ ≤ ‖g u - g v‖ := by
      intro u hu v hv
      have hdiff : g u - g v = (InnerProductSpace.toDual ℝ (Space d)).symm (fderiv ℝ φ u - fderiv ℝ φ v) := by
        rw [hg_eq u hu, hg_eq v hv, add_sub_add_left_eq_sub, ← map_sub]
      rw [hdiff, LinearIsometryEquiv.norm_map]
      exact hφ_mono u hu v hv

    -- Minimizer ξ₀ of ‖g ξ‖ on compact nonempty K = closedBall 0 r
    have hK_nonempty : K.Nonempty := ⟨0, Metric.mem_closedBall_self hr.le⟩
    have hg_norm_cont : ContinuousOn (fun ξ => ‖g ξ‖) K :=
      (hg_cd.continuousOn.mono hK_sub).norm
    obtain ⟨ξ₀, hξ₀K, hξ₀_min⟩ := hK_compact.exists_isMinOn hK_nonempty hg_norm_cont
    have hg_lower : ∀ ξ ∈ K, (c / 2) * ‖ξ - ξ₀‖ ≤ ‖g ξ‖ := by
      intro ξ hξ
      have h1 : c * ‖ξ - ξ₀‖ ≤ ‖g ξ - g ξ₀‖ := hg_sub ξ (hK_sub hξ) ξ₀ (hK_sub hξ₀K)
      have h2 : ‖g ξ - g ξ₀‖ ≤ ‖g ξ‖ + ‖g ξ₀‖ := norm_sub_le _ _
      have h3 : ‖g ξ₀‖ ≤ ‖g ξ‖ := hξ₀_min hξ
      linarith

    -- Scale ρ = |τ|^{-1/2}
    let ρ : ℝ := |τ| ^ (-(1 : ℝ) / 2)
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hτ_pos _

    -- Split χ = χ_in + g₀ using η((ξ - ξ₀) / ρ)
    let ηρ : Space d → ℝ := fun ξ => η (ρ⁻¹ • (ξ - ξ₀))
    let χ_in : Space d → ℝ := fun ξ => χ ξ * ηρ ξ
    let g₀ : Space d → ℝ := fun ξ => χ ξ * (1 - ηρ ξ)
    have hηρ_cd : ContDiff ℝ ∞ ηρ :=
      η.contDiff.comp (ContDiff.smul (f := fun _ : Space d => ρ⁻¹)
        (g := fun ξ : Space d => ξ - ξ₀) contDiff_const (contDiff_id.sub contDiff_const))
    have hχ_in_cd : ContDiff ℝ ∞ χ_in := hχ_cd.mul hηρ_cd
    have hg₀_cd : ContDiff ℝ ∞ g₀ := hχ_cd.mul (contDiff_const.sub hηρ_cd)
    have hχ_in_supp : HasCompactSupport χ_in := hχ_compact.mul_right
    have hg₀_supp : HasCompactSupport g₀ := hχ_compact.mul_right

    have hsplit_eq : ∀ ξ : Space d,
        e_raw ξ * (χ ξ : ℂ) = e_raw ξ * (χ_in ξ : ℂ) + e_raw ξ * (g₀ ξ : ℂ) := by
      intro ξ
      simp only [χ_in, g₀]
      push_cast
      ring
    have hInt_of_supp : ∀ h : Space d → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ K →
        Integrable (fun ξ => e_raw ξ * (h ξ : ℂ)) volume := by
      intro h hh hsupp_h
      have hcont : Continuous (fun ξ => e_raw ξ * (h ξ : ℂ)) := by
        rw [continuous_iff_continuousAt]
        intro ξ
        by_cases hξ : ξ ∈ Metric.ball (0 : Space d) (2 * r)
        · have he_at : ContinuousAt e_raw ξ := by
            have h1 : ContinuousOn (fun z => (↑(2 * Real.pi * τ * ψ z) * Complex.I : ℂ))
                (Metric.ball 0 (2 * r)) :=
              (Complex.continuous_ofReal.continuousOn.comp
                (continuousOn_const.mul hψ_cd.continuousOn) (mapsTo_univ _ _)).mul
                continuousOn_const
            have h2 : ContinuousOn e_raw (Metric.ball 0 (2 * r)) :=
              (Complex.continuous_exp.comp_continuousOn h1).congr fun z _ => by
                simp only [e_raw, hphase_eq z, Function.comp_apply]
            exact h2.continuousAt (h2r_open.mem_nhds hξ)
          exact he_at.mul (Complex.continuous_ofReal.continuousAt.comp hh.continuous.continuousAt)
        · have hnot : ξ ∉ tsupport h := fun hm => hξ (hK_sub (hsupp_h hm))
          have hev : (fun z => e_raw z * (h z : ℂ)) =ᶠ[𝓝 ξ] 0 := by
            filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with z hz
            simp [image_eq_zero_of_notMem_tsupport hz]
          exact continuousAt_const.congr hev.symm
      have hcs : HasCompactSupport (fun ξ => e_raw ξ * (h ξ : ℂ)) := by
        refine hK_compact.of_isClosed_subset (isClosed_tsupport _) ?_
        exact (tsupport_mul_subset_right.trans (by
          simpa [tsupport, Function.support] using hsupp_h))
      exact hcont.integrable_of_hasCompactSupport hcs
    have hχ_in_tsupp_K : tsupport χ_in ⊆ K :=
      tsupport_mul_subset_left.trans hχ_supp_K
    have hg₀_tsupp_K : tsupport g₀ ⊆ K :=
      tsupport_mul_subset_left.trans hχ_supp_K
    have hI_split : ‖∫ ξ : Space d, e_raw ξ * (χ ξ : ℂ)‖ ≤
        ‖∫ ξ : Space d, e_raw ξ * (χ_in ξ : ℂ)‖ + ‖∫ ξ : Space d, e_raw ξ * (g₀ ξ : ℂ)‖ := by
      have heq : (∫ ξ : Space d, e_raw ξ * (χ ξ : ℂ)) =
          (∫ ξ : Space d, e_raw ξ * (χ_in ξ : ℂ)) + (∫ ξ : Space d, e_raw ξ * (g₀ ξ : ℂ)) := by
        rw [← integral_add (hInt_of_supp χ_in hχ_in_cd hχ_in_tsupp_K)
          (hInt_of_supp g₀ hg₀_cd hg₀_tsupp_K)]
        congr 1; ext ξ; exact hsplit_eq ξ
      rw [heq]
      exact norm_add_le _ _

    -- Inner integral bound: ‖I₁‖ ≤ C_inner * |τ|^{-d/2}
    have hI1_bound : ‖∫ ξ : Space d, e_raw ξ * (χ_in ξ : ℂ)‖ ≤
        C_inner * |τ| ^ (-(d : ℝ) / 2) :=
      inner_integral_bound hτ_pos rfl (hM_χ_nonneg 0) hχ_supp_K
        (fun ξ hξ => by simpa [wordDeriv] using hM_χ_bound 0 [] rfl ξ hξ)
        η rfl he_raw_norm (hInt_of_supp χ_in hχ_in_cd hχ_in_tsupp_K)

    -- Outer integral setup: Ω = tsupport χ ∩ (ball ξ₀ ρ)ᶜ ⊆ W = {ξ ∈ ball 0 (2r) | g ξ ≠ 0}
    let Ω : Set (Space d) := tsupport χ ∩ (Metric.ball ξ₀ ρ)ᶜ
    let W : Set (Space d) := {ξ ∈ Metric.ball (0 : Space d) (2 * r) | g ξ ≠ 0}
    have hΩ_closed : IsClosed Ω := (isClosed_tsupport χ).inter Metric.isOpen_ball.isClosed_compl
    have hΩ_compact : IsCompact Ω := hK_compact.of_isClosed_subset hΩ_closed (inter_subset_left.trans hχ_supp_K)
    have hW_open : IsOpen W := by
      have h1 : ContinuousOn g (Metric.ball 0 (2 * r)) := hg_cd.continuousOn
      exact h1.isOpen_inter_preimage h2r_open isOpen_ne
    have hΩ_Rpos : ∀ ξ ∈ Ω, ρ ≤ ‖ξ - ξ₀‖ := by
      intro ξ hξ
      have : ξ ∉ Metric.ball ξ₀ ρ := hξ.2
      simpa [Metric.mem_ball, dist_eq_norm] using this
    have hΩ_Rpos_strict : ∀ ξ ∈ Ω, 0 < ‖ξ - ξ₀‖ :=
      fun ξ hξ => lt_of_lt_of_le hρ_pos (hΩ_Rpos ξ hξ)
    have hΩ_sub_K : Ω ⊆ K := inter_subset_left.trans hχ_supp_K
    have hΩ_sub_W : Ω ⊆ W := by
      intro ξ hξ
      refine ⟨hK_sub (hΩ_sub_K hξ), ?_⟩
      have hnorm_pos : 0 < ‖g ξ‖ := by
        have h1 := hg_lower ξ (hΩ_sub_K hξ)
        have h2 : 0 < (c / 2) * ‖ξ - ξ₀‖ := mul_pos (by positivity) (hΩ_Rpos_strict ξ hξ)
        linarith
      exact norm_pos_iff.mp hnorm_pos
    have hΩ_Rle : ∀ ξ ∈ Ω, ‖ξ - ξ₀‖ ≤ R₀ := by
      intro ξ hξ
      have h1 : ‖ξ‖ ≤ r := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hΩ_sub_K hξ
      have h2 : ‖ξ₀‖ ≤ r := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hξ₀K
      calc ‖ξ - ξ₀‖ ≤ ‖ξ‖ + ‖ξ₀‖ := norm_sub_le _ _
        _ ≤ r + r := add_le_add h1 h2
        _ = 2 * r := by ring
        _ ≤ R₀ := le_max_left _ _
    have hg₀_tsupp_Ω : tsupport g₀ ⊆ Ω := by
      have h1 : tsupport g₀ ⊆ tsupport χ := tsupport_mul_subset_left
      have h2 : tsupport g₀ ⊆ (Metric.ball ξ₀ ρ)ᶜ := by
        intro ξ hξ hball
        have hmem : Metric.ball ξ₀ ρ ∈ 𝓝 ξ := Metric.isOpen_ball.mem_nhds hball
        have hev : g₀ =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [hmem] with z hz
          have hz_in : ρ⁻¹ • (z - ξ₀) ∈ Metric.closedBall (0 : Space d) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
            have hlt : ‖z - ξ₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            rw [inv_mul_le_iff₀ hρ_pos, mul_one]
            exact hlt.le
          have hη1 : ηρ z = 1 := η.one_of_mem_closedBall hz_in
          simp [g₀, hη1]
        exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hξ
      exact subset_inter h1 h2

    -- Define Q = ‖g‖⁻² and V i = g i * Q
    let Q : Space d → ℝ := fun ξ => (‖g ξ‖ ^ 2)⁻¹
    let V : Fin d → Space d → ℝ := fun i ξ => g ξ i * Q ξ
    have hS_ne_zero : ∀ ξ ∈ W, ‖g ξ‖ ^ 2 ≠ 0 :=
      fun ξ hξ => pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ.2)
    have hS_cd : ContDiffOn ℝ ∞ (fun ξ => ‖g ξ‖ ^ 2) W := by
      have h1 : ContDiffOn ℝ ∞ g W := hg_cd.mono (fun _ h => h.1)
      exact (contDiff_id.norm_sq ℝ).comp_contDiffOn h1
    have hQ_cd : ContDiffOn ℝ ∞ Q W := hS_cd.inv hS_ne_zero
    have hV_cd : ∀ i : Fin d, ContDiffOn ℝ ∞ (V i) W :=
      fun i => ((hg_coord_cd i).mono (fun _ h => h.1)).mul hQ_cd

    have hpart_g : ∀ j k : Fin d, Set.EqOn (partDeriv j (fun z => g z k))
        (partDeriv j (fun z => gφ z k)) W := by
      intro j k ξ hξ
      have hev : (fun z => g z k) =ᶠ[𝓝 ξ] (fun z => w k + gφ z k) := by
        filter_upwards [h2r_open.mem_nhds hξ.1] with z hz
        simp [hg_eq z hz]
      simp only [partDeriv, hev.fderiv_eq]
      rw [fderiv_const_add]
    obtain ⟨hpart_Q, hpart_V⟩ :=
      qv_deriv_identities hW_open g gφ (fun k => (hg_coord_cd k).mono (fun _ h => h.1))
        hS_cd hS_ne_zero hpart_g

    -- PolyBound for partDeriv j (gφ k) (p = 0, any N)
    have hDφ_pb : ∀ (N : ℕ) (j k : Fin d),
        PolyBound W Ω ξ₀ 0 N BD (partDeriv j (fun z => gφ z k)) := by
      intro N j k
      refine ⟨(partDeriv_contDiffOn h2r_open (hgφ_coord_cd k) j).mono (fun _ h => h.1),
        fun α _ ξ hξ => ?_⟩
      have h1 := hM_Dφ_bound α.length j k α rfl ξ (hΩ_sub_K hξ)
      have hRpos := hΩ_Rpos_strict ξ hξ
      have hRle := hΩ_Rle ξ hξ
      have hpow1 : (1 : ℝ) ≤ R₀ ^ α.length * ‖ξ - ξ₀‖ ^ (-((0 + α.length : ℕ) : ℝ)) := by
        rw [zero_add, Real.rpow_neg hRpos.le, Real.rpow_natCast, ← div_eq_mul_inv,
          one_le_div (pow_pos hRpos _)]
        exact pow_le_pow_left₀ hRpos.le hRle α.length
      calc |wordDeriv α (partDeriv j (fun z => gφ z k)) ξ|
          ≤ M_Dφ α.length := h1
        _ = M_Dφ α.length * 1 := (mul_one _).symm
        _ ≤ M_Dφ α.length * (R₀ ^ α.length * ‖ξ - ξ₀‖ ^ (-((0 + α.length : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow1 (hM_Dφ_nonneg _)
        _ = BD α.length * ‖ξ - ξ₀‖ ^ (-((0 + α.length : ℕ) : ℝ)) := by dsimp [BD]; ring

    have hV_pb_d : ∀ i : Fin d, PolyBound W Ω ξ₀ 1 d BV (V i) :=
      (qv_polyBound hW_open hΩ_sub_W hΩ_Rpos_strict hc hBD_nonneg g gφ Q V
        (fun _ _ => rfl) (fun _ _ _ => rfl) hQ_cd hV_cd
        (fun ξ hξ => hg_lower ξ (hΩ_sub_K hξ)) hpart_Q hpart_V hDφ_pb d).2

    -- PolyBound for χ and (1 - ηρ), hence g₀ = χ * (1 - ηρ)
    have hχ_pb : PolyBound W Ω ξ₀ 0 d Bχ χ := by
      refine ⟨hχ_cd.contDiffOn, fun α _ ξ hξ => ?_⟩
      have h1 := hM_χ_bound α.length α rfl ξ (hΩ_sub_K hξ)
      have hRpos := hΩ_Rpos_strict ξ hξ
      have hRle := hΩ_Rle ξ hξ
      have hpow1 : (1 : ℝ) ≤ R₀ ^ α.length * ‖ξ - ξ₀‖ ^ (-((0 + α.length : ℕ) : ℝ)) := by
        rw [zero_add, Real.rpow_neg hRpos.le, Real.rpow_natCast, ← div_eq_mul_inv,
          one_le_div (pow_pos hRpos _)]
        exact pow_le_pow_left₀ hRpos.le hRle α.length
      calc |wordDeriv α χ ξ|
          ≤ M_χ α.length := h1
        _ = M_χ α.length * 1 := (mul_one _).symm
        _ ≤ M_χ α.length * (R₀ ^ α.length * ‖ξ - ξ₀‖ ^ (-((0 + α.length : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow1 (hM_χ_nonneg _)
        _ = Bχ α.length * ‖ξ - ξ₀‖ ^ (-((0 + α.length : ℕ) : ℝ)) := by dsimp [Bχ]; ring

    have hη_pb : PolyBound W Ω ξ₀ 0 d Bη (fun ξ => 1 - ηρ ξ) :=
      cutoff_polyBound hρ_pos hΩ_Rpos_strict η rfl M_η hM_η_bound

    have hg₀_pb : PolyBound W Ω ξ₀ 0 d B₀ g₀ := by
      simpa only [add_zero] using
        hχ_pb.mul hW_open hΩ_sub_W hΩ_Rpos_strict hBχ_nonneg hBη_nonneg hη_pb

    have hiter_smooth_supp : ∀ k : ℕ,
        ContDiff ℝ ∞ ((stepOp V)^[k] g₀) ∧ tsupport ((stepOp V)^[k] g₀) ⊆ Ω := by
      intro k
      induction k with
      | zero => exact ⟨hg₀_cd, hg₀_tsupp_Ω⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact stepOp_smooth_supp hW_open hΩ_closed hΩ_sub_W hV_cd ih.1 ih.2

    have hiter_pb_d : PolyBound W Ω ξ₀ (2 * d) 0 (iterBound d BV B₀ d) ((stepOp V)^[d] g₀) := by
      simpa only [Nat.sub_self] using
        stepOp_iter_polyBound hW_open hΩ_sub_W hΩ_Rpos_strict hBV_nonneg hB₀_nonneg hV_pb_d hg₀_pb d (le_refl d)

    have hg_deriv : ∀ ξ ∈ W, ∀ j : Fin d, fderiv ℝ ψ ξ (eVec j) = g ξ j := by
      intro ξ _ j
      rw [← inner_eVec_right (g ξ) j]
      simp only [g, InnerProductSpace.toDual_symm_apply]
    have hsum_gV : ∀ ξ ∈ W, ∑ j : Fin d, g ξ j * V j ξ = 1 := by
      intro ξ hξW
      have hS : ∑ j : Fin d, g ξ j * g ξ j = ‖g ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        congr 1; ext j; rw [Real.norm_eq_abs, sq_abs, sq]
      calc ∑ j : Fin d, g ξ j * V j ξ
          = (∑ j : Fin d, g ξ j * g ξ j) * Q ξ := by
            simp only [V, Finset.sum_mul, mul_assoc]
        _ = ‖g ξ‖ ^ 2 * (‖g ξ‖ ^ 2)⁻¹ := by rw [hS]
        _ = 1 := mul_inv_cancel₀ (hS_ne_zero ξ hξW)
    have hibp_iter : ∀ k : ℕ,
        (2 * Real.pi * |τ|) ^ k * ‖∫ ξ : Space d, e_raw ξ * (g₀ ξ : ℂ)‖ =
          ‖∫ ξ : Space d, e_raw ξ * (((stepOp V)^[k] g₀) ξ : ℂ)‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_assoc, ih, Function.iterate_succ_apply']
        exact ibp_step_norm hW_open hΩ_closed hΩ_compact hΩ_sub_W (hψ_cd.mono (fun _ h => h.1))
          (fun ξ => by simp only [e_raw, hphase_eq ξ]) hg_deriv hV_cd hsum_gV
          (fun h hh hsupp => hInt_of_supp h hh (hsupp.trans hΩ_sub_K))
          (hiter_smooth_supp k).1 (hiter_smooth_supp k).2

    have hI2_bound : ‖∫ ξ : Space d, e_raw ξ * (g₀ ξ : ℂ)‖ ≤
        C_outer * |τ| ^ (-(d : ℝ) / 2) := by
      have hh_d_ss := hiter_smooth_supp d
      have hh_d_bound : ∀ ξ ∈ Ω, |((stepOp V)^[d] g₀) ξ| ≤ B_final * ‖ξ - ξ₀‖ ^ (-((2 * d : ℕ) : ℝ)) := by
        intro ξ hξ
        simpa only [wordDeriv, List.length_nil, add_zero] using hiter_pb_d.2 [] (le_refl 0) ξ hξ
      exact outer_integral_bound hτ_pos rfl hB_final_nonneg hΩ_Rpos he_raw_norm hh_d_ss.2
        (hInt_of_supp _ hh_d_ss.1 (hh_d_ss.2.trans hΩ_sub_K)) hh_d_bound (hibp_iter d) hJ_int

    -- Combine inner and outer bounds and convert |τ|^{-d/2} to (1 + |τ|)^{-d/2}
    have hτ_to_1τ : |τ| ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (1 + |τ|) ^ (-(d : ℝ) / 2) := by
      have h1 : (1 + |τ|) ^ ((d : ℝ) / 2) ≤ (2 * |τ|) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hτ_pos.le] at h1
      have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) * |τ| ^ ((d : ℝ) / 2) > 0 := by positivity
      have h3 : ((2 : ℝ) ^ ((d : ℝ) / 2) * |τ| ^ ((d : ℝ) / 2))⁻¹ ≤
          ((1 + |τ|) ^ ((d : ℝ) / 2))⁻¹ := inv_anti₀ (by positivity) h1
      have h4 : |τ| ^ (-(d : ℝ) / 2) = (|τ| ^ ((d : ℝ) / 2))⁻¹ := by
        rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hτ_pos.le]
      have h5 : (1 + |τ|) ^ (-(d : ℝ) / 2) = ((1 + |τ|) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
      rw [h4, h5]
      have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2))
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h6
      exact h6
    have hC_inner_nn : 0 ≤ C_inner :=
      mul_nonneg (mul_nonneg (hM_χ_nonneg 0) (by positivity)) hV_ball_nonneg
    have hC_outer_nn : 0 ≤ C_outer :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (mul_nonneg (mul_nonneg hB_final_nonneg (by positivity)) hI_d_nonneg)
    have hC_sum_nn : 0 ≤ C_inner + C_outer := add_nonneg hC_inner_nn hC_outer_nn
    calc ‖∫ ξ : Space d, e_raw ξ * (χ ξ : ℂ)‖
        ≤ ‖∫ ξ : Space d, e_raw ξ * (χ_in ξ : ℂ)‖ + ‖∫ ξ : Space d, e_raw ξ * (g₀ ξ : ℂ)‖ := hI_split
      _ ≤ C_inner * |τ| ^ (-(d : ℝ) / 2) + C_outer * |τ| ^ (-(d : ℝ) / 2) :=
          add_le_add hI1_bound hI2_bound
      _ = (C_inner + C_outer) * |τ| ^ (-(d : ℝ) / 2) := by ring
      _ ≤ (C_inner + C_outer) * ((2 : ℝ) ^ ((d : ℝ) / 2) * (1 + |τ|) ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hτ_to_1τ hC_sum_nn
      _ = ((C_inner + C_outer) * (2 : ℝ) ^ ((d : ℝ) / 2)) * (1 + |τ|) ^ (-(d : ℝ) / 2) := by ring
      _ ≤ C_big * (1 + |τ|) ^ (-(d : ℝ) / 2) := by
          gcongr
          exact (le_max_right _ _).trans (le_max_right _ _)

end OMA.P_mo_294500_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H2_R1.H2 :=
  OMA.P_mo_294500_R1_H4_R1_H2_R1_H2.h2_proof
