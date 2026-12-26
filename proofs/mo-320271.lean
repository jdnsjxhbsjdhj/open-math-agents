import OMAStatements.S_mo_320271
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_320271 Matrix Polynomial Topology

lemma W_open (i : Fin 3) : IsOpen (W i) :=
  isOpen_ne_fun (continuous_apply i) continuous_const

section db
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma dbar_congr {f g : (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ} (h : f =ᶠ[𝓝 p] g) (v) :
    dbar f p v = dbar g p v := by
  unfold dbar; rw [h.fderiv_eq]

lemma dbar_smul {f : (Fin 3 → ℂ) → ℂ} {s : (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ}
    (hf : DifferentiableAt ℝ f p) (hs : DifferentiableAt ℝ s p) (v) :
    dbar (fun q => f q • s q) p v = dbar f p v • s p + f p • dbar s p v := by
  unfold dbar
  have h := (hf.hasFDerivAt.smul hs.hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun q => f q • s q) p = _ := h
  rw [h']
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

lemma dbar_holo {f : (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ} (hf : DifferentiableAt ℂ f p) (v) :
    dbar f p v = 0 := by
  unfold dbar
  have h : fderiv ℝ f p = _ := (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_smul, Complex.I_mul_I]
  simp

lemma holo_of_dbar {f : (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ} (hf : DifferentiableAt ℝ f p)
    (h : ∀ v, dbar f p v = 0) : DifferentiableAt ℂ f p := by
  have hI : ∀ v, fderiv ℝ f p (Complex.I • v) = Complex.I • fderiv ℝ f p v := by
    intro v
    have h1 := h v
    unfold dbar at h1
    have h2 := (smul_eq_zero.mp h1).resolve_left (by norm_num)
    have h3 := congrArg (fun x => Complex.I • x) h2
    simp only [smul_add, smul_smul, Complex.I_mul_I, smul_zero, neg_smul, one_smul] at h3
    exact (add_neg_eq_zero.mp h3).symm
  refine (differentiableAt_iff_restrictScalars ℝ hf).mpr
    ⟨{ toFun := fderiv ℝ f p
       map_add' := map_add _
       map_smul' := ?_
       cont := (fderiv ℝ f p).cont }, ?_⟩
  · intro c v
    have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
      ext k
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im c]
      ring
    rw [hc, map_add, map_smul, map_smul, hI]
    simp only [RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  · ext v; rfl

lemma dbar_sum {r : ℕ} {F : Fin r → (Fin 3 → ℂ) → E} {p : Fin 3 → ℂ}
    (h : ∀ k, DifferentiableAt ℝ (F k) p) (v) :
    dbar (fun q => ∑ k, F k q) p v = ∑ k, dbar (F k) p v := by
  unfold dbar
  have h' : fderiv ℝ (fun q => ∑ k, F k q) p = ∑ k, fderiv ℝ (F k) p :=
    (HasFDerivAt.fun_sum fun k _ => (h k).hasFDerivAt).fderiv
  rw [h']
  simp only [ContinuousLinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]

lemma dbar_apply {r : ℕ} {f : (Fin 3 → ℂ) → Fin r → ℂ} {p : Fin 3 → ℂ}
    (h : DifferentiableAt ℝ f p) (v) (k : Fin r) :
    dbar f p v k = dbar (fun q => f q k) p v := by
  have h' : ∀ w, fderiv ℝ (fun q => f q k) p w = fderiv ℝ f p w k := fun w => by
    have := (hasFDerivAt_pi'.mp h.hasFDerivAt k).fderiv
    rw [this]; rfl
  unfold dbar
  simp only [h', Pi.smul_apply, Pi.add_apply]
end db

noncomputable def F (w : Fin 3 → ℕ) (i : Fin 3) (p : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 1) ℂ :=
  fun k _ => (p k / p i) ^ w k
def S (i : Fin 3) : Matrix (Fin 3) (Fin 2) ℂ := fun k l => if k = i.succAbove l then 1 else 0
def R (i : Fin 3) : Matrix (Fin 1) (Fin 3) ℂ := fun _ k => if k = i then 1 else 0
noncomputable def P (w : Fin 3 → ℕ) (i : Fin 3) (p : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 3) ℂ :=
  fun l k => (if k = i.succAbove l then 1 else 0) -
    (if k = i then (p (i.succAbove l) / p i) ^ w (i.succAbove l) else 0)

variable (w : Fin 3 → ℕ) (n : ℤ)

lemma RF {i p} (hp : p ∈ W i) : R i * F w i p = 1 := by
  have hp : p i ≠ 0 := hp
  ext a b
  fin_cases a; fin_cases b
  simp [R, F, Matrix.mul_apply, hp]

lemma PF {i p} (hp : p ∈ W i) : P w i p * F w i p = 0 := by
  have hp : p i ≠ 0 := hp
  ext a b
  simp [P, F, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, hp]

lemma PS (i p) : P w i p * S i = 1 := by
  ext a b
  simp [P, S, Matrix.mul_apply, Matrix.one_apply, Fin.succAbove_ne, eq_comm]

lemma SP {i p} (hp : p ∈ W i) : S i * P w i p = 1 - F w i p * R i := by
  have hp : p i ≠ 0 := hp
  ext a b
  by_cases h : a = i
  · subst h
    simp [P, S, F, R, Matrix.mul_apply, Matrix.one_apply, hp, (Fin.succAbove_ne _ _).symm, eq_comm]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h
    simp [P, S, F, R, Matrix.mul_apply, Matrix.one_apply, eq_comm]

noncomputable abbrev H : Cocycle 3 := splitBundle (fun k => n + (w k : ℤ))
noncomputable abbrev D : Cocycle 1 := splitBundle (fun _ => n)

lemma FD {i j p} (hi : p ∈ W i) (hj : p ∈ W j) :
    F w i p * D n i j p = H w n i j p * F w j p := by
  have hi : p i ≠ 0 := hi
  have hj : p j ≠ 0 := hj
  ext a b
  fin_cases b
  simp only [D, H, splitBundle, Matrix.mul_diagonal, Matrix.diagonal_mul, F]
  rw [zpow_add₀ (div_ne_zero hj hi), zpow_natCast, mul_assoc, ← mul_pow,
    div_mul_div_comm, mul_comm (p j), mul_div_mul_right _ _ hj, mul_comm]

lemma HH {i j k p} (hi : p ∈ W i) (hj : p ∈ W j) :
    H w n i j p * H w n j k p = H w n i k p := by
  have hi : p i ≠ 0 := hi
  have hj : p j ≠ 0 := hj
  simp only [H, splitBundle, Matrix.diagonal_mul_diagonal]
  congr 1; ext a
  rw [← mul_zpow]; congr 1; field_simp

lemma H1 {i p} (hi : p ∈ W i) : H w n i i p = 1 := by
  have hi : p i ≠ 0 := hi
  simp [H, splitBundle, hi]

noncomputable def G : Cocycle 2 := fun i j p => P w i p * H w n i j p * S j

lemma GP {i j p} (hi : p ∈ W i) (hj : p ∈ W j) :
    P w i p * H w n i j p = G w n i j p * P w j p := by
  rw [G, Matrix.mul_assoc _ (S j), SP w hj, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (P w i p), ← FD w n hi hj, ← Matrix.mul_assoc,
    PF w hi]
  simp

lemma div_diff (i k : Fin 3) :
    DifferentiableOn ℂ (fun p : Fin 3 → ℂ => p k / p i) (W i) := by
  intro p hp
  have hp' : p i ≠ 0 := hp
  have h3 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q k / q i) p := by
    simp only [div_eq_mul_inv]
    have h1 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q k) p := by fun_prop
    have h2 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q i) p := by fun_prop
    have h4 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => (q i)⁻¹) p :=
      DifferentiableAt.comp (g := fun z : ℂ => z⁻¹) p (differentiableAt_inv hp') h2
    exact h1.mul h4
  exact h3.differentiableWithinAt

lemma zpow_diff (i j : Fin 3) (m : ℤ) :
    DifferentiableOn ℂ (fun p : Fin 3 → ℂ => (p j / p i) ^ m) (W i ∩ W j) := by
  intro p hp
  have h0 : p j / p i ≠ 0 := div_ne_zero hp.2 hp.1
  have h1 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q j / q i) p :=
    (div_diff i j).differentiableAt ((W_open i).mem_nhds hp.1)
  have h2 : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => (q j / q i) ^ m) p :=
    DifferentiableAt.comp (g := fun z : ℂ => z ^ m) p
      (differentiableAt_zpow.mpr (Or.inl h0)) h1
  exact h2.differentiableWithinAt

lemma P_diff (i a b) : DifferentiableOn ℂ (fun p => P w i p a b) (W i) := by
  unfold P
  refine (differentiableOn_const _).sub ?_
  split_ifs
  · exact (div_diff _ _).pow _
  · exact differentiableOn_const _

lemma split_diff {r : ℕ} (e : Fin r → ℤ) (i j a b) :
    DifferentiableOn ℂ (fun p => splitBundle e i j p a b) (W i ∩ W j) := by
  unfold splitBundle
  by_cases h : a = b
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    exact zpow_diff i j _
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact differentiableOn_const _

lemma ratio (p : Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0) (i k) : (c • p) k / (c • p) i = p k / p i := by
  simp [mul_div_mul_left _ _ hc]

lemma P_scale (p : Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0) (i) : P w i (c • p) = P w i p := by
  funext x y; simp only [P, ratio p hc]

lemma G_bundle : IsHolomorphicBundle (G w n) := by
  refine ⟨fun i j a b => ?_, fun i j p c hc => ?_, fun i p hp => ?_, fun i j k p hi hj hk => ?_⟩
  · simp only [G, Matrix.mul_apply]
    refine DifferentiableOn.fun_sum fun k _ => DifferentiableOn.mul_const ?_ _
    exact DifferentiableOn.fun_sum fun l _ =>
      ((P_diff w i a l).mono Set.inter_subset_left).mul (split_diff _ i j l k)
  · simp only [G, H, P_scale w p hc, splitBundle, ratio p hc]
  · rw [G, H1 w n hp, Matrix.mul_one, PS]
  · rw [G.eq_1 w n j k p, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← GP w n hi hj,
      Matrix.mul_assoc (P w i p), HH w n hi hj, G]

lemma G_exact : IsShortExact (r := 1) (s := 3) (F w) (P w) := by
  intro i p hp
  refine ⟨?_, ?_, ?_⟩
  · refine Function.LeftInverse.injective (g := (R i).mulVec) fun v => ?_
    rw [Matrix.mulVec_mulVec, RF w hp, Matrix.one_mulVec]
  · intro v
    constructor
    · intro h
      refine ⟨R i *ᵥ v, ?_⟩
      have := congrArg (S i *ᵥ ·) h
      simp only [Matrix.mulVec_mulVec, SP w hp, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      rw [Matrix.mulVec_mulVec]
      exact (sub_eq_zero.mp this).symm
    · rintro ⟨u, rfl⟩
      rw [Matrix.mulVec_mulVec, PF w hp, Matrix.zero_mulVec]
  · intro v
    exact ⟨S i *ᵥ v, by rw [Matrix.mulVec_mulVec, PS, Matrix.one_mulVec]⟩

lemma part1 (c₁ c₂ : ℤ) : ∃ g : Cocycle 2, IsHolomorphicBundle g ∧ HasChernNumbers g c₁ c₂ := by
  obtain ⟨k, a, c, ha, hc⟩ : ∃ (k : ℤ) (a c : ℕ), (a : ℤ) = k ^ 2 - k * c₁ + c₂ ∧
      (c : ℤ) = a + 1 - c₁ + 2 * k := by
    have h1 := le_abs_self c₁
    have h2 := neg_abs_le c₂
    have h3 := abs_nonneg c₁
    have h4 := abs_nonneg c₂
    have h5 : 0 ≤ (|c₁| + |c₂| + 1) ^ 2 - (|c₁| + |c₂| + 1) * c₁ + c₂ := by
      nlinarith [mul_nonneg h3 h4, mul_nonneg (by positivity : 0 ≤ |c₁| + |c₂| + 1) (sub_nonneg.mpr h1), mul_nonneg h4 h4]
    refine ⟨|c₁| + |c₂| + 1, _, Int.toNat _, Int.toNat_of_nonneg h5, Int.toNat_of_nonneg ?_⟩
    rw [Int.toNat_of_nonneg h5]
    linarith
  let w : Fin 3 → ℕ := ![a, 1, c]
  let n : ℤ := c₁ - k - a - 1
  refine ⟨G w n, G_bundle w n, 1, fun _ => n, fun k => n + (w k : ℤ), F w, P w,
    ⟨fun i a b => ?_, fun i p c hc => ?_, fun i j p hi hj => FD w n hi hj⟩,
    ⟨P_diff w, fun i p c hc => P_scale w p hc i, fun i j p hi hj => GP w n hi hj⟩, G_exact w, ?_⟩
  · exact (div_diff _ _).pow _
  · funext x y; simp only [F, ratio p hc]
  · refine ⟨C (c₂ * n - (n + a) * (n + 1) * (n + c)), ?_⟩
    have e1 : c₁ + n = (n + a) + (n + 1) + (n + c) := by simp only [n]; rw [hc]; ring
    have e2 : c₂ + c₁ * n = (n + a) * (n + 1) + (n + a) * (n + c) + (n + 1) * (n + c) := by
      simp only [n]; rw [hc]
      have : c₂ = a - k ^ 2 + k * c₁ := by rw [ha]; ring
      rw [this]; ring
    have e1' := congrArg (C : ℤ → ℤ[X]) e1
    have e2' := congrArg (C : ℤ → ℤ[X]) e2
    have hp : ∏ l : Fin (1 + 2), (1 + C (n + (w l : ℤ)) * X) =
        (1 + C (n + (a : ℤ)) * X) * (1 + C (n + 1) * X) * (1 + C (n + (c : ℤ)) * X) := by
      exact Fin.prod_univ_three _
    rw [hp]
    simp only [Finset.univ_unique, Finset.prod_singleton]
    simp only [C_add, C_mul, C_sub] at e1' e2' ⊢
    linear_combination X * e1' + X ^ 2 * e2'

end OMA_Helpers

open OMA.S_mo_320271 OMA_Helpers Matrix Topology in
theorem OMA.solution : type_of% @OMA.S_mo_320271.main := by
  refine ⟨part1, fun r g hg s hs => ?_⟩
  have hd : ∀ i, ∀ p ∈ W i, DifferentiableAt ℝ (s i) p := fun i p hp =>
    ((hs.1 i).contDiffAt ((W_open i).mem_nhds hp)).differentiableAt (by simp)
  refine ⟨fun i j p v hi hj => ?_, fun f hf i p hp v => ?_, fun h i p hp => ?_, fun h i p hp v => ?_⟩
  · have hn : W i ∩ W j ∈ 𝓝 p := ((W_open i).inter (W_open j)).mem_nhds ⟨hi, hj⟩
    have hdj : ∀ l, DifferentiableAt ℝ (fun q => s j q l) p :=
      fun l => differentiableAt_pi.mp (hd j p hj) l
    have hG : ∀ k l, DifferentiableAt ℂ (fun q => g i j q k l) p :=
      fun k l => (hg.1 i j k l).differentiableAt hn
    have hG' : ∀ k l, DifferentiableAt ℝ (fun q => g i j q k l) p :=
      fun k l => (hG k l).restrictScalars ℝ
    funext k
    rw [dbar_apply (hd i p hi)]
    have he : (fun q => s i q k) =ᶠ[𝓝 p] fun q => ∑ l, g i j q k l • s j q l := by
      filter_upwards [hn] with q hq
      rw [hs.2.2 i j q hq.1 hq.2]; rfl
    refine (dbar_congr he v).trans ((dbar_sum (F := fun l q => g i j q k l • s j q l)
      (fun l => (hG' k l).smul (hdj l)) v).trans ?_)
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine (dbar_smul (hG' k l) (hdj l) v).trans ?_
    rw [dbar_holo (hG k l), dbar_apply (hd j p hj)]
    simp
  · have h0 : p ≠ 0 := fun h => hp (by simp [h])
    exact dbar_smul ((hf.contDiffAt (isOpen_ne.mem_nhds h0)).differentiableAt (by simp)) (hd i p hp) v
  · exact (holo_of_dbar (hd i p hp) (h i p hp)).differentiableWithinAt
  · exact dbar_holo ((h i).differentiableAt ((W_open i).mem_nhds hp)) v
