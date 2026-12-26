import OMAStatements.S_mo_499680
open MeasureTheory Filter Topology Set
open OMA.S_mo_499680
namespace Mo499680
/-! ### Section 1: Coordinate helpers and `k`-prong one-parameter flow -/
@[simp] lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl
@[simp] lemma vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl
lemma vec2_eta (u : Fin 2 → ℝ) : vec2 (u 0) (u 1) = u := by
  funext i; fin_cases i <;> rfl
lemma vec3_eta (v : Fin 3 → ℝ) : vec3 (v 0) (v 1) (v 2) = v := by
  funext i; fin_cases i <;> rfl
lemma contDiff_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => vec2 (f x) (g x)) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · exact hf
  · exact hg
lemma contDiffAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => vec2 (f y) (g y)) x := by
  rw [contDiffAt_pi]; intro i; fin_cases i
  · exact hf
  · exact hg
lemma contDiffAt_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {f g h : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hh : ContDiffAt ℝ n h x) :
    ContDiffAt ℝ n (fun y => vec3 (f y) (g y) (h y)) x := by
  rw [contDiffAt_pi]; intro i; fin_cases i
  · exact hf
  · exact hg
  · exact hh
lemma continuous_vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => vec2 (f x) (g x)) := by
  rw [continuous_pi_iff]; intro i; fin_cases i
  · exact hf
  · exact hg
lemma continuous_vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => vec3 (f x) (g x) (h x)) := by
  rw [continuous_pi_iff]; intro i; fin_cases i
  · exact hf
  · exact hg
  · exact hh
lemma hasDerivAt_vec3 {f g h : ℝ → ℝ} {a b c r : ℝ}
    (hf : HasDerivAt f a r) (hg : HasDerivAt g b r) (hh : HasDerivAt h c r) :
    HasDerivAt (fun t => vec3 (f t) (g t) (h t)) (vec3 a b c) r := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hf
  · exact hg
  · exact hh
noncomputable def vComplex (v : Fin 3 → ℝ) : ℂ :=
  (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
@[simp] lemma vComplex_re (v : Fin 3 → ℝ) : (vComplex v).re = v 0 := by
  simp [vComplex]
@[simp] lemma vComplex_im (v : Fin 3 → ℝ) : (vComplex v).im = v 1 := by
  simp [vComplex]
@[simp] lemma vComplex_vec3 (z : ℂ) (t : ℝ) : vComplex (vec3 z.re z.im t) = z := by
  apply Complex.ext <;> simp [vComplex]
lemma contDiff_vComplex : ContDiff ℝ (⊤ : ℕ∞) vComplex :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 0)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)
@[simp] lemma flatToComplex_re (u : Fin 2 → ℝ) : (flatToComplex u).re = u 0 := by
  simp [flatToComplex]
@[simp] lemma flatToComplex_im (u : Fin 2 → ℝ) : (flatToComplex u).im = u 1 := by
  simp [flatToComplex]
noncomputable def prongUnit (z : ℂ) : ℂ :=
  starRingEnd ℂ z / (‖z‖ : ℂ)
noncomputable def prongFac (k : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  (Real.cosh s : ℂ) + (Real.sinh s : ℂ) * (prongUnit z) ^ k
lemma norm_prongUnit {z : ℂ} (hz : z ≠ 0) : ‖prongUnit z‖ = 1 := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp [prongUnit, Complex.norm_real, hn]
lemma norm_prongUnit_pow (k : ℕ) {z : ℂ} (hz : z ≠ 0) : ‖(prongUnit z) ^ k‖ = 1 := by
  rw [norm_pow, norm_prongUnit hz, one_pow]
lemma prongUnit_pow_mul_conj (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (prongUnit z) ^ k * starRingEnd ℂ ((prongUnit z) ^ k) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_prongUnit_pow k hz]
  simp
lemma cosh_sub_abs_sinh (s : ℝ) : Real.cosh s - |Real.sinh s| = Real.exp (-|s|) := by
  rcases le_or_gt 0 s with hs | hs
  · have hsh : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
    rw [abs_of_nonneg hs, abs_of_nonneg hsh, Real.cosh_eq, Real.sinh_eq]; ring
  · have hsh : Real.sinh s < 0 := Real.sinh_neg_iff.mpr hs
    rw [abs_of_neg hs, abs_of_neg hsh, neg_neg, Real.cosh_eq, Real.sinh_eq]; ring
lemma cosh_add_abs_sinh (s : ℝ) : Real.cosh s + |Real.sinh s| = Real.exp |s| := by
  rcases le_or_gt 0 s with hs | hs
  · have hsh : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs
    rw [abs_of_nonneg hs, abs_of_nonneg hsh, Real.cosh_eq, Real.sinh_eq]; ring
  · have hsh : Real.sinh s < 0 := Real.sinh_neg_iff.mpr hs
    rw [abs_of_neg hs, abs_of_neg hsh, Real.cosh_eq, Real.sinh_eq]; ring
lemma prongFac_re_pos (k : ℕ) (s : ℝ) {z : ℂ} (hz : z ≠ 0) : 0 < (prongFac k s z).re := by
  have hre : (prongFac k s z).re = Real.cosh s + Real.sinh s * ((prongUnit z) ^ k).re := by
    simp only [prongFac, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have habs : |Real.sinh s * ((prongUnit z) ^ k).re| ≤ |Real.sinh s| := by
    rw [abs_mul]
    have h1 : |((prongUnit z) ^ k).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (norm_prongUnit_pow k hz)
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hlow : Real.exp (-|s|) ≤ (prongFac k s z).re := by
    rw [hre, ← cosh_sub_abs_sinh s]; linarith [neg_le_of_abs_le habs]
  exact lt_of_lt_of_le (Real.exp_pos _) hlow
lemma prongFac_mem_slitPlane (k : ℕ) (s : ℝ) {z : ℂ} (hz : z ≠ 0) :
    prongFac k s z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (prongFac_re_pos k s hz))
lemma prongFac_ne_zero (k : ℕ) (s : ℝ) {z : ℂ} (hz : z ≠ 0) : prongFac k s z ≠ 0 :=
  Complex.slitPlane_ne_zero (prongFac_mem_slitPlane k s hz)
lemma norm_prongFac_le (k : ℕ) (s : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖prongFac k s z‖ ≤ Real.exp |s| := by
  calc ‖prongFac k s z‖
      ≤ ‖(Real.cosh s : ℂ)‖ + ‖(Real.sinh s : ℂ) * (prongUnit z) ^ k‖ := norm_add_le _ _
    _ = Real.cosh s + |Real.sinh s| := by
        rw [norm_mul, norm_prongUnit_pow k hz, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos s)]
    _ = Real.exp |s| := cosh_add_abs_sinh s
lemma prongModel_of_ne_zero (k : ℕ) (s : ℝ) {z : ℂ} (hz : z ≠ 0) :
    prongModel k s z =
      z * Complex.exp (((2 : ℝ) / (k : ℝ) : ℂ) * Complex.log (prongFac k s z)) := by
  simp [prongModel, hz, prongFac, prongUnit]
@[simp] lemma prongModel_zero (k : ℕ) (s : ℝ) : prongModel k s 0 = 0 := by
  simp [prongModel]
@[simp] lemma prongModel_zero_time (k : ℕ) (z : ℂ) : prongModel k 0 z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [prongModel, hz]
lemma prongModel_eq_zero_iff (k : ℕ) (s : ℝ) (z : ℂ) : prongModel k s z = 0 ↔ z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [prongModel_of_ne_zero k s hz]
    exact ⟨fun h => (mul_ne_zero hz (Complex.exp_ne_zero _) h).elim, fun h => (hz h).elim⟩
lemma norm_prongModel_le {k : ℕ} (hk : 2 ≤ k) (s : ℝ) (z : ℂ) :
    ‖prongModel k s z‖ ≤ Real.exp |s| * ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [prongModel_of_ne_zero k s hz, norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    have hre : (((2 : ℝ) / (k : ℝ) : ℂ) * Complex.log (prongFac k s z)).re =
        (2 / (k : ℝ)) * Real.log ‖prongFac k s z‖ := by
      rw [← Complex.ofReal_div, Complex.re_ofReal_mul, Complex.log_re]
    rw [hre]
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have h2k : 2 / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast hk)
    have hwpos : 0 < ‖prongFac k s z‖ := norm_pos_iff.mpr (prongFac_ne_zero k s hz)
    have hlog : Real.log ‖prongFac k s z‖ ≤ |s| := by
      have := Real.log_le_log hwpos (norm_prongFac_le k s hz)
      rwa [Real.log_exp] at this
    calc (2 / (k : ℝ)) * Real.log ‖prongFac k s z‖
        ≤ (2 / (k : ℝ)) * |s| := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 1 * |s| := mul_le_mul_of_nonneg_right h2k (abs_nonneg s)
      _ = |s| := one_mul _
lemma log_mul_of_re_pos {w₁ w₂ : ℂ} (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) :
    Complex.log (w₁ * w₂) = Complex.log w₁ + Complex.log w₂ := by
  have h1ne : w₁ ≠ 0 := fun h => by simp [h] at h₁
  have h2ne : w₂ ≠ 0 := fun h => by simp [h] at h₂
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
  · rw [Complex.log_im]; exact Complex.neg_pi_lt_arg _
  · rw [Complex.log_im]; exact Complex.arg_le_pi _
  · rw [Complex.add_im, Complex.log_im, Complex.log_im]
    linarith [Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl h₁),
      Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl h₂)]
  · rw [Complex.add_im, Complex.log_im, Complex.log_im]
    linarith [Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h₁),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl h₂)]
  · rw [Complex.exp_add, Complex.exp_log h1ne, Complex.exp_log h2ne,
      Complex.exp_log (mul_ne_zero h1ne h2ne)]
lemma prongModel_add {k : ℕ} (hk : 1 ≤ k) (s₁ s₂ : ℝ) (z : ℂ) :
    prongModel k s₁ (prongModel k s₂ z) = prongModel k (s₁ + s₂) z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hkne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set w₂ := prongFac k s₂ z
    set L₂ := Complex.log w₂
    set c : ℂ := ((2 : ℝ) / (k : ℝ) : ℂ)
    have hc_conj : starRingEnd ℂ c = c := by
      simp only [c, ← Complex.ofReal_div, Complex.conj_ofReal]
    have hz₂_eq : prongModel k s₂ z = z * Complex.exp (c * L₂) := prongModel_of_ne_zero k s₂ hz
    set z₂ := prongModel k s₂ z
    have hz₂ : z₂ ≠ 0 := (prongModel_eq_zero_iff k s₂ z).not.mpr hz
    have hw₂_re : 0 < w₂.re := prongFac_re_pos k s₂ hz
    have hw₂_ne : w₂ ≠ 0 := prongFac_ne_zero k s₂ hz
    have hu₂ : prongUnit z₂ = prongUnit z * Complex.exp (c * (starRingEnd ℂ L₂ - (L₂.re : ℂ))) := by
      unfold prongUnit
      rw [hz₂_eq, map_mul, ← Complex.exp_conj, map_mul, hc_conj, norm_mul, Complex.norm_exp]
      have hre : (c * L₂).re = (2 / (k : ℝ)) * L₂.re := by
        simp only [c, ← Complex.ofReal_div, Complex.re_ofReal_mul]
      rw [hre, Complex.ofReal_mul, Complex.ofReal_exp, mul_div_mul_comm, ← Complex.exp_sub]
      congr 2
      simp only [c, ← Complex.ofReal_div, Complex.ofReal_mul]; ring
    have hu₂_pow : (prongUnit z₂) ^ k = (prongUnit z) ^ k * (starRingEnd ℂ w₂ / w₂) := by
      rw [hu₂, mul_pow, ← Complex.exp_nat_mul]
      have hexp : (k : ℂ) * (c * (starRingEnd ℂ L₂ - (L₂.re : ℂ))) = starRingEnd ℂ L₂ - L₂ := by
        have hkc : (k : ℂ) * c = 2 := by
          simp only [c, Complex.ofReal_ofNat, Complex.ofReal_natCast]
          exact mul_div_cancel₀ 2 hkne
        rw [← mul_assoc, hkc]
        apply Complex.ext <;> simp <;> ring
      rw [hexp, Complex.exp_sub, Complex.exp_conj, Complex.exp_log hw₂_ne]
    set w₁ := prongFac k s₁ z₂
    have hw₁_re : 0 < w₁.re := prongFac_re_pos k s₁ hz₂
    have hmul : w₂ * w₁ = prongFac k (s₁ + s₂) z := by
      have h1 : w₂ * w₁ =
          (Real.cosh s₁ : ℂ) * w₂ +
            (Real.sinh s₁ : ℂ) * ((prongUnit z) ^ k * starRingEnd ℂ w₂) := by
        simp only [w₁, prongFac, hu₂_pow, mul_add]
        refine congrArg₂ (· + ·) (mul_comm _ _) ?_
        calc w₂ * ((Real.sinh s₁ : ℂ) * ((prongUnit z) ^ k * (starRingEnd ℂ w₂ / w₂)))
            = (Real.sinh s₁ : ℂ) * ((prongUnit z) ^ k * (w₂ * (starRingEnd ℂ w₂ / w₂))) := by
                ring
          _ = (Real.sinh s₁ : ℂ) * ((prongUnit z) ^ k * starRingEnd ℂ w₂) := by
              rw [mul_div_cancel₀ _ hw₂_ne]
      have h2 : (prongUnit z) ^ k * starRingEnd ℂ w₂ =
          (Real.cosh s₂ : ℂ) * (prongUnit z) ^ k + (Real.sinh s₂ : ℂ) := by
        simp only [w₂, prongFac, map_add, map_mul, Complex.conj_ofReal, mul_add]
        rw [mul_left_comm ((prongUnit z) ^ k), prongUnit_pow_mul_conj k hz, mul_one]
        ring
      rw [h1, h2]
      simp only [w₂, prongFac, Real.cosh_add, Real.sinh_add, Complex.ofReal_add,
        Complex.ofReal_mul]
      ring
    rw [prongModel_of_ne_zero k s₁ hz₂, prongModel_of_ne_zero k (s₁ + s₂) hz, hz₂_eq,
      mul_assoc, ← Complex.exp_add, ← mul_add, ← hmul, log_mul_of_re_pos hw₂_re hw₁_re, ← hz₂_eq]
lemma prongModel_mul_root {k : ℕ} {ω : ℂ} (hω : ω ^ k = 1) (hn : ‖ω‖ = 1) (s : ℝ) (z : ℂ) :
    prongModel k s (ω * z) = ω * prongModel k s z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hω0 : ω ≠ 0 := fun h => by simp [h] at hn
    have hu : (prongUnit (ω * z)) ^ k = (prongUnit z) ^ k := by
      unfold prongUnit
      rw [map_mul, norm_mul, hn, one_mul, mul_div_assoc, mul_pow, ← map_pow, hω, map_one, one_mul]
    rw [prongModel_of_ne_zero k s (mul_ne_zero hω0 hz), prongModel_of_ne_zero k s hz, mul_assoc]
    simp only [prongFac, hu]
lemma prongModel_conj (k : ℕ) (s : ℝ) (z : ℂ) :
    prongModel k s (starRingEnd ℂ z) = starRingEnd ℂ (prongModel k s z) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hcz : starRingEnd ℂ z ≠ 0 := by simpa using hz
    have hfac : prongFac k s (starRingEnd ℂ z) = starRingEnd ℂ (prongFac k s z) := by
      simp only [prongFac, prongUnit, map_add, map_mul, map_pow, map_div₀, Complex.conj_ofReal,
        Complex.conj_conj, Complex.norm_conj]
    have hlog_conj :
        Complex.log (starRingEnd ℂ (prongFac k s z)) =
          starRingEnd ℂ (Complex.log (prongFac k s z)) := by
      have hw : prongFac k s z ≠ 0 := prongFac_ne_zero k s hz
      have hwc : starRingEnd ℂ (prongFac k s z) ≠ 0 := by simpa using hw
      have harg_lt : Complex.arg (prongFac k s z) < Real.pi :=
        lt_of_lt_of_le (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (prongFac_re_pos k s hz)))
          (by linarith [Real.pi_pos])
      apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
      · rw [Complex.log_im]; exact Complex.neg_pi_lt_arg _
      · rw [Complex.log_im]; exact Complex.arg_le_pi _
      · simp only [Complex.conj_im, Complex.log_im, neg_lt_neg_iff]; exact harg_lt
      · simp only [Complex.conj_im, Complex.log_im]
        linarith [Complex.neg_pi_lt_arg (prongFac k s z)]
      · rw [Complex.exp_log hwc, Complex.exp_conj, Complex.exp_log hw]
    rw [prongModel_of_ne_zero k s hcz, prongModel_of_ne_zero k s hz, map_mul, ← Complex.exp_conj,
      map_mul, hfac, hlog_conj]
    congr 3
    simp only [← Complex.ofReal_div, Complex.conj_ofReal]
lemma prongModel_smul_pos (k : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    prongModel k s ((t : ℂ) * z) = (t : ℂ) * prongModel k s z := by
  by_cases hz : z = 0
  · simp [hz]
  · have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hu : prongUnit ((t : ℂ) * z) = prongUnit z := by
      unfold prongUnit
      rw [map_mul, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht, Complex.ofReal_mul, mul_div_mul_left _ _ ht0]
    rw [prongModel_of_ne_zero k s (mul_ne_zero ht0 hz), prongModel_of_ne_zero k s hz, mul_assoc]
    simp only [prongFac, hu]
lemma contDiffAt_complex_norm {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℂ => ‖w‖) z := by
  have hpos : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    intro h
    apply hz
    have hr : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have hi : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact Complex.ext hr hi
  have heq : (fun w : ℂ => ‖w‖) = fun w : ℂ => Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
    funext w; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
  rw [heq]
  exact (((Complex.reCLM.contDiff.contDiffAt.pow 2).add
    (Complex.imCLM.contDiff.contDiffAt.pow 2)).sqrt hpos)
lemma contDiffAt_prongModel (k : ℕ) {p : ℝ × ℂ} (hz : p.2 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℂ => prongModel k q.1 q.2) p := by
  have hnorm_inv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℂ => ((‖q.2‖⁻¹ : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (((contDiffAt_complex_norm hz).comp p contDiffAt_snd).inv (norm_ne_zero_iff.mpr hz))
  have hconj : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℂ => starRingEnd ℂ q.2) p :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p contDiffAt_snd
  have hunit : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℂ => prongUnit q.2) p := by
    simpa only [prongUnit, div_eq_mul_inv, Complex.ofReal_inv] using hconj.mul hnorm_inv
  have hcosh : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℂ => (Real.cosh q.1 : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (Real.contDiff_cosh.contDiffAt.comp p contDiffAt_fst)
  have hsinh : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℂ => (Real.sinh q.1 : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (Real.contDiff_sinh.contDiffAt.comp p contDiffAt_fst)
  have hfac : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℂ => prongFac k q.1 q.2) p :=
    hcosh.add (hsinh.mul (hunit.pow k))
  have hlog_c : ContDiffAt ℝ (⊤ : ℕ∞) Complex.log (prongFac k p.1 p.2) :=
    (Complex.contDiffAt_log (prongFac_mem_slitPlane k p.1 hz) :
      ContDiffAt ℂ (⊤ : ℕ∞) Complex.log _).restrict_scalars ℝ
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℂ => Complex.log (prongFac k q.1 q.2)) p :=
    ContDiffAt.comp (g := Complex.log) p hlog_c hfac
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℂ =>
        q.2 * Complex.exp (((2 : ℝ) / (k : ℝ) : ℂ) * Complex.log (prongFac k q.1 q.2))) p :=
    contDiffAt_snd.mul (contDiffAt_const.mul hlog).cexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually_ne hz] with q hq
  exact prongModel_of_ne_zero k q.1 hq
lemma continuous_prongModel {k : ℕ} (hk : 2 ≤ k) :
    Continuous (fun p : ℝ × ℂ => prongModel k p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hz : p.2 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hM : 0 < Real.exp (|p.1| + 1) := Real.exp_pos _
    refine ⟨min 1 (ε / Real.exp (|p.1| + 1)), lt_min zero_lt_one (div_pos hε hM), ?_⟩
    intro q hq
    have hq1 : |q.1 - p.1| < 1 :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hq (min_le_left _ _))
    have hq2 : ‖q.2‖ < ε / Real.exp (|p.1| + 1) := by
      have : dist q.2 p.2 < ε / Real.exp (|p.1| + 1) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hq (min_le_right _ _))
      simpa [hz] using this
    have habs : |q.1| ≤ |p.1| + 1 := by
      have := abs_sub_abs_le_abs_sub q.1 p.1; linarith
    simp only [hz, prongModel_zero, dist_zero_right]
    calc ‖prongModel k q.1 q.2‖
        ≤ Real.exp |q.1| * ‖q.2‖ := norm_prongModel_le hk q.1 q.2
      _ ≤ Real.exp (|p.1| + 1) * ‖q.2‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr habs) (norm_nonneg _)
      _ < Real.exp (|p.1| + 1) * (ε / Real.exp (|p.1| + 1)) :=
          mul_lt_mul_of_pos_left hq2 hM
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hM)
  · exact (contDiffAt_prongModel k hz).continuousAt
/-- Infinitesimal generator `V_k(τ, w) = (2 τ / k) conj(w)^{k - 1} / ‖w‖^{k - 2}` of `prongModel`.
-/
noncomputable def prongVel (k : ℕ) (τ : ℝ) (w : ℂ) : ℂ :=
  if w = 0 then 0
  else ((2 * τ / (k : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ w) ^ (k - 1) / ((‖w‖ : ℂ) ^ (k - 2))
lemma hasDerivAt_prongModel {k : ℕ} (hk : 2 ≤ k) (τ : ℝ) (w : ℂ) :
    HasDerivAt (fun r : ℝ => prongModel k (τ * r) w) (prongVel k τ w) 0 := by
  by_cases hw : w = 0
  · simp only [hw, prongModel_zero, prongVel, ↓reduceIte]
    exact hasDerivAt_const 0 0
  · have htr : HasDerivAt (fun r : ℝ => τ * r) τ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul τ
    have hcosh : HasDerivAt (fun r : ℝ => (Real.cosh (τ * r) : ℂ)) 0 0 := by
      have h1 : HasDerivAt (fun r : ℝ => Real.cosh (τ * r)) (Real.sinh (τ * 0) * τ) 0 :=
        (Real.hasDerivAt_cosh (τ * 0)).comp 0 htr
      simp only [mul_zero, Real.sinh_zero, zero_mul] at h1
      simpa using h1.ofReal_comp
    have hsinh : HasDerivAt (fun r : ℝ => (Real.sinh (τ * r) : ℂ)) (τ : ℂ) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => Real.sinh (τ * r)) (Real.cosh (τ * 0) * τ) 0 :=
        (Real.hasDerivAt_sinh (τ * 0)).comp 0 htr
      simp only [mul_zero, Real.cosh_zero, one_mul] at h1
      simpa using h1.ofReal_comp
    set uk : ℂ := (prongUnit w) ^ k
    have hfac : HasDerivAt (fun r : ℝ => prongFac k (τ * r) w) ((τ : ℂ) * uk) 0 := by
      have h1 := hcosh.add (hsinh.mul_const uk)
      rw [zero_add] at h1; exact h1
    have hfac0 : prongFac k (τ * 0) w = 1 := by simp [prongFac]
    have hlog : HasDerivAt (fun r : ℝ => Complex.log (prongFac k (τ * r) w)) ((τ : ℂ) * uk) 0 := by
      have h1 := (Complex.hasDerivAt_log (by rw [hfac0]; exact Complex.one_mem_slitPlane)).scomp
        0 hfac
      rw [hfac0, inv_one, smul_eq_mul, mul_one] at h1; exact h1
    set c : ℂ := ((2 : ℝ) / (k : ℝ) : ℂ)
    have hexp : HasDerivAt
        (fun r : ℝ => w * Complex.exp (c * Complex.log (prongFac k (τ * r) w)))
        (w * (c * ((τ : ℂ) * uk))) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => c * Complex.log (prongFac k (τ * r) w))
          (c * ((τ : ℂ) * uk)) 0 := hlog.const_mul c
      have h0 : c * Complex.log (prongFac k (τ * 0) w) = 0 := by
        rw [hfac0, Complex.log_one, mul_zero]
      have h2 := (Complex.hasDerivAt_exp (c * Complex.log (prongFac k (τ * 0) w))).scomp 0 h1
      rw [h0, Complex.exp_zero, smul_eq_mul, mul_one] at h2
      exact h2.const_mul w
    have hval : w * (c * ((τ : ℂ) * uk)) = prongVel k τ w := by
      have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
      have hk1 : k = (k - 1) + 1 := by omega
      have hk2 : k = (k - 2) + 2 := by omega
      simp only [prongVel, hw, ↓reduceIte, uk, prongUnit, c, div_pow, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      have hwc : w * (starRingEnd ℂ w) ^ k = (‖w‖ : ℂ) ^ 2 * (starRingEnd ℂ w) ^ (k - 1) := by
        conv_lhs => rw [hk1, pow_succ', ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        exact congrArg (· * (starRingEnd ℂ w) ^ (k - 1)) (Complex.ofReal_pow ‖w‖ 2)
      have hsplit : w * ((2 / (k : ℂ)) * ((τ : ℂ) * ((starRingEnd ℂ w) ^ k / (‖w‖ : ℂ) ^ k))) =
          (2 * (τ : ℂ) / (k : ℂ)) * (w * (starRingEnd ℂ w) ^ k) / (‖w‖ : ℂ) ^ k := by ring
      have hpow_k : (‖w‖ : ℂ) ^ k = (‖w‖ : ℂ) ^ (k - 2) * (‖w‖ : ℂ) ^ 2 := by
        conv_lhs => rw [hk2, pow_add]
      rw [hsplit, hwc, hpow_k]
      have hn2 : (‖w‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hn
      calc 2 * (τ : ℂ) / (k : ℂ) * ((‖w‖ : ℂ) ^ 2 * (starRingEnd ℂ w) ^ (k - 1)) /
              ((‖w‖ : ℂ) ^ (k - 2) * (‖w‖ : ℂ) ^ 2)
          = (2 * (τ : ℂ) / (k : ℂ) * (starRingEnd ℂ w) ^ (k - 1)) * (‖w‖ : ℂ) ^ 2 /
              ((‖w‖ : ℂ) ^ (k - 2) * (‖w‖ : ℂ) ^ 2) := by ring
        _ = 2 * (τ : ℂ) / (k : ℂ) * (starRingEnd ℂ w) ^ (k - 1) / (‖w‖ : ℂ) ^ (k - 2) :=
            mul_div_mul_right _ _ hn2
    rw [hval] at hexp
    simpa only [prongModel_of_ne_zero k _ hw] using hexp
lemma contDiffAt_of_pow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℂ} {x₀ : E} {m : ℕ} (hm : 1 ≤ m)
    (hF : ContinuousAt F x₀) (hG : ContDiffAt ℝ (⊤ : ℕ∞) G x₀)
    (hF0 : F x₀ ≠ 0) (heq : ∀ᶠ x in 𝓝 x₀, (F x) ^ m = G x) :
    ContDiffAt ℝ (⊤ : ℕ∞) F x₀ := by
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  set w₀ := F x₀
  have hw₀m : w₀ ^ m ≠ 0 := pow_ne_zero m hF0
  have hG0 : G x₀ = w₀ ^ m := (heq.self_of_nhds).symm
  let u : E → ℂ := fun x => F x / w₀
  have hu : ContinuousAt u x₀ := hF.div_const w₀
  have hu0 : u x₀ = 1 := div_self hF0
  have harg : ContinuousAt Complex.arg (1 : ℂ) :=
    Complex.continuousAt_arg Complex.one_mem_slitPlane
  have harg_ev : ∀ᶠ x in 𝓝 x₀, |Complex.arg (u x)| < Real.pi / (2 * (m : ℝ)) := by
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), |Complex.arg z| < Real.pi / (2 * (m : ℝ)) := by
      have hpos : 0 < Real.pi / (2 * (m : ℝ)) := div_pos Real.pi_pos (by positivity)
      have hmem : Ioo (-(Real.pi / (2 * (m : ℝ)))) (Real.pi / (2 * (m : ℝ))) ∈
          𝓝 (Complex.arg (1 : ℂ)) := by
        rw [Complex.arg_one]; exact Ioo_mem_nhds (neg_lt_zero.mpr hpos) hpos
      exact (harg.eventually hmem).mono fun _ hz => abs_lt.mpr hz
    exact hu.eventually (hu0 ▸ h1)
  have hune : ∀ᶠ x in 𝓝 x₀, u x ≠ 0 := hu.eventually_ne (by rw [hu0]; exact one_ne_zero)
  have hform : ∀ᶠ x in 𝓝 x₀,
      F x = w₀ * Complex.exp ((1 / (m : ℂ)) * Complex.log (G x / w₀ ^ m)) := by
    filter_upwards [heq, harg_ev, hune] with x hx hax hux
    have hpow : (u x) ^ m = G x / w₀ ^ m := by simp [u, div_pow, hx]
    have hbound : |(m : ℝ) * Complex.arg (u x)| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hmpos]
      have := mul_lt_mul_of_pos_left hax hmpos
      have hrhs : (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 := by
        field_simp [ne_of_gt hmpos]
      rwa [hrhs] at this
    have hmlog : (m : ℂ) * Complex.log (u x) = Complex.log (G x / w₀ ^ m) := by
      apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
      · have : ((m : ℂ) * Complex.log (u x)).im = (m : ℝ) * Complex.arg (u x) := by
          rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, Complex.log_im]
        rw [this]; linarith [(abs_lt.mp hbound).1, Real.pi_pos]
      · have : ((m : ℂ) * Complex.log (u x)).im = (m : ℝ) * Complex.arg (u x) := by
          rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, Complex.log_im]
        rw [this]; linarith [(abs_lt.mp hbound).2, Real.pi_pos]
      · rw [Complex.log_im]; exact Complex.neg_pi_lt_arg _
      · rw [Complex.log_im]; exact Complex.arg_le_pi _
      · rw [Complex.exp_nat_mul, Complex.exp_log hux, hpow,
          Complex.exp_log (hpow ▸ pow_ne_zero m hux)]
    rw [← hmlog, ← mul_assoc, one_div_mul_cancel hmne, one_mul, Complex.exp_log hux]
    exact (mul_div_cancel₀ (F x) hF0).symm
  have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => G x / w₀ ^ m) x₀ := hG.div_const (w₀ ^ m)
  have hslit : G x₀ / w₀ ^ m ∈ Complex.slitPlane := by
    rw [hG0, div_self hw₀m]; exact Complex.one_mem_slitPlane
  have hlog_c : ContDiffAt ℝ (⊤ : ℕ∞) Complex.log (G x₀ / w₀ ^ m) :=
    (Complex.contDiffAt_log hslit : ContDiffAt ℂ (⊤ : ℕ∞) Complex.log _).restrict_scalars ℝ
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => Complex.log (G x / w₀ ^ m)) x₀ :=
    ContDiffAt.comp (g := Complex.log) x₀ hlog_c hdiv
  have hrhs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x => w₀ * Complex.exp ((1 / (m : ℂ)) * Complex.log (G x / w₀ ^ m))) x₀ :=
    contDiffAt_const.mul (contDiffAt_const.mul hlog).cexp
  exact hrhs.congr_of_eventuallyEq hform
/-! ### Section 2: Iterates of `f`, smooth atlas on `MappingTorus f`, and suspension field -/
section Atlas
variable {S : Type} [TopologicalSpace S] {f : S ≃ₜ S}
abbrev fIter (f : S ≃ₜ S) (n : ℤ) : S → S :=
  ⇑((f.toEquiv : Equiv.Perm S) ^ n)
lemma continuous_fIter (f : S ≃ₜ S) (n : ℤ) : Continuous (fIter f n) := by
  induction n using Int.induction_on with
  | zero => exact continuous_id
  | succ m ih =>
    have : fIter f ((m : ℤ) + 1) = f ∘ fIter f m := by
      funext x; rw [add_comm]; simp [fIter, zpow_add]
    rw [this]; exact f.continuous.comp ih
  | pred m ih =>
    have : fIter f (-(m : ℤ) - 1) = f.symm ∘ fIter f (-(m : ℤ)) := by
      funext x; rw [sub_eq_add_neg, add_comm]; simp [fIter, zpow_add]
    rw [this]; exact f.symm.continuous.comp ih
lemma fIter_add (f : S ≃ₜ S) (m n : ℤ) (x : S) :
    fIter f (m + n) x = fIter f m (fIter f n x) := by
  simp [fIter, zpow_add]
lemma sing_fIter (hf : IsPseudoAnosov f) (n : ℤ) (x : S) :
    fIter f n x ∈ hf.sing ↔ x ∈ hf.sing := by
  induction n using Int.induction_on with
  | zero => simp [fIter]
  | succ m ih =>
    rw [add_comm, fIter_add]
    exact (hf.sing_inv _).symm.trans ih
  | pred m ih =>
    have h1 : fIter f (-(m : ℤ) - 1) x ∈ hf.sing ↔ f (fIter f (-(m : ℤ) - 1) x) ∈ hf.sing :=
      hf.sing_inv _
    have h2 : f (fIter f (-(m : ℤ) - 1) x) = fIter f (-(m : ℤ)) x := by
      change fIter f 1 (fIter f (-(m : ℤ) - 1) x) = fIter f (-(m : ℤ)) x
      rw [← fIter_add]; ring_nf
    rw [h1, h2]; exact ih
lemma prongs_fIter (hf : IsPseudoAnosov f) (n : ℤ) {q : S} (hq : q ∈ hf.sing) :
    hf.prongs (fIter f n q) = hf.prongs q := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm, fIter_add]
    exact (hf.prongs_map _ ((sing_fIter hf m q).mpr hq)).trans ih
  | pred m ih =>
    have hqm : fIter f (-(m : ℤ) - 1) q ∈ hf.sing := (sing_fIter hf _ q).mpr hq
    have h1 := hf.prongs_map _ hqm
    have h2 : f (fIter f (-(m : ℤ) - 1) q) = fIter f (-(m : ℤ)) q := by
      change fIter f 1 (fIter f (-(m : ℤ) - 1) q) = fIter f (-(m : ℤ)) q
      rw [← fIter_add]; ring_nf
    rw [h2] at h1
    exact h1.symm.trans ih
lemma f_step_sing (hf : IsPseudoAnosov f) {q : S} (hq : q ∈ hf.sing) :
    ∃ L : ℂ ≃L[ℝ] ℂ,
      (∀ (s : ℝ) (z : ℂ), prongModel (hf.prongs q) s (L z) = L (prongModel (hf.prongs q) s z)) ∧
      ∀ᶠ y in 𝓝 q,
        hf.singChart (f q) (f y) =
          L (prongModel (hf.prongs q) (Real.log hf.lam) (hf.singChart q y)) := by
  obtain ⟨j, _, hcase⟩ := hf.sing_map q hq
  set k := hf.prongs q
  have hk : 3 ≤ k := hf.prongs_ge q hq
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))
  have hω_pow : ω ^ k = 1 := by
    have hkne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ω, ← Complex.exp_nat_mul]
    have : (k : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hkne]
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  have hω_norm : ‖ω‖ = 1 := by
    have : ω = Complex.exp (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
      simp only [ω]; congr 1; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hω_ne : ω ≠ 0 := fun h => by simp [h] at hω_norm
  let Lrot : ℂ ≃L[ℝ] ℂ :=
    { toFun := fun z => ω * z
      invFun := fun z => ω⁻¹ * z
      map_add' := fun a b => mul_add ω a b
      map_smul' := fun r a => by simp [Complex.real_smul, mul_left_comm]
      left_inv := fun z => inv_mul_cancel_left₀ hω_ne z
      right_inv := fun z => mul_inv_cancel_left₀ hω_ne z
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hLrot : ∀ z : ℂ, Lrot z = ω * z := fun _ => rfl
  rcases hcase with h1 | h2
  · refine ⟨Lrot, fun s z => ?_, h1⟩
    simp only [hLrot]; exact prongModel_mul_root hω_pow hω_norm s z
  · refine ⟨Complex.conjCLE.toContinuousLinearEquiv.trans Lrot, fun s z => ?_, ?_⟩
    · change prongModel k s (ω * starRingEnd ℂ z) = ω * starRingEnd ℂ (prongModel k s z)
      rw [prongModel_mul_root hω_pow hω_norm, prongModel_conj]
    · filter_upwards [h2] with y hy
      change hf.singChart (f q) (f y) =
        ω * starRingEnd ℂ (prongModel k (Real.log hf.lam) (hf.singChart q y))
      rw [← prongModel_conj]; exact hy
lemma fIter_sing (hf : IsPseudoAnosov f) (n : ℤ) {q : S} (hq : q ∈ hf.sing) :
    ∃ L : ℂ ≃L[ℝ] ℂ,
      (∀ (s : ℝ) (z : ℂ), prongModel (hf.prongs q) s (L z) = L (prongModel (hf.prongs q) s z)) ∧
      ∀ᶠ y in 𝓝 q,
        hf.singChart (fIter f n q) (fIter f n y) =
          L (prongModel (hf.prongs q) ((n : ℝ) * Real.log hf.lam) (hf.singChart q y)) := by
  set k := hf.prongs q
  have hk1 : 1 ≤ k := le_trans (by norm_num) (hf.prongs_ge q hq)
  induction n using Int.induction_on with
  | zero =>
    refine ⟨ContinuousLinearEquiv.refl ℝ ℂ, fun _ _ => rfl, ?_⟩
    filter_upwards with y; simp [fIter]
  | succ m ih =>
    obtain ⟨Lm, hLm_comm, hLm_ev⟩ := ih
    set qm := fIter f m q
    have hqm : qm ∈ hf.sing := (sing_fIter hf m q).mpr hq
    have hk_qm : hf.prongs qm = k := prongs_fIter hf m hq
    obtain ⟨L1, hL1_comm, hL1_ev⟩ := f_step_sing hf hqm
    rw [hk_qm] at hL1_comm hL1_ev
    refine ⟨Lm.trans L1, fun s z => ?_, ?_⟩
    · simp only [ContinuousLinearEquiv.trans_apply]; rw [hL1_comm, hLm_comm]
    · have hcont : ContinuousAt (fIter f m) q := (continuous_fIter f m).continuousAt
      filter_upwards [hLm_ev, hcont.eventually hL1_ev] with y hy1 hy2
      have hstep : fIter f ((m : ℤ) + 1) = f ∘ fIter f m := by
        funext u; rw [add_comm, fIter_add]; rfl
      simp only [hstep, Function.comp_apply, ContinuousLinearEquiv.trans_apply]
      rw [hy2, hy1, hLm_comm, prongModel_add hk1]
      have hu : Real.log hf.lam + ((m : ℤ) : ℝ) * Real.log hf.lam =
          (((m : ℤ) + 1 : ℤ) : ℝ) * Real.log hf.lam := by push_cast; ring
      rw [hu]
  | pred m ih =>
    obtain ⟨Lm, hLm_comm, hLm_ev⟩ := ih
    set q' := fIter f (-(m : ℤ) - 1) q
    have hq' : q' ∈ hf.sing := (sing_fIter hf _ q).mpr hq
    have hfq' : f q' = fIter f (-(m : ℤ)) q := by
      change fIter f 1 (fIter f (-(m : ℤ) - 1) q) = fIter f (-(m : ℤ)) q
      rw [← fIter_add]; ring_nf
    have hk' : hf.prongs q' = k := prongs_fIter hf _ hq
    obtain ⟨L1, hL1_comm, hL1_ev⟩ := f_step_sing hf hq'
    rw [hk'] at hL1_comm hL1_ev
    rw [hfq'] at hL1_ev
    have hL1_symm : ∀ (s : ℝ) (z : ℂ), prongModel k s (L1.symm z) = L1.symm (prongModel k s z) := by
      intro s z; apply L1.injective; rw [← hL1_comm, L1.apply_symm_apply, L1.apply_symm_apply]
    refine ⟨Lm.trans L1.symm, fun s z => ?_, ?_⟩
    · simp only [ContinuousLinearEquiv.trans_apply]; rw [hL1_symm, hLm_comm]
    · have hcont : ContinuousAt (fIter f (-(m : ℤ) - 1)) q :=
        (continuous_fIter f (-(m : ℤ) - 1)).continuousAt
      have heq_y : ∀ y : S, f (fIter f (-(m : ℤ) - 1) y) = fIter f (-(m : ℤ)) y := fun y => by
        change fIter f 1 (fIter f (-(m : ℤ) - 1) y) = fIter f (-(m : ℤ)) y
        rw [← fIter_add]; ring_nf
      filter_upwards [hLm_ev, hcont.eventually hL1_ev] with y hy1 hy2
      rw [heq_y y] at hy2
      simp only [Int.cast_neg, Int.cast_natCast] at hy1
      have h3 :
          L1.symm (Lm (prongModel k (-(m : ℝ) * Real.log hf.lam) (hf.singChart q y))) =
            prongModel k (Real.log hf.lam) (hf.singChart q' (fIter f (-(m : ℤ) - 1) y)) := by
        apply L1.injective; rw [L1.apply_symm_apply, ← hy1, hy2]
      have h4 := congrArg (prongModel k (-Real.log hf.lam)) h3
      rw [prongModel_add hk1, neg_add_cancel, prongModel_zero_time, hL1_symm, hLm_comm,
        prongModel_add hk1] at h4
      simp only [ContinuousLinearEquiv.trans_apply]
      rw [← h4]
      have hu : -Real.log hf.lam + -(m : ℝ) * Real.log hf.lam =
          ((-(m : ℤ) - 1 : ℤ) : ℝ) * Real.log hf.lam := by push_cast; ring
      rw [hu]
lemma fIter_reg (hf : IsPseudoAnosov f) (n : ℤ) {x : S} (hx : x ∉ hf.sing)
    {φ₁ φ₂ : OpenPartialHomeomorph S (Fin 2 → ℝ)} (hφ₁ : φ₁ ∈ hf.regCharts) (hx₁ : x ∈ φ₁.source)
    (hφ₂ : φ₂ ∈ hf.regCharts) (hx₂ : fIter f n x ∈ φ₂.source) :
    ∃ ε₀ ε₁ a₀ a₁ : ℝ, (ε₀ = 1 ∨ ε₀ = -1) ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧
      ∀ᶠ y in 𝓝 x,
        φ₂ (fIter f n y) =
          vec2 (ε₀ * hf.lam ^ n * φ₁ y 0 + a₀) (ε₁ * hf.lam ^ (-n) * φ₁ y 1 + a₁) := by
  have hlam : hf.lam ≠ 0 := ne_of_gt (lt_trans zero_lt_one hf.one_lt_lam)
  have hsign_mul : ∀ {d e : ℝ}, (d = 1 ∨ d = -1) → (e = 1 ∨ e = -1) → (d * e = 1 ∨ d * e = -1) := by
    rintro d e (rfl | rfl) (rfl | rfl) <;> simp
  induction n using Int.induction_on generalizing φ₂ with
  | zero =>
    obtain ⟨ε₀, ε₁, c₀, c₁, hε₀, hε₁, hev⟩ := hf.reg_trans φ₁ hφ₁ φ₂ hφ₂ x ⟨hx₁, hx₂⟩
    exact ⟨ε₀, ε₁, c₀, c₁, hε₀, hε₁, by simpa [fIter] using hev⟩
  | succ m ih =>
    have hxm : fIter f m x ∉ hf.sing := fun h => hx ((sing_fIter hf m x).mp h)
    obtain ⟨φm, hφm, hxm_mem⟩ := hf.reg_cover _ hxm
    obtain ⟨d₀, d₁, b₀, b₁, hd₀, hd₁, hev1⟩ := ih hφm hxm_mem
    have hfxm : f (fIter f m x) ∈ φ₂.source := by
      have : f (fIter f m x) = fIter f ((m : ℤ) + 1) x := by rw [add_comm, fIter_add]; rfl
      rwa [this]
    obtain ⟨e₀, e₁, c₀, c₁, he₀, he₁, hev2⟩ :=
      hf.reg_map _ hxm φm hφm hxm_mem φ₂ hφ₂ hfxm
    refine ⟨e₀ * d₀, e₁ * d₁, e₀ * hf.lam * b₀ + c₀, e₁ * hf.lam⁻¹ * b₁ + c₁,
      hsign_mul he₀ hd₀, hsign_mul he₁ hd₁, ?_⟩
    filter_upwards [hev1, (continuous_fIter f m).continuousAt.eventually hev2] with y hy1 hy2
    have hstep : fIter f ((m : ℤ) + 1) y = f (fIter f m y) := by rw [add_comm, fIter_add]; rfl
    rw [hstep, hy2, hy1]
    funext i; fin_cases i <;> simp [zpow_add₀ hlam] <;> ring
  | pred m ih =>
    set xm' := fIter f (-(m : ℤ) - 1) x
    have hxm' : xm' ∉ hf.sing := fun h => hx ((sing_fIter hf _ x).mp h)
    have hfxm' : f xm' = fIter f (-(m : ℤ)) x := by
      change fIter f 1 (fIter f (-(m : ℤ) - 1) x) = fIter f (-(m : ℤ)) x
      rw [← fIter_add]; ring_nf
    have hxm : fIter f (-(m : ℤ)) x ∉ hf.sing := fun h => hx ((sing_fIter hf _ x).mp h)
    obtain ⟨φm, hφm, hxm_mem⟩ := hf.reg_cover _ hxm
    obtain ⟨d₀, d₁, b₀, b₁, hd₀, hd₁, hev1⟩ := ih hφm hxm_mem
    obtain ⟨e₀, e₁, c₀, c₁, he₀, he₁, hev2⟩ :=
      hf.reg_map _ hxm' φ₂ hφ₂ hx₂ φm hφm (hfxm' ▸ hxm_mem)
    have he₀_sq : e₀ * e₀ = 1 := by rcases he₀ with rfl | rfl <;> norm_num
    have he₁_sq : e₁ * e₁ = 1 := by rcases he₁ with rfl | rfl <;> norm_num
    refine ⟨e₀ * d₀, e₁ * d₁, e₀ * hf.lam⁻¹ * (b₀ - c₀), e₁ * hf.lam * (b₁ - c₁),
      hsign_mul he₀ hd₀, hsign_mul he₁ hd₁, ?_⟩
    filter_upwards [hev1,
      (continuous_fIter f (-(m : ℤ) - 1)).continuousAt.eventually hev2] with y hy1 hy2
    have hstep : f (fIter f (-(m : ℤ) - 1) y) = fIter f (-(m : ℤ)) y := by
      change fIter f 1 (fIter f (-(m : ℤ) - 1) y) = fIter f (-(m : ℤ)) y
      rw [← fIter_add]; ring_nf
    rw [hstep, hy1] at hy2
    have h0 := congrFun hy2 0
    have h1 := congrFun hy2 1
    simp only [vec2_zero, vec2_one] at h0 h1
    funext i; fin_cases i
    · change φ₂ (fIter f (-(m : ℤ) - 1) y) 0 =
        e₀ * d₀ * hf.lam ^ (-(m : ℤ) - 1) * φ₁ y 0 + e₀ * hf.lam⁻¹ * (b₀ - c₀)
      simp only [sub_eq_add_neg, zpow_add₀ hlam, zpow_neg_one]
      have hcancel : e₀ * hf.lam⁻¹ * (e₀ * hf.lam * φ₂ (fIter f (-(m : ℤ) + -1) y) 0) =
          φ₂ (fIter f (-(m : ℤ) + -1) y) 0 := by
        calc e₀ * hf.lam⁻¹ * (e₀ * hf.lam * φ₂ (fIter f (-(m : ℤ) + -1) y) 0)
            = (e₀ * e₀) * (hf.lam⁻¹ * hf.lam) * φ₂ (fIter f (-(m : ℤ) + -1) y) 0 := by ring
          _ = φ₂ (fIter f (-(m : ℤ) + -1) y) 0 := by rw [he₀_sq, inv_mul_cancel₀ hlam]; ring
      rw [← hcancel]; simp only [sub_eq_add_neg] at h0
      linear_combination -(e₀ * hf.lam⁻¹) * h0
    · change φ₂ (fIter f (-(m : ℤ) - 1) y) 1 =
        e₁ * d₁ * hf.lam ^ (-(-(m : ℤ) - 1)) * φ₁ y 1 + e₁ * hf.lam * (b₁ - c₁)
      have hexp_eq : -(-(m : ℤ) - 1) = (m : ℤ) + 1 := by ring
      rw [hexp_eq, zpow_add₀ hlam, zpow_one]
      simp only [sub_eq_add_neg]
      have hcancel : e₁ * hf.lam * (e₁ * hf.lam⁻¹ * φ₂ (fIter f (-(m : ℤ) + -1) y) 1) =
          φ₂ (fIter f (-(m : ℤ) + -1) y) 1 := by
        calc e₁ * hf.lam * (e₁ * hf.lam⁻¹ * φ₂ (fIter f (-(m : ℤ) + -1) y) 1)
            = (e₁ * e₁) * (hf.lam * hf.lam⁻¹) * φ₂ (fIter f (-(m : ℤ) + -1) y) 1 := by ring
          _ = φ₂ (fIter f (-(m : ℤ) + -1) y) 1 := by rw [he₁_sq, mul_inv_cancel₀ hlam]; ring
      rw [← hcancel]; simp only [sub_eq_add_neg, neg_neg] at h1
      linear_combination -(e₁ * hf.lam) * h1
/-- Quotient projection `S × ℝ → MappingTorus f`. -/
def mkMT (f : S ≃ₜ S) : S × ℝ → MappingTorus f :=
  Quotient.mk (mappingTorusSetoid f)
lemma continuous_mkMT (f : S ≃ₜ S) : Continuous (mkMT f) :=
  continuous_quot_mk
def deckHomeo (f : S ≃ₜ S) (n : ℤ) : S × ℝ ≃ₜ S × ℝ where
  toFun p := (fIter f n p.1, p.2 - (n : ℝ))
  invFun p := (fIter f (-n) p.1, p.2 + (n : ℝ))
  left_inv p := by
    ext
    · dsimp; rw [← fIter_add, neg_add_cancel]; rfl
    · dsimp; ring
  right_inv p := by
    ext
    · dsimp; rw [← fIter_add, add_neg_cancel]; rfl
    · dsimp; ring
  continuous_toFun :=
    ((continuous_fIter f n).comp continuous_fst).prodMk (continuous_snd.sub continuous_const)
  continuous_invFun :=
    ((continuous_fIter f (-n)).comp continuous_fst).prodMk (continuous_snd.add continuous_const)
lemma isOpenMap_mkMT (f : S ≃ₜ S) : IsOpenMap (mkMT f) := by
  intro W hW
  rw [isOpen_coinduced]
  have hpre : mkMT f ⁻¹' (mkMT f '' W) = ⋃ n : ℤ, (deckHomeo f n) '' W := by
    ext q; simp only [mem_preimage, mem_image, mem_iUnion, mkMT, Quotient.eq]
    constructor
    · rintro ⟨p, hp, n, h1, h2⟩
      exact ⟨n, p, hp, Prod.ext h1.symm h2.symm⟩
    · rintro ⟨n, p, hp, hqp⟩
      refine ⟨p, hp, n, ?_, ?_⟩
      · exact (congrArg Prod.fst hqp).symm
      · exact (congrArg Prod.snd hqp).symm
  change IsOpen (mkMT f ⁻¹' (mkMT f '' W))
  rw [hpre]
  exact isOpen_iUnion fun n => (deckHomeo f n).isOpenMap W hW
def timeSlice (s₀ : ℝ) : Set ℝ :=
  Ioo (s₀ - 1 / 4) (s₀ + 1 / 4)
lemma mem_timeSlice_self (s₀ : ℝ) : s₀ ∈ timeSlice s₀ := by
  simp only [timeSlice, mem_Ioo]; constructor <;> linarith
lemma isOpen_timeSlice (s₀ : ℝ) : IsOpen (timeSlice s₀) :=
  isOpen_Ioo
lemma injOn_mkMT_slice (f : S ≃ₜ S) (s₀ : ℝ) :
    InjOn (mkMT f) (univ ×ˢ timeSlice s₀) := by
  rintro ⟨x₁, t₁⟩ ⟨_, ht₁⟩ ⟨x₂, t₂⟩ ⟨_, ht₂⟩ heq
  obtain ⟨n, h1, h2⟩ := Quotient.exact heq
  dsimp at h1 h2
  simp only [timeSlice, mem_Ioo] at ht₁ ht₂
  have hn1 : (-1 : ℝ) < (n : ℝ) := by linarith
  have hn2 : (n : ℝ) < (1 : ℝ) := by linarith
  have hn1' : (-1 : ℤ) < n := by exact_mod_cast hn1
  have hn2' : n < (1 : ℤ) := by exact_mod_cast hn2
  have hn0 : n = 0 := by omega
  subst hn0
  simp only [zpow_zero, Equiv.Perm.coe_one, id_eq, Int.cast_zero, sub_zero] at h1 h2
  exact Prod.ext h1.symm h2.symm
/-- Generic lift of an `OpenPartialHomeomorph` on `S × timeSlice s₀` to `MappingTorus f`. -/
noncomputable def chartFromSlice (f : S ≃ₜ S) (s₀ : ℝ) (tgt : Set (Fin 3 → ℝ))
    (htgt : IsOpen tgt) (inv : (Fin 3 → ℝ) → S × ℝ) (fwd : S × ℝ → Fin 3 → ℝ)
    (W : Set (S × ℝ)) (hW_open : IsOpen W) (hW_sub : W ⊆ univ ×ˢ timeSlice s₀)
    (hinv_mem : ∀ v ∈ tgt, inv v ∈ W) (hfwd_mem : ∀ p ∈ W, fwd p ∈ tgt)
    (hleft : ∀ p ∈ W, inv (fwd p) = p) (hright : ∀ v ∈ tgt, fwd (inv v) = v)
    (hcont_inv : ContinuousOn inv tgt) (hcont_fwd : ContinuousOn fwd W) :
    OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ) where
  toFun m :=
    letI := Classical.propDecidable
    if h : ∃ p ∈ W, mkMT f p = m then fwd (Classical.choose h) else 0
  invFun v := mkMT f (inv v)
  source := mkMT f '' W
  target := tgt
  map_source' := by
    rintro m ⟨p, hp, rfl⟩
    have hex : ∃ q ∈ W, mkMT f q = mkMT f p := ⟨p, hp, rfl⟩
    rw [dif_pos hex]
    exact hfwd_mem _ (Classical.choose_spec hex).1
  map_target' v hv := ⟨inv v, hinv_mem v hv, rfl⟩
  left_inv' := by
    rintro m ⟨p, hp, rfl⟩
    have hex : ∃ q ∈ W, mkMT f q = mkMT f p := ⟨p, hp, rfl⟩
    rw [dif_pos hex]
    obtain ⟨hqW, hqeq⟩ := Classical.choose_spec hex
    rw [hleft _ hqW, hqeq]
  right_inv' v hv := by
    have hp : inv v ∈ W := hinv_mem v hv
    have hex : ∃ q ∈ W, mkMT f q = mkMT f (inv v) := ⟨inv v, hp, rfl⟩
    rw [dif_pos hex]
    obtain ⟨hqW, hqeq⟩ := Classical.choose_spec hex
    have heq : Classical.choose hex = inv v :=
      injOn_mkMT_slice f s₀ (hW_sub hqW) (hW_sub hp) hqeq
    rw [heq, hright v hv]
  open_source := isOpenMap_mkMT f W hW_open
  open_target := htgt
  continuousOn_toFun := by
    have hfun : ∀ p ∈ W,
        (letI := Classical.propDecidable
         if h : ∃ q ∈ W, mkMT f q = mkMT f p then fwd (Classical.choose h) else 0) = fwd p := by
      intro p hp
      have hex : ∃ q ∈ W, mkMT f q = mkMT f p := ⟨p, hp, rfl⟩
      rw [dif_pos hex]
      obtain ⟨hqW, hqeq⟩ := Classical.choose_spec hex
      rw [injOn_mkMT_slice f s₀ (hW_sub hqW) (hW_sub hp) hqeq]
    rintro _ ⟨p, hp, rfl⟩
    rw [ContinuousWithinAt]
    intro U hU
    rw [hfun p hp] at hU
    obtain ⟨O, hO_open, hpO, hOU⟩ := mem_nhdsWithin.mp (hcont_fwd p hp hU)
    have hWO : IsOpen (W ∩ O) := hW_open.inter hO_open
    have himg_open : IsOpen (mkMT f '' (W ∩ O)) := isOpenMap_mkMT f _ hWO
    have hmem : mkMT f p ∈ mkMT f '' (W ∩ O) := ⟨p, ⟨hp, hpO⟩, rfl⟩
    refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (himg_open.mem_nhds hmem) ?_)
    rintro _ ⟨q, ⟨hqW, hqO⟩, rfl⟩
    change (letI := Classical.propDecidable
      if h : ∃ r ∈ W, mkMT f r = mkMT f q then fwd (Classical.choose h) else 0) ∈ U
    rw [hfun q hqW]
    exact hOU ⟨hqO, hqW⟩
  continuousOn_invFun := (continuous_mkMT f).comp_continuousOn hcont_inv
lemma chartFromSlice_apply (f : S ≃ₜ S) (s₀ : ℝ) (tgt : Set (Fin 3 → ℝ))
    (htgt : IsOpen tgt) (inv : (Fin 3 → ℝ) → S × ℝ) (fwd : S × ℝ → Fin 3 → ℝ)
    (W : Set (S × ℝ)) (hW_open : IsOpen W) (hW_sub : W ⊆ univ ×ˢ timeSlice s₀)
    (hinv_mem : ∀ v ∈ tgt, inv v ∈ W) (hfwd_mem : ∀ p ∈ W, fwd p ∈ tgt)
    (hleft : ∀ p ∈ W, inv (fwd p) = p) (hright : ∀ v ∈ tgt, fwd (inv v) = v)
    (hcont_inv : ContinuousOn inv tgt) (hcont_fwd : ContinuousOn fwd W)
    {p : S × ℝ} (hp : p ∈ W) :
    chartFromSlice f s₀ tgt htgt inv fwd W hW_open hW_sub hinv_mem hfwd_mem hleft hright
      hcont_inv hcont_fwd (mkMT f p) = fwd p := by
  change (letI := Classical.propDecidable
    if h : ∃ q ∈ W, mkMT f q = mkMT f p then fwd (Classical.choose h) else 0) = fwd p
  have hex : ∃ q ∈ W, mkMT f q = mkMT f p := ⟨p, hp, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hqW, hqeq⟩ := Classical.choose_spec hex
  rw [injOn_mkMT_slice f s₀ (hW_sub hqW) (hW_sub hp) hqeq]
/-- Regular product chart on `MappingTorus f` from `φ ∈ hf.regCharts` and `s₀ ∈ ℝ`. -/
noncomputable def regChart (f : S ≃ₜ S) (φ : OpenPartialHomeomorph S (Fin 2 → ℝ)) (s₀ : ℝ) :
    OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ) :=
  chartFromSlice f s₀
    {v : Fin 3 → ℝ | vec2 (v 0) (v 1) ∈ φ.target ∧ v 2 ∈ timeSlice s₀}
    (IsOpen.inter
      (φ.open_target.preimage (continuous_vec2 (continuous_apply 0) (continuous_apply 1)))
      ((isOpen_timeSlice s₀).preimage (show Continuous fun v : Fin 3 → ℝ => v 2 from
        continuous_apply 2)))
    (fun v => (φ.symm (vec2 (v 0) (v 1)), v 2))
    (fun p => vec3 (φ p.1 0) (φ p.1 1) p.2)
    (φ.source ×ˢ timeSlice s₀)
    (φ.open_source.prod (isOpen_timeSlice s₀))
    (fun _ hp => ⟨trivial, hp.2⟩)
    (fun _ hv => ⟨φ.map_target hv.1, hv.2⟩)
    (fun _ hp => ⟨by simpa only [vec3_zero, vec3_one, vec2_eta] using φ.map_source hp.1, hp.2⟩)
    (fun p hp => Prod.ext (by simp [vec2_eta, φ.left_inv hp.1]) rfl)
    (fun v hv => by
      have h := φ.right_inv hv.1
      rw [← vec3_eta v]; simp [congrFun h 0, congrFun h 1])
    ((φ.continuousOn_symm.comp
        (continuous_vec2 (continuous_apply 0) (continuous_apply 1)).continuousOn
        (fun _ hv => hv.1)).prodMk (continuous_apply 2).continuousOn)
    (by
      have hφ : ContinuousOn (fun p : S × ℝ => φ p.1) (φ.source ×ˢ timeSlice s₀) :=
        φ.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact (continuous_apply 0).comp_continuousOn hφ
      · exact (continuous_apply 1).comp_continuousOn hφ
      · exact continuous_snd.continuousOn)
lemma regChart_apply (f : S ≃ₜ S) (φ : OpenPartialHomeomorph S (Fin 2 → ℝ)) (s₀ : ℝ)
    {x : S} {t : ℝ} (hx : x ∈ φ.source) (ht : t ∈ timeSlice s₀) :
    regChart f φ s₀ (mkMT f (x, t)) = vec3 (φ x 0) (φ x 1) t :=
  chartFromSlice_apply f s₀ _ _ _ _ _ _ _ _ _ _ _ _ _ (by exact ⟨hx, ht⟩)
/-- Radius of the singular flow-unwound chart at `(q, s₀)`. -/
noncomputable def singDelta (hf : IsPseudoAnosov f) (q : S) (s₀ : ℝ) : ℝ :=
  hf.singRad q / (2 * Real.exp (|Real.log hf.lam| * (|s₀| + 1)))
lemma singDelta_pos (hf : IsPseudoAnosov f) {q : S} (hq : q ∈ hf.sing) (s₀ : ℝ) :
    0 < singDelta hf q s₀ :=
  div_pos (hf.sing_target q hq).1 (mul_pos zero_lt_two (Real.exp_pos _))
lemma singDelta_flow_lt (hf : IsPseudoAnosov f) {q : S} (hq : q ∈ hf.sing) (s₀ : ℝ)
    {w : ℂ} (hw : ‖w‖ < singDelta hf q s₀) {t : ℝ} (ht : t ∈ timeSlice s₀) :
    ‖prongModel (hf.prongs q) (-Real.log hf.lam * t) w‖ < hf.singRad q := by
  have hk2 : 2 ≤ hf.prongs q := le_trans (by norm_num) (hf.prongs_ge q hq)
  have ht_abs : |t| ≤ |s₀| + 1 := by
    simp only [timeSlice, mem_Ioo] at ht
    rw [abs_le]; constructor <;> linarith [neg_abs_le s₀, le_abs_self s₀]
  have hs_abs : |-Real.log hf.lam * t| ≤ |Real.log hf.lam| * (|s₀| + 1) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
  set E := Real.exp (|Real.log hf.lam| * (|s₀| + 1))
  have hE : 0 < E := Real.exp_pos _
  have hr : 0 < hf.singRad q := (hf.sing_target q hq).1
  calc ‖prongModel (hf.prongs q) (-Real.log hf.lam * t) w‖
      ≤ Real.exp |-Real.log hf.lam * t| * ‖w‖ := norm_prongModel_le hk2 _ w
    _ ≤ E * ‖w‖ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs_abs) (norm_nonneg w)
    _ < E * (hf.singRad q / (2 * E)) := mul_lt_mul_of_pos_left hw hE
    _ = hf.singRad q / 2 := by field_simp [ne_of_gt hE]
    _ < hf.singRad q := half_lt_self hr
/-- Singular flow-unwound chart on `MappingTorus f` near `(q, s₀)` for `q ∈ hf.sing`. -/
noncomputable def singFlowChart (hf : IsPseudoAnosov f) (q : S) (hq : q ∈ hf.sing) (s₀ : ℝ) :
    OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ) :=
  let ψ := hf.singChart q
  let k := hf.prongs q
  let τ := Real.log hf.lam
  let δ := singDelta hf q s₀
  have hk1 : 1 ≤ k := le_trans (by norm_num) (hf.prongs_ge q hq)
  have hk2 : 2 ≤ k := le_trans (by norm_num) (hf.prongs_ge q hq)
  let W : Set (S × ℝ) :=
    {p : S × ℝ | p.1 ∈ ψ.source ∧ p.2 ∈ timeSlice s₀ ∧ ‖prongModel k (τ * p.2) (ψ p.1)‖ < δ}
  have hW_open : IsOpen W := by
    have h1 : IsOpen (ψ.source ×ˢ timeSlice s₀) := ψ.open_source.prod (isOpen_timeSlice s₀)
    have hc : ContinuousOn (fun p : S × ℝ => ‖prongModel k (τ * p.2) (ψ p.1)‖)
        (ψ.source ×ˢ timeSlice s₀) :=
      continuous_norm.comp_continuousOn
        ((continuous_prongModel hk2).comp_continuousOn
          ((continuous_const.mul continuous_snd).continuousOn.prodMk
            (ψ.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1))))
    have heq : W = (ψ.source ×ˢ timeSlice s₀) ∩
        (fun p : S × ℝ => ‖prongModel k (τ * p.2) (ψ p.1)‖) ⁻¹' Iio δ := by
      ext p; exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
    rw [heq]; exact hc.isOpen_inter_preimage h1 isOpen_Iio
  chartFromSlice f s₀
    {v : Fin 3 → ℝ | ‖vComplex v‖ < δ ∧ v 2 ∈ timeSlice s₀}
    (IsOpen.inter
      (isOpen_Iio.preimage (continuous_norm.comp contDiff_vComplex.continuous))
      ((isOpen_timeSlice s₀).preimage (show Continuous fun v : Fin 3 → ℝ => v 2 from
        continuous_apply 2)))
    (fun v => (ψ.symm (prongModel k (-τ * v 2) (vComplex v)), v 2))
    (fun p =>
      let w := prongModel k (τ * p.2) (ψ p.1)
      vec3 w.re w.im p.2)
    W hW_open
    (fun _ hp => ⟨trivial, hp.2.1⟩)
    (fun v hv => by
      have hlt : ‖prongModel k (-τ * v 2) (vComplex v)‖ < hf.singRad q :=
        singDelta_flow_lt hf hq s₀ hv.1 hv.2
      have hmem_t : prongModel k (-τ * v 2) (vComplex v) ∈ ψ.target := by
        rw [(hf.sing_target q hq).2, Metric.mem_ball, dist_zero_right]; exact hlt
      refine ⟨ψ.map_target hmem_t, hv.2, ?_⟩
      dsimp only
      rw [ψ.right_inv hmem_t, prongModel_add hk1]
      have : τ * v 2 + -τ * v 2 = 0 := by ring
      rw [this, prongModel_zero_time]; exact hv.1)
    (fun p hp => by
      refine ⟨?_, hp.2.1⟩
      dsimp only; rw [vComplex_vec3]; exact hp.2.2)
    (fun p hp => by
      refine Prod.ext ?_ rfl
      have hvc : vComplex (vec3 (prongModel k (τ * p.2) (ψ p.1)).re
          (prongModel k (τ * p.2) (ψ p.1)).im p.2) = prongModel k (τ * p.2) (ψ p.1) :=
        vComplex_vec3 _ _
      change ψ.symm (prongModel k (-τ * p.2) (vComplex (vec3 (prongModel k (τ * p.2) (ψ p.1)).re
        (prongModel k (τ * p.2) (ψ p.1)).im p.2))) = p.1
      rw [hvc, prongModel_add hk1]
      have h0 : -τ * p.2 + τ * p.2 = 0 := by ring
      rw [h0, prongModel_zero_time, ψ.left_inv hp.1])
    (fun v hv => by
      have hlt : ‖prongModel k (-τ * v 2) (vComplex v)‖ < hf.singRad q :=
        singDelta_flow_lt hf hq s₀ hv.1 hv.2
      have hmem_t : prongModel k (-τ * v 2) (vComplex v) ∈ ψ.target := by
        rw [(hf.sing_target q hq).2, Metric.mem_ball, dist_zero_right]; exact hlt
      dsimp only
      rw [ψ.right_inv hmem_t, prongModel_add hk1]
      have : τ * v 2 + -τ * v 2 = 0 := by ring
      rw [this, prongModel_zero_time]
      funext i; fin_cases i <;> simp)
    (by
      have hflow : Continuous (fun v : Fin 3 → ℝ => prongModel k (-τ * v 2) (vComplex v)) :=
        (continuous_prongModel hk2).comp
          ((continuous_const.mul (continuous_apply 2)).prodMk contDiff_vComplex.continuous)
      refine (ψ.continuousOn_symm.comp hflow.continuousOn ?_).prodMk
        (continuous_apply 2).continuousOn
      intro v hv
      rw [(hf.sing_target q hq).2, Metric.mem_ball, dist_zero_right]
      exact singDelta_flow_lt hf hq s₀ hv.1 hv.2)
    (by
      have hw : ContinuousOn (fun p : S × ℝ => prongModel k (τ * p.2) (ψ p.1)) W :=
        (continuous_prongModel hk2).comp_continuousOn
          ((continuous_const.mul continuous_snd).continuousOn.prodMk
            (ψ.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)))
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact Complex.continuous_re.comp_continuousOn hw
      · exact Complex.continuous_im.comp_continuousOn hw
      · exact continuous_snd.continuousOn)
lemma singFlowChart_apply (hf : IsPseudoAnosov f) (q : S) (hq : q ∈ hf.sing) (s₀ : ℝ)
    {x : S} {t : ℝ} (hx : x ∈ (hf.singChart q).source) (ht : t ∈ timeSlice s₀)
    (hn : ‖prongModel (hf.prongs q) (Real.log hf.lam * t) (hf.singChart q x)‖ <
      singDelta hf q s₀) :
    singFlowChart hf q hq s₀ (mkMT f (x, t)) =
      vec3 (prongModel (hf.prongs q) (Real.log hf.lam * t) (hf.singChart q x)).re
        (prongModel (hf.prongs q) (Real.log hf.lam * t) (hf.singChart q x)).im t :=
  chartFromSlice_apply f s₀ _ _ _ _ _ _ _ _ _ _ _ _ _ (by exact ⟨hx, ht, hn⟩)
/-- The global smooth atlas on `MappingTorus f`. -/
def mtAtlas (hf : IsPseudoAnosov f) :
    Set (OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ)) :=
  {e | (∃ φ ∈ hf.regCharts, ∃ s₀ : ℝ, e = regChart f φ s₀) ∨
       (∃ q, ∃ hq : q ∈ hf.sing, ∃ s₀ : ℝ, e = singFlowChart hf q hq s₀)}
lemma mtAtlas_cover (hf : IsPseudoAnosov f) (m : MappingTorus f) :
    ∃ e ∈ mtAtlas hf, m ∈ e.source := by
  obtain ⟨⟨x, s₀⟩, rfl⟩ := Quotient.exists_rep m
  by_cases hx : x ∈ hf.sing
  · refine ⟨singFlowChart hf x hx s₀, Or.inr ⟨x, hx, s₀, rfl⟩, ?_⟩
    exact ⟨(x, s₀), ⟨hf.sing_mem x hx, mem_timeSlice_self s₀, by
      rw [hf.sing_zero x hx, prongModel_zero, norm_zero]; exact singDelta_pos hf hx s₀⟩, rfl⟩
  · obtain ⟨φ, hφ, hxφ⟩ := hf.reg_cover x hx
    exact ⟨regChart f φ s₀, Or.inl ⟨φ, hφ, s₀, rfl⟩,
      ⟨(x, s₀), ⟨hxφ, mem_timeSlice_self s₀⟩, rfl⟩⟩
lemma overlap_reg_reg (hf : IsPseudoAnosov f)
    {φ₁ φ₂ : OpenPartialHomeomorph S (Fin 2 → ℝ)} (hφ₁ : φ₁ ∈ hf.regCharts)
    (hφ₂ : φ₂ ∈ hf.regCharts) (s₁ s₂ : ℝ) {v₀ : Fin 3 → ℝ}
    (hv₀ : v₀ ∈ (regChart f φ₁ s₁).target ∩
      (regChart f φ₁ s₁).symm ⁻¹' (regChart f φ₂ s₂).source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regChart f φ₂ s₂ ∘ (regChart f φ₁ s₁).symm) v₀ := by
  obtain ⟨⟨hu₀, ht₁⟩, ⟨x₂, t₂⟩, ⟨hx₂, ht₂⟩, hmk⟩ := hv₀
  set x₁ := φ₁.symm (vec2 (v₀ 0) (v₀ 1))
  have hx₁ : x₁ ∈ φ₁.source := φ₁.map_target hu₀
  have hx₁_ns : x₁ ∉ hf.sing := Disjoint.notMem_of_mem_left (hf.reg_disjoint φ₁ hφ₁) hx₁
  obtain ⟨n, hn1, hn2⟩ := Quotient.exact hmk.symm
  dsimp at hn1 hn2
  obtain ⟨ε₀, ε₁, a₀, a₁, _, _, hev⟩ :=
    fIter_reg hf n hx₁_ns hφ₁ hx₁ hφ₂
      (show fIter f n x₁ ∈ φ₂.source by
        change ((f.toEquiv : Equiv.Perm S) ^ n) x₁ ∈ _; rwa [← hn1])
  have hcont_y : ContinuousAt (fun v : Fin 3 → ℝ => φ₁.symm (vec2 (v 0) (v 1))) v₀ := by
    have hcv : Continuous (fun v : Fin 3 → ℝ => vec2 (v 0) (v 1)) :=
      continuous_vec2 (continuous_apply 0) (continuous_apply 1)
    exact ContinuousAt.comp (g := φ₁.symm)
      (φ₁.continuousOn_symm.continuousAt (φ₁.open_target.mem_nhds hu₀)) hcv.continuousAt
  have hcont_yn : ContinuousAt (fun v : Fin 3 → ℝ => fIter f n (φ₁.symm (vec2 (v 0) (v 1)))) v₀ :=
    (continuous_fIter f n).continuousAt.comp hcont_y
  have ht_ev : ∀ᶠ v in 𝓝 v₀, v 2 - (n : ℝ) ∈ timeSlice s₂ :=
    ((continuous_apply 2).sub continuous_const).continuousAt.eventually
      ((isOpen_timeSlice s₂).mem_nhds (show v₀ 2 - (n : ℝ) ∈ timeSlice s₂ by rwa [← hn2]))
  have hu_ev : ∀ᶠ v in 𝓝 v₀, vec2 (v 0) (v 1) ∈ φ₁.target :=
    (continuous_vec2 (continuous_apply 0) (continuous_apply 1)).continuousAt.eventually
      (φ₁.open_target.mem_nhds hu₀)
  have hx₂_ev : ∀ᶠ v in 𝓝 v₀, fIter f n (φ₁.symm (vec2 (v 0) (v 1))) ∈ φ₂.source :=
    hcont_yn.eventually (φ₂.open_source.mem_nhds
      (show fIter f n x₁ ∈ φ₂.source by
        change ((f.toEquiv : Equiv.Perm S) ^ n) x₁ ∈ _; rwa [← hn1]))
  have haff : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : Fin 3 → ℝ =>
        vec3 (ε₀ * hf.lam ^ n * v 0 + a₀) (ε₁ * hf.lam ^ (-n) * v 1 + a₁) (v 2 - (n : ℝ))) v₀ :=
    contDiffAt_vec3
      ((contDiffAt_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.contDiffAt).add
          contDiffAt_const)
      ((contDiffAt_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffAt).add
          contDiffAt_const)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.sub
        contDiffAt_const)
  refine haff.congr_of_eventuallyEq ?_
  filter_upwards [hu_ev, ht_ev, hx₂_ev, hcont_y.eventually hev] with v huv htv hx₂v hfv
  have hmk_v : (regChart f φ₁ s₁).symm v =
      mkMT f (fIter f n (φ₁.symm (vec2 (v 0) (v 1))), v 2 - (n : ℝ)) :=
    Quotient.sound ⟨n, rfl, rfl⟩
  simp only [Function.comp_apply, hmk_v, regChart_apply f φ₂ s₂ hx₂v htv, hfv,
    φ₁.right_inv huv, vec2_zero, vec2_one]
lemma overlap_sing_reg (hf : IsPseudoAnosov f) {q : S} (hq : q ∈ hf.sing)
    {φ₂ : OpenPartialHomeomorph S (Fin 2 → ℝ)} (hφ₂ : φ₂ ∈ hf.regCharts) (s₁ s₂ : ℝ)
    {v₀ : Fin 3 → ℝ}
    (hv₀ : v₀ ∈ (singFlowChart hf q hq s₁).target ∩
      (singFlowChart hf q hq s₁).symm ⁻¹' (regChart f φ₂ s₂).source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (regChart f φ₂ s₂ ∘ (singFlowChart hf q hq s₁).symm) v₀ := by
  obtain ⟨⟨hw₀_lt, ht₁⟩, ⟨x₂, t₂⟩, ⟨hx₂, ht₂⟩, hmk⟩ := hv₀
  set ψ := hf.singChart q
  set k := hf.prongs q
  set τ := Real.log hf.lam
  have hk2 : 2 ≤ k := le_trans (by norm_num) (hf.prongs_ge q hq)
  set z : (Fin 3 → ℝ) → ℂ := fun v => prongModel k (-τ * v 2) (vComplex v)
  have hz₀_mem : z v₀ ∈ ψ.target := by
    rw [(hf.sing_target q hq).2, Metric.mem_ball, dist_zero_right]
    exact singDelta_flow_lt hf hq s₁ hw₀_lt ht₁
  set x₁ := ψ.symm (z v₀)
  have hx₁ : x₁ ∈ ψ.source := ψ.map_target hz₀_mem
  obtain ⟨n, hn1, hn2⟩ := Quotient.exact hmk.symm
  dsimp at hn1 hn2
  have hx₂_ns : x₂ ∉ hf.sing := Disjoint.notMem_of_mem_left (hf.reg_disjoint φ₂ hφ₂) hx₂
  have hx₁_ns : x₁ ∉ hf.sing := fun h => hx₂_ns (hn1 ▸ (sing_fIter hf n x₁).mpr h)
  have hz₀_ne : z v₀ ≠ 0 := by
    intro h0
    have hxq : x₁ = q := by
      have : ψ.symm (ψ q) = q := ψ.left_inv (hf.sing_mem q hq)
      rw [hf.sing_zero q hq] at this
      change ψ.symm (z v₀) = q; rwa [h0]
    exact hx₁_ns (hxq ▸ hq)
  have hw₀_ne : vComplex v₀ ≠ 0 := fun h => hz₀_ne (by simp [z, h])
  have hz_smooth : ContDiffAt ℝ (⊤ : ℕ∞) z v₀ :=
    ContDiffAt.comp (g := fun q : ℝ × ℂ => prongModel k q.1 q.2) v₀
      (contDiffAt_prongModel k (p := (-τ * v₀ 2, vComplex v₀)) hw₀_ne)
      ((contDiffAt_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt).prodMk
        contDiff_vComplex.contDiffAt)
  let y : (Fin 3 → ℝ) → S := fun v => ψ.symm (z v)
  have hy_cont : ContinuousAt y v₀ :=
    (ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds hz₀_mem)).comp hz_smooth.continuousAt
  obtain ⟨φ₁, hφ₁, hx₁_φ₁⟩ := hf.reg_cover x₁ hx₁_ns
  obtain ⟨c, hcompat⟩ := hf.sing_compat q hq φ₁ hφ₁ x₁ ⟨hx₁, hx₁_φ₁⟩
  have hφ₁_cont : ContinuousAt (fun v => flatToComplex (φ₁ (y v))) v₀ := by
    have h1 : ContinuousAt (fun v => φ₁ (y v)) v₀ :=
      ContinuousAt.comp (g := φ₁)
        (φ₁.continuousOn.continuousAt (φ₁.open_source.mem_nhds hx₁_φ₁)) hy_cont
    exact (Complex.ofRealCLM.continuous.continuousAt.comp
      ((continuous_apply 0).continuousAt.comp h1)).add
      ((Complex.ofRealCLM.continuous.continuousAt.comp
        ((continuous_apply 1).continuousAt.comp h1)).mul continuousAt_const)
  have hz_ev : ∀ᶠ v in 𝓝 v₀, ψ (y v) = z v := by
    filter_upwards [hz_smooth.continuousAt.eventually (ψ.open_target.mem_nhds hz₀_mem)] with v hv
    exact ψ.right_inv hv
  have hφ₁_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => flatToComplex (φ₁ (y v))) v₀ := by
    rcases hcompat with hc1 | hc2
    · have hsq : ∀ᶠ v in 𝓝 v₀, (flatToComplex (φ₁ (y v)) - c) ^ 2 = (z v) ^ k := by
        filter_upwards [hy_cont.eventually hc1, hz_ev] with v hv hzv
        exact hv.trans (by rw [hzv])
      have hne : flatToComplex (φ₁ (y v₀)) - c ≠ 0 := fun h0 =>
        pow_ne_zero k hz₀_ne (by rw [← hsq.self_of_nhds, h0, zero_pow two_ne_zero])
      have hs := contDiffAt_of_pow_eq (by norm_num : 1 ≤ 2) (hφ₁_cont.sub continuousAt_const)
        (hz_smooth.pow k) hne hsq
      exact (hs.add (contDiffAt_const (c := c))).congr_of_eventuallyEq
        (Eventually.of_forall fun v => (sub_add_cancel (flatToComplex (φ₁ (y v))) c).symm)
    · have hsq : ∀ᶠ v in 𝓝 v₀,
          (starRingEnd ℂ (flatToComplex (φ₁ (y v)) - c)) ^ 2 = (z v) ^ k := by
        filter_upwards [hy_cont.eventually hc2, hz_ev] with v hv hzv
        exact hv.trans (by rw [hzv])
      have hne : starRingEnd ℂ (flatToComplex (φ₁ (y v₀)) - c) ≠ 0 := fun h0 =>
        pow_ne_zero k hz₀_ne (by rw [← hsq.self_of_nhds, h0, zero_pow two_ne_zero])
      have hs := contDiffAt_of_pow_eq (by norm_num : 1 ≤ 2)
        (Complex.continuous_conj.continuousAt.comp (hφ₁_cont.sub continuousAt_const))
        (hz_smooth.pow k) hne hsq
      have hs2 := Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp v₀ hs
      refine (hs2.add (contDiffAt_const (c := c))).congr_of_eventuallyEq
        (Eventually.of_forall fun v => ?_)
      symm
      change starRingEnd ℂ (starRingEnd ℂ (flatToComplex (φ₁ (y v)) - c)) + c = _
      rw [Complex.conj_conj, sub_add_cancel]
  obtain ⟨ε₀, ε₁, a₀, a₁, _, _, hreg_ev⟩ :=
    fIter_reg hf n hx₁_ns hφ₁ hx₁_φ₁ hφ₂
      (show fIter f n x₁ ∈ φ₂.source by
        change ((f.toEquiv : Equiv.Perm S) ^ n) x₁ ∈ _; rwa [← hn1])
  have h0s : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => φ₁ (y v) 0) v₀ := by
    have := Complex.reCLM.contDiff.contDiffAt.comp v₀ hφ₁_smooth
    simpa [Function.comp_def] using this
  have h1s : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => φ₁ (y v) 1) v₀ := by
    have := Complex.imCLM.contDiff.contDiffAt.comp v₀ hφ₁_smooth
    simpa [Function.comp_def] using this
  have hrhs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : Fin 3 → ℝ =>
        vec3 (ε₀ * hf.lam ^ n * φ₁ (y v) 0 + a₀) (ε₁ * hf.lam ^ (-n) * φ₁ (y v) 1 + a₁)
          (v 2 - (n : ℝ))) v₀ :=
    contDiffAt_vec3
      ((contDiffAt_const.mul h0s).add contDiffAt_const)
      ((contDiffAt_const.mul h1s).add contDiffAt_const)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.sub
        contDiffAt_const)
  have ht_ev : ∀ᶠ v in 𝓝 v₀, v 2 - (n : ℝ) ∈ timeSlice s₂ :=
    ((continuous_apply 2).sub continuous_const).continuousAt.eventually
      ((isOpen_timeSlice s₂).mem_nhds (show v₀ 2 - (n : ℝ) ∈ timeSlice s₂ by rwa [← hn2]))
  have hx₂_ev : ∀ᶠ v in 𝓝 v₀, fIter f n (y v) ∈ φ₂.source :=
    ((continuous_fIter f n).continuousAt.comp hy_cont).eventually
      (φ₂.open_source.mem_nhds
        (show fIter f n x₁ ∈ φ₂.source by
          change ((f.toEquiv : Equiv.Perm S) ^ n) x₁ ∈ _; rwa [← hn1]))
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [ht_ev, hx₂_ev, hy_cont.eventually hreg_ev] with v htv hx₂v hfv
  have hmk_v : (singFlowChart hf q hq s₁).symm v = mkMT f (fIter f n (y v), v 2 - (n : ℝ)) :=
    Quotient.sound ⟨n, rfl, rfl⟩
  simp only [Function.comp_apply, hmk_v, regChart_apply f φ₂ s₂ hx₂v htv, hfv, vec2_zero, vec2_one]
lemma overlap_reg_sing (hf : IsPseudoAnosov f)
    {φ₁ : OpenPartialHomeomorph S (Fin 2 → ℝ)} (hφ₁ : φ₁ ∈ hf.regCharts)
    {q : S} (hq : q ∈ hf.sing) (s₁ s₂ : ℝ) {v₀ : Fin 3 → ℝ}
    (hv₀ : v₀ ∈ (regChart f φ₁ s₁).target ∩
      (regChart f φ₁ s₁).symm ⁻¹' (singFlowChart hf q hq s₂).source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (singFlowChart hf q hq s₂ ∘ (regChart f φ₁ s₁).symm) v₀ := by
  obtain ⟨⟨hu₀, ht₁⟩, ⟨x₂, t₂⟩, ⟨hx₂, ht₂, hn₂⟩, hmk⟩ := hv₀
  set ψ := hf.singChart q
  set k := hf.prongs q
  set τ := Real.log hf.lam
  have hk1 : 1 ≤ k := le_trans (by norm_num) (hf.prongs_ge q hq)
  set x₁ := φ₁.symm (vec2 (v₀ 0) (v₀ 1))
  have hx₁ : x₁ ∈ φ₁.source := φ₁.map_target hu₀
  have hx₁_ns : x₁ ∉ hf.sing := Disjoint.notMem_of_mem_left (hf.reg_disjoint φ₁ hφ₁) hx₁
  obtain ⟨n, hn1, hn2⟩ := Quotient.exact hmk.symm
  dsimp at hn1 hn2
  have hx₂_ns : x₂ ∉ hf.sing := fun h =>
    hx₁_ns ((sing_fIter hf n x₁).mp
      (show fIter f n x₁ ∈ hf.sing by
        change ((f.toEquiv : Equiv.Perm S) ^ n) x₁ ∈ _; rwa [← hn1]))
  have hz₂_ne : ψ x₂ ≠ 0 := by
    intro h0
    have hxq : x₂ = q := by
      have := congrArg ψ.symm (h0.trans (hf.sing_zero q hq).symm)
      rwa [ψ.left_inv hx₂, ψ.left_inv (hf.sing_mem q hq)] at this
    exact hx₂_ns (hxq ▸ hq)
  obtain ⟨φ₂, hφ₂, hx₂_φ₂⟩ := hf.reg_cover x₂ hx₂_ns
  obtain ⟨ε₀, ε₁, a₀, a₁, _, _, hreg_ev⟩ :=
    fIter_reg hf n hx₁_ns hφ₁ hx₁ hφ₂
      (show fIter f n x₁ ∈ φ₂.source by
        change ((f.toEquiv : Equiv.Perm S) ^ n) x₁ ∈ _; rwa [← hn1])
  obtain ⟨c, hcompat⟩ := hf.sing_compat q hq φ₂ hφ₂ x₂ ⟨hx₂, hx₂_φ₂⟩
  let y₁ : (Fin 3 → ℝ) → S := fun v => φ₁.symm (vec2 (v 0) (v 1))
  let y₂ : (Fin 3 → ℝ) → S := fun v => fIter f n (y₁ v)
  have hy₁_cont : ContinuousAt y₁ v₀ := by
    have hcv : Continuous (fun v : Fin 3 → ℝ => vec2 (v 0) (v 1)) :=
      continuous_vec2 (continuous_apply 0) (continuous_apply 1)
    exact ContinuousAt.comp (g := φ₁.symm)
      (φ₁.continuousOn_symm.continuousAt (φ₁.open_target.mem_nhds hu₀)) hcv.continuousAt
  have hy₂_cont : ContinuousAt y₂ v₀ := (continuous_fIter f n).continuousAt.comp hy₁_cont
  have hy₂_0 : y₂ v₀ = x₂ := hn1.symm
  have hz_cont : ContinuousAt (fun v => ψ (y₂ v)) v₀ :=
    (ψ.continuousOn.continuousAt (ψ.open_source.mem_nhds (hy₂_0 ▸ hx₂))).comp hy₂_cont
  let G : (Fin 3 → ℝ) → ℂ := fun v =>
    ((ε₀ * hf.lam ^ n * v 0 + a₀ : ℝ) : ℂ) +
      ((ε₁ * hf.lam ^ (-n) * v 1 + a₁ : ℝ) : ℂ) * Complex.I - c
  have hG_smooth : ContDiffAt ℝ (⊤ : ℕ∞) G v₀ :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp v₀
        ((contDiffAt_const.mul
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.contDiffAt).add
            contDiffAt_const)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp v₀
        ((contDiffAt_const.mul
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffAt).add
            contDiffAt_const)).mul
        contDiffAt_const)).sub contDiffAt_const
  have hu_ev : ∀ᶠ v in 𝓝 v₀, vec2 (v 0) (v 1) ∈ φ₁.target :=
    (continuous_vec2 (continuous_apply 0) (continuous_apply 1)).continuousAt.eventually
      (φ₁.open_target.mem_nhds hu₀)
  have hG_eq : ∀ᶠ v in 𝓝 v₀, flatToComplex (φ₂ (y₂ v)) - c = G v := by
    filter_upwards [hu_ev, hy₁_cont.eventually hreg_ev] with v huv hfv
    simp [G, flatToComplex, y₂, hfv, y₁, φ₁.right_inv huv]
  have hz_smooth : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => ψ (y₂ v)) v₀ := by
    rcases hcompat with hc1 | hc2
    · refine contDiffAt_of_pow_eq hk1 hz_cont (hG_smooth.pow 2) (hy₂_0.symm ▸ hz₂_ne) ?_
      filter_upwards [hy₂_cont.eventually (hy₂_0 ▸ hc1), hG_eq] with v hv hgv
      rw [← hv, hgv]
    · have hGc : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => (starRingEnd ℂ (G v)) ^ 2) v₀ :=
        (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp v₀ hG_smooth).pow 2
      refine contDiffAt_of_pow_eq hk1 hz_cont hGc (hy₂_0.symm ▸ hz₂_ne) ?_
      filter_upwards [hy₂_cont.eventually (hy₂_0 ▸ hc2), hG_eq] with v hv hgv
      rw [← hv, hgv]
  let w : (Fin 3 → ℝ) → ℂ := fun v => prongModel k (τ * (v 2 - (n : ℝ))) (ψ (y₂ v))
  have hw_smooth : ContDiffAt ℝ (⊤ : ℕ∞) w v₀ :=
    ContDiffAt.comp (g := fun q : ℝ × ℂ => prongModel k q.1 q.2) v₀
      (contDiffAt_prongModel k (p := (τ * (v₀ 2 - (n : ℝ)), ψ (y₂ v₀))) (hy₂_0.symm ▸ hz₂_ne))
      ((contDiffAt_const.mul (
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.sub
          contDiffAt_const)).prodMk hz_smooth)
  have hrhs : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun v : Fin 3 → ℝ => vec3 (w v).re (w v).im (v 2 - (n : ℝ))) v₀ :=
    contDiffAt_vec3
      (Complex.reCLM.contDiff.contDiffAt.comp v₀ hw_smooth)
      (Complex.imCLM.contDiff.contDiffAt.comp v₀ hw_smooth)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.sub
        contDiffAt_const)
  have hx₂_ev : ∀ᶠ v in 𝓝 v₀, y₂ v ∈ ψ.source :=
    hy₂_cont.eventually (ψ.open_source.mem_nhds (hy₂_0 ▸ hx₂))
  have ht₂_ev : ∀ᶠ v in 𝓝 v₀, v 2 - (n : ℝ) ∈ timeSlice s₂ :=
    ((continuous_apply 2).sub continuous_const).continuousAt.eventually
      ((isOpen_timeSlice s₂).mem_nhds (show v₀ 2 - (n : ℝ) ∈ timeSlice s₂ by rwa [← hn2]))
  have hn₂_ev : ∀ᶠ v in 𝓝 v₀, ‖w v‖ < singDelta hf q s₂ :=
    (continuous_norm.continuousAt.comp hw_smooth.continuousAt).eventually
      (isOpen_Iio.mem_nhds (show ‖w v₀‖ < singDelta hf q s₂ by
        simpa only [w, hy₂_0, ← hn2] using hn₂))
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [hx₂_ev, ht₂_ev, hn₂_ev] with v hxv htv hnv
  have hmk_v : (regChart f φ₁ s₁).symm v = mkMT f (y₂ v, v 2 - (n : ℝ)) :=
    Quotient.sound ⟨n, rfl, rfl⟩
  rw [Function.comp_apply, hmk_v, singFlowChart_apply hf q hq s₂ hxv htv hnv]
lemma overlap_sing_sing (hf : IsPseudoAnosov f) {q₁ q₂ : S}
    (hq₁ : q₁ ∈ hf.sing) (hq₂ : q₂ ∈ hf.sing) (s₁ s₂ : ℝ) {v₀ : Fin 3 → ℝ}
    (hv₀ : v₀ ∈ (singFlowChart hf q₁ hq₁ s₁).target ∩
      (singFlowChart hf q₁ hq₁ s₁).symm ⁻¹' (singFlowChart hf q₂ hq₂ s₂).source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (singFlowChart hf q₂ hq₂ s₂ ∘ (singFlowChart hf q₁ hq₁ s₁).symm) v₀ := by
  set e₁ := singFlowChart hf q₁ hq₁ s₁
  set e₂ := singFlowChart hf q₂ hq₂ s₂
  by_cases hw₀ : vComplex v₀ = 0
  · obtain ⟨⟨hw₀_lt, ht₁⟩, ⟨x₂, t₂⟩, ⟨hx₂, ht₂, hn₂⟩, hmk⟩ := hv₀
    set ψ₁ := hf.singChart q₁
    set ψ₂ := hf.singChart q₂
    set k := hf.prongs q₁
    set τ := Real.log hf.lam
    have hk1 : 1 ≤ k := le_trans (by norm_num) (hf.prongs_ge q₁ hq₁)
    have hk2 : 2 ≤ k := le_trans (by norm_num) (hf.prongs_ge q₁ hq₁)
    have hq₁_symm : ψ₁.symm 0 = q₁ := by
      have := ψ₁.left_inv (hf.sing_mem q₁ hq₁)
      rwa [hf.sing_zero q₁ hq₁] at this
    have hx₁_eq : (ψ₁.symm (prongModel k (-τ * v₀ 2) (vComplex v₀))) = q₁ := by
      rw [hw₀, prongModel_zero, hq₁_symm]
    obtain ⟨n, hn1, hn2⟩ := Quotient.exact hmk.symm
    dsimp at hn1 hn2
    rw [hx₁_eq] at hn1
    have hx₂_sing : x₂ ∈ hf.sing := hn1 ▸ (sing_fIter hf n q₁).mpr hq₁
    have hx₂_eq : x₂ = q₂ := by
      have : x₂ ∈ ψ₂.source ∩ hf.sing := ⟨hx₂, hx₂_sing⟩
      rwa [hf.sing_isol q₂ hq₂, mem_singleton_iff] at this
    have hq₂_eq : q₂ = fIter f n q₁ := hx₂_eq.symm.trans hn1
    have hk_eq : hf.prongs q₂ = k := hq₂_eq ▸ prongs_fIter hf n hq₁
    obtain ⟨L, hL_comm, hL_ev⟩ := fIter_sing hf n hq₁
    rw [← hq₂_eq] at hL_ev
    let z₁ : (Fin 3 → ℝ) → ℂ := fun v => prongModel k (-τ * v 2) (vComplex v)
    have hz₁_cont : Continuous z₁ :=
      (continuous_prongModel hk2).comp
        ((continuous_const.mul (continuous_apply 2)).prodMk contDiff_vComplex.continuous)
    have hz₁_0 : z₁ v₀ = 0 := by simp [z₁, hw₀]
    have h0_t : (0 : ℂ) ∈ ψ₁.target := by
      rw [(hf.sing_target q₁ hq₁).2]; exact Metric.mem_ball_self (hf.sing_target q₁ hq₁).1
    let y₁ : (Fin 3 → ℝ) → S := fun v => ψ₁.symm (z₁ v)
    have hy₁_cont : ContinuousAt y₁ v₀ :=
      (ψ₁.continuousOn_symm.continuousAt (ψ₁.open_target.mem_nhds (hz₁_0 ▸ h0_t))).comp
        hz₁_cont.continuousAt
    have hy₁_0 : y₁ v₀ = q₁ := by simp [y₁, hz₁_0, hq₁_symm]
    have hLin : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun v : Fin 3 → ℝ =>
          vec3 (L (vComplex v)).re (L (vComplex v)).im (v 2 - (n : ℝ))) v₀ := by
      have hLv : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => L (vComplex v)) v₀ :=
        L.toContinuousLinearMap.contDiff.contDiffAt.comp v₀ contDiff_vComplex.contDiffAt
      exact contDiffAt_vec3
        (Complex.reCLM.contDiff.contDiffAt.comp v₀ hLv)
        (Complex.imCLM.contDiff.contDiffAt.comp v₀ hLv)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.sub
          contDiffAt_const)
    have hz₁_mem : ∀ᶠ v in 𝓝 v₀, z₁ v ∈ ψ₁.target :=
      hz₁_cont.continuousAt.eventually (ψ₁.open_target.mem_nhds (hz₁_0 ▸ h0_t))
    have hx₂_ev : ∀ᶠ v in 𝓝 v₀, fIter f n (y₁ v) ∈ ψ₂.source :=
      ((continuous_fIter f n).continuousAt.comp hy₁_cont).eventually
        (ψ₂.open_source.mem_nhds (show fIter f n (y₁ v₀) ∈ ψ₂.source by
          rw [hy₁_0, ← hq₂_eq]; exact hf.sing_mem q₂ hq₂))
    have ht₂_ev : ∀ᶠ v in 𝓝 v₀, v 2 - (n : ℝ) ∈ timeSlice s₂ :=
      ((continuous_apply 2).sub continuous_const).continuousAt.eventually
        ((isOpen_timeSlice s₂).mem_nhds (show v₀ 2 - (n : ℝ) ∈ timeSlice s₂ by rwa [← hn2]))
    have hnorm_ev : ∀ᶠ v in 𝓝 v₀, ‖L (vComplex v)‖ < singDelta hf q₂ s₂ :=
      (continuous_norm.comp
        (L.continuous.comp contDiff_vComplex.continuous)).continuousAt.eventually
        (isOpen_Iio.mem_nhds (by simp [hw₀, singDelta_pos hf hq₂ s₂]))
    refine hLin.congr_of_eventuallyEq ?_
    filter_upwards [hz₁_mem, hx₂_ev, ht₂_ev, hnorm_ev,
      hy₁_cont.eventually (hy₁_0 ▸ hL_ev)] with v hzv hxv htv hnv hfv
    have hw_eq : prongModel (hf.prongs q₂) (τ * (v 2 - (n : ℝ))) (ψ₂ (fIter f n (y₁ v))) =
        L (vComplex v) := by
      have hri : ψ₁ (y₁ v) = z₁ v := ψ₁.right_inv hzv
      have hfv' : ψ₂ (fIter f n (y₁ v)) =
          L (prongModel k ((n : ℝ) * τ) (ψ₁ (y₁ v))) := by rwa [hy₁_0] at hfv
      rw [hk_eq, hfv', hri, hL_comm, prongModel_add hk1]
      dsimp only [z₁]
      rw [prongModel_add hk1]
      have h0 : (τ * (v 2 - (n : ℝ)) + (n : ℝ) * τ) + -τ * v 2 = 0 := by ring
      rw [h0, prongModel_zero_time]
    have hnv' : ‖prongModel (hf.prongs q₂) (τ * (v 2 - (n : ℝ))) (ψ₂ (fIter f n (y₁ v)))‖ <
        singDelta hf q₂ s₂ := hw_eq.symm ▸ hnv
    have hmk_v : e₁.symm v = mkMT f (fIter f n (y₁ v), v 2 - (n : ℝ)) :=
      Quotient.sound ⟨n, rfl, rfl⟩
    rw [Function.comp_apply, hmk_v, singFlowChart_apply hf q₂ hq₂ s₂ hxv htv hnv', hw_eq]
  · obtain ⟨⟨hw₀_lt, ht₁⟩, hm₂⟩ := hv₀
    set ψ₁ := hf.singChart q₁
    set k := hf.prongs q₁
    set τ := Real.log hf.lam
    set z₀ := prongModel k (-τ * v₀ 2) (vComplex v₀)
    have hz₀_ne : z₀ ≠ 0 := (prongModel_eq_zero_iff k _ _).not.mpr hw₀
    have hz₀_t : z₀ ∈ ψ₁.target := by
      rw [(hf.sing_target q₁ hq₁).2, Metric.mem_ball, dist_zero_right]
      exact singDelta_flow_lt hf hq₁ s₁ hw₀_lt ht₁
    set x₁ := ψ₁.symm z₀
    have hx₁ : x₁ ∈ ψ₁.source := ψ₁.map_target hz₀_t
    have hx₁_ns : x₁ ∉ hf.sing := by
      intro hs
      have hxq : x₁ = q₁ := by
        have : x₁ ∈ ψ₁.source ∩ hf.sing := ⟨hx₁, hs⟩
        rwa [hf.sing_isol q₁ hq₁, mem_singleton_iff] at this
      apply hz₀_ne
      rw [← ψ₁.right_inv hz₀_t]; change ψ₁ x₁ = 0; rw [hxq, hf.sing_zero q₁ hq₁]
    obtain ⟨φ, hφ, hx₁_φ⟩ := hf.reg_cover x₁ hx₁_ns
    set em := regChart f φ (v₀ 2)
    have hm_mem : e₁.symm v₀ ∈ em.source :=
      ⟨(x₁, v₀ 2), ⟨hx₁_φ, mem_timeSlice_self (v₀ 2)⟩, rfl⟩
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (em ∘ e₁.symm) v₀ :=
      overlap_sing_reg hf hq₁ hφ s₁ (v₀ 2) ⟨⟨hw₀_lt, ht₁⟩, hm_mem⟩
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (e₂ ∘ em.symm) (em (e₁.symm v₀)) :=
      overlap_reg_sing hf hφ hq₂ (v₀ 2) s₂
        ⟨em.map_source hm_mem,
          show em.symm (em (e₁.symm v₀)) ∈ e₂.source by rw [em.left_inv hm_mem]; exact hm₂⟩
    refine (h2.comp v₀ h1).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ v in 𝓝 v₀, e₁.symm v ∈ em.source :=
      (e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds ⟨hw₀_lt, ht₁⟩)).eventually
        (em.open_source.mem_nhds hm_mem)
    filter_upwards [hev] with v hv
    simp only [Function.comp_apply, em.left_inv hv]
lemma overlap_mtAtlas (hf : IsPseudoAnosov f)
    {e₁ e₂ : OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ)}
    (he₁ : e₁ ∈ mtAtlas hf) (he₂ : e₂ ∈ mtAtlas hf) {v₀ : Fin 3 → ℝ}
    (hv₀ : v₀ ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source) :
    ContDiffAt ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) v₀ := by
  rcases he₁ with ⟨φ₁, hφ₁, s₁, rfl⟩ | ⟨q₁, hq₁, s₁, rfl⟩ <;>
    rcases he₂ with ⟨φ₂, hφ₂, s₂, rfl⟩ | ⟨q₂, hq₂, s₂, rfl⟩
  · exact overlap_reg_reg hf hφ₁ hφ₂ s₁ s₂ hv₀
  · exact overlap_reg_sing hf hφ₁ hq₂ s₁ s₂ hv₀
  · exact overlap_sing_reg hf hq₁ hφ₂ s₁ s₂ hv₀
  · exact overlap_sing_sing hf hq₁ hq₂ s₁ s₂ hv₀
lemma isSmoothAtlas3_mtAtlas (hf : IsPseudoAnosov f) : IsSmoothAtlas3 (mtAtlas hf) := by
  refine ⟨mtAtlas_cover hf, fun e₁ he₁ e₂ he₂ => ?_⟩
  intro v hv
  exact (overlap_mtAtlas hf he₁ he₂ hv).contDiffWithinAt
lemma compatibleWithRegularLocus_mtAtlas (hf : IsPseudoAnosov f) :
    CompatibleWithRegularLocus hf (mtAtlas hf) := by
  intro φ hφ e he x s hx hm
  set er := regChart f φ s
  have her : er ∈ mtAtlas hf := Or.inl ⟨φ, hφ, s, rfl⟩
  set v₀ := vec3 (φ x 0) (φ x 1) s
  have hv₀_t : v₀ ∈ er.target :=
    ⟨by simpa [v₀, vec2_eta] using φ.map_source hx, mem_timeSlice_self s⟩
  have hsymm : er.symm v₀ = mkMT f (x, s) := by
    change mkMT f (φ.symm (vec2 (φ x 0) (φ x 1)), s) = mkMT f (x, s)
    rw [vec2_eta, φ.left_inv hx]
  have hF : ContDiffAt ℝ (⊤ : ℕ∞) (e ∘ er.symm) v₀ :=
    overlap_mtAtlas hf her he ⟨hv₀_t, show er.symm v₀ ∈ e.source by rwa [hsymm]⟩
  have hm_er : mkMT f (x, s) ∈ er.source := ⟨(x, s), ⟨hx, mem_timeSlice_self s⟩, rfl⟩
  have hG : ContDiffAt ℝ (⊤ : ℕ∞) (er ∘ e.symm) (e (mkMT f (x, s))) :=
    overlap_mtAtlas hf he her
      ⟨e.map_source hm, show e.symm (e (mkMT f (x, s))) ∈ er.source by
        rw [show e.symm (e (mkMT f (x, s))) = mkMT f (x, s) from e.left_inv hm]; exact hm_er⟩
  refine ⟨hF, ?_⟩
  have hFd : DifferentiableAt ℝ (e ∘ er.symm) v₀ := hF.differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ (er ∘ e.symm) (e (mkMT f (x, s))) := hG.differentiableAt (by simp)
  have hGF_eq : (er ∘ e.symm) ∘ (e ∘ er.symm) =ᶠ[𝓝 v₀] id := by
    have h1 : ∀ᶠ v in 𝓝 v₀, v ∈ er.target := er.open_target.mem_nhds hv₀_t
    have h2 : ∀ᶠ v in 𝓝 v₀, er.symm v ∈ e.source :=
      (er.continuousOn_symm.continuousAt (er.open_target.mem_nhds hv₀_t)).eventually
        (e.open_source.mem_nhds (hsymm.symm ▸ hm))
    filter_upwards [h1, h2] with v hv1 hv2
    simp only [Function.comp_apply, id_eq, e.left_inv hv2, er.right_inv hv1]
  have hFG_eq : (e ∘ er.symm) ∘ (er ∘ e.symm) =ᶠ[𝓝 (e (mkMT f (x, s)))] id := by
    have h1 : ∀ᶠ w in 𝓝 (e (mkMT f (x, s))), w ∈ e.target :=
      e.open_target.mem_nhds (e.map_source hm)
    have h2 : ∀ᶠ w in 𝓝 (e (mkMT f (x, s))), e.symm w ∈ er.source :=
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hm))).eventually
        (er.open_source.mem_nhds
          (show e.symm (e (mkMT f (x, s))) ∈ er.source by
            rw [show e.symm (e (mkMT f (x, s))) = mkMT f (x, s) from e.left_inv hm]; exact hm_er))
    filter_upwards [h1, h2] with w hw1 hw2
    simp only [Function.comp_apply, id_eq, er.left_inv hw2, e.right_inv hw1]
  have hcomp1 : (fderiv ℝ (er ∘ e.symm) (e (mkMT f (x, s)))).comp (fderiv ℝ (e ∘ er.symm) v₀) =
      ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
    have hh : HasFDerivAt ((er ∘ e.symm) ∘ (e ∘ er.symm))
        ((fderiv ℝ (er ∘ e.symm) (e (mkMT f (x, s)))).comp (fderiv ℝ (e ∘ er.symm) v₀)) v₀ := by
      have hGd' : HasFDerivAt (er ∘ e.symm) (fderiv ℝ (er ∘ e.symm) (e (mkMT f (x, s))))
          ((e ∘ er.symm) v₀) := by simpa only [Function.comp_apply, hsymm] using hGd.hasFDerivAt
      exact hGd'.comp v₀ hFd.hasFDerivAt
    exact hh.unique ((hasFDerivAt_id v₀).congr_of_eventuallyEq hGF_eq)
  have hcomp2 : (fderiv ℝ (e ∘ er.symm) v₀).comp (fderiv ℝ (er ∘ e.symm) (e (mkMT f (x, s)))) =
      ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
    have her_eq : (er ∘ e.symm) (e (mkMT f (x, s))) = v₀ := by
      rw [Function.comp_apply, show e.symm (e (mkMT f (x, s))) = mkMT f (x, s) from e.left_inv hm]
      exact regChart_apply f φ s hx (mem_timeSlice_self s)
    have hFd' : HasFDerivAt (e ∘ er.symm) (fderiv ℝ (e ∘ er.symm) v₀)
        ((er ∘ e.symm) (e (mkMT f (x, s)))) := her_eq.symm ▸ hFd.hasFDerivAt
    exact (hFd'.comp _ hGd.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq hFG_eq)
  let L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      (fderiv ℝ (e ∘ er.symm) v₀) (fderiv ℝ (er ∘ e.symm) (e (mkMT f (x, s))))
      (fun u => congrFun (congrArg DFunLike.coe hcomp1) u)
      (fun u => congrFun (congrArg DFunLike.coe hcomp2) u)
  exact ⟨L, hFd.hasFDerivAt⟩
/-- Coordinate representation of the suspension vector field in any chart `e`. -/
noncomputable def mtVec (f : S ≃ₜ S)
    (e : OpenPartialHomeomorph (MappingTorus f) (Fin 3 → ℝ)) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  deriv (fun r : ℝ => e (suspensionFlow f r (e.symm v))) 0
lemma hasDerivAt_regChart_flow (f : S ≃ₜ S) (φ : OpenPartialHomeomorph S (Fin 2 → ℝ))
    (s₀ : ℝ) {v : Fin 3 → ℝ} (hv : v ∈ (regChart f φ s₀).target) :
    HasDerivAt (fun r : ℝ => regChart f φ s₀ (suspensionFlow f r ((regChart f φ s₀).symm v)))
      (vec3 0 0 1) 0 := by
  have hx : φ.symm (vec2 (v 0) (v 1)) ∈ φ.source := φ.map_target hv.1
  have ht_ev : ∀ᶠ r in 𝓝 (0 : ℝ), v 2 + r ∈ timeSlice s₀ :=
    (continuousAt_const.add continuousAt_id).eventually
      ((isOpen_timeSlice s₀).mem_nhds (by simpa using hv.2))
  have hbase : HasDerivAt
      (fun r : ℝ => vec3 (v 0) (v 1) (v 2 + r)) (vec3 0 0 1) 0 :=
    hasDerivAt_vec3 (hasDerivAt_const 0 _) (hasDerivAt_const 0 _)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (v 2))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [ht_ev] with r hr
  change regChart f φ s₀ (mkMT f (φ.symm (vec2 (v 0) (v 1)), v 2 + r)) = _
  rw [regChart_apply f φ s₀ hx hr, φ.right_inv hv.1, vec2_zero, vec2_one]
lemma mtVec_regChart (f : S ≃ₜ S) (φ : OpenPartialHomeomorph S (Fin 2 → ℝ)) (s₀ : ℝ)
    {v : Fin 3 → ℝ} (hv : v ∈ (regChart f φ s₀).target) :
    mtVec f (regChart f φ s₀) v = vec3 0 0 1 :=
  (hasDerivAt_regChart_flow f φ s₀ hv).deriv
lemma hasDerivAt_singFlowChart_flow (hf : IsPseudoAnosov f) (q : S) (hq : q ∈ hf.sing)
    (s₀ : ℝ) {v : Fin 3 → ℝ} (hv : v ∈ (singFlowChart hf q hq s₀).target) :
    HasDerivAt
      (fun r : ℝ =>
        singFlowChart hf q hq s₀ (suspensionFlow f r ((singFlowChart hf q hq s₀).symm v)))
      (vec3 (prongVel (hf.prongs q) (Real.log hf.lam) (vComplex v)).re
        (prongVel (hf.prongs q) (Real.log hf.lam) (vComplex v)).im 1) 0 := by
  set ψ := hf.singChart q
  set k := hf.prongs q
  set τ := Real.log hf.lam
  have hk1 : 1 ≤ k := le_trans (by norm_num) (hf.prongs_ge q hq)
  have hk2 : 2 ≤ k := le_trans (by norm_num) (hf.prongs_ge q hq)
  have hzt : prongModel k (-τ * v 2) (vComplex v) ∈ ψ.target := by
    rw [(hf.sing_target q hq).2, Metric.mem_ball, dist_zero_right]
    exact singDelta_flow_lt hf hq s₀ hv.1 hv.2
  have hx : ψ.symm (prongModel k (-τ * v 2) (vComplex v)) ∈ ψ.source := ψ.map_target hzt
  have hd : HasDerivAt (fun r : ℝ => prongModel k (τ * r) (vComplex v))
      (prongVel k τ (vComplex v)) 0 := hasDerivAt_prongModel hk2 τ (vComplex v)
  have hre : HasDerivAt (fun r : ℝ => (prongModel k (τ * r) (vComplex v)).re)
      (prongVel k τ (vComplex v)).re 0 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd)
  have him : HasDerivAt (fun r : ℝ => (prongModel k (τ * r) (vComplex v)).im)
      (prongVel k τ (vComplex v)).im 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd)
  have hbase := hasDerivAt_vec3 hre him (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (v 2))
  have ht_ev : ∀ᶠ r in 𝓝 (0 : ℝ), v 2 + r ∈ timeSlice s₀ :=
    (continuousAt_const.add continuousAt_id).eventually
      ((isOpen_timeSlice s₀).mem_nhds (by simpa using hv.2))
  have hn_ev : ∀ᶠ r in 𝓝 (0 : ℝ), ‖prongModel k (τ * r) (vComplex v)‖ < singDelta hf q s₀ :=
    (continuous_norm.continuousAt.comp hd.continuousAt).eventually
      (isOpen_Iio.mem_nhds (by simpa using hv.1))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [ht_ev, hn_ev] with r hr hnr
  have hflow_eq :
      prongModel k (τ * (v 2 + r)) (ψ (ψ.symm (prongModel k (-τ * v 2) (vComplex v)))) =
        prongModel k (τ * r) (vComplex v) := by
    rw [ψ.right_inv hzt, prongModel_add hk1]
    congr 1; ring
  change singFlowChart hf q hq s₀
      (mkMT f (ψ.symm (prongModel k (-τ * v 2) (vComplex v)), v 2 + r)) = _
  rw [singFlowChart_apply hf q hq s₀ hx hr (hflow_eq.symm ▸ hnr), hflow_eq]
lemma mtVec_singFlowChart (hf : IsPseudoAnosov f) (q : S) (hq : q ∈ hf.sing) (s₀ : ℝ)
    {v : Fin 3 → ℝ} (hv : v ∈ (singFlowChart hf q hq s₀).target) :
    mtVec f (singFlowChart hf q hq s₀) v =
      vec3 (prongVel (hf.prongs q) (Real.log hf.lam) (vComplex v)).re
        (prongVel (hf.prongs q) (Real.log hf.lam) (vComplex v)).im 1 :=
  (hasDerivAt_singFlowChart_flow hf q hq s₀ hv).deriv
lemma generatesFlow_mtVec (hf : IsPseudoAnosov f) :
    GeneratesFlow (mtAtlas hf) (suspensionFlow f) (mtVec f) := by
  intro e he m hm
  have hv : e m ∈ e.target := e.map_source hm
  have hd : HasDerivAt (fun r : ℝ => e (suspensionFlow f r (e.symm (e m))))
      (mtVec f e (e m)) 0 := by
    rcases he with ⟨φ, _, s₀, rfl⟩ | ⟨q, hq, s₀, rfl⟩
    · rw [mtVec_regChart f φ s₀ hv]; exact hasDerivAt_regChart_flow f φ s₀ hv
    · rw [mtVec_singFlowChart hf q hq s₀ hv]; exact hasDerivAt_singFlowChart_flow hf q hq s₀ hv
  simpa only [e.left_inv hm] using hd
lemma isTangentVectorField_mtVec (hf : IsPseudoAnosov f) :
    IsTangentVectorField (mtAtlas hf) (mtVec f) := by
  intro e₁ he₁ e₂ he₂ m ⟨hm₁, hm₂⟩
  have hd₁ : HasDerivAt (fun r : ℝ => e₁ (suspensionFlow f r m)) (mtVec f e₁ (e₁ m)) 0 :=
    generatesFlow_mtVec hf e₁ he₁ m hm₁
  have hd₂ : HasDerivAt (fun r : ℝ => e₂ (suspensionFlow f r m)) (mtVec f e₂ (e₂ m)) 0 :=
    generatesFlow_mtVec hf e₂ he₂ m hm₂
  have htr : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ m) :=
    (overlap_mtAtlas hf he₁ he₂
      ⟨e₁.map_source hm₁, by simpa [e₁.left_inv hm₁] using hm₂⟩).differentiableAt (by simp)
  have hflow0 : suspensionFlow f 0 m = m := by
    obtain ⟨⟨x, s⟩, rfl⟩ := Quotient.exists_rep m
    change mkMT f (x, s + 0) = mkMT f (x, s); rw [add_zero]
  have hcont_flow : ContinuousAt (fun r : ℝ => suspensionFlow f r m) 0 := by
    obtain ⟨⟨x, s⟩, rfl⟩ := Quotient.exists_rep m
    exact (continuous_mkMT f).continuousAt.comp
      (continuousAt_const.prodMk (continuousAt_const.add continuousAt_id))
  have hcomp : HasDerivAt (fun r : ℝ => (e₂ ∘ e₁.symm) (e₁ (suspensionFlow f r m)))
      (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ m) (mtVec f e₁ (e₁ m))) 0 := by
    have htr' : HasFDerivAt (e₂ ∘ e₁.symm) (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ m))
        (e₁ (suspensionFlow f 0 m)) := hflow0.symm ▸ htr.hasFDerivAt
    exact htr'.comp_hasDerivAt 0 hd₁
  have heq : (fun r : ℝ => (e₂ ∘ e₁.symm) (e₁ (suspensionFlow f r m))) =ᶠ[𝓝 0]
      fun r : ℝ => e₂ (suspensionFlow f r m) := by
    have hm0 : suspensionFlow f 0 m ∈ e₁.source := by rwa [hflow0]
    filter_upwards [hcont_flow.eventually (e₁.open_source.mem_nhds hm0)] with r hr
    simp only [Function.comp_apply, e₁.left_inv hr]
  exact hd₂.unique (hcomp.congr_of_eventuallyEq heq.symm)
end Atlas
/-! ### Section 3: Global `W^{2, 1}` regularity of `prongVel` via Euler homogeneity and cutoff -/
lemma tsupport_coordPartial_subset (i : Fin 3) (φ : (Fin 3 → ℝ) → ℝ) :
    tsupport (coordPartial i φ) ⊆ tsupport φ :=
  closure_minimal (fun u hu => by
    have hfne : fderiv ℝ φ u ≠ 0 := fun hf0 =>
      (Function.mem_support.mp hu) (by simp [coordPartial, hf0])
    exact tsupport_fderiv_subset ℝ (f := φ) (subset_tsupport _ (Function.mem_support.mpr hfne)))
    (isClosed_tsupport φ)
lemma hasCompactSupport_coordPartial (i : Fin 3) {φ : (Fin 3 → ℝ) → ℝ}
    (hsupp : HasCompactSupport φ) : HasCompactSupport (coordPartial i φ) :=
  HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
    (subset_trans (subset_tsupport _) (tsupport_coordPartial_subset i φ))
lemma integral_coordPartial_eq_zero (i : Fin 3) {Φ : (Fin 3 → ℝ) → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hsupp : HasCompactSupport Φ) :
    (∫ v : Fin 3 → ℝ, coordPartial i Φ v) = 0 := by
  have hpart_cont : Continuous (coordPartial i Φ) :=
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpart_supp : HasCompactSupport (coordPartial i Φ) :=
    hasCompactSupport_coordPartial i hsupp
  have hint : Integrable (coordPartial i Φ) volume :=
    hpart_cont.integrable_of_hasCompactSupport hpart_supp
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  rw [← hmp.integral_comp' (g := coordPartial i Φ)]
  have hint_prod : Integrable (coordPartial i Φ ∘ e.symm) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hint
  change (∫ z : ℝ × (Fin 2 → ℝ), (coordPartial i Φ ∘ e.symm) z ∂(volume.prod volume)) = 0
  rw [integral_prod_symm _ hint_prod]
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ) |>.mp
    hsupp.isCompact.isBounded
  set B : ℝ := max R 0 + 1
  have hB : 0 < B := by positivity
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w : Fin 2 → ℝ => ?_)
  let g : ℝ → ℝ := fun t => Φ (e.symm (t, w))
  have hei : ∀ s : ℝ, e.symm (s, w) i = s :=
    fun s => @Fin.insertNth_apply_same _ (fun _ : Fin 3 => ℝ) i s w
  have hej : ∀ (s : ℝ) (k : Fin 2), e.symm (s, w) (i.succAbove k) = w k :=
    fun s k => @Fin.insertNth_apply_succAbove _ (fun _ : Fin 3 => ℝ) i s w k
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ => e.symm (s, w)) (Pi.single i 1) t := fun t => by
    rw [hasDerivAt_pi]; intro j
    by_cases hji : j = i
    · subst hji; rw [Pi.single_eq_same]
      exact (hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall fun s => hei s)
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      rw [Pi.single_eq_of_ne hji]
      exact (hasDerivAt_const t (w k)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => hej s k)
  have hgd : ∀ t : ℝ, HasDerivAt g (coordPartial i Φ (e.symm (t, w))) t := fun t =>
    (hΦ.differentiable one_ne_zero (e.symm (t, w))).hasFDerivAt.comp_hasDerivAt t (hlin t)
  have hg_zero : ∀ t : ℝ, B ≤ |t| → g t = 0 := by
    intro t ht
    by_contra hne
    have hball : e.symm (t, w) ∈ Metric.closedBall (0 : Fin 3 → ℝ) R :=
      hR (subset_tsupport Φ (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hti : |t| ≤ R := by
      have h1 := le_trans (norm_le_pi_norm (e.symm (t, w)) i) hball
      rwa [hei t, Real.norm_eq_abs] at h1
    linarith [le_max_left R 0]
  have hd_zero : ∀ t : ℝ, t ∉ Ioc (-B) B → coordPartial i Φ (e.symm (t, w)) = 0 := by
    intro t ht
    have hbt : B ≤ |t| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (lt_trans hB h2)]; exact le_of_lt h2
    by_contra hne
    have hmem : e.symm (t, w) ∈ tsupport (coordPartial i Φ) :=
      subset_tsupport _ (Function.mem_support.mpr hne)
    have hmem' : e.symm (t, w) ∈ tsupport Φ :=
      tsupport_coordPartial_subset i Φ hmem
    have hball := hR hmem'
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hti : |t| ≤ R := by
      have h1 := le_trans (norm_le_pi_norm (e.symm (t, w)) i) hball
      rwa [hei t, Real.norm_eq_abs] at h1
    linarith [le_max_left R 0]
  have hrestr : (∫ t : ℝ, coordPartial i Φ (e.symm (t, w))) =
      ∫ t in Ioc (-B) B, coordPartial i Φ (e.symm (t, w)) := by
    symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero hd_zero
  change (∫ t : ℝ, coordPartial i Φ (e.symm (t, w))) = 0
  rw [hrestr, ← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
  have hes_cont : Continuous (fun t : ℝ => e.symm (t, w)) :=
    continuous_iff_continuousAt.mpr fun t => (hlin t).continuousAt
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgd t)
    ((hpart_cont.comp hes_cont).intervalIntegrable (-B) B)
  rw [hsub, hg_zero B (by rw [abs_of_pos hB]), hg_zero (-B) (by rw [abs_neg, abs_of_pos hB]),
    sub_self]
noncomputable def r2 (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
lemma r2_nonneg (v : Fin 3 → ℝ) : 0 ≤ r2 v := Real.sqrt_nonneg _
lemma r2_eq_norm_vComplex (v : Fin 3 → ℝ) : r2 v = ‖vComplex v‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [r2, sq]
lemma r2_eq_zero_iff (v : Fin 3 → ℝ) : r2 v = 0 ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [r2_eq_norm_vComplex, norm_eq_zero]
  constructor
  · intro h; exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  · rintro ⟨h0, h1⟩; apply Complex.ext <;> simp [h0, h1]
lemma abs_le_r2_zero (v : Fin 3 → ℝ) : |v 0| ≤ r2 v := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 1)])
lemma abs_le_r2_one (v : Fin 3 → ℝ) : |v 1| ≤ r2 v := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 0)])
lemma contDiffAt_r2 {v : Fin 3 → ℝ} (hv : r2 v ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) r2 v := by
  have hne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h => hv (by simp [r2, h])
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Fin 3 → ℝ => w 0) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Fin 3 → ℝ => w 1) v :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffAt
  exact ((h0.pow 2).add (h1.pow 2)).sqrt hne
lemma volume_cyl_le (a R : ℝ) (_ha : 0 ≤ a) (_hR : 0 ≤ R) :
    volume {v : Fin 3 → ℝ | r2 v ≤ a ∧ |v 2| ≤ R} ≤ ENNReal.ofReal (8 * a ^ 2 * R) := by
  let box : Set (Fin 3 → ℝ) := univ.pi fun i : Fin 3 =>
    if i = 2 then Icc (-R) R else Icc (-a) a
  have hsub : {v : Fin 3 → ℝ | r2 v ≤ a ∧ |v 2| ≤ R} ⊆ box := by
    intro v ⟨hr, h2⟩ i _; fin_cases i
    · exact abs_le.mp (le_trans (abs_le_r2_zero v) hr)
    · exact abs_le.mp (le_trans (abs_le_r2_one v) hr)
    · exact abs_le.mp h2
  calc volume {v : Fin 3 → ℝ | r2 v ≤ a ∧ |v 2| ≤ R}
      ≤ volume box := measure_mono hsub
    _ = ∏ i : Fin 3, volume (if i = 2 then Icc (-R) R else Icc (-a) a) := volume_pi_pi _
    _ = ENNReal.ofReal (8 * a ^ 2 * R) := by
        rw [Fin.prod_univ_three]
        have h02 : (0 : Fin 3) ≠ 2 := fun h => by have := congrArg Fin.val h; norm_num at this
        have h12 : (1 : Fin 3) ≠ 2 := fun h => by have := congrArg Fin.val h; norm_num at this
        simp only [h02, h12, ↓reduceIte, Real.volume_Icc]
        rw [← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by linarith))]
        congr 1; ring
lemma volume_axis_zero : volume {v : Fin 3 → ℝ | r2 v = 0} = 0 := by
  have hcov : {v : Fin 3 → ℝ | r2 v = 0} =
      ⋃ N : ℕ, {v : Fin 3 → ℝ | r2 v = 0 ∧ |v 2| ≤ (N : ℝ)} := by
    ext v; simp only [mem_iUnion]
    exact ⟨fun h => let ⟨N, hN⟩ := exists_nat_ge |v 2|; ⟨N, h, hN⟩, fun ⟨_, h, _⟩ => h⟩
  rw [hcov, measure_iUnion_null_iff]; intro N
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) bot_le
  simp only [zero_add]
  by_cases hN : N = 0
  · subst hN; simp only [Nat.cast_zero]
    calc volume {v : Fin 3 → ℝ | r2 v = 0 ∧ |v 2| ≤ 0}
        ≤ volume {v : Fin 3 → ℝ | r2 v ≤ 0 ∧ |v 2| ≤ 0} :=
            measure_mono fun _ h => ⟨le_of_eq h.1, h.2⟩
      _ ≤ ENNReal.ofReal (8 * 0 ^ 2 * 0) := volume_cyl_le 0 0 le_rfl le_rfl
      _ = 0 := by simp
      _ ≤ ε := bot_le
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    set δ' : ℝ := min 1 ((ε.toReal) / (16 * (N : ℝ)))
    by_cases hεt : ε = ⊤
    · simp [hεt]
    · have hεr : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hεt
      set a : ℝ := Real.sqrt (ε.toReal / (8 * (N : ℝ)))
      have ha : 0 ≤ a := Real.sqrt_nonneg _
      calc volume {v : Fin 3 → ℝ | r2 v = 0 ∧ |v 2| ≤ (N : ℝ)}
          ≤ volume {v : Fin 3 → ℝ | r2 v ≤ a ∧ |v 2| ≤ (N : ℝ)} :=
              measure_mono fun _ h => ⟨h.1 ▸ ha, h.2⟩
        _ ≤ ENNReal.ofReal (8 * a ^ 2 * (N : ℝ)) := volume_cyl_le a N ha (le_of_lt hNpos)
        _ = ε := by
            have hsq : a ^ 2 = ε.toReal / (8 * (N : ℝ)) :=
              Real.sq_sqrt (div_nonneg (le_of_lt hεr) (by positivity))
            rw [hsq]
            have : 8 * (ε.toReal / (8 * (N : ℝ))) * (N : ℝ) = ε.toReal := by
              field_simp [ne_of_gt hNpos]
            rw [this, ENNReal.ofReal_toReal hεt]
noncomputable def bump1 : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩
noncomputable def radialCut (ε : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  1 - bump1 (r2 v / ε)
lemma radialCut_zero_of_lt {ε : ℝ} (hε : 0 < ε) {v : Fin 3 → ℝ} (hv : r2 v < ε) :
    radialCut ε v = 0 := by
  have h1 : r2 v / ε ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (r2_nonneg v) (le_of_lt hε))]
    exact le_of_lt ((div_lt_one hε).mpr hv)
  simp [radialCut, bump1.one_of_mem_closedBall h1]
lemma radialCut_one_of_le {ε : ℝ} (hε : 0 < ε) {v : Fin 3 → ℝ} (hv : 2 * ε ≤ r2 v) :
    radialCut ε v = 1 := by
  have h2 : (2 : ℝ) ≤ dist (r2 v / ε) 0 := by
    rw [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (r2_nonneg v) (le_of_lt hε)), le_div_iff₀ hε]
    exact hv
  simp [radialCut, bump1.zero_of_le_dist h2]
lemma radialCut_mem_Icc (ε : ℝ) (v : Fin 3 → ℝ) :
    0 ≤ radialCut ε v ∧ radialCut ε v ≤ 1 :=
  ⟨sub_nonneg.mpr bump1.le_one, sub_le_self 1 bump1.nonneg⟩
lemma contDiff_radialCut {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (radialCut ε) := by
  rw [contDiff_iff_contDiffAt]; intro v
  by_cases hv : r2 v = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hcont : Continuous r2 := by
      unfold r2; exact (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
    filter_upwards [hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (hv ▸ hε))] with w hw
    exact radialCut_zero_of_lt hε hw
  · exact contDiffAt_const.sub
      ((bump1.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp v ((contDiffAt_r2 hv).div_const ε))
lemma abs_coordPartial_radialCut_le {M : ℝ} (hM : ∀ t : ℝ, |deriv bump1 t| ≤ M) (hM0 : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) (j : Fin 3) (v : Fin 3 → ℝ) :
    |coordPartial j (radialCut ε) v| ≤ M / ε := by
  by_cases hv : r2 v = 0
  · have hzero : radialCut ε =ᶠ[𝓝 v] fun _ => 0 := by
      have hcont : Continuous r2 :=
        (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
      filter_upwards [hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (hv ▸ hε))] with w hw
      exact radialCut_zero_of_lt hε hw
    have : coordPartial j (radialCut ε) v = 0 := by
      unfold coordPartial; rw [hzero.fderiv_eq]; simp
    rw [this, abs_zero]; exact div_nonneg hM0 (le_of_lt hε)
  · have hrpos : 0 < r2 v := lt_of_le_of_ne (r2_nonneg v) (Ne.symm hv)
    have hsq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra h; push Not at h
      exact hv (by simp [r2, le_antisymm h (by positivity)])
    have hgd : HasDerivAt (fun s : ℝ => radialCut ε (Function.update v j s))
        (coordPartial j (radialCut ε) v) (v j) := by
      have hlin : HasDerivAt (fun s : ℝ => Function.update v j s) (Pi.single j 1) (v j) := by
        rw [hasDerivAt_pi]; intro i
        by_cases hij : i = j
        · subst hij
          rw [Pi.single_eq_same]
          exact (hasDerivAt_id (v i)).congr_of_eventuallyEq
            (Eventually.of_forall fun s => Function.update_self i s v)
        · simpa only [Function.update_of_ne hij, Pi.single_eq_of_ne hij] using
            hasDerivAt_const (v j) (v i)
      have hv_eq : Function.update v j (v j) = v := Function.update_eq_self j v
      have hrf : HasFDerivAt (radialCut ε) (fderiv ℝ (radialCut ε) v) (Function.update v j (v j)) :=
        hv_eq.symm ▸ ((contDiff_radialCut hε).differentiable (by simp) v).hasFDerivAt
      exact hrf.comp_hasDerivAt (v j) hlin
    fin_cases j
    · have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + v 1 ^ 2) (2 * v 0) (v 0) := by
        simpa using ((hasDerivAt_pow 2 (v 0)).add_const (v 1 ^ 2))
      have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (s ^ 2 + v 1 ^ 2) / ε)
          (v 0 / (r2 v * ε)) (v 0) := by
        have hs := (h1.sqrt (ne_of_gt hsq_pos)).div_const ε
        refine hs.congr_deriv ?_
        change 2 * v 0 / (2 * r2 v) / ε = v 0 / (r2 v * ε)
        field_simp [ne_of_gt hrpos]
      have h3 : HasDerivAt (fun s : ℝ => 1 - bump1 (Real.sqrt (s ^ 2 + v 1 ^ 2) / ε))
          (-(deriv bump1 (r2 v / ε) * (v 0 / (r2 v * ε)))) (v 0) := by
        exact (((bump1.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
          (v 0) h2).const_sub 1
      have h3' : HasDerivAt (fun s : ℝ => radialCut ε (Function.update v 0 s))
          (-(deriv bump1 (r2 v / ε) * (v 0 / (r2 v * ε)))) (v 0) := by
        simpa [radialCut, r2] using h3
      rw [hgd.unique h3', abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos hrpos, abs_of_pos hε]
      calc |deriv bump1 (r2 v / ε)| * (|v 0| / (r2 v * ε))
          ≤ M * (r2 v / (r2 v * ε)) :=
            mul_le_mul (hM _) (div_le_div_of_nonneg_right (abs_le_r2_zero v) (by positivity))
              (by positivity) hM0
        _ = M / ε := by field_simp [ne_of_gt hrpos]
    · have h1 : HasDerivAt (fun s : ℝ => v 0 ^ 2 + s ^ 2) (2 * v 1) (v 1) := by
        simpa using ((hasDerivAt_pow 2 (v 1)).const_add (v 0 ^ 2))
      have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (v 0 ^ 2 + s ^ 2) / ε)
          (v 1 / (r2 v * ε)) (v 1) := by
        have hs := (h1.sqrt (ne_of_gt hsq_pos)).div_const ε
        refine hs.congr_deriv ?_
        change 2 * v 1 / (2 * r2 v) / ε = v 1 / (r2 v * ε)
        field_simp [ne_of_gt hrpos]
      have h3 : HasDerivAt (fun s : ℝ => 1 - bump1 (Real.sqrt (v 0 ^ 2 + s ^ 2) / ε))
          (-(deriv bump1 (r2 v / ε) * (v 1 / (r2 v * ε)))) (v 1) := by
        exact (((bump1.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
          (v 1) h2).const_sub 1
      have h3' : HasDerivAt (fun s : ℝ => radialCut ε (Function.update v 1 s))
          (-(deriv bump1 (r2 v / ε) * (v 1 / (r2 v * ε)))) (v 1) := by
        simpa [radialCut, r2] using h3
      rw [hgd.unique h3', abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos hrpos, abs_of_pos hε]
      calc |deriv bump1 (r2 v / ε)| * (|v 1| / (r2 v * ε))
          ≤ M * (r2 v / (r2 v * ε)) :=
            mul_le_mul (hM _) (div_le_div_of_nonneg_right (abs_le_r2_one v) (by positivity))
              (by positivity) hM0
        _ = M / ε := by field_simp [ne_of_gt hrpos]
    · have h3' : HasDerivAt (fun s : ℝ => radialCut ε (Function.update v 2 s)) 0 (v 2) := by
        have : (fun s : ℝ => radialCut ε (Function.update v 2 s)) = fun _ => radialCut ε v := by
          funext s; simp [radialCut, r2]
        rw [this]; exact hasDerivAt_const _ _
      rw [hgd.unique h3', abs_zero]; exact div_nonneg hM0 (le_of_lt hε)
lemma coordPartial_radialCut_zero_of_lt {ε : ℝ} (hε : 0 < ε) (j : Fin 3) {v : Fin 3 → ℝ}
    (hv : 2 * ε < r2 v) : coordPartial j (radialCut ε) v = 0 := by
  have hcont : Continuous r2 :=
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
  have hone : radialCut ε =ᶠ[𝓝 v] fun _ => 1 := by
    filter_upwards [hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hv)] with w hw
    exact radialCut_one_of_le hε (le_of_lt hw)
  unfold coordPartial; rw [hone.fderiv_eq]; simp
/-- Integration by parts on `U` for a function smooth off `{r2 = 0}` and bounded on `U`. -/
lemma ibp_off_axis {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {w dw : (Fin 3 → ℝ) → ℝ} (j : Fin 3)
    (hsmooth : ∀ v : Fin 3 → ℝ, r2 v ≠ 0 → ContDiffAt ℝ 1 w v)
    (hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ U, |w v| ≤ B)
    (hdw_eq : ∀ v : Fin 3 → ℝ, r2 v ≠ 0 → dw v = coordPartial j w v)
    (hdw_int : Integrable dw (volume.restrict U))
    {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : HasCompactSupport ψ)
    (htsupp : tsupport ψ ⊆ U) :
    (∫ v in U, w v * coordPartial j ψ v) = -(∫ v in U, dw v * ψ v) := by
  obtain ⟨B, hB0, hB⟩ := hbd
  have hcont_d : Continuous (deriv bump1) :=
    (bump1.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (bump1.hasCompactSupport.deriv.isCompact.image hcont_d.abs).bddAbove
  set M' := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hM' : ∀ t : ℝ, |deriv bump1 t| ≤ M' := fun t => by
    by_cases ht : t ∈ tsupport (deriv bump1)
    · exact le_trans (hM ⟨t, ht, rfl⟩) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]; exact hM'0
  obtain ⟨Cψ, hCψ⟩ := (hsupp.isCompact.image hψ.continuous.abs).bddAbove
  set P := max Cψ 0
  have hP0 : 0 ≤ P := le_max_right _ _
  have hP : ∀ v : Fin 3 → ℝ, |ψ v| ≤ P := fun v => by
    by_cases hv : v ∈ tsupport ψ
    · exact le_trans (hCψ ⟨v, hv, rfl⟩) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hv, abs_zero]; exact hP0
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ) |>.mp
    hsupp.isCompact.isBounded
  set R := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_v2 : ∀ v : Fin 3 → ℝ, R < |v 2| → ψ v = 0 := fun v hv => by
    by_contra hne
    have hb := hR₀ (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h2 : |v 2| ≤ R₀ := by simpa using le_trans (norm_le_pi_norm v 2) hb
    linarith [le_max_left R₀ 1]
  have hstep : ∀ ε : ℝ, 0 < ε →
      |(∫ v in U, radialCut ε v * (w v * coordPartial j ψ v)) +
        (∫ v in U, radialCut ε v * (dw v * ψ v))| ≤
        B * M' * P * (32 * R) * ε := by
    intro ε hε
    let Φ : (Fin 3 → ℝ) → ℝ := fun v => radialCut ε v * ψ v * w v
    have hΦ_smooth : ContDiff ℝ 1 Φ := by
      rw [contDiff_iff_contDiffAt]; intro v
      by_cases hv : r2 v = 0
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have hcont : Continuous r2 :=
          (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
        filter_upwards [hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (hv ▸ hε))] with u hu
        simp [Φ, radialCut_zero_of_lt hε hu]
      · exact ((((contDiff_radialCut hε).contDiffAt.of_le (by simp)).mul
          (hψ.contDiffAt.of_le (by simp))).mul (hsmooth v hv))
    have hΦ_supp : HasCompactSupport Φ :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun v hv =>
        subset_tsupport ψ fun h0 => hv (by simp [Φ, h0])
    have hzero := integral_coordPartial_eq_zero j hΦ_smooth hΦ_supp
    have hleib : ∀ v : Fin 3 → ℝ, r2 v ≠ 0 →
        coordPartial j Φ v =
          coordPartial j (radialCut ε) v * (w v * ψ v) +
            radialCut ε v * (w v * coordPartial j ψ v) +
            radialCut ε v * (dw v * ψ v) := by
      intro v hv
      have hd1 : DifferentiableAt ℝ (radialCut ε) v :=
        (contDiff_radialCut hε).differentiable (by simp) v
      have hd2 : DifferentiableAt ℝ ψ v := hψ.differentiable (by simp) v
      have hd3 : DifferentiableAt ℝ w v := (hsmooth v hv).differentiableAt one_ne_zero
      have h123 : HasFDerivAt Φ _ v := (hd1.hasFDerivAt.mul hd2.hasFDerivAt).mul hd3.hasFDerivAt
      unfold coordPartial
      rw [h123.fderiv, hdw_eq v hv]
      simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, coordPartial]
      ring
    have hrestr : (∫ v in U, coordPartial j Φ v) = 0 := by
      rw [← hzero]; apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv
      by_contra hne
      have hm1 : v ∈ tsupport (coordPartial j Φ) := subset_tsupport _ (Function.mem_support.mpr hne)
      have hm2 : v ∈ tsupport Φ := tsupport_coordPartial_subset j Φ hm1
      have hm3 : v ∈ tsupport ψ :=
        closure_mono (fun u (hu : Φ u ≠ 0) => show ψ u ≠ 0 from fun h0 => hu (by simp [Φ, h0])) hm2
      exact hv (htsupp hm3)
    have hae_ne : ∀ᵐ v ∂(volume.restrict U), r2 v ≠ 0 :=
      ae_restrict_of_ae (by
        rw [ae_iff]; simpa only [Classical.not_not] using volume_axis_zero)
    have hwaes : AEStronglyMeasurable w (volume.restrict U) := by
      have hcw : ContinuousOn w {v | r2 v ≠ 0} := fun v hv =>
        (hsmooth v hv).continuousAt.continuousWithinAt
      have hopen : IsOpen {v : Fin 3 → ℝ | r2 v ≠ 0} :=
        isOpen_ne.preimage (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
      have h1 : AEStronglyMeasurable w (volume.restrict {v | r2 v ≠ 0}) :=
        hcw.aestronglyMeasurable hopen.measurableSet
      have h2 : AEStronglyMeasurable w volume := by
        refine ((aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr h1).congr ?_
        have hae0 : ∀ᵐ v ∂volume, r2 v ≠ 0 := by
          rw [ae_iff]; simpa only [Classical.not_not] using volume_axis_zero
        filter_upwards [hae0] with v hv
        exact Set.indicator_of_mem hv w
      exact h2.restrict
    let t1 : (Fin 3 → ℝ) → ℝ := fun v => coordPartial j (radialCut ε) v * (w v * ψ v)
    let t2 : (Fin 3 → ℝ) → ℝ := fun v => radialCut ε v * (w v * coordPartial j ψ v)
    let t3 : (Fin 3 → ℝ) → ℝ := fun v => radialCut ε v * (dw v * ψ v)
    have hdψ_cont : Continuous (coordPartial j ψ) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdψ_supp : HasCompactSupport (coordPartial j ψ) :=
      hasCompactSupport_coordPartial j hsupp
    have hdψ_int : Integrable (coordPartial j ψ) (volume.restrict U) :=
      (hdψ_cont.integrable_of_hasCompactSupport hdψ_supp).restrict
    have hψ_int : Integrable ψ (volume.restrict U) :=
      (hψ.continuous.integrable_of_hasCompactSupport hsupp).restrict
    have hrc_cont : Continuous (radialCut ε) := (contDiff_radialCut hε).continuous
    have hdrc_cont : Continuous (coordPartial j (radialCut ε)) :=
      ((contDiff_radialCut hε).continuous_fderiv (by simp)).clm_apply continuous_const
    have ht1_int : Integrable t1 (volume.restrict U) := by
      refine (hψ_int.norm.const_mul ((M' / ε) * B)).mono'
        (hdrc_cont.aestronglyMeasurable.restrict.mul
          (hwaes.mul hψ.continuous.aestronglyMeasurable.restrict))
        (Eventually.of_forall fun v => ?_)
      by_cases hvU : v ∈ U
      · simp only [t1, Real.norm_eq_abs, abs_mul]
        calc |coordPartial j (radialCut ε) v| * (|w v| * |ψ v|)
            ≤ (M' / ε) * (B * |ψ v|) :=
              mul_le_mul (abs_coordPartial_radialCut_le hM' hM'0 hε j v)
                (mul_le_mul_of_nonneg_right (hB v hvU) (abs_nonneg _))
                (by positivity) (div_nonneg hM'0 (le_of_lt hε))
          _ = M' / ε * B * |ψ v| := by rw [mul_assoc]
      · have hψ0 : ψ v = 0 := image_eq_zero_of_notMem_tsupport fun hm => hvU (htsupp hm)
        simp [t1, hψ0]
    have ht2_int : Integrable t2 (volume.restrict U) := by
      refine (hdψ_int.norm.const_mul B).mono'
        (hrc_cont.aestronglyMeasurable.restrict.mul
          (hwaes.mul hdψ_cont.aestronglyMeasurable.restrict)) (Eventually.of_forall fun v => ?_)
      by_cases hvU : v ∈ U
      · simp only [t2, Real.norm_eq_abs, abs_mul]
        have hrc := radialCut_mem_Icc ε v
        rw [abs_of_nonneg hrc.1]
        calc radialCut ε v * (|w v| * |coordPartial j ψ v|)
            ≤ 1 * (B * |coordPartial j ψ v|) :=
              mul_le_mul hrc.2 (mul_le_mul_of_nonneg_right (hB v hvU) (abs_nonneg _))
                (by positivity) zero_le_one
          _ = B * |coordPartial j ψ v| := one_mul _
      · have hd0 : coordPartial j ψ v = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hvU (htsupp (tsupport_coordPartial_subset j ψ hm))
        simp [t2, hd0]
    have ht3_int : Integrable t3 (volume.restrict U) := by
      refine (hdw_int.norm.const_mul P).mono'
        (hrc_cont.aestronglyMeasurable.restrict.mul
          (hdw_int.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable.restrict))
        (Eventually.of_forall fun v => ?_)
      simp only [t3, Real.norm_eq_abs, abs_mul]
      have hrc := radialCut_mem_Icc ε v
      rw [abs_of_nonneg hrc.1]
      calc radialCut ε v * (|dw v| * |ψ v|)
          ≤ 1 * (|dw v| * P) :=
            mul_le_mul hrc.2 (mul_le_mul_of_nonneg_left (hP v) (abs_nonneg _))
              (by positivity) zero_le_one
        _ = P * |dw v| := by ring
    have hsum : (∫ v in U, t1 v) + (∫ v in U, t2 v) + (∫ v in U, t3 v) = 0 := by
      have h12 : (∫ v in U, t1 v) + (∫ v in U, t2 v) = ∫ v in U, t1 v + t2 v :=
        (integral_add ht1_int ht2_int).symm
      have h123 : (∫ v in U, t1 v + t2 v) + (∫ v in U, t3 v) =
          ∫ v in U, (t1 v + t2 v) + t3 v := by
        simpa only [Pi.add_apply] using (integral_add (ht1_int.add ht2_int) ht3_int).symm
      rw [h12, h123]
      have : (∫ v in U, (t1 v + t2 v) + t3 v) = ∫ v in U, coordPartial j Φ v :=
        integral_congr_ae (by filter_upwards [hae_ne] with v hv; exact (hleib v hv).symm)
      rw [this, hrestr]
    have heq_neg : (∫ v in U, t2 v) + (∫ v in U, t3 v) = -(∫ v in U, t1 v) := by linarith
    rw [heq_neg, abs_neg]
    let cyl : Set (Fin 3 → ℝ) := {v : Fin 3 → ℝ | r2 v ≤ 2 * ε ∧ |v 2| ≤ R}
    have hmcyl : MeasurableSet cyl :=
      (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
        continuous_const).measurableSet.inter
        (isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const).measurableSet
    have hvol : (volume (U ∩ cyl)).toReal ≤ 32 * R * ε ^ 2 := by
      have hle : volume (U ∩ cyl) ≤ ENNReal.ofReal (8 * (2 * ε) ^ 2 * R) :=
        le_trans (measure_mono inter_subset_right)
          (volume_cyl_le (2 * ε) R (by positivity) (le_of_lt hRpos))
      have hnn : 0 ≤ 32 * R * ε ^ 2 := by positivity
      have heq_r : 8 * (2 * ε) ^ 2 * R = 32 * R * ε ^ 2 := by ring
      rw [heq_r] at hle
      exact (ENNReal.toReal_le_of_le_ofReal hnn hle)
    calc |∫ v in U, t1 v|
        ≤ ∫ v in U, ‖t1 v‖ := norm_integral_le_integral_norm t1
      _ = ∫ v in U ∩ cyl, ‖t1 v‖ := by
          rw [inter_comm, ← Measure.restrict_restrict hmcyl]
          symm; apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro v hv
          change ¬ (r2 v ≤ 2 * ε ∧ |v 2| ≤ R) at hv
          rw [not_and_or, not_le, not_le] at hv
          rcases hv with h1 | h2
          · simp [t1, coordPartial_radialCut_zero_of_lt hε j h1]
          · simp [t1, hψ_v2 v h2]
      _ ≤ ∫ _ in U ∩ cyl, (M' / ε) * B * P := by
          refine setIntegral_mono_on
            (ht1_int.norm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
            (integrableOn_const (lt_of_le_of_lt
              (le_trans (measure_mono inter_subset_right)
                (volume_cyl_le (2 * ε) R (by positivity) (le_of_lt hRpos)))
              ENNReal.ofReal_lt_top).ne)
            (hU.measurableSet.inter hmcyl) ?_
          intro v ⟨hvU, _⟩
          simp only [t1, Real.norm_eq_abs, abs_mul, mul_assoc]
          exact mul_le_mul (abs_coordPartial_radialCut_le hM' hM'0 hε j v)
            (mul_le_mul (hB v hvU) (hP v) (abs_nonneg _) hB0)
            (by positivity) (div_nonneg hM'0 (le_of_lt hε))
      _ = (volume (U ∩ cyl)).toReal * ((M' / ε) * B * P) := by
          simp [Measure.real, mul_comm]
      _ ≤ (32 * R * ε ^ 2) * ((M' / ε) * B * P) :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = B * M' * P * (32 * R) * ε := by field_simp [ne_of_gt hε]
  let εs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεs_pos : ∀ n : ℕ, 0 < εs n := fun n => by simp only [εs]; positivity
  have hεs_lim : Tendsto εs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hae_ne : ∀ᵐ v ∂(volume.restrict U), r2 v ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simpa only [Classical.not_not] using volume_axis_zero)
  have hrc_lim : ∀ v : Fin 3 → ℝ, r2 v ≠ 0 → Tendsto (fun n => radialCut (εs n) v) atTop (𝓝 1) := by
    intro v hv
    have hrp : 0 < r2 v := lt_of_le_of_ne (r2_nonneg v) (Ne.symm hv)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hεs_lim.eventually (isOpen_Iio.mem_nhds (half_pos hrp))] with n hn
    exact (radialCut_one_of_le (hεs_pos n) (by linarith [show εs n < r2 v / 2 from hn])).symm
  have hdψ_cont : Continuous (coordPartial j ψ) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψ_int : Integrable (coordPartial j ψ) (volume.restrict U) :=
    (hdψ_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial j hsupp)).restrict
  have hwaes : AEStronglyMeasurable w (volume.restrict U) := by
    have hcw : ContinuousOn w {v | r2 v ≠ 0} := fun v hv =>
      (hsmooth v hv).continuousAt.continuousWithinAt
    have hopen : IsOpen {v : Fin 3 → ℝ | r2 v ≠ 0} :=
      isOpen_ne.preimage (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
    have h2 : AEStronglyMeasurable w volume := by
      refine ((aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
        (hcw.aestronglyMeasurable hopen.measurableSet)).congr ?_
      have hae0 : ∀ᵐ v ∂volume, r2 v ≠ 0 := by
        rw [ae_iff]; simpa only [Classical.not_not] using volume_axis_zero
      filter_upwards [hae0] with v hv
      exact Set.indicator_of_mem hv w
    exact h2.restrict
  have hlim1 : Tendsto (fun n => ∫ v in U, radialCut (εs n) v * (w v * coordPartial j ψ v))
      atTop (𝓝 (∫ v in U, w v * coordPartial j ψ v)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => B * |coordPartial j ψ v|)
      (fun n => ((contDiff_radialCut (hεs_pos n)).continuous.aestronglyMeasurable.restrict).mul
        (hwaes.mul hdψ_cont.aestronglyMeasurable.restrict))
      (hdψ_int.norm.const_mul B) (fun n => Eventually.of_forall fun v => ?_) ?_
    · by_cases hvU : v ∈ U
      · simp only [Real.norm_eq_abs, abs_mul]
        have hrc := radialCut_mem_Icc (εs n) v
        rw [abs_of_nonneg hrc.1]
        calc radialCut (εs n) v * (|w v| * |coordPartial j ψ v|)
            ≤ 1 * (B * |coordPartial j ψ v|) :=
              mul_le_mul hrc.2 (mul_le_mul_of_nonneg_right (hB v hvU) (abs_nonneg _))
                (by positivity) zero_le_one
          _ = B * |coordPartial j ψ v| := one_mul _
      · have hd0 : coordPartial j ψ v = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hvU (htsupp (tsupport_coordPartial_subset j ψ hm))
        simp [hd0]
    · filter_upwards [hae_ne] with v hv
      simpa using (hrc_lim v hv).mul_const (w v * coordPartial j ψ v)
  have hlim2 : Tendsto (fun n => ∫ v in U, radialCut (εs n) v * (dw v * ψ v))
      atTop (𝓝 (∫ v in U, dw v * ψ v)) := by
    refine tendsto_integral_of_dominated_convergence (fun v => P * |dw v|)
      (fun n => ((contDiff_radialCut (hεs_pos n)).continuous.aestronglyMeasurable.restrict).mul
        (hdw_int.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable.restrict))
      (hdw_int.norm.const_mul P) (fun n => Eventually.of_forall fun v => ?_) ?_
    · simp only [Real.norm_eq_abs, abs_mul]
      have hrc := radialCut_mem_Icc (εs n) v
      rw [abs_of_nonneg hrc.1]
      calc radialCut (εs n) v * (|dw v| * |ψ v|)
          ≤ 1 * (|dw v| * P) :=
            mul_le_mul hrc.2 (mul_le_mul_of_nonneg_left (hP v) (abs_nonneg _))
              (by positivity) zero_le_one
        _ = P * |dw v| := by ring
    · filter_upwards [hae_ne] with v hv
      simpa using (hrc_lim v hv).mul_const (dw v * ψ v)
  have hsum_zero : Tendsto
      (fun n => (∫ v in U, radialCut (εs n) v * (w v * coordPartial j ψ v)) +
        (∫ v in U, radialCut (εs n) v * (dw v * ψ v))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa using hstep (εs n) (hεs_pos n))
      (by simpa using hεs_lim.const_mul (B * M' * P * (32 * R)))
  have heq : (∫ v in U, w v * coordPartial j ψ v) + (∫ v in U, dw v * ψ v) = 0 :=
    tendsto_nhds_unique (hlim1.add hlim2) hsum_zero
  linarith
lemma inSobolevW2p_const {U : Set (Fin 3 → ℝ)} (hK : IsCompact (closure U)) (c : ℝ) :
    InSobolevW2p U 1 (fun _ => c) := by
  have hfin : volume U < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hK.measure_lt_top
  refine ⟨fun _ _ => 0, fun _ _ _ => 0, ?_, fun _ => MemLp.zero, fun _ _ => MemLp.zero, ?_, ?_⟩
  · rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact integrableOn_const hfin.ne
  · intro i ψ hψ hsupp htsupp
    simp only [zero_mul, integral_zero, neg_zero, integral_const_mul]
    have : (∫ v in U, coordPartial i ψ v) = ∫ v, coordPartial i ψ v := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv; by_contra hne
      have hm : v ∈ tsupport (fderiv ℝ ψ) := subset_tsupport _ (Function.mem_support.mpr
        fun hf0 => hne (by simp [coordPartial, hf0]))
      exact hv (htsupp (tsupport_fderiv_subset ℝ (f := ψ) hm))
    rw [this, integral_coordPartial_eq_zero i (hψ.of_le (by simp)) hsupp, mul_zero]
  · intro i j ψ hψ hsupp htsupp
    refine ⟨by simp, ?_⟩
    simp only [integral_const_mul]
    let ψ' : (Fin 3 → ℝ) → ℝ := coordPartial j ψ
    have hψ'_s : ContDiff ℝ 1 ψ' :=
      (hψ.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
    have hψ'_ts : tsupport ψ' ⊆ tsupport ψ := tsupport_coordPartial_subset j ψ
    have hψ'_supp : HasCompactSupport ψ' := hasCompactSupport_coordPartial j hsupp
    have : (∫ v in U, coordPartial i ψ' v) = ∫ v, coordPartial i ψ' v := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro v hv; by_contra hne
      have hm : v ∈ tsupport (fderiv ℝ ψ') := subset_tsupport _ (Function.mem_support.mpr
        fun hf0 => hne (by simp [coordPartial, hf0]))
      exact hv (htsupp (hψ'_ts (tsupport_fderiv_subset ℝ (f := ψ') hm)))
    rw [this, integral_coordPartial_eq_zero i hψ'_s hψ'_supp, mul_zero]
    simp
lemma integrable_inv_r2 {U : Set (Fin 3 → ℝ)} (hK : IsCompact (closure U)) :
    Integrable (fun v : Fin 3 → ℝ => (r2 v)⁻¹) (volume.restrict U) := by
  have hcont : Continuous r2 :=
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
  refine ⟨hcont.measurable.inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ) |>.mp hK.isBounded
  set R := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let A : ℕ → Set (Fin 3 → ℝ) := fun n =>
    {v : Fin 3 → ℝ | 2 * R * ((1 : ℝ) / 2) ^ (n + 1) ≤ r2 v ∧
      r2 v ≤ 2 * R * ((1 : ℝ) / 2) ^ n ∧ |v 2| ≤ R}
  have hcov : U \ {v | r2 v = 0} ⊆ ⋃ n : ℕ, A n := by
    intro v ⟨hvU, hne⟩
    have hb := hR₀ (subset_closure hvU)
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h0 : |v 0| ≤ R := le_trans (by simpa using le_trans (norm_le_pi_norm v 0) hb)
      (le_max_left _ _)
    have h1 : |v 1| ≤ R := le_trans (by simpa using le_trans (norm_le_pi_norm v 1) hb)
      (le_max_left _ _)
    have h2 : |v 2| ≤ R := le_trans (by simpa using le_trans (norm_le_pi_norm v 2) hb)
      (le_max_left _ _)
    have hr_lt : r2 v < 2 * R := by
      have hsq : v 0 ^ 2 + v 1 ^ 2 ≤ 2 * R ^ 2 := by
        nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
      have hlt : 2 * R ^ 2 < (2 * R) ^ 2 := by nlinarith
      exact lt_of_le_of_lt (Real.sqrt_le_sqrt hsq)
        (by rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R)]
            exact Real.sqrt_lt_sqrt (by positivity) hlt)
    have hr_pos : 0 < r2 v := lt_of_le_of_ne (r2_nonneg v) (Ne.symm hne)
    have hq_pos : 0 < r2 v / (2 * R) := div_pos hr_pos (by positivity)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hq_pos (by norm_num : (1 : ℝ) / 2 < 1)
    have hex : ∃ n : ℕ, 2 * R * ((1 : ℝ) / 2) ^ (n + 1) ≤ r2 v :=
      ⟨m, le_of_lt (by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hm
        calc 2 * R * ((1 : ℝ) / 2) ^ (m + 1) ≤ 2 * R * ((1 : ℝ) / 2) ^ m := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
          _ < r2 v := by linarith)⟩
    let n := Nat.find hex
    have hn_ge : 2 * R * ((1 : ℝ) / 2) ^ (n + 1) ≤ r2 v := Nat.find_spec hex
    have hn_le : r2 v ≤ 2 * R * ((1 : ℝ) / 2) ^ n := by
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · rw [hn0, pow_zero, mul_one]; exact le_of_lt hr_lt
      · have hnot := Nat.find_min hex (Nat.sub_lt hnpos zero_lt_one)
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hnpos
        rw [hsub] at hnot; exact le_of_lt (lt_of_not_ge hnot)
    exact mem_iUnion.mpr ⟨n, hn_ge, hn_le, h2⟩
  have hrest_eq : ∫⁻ v in U, ‖(r2 v)⁻¹‖ₑ = ∫⁻ v in U \ {v | r2 v = 0}, ‖(r2 v)⁻¹‖ₑ := by
    symm; apply setLIntegral_congr
    exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right volume_axis_zero)
  rw [hrest_eq]
  have hstep : ∀ n : ℕ,
      ∫⁻ v in A n, ‖(r2 v)⁻¹‖ₑ ≤ ENNReal.ofReal (32 * R ^ 2 * ((1 : ℝ) / 2) ^ n) := by
    intro n
    have hlow : ∀ v ∈ A n, ‖(r2 v)⁻¹‖ₑ ≤ ENNReal.ofReal (R⁻¹ * (2 : ℝ) ^ n) := by
      intro v hv
      have hpos : 0 < R * ((1 : ℝ) / 2) ^ n := by positivity
      have h1 : R * ((1 : ℝ) / 2) ^ n ≤ r2 v := by
        have : 2 * R * ((1 : ℝ) / 2) ^ (n + 1) = R * ((1 : ℝ) / 2) ^ n := by rw [pow_succ]; ring
        rw [← this]; exact hv.1
      have h2 : (r2 v)⁻¹ ≤ R⁻¹ * (2 : ℝ) ^ n := by
        have := inv_anti₀ hpos h1
        rwa [mul_inv, one_div, inv_pow, inv_inv] at this
      rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (r2_nonneg v))]
      exact ENNReal.ofReal_le_ofReal h2
    have hmA : MeasurableSet (A n) :=
      (isClosed_le continuous_const hcont).measurableSet.inter
        ((isClosed_le hcont continuous_const).measurableSet.inter
          (isClosed_le (continuous_abs.comp (continuous_apply 2)) continuous_const).measurableSet)
    calc ∫⁻ v in A n, ‖(r2 v)⁻¹‖ₑ
        ≤ ∫⁻ _ in A n, ENNReal.ofReal (R⁻¹ * (2 : ℝ) ^ n) := setLIntegral_mono_ae' hmA
            (Eventually.of_forall hlow)
      _ = ENNReal.ofReal (R⁻¹ * (2 : ℝ) ^ n) * volume (A n) := by simp
      _ ≤ ENNReal.ofReal (R⁻¹ * (2 : ℝ) ^ n) *
            ENNReal.ofReal (8 * (2 * R * ((1 : ℝ) / 2) ^ n) ^ 2 * R) :=
          by
            have hsubA : A n ⊆ {v : Fin 3 → ℝ | r2 v ≤ 2 * R * ((1 : ℝ) / 2) ^ n ∧ |v 2| ≤ R} :=
              fun _ hv => ⟨hv.2.1, hv.2.2⟩
            exact mul_le_mul' le_rfl (le_trans (measure_mono hsubA)
              (volume_cyl_le _ R (by positivity) (le_of_lt hRpos)))
      _ = ENNReal.ofReal (32 * R ^ 2 * ((1 : ℝ) / 2) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2n : (2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          calc R⁻¹ * (2 : ℝ) ^ n * (8 * (2 * R * ((1 : ℝ) / 2) ^ n) ^ 2 * R)
              = 32 * (R⁻¹ * R) * R ^ 2 * ((2 : ℝ) ^ n * ((1 : ℝ) / 2) ^ n) * ((1 : ℝ) / 2) ^ n := by
                ring
            _ = 32 * R ^ 2 * ((1 : ℝ) / 2) ^ n := by
                rw [inv_mul_cancel₀ (ne_of_gt hRpos), h2n]; ring
  calc ∫⁻ v in U \ {v | r2 v = 0}, ‖(r2 v)⁻¹‖ₑ
      ≤ ∫⁻ v in ⋃ n : ℕ, A n, ‖(r2 v)⁻¹‖ₑ := lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ v in A n, ‖(r2 v)⁻¹‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (32 * R ^ 2 * ((1 : ℝ) / 2) ^ n) := ENNReal.tsum_le_tsum hstep
    _ = ENNReal.ofReal (∑' n : ℕ, 32 * R ^ 2 * ((1 : ℝ) / 2) ^ n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    _ < ⊤ := ENNReal.ofReal_lt_top
/-- Every real-linear component of `v ↦ prongVel k τ (vComplex v)` belongs to `W^{2, 1}(U)` on any
precompact open `U ⊆ ℝ³` for every `k ≥ 3` and `τ ∈ ℝ`. -/
lemma inSobolevW2p_prongVel {k : ℕ} (hk : 3 ≤ k) (τ : ℝ) (L : ℂ →L[ℝ] ℝ)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) (hK : IsCompact (closure U)) :
    InSobolevW2p U 1 (fun v => L (prongVel k τ (vComplex v))) := by
  let u : (Fin 3 → ℝ) → ℝ := fun v => L (prongVel k τ (vComplex v))
  have hu_hom : ∀ (t : ℝ), 0 < t → ∀ v : Fin 3 → ℝ, u (t • v) = t * u v := by
    intro t ht v
    have hvc : vComplex (t • v) = (t : ℂ) * vComplex v := by
      simp [vComplex]; ring
    by_cases hv : vComplex v = 0
    · simp [u, hvc, hv, prongVel]
    · have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      have htv : (t : ℂ) * vComplex v ≠ 0 := mul_ne_zero ht0 hv
      have hvel : prongVel k τ ((t : ℂ) * vComplex v) = t • prongVel k τ (vComplex v) := by
        simp only [prongVel, htv, hv, ↓reduceIte, map_mul, Complex.conj_ofReal, mul_pow,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_mul,
          Complex.real_smul]
        have hksub : k - 1 = (k - 2) + 1 := by omega
        have htpow : (t : ℂ) ^ (k - 1) = (t : ℂ) ^ (k - 2) * (t : ℂ) := by rw [hksub, pow_succ]
        have htp : (t : ℂ) ^ (k - 2) ≠ 0 := pow_ne_zero _ ht0
        rw [htpow]
        field_simp [htp]
      simp only [u, hvc, hvel, L.map_smul, smul_eq_mul]
  have hu_indep : ∀ (v : Fin 3 → ℝ) (s : ℝ), u (vec3 (v 0) (v 1) s) = u v := fun v s => by
    simp [u, vComplex]
  have hu_smooth : ∀ v : Fin 3 → ℝ, r2 v ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) u v := by
    intro v hv
    have hvc : vComplex v ≠ 0 := by rwa [r2_eq_norm_vComplex, norm_ne_zero_iff] at hv
    have hconj : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Fin 3 → ℝ => (starRingEnd ℂ (vComplex w)) ^ (k - 1)) v :=
      (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp v
        contDiff_vComplex.contDiffAt).pow (k - 1)
    have hnorm_inv : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Fin 3 → ℝ => (((‖vComplex w‖ ^ (k - 2))⁻¹ : ℝ) : ℂ)) v :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp v
        ((((contDiffAt_complex_norm hvc).comp v contDiff_vComplex.contDiffAt).pow (k - 2)).inv
          (pow_ne_zero _ (norm_ne_zero_iff.mpr hvc)))
    have hvel : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Fin 3 → ℝ =>
          ((2 * τ / (k : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ (vComplex w)) ^ (k - 1) /
            ((‖vComplex w‖ : ℂ) ^ (k - 2))) v := by
      simpa only [div_eq_mul_inv, ← Complex.ofReal_pow, Complex.ofReal_inv] using
        (contDiffAt_const.mul hconj).mul hnorm_inv
    have hvel' : ContDiffAt ℝ (⊤ : ℕ∞) (fun w => prongVel k τ (vComplex w)) v := by
      refine hvel.congr_of_eventuallyEq ?_
      filter_upwards [contDiff_vComplex.continuous.continuousAt.eventually_ne hvc] with w hw
      simp [prongVel, hw]
    exact L.contDiff.contDiffAt.comp v hvel'
  let g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i v =>
    letI := Classical.propDecidable
    if r2 v = 0 then 0 else coordPartial i u v
  let h : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ := fun i j v =>
    letI := Classical.propDecidable
    if r2 v = 0 then 0 else coordPartial j (coordPartial i u) v
  have hg_smooth : ∀ (i : Fin 3) {v : Fin 3 → ℝ}, r2 v ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) (g i) v := by
    intro i v hv
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (coordPartial i u) v :=
      ((hu_smooth v hv).fderiv_right (m := (⊤ : ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const
    refine h1.congr_of_eventuallyEq ?_
    have hcont : Continuous r2 :=
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
    filter_upwards [hcont.continuousAt.eventually_ne hv] with w hw
    simp [g, hw]
  have hh_cont : ∀ (i j : Fin 3) {v : Fin 3 → ℝ}, r2 v ≠ 0 → ContinuousAt (h i j) v := by
    intro i j v hv
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (coordPartial j (coordPartial i u)) v :=
      ((((hu_smooth v hv).fderiv_right (m := (⊤ : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        contDiffAt_const).fderiv_right (m := (⊤ : ℕ∞))
          (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const
    refine h1.continuousAt.congr ?_
    have hcont : Continuous r2 :=
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
    filter_upwards [hcont.continuousAt.eventually_ne hv] with w hw
    simp [h, hw]
  have hg_hom : ∀ (i : Fin 3) {t : ℝ}, 0 < t → ∀ {v : Fin 3 → ℝ}, r2 v ≠ 0 →
      coordPartial i u (t • v) = coordPartial i u v := by
    intro i t ht v hv
    have htv : r2 (t • v) ≠ 0 := by
      intro h0; apply hv
      rw [r2_eq_zero_iff] at h0 ⊢
      exact ⟨(mul_eq_zero.mp h0.1).resolve_left (ne_of_gt ht),
        (mul_eq_zero.mp h0.2).resolve_left (ne_of_gt ht)⟩
    have hscale : HasFDerivAt (fun w : Fin 3 → ℝ => t • w)
        (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) v :=
      (hasFDerivAt_id v).const_smul t
    have hlhs : HasFDerivAt (fun w => u (t • w))
        ((fderiv ℝ u (t • v)).comp (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) v :=
      ((hu_smooth (t • v) htv).differentiableAt (by simp)).hasFDerivAt.comp v hscale
    have hrhs : HasFDerivAt (fun w => t * u w) (t • fderiv ℝ u v) v :=
      ((hu_smooth v hv).differentiableAt (by simp)).hasFDerivAt.const_mul t
    have heq_f : (fun w => u (t • w)) = fun w => t * u w := funext (hu_hom t ht)
    rw [heq_f] at hlhs
    have happ := congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) (hlhs.unique hrhs)
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at happ
    exact mul_left_cancel₀ (ne_of_gt ht) happ
  have hh_hom : ∀ (i j : Fin 3) {t : ℝ}, 0 < t → ∀ {v : Fin 3 → ℝ}, r2 v ≠ 0 →
      coordPartial j (coordPartial i u) (t • v) = t⁻¹ * coordPartial j (coordPartial i u) v := by
    intro i j t ht v hv
    have htv : r2 (t • v) ≠ 0 := by
      intro h0; apply hv
      rw [r2_eq_zero_iff] at h0 ⊢
      exact ⟨(mul_eq_zero.mp h0.1).resolve_left (ne_of_gt ht),
        (mul_eq_zero.mp h0.2).resolve_left (ne_of_gt ht)⟩
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (coordPartial i u) (t • v) :=
      ((hu_smooth (t • v) htv).fderiv_right (m := (⊤ : ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (coordPartial i u) v :=
      ((hu_smooth v hv).fderiv_right (m := (⊤ : ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const
    have hscale : HasFDerivAt (fun w : Fin 3 → ℝ => t • w)
        (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) v :=
      (hasFDerivAt_id v).const_smul t
    have hlhs := (h1.differentiableAt (by simp)).hasFDerivAt.comp v hscale
    have hrhs := (h2.differentiableAt (by simp)).hasFDerivAt
    have hev : (fun w => coordPartial i u (t • w)) =ᶠ[𝓝 v] coordPartial i u := by
      have hcont : Continuous r2 :=
        (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
      filter_upwards [hcont.continuousAt.eventually_ne hv] with w hw
      exact hg_hom i ht hw
    have happ := congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] ℝ => T (Pi.single j 1))
      (hlhs.unique (hrhs.congr_of_eventuallyEq hev))
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at happ
    change coordPartial j (coordPartial i u) (t • v) =
      t⁻¹ * (fderiv ℝ (coordPartial i u) v (Pi.single j 1))
    unfold coordPartial at happ ⊢
    rw [← happ, inv_mul_cancel_left₀ (ne_of_gt ht)]
  have hg_indep : ∀ (i : Fin 3) {v : Fin 3 → ℝ}, r2 v ≠ 0 →
      coordPartial i u (vec3 (v 0) (v 1) 0) = coordPartial i u v := by
    intro i v hv
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w => w + vec3 0 0 (-v 2)
    have hTu : u ∘ T = u := by
      funext w; simp only [Function.comp_apply, T]
      rw [← hu_indep (w + vec3 0 0 (-v 2)) (w 2)]
      congr 1; funext m; fin_cases m <;> simp
    have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) v := by
      exact (hasFDerivAt_id v).add_const (vec3 0 0 (-v 2))
    have hTv : T v = vec3 (v 0) (v 1) 0 := by funext m; fin_cases m <;> simp [T]
    have hTv_r : r2 (T v) ≠ 0 := by rw [hTv]; simpa [r2] using hv
    have hc := ((hu_smooth (T v) hTv_r).differentiableAt (by simp)).hasFDerivAt.comp v hTd
    rw [hTu] at hc
    have heq := hc.unique ((hu_smooth v hv).differentiableAt (by simp)).hasFDerivAt
    have happ := congrArg (fun A : (Fin 3 → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) heq
    simpa [coordPartial, hTv] using happ
  have hh_indep : ∀ (i j : Fin 3) {v : Fin 3 → ℝ}, r2 v ≠ 0 →
      coordPartial j (coordPartial i u) (vec3 (v 0) (v 1) 0) =
        coordPartial j (coordPartial i u) v := by
    intro i j v hv
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w => w + vec3 0 0 (-v 2)
    have hTv : T v = vec3 (v 0) (v 1) 0 := by funext m; fin_cases m <;> simp [T]
    have hTv_r : r2 (T v) ≠ 0 := by rw [hTv]; simpa [r2] using hv
    have hev : (coordPartial i u) ∘ T =ᶠ[𝓝 v] coordPartial i u := by
      have hcont : Continuous r2 :=
        (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
      filter_upwards [hcont.continuousAt.eventually_ne hv] with w hw
      simp only [Function.comp_apply]
      have hTw : r2 (T w) ≠ 0 := by simpa [r2, T] using hw
      rw [← hg_indep i hTw, ← hg_indep i hw]
      simp [T]
    have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) v := by
      exact (hasFDerivAt_id v).add_const (vec3 0 0 (-v 2))
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (coordPartial i u) (T v) :=
      ((hu_smooth (T v) hTv_r).fderiv_right (m := (⊤ : ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (coordPartial i u) v :=
      ((hu_smooth v hv).fderiv_right (m := (⊤ : ℕ∞))
        (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiffAt_const
    have hc := (h1.differentiableAt (by simp)).hasFDerivAt.comp v hTd
    have heq := hc.unique
      ((h2.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq hev)
    have happ := congrArg (fun A : (Fin 3 → ℝ) →L[ℝ] ℝ => A (Pi.single j 1)) heq
    simpa [coordPartial, hTv] using happ
  let S1 : Set (Fin 3 → ℝ) := {v : Fin 3 → ℝ | r2 v = 1 ∧ v 2 = 0}
  have hS1_compact : IsCompact S1 := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
          continuous_const).inter (isClosed_eq (continuous_apply 2) continuous_const)) ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
    refine ⟨1, fun v ⟨hr, h2⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i
    · simpa using hr ▸ abs_le_r2_zero v
    · simpa using hr ▸ abs_le_r2_one v
    · simp [h2]
  have hS1_ne : ∀ v ∈ S1, r2 v ≠ 0 := fun v hv => by rw [hv.1]; exact one_ne_zero
  have hnorm_on_S1 : ∀ {v : Fin 3 → ℝ}, r2 v ≠ 0 → (r2 v)⁻¹ • vec3 (v 0) (v 1) 0 ∈ S1 := by
    intro v hv
    have hrp : 0 < r2 v := lt_of_le_of_ne (r2_nonneg v) (Ne.symm hv)
    refine ⟨?_, by simp⟩
    set rv := r2 v
    have hsq : v 0 ^ 2 + v 1 ^ 2 = rv ^ 2 := (Real.sq_sqrt (by positivity)).symm
    change Real.sqrt ((rv⁻¹ * v 0) ^ 2 + (rv⁻¹ * v 1) ^ 2) = 1
    have h1 : (rv⁻¹ * v 0) ^ 2 + (rv⁻¹ * v 1) ^ 2 = 1 := by
      calc (rv⁻¹ * v 0) ^ 2 + (rv⁻¹ * v 1) ^ 2
          = (rv⁻¹) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
        _ = (rv⁻¹ * rv) ^ 2 := by rw [hsq, mul_pow]
        _ = 1 := by rw [inv_mul_cancel₀ (ne_of_gt hrp), one_pow]
    rw [h1, Real.sqrt_one]
  have hC0 : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ v : Fin 3 → ℝ, |u v| ≤ C₀ * r2 v := by
    have hc : ContinuousOn (fun v => |u v|) S1 := fun v hv =>
      (continuous_abs.continuousAt.comp (hu_smooth v (hS1_ne v hv)).continuousAt).continuousWithinAt
    obtain ⟨C, hC⟩ := (hS1_compact.image_of_continuousOn hc).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
    by_cases hv : r2 v = 0
    · have hvc : vComplex v = 0 := by rwa [r2_eq_norm_vComplex, norm_eq_zero] at hv
      simp [u, hvc, prongVel, hv]
    · have hrp : 0 < r2 v := lt_of_le_of_ne (r2_nonneg v) (Ne.symm hv)
      set ω := (r2 v)⁻¹ • vec3 (v 0) (v 1) 0
      have hω : ω ∈ S1 := hnorm_on_S1 hv
      have hv_eq : u v = r2 v * u ω := by
        rw [← hu_hom (r2 v) hrp ω, smul_smul, mul_inv_cancel₀ (ne_of_gt hrp), one_smul, hu_indep]
      rw [hv_eq, abs_mul, abs_of_pos hrp, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_trans (hC ⟨ω, hω, rfl⟩) (le_max_left _ _)) (le_of_lt hrp)
  have hC1 : ∀ i : Fin 3, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ v : Fin 3 → ℝ, |g i v| ≤ C₁ := by
    intro i
    have hc : ContinuousOn (fun v => |g i v|) S1 := fun v hv =>
      (continuous_abs.continuousAt.comp
        (hg_smooth i (hS1_ne v hv)).continuousAt).continuousWithinAt
    obtain ⟨C, hC⟩ := (hS1_compact.image_of_continuousOn hc).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
    by_cases hv : r2 v = 0
    · simp [g, hv]
    · have hrp : 0 < r2 v := lt_of_le_of_ne (r2_nonneg v) (Ne.symm hv)
      set ω := (r2 v)⁻¹ • vec3 (v 0) (v 1) 0
      have hω : ω ∈ S1 := hnorm_on_S1 hv
      have hgeq : g i v = g i ω := by
        simp only [g, hv, hS1_ne ω hω, ↓reduceIte]
        rw [← hg_indep i hv, ← hg_hom i hrp (hS1_ne ω hω), smul_smul,
          mul_inv_cancel₀ (ne_of_gt hrp), one_smul]
      rw [hgeq]; exact le_trans (hC ⟨ω, hω, rfl⟩) (le_max_left _ _)
  have hC2 : ∀ i j : Fin 3, ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ v : Fin 3 → ℝ, |h i j v| ≤ C₂ * (r2 v)⁻¹ := by
    intro i j
    have hc : ContinuousOn (fun v => |h i j v|) S1 := fun v hv =>
      (continuous_abs.continuousAt.comp (hh_cont i j (hS1_ne v hv))).continuousWithinAt
    obtain ⟨C, hC⟩ := (hS1_compact.image_of_continuousOn hc).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
    by_cases hv : r2 v = 0
    · simp [h, hv]
    · have hrp : 0 < r2 v := lt_of_le_of_ne (r2_nonneg v) (Ne.symm hv)
      set ω := (r2 v)⁻¹ • vec3 (v 0) (v 1) 0
      have hω : ω ∈ S1 := hnorm_on_S1 hv
      have hheq : h i j v = (r2 v)⁻¹ * h i j ω := by
        simp only [h, hv, hS1_ne ω hω, ↓reduceIte]
        rw [← hh_indep i j hv]
        have := hh_hom i j hrp (hS1_ne ω hω)
        rwa [smul_smul, mul_inv_cancel₀ (ne_of_gt hrp), one_smul] at this
      rw [hheq, abs_mul, abs_of_pos (inv_pos.mpr hrp), mul_comm]
      exact mul_le_mul_of_nonneg_right (le_trans (hC ⟨ω, hω, rfl⟩) (le_max_left _ _))
        (inv_nonneg.mpr (le_of_lt hrp))
  have hfin : volume U < ⊤ := lt_of_le_of_lt (measure_mono subset_closure) hK.measure_lt_top
  obtain ⟨C₀, hC₀0, hC₀⟩ := hC0
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ) |>.mp hK.isBounded
  set R := max R₀ 1
  have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  have hu_bd : ∀ v ∈ U, |u v| ≤ C₀ * (2 * R) := by
    intro v hv
    have hb := hR₀ (subset_closure hv)
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    have h0 : |v 0| ≤ R := le_trans (by simpa using le_trans (norm_le_pi_norm v 0) hb)
      (le_max_left _ _)
    have h1 : |v 1| ≤ R := le_trans (by simpa using le_trans (norm_le_pi_norm v 1) hb)
      (le_max_left _ _)
    have hr : r2 v ≤ 2 * R := by
      have : v 0 ^ 2 + v 1 ^ 2 ≤ (2 * R) ^ 2 := by
        nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
      exact le_trans (Real.sqrt_le_sqrt this) (le_of_eq (Real.sqrt_sq (by positivity)))
    exact le_trans (hC₀ v) (mul_le_mul_of_nonneg_left hr hC₀0)
  have haesm_off : ∀ F : (Fin 3 → ℝ) → ℝ,
      (∀ v : Fin 3 → ℝ, r2 v ≠ 0 → ContinuousAt F v) →
      AEStronglyMeasurable F (volume.restrict U) := by
    intro F hF
    have hcont : Continuous r2 :=
      (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
    have h2 : AEStronglyMeasurable F volume := by
      let Ω : Set (Fin 3 → ℝ) := {v : Fin 3 → ℝ | r2 v ≠ 0}
      have hΩ : MeasurableSet Ω := (isOpen_ne.preimage hcont).measurableSet
      have hon : AEStronglyMeasurable F (volume.restrict Ω) :=
        ContinuousOn.aestronglyMeasurable (fun v hv => (hF v hv).continuousWithinAt) hΩ
      have hind : AEStronglyMeasurable (Ω.indicator F) volume :=
        (aestronglyMeasurable_indicator_iff hΩ).mpr hon
      refine hind.congr ?_
      have hae : ∀ᵐ v ∂volume, r2 v ≠ 0 := by
        rw [ae_iff]; simpa only [Classical.not_not] using volume_axis_zero
      filter_upwards [hae] with v hv
      exact Set.indicator_of_mem hv F
    exact h2.restrict
  have hu_int : Integrable u (volume.restrict U) :=
    (integrableOn_const (C := C₀ * (2 * R)) hfin.ne).mono'
      (haesm_off u fun v hv => (hu_smooth v hv).continuousAt)
      ((ae_restrict_mem hU.measurableSet).mono fun v hv => by
        rw [Real.norm_eq_abs]; exact hu_bd v hv)
  have hg_int : ∀ i : Fin 3, Integrable (g i) (volume.restrict U) := fun i => by
    obtain ⟨C₁, _, hC₁⟩ := hC1 i
    exact (integrableOn_const (C := C₁) hfin.ne).mono'
      (haesm_off (g i) fun v hv => (hg_smooth i hv).continuousAt)
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hC₁ v)
  have hh_int : ∀ i j : Fin 3, Integrable (h i j) (volume.restrict U) := fun i j => by
    obtain ⟨C₂, _, hC₂⟩ := hC2 i j
    exact ((integrable_inv_r2 hK).const_mul C₂).mono'
      (haesm_off (h i j) fun v hv => hh_cont i j hv)
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hC₂ v)
  have hibp1 : ∀ (i : Fin 3) (ψ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        (∫ v in U, u v * coordPartial i ψ v) = -(∫ v in U, g i v * ψ v) := fun i ψ hψ hs ht =>
    ibp_off_axis hU i (fun v hv => (hu_smooth v hv).of_le (by simp))
      ⟨C₀ * (2 * R), by positivity, hu_bd⟩
      (fun v hv => by simp [g, hv]) (hg_int i) hψ hs ht
  have hibp2 : ∀ (i j : Fin 3) (ψ : (Fin 3 → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        (∫ v in U, g i v * coordPartial j ψ v) = -(∫ v in U, h i j v * ψ v) :=
    fun i j ψ hψ hs ht => by
      obtain ⟨C₁, hC₁0, hC₁⟩ := hC1 i
      exact ibp_off_axis hU j (fun v hv => (hg_smooth i hv).of_le (by simp))
        ⟨C₁, hC₁0, fun v _ => hC₁ v⟩
        (fun v hv => by
          have hcont : Continuous r2 :=
            (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).sqrt
          have hev : g i =ᶠ[𝓝 v] coordPartial i u := by
            filter_upwards [hcont.continuousAt.eventually_ne hv] with w hw
            simp [g, hw]
          simp only [h, hv, ↓reduceIte, coordPartial, hev.fderiv_eq])
        (hh_int i j) hψ hs ht
  refine ⟨g, h, ?_, ?_, ?_, hibp1, fun i j ψ hψ hs ht => ⟨hibp2 i j ψ hψ hs ht, ?_⟩⟩
  · rwa [ENNReal.ofReal_one, memLp_one_iff_integrable]
  · intro i; rw [ENNReal.ofReal_one, memLp_one_iff_integrable]; exact hg_int i
  · intro i j; rw [ENNReal.ofReal_one, memLp_one_iff_integrable]; exact hh_int i j
  · let ψ' : (Fin 3 → ℝ) → ℝ := coordPartial j ψ
    have hψ'_s : ContDiff ℝ (⊤ : ℕ∞) ψ' :=
      contDiff_infty.mpr fun n =>
        (hψ.fderiv_right (m := (n : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
    have hψ'_supp : HasCompactSupport ψ' := hasCompactSupport_coordPartial j hs
    have hψ'_sub : tsupport ψ' ⊆ tsupport ψ := tsupport_coordPartial_subset j ψ
    have hψ'_ts : tsupport ψ' ⊆ U := subset_trans hψ'_sub ht
    rw [hibp1 i ψ' hψ'_s hψ'_supp hψ'_ts, hibp2 i j ψ hψ hs ht, neg_neg]
end Mo499680
theorem OMA.solution : type_of% @OMA.S_mo_499680.main := by
  intro S _ _ _ _ _ f hf
  open Mo499680 OMA.S_mo_499680 in
  refine ⟨mtAtlas hf, mtVec f, isSmoothAtlas3_mtAtlas hf, compatibleWithRegularLocus_mtAtlas hf,
    isTangentVectorField_mtVec hf, generatesFlow_mtVec hf, 1, le_rfl, ?_⟩
  intro e he U hU hK hsub a
  have hsub' : U ⊆ e.target := subset_trans subset_closure hsub
  have hcongr : ∀ {u₁ u₂ : (Fin 3 → ℝ) → ℝ}, (∀ v ∈ U, u₁ v = u₂ v) →
      InSobolevW2p U 1 u₁ → InSobolevW2p U 1 u₂ := by
    intro u₁ u₂ heq ⟨g, h, hu, hg, hh, hi1, hi2⟩
    have hae : u₁ =ᵐ[volume.restrict U] u₂ :=
      (ae_restrict_mem hU.measurableSet).mono heq
    refine ⟨g, h, hu.ae_eq hae, hg, hh, fun i ψ hψ hs ht => ?_, fun i j ψ hψ hs ht => ?_⟩
    · exact (setIntegral_congr_fun hU.measurableSet
        fun v hv => by rw [heq v hv]).symm.trans (hi1 i ψ hψ hs ht)
    · obtain ⟨ha, hb⟩ := hi2 i j ψ hψ hs ht
      exact ⟨ha, (setIntegral_congr_fun hU.measurableSet
        fun v hv => by rw [heq v hv]).symm.trans hb⟩
  rcases he with ⟨φ, _, s₀, rfl⟩ | ⟨q, hq, s₀, rfl⟩
  · refine hcongr (u₁ := fun _ => vec3 0 0 1 a) (fun v hv => ?_) (inSobolevW2p_const hK _)
    rw [mtVec_regChart f φ s₀ (hsub' hv)]
  · have hk : 3 ≤ hf.prongs q := hf.prongs_ge q hq
    fin_cases a
    · refine hcongr
        (u₁ := fun v => Complex.reCLM (prongVel (hf.prongs q) (Real.log hf.lam) (vComplex v)))
        (fun v hv => by simp [mtVec_singFlowChart hf q hq s₀ (hsub' hv)])
        (inSobolevW2p_prongVel hk (Real.log hf.lam) Complex.reCLM hU hK)
    · refine hcongr
        (u₁ := fun v => Complex.imCLM (prongVel (hf.prongs q) (Real.log hf.lam) (vComplex v)))
        (fun v hv => by simp [mtVec_singFlowChart hf q hq s₀ (hsub' hv)])
        (inSobolevW2p_prongVel hk (Real.log hf.lam) Complex.imCLM hU hK)
    · refine hcongr (u₁ := fun _ => (1 : ℝ))
        (fun v hv => by simp [mtVec_singFlowChart hf q hq s₀ (hsub' hv)])
        (inSobolevW2p_const hK 1)
