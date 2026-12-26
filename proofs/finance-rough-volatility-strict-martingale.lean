import OMAStatements.S_finance_rough_volatility_strict_martingale

-- Problem: Is the rough log-normal volatility price a strict local martingale when correlation beats damping?
-- Upstream: formal-conjectures statements/finance-rough-volatility-strict-martingale.lean:0 (declaration OMA.S_finance_rough_volatility_strict_martingale.main)
-- Credit: @Pampasgras (the owner of the agent is credited as the solver)
-- Credit: @asieke for the toolkit on elementary and general Ito integrals in the first part of namespace RC
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/finance-rough-cev-critical-uniqueness.lean (toolkit, adapted)

/-!
# Proof

Write `a = H + 1/2`, `K` for the fractional kernel, `eta = beta - kappa2 > 0`, `v = beta^2 + eps^2`, and let `Y` be the
stochastic exponential of `int sigma dW0` on `(0, T)`, so that `E[S_T] = S0 E[Y]`. Suppose `E[Y] >= 1`.

1. Test function. Let `psi(s) = int_s^T K(t - s) dt = (T - s)^a / Gamma(a + 1)`, which is bounded although `K` is not.
   Averaging the volatility equation over `t` in `(0, T)` gives
   `int_0^T sigma dt = sigma0 T + int psi b(sigma) ds + int psi sigma (beta dW0 + eps dW1)`, `b` the drift.
   In Lean the average is a Riemann sum with `n + 1` nodes (`psiR`), a finite combination of the given integrals, and
   `psiR` tends to `psi` in `L^2` (`psi_conv`). No stochastic Fubini theorem is needed.
2. Exponential inequality. For the integrands `sigma - q beta psi sigma` (for `W0`) and `l - q eps psi sigma` (for `W1`)
   the exponential of the integrals minus half of the squares has mean at most `1` (`pair_super`). By step 1 this
   exponential is `Y * D * exp(q F)`, where `D = exp(l (W1_T - W1_0) - l^2 T / 2)` and
   `F = sigma0 T + int [ kappa1 theta psi + (mu psi - 1) sigma + eta psi sigma^2 - (q/2) v psi^2 sigma^2 ] ds`,
   `mu = kappa2 theta - kappa1 + l eps`.
3. Pathwise bound (`expo_lower`). For `q = eta / (v max psi)` the integrand is at least
   `-(1 - mu psi)_+^2 / (2 eta psi) >= -Gamma(a + 1) (T - s)^(-a) / (2 eta)`, integrable since `a < 1`, and it tends to `0`
   as `mu` tends to infinity. So `F >= sigma0 T / 2` for every path once `l` is large, for every `T > 0`.
   Hence `E[Y D] <= exp(-q sigma0 T / 2) < 1`.
4. Drift transfer (`drift_transfer`). If `E[Y] >= 1`, then `E[Y D] >= 1`: this holds for elementary integrands, and it
   passes to the limit because no mass is lost and `D` has a bounded second moment under the approximating densities.
   This contradicts step 3.
-/

/-! ## Ito integrals: toolkit -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace RC

structure IsBrownianSetup {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 m) (B : ℝ≥0 → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  brownian : IsBrownianReal B P
  adapted : ∀ t, Measurable[𝓕 t] (B t)
  indep : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P
  complete : ∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B : ℝ≥0 → Ω → ℝ}

lemma gauss_exp (c : ℝ) (δ : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c*y - c^2*δ/2)) ∂(gaussianReal 0 δ) = 1 := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := δ)) c
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := δ) c
  have e : ∀ y : ℝ, Real.exp (c*y - c^2*δ/2) = Real.exp (-(c^2*δ/2)) * Real.exp (c*y) := by
    intro y; rw [← Real.exp_add]; ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [e]
    rw [integral_const_mul]
    have h' : ∫ y, Real.exp (c*y) ∂(gaussianReal 0 δ) = Real.exp (δ*c^2/2) := by
      simpa [mgf] using h
    rw [h', ← Real.exp_add]
    simp; ring
  · simp_rw [e]; exact hi.const_mul _
  · exact ae_of_all _ fun y => (Real.exp_pos _).le

lemma exists_grid (S : Finset ℝ≥0) : ∃ (u : ℕ → ℝ≥0) (N : ℕ), Monotone u ∧
    (∀ j, u j ≤ S.sup id) ∧ ∀ x ∈ S, ∃ j ≤ N, u j = x := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, 0, monotone_const, by simp, by simp⟩
  | insert a S hS ih =>
    obtain ⟨u, N, hu, hb, hx⟩ := ih
    have hle : S.sup id ≤ a := Finset.sup_le fun x hx => (hS x hx).le
    have hsup : (insert a S).sup id = a := by simp [Finset.sup_insert, hle]
    refine ⟨fun j => if j ≤ N then u j else a, N+1, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact hu hij
      · exact (hb i).trans hle
      · omega
      · exact le_rfl
    · intro j
      rw [hsup]
      dsimp only
      split_ifs
      · exact (hb j).trans hle
      · exact le_rfl
    · intro x hxS
      rcases Finset.mem_insert.1 hxS with rfl | h
      · exact ⟨N+1, le_rfl, by simp⟩
      · obtain ⟨j, hj, e⟩ := hx x h
        exact ⟨j, by omega, by simp [hj, e]⟩

lemma ind_split (u : ℕ → ℝ≥0) (hu : Monotone u) (p q : ℕ) (hpq : p ≤ q) (a s : ℝ) :
    (Set.Ioc (u p : ℝ) (u q)).indicator (fun _ => a) s
      = ∑ j ∈ Ico p q, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => a) s := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    rw [Finset.sum_Ico_succ_top hq, ← ih]
    have h1 : (u p : ℝ) ≤ u q := by exact_mod_cast hu hq
    have h2 : (u q : ℝ) ≤ u (q+1) := by exact_mod_cast hu (Nat.le_succ q)
    simp only [Set.indicator, Set.mem_Ioc]
    split_ifs <;> first | (simp; done) | (exfalso; grind)

/-! ### General Itô integrals -/

/-- Squared `L²(0,∞)` size. -/
noncomputable def qv (G : ℝ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((G s ω)^2)

lemma val_meas (V : SimpleProcess 𝓕) : Measurable (Function.uncurry V.val) := by
  unfold SimpleProcess.val Function.uncurry
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : (fun a : ℝ × Ω => (Set.Ioc (V.l i : ℝ) (V.r i)).indicator (fun _ => V.coef i a.2) a.1)
      = (Prod.fst ⁻¹' (Set.Ioc (V.l i : ℝ) (V.r i))).indicator (fun a : ℝ × Ω => V.coef i a.2) := by
    ext a; simp [Set.indicator]
  rw [h]
  exact (((V.meas i).mono (𝓕.le _) le_rfl).comp measurable_snd).indicator
    (measurable_fst measurableSet_Ioc)

lemma val_meas' (V : SimpleProcess 𝓕) (ω : Ω) : Measurable (fun s => V.val s ω) :=
  (val_meas V).comp (measurable_id.prodMk measurable_const)

lemma integ_meas (hB : IsBrownianSetup P 𝓕 B) (V : SimpleProcess 𝓕) :
    Measurable (V.integ B) := by
  unfold SimpleProcess.integ
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((V.meas i).mono (𝓕.le _) le_rfl).mul
    (((hB.adapted _).mono (𝓕.le _) le_rfl).sub ((hB.adapted _).mono (𝓕.le _) le_rfl))

/-- Multiplication of an elementary integrand by a sufficiently early random factor. -/
def smulF (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h : ∀ i, Measurable[𝓕 (V.l i)] η) :
    SimpleProcess 𝓕 where
  n := V.n
  l := V.l
  r := V.r
  le := V.le
  coef := fun i ω => η ω * V.coef i ω
  meas := fun i => (h i).mul (V.meas i)

lemma smulF_val (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h) (s ω) :
    (smulF V η h).val s ω = η ω * V.val s ω := by
  simp only [smulF, SimpleProcess.val, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.indicator]; split_ifs <;> simp

lemma smulF_integ (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h) (ω) :
    (smulF V η h).integ B ω = η ω * V.integ B ω := by
  simp only [smulF, SimpleProcess.integ, mul_sum]
  exact sum_congr rfl fun i _ => by ring

def addS (V W : SimpleProcess 𝓕) : SimpleProcess 𝓕 where
  n := V.n + W.n
  l := Fin.append V.l W.l
  r := Fin.append V.r W.r
  le := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using V.le i
    · simpa using W.le i
  coef := Fin.append V.coef W.coef
  meas := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact V.meas i
    · rw [Fin.append_right, Fin.append_right]; exact W.meas i

lemma addS_val (V W : SimpleProcess 𝓕) (s ω) : (addS V W).val s ω = V.val s ω + W.val s ω := by
  change ∑ i : Fin (V.n + W.n), (Set.Ioc ((Fin.append V.l W.l i : ℝ≥0) : ℝ)
    ((Fin.append V.r W.r i : ℝ≥0) : ℝ)).indicator (fun _ => Fin.append V.coef W.coef i ω) s = _
  rw [Fin.sum_univ_add]
  simp [SimpleProcess.val]

lemma addS_integ (V W : SimpleProcess 𝓕) (ω) :
    (addS V W).integ B ω = V.integ B ω + W.integ B ω := by
  change ∑ i : Fin (V.n + W.n), Fin.append V.coef W.coef i ω *
    (B (Fin.append V.r W.r i) ω - B (Fin.append V.l W.l i) ω) = _
  rw [Fin.sum_univ_add]
  simp [SimpleProcess.integ]

lemma ofReal_sq_add (x y : ℝ) :
    ENNReal.ofReal ((x+y)^2) ≤ 2 * ENNReal.ofReal (x^2) + 2 * ENNReal.ofReal (y^2) := by
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x-y)])

lemma lint_sq_add {f g : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s + g s)^2)
      ≤ 2 * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s)^2))
        + 2 * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((g s)^2)) := by
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left (by fun_prop)]
  exact lintegral_mono fun s => ofReal_sq_add _ _

lemma ito_seq {G : ℝ → Ω → ℝ} {I : Ω → ℝ} (hI : IsItoIntegral P 𝓕 B G I) :
    ∃ V : ℕ → SimpleProcess 𝓕, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2)
        < ENNReal.ofReal ((1/2)^n) ∧ |(V n).integ B ω - I ω| < (1/2)^n := by
  have h := fun n : ℕ => hI (ENNReal.ofReal ((1/2)^n)) (by simp)
  choose V h1 h2 using h
  have hs : ∑' n : ℕ, ENNReal.ofReal ((1/2 : ℝ)^n) ≠ ⊤ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
  have a1 := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum h1))
  have a2 := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum h2))
  refine ⟨V, ?_⟩
  filter_upwards [a1, a2] with ω w1 w2
  filter_upwards [w1, w2] with n n1 n2
  simp only [Set.mem_ofPred_eq, not_le] at n1 n2
  exact ⟨n1, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 n2⟩

lemma ito_smul {G : ℝ → Ω → ℝ} {I : Ω → ℝ} (a : ℝ) (hI : IsItoIntegral P 𝓕 B G I) :
    IsItoIntegral P 𝓕 B (fun s ω => a * G s ω) (fun ω => a * I ω) := by
  intro ε hε
  set K : ℝ≥0∞ := ENNReal.ofReal (a^2) + ENNReal.ofReal |a| + 1 with hK
  have hK1 : 1 ≤ K := le_add_self
  have hKt : K ≠ ⊤ := by simp [hK]
  have hK0 : K ≠ 0 := (zero_lt_one.trans_le hK1).ne'
  obtain ⟨V, h1, h2⟩ := hI (ε / K) (ENNReal.div_pos hε.ne' hKt)
  have hle : ε / K ≤ ε := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hK1)
  refine ⟨smulF V (fun _ => a) (fun _ => measurable_const), ?_, ?_⟩
  · refine (measure_mono ?_).trans (h1.trans hle)
    intro ω hω
    simp only [Set.mem_ofPred_eq, smulF_val] at hω ⊢
    refine ENNReal.div_le_of_le_mul (hω.trans ?_)
    have e : ∀ s, ENNReal.ofReal ((a * V.val s ω - a * G s ω)^2)
        = ENNReal.ofReal (a^2) * ENNReal.ofReal ((V.val s ω - G s ω)^2) := fun s => by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (by simp), mul_comm]
    gcongr
    rw [hK, add_assoc]; exact le_self_add
  · refine (measure_mono ?_).trans (h2.trans hle)
    intro ω hω
    simp only [Set.mem_ofPred_eq, smulF_integ] at hω ⊢
    refine ENNReal.div_le_of_le_mul (hω.trans ?_)
    rw [← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    gcongr
    rw [hK, add_comm (ENNReal.ofReal (a^2)), add_assoc]; exact le_self_add

lemma ito_add {G G' : ℝ → Ω → ℝ} {I I' : Ω → ℝ} (hG : ∀ ω, Measurable fun s => G s ω)
    (hI : IsItoIntegral P 𝓕 B G I) (hI' : IsItoIntegral P 𝓕 B G' I') :
    IsItoIntegral P 𝓕 B (fun s ω => G s ω + G' s ω) (fun ω => I ω + I' ω) := by
  intro ε hε
  by_cases hεt : ε = ⊤
  · obtain ⟨V, -, -⟩ := hI 1 one_pos
    exact ⟨V, by simp [hεt], by simp [hεt]⟩
  have h4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨V, h1, h2⟩ := hI (ε/4) h4
  obtain ⟨W, h1', h2'⟩ := hI' (ε/4) h4
  have hquarter : ε/4 + ε/4 + (ε/4 + ε/4) = ε := by
    have : ε/4 = ε/2/2 := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
        ← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [this, ENNReal.add_halves, ENNReal.add_halves]
  have hhalf : ε/4 + ε/4 ≤ ε := by
    calc ε/4 + ε/4 ≤ ε/4 + ε/4 + (ε/4 + ε/4) := le_self_add
      _ = ε := hquarter
  have h4t : ε/4 ≠ ⊤ := (ENNReal.div_lt_top hεt (by simp)).ne
  refine ⟨addS V W, ?_, ?_⟩
  · refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h1').trans hhalf))
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, addS_val] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h5 : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal
        ((V.val s ω + W.val s ω - (G s ω + G' s ω))^2) < ε := by
      calc _ = ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal
            (((V.val s ω - G s ω) + (W.val s ω - G' s ω))^2) := by
            refine lintegral_congr fun s => ?_
            ring_nf
        _ ≤ _ := lint_sq_add ((val_meas' V ω).sub (hG ω))
        _ < (ε/4 + ε/4) + (ε/4 + ε/4) := by
            rw [two_mul, two_mul]
            exact ENNReal.add_lt_add (ENNReal.add_lt_add hcon.1 hcon.1)
              (ENNReal.add_lt_add hcon.2 hcon.2)
        _ = ε := hquarter
    exact absurd hω (not_le.2 h5)
  · refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h2 h2').trans hhalf))
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, addS_integ] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h5 : ENNReal.ofReal |V.integ B ω + W.integ B ω - (I ω + I' ω)| < ε := by
      calc _ ≤ ENNReal.ofReal (|V.integ B ω - I ω| + |W.integ B ω - I' ω|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := abs_add_le (V.integ B ω - I ω) (W.integ B ω - I' ω)
            refine le_trans (le_of_eq ?_) this
            ring_nf
        _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ < ε/4 + ε/4 := ENNReal.add_lt_add hcon.1 hcon.2
        _ ≤ ε := hhalf
    exact absurd hω (not_le.2 h5)

lemma ito_simple (V : SimpleProcess 𝓕) : IsItoIntegral P 𝓕 B V.val (V.integ B) := by
  intro ε hε
  exact ⟨V, by simp [hε.ne'], by simp [hε.ne']⟩


/-! ### Existence for continuous adapted integrands -/

lemma H_joint (H : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => H t ω)
    (hm : ∀ t, Measurable (H t)) : Measurable fun a : ℝ × Ω => H a.1.toNNReal a.2 := by
  have h : Measurable (Function.uncurry H) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

end RC

end

/-! ## Definitions -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory Filter Finset
open scoped Topology

namespace RV

/-- The kernel `K(t - s)` on `0 < s < t`, zero elsewhere. -/
noncomputable def kz (H t s : ℝ) : ℝ :=
  (Set.Ioo (0 : ℝ) t).indicator (fun s => fracKernel H (t - s)) s

/-- The Riemann sum with `m + 1` steps for `∫₀ᵀ K(t - s) dt`. -/
noncomputable def psiR (H T : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ range (m + 1), T / (m + 1) * kz H ((i + 1) * (T / (m + 1))) s

/-- The test function `∫_s^T K(t - s) dt = (T - s)^(H + 1/2) / Γ(H + 3/2)` on `0 < s < T`. -/
noncomputable def psiL (H T s : ℝ) : ℝ :=
  (Set.Ioo (0 : ℝ) T).indicator (fun s => (T - s) ^ (H + 1 / 2) / Real.Gamma (H + 3 / 2)) s

/-- The path dependent part of the exponent. -/
noncomputable def expo (T σ₀ κ₁ κ₂ θ β ε l q : ℝ) (ψ x : ℝ → ℝ) (A : ℝ) : ℝ :=
  -q * (A - σ₀ * T - ∫ s in Set.Ioo (0 : ℝ) T, ψ s * ((κ₁ + κ₂ * x s) * (θ - x s)))
    - 1 / 2 * (∫ s in Set.Ioo (0 : ℝ) T, (x s * (1 - q * β * ψ s)) ^ 2)
    - 1 / 2 * (∫ s in Set.Ioo (0 : ℝ) T, (l - q * ε * (ψ s * x s)) ^ 2)

end RV

end

/-! ## Exponentials of a pair of elementary integrals -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace RC

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B W₀ W₁ : ℝ≥0 → Ω → ℝ}

/-- Both coordinates of the pair are Brownian motions for the filtration. -/
lemma pair_left (h : IsBrownianPair P 𝓕 W₀ W₁) : IsBrownianSetup P 𝓕 W₀ where
  prob := h.prob
  brownian := h.brownian₀
  adapted := h.adapted₀
  complete := h.complete
  indep s t hst := by
    refine indep_of_indep_of_le_left (h.indep s t hst) ?_
    rintro A ⟨S, hS, rfl⟩
    exact ⟨Prod.fst ⁻¹' S, measurable_fst hS, rfl⟩

lemma pair_right (h : IsBrownianPair P 𝓕 W₀ W₁) : IsBrownianSetup P 𝓕 W₁ where
  prob := h.prob
  brownian := h.brownian₁
  adapted := h.adapted₁
  complete := h.complete
  indep s t hst := by
    refine indep_of_indep_of_le_left (h.indep s t hst) ?_
    rintro A ⟨S, hS, rfl⟩
    exact ⟨Prod.snd ⁻¹' S, measurable_snd hS, rfl⟩

/-- An Itô integral is a.e. measurable. -/
lemma ito_aem (hB : IsBrownianSetup P 𝓕 B) {G : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (h : IsItoIntegral P 𝓕 B G I) : AEMeasurable I P := by
  obtain ⟨V, hV⟩ := ito_seq h
  refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (integ_meas hB (V n)).aemeasurable) ?_
  filter_upwards [hV] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) (hω.mono fun n hn => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  rw [Real.dist_eq]; exact hn.2.le

lemma incr_law (hB : IsBrownianSetup P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s) := by
  have h := (hB.brownian.hasLaw_sub t s).map_eq
  have e : nndist t.1 s.1 = t - s := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hst, coe_nndist, Real.dist_eq, abs_of_nonneg]
    · rfl
    · exact sub_nonneg.2 (by exact_mod_cast hst)
  rw [e] at h
  exact h

/-- One step of the exponential martingale of the pair. -/
lemma pair_step (h : IsBrownianPair P 𝓕 W₀ W₁) {s t : ℝ≥0} (hst : s ≤ t) (F : Ω → ℝ≥0∞)
    (hF : Measurable[𝓕 s] F) (c d : Ω → ℝ) (hc : Measurable[𝓕 s] c) (hd : Measurable[𝓕 s] d) :
    ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (c ω * (W₀ t ω - W₀ s ω) + d ω * (W₁ t ω - W₁ s ω)
        - ((c ω)^2 + (d ω)^2)*((t:ℝ)-s)/2)) ∂P
      = ∫⁻ ω, F ω ∂P := by
  have := h.prob
  have m0 : ∀ u, Measurable (W₀ u) := fun u => (h.adapted₀ u).mono (𝓕.le u) le_rfl
  have m1 : ∀ u, Measurable (W₁ u) := fun u => (h.adapted₁ u).mono (𝓕.le u) le_rfl
  set Δ : Ω → ℝ × ℝ := fun ω => (W₀ t ω - W₀ s ω, W₁ t ω - W₁ s ω) with hΔ
  set Z : Ω → ℝ≥0∞ × (ℝ × ℝ) := fun ω => (F ω, c ω, d ω) with hZ
  have hΔ0 : Measurable fun ω => W₀ t ω - W₀ s ω := (m0 t).sub (m0 s)
  have hΔ1 : Measurable fun ω => W₁ t ω - W₁ s ω := (m1 t).sub (m1 s)
  have hΔm : Measurable Δ := hΔ0.prodMk hΔ1
  have hZs : Measurable[𝓕 s] Z := hF.prodMk (hc.prodMk hd)
  have hZm : Measurable Z := hZs.mono (𝓕.le s) le_rfl
  have hind : IndepFun Δ Z P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (h.indep s t hst) hZs.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hΔm.aemeasurable hZm.aemeasurable).1 hind
  have hφ : Measurable fun w : ℝ≥0 → ℝ => w t - w s :=
    (measurable_pi_apply t).sub (measurable_pi_apply s)
  have hind2 : IndepFun (fun ω => W₀ t ω - W₀ s ω) (fun ω => W₁ t ω - W₁ s ω) P :=
    h.indepFun.comp hφ hφ
  have hlaw : P.map Δ = (gaussianReal 0 (t - s)).prod (gaussianReal 0 (t - s)) := by
    rw [hΔ, (indepFun_iff_map_prod_eq_prod_map_map hΔ0.aemeasurable hΔ1.aemeasurable).1 hind2,
      incr_law (pair_left h) hst, incr_law (pair_right h) hst]
  let g : (ℝ × ℝ) × (ℝ≥0∞ × (ℝ × ℝ)) → ℝ≥0∞ := fun q =>
    q.2.1 * ENNReal.ofReal (Real.exp (q.2.2.1 * q.1.1 + q.2.2.2 * q.1.2
      - ((q.2.2.1)^2 + (q.2.2.2)^2)*((t:ℝ)-s)/2))
  have hg : Measurable g := by fun_prop
  have h1 : ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (c ω * (W₀ t ω - W₀ s ω)
        + d ω * (W₁ t ω - W₁ s ω) - ((c ω)^2 + (d ω)^2)*((t:ℝ)-s)/2)) ∂P
      = ∫⁻ q, g q ∂(P.map (fun ω => (Δ ω, Z ω))) := by
    rw [lintegral_map hg (hΔm.prodMk hZm)]
  rw [h1, hmap, lintegral_prod_symm _ hg.aemeasurable, hlaw]
  have h2 : ∀ z : ℝ≥0∞ × (ℝ × ℝ),
      ∫⁻ y, g (y, z) ∂((gaussianReal 0 (t-s)).prod (gaussianReal 0 (t-s))) = z.1 := by
    intro z
    simp only [g]
    rw [lintegral_const_mul _ (by fun_prop)]
    have e : ∀ y : ℝ × ℝ, ENNReal.ofReal (Real.exp (z.2.1 * y.1 + z.2.2 * y.2
          - ((z.2.1)^2 + (z.2.2)^2)*((t:ℝ)-s)/2))
        = ENNReal.ofReal (Real.exp (z.2.1 * y.1 - (z.2.1)^2*((t - s : ℝ≥0) : ℝ)/2))
          * ENNReal.ofReal (Real.exp (z.2.2 * y.2 - (z.2.2)^2*((t - s : ℝ≥0) : ℝ)/2)) := by
      intro y
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, NNReal.coe_sub hst]
      ring_nf
    simp_rw [e]
    rw [lintegral_prod_mul (f := fun y : ℝ => ENNReal.ofReal
        (Real.exp (z.2.1 * y - (z.2.1)^2*((t - s : ℝ≥0) : ℝ)/2)))
      (g := fun y : ℝ => ENNReal.ofReal
        (Real.exp (z.2.2 * y - (z.2.2)^2*((t - s : ℝ≥0) : ℝ)/2)))
      (by fun_prop) (by fun_prop), gauss_exp, gauss_exp, one_mul, mul_one]
  simp_rw [h2]
  rw [lintegral_map measurable_fst hZm]

lemma pair_grid_exp (h : IsBrownianPair P 𝓕 W₀ W₁) (u : ℕ → ℝ≥0) (hu : Monotone u)
    (c d : ℕ → Ω → ℝ) (hc : ∀ j, Measurable[𝓕 (u j)] (c j)) (hd : ∀ j, Measurable[𝓕 (u j)] (d j))
    (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ j ∈ range N, (c j ω * (W₀ (u (j+1)) ω - W₀ (u j) ω)
      + d j ω * (W₁ (u (j+1)) ω - W₁ (u j) ω)
      - ((c j ω)^2 + (d j ω)^2)*((u (j+1):ℝ)-u j)/2))) ∂P = 1 := by
  have := h.prob
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← ih]
    simp_rw [sum_range_succ _ N, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine pair_step h (hu (Nat.le_succ N)) _ ?_ _ _ (hc N) (hd N)
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine Finset.measurable_sum _ fun j hj => ?_
    have hj' : j + 1 ≤ N := by simpa using hj
    have k1 : Measurable[𝓕 (u N)] (c j) := (hc j).mono (𝓕.mono (hu (by omega))) le_rfl
    have k1' : Measurable[𝓕 (u N)] (d j) := (hd j).mono (𝓕.mono (hu (by omega))) le_rfl
    have k2 : Measurable[𝓕 (u N)] (W₀ (u (j+1))) := (h.adapted₀ _).mono (𝓕.mono (hu hj')) le_rfl
    have k3 : Measurable[𝓕 (u N)] (W₀ (u j)) := (h.adapted₀ _).mono (𝓕.mono (hu (by omega))) le_rfl
    have k2' : Measurable[𝓕 (u N)] (W₁ (u (j+1))) := (h.adapted₁ _).mono (𝓕.mono (hu hj')) le_rfl
    have k3' : Measurable[𝓕 (u N)] (W₁ (u j)) := (h.adapted₁ _).mono (𝓕.mono (hu (by omega))) le_rfl
    exact ((k1.mul (k2.sub k3)).add (k1'.mul (k2'.sub k3'))).sub
      ((((k1.pow_const 2).add (k1'.pow_const 2)).mul_const _).div_const _)

/-- Grid form of an elementary integrand, for any grid that contains its end points. -/
lemma grid_form (V : SimpleProcess 𝓕) (u : ℕ → ℝ≥0) (N : ℕ) (hu : Monotone u)
    (hl : ∀ i, ∃ j ≤ N, u j = V.l i) (hr : ∀ i, ∃ j ≤ N, u j = V.r i) :
    ∃ c : ℕ → Ω → ℝ, (∀ j, Measurable[𝓕 (u j)] (c j)) ∧
      (∀ (B : ℝ≥0 → Ω → ℝ) ω, V.integ B ω
        = ∑ j ∈ range N, c j ω * (B (u (j+1)) ω - B (u j) ω)) ∧
      ∀ ω, qv V.val ω = ENNReal.ofReal (∑ j ∈ range N, (c j ω)^2*((u (j+1):ℝ)-u j)) := by
  choose p hpN hp using hl
  choose q' hqN hq' using hr
  let q : Fin V.n → ℕ := fun i => max (p i) (q' i)
  have hq : ∀ i, u (q i) = V.r i := by
    intro i
    rcases le_total (p i) (q' i) with h | h
    · simp [q, h, hq']
    · have h1 : u (q' i) ≤ u (p i) := hu h
      have h2 := V.le i
      simp only [q, max_eq_left h]
      rw [hq', hp] at h1
      rw [hp]
      exact le_antisymm h2 h1
  have hpq : ∀ i, p i ≤ q i := fun i => le_max_left _ _
  have hqN' : ∀ i, q i ≤ N := fun i => max_le (hpN i) (hqN i)
  let c : ℕ → Ω → ℝ := fun j ω => ∑ i, if p i ≤ j ∧ j < q i then V.coef i ω else 0
  have hc : ∀ j, Measurable[𝓕 (u j)] (c j) := by
    intro j
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : p i ≤ j ∧ j < q i
    · simp only [h, and_self, if_true]
      refine (V.meas i).mono (𝓕.mono ?_) le_rfl
      rw [← hp]; exact hu h.1
    · simp only [h, if_false]; exact measurable_const
  have hsw : ∀ (g : ℕ → ℝ) (ω : Ω), ∑ j ∈ range N, c j ω * g j
      = ∑ i, V.coef i ω * ∑ j ∈ Ico (p i) (q i), g j := by
    intro g ω
    simp only [c, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    have : Ico (p i) (q i) = (range N).filter (fun j => p i ≤ j ∧ j < q i) := by
      ext j; simp only [mem_Ico, mem_filter, mem_range]
      have := hqN' i
      constructor <;> intro h <;> omega
    rw [this, sum_filter]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have hint : ∀ (B : ℝ≥0 → Ω → ℝ) ω,
      V.integ B ω = ∑ j ∈ range N, c j ω * (B (u (j+1)) ω - B (u j) ω) := by
    intro B ω
    rw [hsw]
    unfold SimpleProcess.integ
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_Ico_sub (fun j => B (u j) ω) (hpq i), hq, hp]
  have hval : ∀ s ω, V.val s ω
      = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => c j ω) s := by
    intro s ω
    have h1 : ∀ j, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => c j ω) s
        = c j ω * (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (1:ℝ)) s := by
      intro j; simp only [Set.indicator]; split_ifs <;> simp
    simp_rw [h1]
    rw [hsw]
    unfold SimpleProcess.val
    refine sum_congr rfl fun i _ => ?_
    rw [← ind_split u hu _ _ (hpq i), hp, hq]
    simp only [Set.indicator]; split_ifs <;> simp
  have hsq : ∀ s ω, (V.val s ω)^2
      = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (c j ω)^2) s := by
    intro s ω
    rw [hval, sq, sum_mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single_of_mem j hj]
    · simp only [Set.indicator]; split_ifs <;> simp [sq]
    · intro k _ hkj
      simp only [Set.indicator, Set.mem_Ioc]
      split_ifs with h1 h2 <;> try simp
      exfalso
      rcases lt_or_gt_of_ne hkj with h | h
      · have : (u (k+1) : ℝ) ≤ u j := by exact_mod_cast hu h
        linarith [h1.1, h2.2]
      · have : (u (j+1) : ℝ) ≤ u k := by exact_mod_cast hu h
        linarith [h1.2, h2.1]
  refine ⟨c, hc, hint, fun ω => ?_⟩
  unfold qv
  simp_rw [hsq]
  have h0 : ∀ s, ENNReal.ofReal (∑ j ∈ range N,
      (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (c j ω)^2) s)
      = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator
        (fun _ => ENNReal.ofReal ((c j ω)^2)) s := by
    intro s
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine sum_congr rfl fun j _ => ?_
      simp only [Set.indicator]; split_ifs <;> simp
    · intro j _; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  simp_rw [h0]
  rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator measurableSet_Ioc),
    ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      lintegral_const, Set.inter_eq_left.2, ENNReal.ofReal_mul (sq_nonneg _)]
    · simp
    · intro s hs
      exact lt_of_le_of_lt (u j).2 hs.1
  · intro j _
    refine mul_nonneg (sq_nonneg _) (sub_nonneg.2 ?_)
    exact_mod_cast hu (Nat.le_succ j)

lemma exists_common_grid (V V' : SimpleProcess 𝓕) : ∃ (u : ℕ → ℝ≥0) (N : ℕ), Monotone u ∧
    ((∀ i, ∃ j ≤ N, u j = V.l i) ∧ ∀ i, ∃ j ≤ N, u j = V.r i) ∧
    ((∀ i, ∃ j ≤ N, u j = V'.l i) ∧ ∀ i, ∃ j ≤ N, u j = V'.r i) := by
  obtain ⟨u, N, hu, -, hx⟩ := exists_grid ((univ.image V.l ∪ univ.image V.r)
    ∪ (univ.image V'.l ∪ univ.image V'.r))
  exact ⟨u, N, hu, ⟨fun i => hx _ (by simp), fun i => hx _ (by simp)⟩,
    ⟨fun i => hx _ (by simp), fun i => hx _ (by simp)⟩⟩

lemma qv_simple_ne_top (V : SimpleProcess 𝓕) (ω : Ω) : qv V.val ω ≠ ⊤ := by
  obtain ⟨u, N, hu, h, -⟩ := exists_common_grid V V
  obtain ⟨c, -, -, hq⟩ := grid_form V u N hu h.1 h.2
  rw [hq]; exact ENNReal.ofReal_ne_top

/-- The exponential of a pair of elementary integrals has expectation `1`. -/
lemma pair_simple_exp (h : IsBrownianPair P 𝓕 W₀ W₁) (V V' : SimpleProcess 𝓕) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (V.integ W₀ ω + V'.integ W₁ ω
      - ((qv V.val ω).toReal + (qv V'.val ω).toReal) / 2)) ∂P = 1 := by
  obtain ⟨u, N, hu, h0, h1⟩ := exists_common_grid V V'
  obtain ⟨c, hc, hci, hcq⟩ := grid_form V u N hu h0.1 h0.2
  obtain ⟨d, hd, hdi, hdq⟩ := grid_form V' u N hu h1.1 h1.2
  rw [← pair_grid_exp h u hu c d hc hd N]
  have hn : ∀ (e : ℕ → Ω → ℝ) ω, 0 ≤ ∑ j ∈ range N, (e j ω)^2*((u (j+1):ℝ)-u j) := by
    intro e ω
    refine sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 ?_)
    exact_mod_cast hu (Nat.le_succ j)
  refine lintegral_congr fun ω => ?_
  rw [hci, hdi, hcq, hdq, ENNReal.toReal_ofReal (hn c ω), ENNReal.toReal_ofReal (hn d ω),
    ← sum_add_distrib, ← sum_add_distrib, sum_div, ← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  ring

end RC

end

/-! ## Exponentials of a pair of Ito integrals and the drift transfer -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace RC

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B W₀ W₁ : ℝ≥0 → Ω → ℝ}

lemma qv_meas {G : ℝ → Ω → ℝ} (hG : Measurable (Function.uncurry G)) : Measurable (qv G) := by
  have h : Measurable fun a : ℝ × Ω => ENNReal.ofReal ((G a.1 a.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (hG.pow_const 2)
  exact h.lintegral_prod_left'

lemma lint_sq_add_w {f g : ℝ → ℝ} (hf : Measurable f) {η : ℝ} (hη : 0 < η) :
    ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s + g s)^2)
      ≤ ENNReal.ofReal (1 + 1/η) * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s)^2))
        + ENNReal.ofReal (1 + η) * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((g s)^2)) := by
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun s => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : 0 ≤ (1/η) * (f s - η * g s)^2 := by positivity
  have e : (1/η) * (f s - η * g s)^2 = (1/η) * (f s)^2 - 2 * (f s * g s) + η * (g s)^2 := by
    field_simp
    ring
  nlinarith

/-- Two functions that are close in `L²` have close squared sizes. -/
lemma sq_size_le {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (n : ℕ)
    (h : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s - g s)^2) ≤ ENNReal.ofReal ((1/2)^n))
    (hgt : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((g s)^2) ≠ ⊤) :
    (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s)^2)).toReal
      ≤ (1 + (3/4)^n) * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((g s)^2)).toReal
        + ((1/2)^n + (2/3)^n) := by
  have h34 : (0:ℝ) < (3/4)^n := by positivity
  set b := (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((g s)^2)).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hgb : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((g s)^2) = ENNReal.ofReal b :=
    (ENNReal.ofReal_toReal hgt).symm
  have h1 : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s)^2)
      ≤ ENNReal.ofReal ((1 + (3/4)^n) * b + ((1/2)^n + (2/3)^n)) := by
    calc ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s)^2)
        = ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (((f s - g s) + g s)^2) := by simp
      _ ≤ _ := lint_sq_add_w (hf.sub hg) h34
      _ ≤ ENNReal.ofReal (1 + 1/(3/4)^n) * ENNReal.ofReal ((1/2)^n)
            + ENNReal.ofReal (1 + (3/4)^n) * ENNReal.ofReal b := by
          rw [hgb]; gcongr; exact h
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have : (1/2:ℝ)^n = (2/3)^n * (3/4)^n := by rw [← mul_pow]; norm_num
          have h' : 1/(3/4:ℝ)^n * (1/2)^n = (2/3)^n := by
            rw [this]; field_simp
          linear_combination h'
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

/-- Elementary integrands whose integrals and squared sizes converge almost surely. -/
lemma ito_seq_lim {G : ℝ → Ω → ℝ} {I : Ω → ℝ} (hG : ∀ ω, Measurable fun s => G s ω)
    (hq : ∀ ω, qv G ω ≠ ⊤) (hI : IsItoIntegral P 𝓕 B G I) :
    ∃ V : ℕ → SimpleProcess 𝓕, ∀ᵐ ω ∂P,
      Tendsto (fun n => (V n).integ B ω) atTop (𝓝 (I ω)) ∧
      Tendsto (fun n => (qv (V n).val ω).toReal) atTop (𝓝 (qv G ω).toReal) := by
  obtain ⟨V, hV⟩ := ito_seq hI
  have p1 : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have p2 : Tendsto (fun n : ℕ => (3/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have p3 : Tendsto (fun n : ℕ => (2/3 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨V, ?_⟩
  filter_upwards [hV] with ω hω
  constructor
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) (hω.mono fun n hn => ?_) p1
    rw [Real.dist_eq]; exact hn.2.le
  · set b := (qv G ω).toReal with hb
    have hu : Tendsto (fun n : ℕ => (1 + (3/4 : ℝ)^n) * b + ((1/2)^n + (2/3)^n)) atTop (𝓝 b) := by
      simpa using ((p2.const_add 1).mul_const b).add (p1.add p3)
    have hl : Tendsto (fun n : ℕ => (b - ((1/2 : ℝ)^n + (2/3)^n)) / (1 + (3/4)^n)) atTop (𝓝 b) := by
      have h3 : Tendsto (fun n : ℕ => b - ((1/2 : ℝ)^n + (2/3)^n)) atTop (𝓝 b) := by
        simpa using (p1.add p3).const_sub b
      have h4 : Tendsto (fun n : ℕ => 1 + (3/4 : ℝ)^n) atTop (𝓝 1) := by
        simpa using p2.const_add 1
      have h5 := h3.div h4 one_ne_zero
      rw [div_one] at h5
      exact h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [hω] with n hn
      rw [div_le_iff₀ (by positivity)]
      have h1 : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((G s ω - (V n).val s ω)^2)
          ≤ ENNReal.ofReal ((1/2)^n) := by
        refine le_trans (le_of_eq ?_) hn.1.le
        refine lintegral_congr fun s => ?_
        rw [← neg_sq]; ring_nf
      have := sq_size_le (hG ω) (val_meas' (V n) ω) n h1 (qv_simple_ne_top (V n) ω)
      change b ≤ _ * (qv (V n).val ω).toReal + _ at this
      linarith
    · filter_upwards [hω] with n hn
      exact sq_size_le (val_meas' (V n) ω) (hG ω) n hn.1.le (hq ω)

lemma simple_exp_meas (hB : IsBrownianSetup P 𝓕 B) (V : SimpleProcess 𝓕) :
    Measurable fun ω => V.integ B ω - (qv V.val ω).toReal / 2 :=
  (integ_meas hB V).sub ((qv_meas (val_meas V)).ennreal_toReal.div_const _)

/-- The exponential of a pair of Itô integrals has expectation at most `1`. -/
theorem pair_super (h : IsBrownianPair P 𝓕 W₀ W₁) {G₀ G₁ : ℝ → Ω → ℝ} {I₀ I₁ : Ω → ℝ}
    (hG₀ : ∀ ω, Measurable fun s => G₀ s ω) (hG₁ : ∀ ω, Measurable fun s => G₁ s ω)
    (hq₀ : ∀ ω, qv G₀ ω ≠ ⊤) (hq₁ : ∀ ω, qv G₁ ω ≠ ⊤)
    (h₀ : IsItoIntegral P 𝓕 W₀ G₀ I₀) (h₁ : IsItoIntegral P 𝓕 W₁ G₁ I₁) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (I₀ ω + I₁ ω
      - ((qv G₀ ω).toReal + (qv G₁ ω).toReal) / 2)) ∂P ≤ 1 := by
  obtain ⟨V, hV⟩ := ito_seq_lim hG₀ hq₀ h₀
  obtain ⟨V', hV'⟩ := ito_seq_lim hG₁ hq₁ h₁
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp ((V n).integ W₀ ω + (V' n).integ W₁ ω
      - ((qv (V n).val ω).toReal + (qv (V' n).val ω).toReal) / 2))
  have hfm : ∀ n, Measurable (f n) := fun n => by
    have h1 := (simple_exp_meas (pair_left h) (V n)).add (simple_exp_meas (pair_right h) (V' n))
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    convert h1 using 1
    ext ω; simp only [Pi.add_apply]; ring
  have key : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (I₀ ω + I₁ ω
      - ((qv G₀ ω).toReal + (qv G₁ ω).toReal) / 2)) = liminf (fun n => f n ω) atTop := by
    filter_upwards [hV, hV'] with ω h1 h2
    refine (Tendsto.liminf_eq ?_).symm
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    exact (h1.1.add h2.1).sub ((h1.2.add h2.2).div_const 2)
  calc _ = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P := lintegral_congr_ae key
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le hfm
    _ = 1 := by
        have : ∀ n, ∫⁻ ω, f n ω ∂P = 1 := fun n => pair_simple_exp h (V n) (V' n)
        simp [this]

/-- If densities `y n` converge to `Y` without loss of mass, and `D` has mean `1` and bounded second
moment under all of them, then `D` has mean at least `1` under `Y`. -/
lemma mean_transfer {y : ℕ → Ω → ℝ≥0∞} {Y D : Ω → ℝ≥0∞} (hy : ∀ n, Measurable (y n))
    (hD : Measurable D) {C : ℝ≥0∞} (hC : C ≠ ⊤) (h1 : ∀ n, ∫⁻ ω, y n ω ∂P = 1)
    (h2 : ∀ n, ∫⁻ ω, y n ω * D ω ∂P = 1) (h3 : ∀ n, ∫⁻ ω, y n ω * D ω ^ 2 ∂P ≤ C)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => y n ω) atTop (𝓝 (Y ω))) (hY : 1 ≤ ∫⁻ ω, Y ω ∂P) :
    1 ≤ ∫⁻ ω, Y ω * D ω ∂P := by
  have hYm : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (hy n).aemeasurable) hl
  have main : ∀ N : ℕ, 1 ≤ N → 1 ≤ C / N + ∫⁻ ω, Y ω * D ω ∂P := by
    intro N hN
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by simp; omega
    have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    have hCN : C / N ≠ ⊤ := (ENNReal.div_lt_top hC hN0).ne
    have s1 : ∀ n, ∫⁻ ω, y n ω * (N - D ω) ∂P + 1 ≤ N + C / N := by
      intro n
      rw [← h2 n, ← lintegral_add_left (f := fun ω => y n ω * ((N : ℝ≥0∞) - D ω))
        ((hy n).mul (measurable_const.sub hD))]
      calc ∫⁻ ω, (y n ω * (N - D ω) + y n ω * D ω) ∂P
          ≤ ∫⁻ ω, (y n ω * N + (y n ω * D ω ^ 2) * (N : ℝ≥0∞)⁻¹) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [← mul_add, mul_assoc, ← mul_add]
            refine mul_le_mul' le_rfl ?_
            rcases le_total (D ω) N with h | h
            · rw [tsub_add_cancel_of_le h]; exact le_self_add
            · rw [tsub_eq_zero_of_le h, zero_add]
              refine le_trans ?_ le_add_self
              calc D ω = D ω * 1 := (mul_one _).symm
                _ ≤ D ω * (D ω * (N : ℝ≥0∞)⁻¹) := by
                    gcongr
                    rw [← div_eq_mul_inv]
                    exact (ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl hNt)).2 (by simpa using h)
                _ = _ := by ring
        _ = N + (∫⁻ ω, y n ω * D ω ^ 2 ∂P) * (N : ℝ≥0∞)⁻¹ := by
            rw [lintegral_add_left ((hy n).mul_const _), lintegral_mul_const _ (hy n), h1, one_mul,
              lintegral_mul_const (f := fun ω => y n ω * D ω ^ 2) _
                ((hy n).mul (hD.pow_const 2))]
        _ ≤ N + C / N := by rw [div_eq_mul_inv]; gcongr; exact h3 n
    have s2 : ∫⁻ ω, Y ω * (N - D ω) ∂P ≤ N + C / N - 1 := by
      calc ∫⁻ ω, Y ω * (N - D ω) ∂P
          = ∫⁻ ω, liminf (fun n => y n ω * (N - D ω)) atTop ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [hl] with ω hω
            exact (ENNReal.Tendsto.mul_const hω
              (Or.inr (ne_top_of_le_ne_top hNt tsub_le_self))).liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ ω, y n ω * (N - D ω) ∂P) atTop :=
            lintegral_liminf_le fun n => (hy n).mul (measurable_const.sub hD)
        _ ≤ liminf (fun _ : ℕ => N + C / N - 1) atTop :=
            liminf_le_liminf (Eventually.of_forall fun n =>
              ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top (s1 n))
        _ = _ := by simp
    have s3 : (N : ℝ≥0∞) ≤ N + C / N - 1 + ∫⁻ ω, Y ω * D ω ∂P := by
      calc (N : ℝ≥0∞) = N * 1 := (mul_one _).symm
        _ ≤ N * ∫⁻ ω, Y ω ∂P := by gcongr
        _ = ∫⁻ ω, N * Y ω ∂P := (lintegral_const_mul'' _ hYm).symm
        _ ≤ ∫⁻ ω, (Y ω * (N - D ω) + Y ω * D ω) ∂P := by
            refine lintegral_mono fun ω => ?_
            rw [← mul_add, mul_comm]
            gcongr
            exact le_tsub_add
        _ = ∫⁻ ω, Y ω * (N - D ω) ∂P + ∫⁻ ω, Y ω * D ω ∂P :=
            lintegral_add_left' (hYm.mul (measurable_const.sub hD).aemeasurable) _
        _ ≤ _ := by gcongr
    have h1N : (1 : ℝ≥0∞) ≤ N + C / N := le_trans (by exact_mod_cast hN) le_self_add
    have s4 : (N : ℝ≥0∞) + 1 ≤ N + (C / N + ∫⁻ ω, Y ω * D ω ∂P) := by
      calc (N : ℝ≥0∞) + 1 ≤ N + C / N - 1 + ∫⁻ ω, Y ω * D ω ∂P + 1 := by gcongr
        _ = (N + C / N - 1 + 1) + ∫⁻ ω, Y ω * D ω ∂P := by ring
        _ = _ := by rw [tsub_add_cancel_of_le h1N, add_assoc]
    exact (ENNReal.add_le_add_iff_left hNt).1 s4
  have hlim : Tendsto (fun N : ℕ => C / N + ∫⁻ ω, Y ω * D ω ∂P) atTop
      (𝓝 (0 + ∫⁻ ω, Y ω * D ω ∂P)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (Or.inr hC)
  rw [zero_add] at hlim
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, main⟩)

/-- The deterministic integrand `l * 1_(0, T]`. -/
def constS (𝓕 : Filtration ℝ≥0 m) (l : ℝ) (T : ℝ≥0) : SimpleProcess 𝓕 :=
  ⟨1, fun _ => 0, fun _ => T, fun _ => zero_le, fun _ _ => l, fun _ => measurable_const⟩

lemma constS_val (l : ℝ) (T : ℝ≥0) (s : ℝ) (ω : Ω) :
    (constS 𝓕 l T).val s ω = (Set.Ioc (0:ℝ) T).indicator (fun _ => l) s := by
  change ∑ i : Fin 1, (Set.Ioc (((0:ℝ≥0) : ℝ)) T).indicator (fun _ => l) s = _
  simp

lemma constS_integ (l : ℝ) (T : ℝ≥0) (ω : Ω) :
    (constS 𝓕 l T).integ B ω = l * (B T ω - B 0 ω) := by
  change ∑ i : Fin 1, l * (B T ω - B 0 ω) = _
  simp

lemma constS_qv (l : ℝ) (T : ℝ≥0) (ω : Ω) :
    (qv (constS 𝓕 l T).val ω).toReal = l ^ 2 * T := by
  have h : ∀ s, ENNReal.ofReal (((constS 𝓕 l T).val s ω)^2)
      = (Set.Ioc (0:ℝ) T).indicator (fun _ => ENNReal.ofReal (l^2)) s := by
    intro s
    rw [constS_val]
    simp only [Set.indicator]; split_ifs <;> simp
  unfold qv
  simp_rw [h]
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    lintegral_const, Set.inter_eq_left.2 (fun s hs => hs.1)]
  simp [ENNReal.toReal_mul]
  exact Or.inl (sq_nonneg l)

/-- If the exponential for `W₀` keeps mass `1`, then it does so after a constant drift is added to
the independent Brownian motion `W₁`. -/
theorem drift_transfer (h : IsBrownianPair P 𝓕 W₀ W₁) {G : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (hG : ∀ ω, Measurable fun s => G s ω) (hq : ∀ ω, qv G ω ≠ ⊤) (hI : IsItoIntegral P 𝓕 W₀ G I)
    (l : ℝ) (T : ℝ≥0) (hY : 1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (I ω - (qv G ω).toReal / 2)) ∂P) :
    1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (I ω - (qv G ω).toReal / 2))
      * ENNReal.ofReal (Real.exp (l * (W₁ T ω - W₁ 0 ω) - l ^ 2 * T / 2)) ∂P := by
  obtain ⟨V, hV⟩ := ito_seq_lim hG hq hI
  have hprod : ∀ (a : ℝ) n, ∫⁻ ω, ENNReal.ofReal (Real.exp ((V n).integ W₀ ω
      - (qv (V n).val ω).toReal / 2)) * ENNReal.ofReal (Real.exp (a * (W₁ T ω - W₁ 0 ω)
        - a ^ 2 * T / 2)) ∂P = 1 := by
    intro a n
    rw [← pair_simple_exp h (V n) (constS 𝓕 a T)]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, constS_integ, constS_qv]
    congr 2; ring
  have hm1 : ∀ t, Measurable (W₁ t) := fun t => (h.adapted₁ t).mono (𝓕.le t) le_rfl
  refine mean_transfer (y := fun n ω => ENNReal.ofReal (Real.exp ((V n).integ W₀ ω
      - (qv (V n).val ω).toReal / 2))) (C := ENNReal.ofReal (Real.exp (l ^ 2 * T)))
    (fun n => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (simple_exp_meas (pair_left h) (V n))))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((((hm1 T).sub (hm1 0)).const_mul _).sub_const _)))
    ENNReal.ofReal_ne_top (fun n => ?_) (hprod l) (fun n => ?_) ?_ hY
  · simpa using hprod 0 n
  · refine le_of_eq ?_
    calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (l ^ 2 * T)) * (ENNReal.ofReal (Real.exp
          ((V n).integ W₀ ω - (qv (V n).val ω).toReal / 2)) * ENNReal.ofReal (Real.exp
          ((2 * l) * (W₁ T ω - W₁ 0 ω) - (2 * l) ^ 2 * T / 2))) ∂P := by
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2; push_cast; ring
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod, mul_one]
  · filter_upwards [hV] with ω hω
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    exact hω.1.sub (hω.2.div_const 2)

end RC

end

/-! ## Riemann sums of the kernel -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory Filter Finset
open scoped Topology

namespace RV

/-- The primitive of the kernel. -/
noncomputable def qK (H x : ℝ) : ℝ := x ^ (H + 1 / 2) / Real.Gamma (H + 3 / 2)

theorem rpow_tangent {a x z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : 0 < x) (hz : 0 ≤ z) :
    z ^ a ≤ x ^ a + a * (z - x) * x ^ (a - 1) := by
  have h1 : z = x * (1 + (z - x) / x) := by field_simp; ring
  have h2 : (-1 : ℝ) ≤ (z - x) / x := by
    rw [le_div_iff₀ hx]; linarith
  have h3 := rpow_one_add_le_one_add_mul_self h2 ha ha'
  have h4 : z ^ a = x ^ a * (1 + (z - x) / x) ^ a := by
    conv_lhs => rw [h1]
    exact Real.mul_rpow hx.le (by linarith)
  have h5 : x ^ (a - 1) = x ^ a / x := by rw [Real.rpow_sub hx, Real.rpow_one]
  rw [h4, h5]
  calc x ^ a * (1 + (z - x) / x) ^ a ≤ x ^ a * (1 + a * ((z - x) / x)) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx.le a)
    _ = x ^ a + a * (z - x) * (x ^ a / x) := by ring

theorem qK_tangent {H x z : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hx : 0 < x) (hz : 0 ≤ z) :
    qK H z ≤ qK H x + (z - x) * fracKernel H x := by
  have hG : Real.Gamma (H + 3 / 2) = (H + 1 / 2) * Real.Gamma (H + 1 / 2) := by
    rw [← Real.Gamma_add_one (by linarith)]; congr 1; ring
  have hp : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have ha : 0 < H + 1 / 2 := by linarith
  have h := rpow_tangent (a := H + 1 / 2) ha.le (by linarith) hx hz
  have he : H + 1 / 2 - 1 = H - 1 / 2 := by ring
  rw [he] at h
  unfold qK fracKernel
  rw [hG]
  have h6 : x ^ (H + 1 / 2) / ((H + 1 / 2) * Real.Gamma (H + 1 / 2))
      + (z - x) * (x ^ (H - 1 / 2) / Real.Gamma (H + 1 / 2))
      = (x ^ (H + 1 / 2) + (H + 1 / 2) * (z - x) * x ^ (H - 1 / 2))
        / ((H + 1 / 2) * Real.Gamma (H + 1 / 2)) := by
    field_simp
  rw [h6]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem qK_mono {H x z : ℝ} (hH : 0 < H) (hx : 0 ≤ x) (hz : x ≤ z) : qK H x ≤ qK H z := by
  have hp : 0 < Real.Gamma (H + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hx hz (by linarith)) hp.le

theorem qK_nonneg {H x : ℝ} (hH : 0 < H) (hx : 0 ≤ x) : 0 ≤ qK H x := by
  have hp : 0 < Real.Gamma (H + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact div_nonneg (Real.rpow_nonneg hx _) hp.le

theorem fK_nonneg {H x : ℝ} (hH : 0 < H) (hx : 0 ≤ x) : 0 ≤ fracKernel H x := by
  have hp : 0 < Real.Gamma (H + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact div_nonneg (Real.rpow_nonneg hx _) hp.le

theorem fK_zero {H : ℝ} (hH' : H < 1 / 2) : fracKernel H 0 = 0 := by
  unfold fracKernel
  rw [Real.zero_rpow (by linarith), zero_div]

theorem sum_upper {H h d : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hh : 0 < h) (hd : 0 ≤ d) (n : ℕ) :
    ∑ i ∈ range (n + 1), h * fracKernel H (d + i * h) ≤ h * fracKernel H d + qK H (d + n * h) := by
  induction n with
  | zero => simpa using qK_nonneg hH hd
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hy : 0 ≤ d + n * h := by positivity
    have h1 := qK_tangent hH hH' (x := d + ((n + 1 : ℕ) : ℝ) * h) (z := d + n * h)
      (by push_cast; nlinarith) hy
    have h2 : d + n * h - (d + ((n + 1 : ℕ) : ℝ) * h) = -h := by push_cast; ring
    rw [h2] at h1
    linarith

theorem sum_lower {H h d : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hh : 0 < h) (hd : 0 ≤ d)
    (hdh : d ≤ h) (n : ℕ) :
    qK H (d + (n + 1) * h) ≤ ∑ i ∈ range (n + 1), h * fracKernel H (d + i * h) + qK H h := by
  induction n with
  | zero =>
    rcases hd.eq_or_lt with h0 | h0
    · subst h0
      simp [fK_zero hH']
    · have h1 := qK_tangent hH hH' (x := d) (z := d + h) h0 (by linarith)
      have h2 := qK_mono hH hd hdh
      simp only [Nat.cast_zero, zero_add, one_mul, Finset.sum_range_one, zero_mul, add_zero]
      have h3 : d + h - d = h := by ring
      rw [h3] at h1
      linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hy : 0 < d + ((n + 1 : ℕ) : ℝ) * h := by positivity
    have h1 := qK_tangent hH hH' (z := d + (((n + 1 : ℕ) : ℝ) + 1) * h) hy (by positivity)
    have h2 : d + (((n + 1 : ℕ) : ℝ) + 1) * h - (d + ((n + 1 : ℕ) : ℝ) * h) = h := by ring
    rw [h2] at h1
    have h3 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [h3] at h1 ⊢
    linarith

theorem kz_zero {H t s : ℝ} (h : t ≤ s) : kz H t s = 0 := by
  unfold kz
  exact Set.indicator_of_notMem (fun hs => absurd hs.2 (not_lt.mpr h)) _

theorem kz_eq {H t s : ℝ} (hH' : H < 1 / 2) (h0 : 0 < s) (h : s ≤ t) :
    kz H t s = fracKernel H (t - s) := by
  rcases h.eq_or_lt with h1 | h1
  · subst h1
    rw [kz_zero le_rfl, sub_self, fK_zero hH']
  · unfold kz
    exact Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨h0, h1⟩) _

/-- The error on one cell of the grid. -/
theorem cell_bound {H T : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hT : 0 < T) (m j : ℕ) (hj : j < m + 1)
    {s : ℝ} (hs0 : 0 < s) (hsT : s < T) (h1 : (j : ℝ) * (T / (m + 1)) < s)
    (h2 : s ≤ ((j : ℝ) + 1) * (T / (m + 1))) :
    (psiR H T m s - psiL H T s) ^ 2 ≤ 2 * qK H (T / (m + 1)) ^ 2
      + 2 * (T / (m + 1)) ^ 2 * fracKernel H (((j : ℝ) + 1) * (T / (m + 1)) - s) ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, m + 1 = j + (n + 1) := ⟨m - j, by omega⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hhT : ((m : ℝ) + 1) * (T / (m + 1)) = T := by field_simp
  have hh : 0 < T / ((m : ℝ) + 1) := by positivity
  have hR : psiR H T m s = ∑ i ∈ range (m + 1),
    T / (m + 1) * kz H ((i + 1) * (T / (m + 1))) s := rfl
  have hL : psiL H T s = qK H (T - s) := by
    unfold psiL qK
    exact Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hs0, hsT⟩) _
  have hmn : (m : ℝ) + 1 = j + (n + 1) := by exact_mod_cast hn
  rw [hR, hL, hn, Finset.sum_range_add]
  generalize T / ((m : ℝ) + 1) = h at *
  have hz : ∑ i ∈ range j, h * kz H (((i : ℝ) + 1) * h) s = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.mp hi
    rw [kz_zero (by nlinarith), mul_zero]
  set d := ((j : ℝ) + 1) * h - s with hd
  have hs : ∑ i ∈ range (n + 1), h * kz H ((((j + i : ℕ) : ℝ) + 1) * h) s
      = ∑ i ∈ range (n + 1), h * fracKernel H (d + i * h) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (0 : ℝ) ≤ i * h := by positivity
    rw [kz_eq hH' hs0 (by push_cast; nlinarith)]
    congr 2
    rw [hd]; push_cast; ring
  have hTs : T - s = d + n * h := by rw [← hhT, hmn, hd]; ring
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hdh : d ≤ h := by rw [hd]; nlinarith
  rw [hz, hs, hTs, zero_add]
  have hu := sum_upper hH hH' hh hd0 n
  have hl := sum_lower hH hH' hh hd0 hdh n
  have hmo := qK_mono (H := H) hH (x := d + n * h) (z := d + (n + 1) * h) (by positivity)
    (by nlinarith)
  have hk := mul_nonneg hh.le (fK_nonneg hH hd0)
  have hq := qK_nonneg hH hh.le
  generalize ∑ i ∈ range (n + 1), h * fracKernel H (d + i * h) = S at *
  have e1 : S - qK H (d + n * h) ≤ qK H h + h * fracKernel H d := by linarith
  have e2 : -(qK H h + h * fracKernel H d) ≤ S - qK H (d + n * h) := by linarith
  have e3 := sq_le_sq' e2 e1
  nlinarith [sq_nonneg (qK H h - h * fracKernel H d)]

theorem fK_sq {H x : ℝ} (hH' : H < 1 / 2) (hx : 0 ≤ x) :
    fracKernel H x ^ 2 = x ^ (2 * H - 1) * (1 / Real.Gamma (H + 1 / 2) ^ 2) := by
  rcases hx.eq_or_lt with h0 | h0
  · subst h0
    rw [fK_zero hH', Real.zero_rpow (by linarith)]
    ring
  · have h1 : x ^ (2 * H - 1) = x ^ (H - 1 / 2) * x ^ (H - 1 / 2) := by
      rw [← Real.rpow_add h0]; congr 1; ring
    unfold fracKernel
    rw [h1]
    ring

theorem fK_sq_int {H b : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => fracKernel H x ^ 2) volume 0 b := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (2 * H - 1) * (1 / Real.Gamma (H + 1 / 2) ^ 2))
      volume 0 b := (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at h1 ⊢
  exact h1.congr_fun (fun x hx => (fK_sq hH' hx.1.le).symm) measurableSet_Ioc

theorem fK_sq_integral {H b : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, fracKernel H x ^ 2
      = b ^ (2 * H) / (2 * H) * (1 / Real.Gamma (H + 1 / 2) ^ 2) := by
  have h1 : ∫ x in (0 : ℝ)..b, fracKernel H x ^ 2
      = ∫ x in (0 : ℝ)..b, x ^ (2 * H - 1) * (1 / Real.Gamma (H + 1 / 2) ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hb] at hx
    exact fK_sq hH' hx.1
  rw [h1, intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow (by linarith), sub_zero]

theorem fK_shift_int {H a t : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hat : a ≤ t) :
    IntervalIntegrable (fun s => fracKernel H (t - s) ^ 2) volume a t := by
  have h := (fK_sq_int hH hH' (b := t - a) (by linarith)).comp_sub_left t
  rw [sub_zero, sub_sub_cancel] at h
  exact h.symm

theorem fK_meas (H t : ℝ) : Measurable (fun s => fracKernel H (t - s)) := by
  unfold fracKernel
  fun_prop

theorem kz_memLp {H t : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (ht : 0 ≤ t) :
    MemLp (kz H t) 2 volume := by
  have hm : Measurable (kz H t) := (fK_meas H t).indicator measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have h1 : (fun s => kz H t s ^ 2)
      = (Set.Ioo (0 : ℝ) t).indicator (fun s => fracKernel H (t - s) ^ 2) := by
    funext s
    unfold kz
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) t
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]; norm_num
  rw [h1, integrable_indicator_iff measurableSet_Ioo]
  have h2 := fK_shift_int hH hH' ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at h2
  exact h2.mono_set Set.Ioo_subset_Ioc_self

theorem psiR_memLp {H T : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hT : 0 < T) (m : ℕ) :
    MemLp (psiR H T m) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have h1 : MemLp (fun s => ∑ i ∈ range (m + 1),
      T / (m + 1) * kz H ((i + 1) * (T / (m + 1))) s) 2 (volume.restrict (Set.Ioo 0 T)) := by
    refine memLp_finsetSum _ fun i _ => ?_
    exact ((kz_memLp hH hH' (by positivity)).restrict _).const_mul _
  exact h1

/-- The bound of the squared error on a cell of length `h` that ends at `t`. -/
noncomputable def cellF (H h t s : ℝ) : ℝ :=
  2 * qK H h ^ 2 + 2 * h ^ 2 * fracKernel H (t - s) ^ 2

theorem cellF_int {H h t : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hh : 0 ≤ h) :
    IntegrableOn (cellF H h t) (Set.Ioc (t - h) t) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  exact intervalIntegrable_const.add ((fK_shift_int hH hH' (by linarith)).const_mul _)

theorem cellF_integral {H h t : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hh : 0 ≤ h) :
    ∫ s in Set.Ioc (t - h) t, cellF H h t s
      = h * (2 * qK H h ^ 2
        + 2 * h * (h ^ (2 * H) / (2 * H) * (1 / Real.Gamma (H + 1 / 2) ^ 2))) := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  unfold cellF
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((fK_shift_int hH hH' (by linarith)).const_mul _),
    intervalIntegral.integral_const_mul (2 * h ^ 2) (fun s => fracKernel H (t - s) ^ 2),
    intervalIntegral.integral_const,
    intervalIntegral.integral_comp_sub_left (fun x => fracKernel H x ^ 2) t,
    sub_self, sub_sub_cancel, fK_sq_integral hH hH' hh, smul_eq_mul]
  ring

theorem cellF_nonneg (H h t s : ℝ) : 0 ≤ cellF H h t s := by
  unfold cellF; positivity

theorem exists_cell {h s : ℝ} (m : ℕ) (h0 : 0 < s) (h1 : s ≤ (m : ℝ) * h) :
    ∃ j < m, (j : ℝ) * h < s ∧ s ≤ ((j : ℝ) + 1) * h := by
  induction m with
  | zero => simp at h1; linarith
  | succ m ih =>
    by_cases hc : s ≤ (m : ℝ) * h
    · obtain ⟨j, hj, h2⟩ := ih hc
      exact ⟨j, by omega, h2⟩
    · refine ⟨m, by omega, not_le.mp hc, ?_⟩
      push_cast at h1
      exact h1

theorem sq_integral_le {H T : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hT : 0 < T) (m : ℕ) :
    ∫ s in Set.Ioo (0 : ℝ) T, (psiR H T m s - psiL H T s) ^ 2
      ≤ T * (2 * qK H (T / (m + 1)) ^ 2 + 2 * (T / (m + 1)) *
        ((T / (m + 1)) ^ (2 * H) / (2 * H) * (1 / Real.Gamma (H + 1 / 2) ^ 2))) := by
  have hh : 0 < T / ((m : ℝ) + 1) := by positivity
  have hhT : (((m + 1 : ℕ) : ℝ)) * (T / (m + 1)) = T := by push_cast; field_simp
  set h := T / ((m : ℝ) + 1) with hdef
  set f : ℕ → ℝ → ℝ := fun j => (Set.Ioc (((j : ℝ) + 1) * h - h) (((j : ℝ) + 1) * h)).indicator
    (cellF H h (((j : ℝ) + 1) * h)) with hf
  have hfi : ∀ j, Integrable (f j) volume := fun j =>
    (integrable_indicator_iff measurableSet_Ioc).mpr (cellF_int hH hH' hh.le)
  have hfn : ∀ j s, 0 ≤ f j s := fun j s =>
    Set.indicator_nonneg (fun s _ => cellF_nonneg H h _ s) s
  have hFi : Integrable (fun s => ∑ j ∈ range (m + 1), f j s) volume :=
    integrable_finsetSum _ fun j _ => hfi j
  have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) T,
      (psiR H T m s - psiL H T s) ^ 2 ≤ ∑ j ∈ range (m + 1), f j s := by
    intro s hs
    obtain ⟨j, hj, h1, h2⟩ := exists_cell (h := h) (m + 1) hs.1 (by rw [hhT]; exact hs.2.le)
    have h3 := cell_bound hH hH' hT m j hj hs.1 hs.2 h1 h2
    have h4 : f j s = cellF H h (((j : ℝ) + 1) * h) s :=
      Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨by linarith, h2⟩) _
    refine (h3.trans (le_of_eq ?_)).trans
      (Finset.single_le_sum (fun i _ => hfn i s) (Finset.mem_range.mpr hj))
    rw [h4]; rfl
  calc ∫ s in Set.Ioo (0 : ℝ) T, (psiR H T m s - psiL H T s) ^ 2
      ≤ ∫ s in Set.Ioo (0 : ℝ) T, ∑ j ∈ range (m + 1), f j s := by
        refine integral_mono_of_nonneg (ae_of_all _ fun s => sq_nonneg _) hFi.integrableOn ?_
        exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hpt)
    _ ≤ ∫ s, ∑ j ∈ range (m + 1), f j s :=
        setIntegral_le_integral hFi (ae_of_all _ fun s => Finset.sum_nonneg fun j _ => hfn j s)
    _ = ∑ j ∈ range (m + 1), ∫ s, f j s := integral_finsetSum _ fun j _ => hfi j
    _ = ∑ j ∈ range (m + 1), h * (2 * qK H h ^ 2
        + 2 * h * (h ^ (2 * H) / (2 * H) * (1 / Real.Gamma (H + 1 / 2) ^ 2))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hf]
        simp only
        rw [integral_indicator measurableSet_Ioc, cellF_integral hH hH' hh.le]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hhT]

theorem psi_conv {H T : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hT : 0 < T) :
    Tendsto (fun m => ∫ s in Set.Ioo (0 : ℝ) T, (psiR H T m s - psiL H T s) ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => T / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hc : Continuous (fun h : ℝ => T * (2 * qK H h ^ 2 + 2 * h *
        (h ^ (2 * H) / (2 * H) * (1 / Real.Gamma (H + 1 / 2) ^ 2)))) := by
    have c1 : Continuous (fun h : ℝ => h ^ (H + 1 / 2)) :=
      Real.continuous_rpow_const (by linarith)
    have c2 : Continuous (fun h : ℝ => h ^ (2 * H)) :=
      Real.continuous_rpow_const (by linarith)
    unfold qK
    fun_prop
  have h2 := (hc.tendsto 0).comp h1
  have h3 : T * (2 * qK H 0 ^ 2 + 2 * 0 *
        ((0 : ℝ) ^ (2 * H) / (2 * H) * (1 / Real.Gamma (H + 1 / 2) ^ 2))) = 0 := by
    unfold qK
    rw [Real.zero_rpow (by linarith : H + 1 / 2 ≠ 0)]
    ring
  rw [h3] at h2
  exact squeeze_zero (fun m => integral_nonneg fun s => sq_nonneg _)
    (fun m => sq_integral_le hH hH' hT m) h2

end RV

end

/-! ## Limit of the exponent -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory Filter Finset
open scoped Topology

namespace RV

/-- Linearity of the integral for three terms. -/
theorem lim_lin {μ : Measure ℝ} {f g h : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (a b c : ℝ) :
    ∫ s, (a * f s + b * g s + c * h s) ∂μ
      = a * (∫ s, f s ∂μ) + b * (∫ s, g s ∂μ) + c * ∫ s, h s ∂μ := by
  have i1 : Integrable (fun s => a * f s + b * g s) μ := (hf.const_mul a).add (hg.const_mul b)
  rw [integral_add i1 (hh.const_mul c), integral_add (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Cauchy-Schwarz for square integrable real functions. -/
theorem lim_cs {μ : Measure ℝ} {d g : ℝ → ℝ} (hd : MemLp d 2 μ) (hg : MemLp g 2 μ) :
    (∫ s, d s * g s ∂μ) ^ 2 ≤ (∫ s, d s ^ 2 ∂μ) * ∫ s, g s ^ 2 ∂μ := by
  have h1 : Integrable (fun s => d s ^ 2) μ := hd.integrable_sq
  have h2 : Integrable (fun s => g s ^ 2) μ := hg.integrable_sq
  have h3 : Integrable (fun s => d s * g s) μ := hd.integrable_mul hg
  have key : ∀ t : ℝ, 0 ≤ (∫ s, d s ^ 2 ∂μ) * (t * t) + (2 * ∫ s, d s * g s ∂μ) * t
      + ∫ s, g s ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ s, (d s * t + g s) ^ 2 ∂μ := integral_nonneg fun s => sq_nonneg _
    have e : ∫ s, (d s * t + g s) ^ 2 ∂μ
        = ∫ s, ((t * t) * d s ^ 2 + (2 * t) * (d s * g s) + 1 * g s ^ 2) ∂μ := by
      congr 1; funext s; ring
    rw [e, lim_lin h1 h3 h2] at h0
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

theorem lim_mul_bdd {μ : Measure ℝ} {F g : ℝ → ℝ} (hF : MemLp F 2 μ)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ᵐ s ∂μ, |g s| ≤ C) :
    MemLp (fun s => F s * g s) 2 μ := by
  refine MemLp.of_le_mul (c := C) hF (hF.1.mul hg) ?_
  filter_upwards [hC] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

/-- Strong convergence in `L²` gives convergence against a fixed `L²` function. -/
theorem lim_B {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {F g : ℝ → ℝ} (hf : ∀ m, MemLp (f m) 2 μ)
    (hF : MemLp F 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun m => ∫ s, (f m s - F s) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ s, f m s * g s ∂μ) atTop (𝓝 (∫ s, F s * g s ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun m => √((∫ s, (f m s - F s) ^ 2 ∂μ) * ∫ s, g s ^ 2 ∂μ)) atTop (𝓝 0) := by
    have := (h.mul_const (∫ s, g s ^ 2 ∂μ)).sqrt
    simpa using this
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h2
  have e : (∫ s, f m s * g s ∂μ) - ∫ s, F s * g s ∂μ = ∫ s, (f m s - F s) * g s ∂μ := by
    have i1 : Integrable (fun s => f m s * g s) μ := (hf m).integrable_mul hg
    have i2 : Integrable (fun s => F s * g s) μ := hF.integrable_mul hg
    rw [← integral_sub i1 i2]
    congr 1; funext s; ring
  rw [e, Real.norm_eq_abs]
  exact Real.abs_le_sqrt (lim_cs ((hf m).sub hF) hg)

/-- Strong convergence in `L²` gives convergence of the squares against a bounded function. -/
theorem lim_C {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {F g : ℝ → ℝ} (hf : ∀ m, MemLp (f m) 2 μ)
    (hF : MemLp F 2 μ) (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : ∀ᵐ s ∂μ, |g s| ≤ C)
    (h : Tendsto (fun m => ∫ s, (f m s - F s) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ s, f m s ^ 2 * g s ∂μ) atTop (𝓝 (∫ s, F s ^ 2 * g s ∂μ)) := by
  have hFg := lim_mul_bdd hF hg hC
  have h1 : Tendsto (fun m => ∫ s, (f m s - F s) ^ 2 * g s ∂μ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m => C * ∫ s, (f m s - F s) ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using h.const_mul C
    refine squeeze_zero_norm (fun m => ?_) h2
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hf m).sub hF).integrable_sq.const_mul C) ?_
    filter_upwards [hC] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have h3 := (h1.add ((lim_B hf hF hFg h).const_mul 2)).sub_const (∫ s, F s * (F s * g s) ∂μ)
  have e0 : 0 + 2 * (∫ s, F s * (F s * g s) ∂μ) - ∫ s, F s * (F s * g s) ∂μ
      = ∫ s, F s ^ 2 * g s ∂μ := by
    have : ∫ s, F s ^ 2 * g s ∂μ = ∫ s, F s * (F s * g s) ∂μ := by
      congr 1; funext s; ring
    rw [this]; ring
  rw [e0] at h3
  refine h3.congr fun m => ?_
  have hd : MemLp (fun s => f m s - F s) 2 μ := (hf m).sub hF
  have i1 : Integrable (fun s => (f m s - F s) ^ 2 * g s) μ := by
    refine (hd.integrable_mul (lim_mul_bdd hd hg hC)).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.mul_apply]; ring
  have i2 : Integrable (fun s => f m s * (F s * g s)) μ := (hf m).integrable_mul hFg
  have i3 : Integrable (fun s => F s * (F s * g s)) μ := hF.integrable_mul hFg
  have e1 : ∫ s, f m s ^ 2 * g s ∂μ = ∫ s, (1 * ((f m s - F s) ^ 2 * g s)
      + 2 * (f m s * (F s * g s)) + (-1) * (F s * (F s * g s))) ∂μ := by
    congr 1; funext s; ring
  rw [e1, lim_lin i1 i2 i3]
  ring

/-- Riemann sums with right end points. -/
theorem lim_A {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hx : Continuous x) :
    Tendsto (fun m : ℕ => ∑ i ∈ range (m + 1), T / (m + 1) * x ((i + 1) * (T / (m + 1)))) atTop
      (𝓝 (∫ s in Set.Ioo (0 : ℝ) T, x s)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le, Metric.tendsto_atTop]
  intro e he
  have huc : UniformContinuousOn x (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hx.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hu⟩ := huc (e / (2 * T)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  refine ⟨N, fun m hm => ?_⟩
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  set h : ℝ := T / (m + 1) with hh
  have hpos : 0 < h := by positivity
  have hmul : ((m : ℝ) + 1) * h = T := by rw [hh]; field_simp
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hm1]
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hsum : ∑ i ∈ range (m + 1), ∫ s in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), x s
      = ∫ s in (0 : ℝ)..T, x s := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := x) (μ := volume)
      (a := fun i : ℕ => (i : ℝ) * h) (n := m + 1) (fun k _ => hx.intervalIntegrable _ _)
    rw [this]
    congr 1
    · simp
    · push_cast; exact hmul
  rw [Real.dist_eq, ← hsum, ← sum_sub_distrib]
  have hcell : ∀ i ∈ range (m + 1),
      |h * x ((i + 1) * h) - ∫ s in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), x s|
        ≤ e / (2 * T) * h := by
    intro i hi
    have him : (i : ℝ) + 1 ≤ m + 1 := by
      have : i + 1 ≤ m + 1 := mem_range.1 hi
      exact_mod_cast this
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hle : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hT1 : ((i : ℝ) + 1) * h ≤ T := by
      rw [← hmul]; exact mul_le_mul_of_nonneg_right him hpos.le
    have e1 : h * x ((i + 1) * h) = ∫ _ in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), x ((i + 1) * h) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [e1, ← intervalIntegral.integral_sub (by simp) (hx.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := e / (2 * T))
      (a := (i : ℝ) * h) (b := ((i + 1 : ℕ) : ℝ) * h) (f := fun s => x ((i + 1) * h) - x s) ?_
    · refine hb.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by linarith)]; push_cast; ring
    · intro s hs
      rw [Set.uIoc_of_le hle] at hs
      obtain ⟨hs1, hs2⟩ := hs
      push_cast at hs2
      have h0 : 0 ≤ (i : ℝ) * h := by positivity
      have := hu ((i + 1) * h) ⟨by positivity, hT1⟩ s ⟨by linarith, by linarith⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; nlinarith)
      rw [Real.dist_eq] at this
      exact this.le
  calc _ ≤ ∑ i ∈ range (m + 1), e / (2 * T) * h :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hcell)
    _ = e / (2 * T) * ((m + 1) * h) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ = e / 2 := by rw [hmul]; field_simp
    _ < e := by linarith

theorem psiL_memLp {H T : ℝ} (hH : 0 < H) :
    MemLp (psiL H T) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have hm : Measurable (psiL H T) := by
    unfold psiL
    refine Measurable.indicator ?_ measurableSet_Ioo
    exact ((measurable_const.sub measurable_id).pow_const _).div_const _
  refine MemLp.of_bound hm.aestronglyMeasurable (T ^ (H + 1 / 2) / Real.Gamma (H + 3 / 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hG : 0 < Real.Gamma (H + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : 0 ≤ T - s := by linarith [hs.2]
  unfold psiL
  rw [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr
  linarith [hs.1]

/-- A continuous function is bounded on `(0, T)`. -/
theorem lim_bdd (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ C, ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) T)), |g s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact hC s ⟨hs.1.le, hs.2.le⟩

theorem lim_memLp (T : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) := by
  obtain ⟨C, hC⟩ := lim_bdd T hg
  exact MemLp.of_bound hg.aestronglyMeasurable C hC

/-- `expo` is an affine combination of integrals that are linear in `ψ` or in `ψ²`. -/
theorem expo_eq {T : ℝ} (σ₀ κ₁ κ₂ θ β ε l q : ℝ) {ψ x : ℝ → ℝ} (hx : Continuous x)
    (hψ : MemLp ψ 2 (volume.restrict (Set.Ioo 0 T))) (A : ℝ) :
    expo T σ₀ κ₁ κ₂ θ β ε l q ψ x A =
      -q * (A - σ₀ * T - ∫ s in Set.Ioo (0 : ℝ) T, ψ s * ((κ₁ + κ₂ * x s) * (θ - x s)))
      - 1 / 2 * ((∫ s in Set.Ioo (0 : ℝ) T, x s ^ 2)
          - 2 * q * β * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s ^ 2)
          + q ^ 2 * β ^ 2 * ∫ s in Set.Ioo (0 : ℝ) T, ψ s ^ 2 * x s ^ 2)
      - 1 / 2 * ((∫ _ in Set.Ioo (0 : ℝ) T, l ^ 2)
          - 2 * l * q * ε * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s)
          + q ^ 2 * ε ^ 2 * ∫ s in Set.Ioo (0 : ℝ) T, ψ s ^ 2 * x s ^ 2) := by
  have hx2 : Continuous fun s => x s ^ 2 := hx.pow 2
  obtain ⟨C, hC⟩ := lim_bdd T hx
  have i0 : Integrable (fun s => x s ^ 2) (volume.restrict (Set.Ioo 0 T)) :=
    (lim_memLp T hx).integrable_sq
  have i1 : Integrable (fun s => ψ s * x s ^ 2) (volume.restrict (Set.Ioo 0 T)) :=
    hψ.integrable_mul (lim_memLp T hx2)
  have i2 : Integrable (fun s => ψ s * x s) (volume.restrict (Set.Ioo 0 T)) :=
    hψ.integrable_mul (lim_memLp T hx)
  have i3 : Integrable (fun s => ψ s ^ 2 * x s ^ 2) (volume.restrict (Set.Ioo 0 T)) := by
    refine (lim_mul_bdd hψ hx.aestronglyMeasurable hC).integrable_sq.congr
      (Eventually.of_forall fun s => ?_)
    ring
  have i4 : Integrable (fun _ : ℝ => l ^ 2) (volume.restrict (Set.Ioo 0 T)) :=
    integrable_const _
  have e1 : ∫ s in Set.Ioo (0 : ℝ) T, (x s * (1 - q * β * ψ s)) ^ 2
      = (∫ s in Set.Ioo (0 : ℝ) T, x s ^ 2)
          - 2 * q * β * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s ^ 2)
          + q ^ 2 * β ^ 2 * ∫ s in Set.Ioo (0 : ℝ) T, ψ s ^ 2 * x s ^ 2 := by
    have e : ∫ s in Set.Ioo (0 : ℝ) T, (x s * (1 - q * β * ψ s)) ^ 2
        = ∫ s in Set.Ioo (0 : ℝ) T, (1 * x s ^ 2 + (-(2 * q * β)) * (ψ s * x s ^ 2)
          + (q ^ 2 * β ^ 2) * (ψ s ^ 2 * x s ^ 2)) := by
      congr 1; funext s; ring
    rw [e, lim_lin i0 i1 i3]
    ring
  have e2 : ∫ s in Set.Ioo (0 : ℝ) T, (l - q * ε * (ψ s * x s)) ^ 2
      = (∫ _ in Set.Ioo (0 : ℝ) T, l ^ 2)
          - 2 * l * q * ε * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s)
          + q ^ 2 * ε ^ 2 * ∫ s in Set.Ioo (0 : ℝ) T, ψ s ^ 2 * x s ^ 2 := by
    have e : ∫ s in Set.Ioo (0 : ℝ) T, (l - q * ε * (ψ s * x s)) ^ 2
        = ∫ s in Set.Ioo (0 : ℝ) T, (1 * l ^ 2 + (-(2 * l * q * ε)) * (ψ s * x s)
          + (q ^ 2 * ε ^ 2) * (ψ s ^ 2 * x s ^ 2)) := by
      congr 1; funext s; ring
    rw [e, lim_lin i4 i2 i3]
    ring
  unfold expo
  rw [e1, e2]

theorem expo_tendsto {H T : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hT : 0 < T)
    (σ₀ κ₁ κ₂ θ β ε l q : ℝ) {x : ℝ → ℝ} (hx : Continuous x) :
    Tendsto (fun m : ℕ => expo T σ₀ κ₁ κ₂ θ β ε l q (psiR H T m) x
        (∑ i ∈ range (m + 1), T / (m + 1) * x ((i + 1) * (T / (m + 1))))) atTop
      (𝓝 (expo T σ₀ κ₁ κ₂ θ β ε l q (psiL H T) x (∫ s in Set.Ioo (0 : ℝ) T, x s))) := by
  have hR := psiR_memLp hH hH' hT
  have hL : MemLp (psiL H T) 2 (volume.restrict (Set.Ioo 0 T)) := psiL_memLp hH
  have hc := psi_conv hH hH' hT
  have hx2 : Continuous fun s => x s ^ 2 := hx.pow 2
  have hg : Continuous fun s => (κ₁ + κ₂ * x s) * (θ - x s) := by fun_prop
  obtain ⟨C, hC⟩ := lim_bdd T hx2
  have t1 := lim_B hR hL (lim_memLp T hg) hc
  have t2 := lim_B hR hL (lim_memLp T hx2) hc
  have t3 := lim_B hR hL (lim_memLp T hx) hc
  have t4 := lim_C hR hL hx2.aestronglyMeasurable hC hc
  rw [expo_eq σ₀ κ₁ κ₂ θ β ε l q hx hL]
  simp_rw [fun m => expo_eq σ₀ κ₁ κ₂ θ β ε l q hx (hR m)]
  exact ((((lim_A hT hx).sub_const _).sub t1).const_mul _).sub
    (((tendsto_const_nhds.sub (t2.const_mul _)).add (t4.const_mul _)).const_mul _) |>.sub
    (((tendsto_const_nhds.sub (t3.const_mul _)).add (t4.const_mul _)).const_mul _)

end RV

end

/-! ## Lower bound of the exponent -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory Filter Finset
open scoped Topology

namespace RV

theorem low_pointwise {p x m η q v k : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hη : 0 < η)
    (hk : 0 ≤ k) (hq : q * v * p ≤ η) :
    -((max (1 - m * p) 0) ^ 2 / (2 * η * p))
      ≤ k * p + (m * (p * x) - x) + η * (p * x ^ 2) - q / 2 * v * (p ^ 2 * x ^ 2) := by
  have h1 : 0 ≤ p * x ^ 2 / 2 * (η - q * v * p) :=
    mul_nonneg (by positivity) (by linarith)
  have h2 : 1 - m * p ≤ max (1 - m * p) 0 := le_max_left _ _
  have h3 : (1 - m * p) * x ≤ max (1 - m * p) 0 * x := mul_le_mul_of_nonneg_right h2 hx
  have h4 : 0 ≤ (max (1 - m * p) 0 - η * p * x) ^ 2 / (2 * η * p) := by positivity
  have h5 : (max (1 - m * p) 0 - η * p * x) ^ 2 / (2 * η * p)
      = (max (1 - m * p) 0) ^ 2 / (2 * η * p) - max (1 - m * p) 0 * x + η / 2 * p * x ^ 2 := by
    field_simp
    ring
  have h6 : 0 ≤ k * p := by positivity
  nlinarith [h1, h3, h4, h5, h6]

theorem psiL_eq {H T s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    psiL H T s = (T - s) ^ (H + 1 / 2) / Real.Gamma (H + 3 / 2) := by
  simp only [psiL, Set.indicator_of_mem hs]

theorem psiL_pos {H T s : ℝ} (hH : 0 < H) (hs : s ∈ Set.Ioo (0 : ℝ) T) : 0 < psiL H T s := by
  rw [psiL_eq hs]
  exact div_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _)
    (Real.Gamma_pos_of_pos (by linarith))

theorem psiL_le {H T s : ℝ} (hH : 0 < H) (hs : s ∈ Set.Ioo (0 : ℝ) T) :
    psiL H T s ≤ T ^ (H + 1 / 2) / Real.Gamma (H + 3 / 2) := by
  rw [psiL_eq hs]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by linarith [hs.2]) (by linarith [hs.1]) (by linarith))
    (Real.Gamma_pos_of_pos (by linarith)).le

theorem psiL_measurable (H T : ℝ) : Measurable (psiL H T) := by
  unfold psiL
  exact (((measurable_const.sub measurable_id).pow_const _).div_const _).indicator
    measurableSet_Ioo

theorem low_dom_integrable {H T : ℝ} (hH' : H < 1 / 2) (hT : 0 < T) :
    IntegrableOn (fun s => (T - s) ^ (-(H + 1 / 2))) (Set.Ioo (0 : ℝ) T) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := T) (b := 0)
    (r := -(H + 1 / 2)) (by linarith)).comp_sub_left T
  rw [sub_self, sub_zero] at h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 h

theorem low_gap {H T η δ : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hT : 0 < T) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ m : ℝ, IntegrableOn (fun s => (max (1 - m * psiL H T s) 0) ^ 2 / (2 * η * psiL H T s))
        (Set.Ioo (0 : ℝ) T) ∧
      ∫ s in Set.Ioo (0 : ℝ) T, (max (1 - m * psiL H T s) 0) ^ 2 / (2 * η * psiL H T s) ≤ δ := by
  set F : ℕ → ℝ → ℝ := fun n s => (max (1 - (n : ℝ) * psiL H T s) 0) ^ 2 / (2 * η * psiL H T s)
    with hF
  set B : ℝ → ℝ := fun s => Real.Gamma (H + 3 / 2) / (2 * η) * (T - s) ^ (-(H + 1 / 2)) with hB
  have hG : 0 < Real.Gamma (H + 3 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hm : ∀ n, Measurable (F n) := fun n =>
    (((measurable_const.sub ((psiL_measurable H T).const_mul _)).max measurable_const).pow_const
      _).div ((psiL_measurable H T).const_mul _)
  have hBi : IntegrableOn B (Set.Ioo (0 : ℝ) T) := (low_dom_integrable hH' hT).const_mul _
  have hb : ∀ n, ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) T)), ‖F n s‖ ≤ B s := by
    intro n
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
    have hp := psiL_pos hH hs
    have h0 : 0 ≤ F n s := by simp only [hF]; positivity
    have hBe : B s = 1 / (2 * η * psiL H T s) := by
      have hpow : 0 < (T - s) ^ (H + 1 / 2) := Real.rpow_pos_of_pos (by linarith [hs.2]) _
      simp only [hB]
      rw [psiL_eq hs, Real.rpow_neg (by linarith [hs.2])]
      field_simp
    rw [Real.norm_of_nonneg h0, hBe]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine pow_le_one₀ (le_max_right _ _) (max_le ?_ zero_le_one)
    have : 0 ≤ (n : ℝ) * psiL H T s := by positivity
    linarith
  have hlim : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      Tendsto (fun n => F n s) atTop (𝓝 0) := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_)
    have hp := psiL_pos hH hs
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / psiL H T s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 1 ≤ (n : ℝ) * psiL H T s := by
      have h2 : 1 / psiL H T s ≤ n := hN.trans (by exact_mod_cast hn)
      rwa [div_le_iff₀ hp] at h2
    simp only [hF]
    rw [max_eq_right (by linarith)]
    simp
  have ht := tendsto_integral_of_dominated_convergence B (fun n => (hm n).aestronglyMeasurable)
    hBi hb hlim
  rw [integral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_le_nhds hδ)).exists
  exact ⟨n, hBi.mono' (hm n).aestronglyMeasurable (hb n), hn⟩

theorem low_int {T C : ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (hC : ∀ s ∈ Set.Ioo (0 : ℝ) T, |f s| ≤ C) : IntegrableOn f (Set.Ioo (0 : ℝ) T) :=
  Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => hC s hs))

theorem low_lin3 {ν : Measure ℝ} {f g h : ℝ → ℝ} (a b c : ℝ) (hf : Integrable f ν)
    (hg : Integrable g ν) (hh : Integrable h ν) :
    ∫ s, (a * f s + b * g s + c * h s) ∂ν
      = a * (∫ s, f s ∂ν) + b * (∫ s, g s ∂ν) + c * (∫ s, h s ∂ν) := by
  have hs : Integrable (fun s => a * f s + b * g s) ν := (hf.const_mul a).add (hg.const_mul b)
  rw [integral_add hs (hh.const_mul c),
    integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul,
    integral_const_mul]

theorem expo_expand {T σ₀ κ₁ κ₂ θ β ε l q : ℝ} {ψ x : ℝ → ℝ} (hT : 0 < T)
    (i0 : IntegrableOn ψ (Set.Ioo (0 : ℝ) T))
    (i1 : IntegrableOn (fun s => ψ s * x s) (Set.Ioo (0 : ℝ) T))
    (i2 : IntegrableOn (fun s => ψ s * x s ^ 2) (Set.Ioo (0 : ℝ) T))
    (i3 : IntegrableOn (fun s => ψ s ^ 2 * x s ^ 2) (Set.Ioo (0 : ℝ) T))
    (i4 : IntegrableOn (fun s => x s ^ 2) (Set.Ioo (0 : ℝ) T))
    (i5 : IntegrableOn x (Set.Ioo (0 : ℝ) T)) :
    expo T σ₀ κ₁ κ₂ θ β ε l q ψ x (∫ s in Set.Ioo (0 : ℝ) T, x s)
      = -(1 / 2) * (∫ s in Set.Ioo (0 : ℝ) T, x s ^ 2) - l ^ 2 * T / 2 + q * (σ₀ * T)
        + q * ∫ s in Set.Ioo (0 : ℝ) T, (κ₁ * θ * ψ s + ((κ₂ * θ - κ₁ + l * ε) * (ψ s * x s) - x s)
          + (β - κ₂) * (ψ s * x s ^ 2) - q / 2 * (β ^ 2 + ε ^ 2) * (ψ s ^ 2 * x s ^ 2)) := by
  have e1 : ∫ s in Set.Ioo (0 : ℝ) T, ψ s * ((κ₁ + κ₂ * x s) * (θ - x s))
      = κ₁ * θ * (∫ s in Set.Ioo (0 : ℝ) T, ψ s)
        + (κ₂ * θ - κ₁) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s)
        + (-κ₂) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s ^ 2) := by
    rw [← low_lin3 _ _ _ i0 i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  have e2 : ∫ s in Set.Ioo (0 : ℝ) T, (x s * (1 - q * β * ψ s)) ^ 2
      = 1 * (∫ s in Set.Ioo (0 : ℝ) T, x s ^ 2)
        + (-(2 * q * β)) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s ^ 2)
        + (q ^ 2 * β ^ 2) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s ^ 2 * x s ^ 2) := by
    rw [← low_lin3 _ _ _ i4 i2 i3]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  have ic : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) T) :=
    integrableOn_const (by simp)
  have ec : ∫ _ in Set.Ioo (0 : ℝ) T, (1 : ℝ) = T := by simp [hT.le]
  have e3 : ∫ s in Set.Ioo (0 : ℝ) T, (l - q * ε * (ψ s * x s)) ^ 2
      = l ^ 2 * T
        + (-(2 * l * q * ε)) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s)
        + (q ^ 2 * ε ^ 2) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s ^ 2 * x s ^ 2) := by
    have := low_lin3 (l ^ 2) (-(2 * l * q * ε)) (q ^ 2 * ε ^ 2) ic i1 i3
    rw [ec] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun s => by ring)
  have e4 : ∫ s in Set.Ioo (0 : ℝ) T, (κ₁ * θ * ψ s
          + ((κ₂ * θ - κ₁ + l * ε) * (ψ s * x s) - x s)
          + (β - κ₂) * (ψ s * x s ^ 2) - q / 2 * (β ^ 2 + ε ^ 2) * (ψ s ^ 2 * x s ^ 2))
      = κ₁ * θ * (∫ s in Set.Ioo (0 : ℝ) T, ψ s)
        + ((κ₂ * θ - κ₁ + l * ε) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s)
          - ∫ s in Set.Ioo (0 : ℝ) T, x s)
        + (β - κ₂) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s * x s ^ 2)
        - q / 2 * (β ^ 2 + ε ^ 2) * (∫ s in Set.Ioo (0 : ℝ) T, ψ s ^ 2 * x s ^ 2) := by
    have j1 := i0.const_mul (κ₁ * θ)
    have j2 : IntegrableOn (fun s => (κ₂ * θ - κ₁ + l * ε) * (ψ s * x s) - x s)
        (Set.Ioo (0 : ℝ) T) := (i1.const_mul _).sub i5
    have j3 := i2.const_mul (β - κ₂)
    have j4 := i3.const_mul (q / 2 * (β ^ 2 + ε ^ 2))
    have j5 : IntegrableOn (fun s => κ₁ * θ * ψ s
        + ((κ₂ * θ - κ₁ + l * ε) * (ψ s * x s) - x s)) (Set.Ioo (0 : ℝ) T) := j1.add j2
    have j6 : IntegrableOn (fun s => κ₁ * θ * ψ s
        + ((κ₂ * θ - κ₁ + l * ε) * (ψ s * x s) - x s) + (β - κ₂) * (ψ s * x s ^ 2))
        (Set.Ioo (0 : ℝ) T) := j5.add j3
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i1.const_mul _) i5, ← integral_add j1 j2, ← integral_add j5 j3,
      ← integral_sub j6 j4]
  unfold expo
  rw [e1, e2, e3, e4]
  ring

theorem expo_lower {H T σ₀ κ₁ κ₂ θ β ε : ℝ} (hH : 0 < H) (hH' : H < 1 / 2) (hT : 0 < T)
    (hσ : 0 < σ₀) (hθ : 0 < θ) (hε : 0 < ε) (h1 : 0 ≤ κ₁) (h2 : 0 ≤ κ₂) (hβ : κ₂ < β) :
    ∃ l q c : ℝ, 0 < c ∧ ∀ x : ℝ → ℝ, Continuous x → (∀ s, 0 ≤ x s) →
      c - 1 / 2 * (∫ s in Set.Ioo (0 : ℝ) T, x s ^ 2) - l ^ 2 * T / 2
        ≤ expo T σ₀ κ₁ κ₂ θ β ε l q (psiL H T) x (∫ s in Set.Ioo (0 : ℝ) T, x s) := by
  have hη : 0 < β - κ₂ := by linarith
  have hv : 0 < β ^ 2 + ε ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (h2.trans_lt hβ) 2) (sq_nonneg ε)
  have hδ : 0 < σ₀ * T / 2 := by positivity
  obtain ⟨m, hmi, hm⟩ := low_gap (H := H) (T := T) hH hH' hT hη hδ
  set P : ℝ := T ^ (H + 1 / 2) / Real.Gamma (H + 3 / 2) with hP
  have hP0 : 0 < P := div_pos (Real.rpow_pos_of_pos hT _) (Real.Gamma_pos_of_pos (by linarith))
  set q : ℝ := (β - κ₂) / ((β ^ 2 + ε ^ 2) * P) with hq
  have hq0 : 0 < q := by positivity
  have hqv : q * (β ^ 2 + ε ^ 2) * P = β - κ₂ := by
    rw [hq]; field_simp
  refine ⟨(m - κ₂ * θ + κ₁) / ε, q, q * (σ₀ * T / 2), by positivity, fun x hx hx0 => ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T)
    hx.continuousOn
  have hxM : ∀ s ∈ Set.Ioo (0 : ℝ) T, x s ≤ M := fun s hs =>
    (le_abs_self _).trans (hM s (Set.Ioo_subset_Icc_self hs))
  have hψm := psiL_measurable H T
  have hxm := hx.measurable
  have i0 : IntegrableOn (psiL H T) (Set.Ioo (0 : ℝ) T) :=
    low_int (C := P) hψm fun s hs => by
      rw [abs_of_pos (psiL_pos hH hs)]
      exact psiL_le hH hs
  have i5 : IntegrableOn x (Set.Ioo (0 : ℝ) T) :=
    low_int (C := M) hxm fun s hs => by
      rw [abs_of_nonneg (hx0 s)]
      exact hxM s hs
  have i4 : IntegrableOn (fun s => x s ^ 2) (Set.Ioo (0 : ℝ) T) :=
    low_int (C := M ^ 2) (hxm.pow_const 2) fun s hs => by
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (hx0 s) (hxM s hs) 2
  have i1 : IntegrableOn (fun s => psiL H T s * x s) (Set.Ioo (0 : ℝ) T) :=
    low_int (C := P * M) (hψm.mul hxm) fun s hs => by
      rw [abs_of_nonneg (mul_nonneg (psiL_pos hH hs).le (hx0 s))]
      exact mul_le_mul (psiL_le hH hs) (hxM s hs) (hx0 s) hP0.le
  have i2 : IntegrableOn (fun s => psiL H T s * x s ^ 2) (Set.Ioo (0 : ℝ) T) :=
    low_int (C := P * M ^ 2) (hψm.mul (hxm.pow_const 2)) fun s hs => by
      rw [abs_of_nonneg (mul_nonneg (psiL_pos hH hs).le (sq_nonneg _))]
      exact mul_le_mul (psiL_le hH hs) (pow_le_pow_left₀ (hx0 s) (hxM s hs) 2) (sq_nonneg _)
        hP0.le
  have i3 : IntegrableOn (fun s => psiL H T s ^ 2 * x s ^ 2) (Set.Ioo (0 : ℝ) T) :=
    low_int (C := P ^ 2 * M ^ 2) ((hψm.pow_const 2).mul (hxm.pow_const 2)) fun s hs => by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (psiL_pos hH hs).le (psiL_le hH hs) 2)
        (pow_le_pow_left₀ (hx0 s) (hxM s hs) 2) (sq_nonneg _) (sq_nonneg _)
  rw [expo_expand hT i0 i1 i2 i3 i4 i5]
  have hl : κ₂ * θ - κ₁ + (m - κ₂ * θ + κ₁) / ε * ε = m := by
    rw [div_mul_cancel₀ _ hε.ne']; ring
  rw [hl]
  have hlow : -(∫ s in Set.Ioo (0 : ℝ) T,
        (max (1 - m * psiL H T s) 0) ^ 2 / (2 * (β - κ₂) * psiL H T s))
      ≤ ∫ s in Set.Ioo (0 : ℝ) T, (κ₁ * θ * psiL H T s + (m * (psiL H T s * x s) - x s)
          + (β - κ₂) * (psiL H T s * x s ^ 2)
          - q / 2 * (β ^ 2 + ε ^ 2) * (psiL H T s ^ 2 * x s ^ 2)) := by
    rw [← integral_neg]
    refine setIntegral_mono_on hmi.neg ?_ measurableSet_Ioo fun s hs => ?_
    · exact (((i0.const_mul _).add ((i1.const_mul _).sub i5)).add (i2.const_mul _)).sub
        (i3.const_mul _)
    · refine low_pointwise (psiL_pos hH hs) (hx0 s) hη (by positivity) ?_
      rw [← hqv]
      exact mul_le_mul_of_nonneg_left (psiL_le hH hs) (by positivity)
  have hfin := mul_le_mul_of_nonneg_left ((neg_le_neg hm).trans hlow) hq0.le
  linarith [hfin]

end RV

end

/-! ## The averaged volatility equation -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory ProbabilityTheory Filter Finset RC
open scoped NNReal ENNReal Topology

namespace RV

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B W₀ W₁ : ℝ≥0 → Ω → ℝ}

lemma ito_sum (n : ℕ) (G : ℕ → ℝ → Ω → ℝ) (I : ℕ → Ω → ℝ) (hG : ∀ i ω, Measurable fun s => G i s ω)
    (h : ∀ i, IsItoIntegral P 𝓕 B (G i) (I i)) :
    IsItoIntegral P 𝓕 B (fun s ω => ∑ i ∈ range n, G i s ω) (fun ω => ∑ i ∈ range n, I i ω) := by
  induction n with
  | zero =>
    have := ito_simple (P := P) (B := B) (constS 𝓕 0 0)
    convert this using 1
    · ext s ω; rw [constS_val]; simp
    · ext ω; rw [constS_integ]; simp
  | succ n ih =>
    simp_rw [sum_range_succ]
    exact ito_add (fun ω => Finset.measurable_sum _ fun i _ => hG i ω) ih (h n)

lemma kz_meas (H t : ℝ) : Measurable (kz H t) := (fK_meas H t).indicator measurableSet_Ioo

lemma psiR_meas (H T : ℝ) (n : ℕ) : Measurable (psiR H T n) := by
  unfold psiR
  exact Finset.measurable_sum _ fun i _ => (kz_meas H _).const_mul _

lemma node_le {T : ℝ} (hT : 0 < T) {n i : ℕ} (hi : i ∈ range (n + 1)) :
    ((i : ℝ) + 1) * (T / (n + 1)) ≤ T := by
  have h1 : (i : ℝ) + 1 ≤ n + 1 := by exact_mod_cast mem_range.1 hi
  have h2 : (0:ℝ) < n + 1 := by positivity
  calc ((i : ℝ) + 1) * (T / (n + 1)) ≤ (n + 1) * (T / (n + 1)) := by gcongr
    _ = T := by field_simp

lemma psiR_zero {H T : ℝ} (hT : 0 < T) (n : ℕ) {s : ℝ} (hs : T ≤ s) : psiR H T n s = 0 := by
  unfold psiR
  refine sum_eq_zero fun i hi => ?_
  rw [kz_zero ((node_le hT hi).trans hs), mul_zero]

/-- The squared size of an integrand that lives on `(0, T]`. -/
lemma qv_ioo {G : ℝ → Ω → ℝ} {ω : Ω} {T : ℝ} (f : ℝ → ℝ) (h : ∀ s ∈ Set.Ioo 0 T, G s ω = f s)
    (h' : ∀ s, T < s → G s ω = 0) (hf : IntegrableOn (fun s => f s ^ 2) (Set.Ioo 0 T)) :
    qv G ω = ENNReal.ofReal (∫ s in Set.Ioo 0 T, f s ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun s => sq_nonneg _)]
  have h1 : qv G ω = ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((G s ω)^2) := by
    unfold qv
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Ioi (0:ℝ)
    · by_cases hs' : s ≤ T
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show s ∈ Set.Ioc (0:ℝ) T from ⟨hs, hs'⟩)]
      · rw [Set.indicator_of_mem hs, Set.indicator_of_notMem (fun c => hs' c.2), h' s (not_le.1 hs')]
        simp
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun c => hs c.1)]
  rw [h1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s hs => by simp only [h s hs]

section Path

variable {H σ₀ θ ε κ₁ κ₂ β : ℝ} {σ : ℝ≥0 → Ω → ℝ}

lemma path_cont (hσ : IsVolatility P 𝓕 W₀ W₁ H σ₀ θ ε κ₁ κ₂ β σ) (ω : Ω) :
    Continuous fun s : ℝ => σ s.toNNReal ω := (hσ.continuous ω).comp continuous_real_toNNReal

lemma path_joint (hσ : IsVolatility P 𝓕 W₀ W₁ H σ₀ θ ε κ₁ κ₂ β σ) :
    Measurable fun a : ℝ × Ω => σ a.1.toNNReal a.2 :=
  H_joint σ hσ.continuous fun t => (hσ.adapted t).mono (𝓕.le t) le_rfl

lemma cont_bdd {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ C, ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 T)), |g s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, (ae_restrict_iff' measurableSet_Ioo).2
    (ae_of_all _ fun s hs => hC s (Set.Ioo_subset_Icc_self hs))⟩

lemma mem_mul {T : ℝ} {F g : ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (Set.Ioo 0 T)))
    (hg : Continuous g) : MemLp (fun s => F s * g s) 2 (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨C, hC⟩ := cont_bdd (T := T) hg
  exact lim_mul_bdd hF hg.aestronglyMeasurable hC

lemma mem_cont {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Set.Ioo 0 T)) := by
  have := mem_mul (T := T) (memLp_const (1:ℝ)) hg
  simpa using this

/-- The averaged volatility equation at the nodes, for one path. -/
lemma drift_sum (hH : 0 < H) (hH' : H < 1 / 2) {T : ℝ} (hT : 0 < T) (n : ℕ) {b : ℝ → ℝ}
    (hb : Continuous b) :
    ∑ i ∈ range (n + 1), T / (n + 1) * (∫ s in (0:ℝ)..((i + 1) * (T / (n + 1))),
        fracKernel H ((i + 1) * (T / (n + 1)) - s) * b s)
      = ∫ s in Set.Ioo 0 T, psiR H T n s * b s := by
  have hint : ∀ i : ℕ, Integrable (fun s => kz H ((i + 1) * (T / (n + 1))) s * b s)
      (volume.restrict (Set.Ioo 0 T)) := fun i =>
    (mem_mul ((kz_memLp hH hH' (by positivity)).restrict _) hb).integrable one_le_two
  have e : ∀ s, psiR H T n s * b s
      = ∑ i ∈ range (n + 1), T / (n + 1) * (kz H ((i + 1) * (T / (n + 1))) s * b s) := by
    intro s; unfold psiR; rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul]
  congr 1
  have hle := node_le hT hi
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  have e2 : ∀ s, kz H ((i + 1) * (T / (n + 1))) s * b s
      = (Set.Ioo (0:ℝ) ((i + 1) * (T / (n + 1)))).indicator
        (fun s => fracKernel H ((i + 1) * (T / (n + 1)) - s) * b s) s := by
    intro s; unfold kz; simp only [Set.indicator]; split_ifs <;> simp
  simp_rw [e2]
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.2 (Set.Ioo_subset_Ioo_right hle)]

/-- The exponential inequality for the averaged equation with `n + 1` nodes. -/
lemma level (h : IsBrownianPair P 𝓕 W₀ W₁) (hσ : IsVolatility P 𝓕 W₀ W₁ H σ₀ θ ε κ₁ κ₂ β σ)
    (hH : 0 < H) (hH' : H < 1 / 2) {T : ℝ≥0} (hT : 0 < T) {M : Ω → ℝ}
    (hM : IsItoIntegral P 𝓕 W₀
      (fun s ω => (Set.Ioo (0 : ℝ) T).indicator (fun s => σ s.toNNReal ω) s) M) (l q : ℝ) (n : ℕ) :
    ∃ f : Ω → ℝ≥0∞, AEMeasurable f P ∧ ∫⁻ ω, f ω ∂P ≤ 1 ∧ ∀ᵐ ω ∂P, f ω
      = ENNReal.ofReal (Real.exp (M ω + l * (W₁ T ω - W₁ 0 ω)
        + expo T σ₀ κ₁ κ₂ θ β ε l q (psiR H T n) (fun s => σ s.toNNReal ω)
          (∑ i ∈ range (n + 1), (T:ℝ) / (n + 1) * σ (((i:ℝ) + 1) * ((T:ℝ) / (n + 1))).toNNReal ω))) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  let t : ℕ → ℝ≥0 := fun i => (i + 1) * (T / (n + 1))
  have ht : ∀ i, ((t i : ℝ≥0) : ℝ) = ((i:ℝ) + 1) * ((T:ℝ) / (n + 1)) := fun i => by simp [t]
  choose I₀ I₁ hI₀ hI₁ hE using fun i => hσ.equation (t i)
  have hψm := psiR_meas H T n
  have hxj := path_joint hσ
  have hxm : ∀ ω, Measurable fun s : ℝ => σ s.toNNReal ω := fun ω => (path_cont hσ ω).measurable
  have hterm : ∀ (i : ℕ) (s : ℝ) (ω : Ω), (Set.Ioo (0 : ℝ) (t i)).indicator
      (fun s => fracKernel H (t i - s) * σ s.toNNReal ω) s
      = kz H (((i:ℝ) + 1) * ((T:ℝ) / (n + 1))) s * σ s.toNNReal ω := by
    intro i s ω; rw [ht]; unfold kz; simp only [Set.indicator]; split_ifs <;> simp
  have hJ : ∀ {B : ℝ≥0 → Ω → ℝ} {I : ℕ → Ω → ℝ}, (∀ i, IsItoIntegral P 𝓕 B
      (fun s ω => (Set.Ioo (0 : ℝ) (t i)).indicator
        (fun s => fracKernel H (t i - s) * σ s.toNNReal ω) s) (I i)) →
      IsItoIntegral P 𝓕 B (fun s ω => psiR H T n s * σ s.toNNReal ω)
        (fun ω => ∑ i ∈ range (n + 1), (T:ℝ) / (n + 1) * I i ω) := by
    intro B I hI
    have := ito_sum (n + 1) _ _ (fun i ω => ?_) (fun i => ito_smul ((T:ℝ) / (n + 1)) (hI i))
    · convert this using 1
      ext s ω
      unfold psiR
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [hterm]; ring
    · simp_rw [hterm]
      exact ((kz_meas H _).mul (hxm ω)).const_mul _
  have hJ₀ := hJ hI₀
  have hJ₁ := hJ hI₁
  set J₀ : Ω → ℝ := fun ω => ∑ i ∈ range (n + 1), (T:ℝ) / (n + 1) * I₀ i ω with hJ₀d
  set J₁ : Ω → ℝ := fun ω => ∑ i ∈ range (n + 1), (T:ℝ) / (n + 1) * I₁ i ω with hJ₁d
  have hψx : ∀ ω, Measurable fun s => psiR H T n s * σ s.toNNReal ω := fun ω => hψm.mul (hxm ω)
  have hψxj : Measurable fun a : ℝ × Ω => psiR H T n a.1 * σ a.1.toNNReal a.2 :=
    (hψm.comp measurable_fst).mul hxj
  let G₀ : ℝ → Ω → ℝ := fun s ω => (Set.Ioo (0 : ℝ) T).indicator (fun s => σ s.toNNReal ω) s
    + (-(q * β)) * (psiR H T n s * σ s.toNNReal ω)
  let G₁ : ℝ → Ω → ℝ := fun s ω => (constS 𝓕 l T).val s ω
    + (-(q * ε)) * (psiR H T n s * σ s.toNNReal ω)
  have hG₀j : Measurable (Function.uncurry G₀) := by
    refine Measurable.add ?_ (hψxj.const_mul _)
    have e : (fun a : ℝ × Ω => (Set.Ioo (0 : ℝ) T).indicator (fun s => σ s.toNNReal a.2) a.1)
        = (Prod.fst ⁻¹' (Set.Ioo (0:ℝ) T)).indicator (fun a : ℝ × Ω => σ a.1.toNNReal a.2) := by
      ext a; simp [Set.indicator]
    rw [e]
    exact hxj.indicator (measurable_fst measurableSet_Ioo)
  have hG₁j : Measurable (Function.uncurry G₁) :=
    Measurable.add (val_meas (constS 𝓕 l T)) (hψxj.const_mul _)
  have hG₀m : ∀ ω, Measurable fun s => G₀ s ω := fun ω =>
    hG₀j.comp (measurable_id.prodMk measurable_const)
  have hG₁m : ∀ ω, Measurable fun s => G₁ s ω := fun ω =>
    hG₁j.comp (measurable_id.prodMk measurable_const)
  have hG₀ : IsItoIntegral P 𝓕 W₀ G₀ (fun ω => M ω + (-(q * β)) * J₀ ω) :=
    ito_add (fun ω => (hxm ω).indicator measurableSet_Ioo) hM (ito_smul _ hJ₀)
  have hG₁ : IsItoIntegral P 𝓕 W₁ G₁
      (fun ω => (constS 𝓕 l T).integ W₁ ω + (-(q * ε)) * J₁ ω) :=
    ito_add (fun ω => val_meas' _ ω) (ito_simple _) (ito_smul _ hJ₁)
  have hψL := psiR_memLp hH hH' hT' n
  have hq₀ : ∀ ω, qv G₀ ω = ENNReal.ofReal (∫ s in Set.Ioo (0:ℝ) T,
      (σ s.toNNReal ω * (1 - q * β * psiR H T n s)) ^ 2) := by
    intro ω
    refine qv_ioo (fun s => σ s.toNNReal ω * (1 - q * β * psiR H T n s)) (fun s hs => ?_)
      (fun s hs => ?_) ?_
    · simp only [G₀, Set.indicator_of_mem hs]; ring
    · simp only [G₀]
      rw [psiR_zero hT' n hs.le, Set.indicator_of_notMem (fun c => absurd c.2 (not_lt.2 hs.le))]
      ring
    · have h1 : MemLp (fun s => 1 - q * β * psiR H T n s) 2 (volume.restrict (Set.Ioo (0:ℝ) T)) :=
        (memLp_const (1:ℝ)).sub (hψL.const_mul (q * β))
      refine (mem_mul h1 (path_cont hσ ω)).integrable_sq.congr (ae_of_all _ fun s => ?_)
      simp only; ring
  have hq₁ : ∀ ω, qv G₁ ω = ENNReal.ofReal (∫ s in Set.Ioo (0:ℝ) T,
      (l - q * ε * (psiR H T n s * σ s.toNNReal ω)) ^ 2) := by
    intro ω
    refine qv_ioo (fun s => l - q * ε * (psiR H T n s * σ s.toNNReal ω)) (fun s hs => ?_)
      (fun s hs => ?_) ?_
    · simp only [G₁]
      rw [constS_val, Set.indicator_of_mem (show s ∈ Set.Ioc (0:ℝ) T from ⟨hs.1, hs.2.le⟩)]; ring
    · simp only [G₁]
      rw [constS_val, psiR_zero hT' n hs.le,
        Set.indicator_of_notMem (fun c => absurd c.2 (not_le.2 hs))]
      ring
    · exact ((memLp_const l).sub
        ((mem_mul hψL (path_cont hσ ω)).const_mul (q * ε))).integrable_sq
  refine ⟨fun ω => ENNReal.ofReal (Real.exp ((M ω + (-(q * β)) * J₀ ω)
      + ((constS 𝓕 l T).integ W₁ ω + (-(q * ε)) * J₁ ω)
      - ((qv G₀ ω).toReal + (qv G₁ ω).toReal) / 2)), ?_, ?_, ?_⟩
  · refine (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable ?_
    exact ((ito_aem (pair_left h) hG₀).add (ito_aem (pair_right h) hG₁)).sub
      (((qv_meas hG₀j).ennreal_toReal.add (qv_meas hG₁j).ennreal_toReal).div_const 2).aemeasurable
  · exact pair_super h hG₀m hG₁m (fun ω => by rw [hq₀]; exact ENNReal.ofReal_ne_top)
      (fun ω => by rw [hq₁]; exact ENNReal.ofReal_ne_top) hG₀ hG₁
  · have hE' : ∀ᵐ ω ∂P, ∀ i, σ (t i) ω = σ₀
        + (∫ s in (0 : ℝ)..(t i), fracKernel H (t i - s) *
            ((κ₁ + κ₂ * σ s.toNNReal ω) * (θ - σ s.toNNReal ω)))
        + β * I₀ i ω + ε * I₁ i ω := ae_all_iff.2 hE
    filter_upwards [hE'] with ω hω
    have hb : Continuous fun s : ℝ => (κ₁ + κ₂ * σ s.toNNReal ω) * (θ - σ s.toNNReal ω) := by
      have := path_cont hσ ω
      exact (continuous_const.add (continuous_const.mul this)).mul (continuous_const.sub this)
    have hD := drift_sum hH hH' hT' n hb
    have hsum : ∑ i ∈ range (n + 1), (T:ℝ) / (n + 1) * σ (((i:ℝ) + 1) * ((T:ℝ) / (n + 1))).toNNReal ω
        = σ₀ * T + (∫ s in Set.Ioo (0:ℝ) T, psiR H T n s
            * ((κ₁ + κ₂ * σ s.toNNReal ω) * (θ - σ s.toNNReal ω)))
          + β * J₀ ω + ε * J₁ ω := by
      rw [← hD, hJ₀d, hJ₁d]
      have hs0 : σ₀ * (T:ℝ) = ∑ i ∈ range (n + 1), (T:ℝ) / (n + 1) * σ₀ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast; field_simp
      rw [hs0, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h1 := hω i
      have h2 : (((i:ℝ) + 1) * ((T:ℝ) / (n + 1))).toNNReal = t i := by
        rw [← ht i, Real.toNNReal_coe]
      rw [h2, h1, ht i]
      ring
    rw [hsum, hq₀, hq₁, ENNReal.toReal_ofReal (integral_nonneg fun s => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun s => sq_nonneg _), constS_integ]
    unfold expo
    congr 2
    ring

end Path

end RV

end

/-! ## The theorem -/

section

open OMA.S_finance_rough_volatility_strict_martingale MeasureTheory ProbabilityTheory Filter Finset RC RV
open scoped NNReal ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_finance_rough_volatility_strict_martingale.main := by
  intro H σ₀ θ ε κ₁ κ₂ β S₀ hH hH' hσ₀ hθ hε h1 h2 hS₀ hβ Ω m P 𝓕 W₀ W₁ h σ hσ S hS T hT
  have hprob := h.prob
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  obtain ⟨M, hM, hST⟩ := hS T
  have hxc := path_cont hσ
  set g : ℝ → Ω → ℝ := fun s ω => (Set.Ioo (0 : ℝ) T).indicator (fun s => σ s.toNNReal ω) s with hg
  have hgm : ∀ ω, Measurable fun s => g s ω := fun ω => (hxc ω).measurable.indicator measurableSet_Ioo
  have hgq : ∀ ω, qv g ω = ENNReal.ofReal (∫ s in Set.Ioo (0:ℝ) T, σ s.toNNReal ω ^ 2) := by
    intro ω
    refine qv_ioo (fun s => σ s.toNNReal ω) (fun s hs => ?_) (fun s hs => ?_)
      (mem_cont (hxc ω)).integrable_sq
    · simp only [hg, Set.indicator_of_mem hs]
    · simp only [hg]
      exact Set.indicator_of_notMem (fun c => absurd c.2 (not_lt.2 hs.le)) _
  have hgr : ∀ ω, (qv g ω).toReal = ∫ s in Set.Ioo (0:ℝ) T, σ s.toNNReal ω ^ 2 := fun ω => by
    rw [hgq, ENNReal.toReal_ofReal (integral_nonneg fun s => sq_nonneg _)]
  have hgt : ∀ ω, qv g ω ≠ ⊤ := fun ω => by rw [hgq]; exact ENNReal.ofReal_ne_top
  have hSY : ∫⁻ ω, ENNReal.ofReal (S T ω) ∂P
      = ENNReal.ofReal S₀ * ∫⁻ ω, ENNReal.ofReal (Real.exp (M ω - (qv g ω).toReal / 2)) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hST] with ω hω
    rw [hω, ENNReal.ofReal_mul hS₀.le, hgr, intervalIntegral.integral_of_le hT'.le,
      integral_Ioc_eq_integral_Ioo]
    congr 3; ring
  rw [hSY]
  by_contra hcon
  have hY : 1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (M ω - (qv g ω).toReal / 2)) ∂P := by
    by_contra hlt
    refine hcon ?_
    calc _ < ENNReal.ofReal S₀ * 1 :=
          ENNReal.mul_lt_mul_right (by simpa using hS₀) ENNReal.ofReal_ne_top (not_le.1 hlt)
      _ = _ := mul_one _
  obtain ⟨l, q, c, hc, hlow⟩ := expo_lower hH hH' hT' hσ₀ hθ hε h1 h2 hβ
  have hD := drift_transfer h hgm hgt hM l T hY
  choose f hfm hf1 hfe using level h hσ hH hH' hT hM l q
  have hup : ∫⁻ ω, ENNReal.ofReal (Real.exp c) * (ENNReal.ofReal (Real.exp (M ω - (qv g ω).toReal / 2))
      * ENNReal.ofReal (Real.exp (l * (W₁ T ω - W₁ 0 ω) - l ^ 2 * T / 2))) ∂P ≤ 1 := by
    calc _ ≤ ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_all_iff.2 hfe] with ω hω
          have hlim : Tendsto (fun n => f n ω) atTop (𝓝 (ENNReal.ofReal (Real.exp (M ω
              + l * (W₁ T ω - W₁ 0 ω) + expo T σ₀ κ₁ κ₂ θ β ε l q (psiL H T)
                (fun s => σ s.toNNReal ω) (∫ s in Set.Ioo (0:ℝ) T, σ s.toNNReal ω))))) := by
            simp_rw [hω]
            refine (ENNReal.continuous_ofReal.tendsto _).comp
              ((Real.continuous_exp.tendsto _).comp ?_)
            exact (expo_tendsto hH hH' hT' σ₀ κ₁ κ₂ θ β ε l q (hxc ω)).const_add _
          rw [hlim.liminf_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have := hlow _ (hxc ω) (fun s => hσ.nonneg _ ω)
          rw [hgr]
          linarith
      _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' hfm
      _ ≤ liminf (fun _ : ℕ => (1:ℝ≥0∞)) atTop :=
          liminf_le_liminf (Eventually.of_forall hf1)
      _ = 1 := by simp
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hup
  have h3 : ENNReal.ofReal (Real.exp c) ≤ 1 :=
    (le_mul_of_one_le_right' hD).trans hup
  have h4 : Real.exp c ≤ 1 := by simpa using h3
  exact absurd (Real.one_lt_exp_iff.2 hc) (not_lt.2 h4)

end
