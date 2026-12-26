import OMAReductions.R_Erdos387_erdos_387_variants_guy_R1_H3_R2
-- Credit: @wholien
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1081.erdos_1081.variants.blomer_granville.R1.H2.R1.H2.R2.H1.lean (@ordinarybob, Mertens upper bound)
namespace ZFRMod8

open Complex Real Filter Finset Topology MeasureTheory Metric Set
open scoped BigOperators ArithmeticFunction

noncomputable section

/- ### 1. Dirichlet characters modulo 4 and 8 -/

def χm4 : DirichletCharacter ℂ 4 where
  toFun a := (ZMod.χ₄ a : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]
  map_nonunit' a ha := by simp [ZMod.χ₄.map_nonunit ha]


lemma χm4_ne_one : χm4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hu : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [MulChar.one_apply hu] at h3
  change (ZMod.χ₄ (3 : ZMod 4) : ℂ) = 1 at h3
  rw [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide] at h3
  norm_num at h3


lemma χm4_nat_apply (n : ℕ) :
    χm4 (n : ZMod 4) = match n % 4 with | 1 => 1 | 3 => -1 | _ => 0 := by
  change (ZMod.χ₄ (n : ZMod 4) : ℂ) = _
  have h2 : n % 2 = (n % 4) % 2 := by omega
  rw [ZMod.χ₄_nat_eq_if_mod_four, h2]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> norm_num


lemma χm4_sq : χm4 ^ 2 = 1 := by
  ext a
  rw [sq, MulChar.mul_apply, MulChar.one_apply a.isUnit]
  change ((ZMod.χ₄ (a : ZMod 4) : ℤ) : ℂ) * ((ZMod.χ₄ (a : ZMod 4) : ℤ) : ℂ) = 1
  have hu : Nat.Coprime (a : ZMod 4).val 4 :=
    (ZMod.isUnit_iff_coprime (a : ZMod 4).val 4).mp (by simp)
  have hint : ∀ b : ZMod 4, Nat.Coprime b.val 4 → ZMod.χ₄ b * ZMod.χ₄ b = 1 := by
    intro b hb; fin_cases b <;> first | decide | (exfalso; revert hb; decide)
  rw [← Int.cast_mul, hint _ hu, Int.cast_one]


/- ### 2. Partial sum bounds for `χm4`, `χ8`, `χm8` -/

def charPartialSum {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, χ ((k + 1 : ℕ) : ZMod N)

lemma charPartialSum_χm4_re (n : ℕ) :
    charPartialSum χm4 n = match n % 4 with | 1 => 1 | 2 => 1 | _ => 0 := by
  induction n with
  | zero => simp [charPartialSum]
  | succ n ih =>
    rw [charPartialSum, Finset.sum_range_succ, ← charPartialSum, ih, χm4_nat_apply]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have h1 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    rw [h1]
    interval_cases (n % 4) <;> norm_num


lemma norm_charPartialSum_χm4_le (n : ℕ) : ‖charPartialSum χm4 n‖ ≤ 2 := by
  rw [charPartialSum_χm4_re]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> norm_num


/- ### 3. Elementary `cpow` difference and `n^(-3/2)` sum bounds -/

lemma norm_ofReal_cpow_eq_rpow {u : ℝ} (hu : 0 < u) (z : ℂ) :
    ‖(u : ℂ) ^ z‖ = u ^ z.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]

lemma norm_cpow_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hs : 0 < s.re) :
    ‖(a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)‖ ≤ ‖s‖ * (b - a) * a ^ (-s.re - 1) := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (u : ℂ) ^ (-s - 1)) (u : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hu_pos]))).hasDerivAt
    simpa [Function.comp_def] using h1.comp_ofReal
  have hcont : ContinuousOn (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) (Set.uIcc a b) := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul
      ((Complex.continuousAt_ofReal_cpow_const u (-s - 1) (Or.inr (by linarith [hu_pos]))))
  have hint : IntervalIntegrable (fun u : ℝ => (-s) * (u : ℂ) ^ (-s - 1)) volume a b :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsub : (a : ℂ) ^ (-s) - (b : ℂ) ^ (-s) = -(∫ u in a..b, (-s) * (u : ℂ) ^ (-s - 1)) := by
    rw [hftc]; ring
  rw [hsub, norm_neg]
  have hbd : ∀ u ∈ Set.uIoc a b, ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro u hu
    rw [Set.uIoc_of_le hab] at hu
    have hu_pos : 0 < u := lt_trans ha hu.1
    rw [norm_mul, norm_neg, norm_ofReal_cpow_eq_rpow hu_pos]
    simp only [sub_re, neg_re, one_re]
    have hpow : u ^ (-s.re - 1) ≤ a ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith [hs])
    exact mul_le_mul_of_nonneg_left hpow (norm_nonneg s)
  calc ‖∫ u in a..b, (-s) * (u : ℂ) ^ (-s - 1)‖
      ≤ (‖s‖ * a ^ (-s.re - 1)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ = ‖s‖ * (b - a) * a ^ (-s.re - 1) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring

lemma summable_nat_add_one_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have h := Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)
  exact h.comp_injective Nat.succ_injective

lemma tsum_rpow_neg_three_halves_le :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_nat_add_one_rpow (by norm_num)
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < k + 1 := by linarith
    have hs1 : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hs2 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr hk1_pos
    have hlt : Real.sqrt k < Real.sqrt (k + 1) := Real.sqrt_lt_sqrt hk_pos.le (by linarith)
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((k + 1 : ℝ) * Real.sqrt (k + 1)) := by
      push_cast
      rw [Real.rpow_neg hk1_pos.le, one_div]
      congr 1
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk1_pos,
          Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    have hdiff : 1 / Real.sqrt k - 1 / Real.sqrt (k + 1) =
        1 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) := by
      have hsq : Real.sqrt (k + 1) ^ 2 - Real.sqrt k ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]; ring
      have hsum_pos : 0 < Real.sqrt (k + 1) + Real.sqrt k := by positivity
      field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
      nlinarith only [hsq]
    rw [hdiff]
    rw [show 2 * (1 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k))) =
        2 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt (k + 1) + Real.sqrt k)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : Real.sqrt k * Real.sqrt (k + 1) ≤ (k + 1 : ℝ) := by
      have : Real.sqrt k * Real.sqrt (k + 1) ≤ Real.sqrt (k + 1) * Real.sqrt (k + 1) := by gcongr
      rwa [Real.mul_self_sqrt hk1_pos.le] at this
    nlinarith only [hmul, hlt, hs1, hs2, hk1_pos]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
    intro N
    induction N with
    | zero => simp
    | succ N _ =>
      have hsplit : ∑ n ∈ Finset.range (N + 2), ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          1 + ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]
        simp
      rw [hsplit]
      have htele : ∑ k ∈ Finset.Ico 1 (N + 2), 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
          2 * (1 / Real.sqrt 1 - 1 / Real.sqrt (N + 2)) := by
        rw [← Finset.mul_sum]
        congr 1
        have hsum_tele : ∀ M : ℕ, 1 ≤ M →
            ∑ k ∈ Finset.Ico 1 M, (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
              1 / Real.sqrt 1 - 1 / Real.sqrt M := by
          intro M hM
          induction M with
          | zero => omega
          | succ M ih =>
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : 0 < M + 1)) with rfl | hM1
            · simp
            · rw [Finset.sum_Ico_succ_top hM1, ih hM1]; push_cast; ring
        simpa using hsum_tele (N + 2) (by omega)
      have hle : ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 * (1 / Real.sqrt 1 - 1 / Real.sqrt (N + 2)) := by
        rw [← htele]
        refine Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
      have hnn : 0 ≤ 1 / Real.sqrt (N + 2) := by positivity
      simp only [Real.sqrt_one, div_one] at hle
      linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)) (Eventually.of_forall hpart)

/- ### 4. Abel continuation and bounds for `DirichletCharacter.LFunction χ` -/

def LAbel {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' n : ℕ, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))

lemma norm_LAbel_term_le {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  rw [norm_mul]
  have h1 := hB (n + 1)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
  have h2 := norm_cpow_sub_le hpos hle hs
  have hdiff : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hdiff, mul_one] at h2
  have hc1 : ((((n + 1 : ℕ) : ℝ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by simp
  have hc2 : ((((n + 2 : ℕ) : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by simp
  rw [hc1, hc2] at h2
  calc ‖charPartialSum χ (n + 1)‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
      ≤ B * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by gcongr
    _ = B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma LAbel_summable {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ => charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h := norm_LAbel_term_le χ hB hB0 hs n
    rwa [show -s.re - 1 = -(s.re + 1) by ring] at h

lemma LAbel_differentiableOn {N : ℕ} (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) :
    DifferentiableOn ℂ (LAbel χ) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  set r := s0.re / 2 with hr_def
  have hr_pos : 0 < r := by simp only [Set.mem_ofPred_eq] at hs0; linarith
  have hsub : ball s0 r ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    rw [mem_ball_iff_norm] at hs
    have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
    have h1 : s0.re - s.re ≤ |s.re - s0.re| := by linarith [neg_le_abs (s.re - s0.re)]
    simp only [Set.mem_ofPred_eq]; linarith
  have hdiff_on_ball : DifferentiableOn ℂ (LAbel χ) (ball s0 r) := by
    have hM : Summable (fun n : ℕ => (B * (‖s0‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1))) :=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n => ?_) isOpen_ball (fun n s hs => ?_)
    · refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))).differentiableOn
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).differentiableOn
    · have hs_re : r < s.re := by
        rw [mem_ball_iff_norm] at hs
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa using Complex.abs_re_le_norm (s - s0)
        linarith [neg_le_abs (s.re - s0.re)]
      have hs_norm : ‖s‖ ≤ ‖s0‖ + r := by
        rw [mem_ball_iff_norm] at hs
        calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
          _ ≤ r + ‖s0‖ := by linarith
          _ = ‖s0‖ + r := by ring
      have hterm := norm_LAbel_term_le χ hB hB0 (lt_trans hr_pos hs_re) n
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      calc ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
          ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hterm
        _ ≤ B * (‖s0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by gcongr
  exact (hdiff_on_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).differentiableWithinAt

lemma LAbel_eq_LFunction_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 1 < s.re) :
    LAbel χ s = DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsumL : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ (n : ZMod N)) s n) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsumA := LAbel_summable χ hB hB0 (by linarith)
  have hpart : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
        (∑ k ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ (n : ZMod N)) s k) -
          charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp [charPartialSum, LSeries.term]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hterm : LSeries.term (fun n : ℕ => χ (n : ZMod N)) s (M + 1) =
          χ ((M + 1 : ℕ) : ZMod N) * ((M + 1 : ℕ) : ℂ) ^ (-s) := by
        simp [LSeries.term, div_eq_mul_inv, Complex.cpow_neg]
      have hps : charPartialSum χ (M + 1) = charPartialSum χ M + χ ((M + 1 : ℕ) : ZMod N) := by
        simp [charPartialSum, Finset.sum_range_succ]
      rw [hterm, hps]
      ring
  have htail : Tendsto (fun M : ℕ => charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun M : ℕ => B * ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h0.const_mul B
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hpow
    rw [norm_mul, show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by simp,
        norm_ofReal_cpow_eq_rpow (Nat.cast_pos.mpr (Nat.succ_pos M))]
    simp only [neg_re]
    gcongr
    exact hB M
  have ht1 := hsumA.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun M : ℕ =>
      (∑ k ∈ Finset.range (M + 1), LSeries.term (fun n : ℕ => χ (n : ZMod N)) s k) -
        charPartialSum χ M * ((M + 1 : ℕ) : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries (fun n : ℕ => χ (n : ZMod N)) s - 0)) :=
    (hsumL.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub htail
  rw [sub_zero] at ht2
  exact tendsto_nhds_unique ht1 (by simpa only [hpart] using ht2)

lemma LAbel_eq_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {B : ℝ}
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B) {s : ℂ} (hs : 0 < s.re) :
    LAbel χ s = DirichletCharacter.LFunction χ s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have han1 : AnalyticOnNhd ℂ (LAbel χ) {z : ℂ | 0 < z.re} :=
    (LAbel_differentiableOn χ hB hB0).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  have hev : LAbel χ =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunction χ := by
    have hnbd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnbd] with z hz
    exact LAbel_eq_LFunction_of_one_lt_re χ hB hB0 hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconv.isPreconnected
    (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs

lemma norm_LFunction_le_of_half_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {B : ℝ} (hB : ∀ n, ‖charPartialSum χ n‖ ≤ B) (hB0 : 0 ≤ B)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * B * ‖s‖ := by
  rw [← LAbel_eq_LFunction χ hχ hB hB0 (by linarith)]
  unfold LAbel
  have hsum := LAbel_summable χ hB hB0 (by linarith)
  have hsum_bd : Summable (fun n : ℕ => (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  calc ‖∑' n : ℕ, charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (B * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine hsum.norm.tsum_le_tsum (fun n => ?_) hsum_bd
        have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
        calc ‖charPartialSum χ (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
            ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := norm_LAbel_term_le χ hB hB0 (by linarith) n
          _ ≤ B * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hB0 (norm_nonneg s))
    _ = (B * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
    _ ≤ (B * ‖s‖) * 3 := by gcongr; exact tsum_rpow_neg_three_halves_le
    _ = 3 * B * ‖s‖ := by ring

/- ### 5. Explicit lower bounds at `s = 1` and on `ball 1 (1 / 60)` -/

private lemma re_natCast_inv (k : ℕ) : (((k : ℂ)⁻¹).re) = (k : ℝ)⁻¹ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]

lemma LFunction_one_re_ge_χm4 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χm4 1).re := by
  rw [← LAbel_eq_LFunction χm4 χm4_ne_one norm_charPartialSum_χm4_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)]
  unfold LAbel
  have hsum := LAbel_summable χm4 norm_charPartialSum_χm4_le (by norm_num) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  rw [Complex.re_tsum hsum]
  have hre_term : ∀ n : ℕ,
      (charPartialSum χm4 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))).re =
        (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    have him : (charPartialSum χm4 (n + 1)).im = 0 := by
      rw [charPartialSum_χm4_re]
      have hlt : (n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 4) <;> simp
    rw [Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.mul_re, him, zero_mul, sub_zero,
        sub_re, re_natCast_inv, re_natCast_inv, one_div, one_div]
  simp_rw [hre_term]
  have hnn : ∀ n : ℕ, 0 ≤ (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    apply mul_nonneg
    · rw [charPartialSum_χm4_re]
      have hlt : (n + 1) % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases ((n + 1) % 4) <;> norm_num
    · have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      linarith [one_div_le_one_div_of_le h1 h2]
  have hsumR : Summable (fun n : ℕ =>
      (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ))) :=
    (Complex.reCLM.summable hsum).congr hre_term
  have hge := hsumR.sum_le_tsum (Finset.range 2) (fun n _ => hnn n)
  have hval : ∑ n ∈ Finset.range 2,
      (charPartialSum χm4 (n + 1)).re * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) = 2 / 3 := by
    simp [Finset.sum_range_succ, charPartialSum_χm4_re]; norm_num
  linarith


lemma norm_LFunction_near_one_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hB : ∀ n, ‖charPartialSum χ n‖ ≤ 2) (h1 : (3 / 5 : ℝ) ≤ (DirichletCharacter.LFunction χ 1).re)
    {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 120) :
    (1 / 10 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hderiv_bd : ∀ z ∈ closedBall (1 : ℂ) (1 / 4),
      ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 48 := by
    intro z hz
    have hbd_sph : ∀ w ∈ sphere z (1 / 4), ‖DirichletCharacter.LFunction χ w‖ ≤ 12 := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      rw [mem_closedBall_iff_norm] at hz
      have hw_dist : ‖w - 1‖ ≤ 1 / 2 := by
        calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
          _ ≤ 1 / 4 + 1 / 4 := by linarith
          _ = 1 / 2 := by norm_num
      have hw_re : 1 / 2 ≤ w.re := by
        have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        simp only [sub_re, one_re] at hre
        linarith [neg_le_abs (w.re - 1)]
      have hw_norm : ‖w‖ ≤ 3 / 2 := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 2 + 1 := by simp; linarith
          _ = 3 / 2 := by norm_num
      have hl := norm_LFunction_le_of_half_le_re χ hχ hB (by norm_num) hw_re
      nlinarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
      hdiff.diffContOnCl hbd_sph
    linarith
  have hs_mem : s ∈ closedBall (1 : ℂ) (1 / 4) := by
    rw [mem_closedBall_iff_norm]; linarith [hs]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hdiff.differentiableAt) hderiv_bd (convex_closedBall (1 : ℂ) (1 / 4))
    (mem_closedBall_self (by norm_num)) hs_mem
  have h1_norm : (3 / 5 : ℝ) ≤ ‖DirichletCharacter.LFunction χ 1‖ :=
    h1.trans (Complex.re_le_norm _)
  have hsub := norm_sub_norm_le (DirichletCharacter.LFunction χ 1) (DirichletCharacter.LFunction χ s)
  rw [norm_sub_rev] at hsub
  linarith [hs, hmvt, h1_norm, hsub]

/- ### 6. Elementary continuation and bounds for `Z(s) = (s - 1) * ζ(s)` -/

def ZTerm (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 2 : ℕ) : ℂ) ^ (-s) + ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)

def ZFn (s : ℂ) : ℂ := s + ∑' n : ℕ, ZTerm n s

lemma norm_ZTerm_le (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [ZTerm]
  · have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hab : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    have h1s_ne : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hint_cpow : ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (u : ℂ) ^ (-s) =
        (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (1 - s) := by
      have hderiv : ∀ u ∈ Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((u : ℂ) ^ (-s)) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        have hd1 : HasDerivAt (fun z : ℂ => z ^ (1 - s)) ((1 - s) * (u : ℂ) ^ (1 - s - 1)) (u : ℂ) :=
          (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [hu_pos]))).hasDerivAt
        have hd2 := (hd1.comp_ofReal).div_const (1 - s)
        simpa [mul_div_cancel_left₀ _ h1s_ne, show (1 : ℂ) - s - 1 = -s by ring] using hd2
      have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
          (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [hu_pos]))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [hftc, ← sub_div]
      simp
    have hZ_eq : ZTerm n s = (s - 1) *
        ∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)) := by
      have hconst : ∫ _u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), ((n + 2 : ℕ) : ℂ) ^ (-s) =
          ((n + 2 : ℕ) : ℂ) ^ (-s) := by
        rw [intervalIntegral.integral_const]
        have : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [this, one_smul]
      have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s))
          (Set.uIcc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [hu_pos]))).continuousWithinAt
      rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable,
          hconst, hint_cpow, mul_sub]
      unfold ZTerm
      have hneg : s - 1 = -(1 - s) := by ring
      rw [hneg]
      field_simp [h1s_ne]
      ring
    rw [hZ_eq, norm_mul]
    have hbd : ∀ u ∈ Set.uIoc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        ‖((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s)‖ ≤ ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
      intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have hu_pos : 0 < u := lt_trans ha hu.1
      rw [norm_sub_rev]
      have hcp := norm_cpow_sub_le hu_pos hu.2 hs
      have hdiff : ((n + 2 : ℕ) : ℝ) - u ≤ 1 := by push_cast at hu ⊢; linarith [hu.1]
      have hpow : u ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have hc2 : ((((n + 2 : ℕ) : ℝ) : ℂ)) = ((n + 2 : ℕ) : ℂ) := by simp
      rw [hc2] at hcp
      calc ‖(u : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
          ≤ ‖s‖ * (((n + 2 : ℕ) : ℝ) - u) * u ^ (-s.re - 1) := hcp
        _ ≤ ‖s‖ * 1 * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by gcongr
        _ = ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := by push_cast; norm_num
    rw [hlen, mul_one] at hint_bd
    calc ‖s - 1‖ * ‖∫ u in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
            (((n + 2 : ℕ) : ℂ) ^ (-s) - (u : ℂ) ^ (-s))‖
        ≤ ‖s - 1‖ * (‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by gcongr
      _ = ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by ring

lemma ZTerm_summable {s : ℂ} (hs : 0 < s.re) : Summable (fun n : ℕ => ZTerm n s) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h := norm_ZTerm_le n hs
    rwa [show -s.re - 1 = -(s.re + 1) by ring] at h

lemma ZFn_one : ZFn 1 = 1 := by
  simp [ZFn, ZTerm]

lemma ZFn_differentiableOn : DifferentiableOn ℂ ZFn {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  set r := s0.re / 2 with hr_def
  have hr_pos : 0 < r := by simp only [Set.mem_ofPred_eq] at hs0; dsimp only [r]; linarith
  have hdiff_ball : DifferentiableOn ℂ (fun s => ∑' n : ℕ, ZTerm n s) (ball s0 r) := by
    have hM : Summable (fun n : ℕ =>
        ((‖s0 - 1‖ + r) * (‖s0‖ + r)) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1))) :=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n => ?_) isOpen_ball (fun n s hs => ?_)
    · unfold ZTerm
      have h1 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-s)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have h2 : Differentiable ℂ (fun s : ℂ => ((n + 2 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have h3 : Differentiable ℂ (fun s : ℂ => ((n + 1 : ℕ) : ℂ) ^ (1 - s)) :=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
      exact ((((differentiable_id.sub (differentiable_const 1)).mul h1).add h2).sub h3).differentiableOn
    · rw [mem_ball_iff_norm] at hs
      have hs_re : r < s.re := by
        have hre : |s.re - s0.re| ≤ ‖s - s0‖ := by simpa [sub_re] using Complex.abs_re_le_norm (s - s0)
        dsimp only [r] at hs ⊢
        linarith [neg_le_abs (s.re - s0.re), hs]
      have hs_norm : ‖s‖ ≤ ‖s0‖ + r := by
        calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
          _ ≤ r + ‖s0‖ := by linarith
          _ = ‖s0‖ + r := by ring
      have hs1_norm : ‖s - 1‖ ≤ ‖s0 - 1‖ + r := by
        calc ‖s - 1‖ = ‖(s - s0) + (s0 - 1)‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0 - 1‖ := norm_add_le _ _
          _ ≤ r + ‖s0 - 1‖ := by linarith
          _ = ‖s0 - 1‖ + r := by ring
      have hterm := norm_ZTerm_le n (lt_trans hr_pos hs_re)
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
      calc ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) := hterm
        _ ≤ (‖s0 - 1‖ + r) * (‖s0‖ + r) * ((n + 1 : ℕ) : ℝ) ^ (-(r + 1)) := by gcongr
  have h1 : DifferentiableAt ℂ (fun s => ∑' n : ℕ, ZTerm n s) s0 :=
    hdiff_ball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  exact (differentiableAt_id.add h1).differentiableWithinAt

lemma ZFn_eq_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ZFn s = (s - 1) * riemannZeta s := by
  have hgt : ∀ z : ℂ, 1 < z.re → ZFn z = (z - 1) * riemannZeta z := by
    intro z hz
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    have hsumZ : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ z) := by
      have h := (LSeriesSummable_one_iff (s := z)).mpr hz
      have h1 := h.comp_injective Nat.succ_injective
      refine h1.congr fun n => ?_
      simp [LSeries.term]
    have hpart : ∀ M : ℕ,
        z + ∑ n ∈ Finset.range M, ZTerm n z =
          (z - 1) * (∑ n ∈ Finset.range (M + 1), 1 / ((n + 1 : ℕ) : ℂ) ^ z) +
            ((M + 1 : ℕ) : ℂ) ^ (1 - z) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        rw [Finset.sum_range_succ (n := M + 1), mul_add]
        simp only [ZTerm, one_div, Complex.cpow_neg]
        ring
    have htail : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-(z.re - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      refine h0.congr fun M => ?_
      rw [show ((M + 1 : ℕ) : ℂ) = (((M + 1 : ℕ) : ℝ) : ℂ) by simp,
          norm_ofReal_cpow_eq_rpow (Nat.cast_pos.mpr (Nat.succ_pos M))]
      simp only [sub_re, one_re, neg_sub]
    have ht1 : Tendsto (fun M : ℕ => z + ∑ n ∈ Finset.range M, ZTerm n z) atTop (𝓝 (ZFn z)) :=
      ((ZTerm_summable (by linarith)).hasSum.tendsto_sum_nat).const_add z
    have ht2 : Tendsto (fun M : ℕ =>
        (z - 1) * (∑ n ∈ Finset.range (M + 1), 1 / ((n + 1 : ℕ) : ℂ) ^ z) +
          ((M + 1 : ℕ) : ℂ) ^ (1 - z)) atTop
        (𝓝 ((z - 1) * (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ z) + 0)) :=
      ((hsumZ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (z - 1)).add htail
    rw [add_zero] at ht2
    simp only [← hpart] at ht2
    simp only [Nat.cast_add, Nat.cast_one] at ht2
    exact tendsto_nhds_unique ht1 ht2
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hconn : IsPreconnected U := by
    have hseg : ∀ (x y : ℂ) (f : ℝ → ℂ), Continuous f → f 0 = x → f 1 = y →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ U) → JoinedIn U x y := by
      intro x y f hf h0 h1 hmem
      exact ⟨⟨⟨fun t : unitInterval => f t, hf.comp continuous_subtype_val⟩, h0, h1⟩,
        fun t => hmem t t.2⟩
    have hpath : ∀ z ∈ U, JoinedIn U z 2 := by
      intro z hz
      by_cases him : z.im = 0
      · have h1 : JoinedIn U z (z + I) := by
          refine hseg z (z + I) (fun t : ℝ => z + (t : ℂ) * I) (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, mul_re, ofReal_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_zero, add_zero]
            exact hz.1
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
              add_zero, one_im, him] at him'
            have ht0 : t = 0 := by linarith
            rw [ht0, ofReal_zero, zero_mul, add_zero] at heq
            exact hz.2 heq
        have h2 : JoinedIn U (z + I) (2 + I) := by
          refine hseg (z + I) (2 + I) (fun t : ℝ => (1 - t : ℝ) • (z + I) + t • (2 + I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
              zero_mul, sub_zero, I_re, add_zero, re_ofNat]
            have hzre : 0 < z.re := hz.1
            have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, I_im, im_ofNat, one_im, him] at him'
            linarith
        have h3 : JoinedIn U (2 + I) 2 := by
          refine hseg (2 + I) 2 (fun t : ℝ => (2 : ℂ) + ((1 - t : ℝ) : ℂ) * I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_, ?_⟩
          · simp
          · intro heq
            have hre := congrArg Complex.re heq
            simp at hre
        exact (h1.trans h2).trans h3
      · have h1 : JoinedIn U z (2 + (z.im : ℂ) * I) := by
          refine hseg z (2 + (z.im : ℂ) * I)
            (fun t : ℝ => (1 - t : ℝ) • z + t • (2 + (z.im : ℂ) * I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_, ?_⟩
          · simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
              zero_mul, sub_zero, I_re, mul_zero, I_im, mul_one, add_zero, re_ofNat]
            have hzre : 0 < z.re := hz.1
            have h1t : 0 ≤ (1 - t) * z.re := mul_nonneg (by linarith [ht.2]) hzre.le
            by_cases ht0 : t = 0
            · subst ht0; linarith
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0); linarith
          · intro heq
            have him' := congrArg Complex.im heq
            simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
              add_zero, I_re, I_im, mul_one, mul_zero, im_ofNat, zero_add, one_im] at him'
            have : z.im = 0 := by linarith
            exact him this
        have h2 : JoinedIn U (2 + (z.im : ℂ) * I) 2 := by
          refine hseg (2 + (z.im : ℂ) * I) 2
            (fun t : ℝ => (2 : ℂ) + (((1 - t) * z.im : ℝ) : ℂ) * I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_, ?_⟩
          · simp
          · intro heq
            have hre := congrArg Complex.re heq
            simp at hre
        exact h1.trans h2
    have hpc : IsPathConnected U := ⟨2, ⟨by simp, by norm_num⟩, fun z hz => (hpath z hz).symm⟩
    exact hpc.isConnected.isPreconnected
  have han1 : AnalyticOnNhd ℂ ZFn U :=
    (ZFn_differentiableOn.mono Set.sdiff_subset).analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => (z - 1) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
  have hev : ZFn =ᶠ[𝓝 (2 : ℂ)] (fun z => (z - 1) * riemannZeta z) := by
    have hnbd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hnbd] with z hz
    exact hgt z hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn ⟨by simp, by norm_num⟩ hev ⟨hs, hs1⟩

lemma norm_ZFn_sub_one_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖ZFn s - 1‖ ≤ ‖s - 1‖ * (1 + 3 * ‖s‖) := by
  have heq : ZFn s - 1 = (s - 1) + ∑' n : ℕ, ZTerm n s := by unfold ZFn; ring
  rw [heq]
  have hsum := ZTerm_summable (by linarith : 0 < s.re)
  have hsum_bd : Summable (fun n : ℕ => (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  have hts : ‖∑' n : ℕ, ZTerm n s‖ ≤ 3 * ‖s - 1‖ * ‖s‖ := by
    calc ‖∑' n : ℕ, ZTerm n s‖ ≤ ∑' n : ℕ, ‖ZTerm n s‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' n : ℕ, (‖s - 1‖ * ‖s‖) * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine hsum.norm.tsum_le_tsum (fun n => ?_) hsum_bd
          have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
          have hpow : ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le h1n (by linarith)
          calc ‖ZTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1) :=
                norm_ZTerm_le n (by linarith)
            _ ≤ ‖s - 1‖ * ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖s - 1‖ * ‖s‖) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := tsum_mul_left
      _ ≤ (‖s - 1‖ * ‖s‖) * 3 := by gcongr; exact tsum_rpow_neg_three_halves_le
      _ = 3 * ‖s - 1‖ * ‖s‖ := by ring
  calc ‖(s - 1) + ∑' n : ℕ, ZTerm n s‖ ≤ ‖s - 1‖ + ‖∑' n : ℕ, ZTerm n s‖ := norm_add_le _ _
    _ ≤ ‖s - 1‖ + 3 * ‖s - 1‖ * ‖s‖ := by linarith
    _ = ‖s - 1‖ * (1 + 3 * ‖s‖) := by ring

lemma norm_ZFn_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖ZFn s‖ ≤ 4 * (‖s‖ + 1) ^ 2 := by
  have h1 := norm_ZFn_sub_one_le hs
  have h2 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  have h3 : ‖ZFn s‖ ≤ 1 + ‖ZFn s - 1‖ := by
    calc ‖ZFn s‖ = ‖(1 : ℂ) + (ZFn s - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖ZFn s - 1‖ := norm_add_le _ _
      _ = 1 + ‖ZFn s - 1‖ := by simp
  nlinarith [norm_nonneg s, norm_nonneg (s - 1)]

lemma norm_ZFn_near_one_ge {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 10) :
    (1 / 2 : ℝ) ≤ ‖ZFn s‖ := by
  have hre : 1 / 2 ≤ s.re := by
    have h1 : |(s - 1).re| ≤ ‖s - 1‖ := Complex.abs_re_le_norm _
    simp only [sub_re, one_re] at h1
    linarith [neg_le_abs (s.re - 1)]
  have hsn : ‖s‖ ≤ 11 / 10 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 10 + 1 := by simp; linarith
      _ = 11 / 10 := by norm_num
  have hsub := norm_ZFn_sub_one_le hre
  have hlt : ‖ZFn s - 1‖ ≤ 1 / 2 := by nlinarith [norm_nonneg (s - 1), norm_nonneg s]
  have htri := norm_sub_norm_le (1 : ℂ) (ZFn s)
  rw [norm_one, norm_sub_rev] at htri
  linarith


lemma tsum_rpow_neg_le_one_add_inv {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
    summable_nat_add_one_rpow hσ
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ k + 1)
    have hderiv : ∀ u ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (1 - σ) / (1 - σ)) (u ^ (-σ)) u := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - σ)) ((1 - σ) * u ^ (1 - σ - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
      have h2 := h1.div_const (1 - σ)
      have hne : (1 : ℝ) - σ ≠ 0 := by linarith
      simpa [mul_div_cancel_left₀ _ hne, show 1 - σ - 1 = -σ by ring] using h2
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-σ)) (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hk_pos hu.1
      exact (Real.continuousAt_rpow_const u (-σ) (Or.inl hu_pos.ne')).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hlow : ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-σ) := by
      have hconst : ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-σ) =
          ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [this, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable ?_
      intro u hu
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk_pos hu.1) hu.2 (by linarith)
    rw [hftc] at hlow
    have heq : (((k + 1 : ℕ) : ℝ) ^ (1 - σ) / (1 - σ) - (k : ℝ) ^ (1 - σ) / (1 - σ)) =
        ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
      have hne1 : (1 : ℝ) - σ ≠ 0 := by linarith
      have hne2 : σ - 1 ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_one, zero_add, Nat.cast_one, Real.one_rpow,
        le_add_iff_nonneg_right]
      exact div_nonneg zero_le_one (by linarith)
    | succ N _ =>
      have hsplit : ∑ n ∈ Finset.range (N + 2), ((n + 1 : ℕ) : ℝ) ^ (-σ) =
          1 + ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ N + 2)]; simp
      rw [hsplit]
      have htele : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Ico 1 M, ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) =
            (1 : ℝ) ^ (1 - σ) - (M : ℝ) ^ (1 - σ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ih =>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (by omega : 0 < M + 1)) with rfl | hM1
          · simp
          · rw [Finset.sum_Ico_succ_top hM1, ih hM1]; ring
      have hle : ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤
          ((1 : ℝ) ^ (1 - σ) - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        calc ∑ k ∈ Finset.Ico 1 (N + 2), ((k + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ ∑ k ∈ Finset.Ico 1 (N + 2), ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) :=
              Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
          _ = (∑ k ∈ Finset.Ico 1 (N + 2), ((k : ℝ) ^ (1 - σ) - ((k + 1 : ℕ) : ℝ) ^ (1 - σ))) / (σ - 1) := by
              rw [Finset.sum_div]
          _ = ((1 : ℝ) ^ (1 - σ) - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
              rw [htele (N + 2) (by omega)]
      have hnn : 0 ≤ ((N + 2 : ℕ) : ℝ) ^ (1 - σ) := Real.rpow_nonneg (by positivity) _
      rw [Real.one_rpow] at hle
      have hdiv : (1 - ((N + 2 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

lemma norm_LFunction_inv_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let g : ℕ → ℂ := fun n => χ (n : ZMod N) * ((ArithmeticFunction.moebius n : ℤ) : ℂ)
  have hg_bd : ∀ n : ℕ, ‖g n‖ ≤ 1 := fun n => by
    simp only [g, norm_mul]
    have h1 : ‖(χ (n : ZMod N) : ℂ)‖ ≤ 1 := by simpa using χ.norm_le_one (n : ZMod N)
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    calc ‖(χ (n : ZMod N) : ℂ)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
        ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsum1 : LSeriesSummable (fun n : ℕ => χ (n : ZMod N)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hsum2 : LSeriesSummable g s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hg_bd n) hs
  have hmul : DirichletCharacter.LFunction χ s * LSeries g s = 1 := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    have hconv := DirichletCharacter.convolution_mul_moebius χ
    have hfun : ((fun n : ℕ => χ (n : ZMod N)) * (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))) = g :=
      rfl
    rw [← LSeries_convolution' hsum1 hsum2, ← hfun]
    have h1 := congrFun (congrArg LSeries hconv) s
    rw [LSeries_delta] at h1
    exact h1
  have hnorm_mu : ‖LSeries g s‖ ≤ 2 / (s.re - 1) := by
    have hsum_r := summable_nat_add_one_rpow hs
    have hts : ‖LSeries g s‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
      unfold LSeries
      rw [hsum2.tsum_eq_zero_add]
      simp only [LSeries.term_zero, zero_add]
      calc ‖∑' n : ℕ, LSeries.term g s (n + 1)‖
          ≤ ∑' n : ℕ, ‖LSeries.term g s (n + 1)‖ :=
            norm_tsum_le_tsum_norm (hsum2.comp_injective Nat.succ_injective).norm
        _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s.re) := by
            refine (hsum2.comp_injective Nat.succ_injective).norm.tsum_le_tsum (fun n => ?_) hsum_r
            simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, norm_div]
            have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
            have hden : ‖((n + 1 : ℕ) : ℂ) ^ s‖ = ((n + 1 : ℕ) : ℝ) ^ s.re := by
              rw [show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by simp,
                  norm_ofReal_cpow_eq_rpow hpos]
            rw [hden, Real.rpow_neg hpos.le, ← one_div]
            exact div_le_div_of_nonneg_right (hg_bd (n + 1)) (Real.rpow_nonneg hpos.le _)
    have hle := tsum_rpow_neg_le_one_add_inv hs
    have h12 : 1 + 1 / (s.re - 1) ≤ 2 / (s.re - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hpos : 0 < s.re - 1 := by linarith
      have : 1 ≤ (s.re - 1)⁻¹ := (one_le_inv₀ hpos).mpr (by linarith)
      linarith
    linarith
  have h1 : (1 : ℝ) = ‖DirichletCharacter.LFunction χ s‖ * ‖LSeries g s‖ := by
    have := congrArg norm hmul
    simpa [norm_mul] using this.symm
  have hpos : 0 < s.re - 1 := by linarith
  have hmul_le : (1 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ * (2 / (s.re - 1)) :=
    h1.le.trans (mul_le_mul_of_nonneg_left hnorm_mu (norm_nonneg _))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [show ‖DirichletCharacter.LFunction χ s‖ * (2 / (s.re - 1)) * (s.re - 1) =
                 2 * ‖DirichletCharacter.LFunction χ s‖ by field_simp [hpos.ne'],
             mul_le_mul_of_nonneg_right hmul_le hpos.le]

lemma norm_riemannZeta_ge {s : ℂ} (hs : 1 < s.re) (hs2 : s.re ≤ 2) :
    (s.re - 1) / 2 ≤ ‖riemannZeta s‖ := by
  have h1 := norm_LFunction_inv_le (1 : DirichletCharacter ℂ 1) hs hs2
  simpa [DirichletCharacter.LFunction_modOne_eq] using h1

lemma neg_logDeriv_zeta_real_le {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 20) :
    (-(deriv riemannZeta ((1 + η : ℝ) : ℂ) / riemannZeta ((1 + η : ℝ) : ℂ))).re ≤ 1 / η + 20 := by
  set s : ℂ := ((1 + η : ℝ) : ℂ) with hs_def
  have hs_re : 1 < s.re := by simp [hs_def]; linarith
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp [hs_def] at this; linarith
  have hZ_diff : DifferentiableOn ℂ ZFn {z : ℂ | 0 < z.re} := ZFn_differentiableOn
  have hZ_deriv_bd : ‖deriv ZFn s‖ ≤ 10 := by
    have hsub : closedBall s (1 / 20) ⊆ {z : ℂ | 0 < z.re} := by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have hre : |(z - s).re| ≤ ‖z - s‖ := Complex.abs_re_le_norm _
      rw [hs_def] at hz
      simp only [sub_re, hs_def, ofReal_re, Set.mem_ofPred_eq] at hre ⊢
      linarith [neg_le_abs (z.re - (1 + η))]
    have hdc : DiffContOnCl ℂ (fun z => ZFn z - 1) (ball s (1 / 20)) := by
      have hcl : closure (ball s (1 / 20)) ⊆ {z : ℂ | 0 < z.re} :=
        closure_ball_subset_closedBall.trans hsub
      exact ((hZ_diff.mono hcl).sub (differentiableOn_const 1)).diffContOnCl
    have hsph : ∀ w ∈ sphere s (1 / 20), ‖ZFn w - 1‖ ≤ 1 / 2 := by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have hw1 : ‖w - 1‖ ≤ 1 / 10 := by
        have hs1_n : ‖s - 1‖ = η := by
          rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
        calc ‖w - 1‖ = ‖(w - s) + (s - 1)‖ := by ring_nf
          _ ≤ ‖w - s‖ + ‖s - 1‖ := norm_add_le _ _
          _ ≤ 1 / 20 + η := by linarith
          _ ≤ 1 / 10 := by linarith
      have hw_re : 1 / 2 ≤ w.re := by
        have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
        simp only [sub_re, one_re] at hre
        linarith [neg_le_abs (w.re - 1)]
      have hwn : ‖w‖ ≤ 11 / 10 := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 / 10 + 1 := by simp; linarith
          _ = 11 / 10 := by norm_num
      have hbd := norm_ZFn_sub_one_le hw_re
      nlinarith [norm_nonneg (w - 1), norm_nonneg w]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1 / 20) hdc hsph
    have hdeq : deriv (fun z => ZFn z - 1) s = deriv ZFn s := by
      have h1 : HasDerivAt ZFn (deriv ZFn s) s :=
        (hZ_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show (0 : ℝ) < s.re by linarith))).hasDerivAt
      exact (h1.sub_const 1).deriv
    rw [hdeq] at hc
    linarith
  have hZ_lo : (1 / 2 : ℝ) ≤ ‖ZFn s‖ := by
    apply norm_ZFn_near_one_ge
    rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    linarith
  -- Relate deriv ZFn / ZFn = 1 / (s - 1) + deriv riemannZeta / riemannZeta
  have hrel : deriv ZFn s / ZFn s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
    have hEv : ZFn =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
      have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds ⟨show (0 : ℝ) < s.re by linarith, hs1⟩] with z hz
      exact ZFn_eq_mul_riemannZeta hz.1 hz.2
    have hd_prod : HasDerivAt (fun z => (z - 1) * riemannZeta z)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    have hdZ : deriv ZFn s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
      rw [hEv.deriv_eq, hd_prod.deriv, one_mul]
    have hZ_eq : ZFn s = (s - 1) * riemannZeta s := ZFn_eq_mul_riemannZeta (by linarith) hs1
    have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hdZ, hZ_eq]
    field_simp [hs1_ne, hzeta_ne]
  have hld_eq : -(deriv riemannZeta s / riemannZeta s) = 1 / (s - 1) - deriv ZFn s / ZFn s := by
    linear_combination hrel
  have hre1 : (1 / (s - 1)).re = 1 / η := by
    rw [hs_def, show ((1 + η : ℝ) : ℂ) - 1 = (η : ℂ) by push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : -(deriv ZFn s / ZFn s).re ≤ 20 := by
    have h1 : -(deriv ZFn s / ZFn s).re ≤ ‖deriv ZFn s / ZFn s‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [norm_div] at h1
    have h2 : ‖deriv ZFn s‖ / ‖ZFn s‖ ≤ 10 / (1 / 2) :=
      div_le_div₀ (by norm_num) hZ_deriv_bd (by norm_num) hZ_lo
    linarith
  rw [hld_eq, sub_re, hre1]
  linarith


end

end ZFRMod8
open scoped Classical ComplexConjugate

namespace E1081H2PartB

open Complex Real Filter Finset Topology Metric Set MeromorphicOn

private lemma neg_logDeriv_zeta_eq_LSeries' {s : ℂ} (hs : 1 < s.re) :
    -(deriv riemannZeta s / riemannZeta s) = LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s := by
  rw [← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

private lemma summable_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
  have hL : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ])
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) (σ : ℂ) n‖) :=
    hL.norm
  refine hnorm.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hden : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
          Complex.ofReal_re]
    rw [hden]

private lemma neg_logDeriv_zeta_real_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
  rw [neg_logDeriv_zeta_eq_LSeries' (by simp [hσ])]
  unfold LSeries
  have hsum : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ])
  rw [Complex.re_tsum hsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.ofReal_cpow hpos.le]
    rw [hpow, ← Complex.ofReal_div, Complex.ofReal_re]

/- ### 7. Euler-free G(σ) function, MVT integration, and prime sum comparison -/

private noncomputable def Gterm (f : ℕ → ℝ) (n : ℕ) (σ : ℝ) : ℝ :=
  if n ≤ 1 then 0 else f n * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ σ)

private noncomputable def Gfn (f : ℕ → ℝ) (σ : ℝ) : ℝ :=
  ∑' n : ℕ, Gterm f n σ

private lemma vonMangoldt_le_log (n : ℕ) : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with hpp
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos n))
        (Nat.cast_le.mpr (Nat.minFac_le (Nat.pos_of_ne_zero hn)))
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

private lemma summable_Gterm {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Gterm f n σ) := by
  refine Summable.of_norm_bounded ((summable_vonMangoldt_rpow hσ).mul_left 2) fun n => ?_
  unfold Gterm
  split_ifs with hn
  · simp [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ))]
  · push Not at hn
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp).trans (Real.log_le_log (by norm_num) h2le)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hpos_pow : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) σ
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        abs_of_pos hlog_pos, abs_of_pos hpos_pow]
    rw [div_le_iff₀ (mul_pos hlog_pos hpos_pow)]
    have h1 : |f n| * ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n := by nlinarith [hf n, ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    have h3 : 2 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (Real.log (n : ℝ) * (n : ℝ) ^ σ) =
        2 * Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt n := by field_simp [hpos_pow.ne']
    rw [h3]; nlinarith only [h1, hlog_ge, ArithmeticFunction.vonMangoldt_nonneg (n := n)]

private lemma hasDerivAt_Gfn {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    HasDerivAt (Gfn f) (-(∑' n : ℕ, f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ)) σ := by
  set a : ℝ := (1 + σ) / 2 with ha_def
  have ha1 : 1 < a := by linarith only [hσ, ha_def]
  have haσ : a < σ := by linarith only [hσ, ha_def]
  have hsum_neg : -(∑' n : ℕ, f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) =
      ∑' n : ℕ, if n ≤ 1 then (0 : ℝ) else -(f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp
    · simp [hn]
  rw [hsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := Gterm f)
    (g' := fun n y => if n ≤ 1 then (0 : ℝ) else -(f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ y))
    (u := fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ a)
    (t := Ioi a) (y₀ := a + 1)
    (summable_vonMangoldt_rpow ha1) isOpen_Ioi isPreconnected_Ioi
    ?_ ?_ (by simp) (summable_Gterm hf (by linarith only [ha1])) haσ
  · intro n y _
    unfold Gterm
    split_ifs with hn
    · exact hasDerivAt_const y 0
    · push Not at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      have hpow : HasDerivAt (fun z : ℝ => (n : ℝ) ^ (-z))
          ((n : ℝ) ^ (-y) * Real.log (n : ℝ) * (-1)) y := by
        have h1 := ((hasDerivAt_id y).neg).const_rpow hn_pos
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1
      have hmul := hpow.const_mul (f n * ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ))
      have hval : (f n * ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * ((n : ℝ) ^ (-y) * Real.log (n : ℝ) * -1) =
          -(f n * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ y) := by
        rw [Real.rpow_neg hn_pos.le]; field_simp [hlog_ne]
      rw [hval] at hmul
      exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun z => by
        dsimp only; rw [Real.rpow_neg hn_pos.le]; ring)
  · intro n y hy
    have hay : a < y := hy
    split_ifs with hn
    · simp [div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)]
    · push Not at hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hpow_le : (n : ℝ) ^ a ≤ (n : ℝ) ^ y := Real.rpow_le_rpow_of_exponent_le hn1 hay.le
      have hpa_pos : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos (by linarith) a
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith) y)]
      calc |f n| * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ y
          ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ y :=
            div_le_div_of_nonneg_right (by nlinarith [hf n, ArithmeticFunction.vonMangoldt_nonneg (n := n)])
              (Real.rpow_pos_of_pos (by linarith) y).le
        _ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ a :=
            div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hpa_pos hpow_le

private lemma Gfn_one_at_two_le : Gfn (fun _ => 1) 2 ≤ 1 := by
  unfold Gfn
  have htele : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ, ∑ k ∈ range N, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) =
          1 - 1 / ((N + 1 : ℕ) : ℝ) := by
        intro N; induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using tendsto_const_nhds.sub h0
    · intro k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
      linarith [one_div_le_one_div_of_le hk1 hle]
  have hmaj : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
    have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := htele.summable
    refine (summable_nat_add_iff 2).mp (hshift.congr fun k => ?_)
    have hnot : ¬ (k + 2 ≤ 1) := by omega
    simp [hnot]
  have hsum_maj : ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 := by
    rw [hmaj.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hmaj).tsum_eq_zero_add]
    simp only [Nat.reduceLeDiff, ↓reduceIte, zero_add]
    have hcongr : (fun k : ℕ => (1 : ℝ) / ((k + 1 + 1 - 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ)) =
        (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
      funext k
      have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      have h2 : k + 1 + 1 = k + 2 := by omega
      rw [h1, h2]
    have hsimp : (fun b : ℕ => if b + 1 + 1 ≤ 1 then (0 : ℝ) else
        (1 : ℝ) / ((b + 1 + 1 - 1 : ℕ) : ℝ) - 1 / ((b + 1 + 1 : ℕ) : ℝ)) =
        (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
      funext k
      have hnot : ¬ (k + 1 + 1 ≤ 1) := by omega
      rw [if_neg hnot]; exact congrFun hcongr k
    rw [show (∑' b : ℕ, ((1 : ℝ) / ((b + 1 + 1 - 1 : ℕ) : ℝ) - 1 / ((b + 1 + 1 : ℕ) : ℝ))) =
        ∑' k : ℕ, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) by rw [hcongr],
        htele.tsum_eq]
  calc ∑' n : ℕ, Gterm (fun _ => 1) n 2
      ≤ ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        refine (summable_Gterm (f := fun _ => 1) (σ := 2) (fun _ => by norm_num) (by norm_num)).tsum_le_tsum (fun n => ?_) hmaj
        unfold Gterm
        split_ifs with hn
        · exact le_rfl
        · push Not at hn
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have h1 : (1 : ℝ) * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ (2 : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
            rw [one_mul, Real.rpow_two, div_le_div_iff₀ (mul_pos hlog_pos (sq_pos_of_pos hn_pos)) (sq_pos_of_pos hn_pos)]
            nlinarith [vonMangoldt_le_log n, sq_pos_of_pos hn_pos]
          have h2 : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
            rw [hcast]
            have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
              field_simp [hn_pos.ne', (by linarith only [hn2R] : (n : ℝ) - 1 ≠ 0)]; ring
            rw [hdiff]
            exact one_div_le_one_div_of_le (by nlinarith only [hn2R]) (by nlinarith only [hn2R])
          exact h1.trans h2
    _ = 1 := hsum_maj

private lemma Gfn_zeta_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    Gfn (fun _ => 1) σ ≤ Real.log (1 / (σ - 1)) + 81 := by
  let F : ℝ → ℝ := fun t => Gfn (fun _ => 1) t + Real.log (t - 1) + 40 * t
  have hderiv : ∀ t ∈ Set.Ioo (1 : ℝ) 3, HasDerivAt F
      (-(∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t) + 1 / (t - 1) + 40) t := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have hG := hasDerivAt_Gfn (f := fun _ => 1) (fun _ => by norm_num) ht1
    simp only [one_mul] at hG
    have hlog : HasDerivAt (fun s : ℝ => Real.log (s - 1)) (1 / (t - 1)) t := by
      simpa [one_div] using ((hasDerivAt_id t).sub_const 1).log (sub_ne_zero.mpr ht1.ne')
    have hlin : HasDerivAt (fun s : ℝ => 40 * s) 40 t := by
      simpa using (hasDerivAt_id t).const_mul (40 : ℝ)
    exact (hG.add hlog).add hlin
  have hderiv_nn : ∀ t ∈ Set.Icc σ 2, 0 ≤ deriv F t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hσ1 ht.1
    have ht_in : t ∈ Set.Ioo (1 : ℝ) 3 := ⟨ht1, by linarith [ht.2]⟩
    rw [(hderiv t ht_in).deriv]
    have hbd : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t ≤ 1 / (t - 1) + 40 := by
      by_cases hsmall : t - 1 ≤ 1 / 20
      · have hz := ZFRMod8.neg_logDeriv_zeta_real_le (η := t - 1) (by linarith) hsmall
        have hteq : (1 + (t - 1) : ℝ) = t := by ring
        rw [hteq, neg_logDeriv_zeta_real_eq_tsum ht1] at hz
        linarith
      · push Not at hsmall
        have hmono : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ t ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + 1 / 20 : ℝ) := by
          refine (summable_vonMangoldt_rpow ht1).tsum_le_tsum (fun n => ?_)
            (summable_vonMangoldt_rpow (by norm_num))
          by_cases hn : n = 0
          · subst hn; simp
          · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
            exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
              (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
        have hz := ZFRMod8.neg_logDeriv_zeta_real_le (η := 1 / 20) (by norm_num) le_rfl
        rw [neg_logDeriv_zeta_real_eq_tsum (by norm_num)] at hz
        have hpos_inv : 0 < 1 / (t - 1) := by positivity
        linarith
    linarith
  have hcont : ContinuousOn F (Set.Icc σ 2) := fun t ht =>
    (hderiv t ⟨lt_of_lt_of_le hσ1 ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc σ 2)) := fun t ht => by
    rw [interior_Icc] at ht
    exact (hderiv t ⟨lt_of_lt_of_le hσ1 ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc σ 2) hcont hdiff fun t ht => by
    rw [interior_Icc] at ht
    exact hderiv_nn t ⟨ht.1.le, ht.2.le⟩
  have hle : F σ ≤ F 2 := hmono ⟨le_rfl, hσ2⟩ ⟨hσ2, le_rfl⟩ hσ2
  dsimp only [F] at hle
  have hlog1 : Real.log ((2 : ℝ) - 1) = 0 := by norm_num
  have hinv_log : Real.log (1 / (σ - 1)) = -Real.log (σ - 1) := by
    rw [one_div, Real.log_inv]
  linarith [Gfn_one_at_two_le]

private lemma prime_power_nonprime_sum_le :
    Summable (fun n : ℕ => if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) ∧
    ∑' n : ℕ, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) ≤ 1 := by
  -- Every non-prime n ≥ 2 with ArithmeticFunction.vonMangoldt n ≠ 0 is a prime power p^(k+2)
  have htele : ∀ p : ℕ, 2 ≤ p →
      HasSum (fun k : ℕ => (1 : ℝ) / ((p : ℝ) ^ (k + 2))) (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlt1 : |(1 / (p : ℝ))| < 1 := by
      rw [abs_of_pos (by positivity), div_lt_one hp_pos]; exact_mod_cast (by omega : 1 < p)
    have hgeom := hasSum_geometric_of_abs_lt_one hlt1
    have hmul := hgeom.mul_left ((1 : ℝ) / (p : ℝ) ^ 2)
    have hval : (1 : ℝ) / (p : ℝ) ^ 2 * (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      field_simp [hp_pos.ne', hp1]
    rw [hval] at hmul
    refine hmul.congr_fun fun k => ?_
    rw [one_div_pow, pow_add]; ring
  have hfin_le : ∀ s : Finset ℕ,
      ∑ n ∈ s, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) ≤ 1 := by
    intro s
    -- Every n ∈ s with ¬(n ≤ 1 ∨ n.Prime) and ArithmeticFunction.vonMangoldt n ≠ 0 is p^e with p prime, e ≥ 2
    set N := s.sup (fun x => x) + 2 with hN_def
    have hle_double :
        ∑ n ∈ s, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) ≤
        ∑ p ∈ (Finset.Icc 2 N), ∑ k ∈ Finset.range N, (1 : ℝ) / (p : ℝ) ^ (k + 2) := by
      let g : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac - 2)
      set s' := s.filter (fun n => ¬ (n ≤ 1 ∨ n.Prime) ∧ IsPrimePow n)
      have hseq : ∑ n ∈ s, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) =
          ∑ n ∈ s', ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases h1 : n ≤ 1 ∨ n.Prime
        · simp [h1]
        · by_cases hpp : IsPrimePow n
          · simp [h1, hpp]
          · simp [h1, hpp, ArithmeticFunction.vonMangoldt_apply]
      rw [hseq, ← Finset.sum_product']
      have hminFac_pow : ∀ {p k : ℕ}, p.Prime → 0 < k → (p ^ k).minFac = p := by
        intro p k hp hk
        have hgt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm_pr : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hm_pr hp).mp (hm_pr.dvd_of_dvd_pow (Nat.minFac_dvd _))
      have hinj : Set.InjOn g (s' : Set ℕ) := by
        intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hpa : a.minFac.Prime := Nat.minFac_prime (by omega)
        have hpb : b.minFac.Prime := Nat.minFac_prime (by omega)
        have hfa : a = a.minFac ^ a.factorization a.minFac := by
          obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff a).mp ha'.2
          have hm : a.minFac = p := by rw [← hpk]; exact hminFac_pow hp hk
          rw [hm, ← hpk, hp.factorization_pow]; simp
        have hfb : b = b.minFac ^ b.factorization b.minFac := by
          obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff b).mp hb'.2
          have hm : b.minFac = p := by rw [← hpk]; exact hminFac_pow hp hk
          rw [hm, ← hpk, hp.factorization_pow]; simp
        have hge2a : 2 ≤ a.factorization a.minFac := by
          by_contra hlt; push Not at hlt
          have hne0 : a.factorization a.minFac ≠ 0 := by
            intro h0; rw [h0, pow_zero] at hfa; omega
          have h1 : a.factorization a.minFac = 1 := by omega
          rw [h1, pow_one] at hfa
          exact ha'.1 (Or.inr (hfa ▸ hpa))
        have hge2b : 2 ≤ b.factorization b.minFac := by
          by_contra hlt; push Not at hlt
          have hne0 : b.factorization b.minFac ≠ 0 := by
            intro h0; rw [h0, pow_zero] at hfb; omega
          have h1 : b.factorization b.minFac = 1 := by omega
          rw [h1, pow_one] at hfb
          exact hb'.1 (Or.inr (hfb ▸ hpb))
        have h1 : a.minFac = b.minFac := congrArg Prod.fst hab
        have h2 : a.factorization a.minFac - 2 = b.factorization b.minFac - 2 := congrArg Prod.snd hab
        have h2' : a.factorization a.minFac = b.factorization b.minFac := by omega
        rw [hfa, hfb, h2', h1]
      have hmaps : ∀ n ∈ s', g n ∈ (Finset.Icc 2 N) ×ˢ (Finset.range N) := by
        intro n hn
        have hn_s : n ∈ s := (Finset.mem_filter.mp hn).1
        have hn' := (Finset.mem_filter.mp hn).2
        have hn_le : n ≤ s.sup (fun x : ℕ => x) := Finset.le_sup (f := fun x : ℕ => x) hn_s
        have hpn : n.minFac.Prime := Nat.minFac_prime (by omega)
        have hm_le : n.minFac ≤ n := Nat.minFac_le (by omega)
        have he_lt : n.factorization n.minFac < N := by
          obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hn'.2
          have hm : n.minFac = p := by rw [← hpk]; exact hminFac_pow hp hk
          rw [hm, ← hpk, hp.factorization_pow]; simp only [Finsupp.single_eq_same]
          have h2k : k < 2 ^ k := Nat.lt_two_pow_self
          have hpk_ge : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          omega
        dsimp only [g]
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpn.two_le, by omega⟩, Finset.mem_range.mpr (by omega)⟩
      calc ∑ n ∈ s', ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))
          ≤ ∑ n ∈ s', (1 : ℝ) / ((g n).1 : ℝ) ^ ((g n).2 + 2) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn' := (Finset.mem_filter.mp hn).2
            obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hn'.2
            have hm : n.minFac = p := by rw [← hpk]; exact hminFac_pow hp hk
            have hfac : n.factorization n.minFac = k := by
              rw [hm, ← hpk, hp.factorization_pow]; simp
            have hk2 : 2 ≤ k := by
              by_contra hlt; push Not at hlt
              have hk1 : k = 1 := by omega
              rw [hk1, pow_one] at hpk; exact hn'.1 (Or.inr (hpk ▸ hp))
            have hg_eq : ((g n).1 : ℝ) ^ ((g n).2 + 2) = (n : ℝ) := by
              dsimp only [g]; rw [hfac, hm, show k - 2 + 2 = k by omega, ← Nat.cast_pow, hpk]
            rw [hg_eq]
            have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rw [div_le_div_iff₀ (mul_pos hlog_pos hn_pos) hn_pos]
            nlinarith [vonMangoldt_le_log n]
        _ = ∑ x ∈ s'.image g, (1 : ℝ) / (x.1 : ℝ) ^ (x.2 + 2) :=
            (Finset.sum_image (f := fun x : ℕ × ℕ => (1 : ℝ) / (x.1 : ℝ) ^ (x.2 + 2)) hinj).symm
        _ ≤ ∑ x ∈ (Finset.Icc 2 N) ×ˢ (Finset.range N), (1 : ℝ) / (x.1 : ℝ) ^ (x.2 + 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
    calc ∑ n ∈ s, (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)))
        ≤ ∑ p ∈ Finset.Icc 2 N, ∑ k ∈ Finset.range N, (1 : ℝ) / (p : ℝ) ^ (k + 2) := hle_double
      _ ≤ ∑ p ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
          exact (htele p hp2).summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity) |>.trans_eq
            (htele p hp2).tsum_eq
      _ = ∑ p ∈ Finset.Icc 2 N, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
          have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
            have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
            linarith
          rw [hcast]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
      _ ≤ 1 := by
          have htele2 : ∀ M : ℕ, 1 ≤ M →
              ∑ p ∈ Finset.Icc 2 M, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) = 1 - 1 / (M : ℝ) := by
            intro M hM
            induction M with
            | zero => omega
            | succ m ih =>
              by_cases hm : m = 0
              · subst hm; simp
              · have hsub : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsub, Finset.sum_insert (by simp), ih (by omega)]
                simp only [Nat.add_sub_cancel]; ring
          rw [htele2 N (by omega)]
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith
  have hnn : ∀ n : ℕ, 0 ≤ (if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) := by
    intro n
    split_ifs with hn
    · exact le_rfl
    · push Not at hn
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg n))
  have hsum_pp : Summable (fun n : ℕ => if n ≤ 1 ∨ n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))) :=
    summable_of_sum_le hnn hfin_le
  exact ⟨hsum_pp, hsum_pp.tsum_le_of_sum_le hfin_le⟩

private lemma Gfn_approx_prime_sum {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1)
    {z : ℕ} (hz : Real.exp 20 ≤ (z : ℝ)) :
    let ε : ℝ := 1 / Real.log (z : ℝ)
    |Gfn f (1 + ε) - ∑ q ∈ (Finset.Icc 1 z).filter Nat.Prime, f q / (q : ℝ)| ≤ 9 := by
  intro ε
  have hlogz : (20 : ℝ) ≤ Real.log (z : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hz; rwa [Real.log_exp] at this
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hlogz
  have hz_pos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hz
  set Sfin : Finset ℕ := (Finset.Icc 1 z).filter Nat.Prime
  have hsum_G := summable_Gterm hf (by linarith : 1 < 1 + ε)
  have hsum_F : Summable (fun n : ℕ => if n ∈ Sfin then f n / (n : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := Sfin) fun n hn => by simp [hn]
  have hG_split :
      Gfn f (1 + ε) - ∑ q ∈ Sfin, f q / (q : ℝ) =
      ∑' n : ℕ, (Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0) := by
    have hF_eq : ∑' n : ℕ, (if n ∈ Sfin then f n / (n : ℝ) else 0) = ∑ q ∈ Sfin, f q / (q : ℝ) := by
      rw [tsum_eq_sum (s := Sfin) fun n hn => if_neg hn]
      exact Finset.sum_congr rfl fun n hn => if_pos hn
    rw [Gfn, hsum_G.tsum_sub hsum_F, hF_eq]
  rw [hG_split]
  have hsum_diff := hsum_G.sub hsum_F
  let p1 : ℕ → ℝ := fun n => if n ≤ 1 ∨ n.Prime then 0 else ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ))
  let p2 : ℕ → ℝ := fun n => if n ∈ Sfin then (3 / Real.log (z : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) else 0
  let p3 : ℕ → ℝ := fun n => if n.Prime ∧ z < n then (1 / Real.log (z : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) else 0
  obtain ⟨hp1_sum, hp1_le⟩ := prime_power_nonprime_sum_le
  have hp2_sum : Summable p2 := summable_of_ne_finset_zero (s := Sfin) fun n hn => by simp [p2, hn]
  have hvm_sum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) :=
    summable_vonMangoldt_rpow (by linarith)
  have hp3_sum : Summable p3 := by
    refine Summable.of_nonneg_of_le (fun n => by
      dsimp only [p3]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · exact le_rfl) (fun n => ?_) (hvm_sum.mul_left (1 / Real.log (z : ℝ)))
    dsimp only [p3]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hzeta_le : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε) ≤ Real.log (z : ℝ) + 20 := by
    rw [← neg_logDeriv_zeta_real_eq_tsum (by linarith)]
    have h1 := ZFRMod8.neg_logDeriv_zeta_real_le hε_pos hε_le
    have hinv : 1 / ε = Real.log (z : ℝ) := by dsimp only [ε]; field_simp [(by linarith : Real.log (z : ℝ) ≠ 0)]
    linarith
  have hp2_le : ∑' n : ℕ, p2 n ≤ 6 := by
    have hle1 : ∑' n : ℕ, p2 n ≤ ∑' n : ℕ, (3 / Real.log (z : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) := by
      refine hp2_sum.tsum_le_tsum (fun n => ?_) (hvm_sum.mul_left _)
      dsimp only [p2]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    rw [tsum_mul_left] at hle1
    have h2 : (3 / Real.log (z : ℝ)) * (Real.log (z : ℝ) + 20) ≤ 6 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    exact hle1.trans ((mul_le_mul_of_nonneg_left hzeta_le (by positivity)).trans h2)
  have hp3_le : ∑' n : ℕ, p3 n ≤ 2 := by
    have hle1 : ∑' n : ℕ, p3 n ≤ ∑' n : ℕ, (1 / Real.log (z : ℝ)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + ε)) := by
      refine hp3_sum.tsum_le_tsum (fun n => ?_) (hvm_sum.mul_left _)
      dsimp only [p3]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    rw [tsum_mul_left] at hle1
    have h2 : (1 / Real.log (z : ℝ)) * (Real.log (z : ℝ) + 20) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
    exact hle1.trans ((mul_le_mul_of_nonneg_left hzeta_le (by positivity)).trans h2)
  have hterm : ∀ n : ℕ,
      |Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0| ≤ p1 n + p2 n + p3 n := by
    intro n
    have hp1_nn : 0 ≤ p1 n := by
      dsimp only [p1]; split_ifs with hn
      · exact le_rfl
      · push Not at hn
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg n))
    have hp2_nn : 0 ≤ p2 n := by
      dsimp only [p2]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · exact le_rfl
    have hp3_nn : 0 ≤ p3 n := by
      dsimp only [p3]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      · exact le_rfl
    by_cases hn1 : n ≤ 1
    · have hnot : n ∉ Sfin := by
        simp only [Sfin, Finset.mem_filter, Finset.mem_Icc]
        intro h; have := h.2.two_le; omega
      simp [Gterm, hn1, hnot]; linarith
    · push Not at hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
      by_cases hp : n.Prime
      · have hvm : ArithmeticFunction.vonMangoldt n = Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_apply_prime hp
        have hGval : Gterm f n (1 + ε) = f n / (n : ℝ) ^ (1 + ε) := by
          unfold Gterm
          rw [if_neg (by omega), hvm]
          field_simp [hlogn_pos.ne']
        by_cases hnz : n ≤ z
        · have hmem : n ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnz⟩, hp⟩
          rw [hGval, if_pos hmem]
          have hpow_split : (n : ℝ) ^ (1 + ε) = (n : ℝ) * (n : ℝ) ^ ε := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]
          have hq_eps_ge : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn_ge1 hε_pos.le
          have hq_eps_le : (n : ℝ) ^ ε ≤ 3 := by
            have h1 : (n : ℝ) ^ ε ≤ (z : ℝ) ^ ε :=
              Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hnz) hε_pos.le
            have hze : (z : ℝ) ^ ε = Real.exp 1 := by
              rw [Real.rpow_def_of_pos hz_pos]; congr 1
              dsimp only [ε]; field_simp [(by linarith : Real.log (z : ℝ) ≠ 0)]
            linarith [Real.exp_one_lt_d9]
          have hdiff_eq : f n / (n : ℝ) ^ (1 + ε) - f n / (n : ℝ) =
              -f n * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ)) := by
            rw [hpow_split, Real.rpow_neg hn_pos.le]; field_simp [hn_pos.ne', (by linarith : (n : ℝ) ^ ε ≠ 0)]; ring
          rw [hdiff_eq, abs_mul, abs_neg]
          have h1sub : 0 ≤ 1 - (n : ℝ) ^ (-ε) ∧ 1 - (n : ℝ) ^ (-ε) ≤ ε * Real.log (n : ℝ) := by
            rw [Real.rpow_def_of_pos hn_pos]
            constructor
            · have : Real.exp (Real.log (n : ℝ) * -ε) ≤ Real.exp 0 :=
                Real.exp_le_exp.mpr (by nlinarith)
              rw [Real.exp_zero] at this; linarith
            · have := Real.add_one_le_exp (Real.log (n : ℝ) * -ε)
              linarith
          rw [abs_div, abs_of_nonneg h1sub.1, abs_of_pos hn_pos]
          have hp2_val : p2 n = (3 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / ((n : ℝ) * (n : ℝ) ^ ε)) := by
            simp only [p2, hmem, ↓reduceIte, hvm, hpow_split]
          have hle_p2 : |f n| * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ)) ≤ p2 n := by
            rw [hp2_val]
            have hstep1 : |f n| * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ)) ≤ (ε * Real.log (n : ℝ)) / (n : ℝ) := by
              have hdiv_nn : 0 ≤ (1 - (n : ℝ) ^ (-ε)) / (n : ℝ) := div_nonneg h1sub.1 hn_pos.le
              calc |f n| * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ))
                  ≤ 1 * ((1 - (n : ℝ) ^ (-ε)) / (n : ℝ)) := mul_le_mul_of_nonneg_right (hf n) hdiv_nn
                _ = (1 - (n : ℝ) ^ (-ε)) / (n : ℝ) := one_mul _
                _ ≤ (ε * Real.log (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right h1sub.2 hn_pos.le
            have hstep2 : (ε * Real.log (n : ℝ)) / (n : ℝ) ≤
                (3 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / ((n : ℝ) * (n : ℝ) ^ ε)) := by
              dsimp only [ε]
              have hrew : (1 / Real.log (z : ℝ) * Real.log (n : ℝ)) / (n : ℝ) =
                  (Real.log (n : ℝ) / (Real.log (z : ℝ) * (n : ℝ))) := by ring
              have hrew2 : (3 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / ((n : ℝ) * (n : ℝ) ^ ε)) =
                  (Real.log (n : ℝ) / (Real.log (z : ℝ) * (n : ℝ))) * (3 / (n : ℝ) ^ ε) := by ring
              rw [hrew, hrew2]
              have h3ge : 1 ≤ 3 / (n : ℝ) ^ ε := (one_le_div (by linarith)).mpr hq_eps_le
              nlinarith [div_nonneg hlogn_pos.le (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (z : ℝ)) hn_pos.le)]
            exact hstep1.trans hstep2
          linarith
        · push Not at hnz
          have hnot : n ∉ Sfin := by
            simp only [Sfin, Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hGval, if_neg hnot, sub_zero]
          have hp3_val : p3 n = (1 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + ε)) := by
            simp only [p3, hp, hnz, and_self, ↓reduceIte, hvm]
          have hlog_ge : Real.log (z : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hz_pos (by exact_mod_cast hnz.le)
          have hpow_pos : 0 < (n : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hn_pos _
          rw [abs_div, abs_of_pos hpow_pos]
          have hle_p3 : |f n| / (n : ℝ) ^ (1 + ε) ≤ p3 n := by
            rw [hp3_val]
            have h1 : |f n| / (n : ℝ) ^ (1 + ε) ≤ 1 / (n : ℝ) ^ (1 + ε) :=
              div_le_div_of_nonneg_right (hf n) hpow_pos.le
            have h2 : 1 ≤ (1 / Real.log (z : ℝ)) * Real.log (n : ℝ) := by
              rw [one_div_mul_eq_div, one_le_div (by linarith)]; exact hlog_ge
            have hrew : (1 / Real.log (z : ℝ)) * (Real.log (n : ℝ) / (n : ℝ) ^ (1 + ε)) =
                ((1 / Real.log (z : ℝ)) * Real.log (n : ℝ)) * (1 / (n : ℝ) ^ (1 + ε)) := by ring
            rw [hrew]
            nlinarith [one_div_nonneg.mpr hpow_pos.le]
          linarith
      · have hnot : n ∉ Sfin := by
          simp only [Sfin, Finset.mem_filter]; intro h; exact hp h.2
        rw [if_neg hnot, sub_zero]
        unfold Gterm
        rw [if_neg (by omega)]
        have hp1_val : p1 n = ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)) := by
          have hcond : ¬ (n ≤ 1 ∨ n.Prime) := not_or.mpr ⟨by omega, hp⟩
          simp [p1, hcond]
        have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (1 + ε) := by
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (n : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        rw [abs_div, abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            abs_of_pos hlogn_pos, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
        have hle_p1 : |f n| * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ (1 + ε)) ≤ p1 n := by
          rw [hp1_val]
          calc |f n| * ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ (1 + ε))
              ≤ ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ) ^ (1 + ε)) :=
                div_le_div_of_nonneg_right
                  (by nlinarith [hf n, ArithmeticFunction.vonMangoldt_nonneg (n := n)])
                  (mul_pos hlogn_pos (Real.rpow_pos_of_pos hn_pos _)).le
            _ ≤ ArithmeticFunction.vonMangoldt n / (Real.log (n : ℝ) * (n : ℝ)) :=
                div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
                  (mul_pos hlogn_pos hn_pos) (mul_le_mul_of_nonneg_left hpow_ge hlogn_pos.le)
        linarith
  have hsum_diff_abs : Summable (fun n : ℕ => |Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0|) := by
    simpa only [Real.norm_eq_abs] using hsum_diff.norm
  calc |∑' n : ℕ, (Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0)|
      ≤ ∑' n : ℕ, |Gterm f n (1 + ε) - if n ∈ Sfin then f n / (n : ℝ) else 0| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff.norm
    _ ≤ ∑' n : ℕ, (p1 n + p2 n + p3 n) :=
        hsum_diff_abs.tsum_le_tsum hterm ((hp1_sum.add hp2_sum).add hp3_sum)
    _ = (∑' n : ℕ, p1 n) + (∑' n : ℕ, p2 n) + (∑' n : ℕ, p3 n) := by
        rw [(hp1_sum.add hp2_sum).tsum_add hp3_sum, hp1_sum.tsum_add hp2_sum]
    _ ≤ 1 + 6 + 2 := by linarith
    _ = 9 := by norm_num

theorem mertens_upper_exact {X : ℕ} (hX : Real.exp 20 ≤ (X : ℝ)) :
    ∑ q ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤
      Real.log (Real.log (X : ℝ)) + 90 := by
  have hlogX : (20 : ℝ) ≤ Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
  set ε : ℝ := 1 / Real.log (X : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hlogX
  have happrox := Gfn_approx_prime_sum (f := fun _ => 1) (fun _ => by norm_num) hX
  have hgz := Gfn_zeta_le (σ := 1 + ε) (by linarith) (by linarith)
  have hinv : 1 / ((1 + ε) - 1) = Real.log (X : ℝ) := by
    rw [add_sub_cancel_left]; dsimp only [ε]; rw [one_div_one_div]
  rw [hinv] at hgz
  have habs := abs_le.mp happrox
  linarith

end E1081H2PartB
open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1081.erdos_1081.variants.blomer_granville.R1.H2.R1.H2.R2.H2.lean (@ordinarybob, reciprocal squares)
lemma inv_sq_sum_le_one (N : ℕ) :
    ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  have hle : ∀ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (mul_pos h1 h2)]
    nlinarith
  calc ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ Icc 2 N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := sum_le_sum hle
    _ ≤ 1 := by
      cases N with
      | zero => simp
      | succ M =>
        cases M with
        | zero => simp
        | succ K =>
          have htel : ∑ n ∈ Icc 2 (K + 2), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
              1 - 1 / ((K + 2 : ℕ) : ℝ) := by
            clear hle
            induction K with
            | zero => norm_num
            | succ k ih =>
              rw [show k + 1 + 2 = (k + 2) + 1 by omega, sum_Icc_succ_top (by omega), ih]
              push_cast
              ring
          rw [htel]
          have : (0 : ℝ) ≤ 1 / ((K + 2 : ℕ) : ℝ) := by positivity
          linarith

-- Retain the linear term in the logarithm; the quadratic error is summable.
private lemma sharp_product (k x : ℕ) (hx : Real.exp 20 ≤ (x : ℝ))
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2*k < p ∧ p ≤ x) :
    Real.exp (-(90 * (k : ℝ) + 2 * (k : ℝ)^2)) / (Real.log x)^k ≤
      ∏ p ∈ P, (1 - (k : ℝ) / p) := by
  have hlog : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hx)
  have hsmall (p : ℕ) (h : p ∈ P) : (k : ℝ) / p < 1 / 2 := by
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hp p h).1.pos
    rw [div_lt_div_iff₀ hpos (by norm_num : (0:ℝ) < 2), one_mul, mul_comm]
    exact_mod_cast (hp p h).2.1
  have hterm (p : ℕ) (h : p ∈ P) :
      -(k : ℝ) * (1 / (p : ℝ)) + (-(2 * (k : ℝ)^2)) * (1 / (p : ℝ)^2) ≤
        Real.log (1 - (k : ℝ) / p) := by
    have hs := hsmall p h
    generalize ht : (k : ℝ) / p = t at hs ⊢
    have ht0 : 0 ≤ t := ht ▸ (by positivity : 0 ≤ (k : ℝ) / p)
    have ht1 : 0 < 1 - t := by linarith
    have he : -(k : ℝ) * (1 / (p : ℝ)) + (-(2 * (k : ℝ)^2)) * (1 / (p : ℝ)^2) = -t - 2*t^2 := by
      rw [← ht]; ring
    rw [he]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ht1)
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ ht1]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2*t by linarith)]
  have hsum : ∑ p ∈ P, 1 / (p : ℝ) ≤ Real.log (Real.log x) + 90 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity))
      (E1081H2PartB.mertens_upper_exact hx)
    exact fun p h => mem_filter.mpr ⟨mem_Icc.mpr ⟨(hp p h).1.pos, (hp p h).2.2⟩, (hp p h).1⟩
  have hsq : ∑ p ∈ P, 1 / (p : ℝ)^2 ≤ 1 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)) (inv_sq_sum_le_one x)
    exact fun p h => mem_Icc.mpr ⟨(hp p h).1.two_le, (hp p h).2.2⟩
  have hpos (p : ℕ) (h : p ∈ P) : 0 < 1 - (k : ℝ) / p := by linarith [hsmall p h]
  rw [← Real.log_le_log_iff (by positivity) (prod_pos hpos), Real.log_div (Real.exp_pos _).ne'
    (pow_pos hlog _).ne', Real.log_exp, Real.log_pow, Real.log_prod (fun p h => (hpos p h).ne')]
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k : (0:ℝ) ≤ k),
    mul_le_mul_of_nonneg_left hsq (sq_nonneg (k:ℝ))]
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/30101 (@mattdorman, lower sieve and progression estimates)
namespace Erdos387GuyH2

open Finset Filter Real
open scoped Classical

/- ### Section 1: Elementary Mertens Upper Bound from Chebyshev's theta bound -/

lemma theta_diff_nat (n : ℕ) (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have hsub : n.primesLE = (if n.Prime then {n} else ∅) ∪ (n - 1).primesLE := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, h2⟩
    · simp only [Nat.mem_primesLE, Finset.mem_union, Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨hpn, hpp⟩
        have hne : p ≠ n := fun h => hp (h ▸ hpp)
        exact ⟨by omega, hpp⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
  rw [hsub]
  split_ifs with hp
  · have hnot : n ∉ (n - 1).primesLE := by
      simp only [Nat.mem_primesLE]; omega
    rw [Finset.singleton_union, Finset.sum_insert hnot]
    ring
  · simp

lemma sum_by_parts_Ioc (f g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (f n - f (n - 1)) * g n =
      f b * g b - f a * g a +
        ∑ n ∈ Finset.Ico a b, f n * (g n - g (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ih, Finset.sum_Ico_succ_top hm]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    ring

lemma sum_Ico_telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

lemma sum_Ico_telescope_rev (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

lemma log_log_step (n : ℕ) (hn : 2 ≤ n) :
    1 / (((n : ℝ) + 1) * Real.log (n : ℝ)) ≤
      2 * (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn1 : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hstep1 : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
    have heq : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    linarith
  have hstep2 : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) ≤
      Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_div hlogn1.ne' hlogn.ne']
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hlogn1 hlogn)
    have heq : 1 - (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ))⁻¹ =
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) := by
      field_simp
    linarith
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hsq : ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
      have : n + 1 ≤ n * n := by nlinarith
      exact_mod_cast (by simpa [sq] using this)
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hn1_pos hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have h1 : 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) := by
    rw [← div_div, div_le_div_iff_of_pos_right hlogn1]
    exact hstep1
  have h2 : 1 / (((n : ℝ) + 1) * Real.log (n : ℝ)) ≤
      2 * (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma sum_inv_prime_Ioc_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) ≤
      3 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 3 / Real.log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ n ∈ Finset.Ioc a b,
        (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) *
          (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    rw [theta_diff_nat n (by omega)]
    split_ifs with hp
    · field_simp
    · simp
  rw [hsum_eq, sum_by_parts_Ioc (fun n => Chebyshev.theta (n : ℝ))
    (fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))) a b hab]
  have hlog4 : Real.log 4 < 3 / 2 := by
    have h2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hta_nonneg : 0 ≤ Chebyshev.theta (a : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_nonneg fun p hp => Real.log_natCast_nonneg p
  have htb : Chebyshev.theta (b : ℝ) * (1 / ((b : ℝ) * Real.log (b : ℝ))) ≤
      Real.log 4 / Real.log (a : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ b by positivity)
    have h2 : Chebyshev.theta (b : ℝ) * (1 / ((b : ℝ) * Real.log (b : ℝ))) ≤
        (Real.log 4 * b) * (1 / ((b : ℝ) * Real.log (b : ℝ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (Real.log 4 * b) * (1 / ((b : ℝ) * Real.log (b : ℝ))) = Real.log 4 / Real.log (b : ℝ) := by
      field_simp
    have h4 : Real.log 4 / Real.log (b : ℝ) ≤ Real.log 4 / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left hlog4_pos.le hloga (Real.log_le_log ha_pos (by exact_mod_cast hab))
    linarith
  have hta : 0 ≤ Chebyshev.theta (a : ℝ) * (1 / ((a : ℝ) * Real.log (a : ℝ))) := by positivity
  have hmid : ∑ n ∈ Finset.Ico a b,
      Chebyshev.theta (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
      Real.log 4 * (2 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 1 / Real.log (a : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Ico a b,
        Chebyshev.theta (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
        Real.log 4 * (2 * (Real.log (Real.log (((n + 1 : ℕ) : ℝ))) - Real.log (Real.log (n : ℝ))) +
          (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ)))) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogn1 : 0 < Real.log ((n : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      have hdiff_nonneg : 0 ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        have hle : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) :=
          mul_le_mul (by linarith) (Real.log_le_log hn_pos (by linarith)) hlogn.le (by positivity)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hle)
      have hth := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ n by positivity)
      have h1 := mul_le_mul_of_nonneg_right hth hdiff_nonneg
      have hsplit : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) ≤
          1 / (((n : ℝ) + 1) * Real.log (n : ℝ)) +
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
        have hid : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) =
            1 / (((n : ℝ) + 1) * Real.log (n : ℝ)) +
              ((n : ℝ) / ((n : ℝ) + 1)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
          field_simp; ring
        rw [hid]
        have hsub_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hlogn (Real.log_le_log hn_pos (by linarith)))
        have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        nlinarith
      have hll := log_log_step n hn2
      push_cast at h1 ⊢
      nlinarith
    calc ∑ n ∈ Finset.Ico a b,
          Chebyshev.theta (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
        ≤ ∑ n ∈ Finset.Ico a b,
          Real.log 4 * (2 * (Real.log (Real.log (((n + 1 : ℕ) : ℝ))) - Real.log (Real.log (n : ℝ))) +
            (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ)))) :=
          Finset.sum_le_sum hterm
      _ = Real.log 4 * (2 * ∑ n ∈ Finset.Ico a b,
              (Real.log (Real.log (((n + 1 : ℕ) : ℝ))) - Real.log (Real.log (n : ℝ))) +
            ∑ n ∈ Finset.Ico a b, (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = Real.log 4 * (2 * (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) +
            (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ))) := by
          rw [sum_Ico_telescope (fun n => Real.log (Real.log (n : ℝ))) a b hab,
            sum_Ico_telescope_rev (fun n => 1 / Real.log (n : ℝ)) a b hab]
      _ ≤ Real.log 4 * (2 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 1 / Real.log (a : ℝ)) := by
          rw [Real.log_div hlogb.ne' hloga.ne']
          have hinvb : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
          nlinarith
  have hratio_nn : 0 ≤ Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) :=
    Real.log_nonneg ((one_le_div hloga).mpr (Real.log_le_log ha_pos (by exact_mod_cast hab)))
  have hinva_nn : 0 ≤ 1 / Real.log (a : ℝ) := by positivity
  have htb' : Chebyshev.theta (b : ℝ) * (1 / ((b : ℝ) * Real.log (b : ℝ))) ≤
      (3 / 2 : ℝ) / Real.log (a : ℝ) :=
    htb.trans (div_le_div_of_nonneg_right hlog4.le hloga.le)
  have hmid' : ∑ n ∈ Finset.Ico a b,
      Chebyshev.theta (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
      (3 / 2 : ℝ) * (2 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 1 / Real.log (a : ℝ)) :=
    hmid.trans (mul_le_mul_of_nonneg_right hlog4.le (by positivity))
  have hdiv3 : (3 / 2 : ℝ) / Real.log (a : ℝ) + (3 / 2 : ℝ) * (1 / Real.log (a : ℝ)) =
      3 / Real.log (a : ℝ) := by ring
  linarith

lemma inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h1t : 0 < 1 - t := by linarith
  rw [inv_le_iff_one_le_mul₀' h1t]
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * t by linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at hexp
  norm_num at hexp
  nlinarith

lemma prod_inv_one_sub_le (k a b : ℕ) (hk : 1 ≤ k) (ha : 2 * k < a) (hab : a ≤ b)
    (hlog : (1000 : ℝ) * k ≤ Real.log (a : ℝ))
    (S : Finset ℕ) (hS : S ⊆ (Finset.Ioc a b).filter Nat.Prime) :
    ∏ p ∈ S, (1 - (k : ℝ) / (p : ℝ))⁻¹ ≤
      (101 / 100 : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) ^ (6 * k) := by
  have ha2 : 2 ≤ a := by omega
  have hloga : 0 < Real.log (a : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hlogb : 0 < Real.log (b : ℝ) :=
    lt_of_lt_of_le hloga (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab))
  have hkp_le : ∀ p ∈ S, (k : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    intro p hp
    have hpa : a < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS hp)).1).1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    rw [div_le_div_iff₀ hp_pos (by norm_num)]
    exact_mod_cast (show k * 2 ≤ 1 * p by omega)
  have h1 : ∏ p ∈ S, (1 - (k : ℝ) / (p : ℝ))⁻¹ ≤
      ∏ p ∈ S, Real.exp (2 * ((k : ℝ) / (p : ℝ))) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hkp := hkp_le p hp
      have hpos : 0 < 1 - (k : ℝ) / (p : ℝ) := by linarith
      exact inv_nonneg.mpr hpos.le
    · exact inv_one_sub_le_exp_two_mul (by positivity) (hkp_le p hp)
  have h2 : ∏ p ∈ S, Real.exp (2 * ((k : ℝ) / (p : ℝ))) =
      Real.exp (2 * (k : ℝ) * ∑ p ∈ S, (1 / (p : ℝ))) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun p _ => by ring)
  have h3 : ∑ p ∈ S, (1 / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => by positivity)
  have h4 := sum_inv_prime_Ioc_le a b ha2 hab
  have h5 : 2 * (k : ℝ) * (3 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 3 / Real.log (a : ℝ)) ≤
      (6 * k : ℕ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (6 / 1000 : ℝ) := by
    have hdiv : 6 * (k : ℝ) / Real.log (a : ℝ) ≤ 6 / 1000 := by
      rw [div_le_div_iff₀ hloga (by norm_num)]
      linarith
    have hmul : 2 * (k : ℝ) * (3 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 3 / Real.log (a : ℝ)) =
        (6 * k : ℕ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 6 * (k : ℝ) / Real.log (a : ℝ) := by
      push_cast; ring
    linarith
  have hexp6 : Real.exp (6 / 1000 : ℝ) ≤ 101 / 100 := by
    have h := Real.exp_bound (show |(6 / 1000 : ℝ)| ≤ 1 by norm_num) (show 0 < 2 by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
    norm_num [abs_le] at h
    linarith
  calc ∏ p ∈ S, (1 - (k : ℝ) / (p : ℝ))⁻¹
      ≤ Real.exp (2 * (k : ℝ) * ∑ p ∈ S, (1 / (p : ℝ))) := h1.trans_eq h2
    _ ≤ Real.exp ((6 * k : ℕ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (6 / 1000 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : 2 * (k : ℝ) * ∑ p ∈ S, (1 / (p : ℝ)) ≤
            2 * (k : ℝ) * (3 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 3 / Real.log (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
        linarith
    _ = Real.exp (6 / 1000 : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) ^ (6 * k) := by
        rw [Real.exp_add, mul_comm, Real.exp_nat_mul, Real.exp_log (div_pos hlogb hloga)]
    _ ≤ (101 / 100 : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) ^ (6 * k) :=
        mul_le_mul_of_nonneg_right hexp6 (by positivity)

/- ### Section 2: Beta-Sieve Functional, Pointwise Inequality & Buchstab Identities -/

noncomputable def sieveSum (sign : Bool) (β : ℝ) (D : ℝ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], f => f 1
  | p :: ps, f =>
    match sign with
    | false =>
      sieveSum false β D ps f - sieveSum true β (D / (p : ℝ)) ps (fun d => f (p * d))
    | true =>
      if (p : ℝ) ^ (β + 2) ≤ D then
        sieveSum true β D ps f - sieveSum false β (D / (p : ℝ)) ps (fun d => f (p * d))
      else
        sieveSum true β D ps f

noncomputable def sieveAbs (sign : Bool) (β : ℝ) (D : ℝ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], f => f 1
  | p :: ps, f =>
    match sign with
    | false =>
      sieveAbs false β D ps f + sieveAbs true β (D / (p : ℝ)) ps (fun d => f (p * d))
    | true =>
      if (p : ℝ) ^ (β + 2) ≤ D then
        sieveAbs true β D ps f + sieveAbs false β (D / (p : ℝ)) ps (fun d => f (p * d))
      else
        sieveAbs true β D ps f

lemma sieveSum_add (sign : Bool) (β D : ℝ) (ps : List ℕ) (f g : ℕ → ℝ) :
    sieveSum sign β D ps (fun d => f d + g d) =
      sieveSum sign β D ps f + sieveSum sign β D ps g := by
  induction ps generalizing sign D f g with
  | nil => simp [sieveSum]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum]
    · rw [ih, ih]; ring
    · split_ifs
      · rw [ih, ih]; ring
      · exact ih true D f g

lemma sieveSum_smul (sign : Bool) (β D c : ℝ) (ps : List ℕ) (f : ℕ → ℝ) :
    sieveSum sign β D ps (fun d => c * f d) = c * sieveSum sign β D ps f := by
  induction ps generalizing sign D f with
  | nil => simp [sieveSum]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum]
    · rw [ih, ih]; ring
    · split_ifs
      · rw [ih, ih]; ring
      · exact ih true D f

lemma sieveSum_zero (sign : Bool) (β D : ℝ) (ps : List ℕ) :
    sieveSum sign β D ps (fun _ => 0) = 0 := by
  have := sieveSum_smul sign β D 0 ps (fun _ => 0)
  simpa using this

lemma abs_sieveSum_le (sign : Bool) (β D : ℝ) (ps : List ℕ) (f : ℕ → ℝ) :
    |sieveSum sign β D ps f| ≤ sieveAbs sign β D ps (fun d => |f d|) := by
  induction ps generalizing sign D f with
  | nil => simp [sieveSum, sieveAbs]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum, sieveAbs]
    · exact (abs_sub _ _).trans (add_le_add (ih false D f) (ih true (D / p) (fun d => f (p * d))))
    · split_ifs
      · exact (abs_sub _ _).trans (add_le_add (ih true D f) (ih false (D / p) (fun d => f (p * d))))
      · exact ih true D f

lemma sieveSum_indicator (β : ℝ) (ps : List ℕ) (bad : ℕ → Prop) :
    let ind : ℕ → ℝ := fun d => if ∀ q ∈ d.primeFactors, bad q then 1 else 0
    (∀ p ∈ ps, p.Prime) → ps.Nodup →
    (∀ D : ℝ, (if ∀ p ∈ ps, ¬ bad p then (1 : ℝ) else 0) ≤ sieveSum true β D ps ind) ∧
    (∀ D : ℝ, sieveSum false β D ps ind ≤ (if ∀ p ∈ ps, ¬ bad p then (1 : ℝ) else 0)) := by
  intro ind hprime hnodup
  induction ps with
  | nil =>
    constructor <;> intro D <;>
      simp only [sieveSum, ind, Nat.primeFactors_one, Finset.notMem_empty,
        List.not_mem_nil, IsEmpty.forall_iff, forall_const, ↓reduceIte, le_refl]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    have ⟨hp_not_mem, hps_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨ih_pos, ih_neg⟩ := ih hps_prime hps_nodup
    have hshift : ∀ (sign : Bool) (D : ℝ),
        sieveSum sign β D ps (fun d => ind (p * d)) =
          if bad p then sieveSum sign β D ps ind else 0 := by
      intro sign D
      have hcongr : ∀ (sign' : Bool) (D' : ℝ) (qs : List ℕ) (f₁ f₂ : ℕ → ℝ),
          (∀ d, (∀ q ∈ d.primeFactors, q ∈ qs) → d ≠ 0 → f₁ d = f₂ d) →
          (∀ q ∈ qs, q.Prime) →
          sieveSum sign' β D' qs f₁ = sieveSum sign' β D' qs f₂ := by
        intro sign' D' qs
        induction qs generalizing sign' D' with
        | nil =>
          intro f₁ f₂ h _
          simp only [sieveSum]
          exact h 1 (by simp) one_ne_zero
        | cons q qs ihq =>
          intro f₁ f₂ h hq
          have hq_prime : q.Prime := hq q (List.mem_cons_self ..)
          have hqs_prime : ∀ r ∈ qs, r.Prime := fun r hr => hq r (List.mem_cons_of_mem q hr)
          have h1 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → f₁ d = f₂ d :=
            fun d hd hd0 => h d (fun r hr => List.mem_cons_of_mem q (hd r hr)) hd0
          have h2 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → f₁ (q * d) = f₂ (q * d) := by
            intro d hd hd0
            apply h (q * d) _ (mul_ne_zero hq_prime.ne_zero hd0)
            intro r hr
            rw [Nat.primeFactors_mul hq_prime.ne_zero hd0, Finset.mem_union] at hr
            rcases hr with hr | hr
            · have : r = q := by
                have := Nat.mem_primeFactors.mp hr
                exact (Nat.prime_dvd_prime_iff_eq this.1 hq_prime).mp this.2.1
              subst this; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem q (hd r hr)
          cases sign' <;> simp only [sieveSum]
          · rw [ihq false D' f₁ f₂ h1 hqs_prime, ihq true (D' / q) _ _ h2 hqs_prime]
          · split_ifs
            · rw [ihq true D' f₁ f₂ h1 hqs_prime, ihq false (D' / q) _ _ h2 hqs_prime]
            · exact ihq true D' f₁ f₂ h1 hqs_prime
      split_ifs with hbp
      · apply hcongr sign D ps _ _ _ hps_prime
        intro d _ hd0
        simp only [ind, Nat.primeFactors_mul hp.ne_zero hd0, Finset.mem_union]
        have hiff : (∀ q, q ∈ p.primeFactors ∨ q ∈ d.primeFactors → bad q) ↔
            (∀ q ∈ d.primeFactors, bad q) := by
          constructor
          · intro h q hq; exact h q (Or.inr hq)
          · rintro h q (hq | hq)
            · have : q = p := by
                have := Nat.mem_primeFactors.mp hq
                exact (Nat.prime_dvd_prime_iff_eq this.1 hp).mp this.2.1
              subst this; exact hbp
            · exact h q hq
        rw [if_congr hiff rfl rfl]
      · rw [← sieveSum_zero sign β D ps]
        apply hcongr sign D ps _ _ _ hps_prime
        intro d _ hd0
        simp only [ind]
        rw [if_neg]
        intro h
        exact hbp (h p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p d, mul_ne_zero hp.ne_zero hd0⟩))
    constructor
    · intro D
      simp only [sieveSum, hshift]
      by_cases hbp : bad p
      · have hlhs : (if ∀ q ∈ p :: ps, ¬ bad q then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]; intro h; exact h p (List.mem_cons_self ..) hbp
        rw [hlhs, if_pos hbp]
        split_ifs
        · linarith [ih_pos D, ih_neg (D / p)]
        · have hnn : (0 : ℝ) ≤ if ∀ q ∈ ps, ¬ bad q then 1 else 0 := by split_ifs <;> norm_num
          linarith [ih_pos D]
      · have heq : (∀ q ∈ p :: ps, ¬ bad q) ↔ (∀ q ∈ ps, ¬ bad q) := by
          simp [hbp]
        rw [if_neg hbp, if_congr heq rfl rfl]
        by_cases hc : (p : ℝ) ^ (β + 2) ≤ D
        · rw [if_pos hc, sub_zero]; exact ih_pos D
        · rw [if_neg hc]; exact ih_pos D
    · intro D
      simp only [sieveSum, hshift]
      by_cases hbp : bad p
      · have hrhs : (if ∀ q ∈ p :: ps, ¬ bad q then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]; intro h; exact h p (List.mem_cons_self ..) hbp
        rw [hrhs, if_pos hbp]
        linarith [ih_neg D, ih_pos (D / p)]
      · have heq : (∀ q ∈ p :: ps, ¬ bad q) ↔ (∀ q ∈ ps, ¬ bad q) := by
          simp [hbp]
        rw [if_neg hbp, sub_zero, if_congr heq rfl rfl]
        exact ih_neg D

/- ### Section 3: Beta-Sieve Main Term Exponential Error Bound -/

noncomputable def prodV (k : ℕ) (ps : List ℕ) : ℝ :=
  (ps.map (fun p => 1 - (k : ℝ) / (p : ℝ))).prod

noncomputable def multG (k : ℕ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (k : ℝ) / (p : ℝ)

lemma prodV_nil (k : ℕ) : prodV k [] = 1 := rfl

lemma prodV_cons (k p : ℕ) (ps : List ℕ) :
    prodV k (p :: ps) = (1 - (k : ℝ) / (p : ℝ)) * prodV k ps := rfl

lemma prodV_append (k : ℕ) (l₁ l₂ : List ℕ) :
    prodV k (l₁ ++ l₂) = prodV k l₁ * prodV k l₂ := by
  simp [prodV]

lemma prodV_pos (k : ℕ) (ps : List ℕ) (h : ∀ p ∈ ps, 2 * k < p) : 0 < prodV k ps := by
  induction ps with
  | nil => simp [prodV]
  | cons p ps ih =>
    rw [prodV_cons]
    have hp : 2 * k < p := h p (List.mem_cons_self ..)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have h1 : 0 < 1 - (k : ℝ) / (p : ℝ) := by
      rw [sub_pos, div_lt_one hp_pos]
      exact_mod_cast (by omega : k < p)
    exact mul_pos h1 (ih fun q hq => h q (List.mem_cons_of_mem p hq))

lemma prodV_eq_finset_prod (k : ℕ) (ps : List ℕ) (hnd : ps.Nodup) :
    prodV k ps = ∏ p ∈ ps.toFinset, (1 - (k : ℝ) / (p : ℝ)) := by
  induction ps with
  | nil => simp [prodV]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hnd
    rw [prodV_cons, List.toFinset_cons, Finset.prod_insert (by simpa using hp), ih hps]

lemma sieveSum_congr_primes (sign : Bool) (β D : ℝ) (qs : List ℕ) (f₁ f₂ : ℕ → ℝ)
    (h : ∀ d, (∀ q ∈ d.primeFactors, q ∈ qs) → d ≠ 0 → f₁ d = f₂ d)
    (hq : ∀ q ∈ qs, q.Prime) :
    sieveSum sign β D qs f₁ = sieveSum sign β D qs f₂ := by
  induction qs generalizing sign D f₁ f₂ with
  | nil =>
    simp only [sieveSum]
    exact h 1 (by simp) one_ne_zero
  | cons q qs ih =>
    have hq_prime : q.Prime := hq q (List.mem_cons_self ..)
    have hqs_prime : ∀ r ∈ qs, r.Prime := fun r hr => hq r (List.mem_cons_of_mem q hr)
    have h1 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → f₁ d = f₂ d :=
      fun d hd hd0 => h d (fun r hr => List.mem_cons_of_mem q (hd r hr)) hd0
    have h2 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → f₁ (q * d) = f₂ (q * d) := by
      intro d hd hd0
      apply h (q * d) _ (mul_ne_zero hq_prime.ne_zero hd0)
      intro r hr
      rw [Nat.primeFactors_mul hq_prime.ne_zero hd0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · have : r = q := by
          have := Nat.mem_primeFactors.mp hr
          exact (Nat.prime_dvd_prime_iff_eq this.1 hq_prime).mp this.2.1
        subst this; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem q (hd r hr)
    cases sign <;> simp only [sieveSum]
    · rw [ih false D f₁ f₂ h1 hqs_prime, ih true (D / q) _ _ h2 hqs_prime]
    · split_ifs
      · rw [ih true D f₁ f₂ h1 hqs_prime, ih false (D / q) _ _ h2 hqs_prime]
      · exact ih true D f₁ f₂ h1 hqs_prime

lemma sieveSum_multG_shift (k : ℕ) (sign : Bool) (β D : ℝ) (p : ℕ) (ps : List ℕ)
    (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    sieveSum sign β D ps (fun d => multG k (p * d)) =
      ((k : ℝ) / (p : ℝ)) * sieveSum sign β D ps (multG k) := by
  rw [← sieveSum_smul]
  apply sieveSum_congr_primes sign β D ps _ _ _ hps
  intro d hd hd0
  simp only [multG]
  rw [Nat.primeFactors_mul hp.ne_zero hd0, hp.primeFactors]
  have hp_not_d : p ∉ d.primeFactors := fun h => hnot (hd p h)
  rw [Finset.singleton_union, Finset.prod_insert hp_not_d]

lemma sieveSum_multG_sign_bound (k : ℕ) (β : ℝ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hgt : ∀ p ∈ ps, 2 * k < p) :
    (∀ D : ℝ, prodV k ps ≤ sieveSum true β D ps (multG k)) ∧
    (∀ D : ℝ, sieveSum false β D ps (multG k) ≤ prodV k ps) := by
  induction ps with
  | nil =>
    constructor <;> intro D <;> simp [sieveSum, prodV, multG]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hps_gt : ∀ q ∈ ps, 2 * k < q := fun q hq => hgt q (List.mem_cons_of_mem p hq)
    obtain ⟨ih_pos, ih_neg⟩ := ih hps_prime hps_nd hps_gt
    have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    have hV_pos : 0 < prodV k ps := prodV_pos k ps hps_gt
    constructor
    · intro D
      simp only [sieveSum, prodV_cons]
      rw [sieveSum_multG_shift k false β (D / p) p ps hp hps_prime hp_not]
      split_ifs
      · nlinarith [ih_pos D, ih_neg (D / p)]
      · nlinarith [ih_pos D]
    · intro D
      simp only [sieveSum, prodV_cons]
      rw [sieveSum_multG_shift k true β (D / p) p ps hp hps_prime hp_not]
      nlinarith [ih_neg D, ih_pos (D / p)]

noncomputable def sumTail (k : ℕ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | p :: qs, F => sumTail k qs F + ((k : ℝ) / (p : ℝ)) * prodV k qs * F p

lemma sumTail_append_le (k : ℕ) (hi lo : List ℕ) (F : ℕ → ℝ) (M : ℝ)
    (hgt : ∀ p ∈ hi ++ lo, 2 * k < p) (hF : ∀ p ∈ hi, F p ≤ M) :
    sumTail k (hi ++ lo) F ≤ sumTail k lo F + (prodV k lo - prodV k (hi ++ lo)) * M := by
  induction hi with
  | nil => simp
  | cons p qs ih =>
    have hqs : ∀ q ∈ qs ++ lo, 2 * k < q := fun q hq => hgt q (List.mem_cons_of_mem p hq)
    have hF' : ∀ q ∈ qs, F q ≤ M := fun q hq => hF q (List.mem_cons_of_mem p hq)
    have hih := ih hqs hF'
    have hFp : F p ≤ M := hF p (List.mem_cons_self ..)
    have hV_pos : 0 < prodV k (qs ++ lo) := prodV_pos k (qs ++ lo) hqs
    have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    have hstep : prodV k (qs ++ lo) - prodV k (p :: (qs ++ lo)) =
        ((k : ℝ) / (p : ℝ)) * prodV k (qs ++ lo) := by
      rw [prodV_cons]; ring
    have hmul : ((k : ℝ) / (p : ℝ)) * prodV k (qs ++ lo) * F p ≤
        (prodV k (qs ++ lo) - prodV k (p :: (qs ++ lo))) * M := by
      rw [hstep]
      exact mul_le_mul_of_nonneg_left hFp (mul_nonneg hkp_nn hV_pos.le)
    simp only [List.cons_append, sumTail]
    linarith

lemma buchstab_pos_le (k : ℕ) (β D : ℝ) (ps : List ℕ) (F : ℕ → ℝ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hstep : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
      (if (p : ℝ) ^ (β + 2) ≤ D then prodV k qs - sieveSum false β (D / (p : ℝ)) qs (multG k)
        else prodV k qs) ≤ prodV k qs * F p) :
    sieveSum true β D ps (multG k) - prodV k ps ≤ sumTail k ps F := by
  induction ps with
  | nil => simp [sieveSum, prodV, multG, sumTail]
  | cons p qs ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hqs_prime : ∀ q ∈ qs, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    have hih := ih hqs_prime hqs_nd (fun hi r rs heq => hstep (p :: hi) r rs (by simp [heq]))
    have hp_step := hstep [] p qs rfl
    simp only [sieveSum, prodV_cons, sumTail]
    rw [sieveSum_multG_shift k false β (D / (p : ℝ)) p qs hp hqs_prime hp_not]
    have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    split_ifs at hp_step ⊢
    · nlinarith
    · nlinarith

lemma buchstab_neg_le (k : ℕ) (β D : ℝ) (ps : List ℕ) (F : ℕ → ℝ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hstep : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
      sieveSum true β (D / (p : ℝ)) qs (multG k) - prodV k qs ≤ prodV k qs * F p) :
    prodV k ps - sieveSum false β D ps (multG k) ≤ sumTail k ps F := by
  induction ps with
  | nil => simp [sieveSum, prodV, multG, sumTail]
  | cons p qs ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hqs_prime : ∀ q ∈ qs, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    have hih := ih hqs_prime hqs_nd (fun hi r rs heq => hstep (p :: hi) r rs (by simp [heq]))
    have hp_step := hstep [] p qs rfl
    simp only [sieveSum, prodV_cons, sumTail]
    rw [sieveSum_multG_shift k true β (D / (p : ℝ)) p qs hp hqs_prime hp_not]
    have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    nlinarith

lemma list_split_desc (ps : List ℕ) (hdesc : ps.Pairwise (· > ·)) (y : ℝ) :
    ps = ps.filter (fun p : ℕ => decide (y < (p : ℝ))) ++
      ps.filter (fun p : ℕ => decide (¬ (y < (p : ℝ)))) := by
  induction ps with
  | nil => simp
  | cons p qs ih =>
    obtain ⟨hp_gt, hqs_desc⟩ := List.pairwise_cons.mp hdesc
    by_cases hy : y < (p : ℝ)
    · simp only [List.filter_cons, decide_eq_true hy, ↓reduceIte, decide_eq_false (not_not.mpr hy),
        List.cons_append]
      exact congrArg (List.cons p) (ih hqs_desc)
    · have hhi : qs.filter (fun q : ℕ => decide (y < (q : ℝ))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have hqp : (q : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt q hq
        simp only [decide_eq_true_eq, not_lt]
        linarith
      have hlo : qs.filter (fun q : ℕ => decide (¬ (y < (q : ℝ)))) = qs := by
        rw [List.filter_eq_self]
        intro q hq
        have hqp : (q : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt q hq
        simp only [decide_eq_true_eq, not_lt]
        linarith
      simp only [List.filter_cons, decide_eq_false hy, decide_eq_true hy, Bool.false_eq_true,
        ↓reduceIte, hhi, hlo, List.nil_append]

lemma pairwise_gt_nodup {ps : List ℕ} (h : ps.Pairwise (· > ·)) : ps.Nodup :=
  h.imp fun hab => ne_of_gt hab

lemma prodV_ratio_le_real (k w : ℕ) (hk : 1 ≤ k) (hw : 2 * k < w)
    (hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ))
    (hi lo : List ℕ) (hnd : hi.Nodup)
    (a b : ℝ) (hwa : (w : ℝ) ≤ a) (hab : a ≤ b)
    (hhi : ∀ p ∈ hi, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b)
    (hlo : ∀ p ∈ lo, 2 * k < p) :
    prodV k lo ≤ (102 / 100 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) * prodV k (hi ++ lo) := by
  have hwa_nat : w ≤ ⌊a⌋₊ := Nat.le_floor hwa
  have ha_nat : 2 * k < ⌊a⌋₊ := by omega
  have hb_nat : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hlog_fa : (1000 : ℝ) * k ≤ Real.log (⌊a⌋₊ : ℝ) :=
    hlogw.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast hwa_nat))
  have hsub : hi.toFinset ⊆ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    intro p hp
    have hp' := List.mem_toFinset.mp hp
    obtain ⟨hpr, hpa, hpb⟩ := hhi p hp'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
    · exact (Nat.floor_lt' hpr.ne_zero).mpr hpa
    · exact Nat.le_floor hpb
  have hprod := prod_inv_one_sub_le k ⌊a⌋₊ ⌊b⌋₊ hk ha_nat hb_nat hlog_fa hi.toFinset hsub
  have hfa_pos : (0 : ℝ) < ⌊a⌋₊ := by exact_mod_cast (by omega : 0 < ⌊a⌋₊)
  have ha_pos : (0 : ℝ) < a := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < w)) hwa
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le ha_pos hab
  have hlog_fa_pos : 0 < Real.log (⌊a⌋₊ : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hlog_a_pos : 0 < Real.log a :=
    lt_of_lt_of_le hlog_fa_pos (Real.log_le_log hfa_pos (Nat.floor_le ha_pos.le))
  have hlog_fb_le : Real.log (⌊b⌋₊ : ℝ) ≤ Real.log b :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊b⌋₊)) (Nat.floor_le hb_pos.le)
  -- Bound log a / log ⌊a⌋₊ ≤ 1 + 1 / (1000 * k)
  have hratio_floor : Real.log a / Real.log (⌊a⌋₊ : ℝ) ≤ 1 + 1 / ((1000 : ℝ) * k) := by
    have hdiff : Real.log a - Real.log (⌊a⌋₊ : ℝ) ≤ 1 := by
      rw [← Real.log_div ha_pos.ne' hfa_pos.ne']
      have hlt : a / (⌊a⌋₊ : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hfa_pos]
        have hfl : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
        have h1 : (1 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊a⌋₊)
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      exact (Real.log_le_log (div_pos ha_pos hfa_pos) hlt).trans hlog2
    rw [div_le_iff₀ hlog_fa_pos]
    have h1 : (1 : ℝ) ≤ Real.log (⌊a⌋₊ : ℝ) / ((1000 : ℝ) * k) :=
      (one_le_div (by positivity)).mpr hlog_fa
    have h2 : Real.log (⌊a⌋₊ : ℝ) * (1 + 1 / ((1000 : ℝ) * k)) =
        Real.log (⌊a⌋₊ : ℝ) + Real.log (⌊a⌋₊ : ℝ) / ((1000 : ℝ) * k) := by ring
    linarith
  have hpow_floor : (Real.log a / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) ≤ 102 / 101 := by
    have h1 : Real.log a / Real.log (⌊a⌋₊ : ℝ) ≤ Real.exp (1 / ((1000 : ℝ) * k)) :=
      hratio_floor.trans (by linarith [Real.add_one_le_exp (1 / ((1000 : ℝ) * k))])
    have h2 : (Real.log a / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) ≤
        (Real.exp (1 / ((1000 : ℝ) * k))) ^ (6 * k) :=
      pow_le_pow_left₀ (by positivity) h1 (6 * k)
    have h3 : (Real.exp (1 / ((1000 : ℝ) * k))) ^ (6 * k) = Real.exp (6 / 1000 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have h4 : Real.exp (6 / 1000 : ℝ) ≤ 102 / 101 := by
      have h := Real.exp_bound (show |(6 / 1000 : ℝ)| ≤ 1 by norm_num) (show 0 < 2 by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
      norm_num [abs_le] at h
      linarith
    linarith
  have hlog_ratio : (Real.log (⌊b⌋₊ : ℝ) / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) ≤
      (102 / 101 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) := by
    have hsplit : Real.log (⌊b⌋₊ : ℝ) / Real.log (⌊a⌋₊ : ℝ) ≤
        (Real.log a / Real.log (⌊a⌋₊ : ℝ)) * (Real.log b / Real.log a) := by
      have heq : (Real.log a / Real.log (⌊a⌋₊ : ℝ)) * (Real.log b / Real.log a) =
          Real.log b / Real.log (⌊a⌋₊ : ℝ) := by field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hlog_fb_le hlog_fa_pos.le
    calc (Real.log (⌊b⌋₊ : ℝ) / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k)
        ≤ ((Real.log a / Real.log (⌊a⌋₊ : ℝ)) * (Real.log b / Real.log a)) ^ (6 * k) :=
          pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) hlog_fa_pos.le) hsplit (6 * k)
      _ = (Real.log a / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) * (Real.log b / Real.log a) ^ (6 * k) :=
          mul_pow _ _ _
      _ ≤ (102 / 101 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) := by
          have hlog_b_pos : 0 < Real.log b := lt_of_lt_of_le hlog_a_pos (Real.log_le_log ha_pos hab)
          exact mul_le_mul_of_nonneg_right hpow_floor (by positivity)
  have hhi_gt : ∀ p ∈ hi, 2 * k < p := by
    intro p hp
    have hlt : (w : ℝ) < p := lt_of_le_of_lt hwa (hhi p hp).2.1
    have hlt' : w < p := by exact_mod_cast hlt
    omega
  have hVhi_pos : 0 < prodV k hi := prodV_pos k hi hhi_gt
  have hVlo_pos : 0 < prodV k lo := prodV_pos k lo hlo
  have hinv : (prodV k hi)⁻¹ = ∏ p ∈ hi.toFinset, (1 - (k : ℝ) / (p : ℝ))⁻¹ := by
    rw [prodV_eq_finset_prod k hi hnd, Finset.prod_inv_distrib]
  have hinv_le : (prodV k hi)⁻¹ ≤ (102 / 100 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) := by
    rw [hinv]
    calc ∏ p ∈ hi.toFinset, (1 - (k : ℝ) / (p : ℝ))⁻¹
        ≤ (101 / 100 : ℝ) * (Real.log (⌊b⌋₊ : ℝ) / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) := hprod
      _ ≤ (101 / 100 : ℝ) * ((102 / 101 : ℝ) * (Real.log b / Real.log a) ^ (6 * k)) :=
          mul_le_mul_of_nonneg_left hlog_ratio (by norm_num)
      _ = (102 / 100 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) := by ring
  rw [prodV_append]
  have hmul := mul_le_mul_of_nonneg_right hinv_le (mul_pos hVhi_pos hVlo_pos).le
  have hlhs : (prodV k hi)⁻¹ * (prodV k hi * prodV k lo) = prodV k lo := by
    rw [← mul_assoc, inv_mul_cancel₀ hVhi_pos.ne', one_mul]
  linarith

noncomputable def phiSieve (β s : ℝ) : ℝ :=
  Real.exp ((β + 2 - s) / 2)

lemma phiSieve_anti (β : ℝ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    phiSieve β s₂ ≤ phiSieve β s₁ :=
  Real.exp_le_exp.mpr (by linarith)

lemma sumTail_dyadic_le (k w : ℕ) (hk : 12 ≤ k) (hw : 2 * k < w)
    (hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ))
    (z D : ℝ) (hz : (w : ℝ) < z)
    (hs : (400 : ℝ) * (k : ℝ) ^ 2 ≤ Real.log D / Real.log z)
    (fuel j : ℕ) (hj : 1 ≤ j)
    (hfuel : Real.log z * (1 / 2 : ℝ) ^ (j + fuel) ≤ Real.log (w : ℝ))
    (qs : List ℕ) (hdesc : qs.Pairwise (· > ·))
    (hqs : ∀ q ∈ qs, q.Prime ∧ w < q ∧ (q : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j)) :
    let β : ℝ := (400 : ℝ) * (k : ℝ) ^ 2
    let s : ℝ := Real.log D / Real.log z
    sumTail k qs (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
  intro β s
  have hlogw_pos : 0 < Real.log (w : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hz_pos : (0 : ℝ) < z := lt_trans hw_pos hz
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hz.le)
  have hD_pos : 0 < Real.log D := by
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
    exact (div_pos_iff_of_pos_right hlogz_pos).mp hs_pos
  induction fuel generalizing j qs with
  | zero =>
    have hnil : qs = [] := by
      cases qs with
      | nil => rfl
      | cons q rs =>
        exfalso
        obtain ⟨_, hqw, hqz⟩ := hqs q (List.mem_cons_self ..)
        have h1 : Real.log (w : ℝ) < Real.log (q : ℝ) :=
          Real.log_lt_log hw_pos (by exact_mod_cast hqw)
        have h2 : Real.log (q : ℝ) ≤ Real.log (z ^ ((1 / 2 : ℝ) ^ j)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) hqz
        rw [Real.log_rpow hz_pos] at h2
        simp only [Nat.add_zero] at hfuel
        linarith
    subst hnil
    simp only [sumTail, prodV_nil, one_mul]
    dsimp only [phiSieve]; positivity
  | succ f ih =>
    let y : ℝ := z ^ ((1 / 2 : ℝ) ^ (j + 1))
    let hi : List ℕ := qs.filter (fun p : ℕ => decide (y < (p : ℝ)))
    let lo : List ℕ := qs.filter (fun p : ℕ => decide (¬ (y < (p : ℝ))))
    have hsplit : qs = hi ++ lo := list_split_desc qs hdesc y
    have hhi_nd : hi.Nodup := (pairwise_gt_nodup hdesc).filter _
    have hlo_desc : lo.Pairwise (· > ·) := hdesc.filter _
    have hlo_props : ∀ q ∈ lo, q.Prime ∧ w < q ∧ (q : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ (j + 1)) := by
      intro q hq
      obtain ⟨hqm, hqf⟩ := List.mem_filter.mp hq
      obtain ⟨hpr, hqw, _⟩ := hqs q hqm
      simp only [decide_eq_true_eq, not_lt] at hqf
      exact ⟨hpr, hqw, hqf⟩
    have hih := ih (j + 1) (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 f] using hfuel)
      lo hlo_desc hlo_props
    have hqs_gt : ∀ q ∈ qs, 2 * k < q := fun q hq => by have := (hqs q hq).2.1; omega
    have hlo_gt : ∀ q ∈ lo, 2 * k < q := fun q hq => by have := (hlo_props q hq).2.1; omega
    have hF_hi : ∀ p ∈ hi,
        phiSieve β (Real.log D / Real.log (p : ℝ) - 1) ≤ phiSieve β ((2 : ℝ) ^ j * s - 1) := by
      intro p hp
      obtain ⟨hpm, _⟩ := List.mem_filter.mp hp
      obtain ⟨_, hpw, hpz⟩ := hqs p hpm
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos (by exact_mod_cast hpw.le))
      have hlogp_le : Real.log (p : ℝ) ≤ (1 / 2 : ℝ) ^ j * Real.log z := by
        calc Real.log (p : ℝ) ≤ Real.log (z ^ ((1 / 2 : ℝ) ^ j)) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) hpz
          _ = (1 / 2 : ℝ) ^ j * Real.log z := Real.log_rpow hz_pos _
      apply phiSieve_anti
      have hdiv : (2 : ℝ) ^ j * s ≤ Real.log D / Real.log (p : ℝ) := by
        dsimp only [s]
        rw [le_div_iff₀ hlogp_pos]
        have hmul : (2 : ℝ) ^ j * (Real.log D / Real.log z) * ((1 / 2 : ℝ) ^ j * Real.log z) =
            Real.log D := by
          have h2 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ j * (Real.log D / Real.log z) * ((1 / 2 : ℝ) ^ j * Real.log z)
              = ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) * ((Real.log D / Real.log z) * Real.log z) := by ring
            _ = 1 * Real.log D := by rw [h2, div_mul_cancel₀ _ hlogz_pos.ne']
            _ = Real.log D := one_mul _
        calc (2 : ℝ) ^ j * (Real.log D / Real.log z) * Real.log (p : ℝ)
            ≤ (2 : ℝ) ^ j * (Real.log D / Real.log z) * ((1 / 2 : ℝ) ^ j * Real.log z) :=
              mul_le_mul_of_nonneg_left hlogp_le (by positivity)
          _ = Real.log D := hmul
      linarith
    have htail : sumTail k qs (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
        sumTail k lo (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) +
          (prodV k lo - prodV k qs) * phiSieve β ((2 : ℝ) ^ j * s - 1) := by
      conv_lhs => rw [hsplit]
      conv_rhs => rw [hsplit]
      exact sumTail_append_le k hi lo _ _ (hsplit ▸ hqs_gt) hF_hi
    have hratio_lo : prodV k lo ≤ (2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k qs := by
      by_cases hhi_nil : hi = []
      · have hqlo : qs = lo := by rw [hsplit, hhi_nil, List.nil_append]
        rw [hqlo]
        have hVpos : 0 < prodV k lo := prodV_pos k lo hlo_gt
        have h1 : (1 : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ (6 * k) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * k) := one_le_pow₀ (by norm_num)
          linarith
        nlinarith
      · have htop_gt_w : (w : ℝ) < z ^ ((1 / 2 : ℝ) ^ j) := by
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil hi hhi_nil
          obtain ⟨hpm, _⟩ := List.mem_filter.mp hp
          obtain ⟨_, hpw, hpz⟩ := hqs p hpm
          exact lt_of_lt_of_le (by exact_mod_cast hpw) hpz
        let a : ℝ := max (w : ℝ) y
        let b : ℝ := z ^ ((1 / 2 : ℝ) ^ j)
        have hwa : (w : ℝ) ≤ a := le_max_left _ _
        have hab : a ≤ b := by
          apply max_le htop_gt_w.le
          apply Real.rpow_le_rpow_of_exponent_le (le_trans (by exact_mod_cast (by omega : 1 ≤ w)) hz.le)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
        have hhi_in : ∀ p ∈ hi, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
          intro p hp
          obtain ⟨hpm, hpf⟩ := List.mem_filter.mp hp
          obtain ⟨hpr, hpw, hpz⟩ := hqs p hpm
          simp only [decide_eq_true_eq] at hpf
          exact ⟨hpr, max_lt (by exact_mod_cast hpw) hpf, hpz⟩
        have hrat := prodV_ratio_le_real k w (by omega) hw hlogw hi lo hhi_nd a b hwa hab hhi_in hlo_gt
        rw [← hsplit] at hrat
        have hlog_rat : Real.log b / Real.log a ≤ 2 := by
          have hloga_pos : 0 < Real.log a :=
            lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa)
          rw [div_le_iff₀ hloga_pos]
          have hlog_y_le : Real.log y ≤ Real.log a :=
            Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) (le_max_right _ _)
          have hlog_b : Real.log b = (1 / 2 : ℝ) ^ j * Real.log z := Real.log_rpow hz_pos _
          have hlog_y : Real.log y = (1 / 2 : ℝ) ^ (j + 1) * Real.log z := Real.log_rpow hz_pos _
          rw [hlog_b]
          have h2y : (1 / 2 : ℝ) ^ j * Real.log z = 2 * ((1 / 2 : ℝ) ^ (j + 1) * Real.log z) := by
            rw [pow_succ]; ring
          linarith
        have hpow_le : (Real.log b / Real.log a) ^ (6 * k) ≤ (2 : ℝ) ^ (6 * k) :=
          pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (le_trans (by exact_mod_cast (by omega : 1 ≤ w)) htop_gt_w.le))
            (lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa)).le) hlog_rat (6 * k)
        have hVqs_pos : 0 < prodV k qs := prodV_pos k qs hqs_gt
        have h102 : (102 / 100 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) ≤
            (2 : ℝ) * (2 : ℝ) ^ (6 * k) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * k) := by positivity
          nlinarith
        exact hrat.trans (mul_le_mul_of_nonneg_right h102 hVqs_pos.le)
    have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
      simpa using this
    have hexp_bound1 : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-((2 : ℝ) ^ j * (s / 4))) ≤ 1 / 2 := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have harg : Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) - (2 : ℝ) ^ j * (s / 4) ≤ -1 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        have hs1 : (400 : ℝ) * (k : ℝ) ^ 2 ≤ s := hs
        push_cast
        nlinarith
      have hrew : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-((2 : ℝ) ^ j * (s / 4))) =
          Real.exp (Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) - (2 : ℝ) ^ j * (s / 4)) := by
        rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg, ← div_eq_mul_inv]
      rw [hrew]
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      exact (Real.exp_le_exp.mpr harg).trans he1
    have hexp_bound2 : (20 : ℝ) * (2 : ℝ) ^ (6 * k) *
        Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) ≤ 1 / 2 := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hlog20 : Real.log 20 < 4 := by
        have : (20 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
        have h5 : Real.log ((2 : ℝ) ^ 5) = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
        have h2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
        linarith [Real.log_lt_log (by norm_num) this]
      have harg : Real.log ((20 : ℝ) * (2 : ℝ) ^ (6 * k)) + (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) ≤ -1 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        have hs1 : (400 : ℝ) * (k : ℝ) ^ 2 ≤ s := hs
        push_cast
        nlinarith
      have hrew : (20 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) =
          Real.exp (Real.log ((20 : ℝ) * (2 : ℝ) ^ (6 * k)) + (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4))) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      rw [hrew]
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      exact (Real.exp_le_exp.mpr harg).trans he1
    have hterm1 : sumTail k lo (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
        (1 / 2 : ℝ) * (prodV k qs * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
      have hpow_split : Real.exp (-(((2 : ℝ) ^ (j + 1) - 1) * (s / 4))) =
          Real.exp (-((2 : ℝ) ^ j * (s / 4))) * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
        rw [← Real.exp_add, pow_succ]; congr 1; ring
      have h1 : prodV k lo * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ (j + 1) - 1) * (s / 4))) ≤
          ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-((2 : ℝ) ^ j * (s / 4)))) *
            (prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
        have heq : ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-((2 : ℝ) ^ j * (s / 4)))) *
            (prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) =
            ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k qs) * (1 / 10 : ℝ) * phiSieve β s *
              (Real.exp (-((2 : ℝ) ^ j * (s / 4))) * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by ring
        rw [hpow_split, heq]
        have hnn : 0 ≤ (1 / 10 : ℝ) * phiSieve β s *
            (Real.exp (-((2 : ℝ) ^ j * (s / 4))) * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
          dsimp only [phiSieve]; positivity
        have hmul := mul_le_mul_of_nonneg_right hratio_lo hnn
        linarith
      have hVqs_pos : 0 < prodV k qs := prodV_pos k qs hqs_gt
      have hbase_nn : 0 ≤ prodV k qs * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
        dsimp only [phiSieve]; positivity
      exact hih.trans (h1.trans (mul_le_mul_of_nonneg_right hexp_bound1 hbase_nn))
    have hterm2 : (prodV k lo - prodV k qs) * phiSieve β ((2 : ℝ) ^ j * s - 1) ≤
        (1 / 2 : ℝ) * (prodV k qs * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
      have hVqs_pos : 0 < prodV k qs := prodV_pos k qs hqs_gt
      have hphi_split : phiSieve β ((2 : ℝ) ^ j * s - 1) =
          phiSieve β s * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) *
            Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
        dsimp only [phiSieve]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have h1 : (prodV k lo - prodV k qs) * phiSieve β ((2 : ℝ) ^ j * s - 1) ≤
          prodV k lo * phiSieve β ((2 : ℝ) ^ j * s - 1) := by
        have hphi_nn : 0 ≤ phiSieve β ((2 : ℝ) ^ j * s - 1) := by dsimp only [phiSieve]; positivity
        nlinarith
      have h2 : prodV k lo * phiSieve β ((2 : ℝ) ^ j * s - 1) ≤
          ((20 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4))) *
            (prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
        rw [hphi_split]
        have heq : ((20 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4))) *
            (prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) =
            ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k qs) *
              (phiSieve β s * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) *
                Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by ring
        rw [heq]
        have hnn : 0 ≤ phiSieve β s * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) *
            Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
          dsimp only [phiSieve]; positivity
        exact mul_le_mul_of_nonneg_right hratio_lo hnn
      have hbase_nn : 0 ≤ prodV k qs * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
        dsimp only [phiSieve]; positivity
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hexp_bound2 hbase_nn))
    linarith

set_option maxHeartbeats 400000 in
lemma sumTail_full_le (k w : ℕ) (hk : 12 ≤ k) (hw : 2 * k < w)
    (hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ))
    (z D : ℝ) (hz : (w : ℝ) < z)
    (hs : (400 : ℝ) * (k : ℝ) ^ 2 ≤ Real.log D / Real.log z)
    (ps : List ℕ) (hdesc : ps.Pairwise (· > ·))
    (hps : ∀ p ∈ ps, p.Prime ∧ w < p ∧ (p : ℝ) ≤ z) :
    let β : ℝ := (400 : ℝ) * (k : ℝ) ^ 2
    let s : ℝ := Real.log D / Real.log z
    sumTail k ps (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      prodV k ps * phiSieve β s := by
  intro β s
  have hlogw_pos : 0 < Real.log (w : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hz_pos : (0 : ℝ) < z := lt_trans hw_pos hz
  have hz1 : (1 : ℝ) ≤ z := le_trans (by exact_mod_cast (by omega : 1 ≤ w)) hz.le
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hz.le)
  have hD_pos : 0 < Real.log D := by
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
    exact (div_pos_iff_of_pos_right hlogz_pos).mp hs_pos
  have hps_gt : ∀ p ∈ ps, 2 * k < p := fun p hp => by have := (hps p hp).2.1; omega
  have hVps_pos : 0 < prodV k ps := prodV_pos k ps hps_gt
  have hphi_pos : 0 < phiSieve β s := Real.exp_pos _
  -- Split ps at y0 = z^(1 - δ) with δ = 1/(40*k), and lo0 at y1 = z^(1/2)
  let δ : ℝ := 1 / ((40 : ℝ) * k)
  let y0 : ℝ := z ^ (1 - δ)
  let y1 : ℝ := z ^ (1 / 2 : ℝ)
  let hi0 : List ℕ := ps.filter (fun p : ℕ => decide (y0 < (p : ℝ)))
  let lo0 : List ℕ := ps.filter (fun p : ℕ => decide (¬ (y0 < (p : ℝ))))
  have hsplit0 : ps = hi0 ++ lo0 := list_split_desc ps hdesc y0
  have hlo0_desc : lo0.Pairwise (· > ·) := hdesc.filter _
  let hi1 : List ℕ := lo0.filter (fun p : ℕ => decide (y1 < (p : ℝ)))
  let lo1 : List ℕ := lo0.filter (fun p : ℕ => decide (¬ (y1 < (p : ℝ))))
  have hsplit1 : lo0 = hi1 ++ lo1 := list_split_desc lo0 hlo0_desc y1
  have hlo0_gt : ∀ p ∈ lo0, 2 * k < p := fun p hp => hps_gt p (List.mem_filter.mp hp).1
  have hlo1_gt : ∀ p ∈ lo1, 2 * k < p := fun p hp => hlo0_gt p (List.mem_filter.mp hp).1
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  -- Step 1: Bound hi0 contribution ≤ (1/2) * prodV k ps * phiSieve β s
  have hF_hi0 : ∀ p ∈ hi0,
      phiSieve β (Real.log D / Real.log (p : ℝ) - 1) ≤ phiSieve β (s - 1) := by
    intro p hp
    obtain ⟨_, hpw, hpz⟩ := hps p (List.mem_filter.mp hp).1
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos (by exact_mod_cast hpw.le))
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log z :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) hpz
    apply phiSieve_anti
    have : s ≤ Real.log D / Real.log (p : ℝ) :=
      div_le_div_of_nonneg_left hD_pos.le hlogp_pos hlogp_le
    linarith
  have htail0 : sumTail k ps (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      sumTail k lo0 (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) +
        (prodV k lo0 - prodV k ps) * phiSieve β (s - 1) := by
    conv_lhs => rw [hsplit0]
    conv_rhs => rw [hsplit0]
    exact sumTail_append_le k hi0 lo0 _ _ (hsplit0 ▸ hps_gt) hF_hi0
  have hratio0 : prodV k lo0 ≤ (12 / 10 : ℝ) * prodV k ps := by
    let a0 : ℝ := max (w : ℝ) y0
    have hwa0 : (w : ℝ) ≤ a0 := le_max_left _ _
    have ha0z : a0 ≤ z := by
      apply max_le hz.le
      calc y0 = z ^ (1 - δ) := rfl
        _ ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
        _ = z := Real.rpow_one z
    have hhi0_in : ∀ p ∈ hi0, p.Prime ∧ a0 < (p : ℝ) ∧ (p : ℝ) ≤ z := by
      intro p hp
      obtain ⟨hpm, hpf⟩ := List.mem_filter.mp hp
      obtain ⟨hpr, hpw, hpz⟩ := hps p hpm
      simp only [decide_eq_true_eq] at hpf
      exact ⟨hpr, max_lt (by exact_mod_cast hpw) hpf, hpz⟩
    have hrat := prodV_ratio_le_real k w (by omega) hw hlogw hi0 lo0
      ((pairwise_gt_nodup hdesc).filter _) a0 z hwa0 ha0z hhi0_in hlo0_gt
    rw [← hsplit0] at hrat
    have hlog_rat : Real.log z / Real.log a0 ≤ (1 - δ)⁻¹ := by
      have hloga0 : 0 < Real.log a0 := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa0)
      rw [div_le_iff₀ hloga0]
      have hy0_le : Real.log y0 ≤ Real.log a0 :=
        Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) (le_max_right _ _)
      have hlogy0 : Real.log y0 = (1 - δ) * Real.log z := Real.log_rpow hz_pos _
      have h1d_pos : 0 < 1 - δ := by linarith
      have : (1 - δ)⁻¹ * ((1 - δ) * Real.log z) = Real.log z := by
        rw [← mul_assoc, inv_mul_cancel₀ h1d_pos.ne', one_mul]
      have hmul := mul_le_mul_of_nonneg_left (hlogy0 ▸ hy0_le) (inv_nonneg.mpr h1d_pos.le)
      linarith
    have hpow0 : (Real.log z / Real.log a0) ^ (6 * k) ≤ 117 / 100 := by
      have hinv1 : (1 - δ)⁻¹ ≤ Real.exp (2 * δ) := inv_one_sub_le_exp_two_mul hδ_pos.le hδ_lt.le
      have h1 : (Real.log z / Real.log a0) ^ (6 * k) ≤ (Real.exp (2 * δ)) ^ (6 * k) :=
        pow_le_pow_left₀ (div_nonneg hlogz_pos.le
          (lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa0)).le) (hlog_rat.trans hinv1) (6 * k)
      have h2 : (Real.exp (2 * δ)) ^ (6 * k) = Real.exp (3 / 10 : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [δ]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      -- Wait: exp(3/10) ≈ 1.3498 > 1.17! Let's bound (1 - δ)⁻¹ ≤ 1 + 2 * δ? No, exp(3/10) = 1.3498!
      -- Actually (1 - 1/(40k))⁻¹ = 1 + 1/(40k - 1) ≤ exp(1/(39k)), so ^ (6k) ≤ exp(6/39) = exp(2/13) ≈ 1.1663!
      have hinv_tight : (1 - δ)⁻¹ ≤ Real.exp (1 / ((39 : ℝ) * k)) := by
        have h1d : 0 < 1 - δ := by linarith
        have hle : (1 - δ)⁻¹ ≤ 1 + 1 / ((39 : ℝ) * k) := by
          rw [inv_le_iff_one_le_mul₀' h1d]
          dsimp only [δ]
          have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
          have hmul : (1 - 1 / ((40 : ℝ) * k)) * (1 + 1 / ((39 : ℝ) * k)) =
              1 + (k - 1) / ((1560 : ℝ) * k ^ 2) := by
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp; ring
          rw [hmul]
          have : (0 : ℝ) ≤ (k - 1) / ((1560 : ℝ) * k ^ 2) := div_nonneg (by linarith) (by positivity)
          linarith
        exact hle.trans (by linarith [Real.add_one_le_exp (1 / ((39 : ℝ) * k))])
      have h1' : (Real.log z / Real.log a0) ^ (6 * k) ≤ (Real.exp (1 / ((39 : ℝ) * k))) ^ (6 * k) :=
        pow_le_pow_left₀ (div_nonneg hlogz_pos.le
          (lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa0)).le) (hlog_rat.trans hinv_tight) (6 * k)
      have h2' : (Real.exp (1 / ((39 : ℝ) * k))) ^ (6 * k) = Real.exp (2 / 13 : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      have h3' : Real.exp (2 / 13 : ℝ) ≤ 117 / 100 := by
        have h := Real.exp_bound (show |(2 / 13 : ℝ)| ≤ 1 by norm_num) (show 0 < 3 by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
        norm_num [abs_le] at h
        linarith
      linarith
    have h12 : (102 / 100 : ℝ) * (Real.log z / Real.log a0) ^ (6 * k) ≤ 12 / 10 := by linarith
    exact hrat.trans (mul_le_mul_of_nonneg_right h12 hVps_pos.le)
  have hterm0 : (prodV k lo0 - prodV k ps) * phiSieve β (s - 1) ≤ (1 / 2 : ℝ) * (prodV k ps * phiSieve β s) := by
    have hphi_step : phiSieve β (s - 1) = phiSieve β s * Real.exp (1 / 2 : ℝ) := by
      dsimp only [phiSieve]; rw [← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.exp_bound (show |(1 / 2 : ℝ)| ≤ 1 by norm_num) (show 0 < 3 by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
      norm_num [abs_le] at h
      linarith
    rw [hphi_step]
    have h1 : (prodV k lo0 - prodV k ps) * (phiSieve β s * Real.exp (1 / 2 : ℝ)) ≤
        (2 / 10 * prodV k ps) * (phiSieve β s * Real.exp (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 / 10 * prodV k ps) * (phiSieve β s * Real.exp (1 / 2 : ℝ)) ≤
        (2 / 10 * prodV k ps) * (phiSieve β s * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_half hphi_pos.le) (by positivity)
    have h3 : 0 ≤ prodV k ps * phiSieve β s := by positivity
    linarith
  -- Step 2: Bound hi1 contribution ≤ (1/4) * prodV k ps * phiSieve β s
  have hF_hi1 : ∀ p ∈ hi1,
      phiSieve β (Real.log D / Real.log (p : ℝ) - 1) ≤ phiSieve β (s * (1 + δ) - 1) := by
    intro p hp
    have hlo0_m : p ∈ lo0 := (List.mem_filter.mp hp).1
    obtain ⟨hpm, hpf0⟩ := List.mem_filter.mp hlo0_m
    obtain ⟨_, hpw, _⟩ := hps p hpm
    simp only [decide_eq_true_eq, not_lt] at hpf0
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos (by exact_mod_cast hpw.le))
    have hlogp_le : Real.log (p : ℝ) ≤ (1 - δ) * Real.log z := by
      calc Real.log (p : ℝ) ≤ Real.log y0 := Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) hpf0
        _ = (1 - δ) * Real.log z := Real.log_rpow hz_pos _
    apply phiSieve_anti
    have hdiv : s * (1 + δ) ≤ Real.log D / Real.log (p : ℝ) := by
      dsimp only [s]
      rw [le_div_iff₀ hlogp_pos]
      have hprod_le : (1 + δ) * (1 - δ) ≤ 1 := by nlinarith
      calc Real.log D / Real.log z * (1 + δ) * Real.log (p : ℝ)
          ≤ Real.log D / Real.log z * (1 + δ) * ((1 - δ) * Real.log z) :=
            mul_le_mul_of_nonneg_left hlogp_le (by positivity)
        _ = ((1 + δ) * (1 - δ)) * ((Real.log D / Real.log z) * Real.log z) := by ring
        _ = ((1 + δ) * (1 - δ)) * Real.log D := by rw [div_mul_cancel₀ _ hlogz_pos.ne']
        _ ≤ 1 * Real.log D := mul_le_mul_of_nonneg_right hprod_le hD_pos.le
        _ = Real.log D := one_mul _
    linarith
  have htail1 : sumTail k lo0 (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      sumTail k lo1 (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) +
        (prodV k lo1 - prodV k lo0) * phiSieve β (s * (1 + δ) - 1) := by
    conv_lhs => rw [hsplit1]
    conv_rhs => rw [hsplit1]
    exact sumTail_append_le k hi1 lo1 _ _ (hsplit1 ▸ hlo0_gt) hF_hi1
  have hratio_lo1 : prodV k lo1 ≤ (2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k ps := by
    have hsplit_all : ps = (hi0 ++ hi1) ++ lo1 := by rw [hsplit0, hsplit1, List.append_assoc]
    have hnd_all : (hi0 ++ hi1).Nodup := by
      have hnd := pairwise_gt_nodup hdesc
      rw [hsplit_all] at hnd
      exact (List.nodup_append.mp hnd).1
    let a1 : ℝ := max (w : ℝ) y1
    have hwa1 : (w : ℝ) ≤ a1 := le_max_left _ _
    have ha1z : a1 ≤ z := by
      apply max_le hz.le
      calc y1 = z ^ (1 / 2 : ℝ) := rfl
        _ ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
        _ = z := Real.rpow_one z
    have hhi_in : ∀ p ∈ hi0 ++ hi1, p.Prime ∧ a1 < (p : ℝ) ∧ (p : ℝ) ≤ z := by
      intro p hp
      rcases List.mem_append.mp hp with hp0 | hp1
      · obtain ⟨hpm, hpf0⟩ := List.mem_filter.mp hp0
        obtain ⟨hpr, hpw, hpz⟩ := hps p hpm
        simp only [decide_eq_true_eq] at hpf0
        have hy1_le_y0 : y1 ≤ y0 :=
          Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
        exact ⟨hpr, max_lt (by exact_mod_cast hpw) (lt_of_le_of_lt hy1_le_y0 hpf0), hpz⟩
      · obtain ⟨hlo0m, hpf1⟩ := List.mem_filter.mp hp1
        obtain ⟨hpm, _⟩ := List.mem_filter.mp hlo0m
        obtain ⟨hpr, hpw, hpz⟩ := hps p hpm
        simp only [decide_eq_true_eq] at hpf1
        exact ⟨hpr, max_lt (by exact_mod_cast hpw) hpf1, hpz⟩
    have hrat := prodV_ratio_le_real k w (by omega) hw hlogw (hi0 ++ hi1) lo1 hnd_all
      a1 z hwa1 ha1z hhi_in hlo1_gt
    rw [← hsplit_all] at hrat
    have hlog_rat : Real.log z / Real.log a1 ≤ 2 := by
      have hloga1 : 0 < Real.log a1 := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa1)
      rw [div_le_iff₀ hloga1]
      have hy1_le : Real.log y1 ≤ Real.log a1 :=
        Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) (le_max_right _ _)
      have hlogy1 : Real.log y1 = (1 / 2 : ℝ) * Real.log z := Real.log_rpow hz_pos _
      linarith
    have hpow1 : (Real.log z / Real.log a1) ^ (6 * k) ≤ (2 : ℝ) ^ (6 * k) :=
      pow_le_pow_left₀ (div_nonneg hlogz_pos.le
        (lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa1)).le) hlog_rat (6 * k)
    have h102 : (102 / 100 : ℝ) * (Real.log z / Real.log a1) ^ (6 * k) ≤ (2 : ℝ) * (2 : ℝ) ^ (6 * k) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * k) := by positivity
      nlinarith
    exact hrat.trans (mul_le_mul_of_nonneg_right h102 hVps_pos.le)
  have hterm1 : (prodV k lo1 - prodV k lo0) * phiSieve β (s * (1 + δ) - 1) ≤
      (1 / 4 : ℝ) * (prodV k ps * phiSieve β s) := by
    have hphi_split : phiSieve β (s * (1 + δ) - 1) = phiSieve β s * Real.exp ((1 - s * δ) / 2) := by
      dsimp only [phiSieve]; rw [← Real.exp_add]; congr 1; ring
    have hVlo0_pos : 0 < prodV k lo0 := prodV_pos k lo0 hlo0_gt
    have hphi1_nn : 0 ≤ phiSieve β (s * (1 + δ) - 1) := (Real.exp_pos _).le
    have hbound : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp ((1 - s * δ) / 2) ≤ 1 / 4 := by
      have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      have hsδ : (10 : ℝ) * k ≤ s * δ := by
        dsimp only [δ]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have heq : (400 : ℝ) * (k : ℝ) ^ 2 * (1 / ((40 : ℝ) * k)) = (10 : ℝ) * k := by
          field_simp; ring
        have hmul := mul_le_mul_of_nonneg_right hs hδ_pos.le
        linarith
      have harg : Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) + (1 - s * δ) / 2 ≤ -2 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        nlinarith
      have hrew : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp ((1 - s * δ) / 2) =
          Real.exp (Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) + (1 - s * δ) / 2) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      rw [hrew]
      have he2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_gt_d9]
      exact (Real.exp_le_exp.mpr harg).trans he2
    have h1 : (prodV k lo1 - prodV k lo0) * phiSieve β (s * (1 + δ) - 1) ≤
        prodV k lo1 * phiSieve β (s * (1 + δ) - 1) := by nlinarith
    have h2 : prodV k lo1 * phiSieve β (s * (1 + δ) - 1) ≤
        ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp ((1 - s * δ) / 2)) * (prodV k ps * phiSieve β s) := by
      rw [hphi_split]
      have heq : ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp ((1 - s * δ) / 2)) * (prodV k ps * phiSieve β s) =
          ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k ps) * (phiSieve β s * Real.exp ((1 - s * δ) / 2)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hratio_lo1 (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hbound (by positivity)))
  -- Step 3: Bound lo1 contribution ≤ (1/4) * prodV k ps * phiSieve β s via sumTail_dyadic_le
  have hlo1_props : ∀ q ∈ lo1, q.Prime ∧ w < q ∧ (q : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ 1) := by
    intro q hq
    obtain ⟨hlo0m, hqf1⟩ := List.mem_filter.mp hq
    obtain ⟨hpm, _⟩ := List.mem_filter.mp hlo0m
    obtain ⟨hpr, hqw, _⟩ := hps q hpm
    simp only [decide_eq_true_eq, not_lt] at hqf1
    dsimp only [y1] at hqf1
    exact ⟨hpr, hqw, by simpa only [pow_one] using hqf1⟩
  obtain ⟨fuel, hfuel⟩ : ∃ fuel : ℕ, Real.log z * (1 / 2 : ℝ) ^ (1 + fuel) ≤ Real.log (w : ℝ) := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hlogw_pos hlogz_pos) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, ?_⟩
    have h1 : (1 / 2 : ℝ) ^ (1 + N) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left N 1)
    have h2 : (1 / 2 : ℝ) ^ N * Real.log z < Real.log (w : ℝ) := (lt_div_iff₀ hlogz_pos).mp hN
    nlinarith
  have hdyadic := sumTail_dyadic_le k w hk hw hlogw z D hz hs fuel 1 le_rfl hfuel
    lo1 (hlo0_desc.filter _) hlo1_props
  have hterm2 : sumTail k lo1 (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      (1 / 4 : ℝ) * (prodV k ps * phiSieve β s) := by
    have hbound : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * (1 / 10 : ℝ) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4))) ≤ 1 / 4 := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have harg : Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) - s / 4 ≤ -1 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        have hs1 : (400 : ℝ) * (k : ℝ) ^ 2 ≤ s := hs
        have hk2 : (12 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : 0 ≤ ((k : ℝ) - 12) * (k : ℝ) := by positivity
          linarith
        have h6k : (6 * k : ℕ) * Real.log 2 ≤ (6 * k : ℝ) := by
          have hnn : (0 : ℝ) ≤ (6 * k : ℕ) := by positivity
          have := mul_le_mul_of_nonneg_left hlog2.le hnn
          push_cast at this ⊢
          linarith
        linarith
      have hrew : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4))) =
          Real.exp (Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) - s / 4) := by
        have hsimp : -(((2 : ℝ) ^ 1 - 1) * (s / 4)) = -(s / 4) := by ring
        rw [hsimp, Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg, ← div_eq_mul_inv]
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      have hle : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4))) ≤ 1 / 2 := by
        rw [hrew]; exact (Real.exp_le_exp.mpr harg).trans he1
      linarith
    have h1 : prodV k lo1 * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4))) ≤
        ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * (1 / 10 : ℝ) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4)))) *
          (prodV k ps * phiSieve β s) := by
      have heq : ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * (1 / 10 : ℝ) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4)))) *
          (prodV k ps * phiSieve β s) =
          ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k ps) * ((1 / 10 : ℝ) * phiSieve β s *
            Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4)))) := by ring
      rw [heq, mul_assoc (prodV k lo1), mul_assoc (prodV k lo1)]
      exact mul_le_mul_of_nonneg_right hratio_lo1 (by positivity)
    exact hdyadic.trans (h1.trans (mul_le_mul_of_nonneg_right hbound (by positivity)))
  linarith

lemma sieve_main_bound (k w : ℕ) (hk : 12 ≤ k) (hw : 2 * k < w)
    (hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ)) :
    let β : ℝ := (400 : ℝ) * (k : ℝ) ^ 2
    ∀ (N : ℕ) (ps : List ℕ), ps.length ≤ N → ps.Pairwise (· > ·) →
      (∀ p ∈ ps, p.Prime ∧ w < p) →
      ∀ (z D : ℝ), 0 < D → (w : ℝ) < z → (∀ p ∈ ps, (p : ℝ) ≤ z) →
        ((β ≤ Real.log D / Real.log z →
          sieveSum true β D ps (multG k) - prodV k ps ≤ prodV k ps * phiSieve β (Real.log D / Real.log z)) ∧
         (β + 1 ≤ Real.log D / Real.log z →
          prodV k ps - sieveSum false β D ps (multG k) ≤ prodV k ps * phiSieve β (Real.log D / Real.log z))) := by
  intro β N
  have hlogw_pos : 0 < Real.log (w : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  induction N with
  | zero =>
    intro ps hlen _ _ z D _ _ _
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    constructor <;> intro _ <;> simp only [sieveSum, prodV_nil, multG, Nat.primeFactors_one,
      Finset.prod_empty, sub_self, one_mul] <;> exact (Real.exp_pos _).le
  | succ N ih =>
    intro ps hlen hdesc hps z D hD_pos hz hpz
    have hprime : ∀ p ∈ ps, p.Prime := fun p hp => (hps p hp).1
    have hnd : ps.Nodup := pairwise_gt_nodup hdesc
    have hz_pos : (0 : ℝ) < z := lt_trans hw_pos hz
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hz.le)
    have htail_props : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
        qs.length ≤ N ∧ qs.Pairwise (· > ·) ∧ (∀ q ∈ qs, q.Prime ∧ w < q) ∧
        (w : ℝ) < (p : ℝ) ∧ (∀ q ∈ qs, (q : ℝ) ≤ (p : ℝ)) ∧ (p : ℝ) ≤ z := by
      intro hi p qs heq
      have hlen_qs : qs.length ≤ N := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons] at this
        omega
      have hdesc' : (p :: qs).Pairwise (· > ·) := (List.pairwise_append.mp (heq ▸ hdesc)).2.1
      obtain ⟨hp_gt, hqs_desc⟩ := List.pairwise_cons.mp hdesc'
      have hp_mem : p ∈ ps := heq ▸ List.mem_append_right hi (List.mem_cons_self ..)
      have hqs_mem : ∀ q ∈ qs, q ∈ ps := fun q hq =>
        heq ▸ List.mem_append_right hi (List.mem_cons_of_mem p hq)
      exact ⟨hlen_qs, hqs_desc, fun q hq => hps q (hqs_mem q hq),
        by exact_mod_cast (hps p hp_mem).2, fun q hq => by exact_mod_cast (hp_gt q hq).le, hpz p hp_mem⟩
    constructor
    · intro hs
      apply (buchstab_pos_le k β D ps (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) hprime hnd _).trans
      · exact sumTail_full_le k w hk hw hlogw z D hz hs ps hdesc (fun p hp => ⟨(hps p hp).1, (hps p hp).2, hpz p hp⟩)
      · intro hi p qs heq
        obtain ⟨hlen_qs, hqs_desc, hqs_p, hwp, hqp, hpz_p⟩ := htail_props hi p qs heq
        have hp_pos : (0 : ℝ) < p := lt_trans hw_pos hwp
        have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwp.le)
        have hlog_div : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
          rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
        split_ifs with hcut
        · have hs' : β + 1 ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
            rw [hlog_div]
            have hlog_cut : (β + 2) * Real.log (p : ℝ) ≤ Real.log D := by
              calc (β + 2) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ (β + 2)) := (Real.log_rpow hp_pos _).symm
                _ ≤ Real.log D := Real.log_le_log (Real.rpow_pos_of_pos hp_pos _) hcut
            have : β + 2 ≤ Real.log D / Real.log (p : ℝ) := (le_div_iff₀ hlogp_pos).mpr hlog_cut
            linarith
          have hsub := (ih qs hlen_qs hqs_desc hqs_p (p : ℝ) (D / (p : ℝ)) (div_pos hD_pos hp_pos) hwp hqp).2 hs'
          rwa [hlog_div] at hsub
        · push Not at hcut
          have hlog_lt : Real.log D < (β + 2) * Real.log (p : ℝ) := by
            calc Real.log D < Real.log ((p : ℝ) ^ (β + 2)) := Real.log_lt_log hD_pos hcut
              _ = (β + 2) * Real.log (p : ℝ) := Real.log_rpow hp_pos _
          have hrat_lt : Real.log D / Real.log (p : ℝ) < β + 2 := (div_lt_iff₀ hlogp_pos).mpr hlog_lt
          have h1_le : 1 ≤ phiSieve β (Real.log D / Real.log (p : ℝ) - 1) := by
            dsimp only [phiSieve]
            exact Real.one_le_exp (by linarith)
          have hVqs_pos : 0 < prodV k qs := prodV_pos k qs (fun q hq => by have := (hqs_p q hq).2; omega)
          nlinarith
    · intro hs
      apply (buchstab_neg_le k β D ps (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) hprime hnd _).trans
      · exact sumTail_full_le k w hk hw hlogw z D hz (by linarith) ps hdesc
          (fun p hp => ⟨(hps p hp).1, (hps p hp).2, hpz p hp⟩)
      · intro hi p qs heq
        obtain ⟨hlen_qs, hqs_desc, hqs_p, hwp, hqp, hpz_p⟩ := htail_props hi p qs heq
        have hp_pos : (0 : ℝ) < p := lt_trans hw_pos hwp
        have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwp.le)
        have hlog_div : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
          rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
        have hlogD_pos : 0 < Real.log D := by
          have hβ_pos : 0 < β := by positivity
          have : 0 < Real.log D / Real.log z := by linarith
          exact (div_pos_iff_of_pos_right hlogz_pos).mp this
        have hs' : β ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
          rw [hlog_div]
          have h1 : Real.log D / Real.log z ≤ Real.log D / Real.log (p : ℝ) :=
            div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos (Real.log_le_log hp_pos hpz_p)
          linarith
        have hsub := (ih qs hlen_qs hqs_desc hqs_p (p : ℝ) (D / (p : ℝ)) (div_pos hD_pos hp_pos) hwp hqp).1 hs'
        rwa [hlog_div] at hsub

/- ### Section 4: Sieve Support, Remainder Bound, and CRT Counting -/

noncomputable def sieveSupp (sign : Bool) (β D : ℝ) : List ℕ → Finset ℕ
  | [] => {1}
  | p :: ps =>
    match sign with
    | false => sieveSupp false β D ps ∪ (sieveSupp true β (D / (p : ℝ)) ps).image (p * ·)
    | true =>
      if (p : ℝ) ^ (β + 2) ≤ D then
        sieveSupp true β D ps ∪ (sieveSupp false β (D / (p : ℝ)) ps).image (p * ·)
      else
        sieveSupp true β D ps

lemma mem_sieveSupp_props (sign : Bool) (β D : ℝ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) :
    ∀ d ∈ sieveSupp sign β D ps, 0 < d ∧ ∀ q ∈ d.primeFactors, q ∈ ps := by
  induction ps generalizing sign D with
  | nil =>
    intro d hd
    simp only [sieveSupp, Finset.mem_singleton] at hd
    subst hd
    simp
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    intro d hd
    have hbranch : ∀ (s1 s2 : Bool),
        d ∈ sieveSupp s1 β D ps ∪ (sieveSupp s2 β (D / (p : ℝ)) ps).image (p * ·) →
        0 < d ∧ ∀ q ∈ d.primeFactors, q ∈ p :: ps := by
      intro s1 s2 hm
      rcases Finset.mem_union.mp hm with hm | hm
      · obtain ⟨hd0, hpf⟩ := ih s1 D hps d hm
        exact ⟨hd0, fun q hq => List.mem_cons_of_mem p (hpf q hq)⟩
      · rcases Finset.mem_image.mp hm with ⟨d', hd', rfl⟩
        obtain ⟨hd'0, hpf⟩ := ih s2 (D / (p : ℝ)) hps d' hd'
        refine ⟨Nat.mul_pos hp.pos hd'0, fun q hq => ?_⟩
        rw [Nat.primeFactors_mul hp.ne_zero hd'0.ne', Finset.mem_union] at hq
        rcases hq with hq | hq
        · have hqp := Nat.mem_primeFactors.mp hq
          have : q = p := (Nat.prime_dvd_prime_iff_eq hqp.1 hp).mp hqp.2.1
          subst this; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem p (hpf q hq)
    cases sign
    · exact hbranch false true hd
    · simp only [sieveSupp] at hd
      split_ifs at hd
      · exact hbranch true false hd
      · obtain ⟨hd0, hpf⟩ := ih true D hps d hd
        exact ⟨hd0, fun q hq => List.mem_cons_of_mem p (hpf q hq)⟩

lemma sieveAbs_eq_sum_sieveSupp (sign : Bool) (β D : ℝ) (ps : List ℕ) (f : ℕ → ℝ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) :
    sieveAbs sign β D ps f = ∑ d ∈ sieveSupp sign β D ps, f d := by
  induction ps generalizing sign D f with
  | nil => simp [sieveAbs, sieveSupp]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hdisj : ∀ (s1 s2 : Bool),
        Disjoint (sieveSupp s1 β D ps) ((sieveSupp s2 β (D / (p : ℝ)) ps).image (p * ·)) := by
      intro s1 s2
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rcases Finset.mem_image.mp hd2 with ⟨d', hd', rfl⟩
      obtain ⟨hd1_pos, hpf1⟩ := mem_sieveSupp_props s1 β D ps hps (p * d') hd1
      have hp_mem : p ∈ (p * d').primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p d', hd1_pos.ne'⟩
      exact hp_not (hpf1 p hp_mem)
    have hinj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    cases sign
    · simp only [sieveAbs, sieveSupp]
      rw [Finset.sum_union (hdisj false true), Finset.sum_image (fun _ _ _ _ h => hinj h),
        ih false D f hps hps_nd, ih true (D / (p : ℝ)) (fun d => f (p * d)) hps hps_nd]
    · simp only [sieveAbs, sieveSupp]
      split_ifs
      · rw [Finset.sum_union (hdisj true false), Finset.sum_image (fun _ _ _ _ h => hinj h),
          ih true D f hps hps_nd, ih false (D / (p : ℝ)) (fun d => f (p * d)) hps hps_nd]
      · exact ih true D f hps hps_nd

lemma mem_sieveSupp_le_D (sign : Bool) (β D : ℝ) (ps : List ℕ)
    (hβ : 0 ≤ β) (hprime : ∀ p ∈ ps, p.Prime) (hdesc : ps.Pairwise (· > ·))
    (hD : 1 ≤ D) (hfalse : sign = false → ∀ p ∈ ps, (p : ℝ) ≤ D) :
    ∀ d ∈ sieveSupp sign β D ps, 1 ≤ d ∧ (d : ℝ) ≤ D := by
  induction ps generalizing sign D with
  | nil =>
    intro d hd
    simp only [sieveSupp, Finset.mem_singleton] at hd
    subst hd
    exact ⟨le_rfl, by simpa using hD⟩
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_gt, hps_desc⟩ := List.pairwise_cons.mp hdesc
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    intro d hd
    cases sign
    · simp only [sieveSupp, Finset.mem_union] at hd
      rcases hd with hd | hd
      · exact ih false D hps hps_desc hD (fun _ q hq => hfalse rfl q (List.mem_cons_of_mem p hq)) d hd
      · rcases Finset.mem_image.mp hd with ⟨d', hd', rfl⟩
        have hpD : (p : ℝ) ≤ D := hfalse rfl p (List.mem_cons_self ..)
        have hDp : 1 ≤ D / (p : ℝ) := (one_le_div hp_pos).mpr hpD
        obtain ⟨hd'1, hd'D⟩ := ih true (D / (p : ℝ)) hps hps_desc hDp (fun h => by cases h) d' hd'
        refine ⟨Nat.mul_pos hp.pos hd'1, ?_⟩
        push_cast
        calc (p : ℝ) * (d' : ℝ) ≤ (p : ℝ) * (D / (p : ℝ)) := mul_le_mul_of_nonneg_left hd'D hp_pos.le
          _ = D := mul_div_cancel₀ D hp_pos.ne'
    · simp only [sieveSupp] at hd
      split_ifs at hd with hcut
      · rcases Finset.mem_union.mp hd with hd | hd
        · exact ih true D hps hps_desc hD (fun h => by cases h) d hd
        · rcases Finset.mem_image.mp hd with ⟨d', hd', rfl⟩
          have hp2_le : (p : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ (β + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hp_sq : (p : ℝ) * (p : ℝ) ≤ D := by
            have hsq : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) * (p : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
            calc (p : ℝ) * (p : ℝ) = (p : ℝ) ^ (2 : ℝ) := hsq.symm
              _ ≤ (p : ℝ) ^ (β + 2) := hp2_le
              _ ≤ D := hcut
          have hp_le_Dp : (p : ℝ) ≤ D / (p : ℝ) := (le_div_iff₀ hp_pos).mpr hp_sq
          have hDp : 1 ≤ D / (p : ℝ) := by linarith
          have hq_le : ∀ q ∈ ps, (q : ℝ) ≤ D / (p : ℝ) := fun q hq => by
            have hqp : (q : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt q hq
            linarith
          obtain ⟨hd'1, hd'D⟩ := ih false (D / (p : ℝ)) hps hps_desc hDp (fun _ => hq_le) d' hd'
          refine ⟨Nat.mul_pos hp.pos hd'1, ?_⟩
          push_cast
          calc (p : ℝ) * (d' : ℝ) ≤ (p : ℝ) * (D / (p : ℝ)) := mul_le_mul_of_nonneg_left hd'D hp_pos.le
            _ = D := mul_div_cancel₀ D hp_pos.ne'
      · exact ih true D hps hps_desc hD (fun h => by cases h) d hd

lemma pow_omega_le (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (k : ℝ) ^ d.primeFactors.card ≤ (k : ℝ) ^ (k ^ 4) * (d : ℝ) ^ (1 / 4 : ℝ) := by
  let S1 := d.primeFactors.filter (· ≤ k ^ 4)
  let S2 := d.primeFactors.filter (fun p => ¬ p ≤ k ^ 4)
  have hcard : d.primeFactors.card = S1.card + S2.card := by
    dsimp only [S1, S2]
    exact (Finset.card_filter_add_card_filter_not (s := d.primeFactors) (p := (· ≤ k ^ 4))).symm
  have hS1 : S1.card ≤ k ^ 4 := by
    have hsub : S1 ⊆ Finset.Icc 1 (k ^ 4) := by
      intro p hp
      obtain ⟨hpm, hple⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hpm).1.pos, hple⟩
    calc S1.card ≤ (Finset.Icc 1 (k ^ 4)).card := Finset.card_le_card hsub
      _ = k ^ 4 := by simp
  have hS1_pow : (k : ℝ) ^ S1.card ≤ (k : ℝ) ^ (k ^ 4) :=
    pow_le_pow_right₀ (by exact_mod_cast hk) hS1
  have hS2_pow : (k : ℝ) ^ S2.card ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
    have hprod_dvd : (∏ p ∈ S2, p) ∣ d := by
      have h1 : (∏ p ∈ S2, p) ∣ (∏ p ∈ d.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset S2 d.primeFactors id (Finset.filter_subset _ _)
      exact h1.trans (Nat.prod_primeFactors_dvd d)
    have hprod_le : (∏ p ∈ S2, (p : ℝ)) ≤ (d : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
    have hk4_le : ((k : ℝ) ^ S2.card) ^ (4 : ℕ) ≤ (d : ℝ) := by
      calc ((k : ℝ) ^ S2.card) ^ (4 : ℕ)
          = ((k : ℝ) ^ (4 : ℕ)) ^ S2.card := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = ∏ _p ∈ S2, (k : ℝ) ^ (4 : ℕ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S2, (p : ℝ) := by
            apply Finset.prod_le_prod (fun _ _ => by positivity)
            intro p hp
            have hgt : k ^ 4 < p := not_le.mp (Finset.mem_filter.mp hp).2
            exact_mod_cast hgt.le
        _ ≤ (d : ℝ) := hprod_le
    have hnn : 0 ≤ (k : ℝ) ^ S2.card := by positivity
    calc (k : ℝ) ^ S2.card
        = (((k : ℝ) ^ S2.card) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hnn]; norm_num
      _ = (((k : ℝ) ^ S2.card) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hk4_le (by norm_num)
  rw [hcard, pow_add]
  exact mul_le_mul hS1_pow hS2_pow (by positivity) (by positivity)

lemma sieveAbs_pow_omega_le (k : ℕ) (hk : 1 ≤ k) (β D : ℝ) (hβ : 0 ≤ β) (hD : 1 ≤ D)
    (ps : List ℕ) (hprime : ∀ p ∈ ps, p.Prime) (hdesc : ps.Pairwise (· > ·))
    (hpsD : ∀ p ∈ ps, (p : ℝ) ≤ D) :
    sieveAbs false β D ps (fun d => (k : ℝ) ^ d.primeFactors.card) ≤
      (k : ℝ) ^ (k ^ 4) * D * D ^ (1 / 4 : ℝ) := by
  rw [sieveAbs_eq_sum_sieveSupp false β D ps _ hprime (pairwise_gt_nodup hdesc)]
  have hsub : sieveSupp false β D ps ⊆ Finset.Icc 1 ⌊D⌋₊ := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := mem_sieveSupp_le_D false β D ps hβ hprime hdesc hD (fun _ => hpsD) d hd
    exact Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdD⟩
  have hcard : ((sieveSupp false β D ps).card : ℝ) ≤ D := by
    have h1 : (sieveSupp false β D ps).card ≤ ⌊D⌋₊ := by
      calc (sieveSupp false β D ps).card ≤ (Finset.Icc 1 ⌊D⌋₊).card := Finset.card_le_card hsub
        _ = ⌊D⌋₊ := by simp
    exact (by exact_mod_cast h1 : ((sieveSupp false β D ps).card : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith))
  calc ∑ d ∈ sieveSupp false β D ps, (k : ℝ) ^ d.primeFactors.card
      ≤ ∑ _d ∈ sieveSupp false β D ps, ((k : ℝ) ^ (k ^ 4) * D ^ (1 / 4 : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hd1, hdD⟩ := mem_sieveSupp_le_D false β D ps hβ hprime hdesc hD (fun _ => hpsD) d hd
        exact (pow_omega_le k d hk hd1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdD (by norm_num)) (by positivity))
    _ = ((sieveSupp false β D ps).card : ℝ) * ((k : ℝ) ^ (k ^ 4) * D ^ (1 / 4 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * ((k : ℝ) ^ (k ^ 4) * D ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (k : ℝ) ^ (k ^ 4) * D * D ^ (1 / 4 : ℝ) := by ring

lemma count_Ico_modEq (M r : ℕ) (hM : 0 < M) (hr : r < M) :
    ∀ N : ℕ, ((Finset.Ico 0 N).filter (fun n => n % M = r)).card = (N + M - 1 - r) / M := by
  intro N
  induction N with
  | zero =>
    simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
    symm
    exact Nat.div_eq_of_lt (by omega)
  | succ N ih =>
    have hsplit : Finset.Ico 0 (N + 1) = insert N (Finset.Ico 0 N) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.filter_insert]
    have hnot : N ∉ (Finset.Ico 0 N).filter (fun n => n % M = r) := by
      simp
    have ha : N + 1 + M - 1 - r = (N + M - 1 - r) + 1 := by omega
    rw [ha]
    have hNdiv := Nat.div_add_mod N M
    split_ifs with hmod
    · rw [Finset.card_insert_of_notMem hnot, ih]
      have hsucc : (N + M - 1 - r) + 1 = M * (N / M + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      have hpred : N + M - 1 - r = M * (N / M) + (M - 1) := by omega
      rw [hsucc, Nat.mul_div_right _ hM, hpred, Nat.mul_add_div hM,
        Nat.div_eq_of_lt (by omega : M - 1 < M), add_zero]
    · rw [ih]
      have hlt : N % M < M := Nat.mod_lt N hM
      by_cases hcmp : N % M < r
      · have hsucc : (N + M - 1 - r) + 1 = M * (N / M) + (N % M + M - r) := by omega
        have hpred : N + M - 1 - r = M * (N / M) + (N % M + M - 1 - r) := by omega
        rw [hsucc, hpred, Nat.mul_add_div hM, Nat.mul_add_div hM,
          Nat.div_eq_of_lt (by omega : N % M + M - r < M),
          Nat.div_eq_of_lt (by omega : N % M + M - 1 - r < M)]
      · have hgt : r < N % M := by omega
        have hsucc : (N + M - 1 - r) + 1 = M * (N / M + 1) + (N % M - r) := by
          rw [Nat.mul_add, mul_one]; omega
        have hpred : N + M - 1 - r = M * (N / M + 1) + (N % M - 1 - r) := by
          rw [Nat.mul_add, mul_one]; omega
        rw [hsucc, hpred, Nat.mul_add_div hM, Nat.mul_add_div hM,
          Nat.div_eq_of_lt (by omega : N % M - r < M),
          Nat.div_eq_of_lt (by omega : N % M - 1 - r < M)]

lemma card_Ioc_modEq_approx (x M r : ℕ) (hM : 0 < M) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ r [MOD M])).card : ℝ) - (x : ℝ) / (M : ℝ)| ≤ 1 := by
  let r' := r % M
  have hr' : r' < M := Nat.mod_lt r hM
  have hfilt : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ r [MOD M]) =
      (Finset.Ico 0 (2 * x + 1)).filter (fun n => n % M = r') \
        (Finset.Ico 0 (x + 1)).filter (fun n => n % M = r') := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_Ico, Finset.mem_Ico]
    dsimp only [Nat.ModEq, r']
    constructor
    · rintro ⟨⟨h1, h2⟩, hmod⟩
      exact ⟨⟨⟨Nat.zero_le n, by omega⟩, hmod⟩, fun ⟨⟨_, h3⟩, _⟩ => by omega⟩
    · rintro ⟨⟨⟨_, h2⟩, hmod⟩, hnot⟩
      refine ⟨⟨?_, by omega⟩, hmod⟩
      by_contra hle
      exact hnot ⟨⟨Nat.zero_le n, by omega⟩, hmod⟩
  have hsub : (Finset.Ico 0 (x + 1)).filter (fun n => n % M = r') ⊆
      (Finset.Ico 0 (2 * x + 1)).filter (fun n => n % M = r') := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    omega
  rw [hfilt, Finset.card_sdiff_of_subset hsub, count_Ico_modEq M r' hM hr' (2 * x + 1),
    count_Ico_modEq M r' hM hr' (x + 1)]
  let u := x + M - r'
  have hu1 : x + 1 + M - 1 - r' = u := by omega
  have hu2 : 2 * x + 1 + M - 1 - r' = u + x := by omega
  rw [hu1, hu2]
  have hle : u / M ≤ (u + x) / M := Nat.div_le_div_right (Nat.le_add_right u x)
  rw [Nat.cast_sub hle]
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((u + x) / M : ℕ) * M + (u + x) % M = u + x := by
    linarith [Nat.div_add_mod (u + x) M]
  have h2 : (u / M : ℕ) * M + u % M = u := by
    linarith [Nat.div_add_mod u M]
  have h1r : (((u + x) / M : ℕ) : ℝ) * (M : ℝ) + (((u + x) % M : ℕ) : ℝ) = (u : ℝ) + (x : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h1
    simpa only [Nat.cast_add, Nat.cast_mul] using this
  have h2r : ((u / M : ℕ) : ℝ) * (M : ℝ) + ((u % M : ℕ) : ℝ) = (u : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h2
    simpa only [Nat.cast_add, Nat.cast_mul] using this
  have hdiff : ((((u + x) / M : ℕ) : ℝ) - ((u / M : ℕ) : ℝ) - (x : ℝ) / (M : ℝ)) * (M : ℝ) =
      ((u % M : ℕ) : ℝ) - (((u + x) % M : ℕ) : ℝ) := by
    field_simp
    linarith
  have hrem1 : (0 : ℝ) ≤ ((u % M : ℕ) : ℝ) ∧ ((u % M : ℕ) : ℝ) < (M : ℝ) :=
    ⟨by positivity, by exact_mod_cast Nat.mod_lt u hM⟩
  have hrem2 : (0 : ℝ) ≤ (((u + x) % M : ℕ) : ℝ) ∧ (((u + x) % M : ℕ) : ℝ) < (M : ℝ) :=
    ⟨by positivity, by exact_mod_cast Nat.mod_lt (u + x) hM⟩
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

lemma crt_count_Ioc_list (x Q' γ' k : ℕ) (hQ' : 0 < Q') (hk : 1 ≤ k) (qs : List ℕ)
    (hnd : qs.Nodup) (hq : ∀ p ∈ qs, p.Prime ∧ 2 * k < p ∧ Nat.Coprime Q' p) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ qs, n % p < k)).card : ℝ) -
      ((x : ℝ) / (Q' : ℝ)) * (∏ p ∈ qs.toFinset, (k : ℝ) / (p : ℝ))| ≤ (k : ℝ) ^ qs.length := by
  induction qs generalizing Q' γ' with
  | nil =>
    simp only [List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true, List.toFinset_nil,
      Finset.prod_empty, mul_one, List.length_nil, pow_zero]
    exact card_Ioc_modEq_approx x Q' γ' hQ'
  | cons p rs ih =>
    obtain ⟨hp_not, hrs_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hp_prime, hpk, hQ'p⟩ := hq p (List.mem_cons_self ..)
    have hsplit : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ q ∈ p :: rs, n % q < k) =
        (Finset.range k).biUnion (fun r =>
          (Finset.Ioc x (2 * x)).filter
            (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q < k)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨hnI, hnQ, hnp, hnrs⟩
        refine ⟨n % p, hnp, hnI, ?_, hnrs⟩
        have hcr := (Nat.chineseRemainder hQ'p γ' (n % p)).property
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p]
        exact ⟨hnQ.trans hcr.1.symm, (Nat.mod_modEq n p).symm.trans hcr.2.symm⟩
      · rintro ⟨r, hrk, hnI, hnQp, hnrs⟩
        have hcr := (Nat.chineseRemainder hQ'p γ' r).property
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p] at hnQp
        refine ⟨hnI, hnQp.1.trans hcr.1, ?_, hnrs⟩
        have hnp_eq : n % p = r % p := hnQp.2.trans hcr.2
        rw [hnp_eq, Nat.mod_eq_of_lt (by omega : r < p)]
        exact hrk
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ) (fun r =>
        (Finset.Ioc x (2 * x)).filter
          (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q < k)) := by
      intro r1 hr1 r2 hr2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2.1
      have h2 := (Finset.mem_filter.mp hn2).2.1
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p] at h1 h2
      have hc1 := (Nat.chineseRemainder hQ'p γ' r1).property.2
      have hc2 := (Nat.chineseRemainder hQ'p γ' r2).property.2
      have heq : r1 % p = r2 % p := ((h1.2.trans hc1).symm.trans (h2.2.trans hc2))
      have hr1k : r1 < k := Finset.mem_range.mp hr1
      have hr2k : r2 < k := Finset.mem_range.mp hr2
      rw [Nat.mod_eq_of_lt (by omega : r1 < p), Nat.mod_eq_of_lt (by omega : r2 < p)] at heq
      exact hne heq
    rw [hsplit, Finset.card_biUnion hdisj, Nat.cast_sum]
    have hprod : ∏ q ∈ (p :: rs).toFinset, (k : ℝ) / (q : ℝ) =
        ((k : ℝ) / (p : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ) := by
      rw [List.toFinset_cons, Finset.prod_insert (by simpa using hp_not)]
    rw [hprod]
    have hmain : ((x : ℝ) / (Q' : ℝ)) * (((k : ℝ) / (p : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)) =
        ∑ _r ∈ Finset.range k, (((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      have hQ'0 : (Q' : ℝ) ≠ 0 := by positivity
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      field_simp
    rw [hmain, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range k,
            ((((Finset.Ioc x (2 * x)).filter
              (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q < k)).card : ℝ) -
             ((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ))|
        ≤ ∑ r ∈ Finset.range k,
            |(((Finset.Ioc x (2 * x)).filter
              (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q < k)).card : ℝ) -
             ((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range k, (k : ℝ) ^ rs.length := by
          apply Finset.sum_le_sum
          intro r _
          apply ih (Q' * p) (Nat.chineseRemainder hQ'p γ' r).val (Nat.mul_pos hQ' hp_prime.pos) hrs_nd
          intro q hqrs
          obtain ⟨hq_prime, hqk, hQ'q⟩ := hq q (List.mem_cons_of_mem p hqrs)
          refine ⟨hq_prime, hqk, hQ'q.mul_left ?_⟩
          have hne : p ≠ q := fun heq => hp_not (heq ▸ hqrs)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      _ = (k : ℝ) ^ (p :: rs).length := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, List.length_cons, pow_succ']

lemma crt_count_Ioc (x Q' γ' k d : ℕ) (hQ' : 0 < Q') (hk : 1 ≤ k)
    (hd : ∀ p ∈ d.primeFactors, p.Prime ∧ 2 * k < p ∧ Nat.Coprime Q' p) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ d.primeFactors, n % p < k)).card : ℝ) -
      ((x : ℝ) / (Q' : ℝ)) * multG k d| ≤ (k : ℝ) ^ d.primeFactors.card := by
  let qs := d.primeFactors.toList
  have hnd : qs.Nodup := Finset.nodup_toList _
  have hmem : ∀ p, p ∈ qs ↔ p ∈ d.primeFactors := fun p => Finset.mem_toList
  have hlen : qs.length = d.primeFactors.card := Finset.length_toList _
  have htoF : qs.toFinset = d.primeFactors := by
    ext p; simp [qs]
  have hfilt : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ d.primeFactors, n % p < k) =
      (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ qs, n % p < k) := by
    ext n; simp [hmem]
  rw [hfilt, ← hlen, show multG k d = ∏ p ∈ qs.toFinset, (k : ℝ) / (p : ℝ) by rw [htoF]; rfl]
  exact crt_count_Ioc_list x Q' γ' k hQ' hk qs hnd (fun p hp => hd p ((hmem p).mp hp))

/- ### Section 5: Final Assembly -/

lemma sieveSum_finset_sum {α : Type*} (s : Finset α) (sign : Bool) (β D : ℝ) (ps : List ℕ)
    (f : α → ℕ → ℝ) :
    sieveSum sign β D ps (fun d => ∑ a ∈ s, f a d) = ∑ a ∈ s, sieveSum sign β D ps (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact sieveSum_zero sign β D ps
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sieveSum_add, ih]

lemma pairwise_ge_nodup_gt {ps : List ℕ} (hge : ps.Pairwise (· ≥ ·)) (hnd : ps.Nodup) :
    ps.Pairwise (· > ·) := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p qs ih =>
    obtain ⟨hp_ge, hqs_ge⟩ := List.pairwise_cons.mp hge
    obtain ⟨hp_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ih hqs_ge hqs_nd⟩
    have hne : p ≠ q := fun heq => hp_not (heq ▸ hq)
    have h1 := hp_ge q hq
    omega

lemma prime_dvd_choose_imp_mod_lt {n k p : ℕ} (hkn : k < n) (hp : p.Prime) (hpk : 2 * k < p)
    (hpdvd : p ∣ n.choose k) : n % p < k := by
  have hdvd : p ∣ ∏ i ∈ Finset.range k, (n - i) := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hpdvd _
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  have hik : i < k := Finset.mem_range.mp hi
  have hmod : n % p = i % p := by
    have : n = (n - i) + i := by omega
    conv_lhs => rw [this]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpi, zero_add, Nat.mod_mod]
  rw [hmod, Nat.mod_eq_of_lt (by omega : i < p)]
  exact hik

lemma three_pow_ge_quad (k : ℕ) (hk : 12 ≤ k) : 800 * k ^ 2 + 20 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 800 * (m + 1) ^ 2 + 20 ≤ 3 * (800 * m ^ 2 + 20) := by nlinarith
    calc 800 * (m + 1) ^ 2 + 20 ≤ 3 * (800 * m ^ 2 + 20) := h1
      _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 1) := by ring

lemma log_pow_le_rpow (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ (6 * k) ≤ ((24 * k : ℝ) ^ (6 * k)) * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let c : ℝ := 24 * (k : ℝ)
  have hc_pos : 0 < c := by positivity
  let t : ℝ := x ^ (1 / c)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hx_pos _
  have hlogx_le : Real.log x ≤ c * t := by
    have hlogt : Real.log t = (1 / c) * Real.log x := Real.log_rpow hx_pos _
    have hle : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    have : Real.log x = c * Real.log t := by
      rw [hlogt]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hle hc_pos.le
  calc (Real.log x) ^ (6 * k) ≤ (c * t) ^ (6 * k) := pow_le_pow_left₀ hlogx_nn hlogx_le _
    _ = c ^ (6 * k) * t ^ (6 * k) := mul_pow c t (6 * k)
    _ = ((24 * k : ℝ) ^ (6 * k)) * x ^ (1 / 4 : ℝ) := by
      congr 1
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      congr 1
      dsimp only [c]
      push_cast
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp
      ring

end Erdos387GuyH2
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R2.H1 := by
  classical
  rw [OMA.R_Erdos387_erdos_387_variants_guy_R1_H3_R2.H1]
  refine Filter.eventually_atTop.mpr ⟨16, ?_⟩
  intro k hk16 γ hγ
  obtain ⟨g, hg2, hfact, hcover⟩ := hγ
  have hk : 12 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  let Q : ℕ := ∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1)
  have hQ_pos : 0 < Q := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  have hQ_primes : ∀ p ∈ Q.primeFactors, p ≤ 2 * k := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpdvd
    obtain ⟨hqle, hqp⟩ := Nat.mem_primesLE.mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
    omega
  have hQ_cop : ∀ q : ℕ, q.Prime → 2 * k < q → Nat.Coprime Q q := by
    intro q hq hqk
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hple, hp_prime⟩ := Nat.mem_primesLE.mp hp
    exact ((Nat.coprime_primes hp_prime hq).mpr (by omega)).pow_left _
  let w : ℕ := ⌈Real.exp ((1000 : ℝ) * k)⌉₊ + 2 * k + 1
  have hw_gt : 2 * k < w := by omega
  have hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ) := by
    have hexp_le : Real.exp ((1000 : ℝ) * k) ≤ (w : ℝ) := by
      have h1 : Real.exp ((1000 : ℝ) * k) ≤ (⌈Real.exp ((1000 : ℝ) * k)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp ((1000 : ℝ) * k)⌉₊ : ℝ) ≤ (w : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp ((1000 : ℝ) * k)⌉₊ ≤ w)
      linarith
    calc (1000 : ℝ) * k = Real.log (Real.exp ((1000 : ℝ) * k)) := (Real.log_exp _).symm
      _ ≤ Real.log (w : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  let smallPrimes : Finset ℕ := (Finset.Ioc (2 * k) w).filter Nat.Prime
  let Psmall : ℕ := ∏ p ∈ smallPrimes, p
  have hPsmall_pos : 0 < Psmall :=
    Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.pos)
  have hQP_cop : Nat.Coprime Q Psmall := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hI, hp_prime⟩ := Finset.mem_filter.mp hp
    exact hQ_cop p hp_prime (Finset.mem_Ioc.mp hI).1
  let Q' : ℕ := Q * Psmall
  have hQ'_pos : 0 < Q' := Nat.mul_pos hQ_pos hPsmall_pos
  let γ' : ℕ := (Nat.chineseRemainder hQP_cop γ k).val
  have hγ'_Q : γ' ≡ γ [MOD Q] := (Nat.chineseRemainder hQP_cop γ k).property.1
  have hγ'_P : γ' ≡ k [MOD Psmall] := (Nat.chineseRemainder hQP_cop γ k).property.2
  have hQ'_cop : ∀ q : ℕ, q.Prime → w < q → Nat.Coprime Q' q := by
    intro q hq hqw
    apply Nat.Coprime.mul_left
    · exact hQ_cop q hq (by omega)
    · apply Nat.Coprime.prod_left
      intro p hp
      obtain ⟨hI, hp_prime⟩ := Finset.mem_filter.mp hp
      have hple : p ≤ w := (Finset.mem_Ioc.mp hI).2
      exact (Nat.coprime_primes hp_prime hq).mpr (by omega)
  have hgi_le_fac : ∀ i < k, g i ≤ k.factorial := fun i hi =>
    Nat.le_of_dvd (Nat.factorial_pos k) (hfact ▸ Finset.dvd_prod_of_mem g (Finset.mem_range.mpr hi))
  let C_rem : ℝ := 8 * (Q' : ℝ) * (k : ℝ) ^ (k ^ 4) * ((24 * k : ℝ) ^ (6 * k))
  let C_rough : ℝ := 2 * (2 * (3 : ℝ) ^ k) ^ 6
  let C_main : ℝ := 64000 * (Psmall : ℝ) * (k : ℝ) * ((3 : ℝ) ^ k) * C_rough ^ (k - 1)
  let C_err : ℝ := 5760 * (Q' : ℝ) * (k : ℝ) * ((k : ℝ) ^ (3 ^ k)) * ((k : ℝ) ^ (k ^ 4)) * ((960 * k : ℝ) ^ (6 * k))
  let z_floor_need : ℝ := max ((w : ℝ) + 2) (max ((16 : ℝ) ^ 16) ((2 * (k.factorial : ℝ)) ^ 2 + 2))
  let x0 : ℕ := max (2 * k + 100)
    (max (⌈z_floor_need ^ ((3 : ℝ) ^ k)⌉₊ + 2)
      (max (⌈(C_rem + 1) ^ (8 : ℕ)⌉₊ + 2)
        (max (⌈Real.exp (C_main + 1)⌉₊ + 2)
          (max (⌈(C_err + 1) ^ (200 : ℕ)⌉₊ + 2) (10 ^ 10)))))
  refine ⟨Real.exp (-(90 * (k : ℝ) + 2 * (k : ℝ)^2)) / (4 * (Q' : ℝ)), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop x0, Filter.eventually_ge_atTop ⌈Real.exp 20⌉₊] with x hx hx'
  have hxexp : Real.exp 20 ≤ (x : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hx')
  let S := (Ioc x (2 * x)).filter (fun n =>
      n ≡ γ [MOD (∏ p ∈ (2 * k).primesLE, p ^ (Nat.log p k + 1))] ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ ≤ p)
  have h2kx : 2 * k < x := by
    have : 2 * k + 100 ≤ x0 := le_max_left _ _
    omega
  have hkx : k < x := by omega
  have hx10 : 10 ^ 10 ≤ x := by
    have : 10 ^ 10 ≤ x0 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    omega
  have hx_pos : (0 : ℝ) < x := by positivity
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  let β : ℝ := (400 : ℝ) * (k : ℝ) ^ 2
  let z : ℝ := (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hx_pos _
  have hz_ge_need : z_floor_need ≤ z := by
    have h1 : z_floor_need ^ ((3 : ℝ) ^ k) ≤ (x : ℝ) := by
      have hle : ⌈z_floor_need ^ ((3 : ℝ) ^ k)⌉₊ ≤ x := by
        have : ⌈z_floor_need ^ ((3 : ℝ) ^ k)⌉₊ + 2 ≤ x0 :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have hnn : 0 ≤ z_floor_need := le_trans (by positivity : (0 : ℝ) ≤ (w : ℝ) + 2) (le_max_left _ _)
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    calc z_floor_need = (z_floor_need ^ ((3 : ℝ) ^ k)) ^ ((3 : ℝ) ^ k)⁻¹ := by
          rw [← Real.rpow_mul hnn, mul_inv_cancel₀ h3k_pos.ne', Real.rpow_one]
      _ ≤ z := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 (by positivity)
  have hz_gt_w2 : (w : ℝ) + 2 ≤ z := le_trans (le_max_left _ _) hz_ge_need
  have hz_gt_w : (w : ℝ) < z := by linarith
  have hz16 : (16 : ℝ) ^ 16 ≤ z := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz_ge_need
  have hz_fac : (2 * (k.factorial : ℝ)) ^ 2 + 2 ≤ z :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz_ge_need
  have hz2k : 2 * (k : ℝ) < z := by
    have : 2 * (k : ℝ) < (w : ℝ) := by exact_mod_cast hw_gt
    linarith
  have hgi_le_z : ∀ i < k, 2 * (g i : ℝ) ≤ z ^ (1 / 2 : ℝ) := by
    intro i hi
    have h1 : 2 * (g i : ℝ) ≤ 2 * (k.factorial : ℝ) := by
      have := hgi_le_fac i hi; exact_mod_cast (by omega : 2 * g i ≤ 2 * k.factorial)
    have h2 : (2 * (k.factorial : ℝ)) ^ 2 ≤ z := by linarith
    have h3 : 2 * (k.factorial : ℝ) ≤ z ^ (1 / 2 : ℝ) := by
      calc 2 * (k.factorial : ℝ) = ((2 * (k.factorial : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = ((2 * (k.factorial : ℝ)) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ z ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    linarith
  have hlogz_eq : Real.log z = ((3 : ℝ) ^ k)⁻¹ * Real.log (x : ℝ) := Real.log_rpow hx_pos _
  let Pfin : Finset ℕ := (Finset.Ico (w + 1) ⌈z⌉₊).filter Nat.Prime
  let ps : List ℕ := Pfin.sort (· ≥ ·)
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ Pfin := fun p => Finset.mem_sort (· ≥ ·)
  have hps_nd : ps.Nodup := Pfin.sort_nodup (· ≥ ·)
  have hps_desc : ps.Pairwise (· > ·) :=
    Erdos387GuyH2.pairwise_ge_nodup_gt (Finset.pairwise_sort Pfin (· ≥ ·)) hps_nd
  have hps_props : ∀ p ∈ ps, p.Prime ∧ w < p ∧ (p : ℝ) < z := by
    intro p hp
    obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp ((hps_mem p).mp hp)
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hI
    exact ⟨hpr, by omega, Nat.lt_ceil.mp hhi⟩
  have hps_prime : ∀ p ∈ ps, p.Prime := fun p hp => (hps_props p hp).1
  have hps_le_z : ∀ p ∈ ps, (p : ℝ) ≤ z := fun p hp => (hps_props p hp).2.2.le
  let V : ℝ := Erdos387GuyH2.prodV k ps
  have hV_pos : 0 < V := Erdos387GuyH2.prodV_pos k ps (fun p hp => by have := (hps_props p hp).2.1; omega)
  -- Step A: Lower bound on S.card ≥ (x / (4 * Q')) * V, and V ≥ 1 / (2 * (log x)^(6 * k))
  let D_S : ℝ := Real.sqrt (x : ℝ)
  have hDS_pos : 0 < D_S := Real.sqrt_pos.mpr hx_pos
  have hDS1 : 1 ≤ D_S := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx1
  have hz_le_DS : z ≤ D_S := by
    rw [show D_S = (x : ℝ) ^ (1 / 2 : ℝ) by dsimp only [D_S]; rw [Real.sqrt_eq_rpow]]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have h3k : (2 : ℝ) ≤ (3 : ℝ) ^ k := by
      exact_mod_cast (show 2 ≤ 3 ^ k from le_trans (by norm_num : 2 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by norm_num) hk1))
    rw [one_div]; exact inv_anti₀ (by norm_num) h3k
  have hsDS_eq : Real.log D_S / Real.log z = (3 : ℝ) ^ k / 2 := by
    have hlogDS : Real.log D_S = (1 / 2 : ℝ) * Real.log (x : ℝ) := by
      rw [show D_S = (x : ℝ) ^ (1 / 2 : ℝ) by dsimp only [D_S]; rw [Real.sqrt_eq_rpow], Real.log_rpow hx_pos _]
    rw [hlogDS, hlogz_eq]
    have h3k0 : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hlogx_pos.ne']
  have hsDS_ge : β + 10 ≤ Real.log D_S / Real.log z := by
    rw [hsDS_eq]
    have hqr : (800 : ℝ) * (k : ℝ) ^ 2 + 20 ≤ (3 : ℝ) ^ k := by exact_mod_cast Erdos387GuyH2.three_pow_ge_quad k hk
    dsimp only [β]; linarith
  have hV_lb : 1 / (2 * (Real.log (x : ℝ)) ^ (6 * k)) ≤ V := by
    have hrat := Erdos387GuyH2.prodV_ratio_le_real k w hk1 hw_gt hlogw ps [] hps_nd
      (w : ℝ) z le_rfl hz_gt_w.le
      (fun p hp => ⟨(hps_props p hp).1, by exact_mod_cast (hps_props p hp).2.1, hps_le_z p hp⟩)
      (fun _ h => by cases h)
    simp only [List.append_nil, Erdos387GuyH2.prodV_nil] at hrat
    have hlogw_ge1 : (1 : ℝ) ≤ Real.log (w : ℝ) := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hlogz_le_logx : Real.log z ≤ Real.log (x : ℝ) := by
      rw [hlogz_eq]
      have hinv_le : ((3 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow k 3 (by norm_num))
      nlinarith
    have hfrac_le : Real.log z / Real.log (w : ℝ) ≤ Real.log (x : ℝ) :=
      (div_le_div_of_nonneg_left (by rw [hlogz_eq]; positivity) zero_lt_one hlogw_ge1).trans
        (by rw [div_one]; exact hlogz_le_logx)
    have hpow_le : (Real.log z / Real.log (w : ℝ)) ^ (6 * k) ≤ (Real.log (x : ℝ)) ^ (6 * k) :=
      pow_le_pow_left₀ (by rw [hlogz_eq]; positivity) hfrac_le _
    have h1 : (1 : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ (6 * k) * V := by
      have h2 : (102 / 100 : ℝ) * (Real.log z / Real.log (w : ℝ)) ^ (6 * k) ≤
          2 * (Real.log (x : ℝ)) ^ (6 * k) := by
        have : 0 ≤ (Real.log (x : ℝ)) ^ (6 * k) := by positivity
        nlinarith
      exact hrat.trans (mul_le_mul_of_nonneg_right h2 hV_pos.le)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hS_lb : ((x : ℝ) / (4 * (Q' : ℝ))) * V ≤ (S.card : ℝ) := by
    have hmain_err := (Erdos387GuyH2.sieve_main_bound k w hk hw_gt hlogw ps.length ps le_rfl hps_desc
      (fun p hp => ⟨(hps_props p hp).1, (hps_props p hp).2.1⟩) z D_S hDS_pos hz_gt_w hps_le_z).2 (by linarith)
    have hphi_le_half : Erdos387GuyH2.phiSieve β (Real.log D_S / Real.log z) ≤ 1 / 2 := by
      dsimp only [Erdos387GuyH2.phiSieve]
      have hexp_le : Real.exp ((β + 2 - Real.log D_S / Real.log z) / 2) ≤ Real.exp (-1 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      exact hexp_le.trans he1
    have hVneg_ge : (1 / 2 : ℝ) * V ≤ Erdos387GuyH2.sieveSum false β D_S ps (Erdos387GuyH2.multG k) := by
      have : V * Erdos387GuyH2.phiSieve β (Real.log D_S / Real.log z) ≤ (1 / 2 : ℝ) * V := by nlinarith
      linarith
    let A' : Finset ℕ := (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'])
    let S' : Finset ℕ := A'.filter (fun n => ∀ p ∈ ps, ¬ (n % p < k))
    have hS'_sub : S' ⊆ S := by
      intro n hn
      obtain ⟨hnA', hnps⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, hnQ'⟩ := Finset.mem_filter.mp hnA'
      refine Finset.mem_filter.mpr ⟨hnI, (hnQ'.of_dvd (dvd_mul_right Q Psmall)).trans hγ'_Q, ?_⟩
      intro p hp hpdvd
      have hkn : k < n := lt_trans hkx (Finset.mem_Ioc.mp hnI).1
      have hnQ : n ≡ γ [MOD Q] := (hnQ'.of_dvd (dvd_mul_right Q Psmall)).trans hγ'_Q
      by_contra hlt
      push Not at hlt
      by_cases hp2k : p ≤ 2 * k
      · exact (hcover n hkn hnQ).2 p hp hp2k hpdvd
      · have hmod_lt : n % p < k := Erdos387GuyH2.prime_dvd_choose_imp_mod_lt hkn hp (by omega) hpdvd
        by_cases hpw : p ≤ w
        · have hp_small : p ∈ smallPrimes :=
            Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpw⟩, hp⟩
          have hp_dvd_P : p ∣ Psmall := Finset.dvd_prod_of_mem _ hp_small
          have hp_dvd_Q' : p ∣ Q' := dvd_mul_of_dvd_right hp_dvd_P Q
          have hnp : n ≡ k [MOD p] := (hnQ'.of_dvd hp_dvd_Q').trans (hγ'_P.of_dvd hp_dvd_P)
          have hnp_eq : n % p = k := by
            change n % p = k % p at hnp
            rw [hnp, Nat.mod_eq_of_lt (by omega : k < p)]
          omega
        · have hp_mem : p ∈ ps := by
            rw [hps_mem]
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, Nat.lt_ceil.mpr hlt⟩, hp⟩
          exact hnps p hp_mem hmod_lt
    let ind : ℕ → ℕ → ℝ := fun n d => if ∀ q ∈ d.primeFactors, n % q < k then 1 else 0
    let f : ℕ → ℝ := fun d => ∑ n ∈ A', ind n d
    let R : ℕ → ℝ := fun d => f d - ((x : ℝ) / (Q' : ℝ)) * Erdos387GuyH2.multG k d
    have hS'_ge : Erdos387GuyH2.sieveSum false β D_S ps f ≤ (S'.card : ℝ) := by
      rw [show Erdos387GuyH2.sieveSum false β D_S ps f = ∑ n ∈ A', Erdos387GuyH2.sieveSum false β D_S ps (ind n) from
        Erdos387GuyH2.sieveSum_finset_sum A' false β D_S ps ind]
      calc ∑ n ∈ A', Erdos387GuyH2.sieveSum false β D_S ps (ind n)
          ≤ ∑ n ∈ A', (if ∀ p ∈ ps, ¬ (n % p < k) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun n _ => by
              have hind := (Erdos387GuyH2.sieveSum_indicator β ps (fun q => n % q < k) hps_prime hps_nd).2 D_S
              calc Erdos387GuyH2.sieveSum false β D_S ps (ind n)
                  = _ := by congr 1; funext d; dsimp only [ind]; split_ifs <;> rfl
                _ ≤ _ := hind
                _ = (if ∀ p ∈ ps, ¬ (n % p < k) then (1 : ℝ) else 0) := by split_ifs <;> rfl
        _ = (S'.card : ℝ) := by simp [S', Finset.sum_boole]
    have hdecomp : Erdos387GuyH2.sieveSum false β D_S ps f =
        ((x : ℝ) / (Q' : ℝ)) * Erdos387GuyH2.sieveSum false β D_S ps (Erdos387GuyH2.multG k) +
        Erdos387GuyH2.sieveSum false β D_S ps R := by
      have hf_eq : f = fun d => ((x : ℝ) / (Q' : ℝ)) * Erdos387GuyH2.multG k d + R d := by
        ext d; dsimp only [R]; ring
      rw [hf_eq, Erdos387GuyH2.sieveSum_add, Erdos387GuyH2.sieveSum_smul]
    have hR_bound : |Erdos387GuyH2.sieveSum false β D_S ps R| ≤ (k : ℝ) ^ (k ^ 4) * D_S * D_S ^ (1 / 4 : ℝ) := by
      have h1 := Erdos387GuyH2.abs_sieveSum_le false β D_S ps R
      rw [Erdos387GuyH2.sieveAbs_eq_sum_sieveSupp false β D_S ps _ hps_prime hps_nd] at h1
      have h2 : ∑ d ∈ Erdos387GuyH2.sieveSupp false β D_S ps, |R d| ≤
          ∑ d ∈ Erdos387GuyH2.sieveSupp false β D_S ps, (k : ℝ) ^ d.primeFactors.card := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨_, hd_pf⟩ := Erdos387GuyH2.mem_sieveSupp_props false β D_S ps hps_prime d hd
        have hf_eq : f d = (((Finset.Ioc x (2 * x)).filter
            (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ d.primeFactors, n % p < k)).card : ℝ) := by
          dsimp only [f, ind, A']; rw [Finset.sum_boole, Finset.filter_filter]
        dsimp only [R]; rw [hf_eq]
        exact Erdos387GuyH2.crt_count_Ioc x Q' γ' k d hQ'_pos hk1 fun p hp => by
          obtain ⟨hp_prime, hpw, _⟩ := hps_props p (hd_pf p hp)
          exact ⟨hp_prime, by omega, hQ'_cop p hp_prime hpw⟩
      rw [← Erdos387GuyH2.sieveAbs_eq_sum_sieveSupp false β D_S ps
          (fun d => (k : ℝ) ^ d.primeFactors.card) hps_prime hps_nd] at h2
      exact (h1.trans h2).trans
        (Erdos387GuyH2.sieveAbs_pow_omega_le k hk1 β D_S (by positivity) hDS1 ps hps_prime hps_desc
          (fun p hp => (hps_le_z p hp).trans hz_le_DS))
    have hrem_small : (k : ℝ) ^ (k ^ 4) * D_S * D_S ^ (1 / 4 : ℝ) ≤ ((x : ℝ) / (4 * (Q' : ℝ))) * V := by
      have hD_rpow : D_S * D_S ^ (1 / 4 : ℝ) = (x : ℝ) ^ (5 / 8 : ℝ) := by
        rw [show D_S = (x : ℝ) ^ (1 / 2 : ℝ) by dsimp only [D_S]; rw [Real.sqrt_eq_rpow],
          ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
        congr 1; norm_num
      rw [mul_assoc, hD_rpow]
      have hC_lt : C_rem < (x : ℝ) ^ (1 / 8 : ℝ) := by
        have hle : ⌈(C_rem + 1) ^ (8 : ℕ)⌉₊ ≤ x := by
          have : ⌈(C_rem + 1) ^ (8 : ℕ)⌉₊ + 2 ≤ x0 :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          omega
        have hpow : (C_rem + 1) ^ (8 : ℕ) ≤ (x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
        have h1 : C_rem + 1 ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
          calc C_rem + 1 = ((C_rem + 1) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
            _ = ((C_rem + 1) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
                rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            _ ≤ (x : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
        linarith
      have hlog_bd := Erdos387GuyH2.log_pow_le_rpow k hk1 (x : ℝ) hx1
      have hprod_lt : 8 * (Q' : ℝ) * (k : ℝ) ^ (k ^ 4) * (Real.log (x : ℝ)) ^ (6 * k) * (x : ℝ) ^ (5 / 8 : ℝ) < (x : ℝ) := by
        have h1 : 8 * (Q' : ℝ) * (k : ℝ) ^ (k ^ 4) * (Real.log (x : ℝ)) ^ (6 * k) * (x : ℝ) ^ (5 / 8 : ℝ) ≤
            C_rem * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) := by
          have hrew : C_rem * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) =
              (8 * (Q' : ℝ) * (k : ℝ) ^ (k ^ 4)) * (((24 * k : ℝ) ^ (6 * k)) * (x : ℝ) ^ (1 / 4 : ℝ)) *
                (x : ℝ) ^ (5 / 8 : ℝ) := by dsimp only [C_rem]; ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd (by positivity)) (by positivity)
        have h2 : C_rem * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) <
            (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hC_lt (by positivity)) (by positivity)
        have h3 : (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) = (x : ℝ) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
        linarith
      have hmid : (k : ℝ) ^ (k ^ 4) * (x : ℝ) ^ (5 / 8 : ℝ) ≤
          ((x : ℝ) / (4 * (Q' : ℝ))) * (1 / (2 * (Real.log (x : ℝ)) ^ (6 * k))) := by
        rw [show ((x : ℝ) / (4 * (Q' : ℝ))) * (1 / (2 * (Real.log (x : ℝ)) ^ (6 * k))) =
            (x : ℝ) / (8 * (Q' : ℝ) * (Real.log (x : ℝ)) ^ (6 * k)) by ring,
          le_div_iff₀ (by positivity)]
        linarith
      exact hmid.trans (mul_le_mul_of_nonneg_left hV_lb (by positivity))
    have hcard_le : (S'.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hS'_sub
    have hmain_lb : ((x : ℝ) / (2 * (Q' : ℝ))) * V ≤
        ((x : ℝ) / (Q' : ℝ)) * Erdos387GuyH2.sieveSum false β D_S ps (Erdos387GuyH2.multG k) := by
      have : ((x : ℝ) / (2 * (Q' : ℝ))) * V = ((x : ℝ) / (Q' : ℝ)) * ((1 / 2 : ℝ) * V) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hVneg_ge (by positivity)
    have hR_neg : -((k : ℝ) ^ (k ^ 4) * D_S * D_S ^ (1 / 4 : ℝ)) ≤ Erdos387GuyH2.sieveSum false β D_S ps R :=
      (abs_le.mp hR_bound).1
    have hhalf : ((x : ℝ) / (2 * (Q' : ℝ))) * V - ((x : ℝ) / (4 * (Q' : ℝ))) * V =
        ((x : ℝ) / (4 * (Q' : ℝ))) * V := by ring
    linarith
  have hzx : z ≤ (x : ℝ) := by
    exact Real.rpow_le_self_of_one_le hx1 (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have hsharp : Real.exp (-(90 * (k : ℝ) + 2 * (k : ℝ)^2)) / (Real.log x)^k ≤ V := by
    dsimp only [V]
    rw [Erdos387GuyH2.prodV_eq_finset_prod k ps hps_nd]
    apply sharp_product k x hxexp
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact ⟨hps_prime p hmem, lt_trans hw_gt (hps_props p hmem).2.1,
      Nat.cast_le.mp ((hps_le_z p hmem).trans hzx)⟩
  exact le_trans (by ring_nf; exact le_rfl) ((mul_le_mul_of_nonneg_left hsharp
    (by positivity : 0 ≤ (x : ℝ) / (4 * (Q' : ℝ)))).trans hS_lb)
