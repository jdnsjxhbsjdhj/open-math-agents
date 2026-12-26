import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1

-- Credit: @GusEllerm

/-
Proof of `Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H3`:
Rational linear combinations of bounded natural power series that are each transcendental
over `ℚ(z)` on `(-1, 1)` are algebraically independent over `ℚ[z]` when evaluated in separate
variables on the open unit polydisc.

Method:
1. Define absolute convergence on `(-1, 1)` (`IsConvOnUnit`) and evaluation (`evalUnit`) for
   formal power series over `ℝ`, closed under `C`, `X`, `+`, `*` (via Cauchy product), and
   `PowerSeries.map (algebraMap ℚ ℝ)` for bounded rational sequences.
2. Prove the elementary identity theorem: an absolutely convergent power series on `(-1, 1)`
   vanishing everywhere on `(-1, 1)` is the zero power series.
3. Induct on `Fintype.card ι`: peel off one coordinate via `Option ι'` and
   `MvPolynomial.sumAlgEquiv`. For any fixed `z'`, vanishing in the peeled variable `z₀` forces
   the specialized `PowerSeries ℝ` to vanish by the identity theorem; extracting its `k`-th
   coefficient yields a rational polynomial `Q k ∈ MvPolynomial (ι' ⊕ ι') ℚ` vanishing on the
   smaller polydisc, hence `Q k = 0` by induction. Thus each `MvPolynomial (Fin 2) ℚ` coefficient
   maps to `0` in `PowerSeries ℚ`, vanishes on `(-1, 1)`, and therefore vanishes identically by
   the 1-variable transcendence hypothesis.
-/

namespace Bugeaud32H3Proof

open scoped BigOperators

/-- A real formal power series is absolutely convergent everywhere on `(-1, 1)`. -/
private def IsConvOnUnit (p : PowerSeries ℝ) : Prop :=
  ∀ z : ℝ, |z| < 1 → Summable (fun k : ℕ => ‖PowerSeries.coeff k p * z ^ k‖)

/-- Evaluate a real formal power series at `z` via its infinite sum. -/
private noncomputable def evalUnit (p : PowerSeries ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, PowerSeries.coeff k p * z ^ k

private lemma isConvOnUnit_summable {p : PowerSeries ℝ} (hp : IsConvOnUnit p)
    {z : ℝ} (hz : |z| < 1) :
    Summable (fun k : ℕ => PowerSeries.coeff k p * z ^ k) :=
  (hp z hz).of_norm

private lemma isConvOnUnit_C (r : ℝ) : IsConvOnUnit (PowerSeries.C r) := by
  intro z _
  refine summable_of_ne_finset_zero (s := {0}) ?_
  intro k hk
  have hk0 : k ≠ 0 := by simpa using hk
  simp [PowerSeries.coeff_C, hk0]

private lemma evalUnit_C (r z : ℝ) : evalUnit (PowerSeries.C r) z = r := by
  unfold evalUnit
  rw [tsum_eq_single 0]
  · simp [PowerSeries.coeff_C]
  · intro k hk
    simp [PowerSeries.coeff_C, hk]

private lemma isConvOnUnit_X : IsConvOnUnit (PowerSeries.X : PowerSeries ℝ) := by
  intro z _
  refine summable_of_ne_finset_zero (s := {1}) ?_
  intro k hk
  have hk1 : k ≠ 1 := by simpa using hk
  simp [PowerSeries.coeff_X, hk1]

private lemma evalUnit_X (z : ℝ) : evalUnit (PowerSeries.X : PowerSeries ℝ) z = z := by
  unfold evalUnit
  rw [tsum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro k hk
    simp [PowerSeries.coeff_X, hk]

private lemma isConvOnUnit_add {p q : PowerSeries ℝ}
    (hp : IsConvOnUnit p) (hq : IsConvOnUnit q) :
    IsConvOnUnit (p + q) := by
  intro z hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ((hp z hz).add (hq z hz))
  rw [map_add, add_mul]
  exact norm_add_le _ _

private lemma evalUnit_add {p q : PowerSeries ℝ}
    (hp : IsConvOnUnit p) (hq : IsConvOnUnit q) {z : ℝ} (hz : |z| < 1) :
    evalUnit (p + q) z = evalUnit p z + evalUnit q z := by
  unfold evalUnit
  have hterm : (fun k : ℕ => PowerSeries.coeff k (p + q) * z ^ k) =
      fun k => PowerSeries.coeff k p * z ^ k + PowerSeries.coeff k q * z ^ k := by
    ext k
    rw [map_add, add_mul]
  rw [hterm, (isConvOnUnit_summable hp hz).tsum_add (isConvOnUnit_summable hq hz)]

private lemma coeff_mul_pow_eq_antidiagonal (p q : PowerSeries ℝ) (z : ℝ) (k : ℕ) :
    PowerSeries.coeff k (p * q) * z ^ k =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
        (PowerSeries.coeff ab.1 p * z ^ ab.1) * (PowerSeries.coeff ab.2 q * z ^ ab.2) := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [← hsum, pow_add]
  ring

private lemma isConvOnUnit_mul {p q : PowerSeries ℝ}
    (hp : IsConvOnUnit p) (hq : IsConvOnUnit q) :
    IsConvOnUnit (p * q) := by
  intro z hz
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm (hp z hz) (hq z hz)
  refine h.congr fun k => ?_
  rw [coeff_mul_pow_eq_antidiagonal]

private lemma evalUnit_mul {p q : PowerSeries ℝ}
    (hp : IsConvOnUnit p) (hq : IsConvOnUnit q) {z : ℝ} (hz : |z| < 1) :
    evalUnit (p * q) z = evalUnit p z * evalUnit q z := by
  unfold evalUnit
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hp z hz) (hq z hz)]
  refine tsum_congr fun k => ?_
  exact coeff_mul_pow_eq_antidiagonal p q z k

private lemma isConvOnUnit_of_bounded {p : PowerSeries ℝ} {M : ℝ}
    (hb : ∀ k : ℕ, |PowerSeries.coeff k p| ≤ M) :
    IsConvOnUnit p := by
  intro z hz
  have hgeom : Summable (fun k : ℕ => M * |z| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left M
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (hb k) (pow_nonneg (abs_nonneg z) k)

/-- Elementary identity theorem for power series absolutely convergent on `(-1, 1)`. -/
private lemma eq_zero_of_evalUnit_eq_zero {p : PowerSeries ℝ}
    (hp : IsConvOnUnit p) (h0 : ∀ z : ℝ, |z| < 1 → evalUnit p z = 0) :
    p = 0 := by
  ext k
  rw [map_zero]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_contra hk
    set ε : ℝ := |PowerSeries.coeff k p|
    have hε : 0 < ε := abs_pos.mpr hk
    have hhalf_lt : |(1 / 2 : ℝ)| < 1 := by norm_num
    have hhalf_summ : Summable (fun j : ℕ => ‖PowerSeries.coeff j p * (1 / 2 : ℝ) ^ j‖) :=
      hp (1 / 2) hhalf_lt
    set S : ℝ := ∑' j : ℕ, ‖PowerSeries.coeff j p * (1 / 2 : ℝ) ^ j‖
    have hS : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
    set B : ℝ := S * (2 : ℝ) ^ (k + 1)
    have hB : 0 ≤ B := mul_nonneg hS (by positivity)
    set z : ℝ := min (1 / 2) (ε / (2 * (B + 1)))
    have hz_pos : 0 < z := lt_min (by norm_num) (div_pos hε (by positivity))
    have hz_le_half : z ≤ 1 / 2 := min_le_left _ _
    have hz_le_bound : z ≤ ε / (2 * (B + 1)) := min_le_right _ _
    have hz_abs : |z| < 1 := by
      rw [abs_of_pos hz_pos]
      linarith
    have hs : Summable (fun j : ℕ => PowerSeries.coeff j p * z ^ j) :=
      isConvOnUnit_summable hp hz_abs
    have hsplit := hs.sum_add_tsum_nat_add (k + 1)
    have hsum_range : ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j p * z ^ j =
        PowerSeries.coeff k p * z ^ k := by
      rw [Finset.sum_range_succ]
      have hprev : ∑ j ∈ Finset.range k, PowerSeries.coeff j p * z ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [ih j (Finset.mem_range.mp hj), zero_mul]
      rw [hprev, zero_add]
    have heval0 : evalUnit p z = 0 := h0 z hz_abs
    have htail_eq : PowerSeries.coeff k p * z ^ k =
        - ∑' m : ℕ, PowerSeries.coeff (m + (k + 1)) p * z ^ (m + (k + 1)) := by
      unfold evalUnit at heval0
      rw [← hsplit, hsum_range] at heval0
      linarith
    have htail_summ_norm :
        Summable (fun m : ℕ => ‖PowerSeries.coeff (m + (k + 1)) p * z ^ (m + (k + 1))‖) :=
      (hp z hz_abs).comp_injective (add_left_injective (k + 1))
    have htail_half_summ :
        Summable (fun m : ℕ =>
          ‖PowerSeries.coeff (m + (k + 1)) p * (1 / 2 : ℝ) ^ (m + (k + 1))‖ *
            ((2 : ℝ) ^ (k + 1) * z ^ (k + 1))) :=
      (hhalf_summ.comp_injective (add_left_injective (k + 1))).mul_right _
    have hterm_le : ∀ m : ℕ,
        ‖PowerSeries.coeff (m + (k + 1)) p * z ^ (m + (k + 1))‖ ≤
          ‖PowerSeries.coeff (m + (k + 1)) p * (1 / 2 : ℝ) ^ (m + (k + 1))‖ *
            ((2 : ℝ) ^ (k + 1) * z ^ (k + 1)) := by
      intro m
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos,
        abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
      have hpow_m : z ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ hz_pos.le hz_le_half m
      have hcancel : (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        |PowerSeries.coeff (m + (k + 1)) p| * z ^ (m + (k + 1))
            = |PowerSeries.coeff (m + (k + 1)) p| * z ^ m * z ^ (k + 1) := by
              rw [pow_add]; ring
        _ ≤ |PowerSeries.coeff (m + (k + 1)) p| * (1 / 2 : ℝ) ^ m * z ^ (k + 1) := by
              gcongr
        _ = |PowerSeries.coeff (m + (k + 1)) p| * (1 / 2 : ℝ) ^ (m + (k + 1)) *
              ((2 : ℝ) ^ (k + 1) * z ^ (k + 1)) := by
              rw [pow_add (1 / 2 : ℝ) m (k + 1)]
              calc
                |PowerSeries.coeff (m + (k + 1)) p| * (1 / 2 : ℝ) ^ m * z ^ (k + 1)
                    = |PowerSeries.coeff (m + (k + 1)) p| * (1 / 2 : ℝ) ^ m *
                        ((1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1)) * z ^ (k + 1) := by
                      rw [hcancel, mul_one]
                _ = |PowerSeries.coeff (m + (k + 1)) p| *
                      ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (k + 1)) *
                      ((2 : ℝ) ^ (k + 1) * z ^ (k + 1)) := by ring
    have htsum_le1 :
        ∑' m : ℕ, ‖PowerSeries.coeff (m + (k + 1)) p * z ^ (m + (k + 1))‖ ≤
          (∑' m : ℕ, ‖PowerSeries.coeff (m + (k + 1)) p * (1 / 2 : ℝ) ^ (m + (k + 1))‖) *
            ((2 : ℝ) ^ (k + 1) * z ^ (k + 1)) := by
      rw [← tsum_mul_right]
      exact htail_summ_norm.tsum_le_tsum hterm_le htail_half_summ
    have htsum_tail_le_S :
        ∑' m : ℕ, ‖PowerSeries.coeff (m + (k + 1)) p * (1 / 2 : ℝ) ^ (m + (k + 1))‖ ≤ S := by
      have hsp := hhalf_summ.sum_add_tsum_nat_add (k + 1)
      have hfin_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1),
          ‖PowerSeries.coeff j p * (1 / 2 : ℝ) ^ j‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hbound : ε * z ^ k ≤ B * z ^ (k + 1) := by
      have h1 : ε * z ^ k = ‖PowerSeries.coeff k p * z ^ k‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hz_pos]
      rw [h1, htail_eq, norm_neg]
      have h2 := norm_tsum_le_tsum_norm htail_summ_norm
      have h3 : (∑' m : ℕ, ‖PowerSeries.coeff (m + (k + 1)) p * (1 / 2 : ℝ) ^ (m + (k + 1))‖) *
          ((2 : ℝ) ^ (k + 1) * z ^ (k + 1)) ≤ B * z ^ (k + 1) := by
        dsimp only [B]
        have hfac : 0 ≤ (2 : ℝ) ^ (k + 1) * z ^ (k + 1) := by positivity
        calc
          (∑' m : ℕ, ‖PowerSeries.coeff (m + (k + 1)) p * (1 / 2 : ℝ) ^ (m + (k + 1))‖) *
              ((2 : ℝ) ^ (k + 1) * z ^ (k + 1))
              ≤ S * ((2 : ℝ) ^ (k + 1) * z ^ (k + 1)) :=
                mul_le_mul_of_nonneg_right htsum_tail_le_S hfac
          _ = S * (2 : ℝ) ^ (k + 1) * z ^ (k + 1) := by ring
      exact h2.trans (htsum_le1.trans h3)
    have hzk_pos : 0 < z ^ k := pow_pos hz_pos k
    have hε_le : ε ≤ B * z := by
      have hpow : B * z ^ (k + 1) = (B * z) * z ^ k := by rw [pow_succ]; ring
      rw [hpow] at hbound
      exact le_of_mul_le_mul_right hbound hzk_pos
    have hBz_lt : B * z < ε := by
      have h1 : B * z ≤ B * (ε / (2 * (B + 1))) :=
        mul_le_mul_of_nonneg_left hz_le_bound hB
      have h2 : B * (ε / (2 * (B + 1))) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (B + 1))]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    linarith

/-- Evaluation of a 2-variable real polynomial into `PowerSeries ℝ` preserves `IsConvOnUnit`
and intertwines with `evalUnit`. -/
private lemma aeval_powerSeries_conv_and_eval {f : PowerSeries ℝ} (hf : IsConvOnUnit f)
    (P : MvPolynomial (Fin 2) ℝ) :
    IsConvOnUnit (MvPolynomial.aeval ![PowerSeries.X, f] P) ∧
      ∀ z : ℝ, |z| < 1 →
        evalUnit (MvPolynomial.aeval ![PowerSeries.X, f] P) z =
          MvPolynomial.aeval ![z, evalUnit f z] P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    refine ⟨?_, ?_⟩
    · simpa [MvPolynomial.aeval_C] using isConvOnUnit_C r
    · intro z _
      simpa [MvPolynomial.aeval_C] using evalUnit_C r z
  | add p q ihp ihq =>
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact isConvOnUnit_add ihp.1 ihq.1
    · intro z hz
      rw [map_add, map_add, evalUnit_add ihp.1 ihq.1 hz, ihp.2 z hz, ihq.2 z hz]
  | mul_X p j ihp =>
    have hj : IsConvOnUnit ((![PowerSeries.X, f] : Fin 2 → PowerSeries ℝ) j) ∧
        ∀ z : ℝ, |z| < 1 →
          evalUnit ((![PowerSeries.X, f] : Fin 2 → PowerSeries ℝ) j) z =
            (![z, evalUnit f z] : Fin 2 → ℝ) j := by
      fin_cases j
      · exact ⟨isConvOnUnit_X, fun z _ => evalUnit_X z⟩
      · exact ⟨hf, fun _ _ => rfl⟩
    refine ⟨?_, ?_⟩
    · rw [map_mul, MvPolynomial.aeval_X]
      exact isConvOnUnit_mul ihp.1 hj.1
    · intro z hz
      rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        evalUnit_mul ihp.1 hj.1 hz, ihp.2 z hz, hj.2 z hz]

private lemma map_aeval_rat_powerSeries (f : PowerSeries ℚ) (T : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.map (algebraMap ℚ ℝ) (MvPolynomial.aeval ![PowerSeries.X, f] T) =
      MvPolynomial.aeval ![PowerSeries.X, PowerSeries.map (algebraMap ℚ ℝ) f]
        (MvPolynomial.map (algebraMap ℚ ℝ) T) := by
  induction T using MvPolynomial.induction_on with
  | C q =>
    simp [MvPolynomial.map_C]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | mul_X p j ihp =>
    fin_cases j <;> simp [map_mul, MvPolynomial.aeval_X, MvPolynomial.map_X, ihp]

private def optionSumEquiv (ι' : Type) :
    (Option ι') ⊕ (Option ι') ≃ (ι' ⊕ ι') ⊕ Fin 2 where
  toFun
    | Sum.inl (some i) => Sum.inl (Sum.inl i)
    | Sum.inr (some i) => Sum.inl (Sum.inr i)
    | Sum.inl none => Sum.inr 0
    | Sum.inr none => Sum.inr 1
  invFun
    | Sum.inl (Sum.inl i) => Sum.inl (some i)
    | Sum.inl (Sum.inr i) => Sum.inr (some i)
    | Sum.inr 0 => Sum.inl none
    | Sum.inr 1 => Sum.inr none
  left_inv x := by
    rcases x with (none | i) | (none | i) <;> rfl
  right_inv x := by
    rcases x with (i | i) | j
    · rfl
    · rfl
    · fin_cases j <;> rfl

private lemma eval₂_sumAlgEquiv_rename {ι' : Type}
    (val' : ι' ⊕ ι' → ℝ) (val0 : Fin 2 → ℝ)
    (R : MvPolynomial ((Option ι') ⊕ (Option ι')) ℚ) :
    MvPolynomial.eval₂ (MvPolynomial.aeval val0).toRingHom val'
        (MvPolynomial.sumAlgEquiv ℚ (ι' ⊕ ι') (Fin 2)
          (MvPolynomial.rename (optionSumEquiv ι') R)) =
      MvPolynomial.aeval (Sum.elim val' val0 ∘ optionSumEquiv ι') R := by
  induction R using MvPolynomial.induction_on with
  | C q =>
    simp
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p v ihp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.eval₂_mul, ihp]
    congr 1
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    cases hv : optionSumEquiv ι' v with
    | inl u =>
      simp [MvPolynomial.sumAlgEquiv_X_inl, hv]
    | inr j =>
      simp [MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.aeval_X, hv]

/-- Core separated-variable algebraic independence theorem for convergent rational power series. -/
private theorem sep_vars_powerSeries :
    ∀ (N : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = N →
      ∀ (F : ι → PowerSeries ℚ),
        (∀ i, IsConvOnUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i))) →
        (∀ i, ∀ P : MvPolynomial (Fin 2) ℚ,
          (∀ z : ℝ, |z| < 1 →
            MvPolynomial.aeval ![z, evalUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i)) z] P = 0) →
          P = 0) →
        ∀ R : MvPolynomial (ι ⊕ ι) ℚ,
          (∀ z : ι → ℝ, (∀ i, |z i| < 1) →
            MvPolynomial.aeval
              (Sum.elim z (fun i => evalUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i)) (z i))) R = 0) →
          R = 0 := by
  intro N
  classical
  induction N with
  | zero =>
    intro ι _ hcard F _ _ R hR
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have : IsEmpty (ι ⊕ ι) := instIsEmptySum
    have hReq : R = MvPolynomial.C (MvPolynomial.constantCoeff R) := by
      ext d
      have hd : d = 0 := Subsingleton.elim d 0
      subst hd
      simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
    have hval := hR isEmptyElim (fun i => isEmptyElim i)
    rw [hReq, MvPolynomial.aeval_C] at hval
    have hc : MvPolynomial.constantCoeff R = 0 :=
      (algebraMap ℚ ℝ).injective (by simpa using hval)
    rw [hReq, hc, map_zero]
  | succ N ih =>
    intro ι _ hcard F hFconv hFtrans R hR
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    let ι' : Type := {i : ι // i ≠ i₀}
    let : Fintype ι' := Subtype.fintype (fun i : ι => i ≠ i₀)
    have hcard' : Fintype.card ι' = N := by
      have h1 := Fintype.card_subtype_compl (fun i : ι => i = i₀)
      simp only [Fintype.card_unique] at h1
      change Fintype.card {i : ι // ¬ i = i₀} = N
      omega
    let eι : Option ι' ≃ ι :=
      { toFun := fun o => o.elim i₀ Subtype.val
        invFun := fun i => if h : i = i₀ then none else some ⟨i, h⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some x => simp [x.2]
        right_inv := fun i => by
          by_cases h : i = i₀ <;> simp [h] }
    let eSum : (Option ι') ⊕ (Option ι') ≃ ι ⊕ ι := Equiv.sumCongr eι eι
    let R' : MvPolynomial ((Option ι') ⊕ (Option ι')) ℚ := MvPolynomial.rename eSum.symm R
    suffices hR' : R' = 0 by
      have h1 : MvPolynomial.rename eSum R' = R := by
        simp [R', MvPolynomial.rename_rename]
      rw [← h1, hR', map_zero]
    let F' : ι' → PowerSeries ℚ := fun i => F i.1
    let f₀ : PowerSeries ℚ := F i₀
    let f₀ℝ : PowerSeries ℝ := PowerSeries.map (algebraMap ℚ ℝ) f₀
    have hf₀conv : IsConvOnUnit f₀ℝ := hFconv i₀
    let S : MvPolynomial (ι' ⊕ ι') (MvPolynomial (Fin 2) ℚ) :=
      MvPolynomial.sumAlgEquiv ℚ (ι' ⊕ ι') (Fin 2)
        (MvPolynomial.rename (optionSumEquiv ι') R')
    let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] PowerSeries ℚ :=
      MvPolynomial.aeval ![PowerSeries.X, f₀]
    let φℝ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] PowerSeries ℝ :=
      MvPolynomial.aeval ![PowerSeries.X, f₀ℝ]
    -- For each k : ℕ, build Q k ∈ MvPolynomial (ι' ⊕ ι') ℚ by taking the k-th coeff of φ (S.coeff m)
    let Q : ℕ → MvPolynomial (ι' ⊕ ι') ℚ := fun k =>
      ∑ m ∈ S.support, MvPolynomial.monomial m (PowerSeries.coeff k (φ (S.coeff m)))
    -- Step 1: Show Q k vanishes on the smaller polydisc for every k : ℕ
    have hQk_zero : ∀ k : ℕ, Q k = 0 := by
      intro k
      refine ih ι' hcard' F' (fun i => hFconv i.1) (fun i => hFtrans i.1) (Q k) ?_
      intro z' hz'
      let val' : ι' ⊕ ι' → ℝ :=
        Sum.elim z' (fun i => evalUnit (PowerSeries.map (algebraMap ℚ ℝ) (F' i)) (z' i))
      -- Build the 2-variable real polynomial Pz' obtained by substituting val' into S
      let Pz' : MvPolynomial (Fin 2) ℝ :=
        ∑ m ∈ S.support,
          MvPolynomial.C (∏ v ∈ m.support, val' v ^ m v) *
            MvPolynomial.map (algebraMap ℚ ℝ) (S.coeff m)
      have hPz'_eval : ∀ z₀ : ℝ, |z₀| < 1 →
          evalUnit (φℝ Pz') z₀ = 0 := by
        intro z₀ hz₀
        rw [(aeval_powerSeries_conv_and_eval hf₀conv Pz').2 z₀ hz₀]
        let val0 : Fin 2 → ℝ := ![z₀, evalUnit f₀ℝ z₀]
        have hPz'_aeval : MvPolynomial.aeval val0 Pz' =
            MvPolynomial.eval₂ (MvPolynomial.aeval val0).toRingHom val' S := by
          rw [MvPolynomial.eval₂_eq']
          simp only [Pz', map_sum, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
            RingHom.id_apply]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_comm]
          congr 1
          · exact MvPolynomial.aeval_map_algebraMap ℝ val0 (S.coeff m)
          · exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
              simp [Finsupp.notMem_support_iff.mp hi]
        rw [hPz'_aeval, eval₂_sumAlgEquiv_rename]
        -- Relate R' evaluation back to R evaluation at z : ι → ℝ
        let z : ι → ℝ := fun i => (eι.symm i).elim z₀ z'
        have hz : ∀ i : ι, |z i| < 1 := by
          intro i
          dsimp only [z]
          cases h : eι.symm i with
          | none => exact hz₀
          | some j => exact hz' j
        have hcomp : Sum.elim val' val0 ∘ optionSumEquiv ι' =
            (Sum.elim z (fun i => evalUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i)) (z i))) ∘ eSum := by
          ext x
          rcases x with (none | j) | (none | j)
          · simp [optionSumEquiv, val0, eSum, z, eι]
          · simp [optionSumEquiv, val', eSum, z, eι, j.2]
          · simp [optionSumEquiv, val0, eSum, z, eι, f₀ℝ, f₀]
          · simp [optionSumEquiv, val', eSum, z, eι, j.2, F']
        rw [hcomp]
        have hren : MvPolynomial.aeval
            (Sum.elim z (fun i => evalUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i)) (z i)) ∘ eSum) R' =
            MvPolynomial.aeval
              (Sum.elim z (fun i => evalUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i)) (z i))) R := by
          simp only [R', MvPolynomial.aeval_rename]
          congr 1
          ext x
          simp
        rw [hren]
        exact hR z hz
      have hφPz'_zero : φℝ Pz' = 0 :=
        eq_zero_of_evalUnit_eq_zero (aeval_powerSeries_conv_and_eval hf₀conv Pz').1 hPz'_eval
      have hcoeff0 : PowerSeries.coeff k (φℝ Pz') = 0 := by
        rw [hφPz'_zero, map_zero]
      -- Compute coeff k (φℝ Pz') and show it equals aeval val' (Q k)
      have hcoeff_eq : PowerSeries.coeff k (φℝ Pz') = MvPolynomial.aeval val' (Q k) := by
        simp only [Pz', Q, map_sum, map_mul, MvPolynomial.aeval_monomial]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hC : φℝ (MvPolynomial.C (∏ v ∈ m.support, val' v ^ m v)) =
            PowerSeries.C (∏ v ∈ m.support, val' v ^ m v) := by
          simp [φℝ]
        rw [hC, PowerSeries.coeff_C_mul]
        have hmap : φℝ (MvPolynomial.map (algebraMap ℚ ℝ) (S.coeff m)) =
            PowerSeries.map (algebraMap ℚ ℝ) (φ (S.coeff m)) :=
          (map_aeval_rat_powerSeries f₀ (S.coeff m)).symm
        rw [hmap, PowerSeries.coeff_map, mul_comm]
        rfl
      rw [← hcoeff_eq, hcoeff0]
    -- Step 2: Every S.coeff m maps to 0 under φ, hence vanishes on (-1, 1), hence S.coeff m = 0
    have hS_zero : S = 0 := by
      apply MvPolynomial.ext
      intro m
      rw [MvPolynomial.coeff_zero]
      by_cases hm : m ∈ S.support
      · have hφm_zero : φ (S.coeff m) = 0 := by
          ext k
          rw [map_zero]
          have hQk := congrArg (MvPolynomial.coeff m) (hQk_zero k)
          rw [MvPolynomial.coeff_zero] at hQk
          have hcoeffQ : MvPolynomial.coeff m (Q k) = PowerSeries.coeff k (φ (S.coeff m)) := by
            simp only [Q, MvPolynomial.coeff_sum]
            rw [Finset.sum_eq_single m]
            · simp [MvPolynomial.coeff_monomial]
            · intro b _ hbm
              simp [MvPolynomial.coeff_monomial, hbm]
            · intro hnot
              exact absurd hm hnot
          rw [hcoeffQ] at hQk
          exact hQk
        refine hFtrans i₀ (S.coeff m) ?_
        intro z₀ hz₀
        have h1 := (aeval_powerSeries_conv_and_eval hf₀conv
          (MvPolynomial.map (algebraMap ℚ ℝ) (S.coeff m))).2 z₀ hz₀
        have hmap0 : MvPolynomial.aeval ![z₀, evalUnit f₀ℝ z₀]
            (MvPolynomial.map (algebraMap ℚ ℝ) (S.coeff m)) =
            MvPolynomial.aeval ![z₀, evalUnit f₀ℝ z₀] (S.coeff m) :=
          MvPolynomial.aeval_map_algebraMap ℝ _ _
        change MvPolynomial.aeval ![z₀, evalUnit f₀ℝ z₀] (S.coeff m) = 0
        rw [← hmap0, ← h1]
        have h2 : MvPolynomial.aeval ![PowerSeries.X, f₀ℝ]
            (MvPolynomial.map (algebraMap ℚ ℝ) (S.coeff m)) = 0 := by
          rw [← map_aeval_rat_powerSeries f₀ (S.coeff m), hφm_zero, map_zero]
        rw [h2]
        unfold evalUnit
        simp
      · exact MvPolynomial.notMem_support_iff.mp hm
    -- Step 3: Pull S = 0 back through sumAlgEquiv and rename
    have hren_zero : MvPolynomial.rename (optionSumEquiv ι') R' = 0 :=
      (MvPolynomial.sumAlgEquiv ℚ (ι' ⊕ ι') (Fin 2)).injective (by simpa [S] using hS_zero)
    exact (MvPolynomial.rename_injective _ (optionSumEquiv ι').injective)
      (by simpa using hren_zero)

/-- Rewrite the statement's rational linear combination of bounded natural power series
as `evalUnit` of a rational power series with bounded coefficients. -/
private lemma lincomb_eq_evalUnit (m B : ℕ) (c : Fin m → ℕ → ℕ) (w : Fin m → ℚ)
    (hc : ∀ t l, c t l ≤ B) :
    let F : PowerSeries ℚ := PowerSeries.mk (fun l => ∑ t : Fin m, w t * (c t l : ℚ))
    IsConvOnUnit (PowerSeries.map (algebraMap ℚ ℝ) F) ∧
      ∀ z : ℝ, |z| < 1 →
        (∑ t : Fin m, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * z ^ l) =
          evalUnit (PowerSeries.map (algebraMap ℚ ℝ) F) z := by
  intro F
  refine ⟨?_, ?_⟩
  · refine isConvOnUnit_of_bounded
      (M := ∑ t : Fin m, |(w t : ℝ)| * (B : ℝ))
      (fun k => ?_)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    simp only [eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun t _ => ?_
    have hck : |(c t k : ℝ)| = (c t k : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, hck]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hc t k)) (abs_nonneg _)
  · intro z hz
    have hsumm : ∀ t : Fin m, Summable (fun l : ℕ => (w t : ℝ) * ((c t l : ℝ) * z ^ l)) := by
      intro t
      have hct : Summable (fun l : ℕ => (c t l : ℝ) * z ^ l) := by
        refine Summable.of_norm ?_
        have hgeom : Summable (fun l : ℕ => (B : ℝ) * |z| ^ l) :=
          (summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left (B : ℝ)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) hgeom
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc t l)) (pow_nonneg (abs_nonneg z) l)
      exact hct.mul_left (w t : ℝ)
    calc
      ∑ t : Fin m, (w t : ℝ) * ∑' l : ℕ, (c t l : ℝ) * z ^ l
          = ∑ t : Fin m, ∑' l : ℕ, (w t : ℝ) * ((c t l : ℝ) * z ^ l) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [tsum_mul_left]
      _ = ∑' l : ℕ, ∑ t : Fin m, (w t : ℝ) * ((c t l : ℝ) * z ^ l) :=
            (Summable.tsum_finsetSum (fun t _ => hsumm t)).symm
      _ = evalUnit (PowerSeries.map (algebraMap ℚ ℝ) F) z := by
            unfold evalUnit
            refine tsum_congr fun l => ?_
            rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
            simp only [eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
              Finset.sum_mul, mul_assoc]

end Bugeaud32H3Proof

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1.H3 := by
  intro ι _ n B' c w hc htrans R hR
  let F : ι → PowerSeries ℚ :=
    fun i => PowerSeries.mk (fun l => ∑ t : Fin (n i), w i t * (c i t l : ℚ))
  have hbridge : ∀ i : ι,
      Bugeaud32H3Proof.IsConvOnUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i)) ∧
        ∀ z : ℝ, |z| < 1 →
          (∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * z ^ l) =
            Bugeaud32H3Proof.evalUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i)) z :=
    fun i => Bugeaud32H3Proof.lincomb_eq_evalUnit (n i) (B' i) (c i) (w i) (hc i)
  refine Bugeaud32H3Proof.sep_vars_powerSeries (Fintype.card ι) ι rfl F
    (fun i => (hbridge i).1) ?_ R ?_
  · intro i P hP
    refine htrans i P fun z hz => ?_
    rw [(hbridge i).2 z hz]
    exact hP z hz
  · intro z hz
    have hfun : Sum.elim z
        (fun i => Bugeaud32H3Proof.evalUnit (PowerSeries.map (algebraMap ℚ ℝ) (F i)) (z i)) =
        Sum.elim z (fun i => ∑ t : Fin (n i), (w i t : ℝ) * ∑' l : ℕ, (c i t l : ℝ) * (z i) ^ l) := by
      ext x
      cases x with
      | inl i => rfl
      | inr i => exact ((hbridge i).2 (z i) (hz i)).symm
    rw [hfun]
    exact hR z hz
