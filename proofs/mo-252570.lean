-- Credit: @GusEllerm
import OMAStatements.S_mo_252570
section
namespace OMA.Mo252570.Main
open scoped Real
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators PowerSeries
open OMA.S_mo_252570
noncomputable def F_fun (j : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (((n ^ 3).descFactorial j : ℕ) : ℂ) * q ^ (n ^ 3 - j)
noncomputable def f_fun (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-(n : ℂ) ^ 3) ^ j * Complex.exp (-z * (n : ℂ) ^ 3)
noncomputable def I_int (j : ℕ) (k : ℤ) (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (-(x : ℂ) ^ 3) ^ j * Complex.exp (-z * (x : ℂ) ^ 3 - 2 * π * Complex.I * (k : ℂ) * (x : ℂ))
noncomputable def zT (T : ℝ) : ℂ :=
  ((T ^ 3 : ℝ)⁻¹ : ℂ) + Complex.I * ((T ^ 2 : ℝ)⁻¹ : ℂ)
private lemma coeff_iter_derivative (j k : ℕ) (g : ℂ⟦X⟧) :
    PowerSeries.coeff k ((PowerSeries.derivative ℂ)^[j] g) =
      (((k + j).descFactorial j : ℕ) : ℂ) * PowerSeries.coeff (k + j) g := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih (k + 1)]
    have h1 : k + 1 + j = k + (j + 1) := by omega
    rw [h1]
    have h2 : ((k + (j + 1)).descFactorial (j + 1) : ℂ) =
        ((k + 1 : ℕ) : ℂ) * ((k + (j + 1)).descFactorial j : ℂ) := by
      have hnat : (k + (j + 1)).descFactorial (j + 1) =
          (k + 1) * (k + (j + 1)).descFactorial j := by
        rw [Nat.descFactorial_succ]
        have : k + (j + 1) - j = k + 1 := by omega
        rw [this]
      exact_mod_cast hnat
    rw [h2]
    push_cast
    ring
private lemma summable_norm_pow_mul_poly (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => ‖(((k + j).descFactorial j : ℕ) : ℂ) * q ^ k‖) := by
  have hnorm : ∀ k : ℕ, ‖(((k + j).descFactorial j : ℕ) : ℂ) * q ^ k‖ ≤
      ((k + j : ℝ) ^ j) * ‖q‖ ^ k := by
    intro k
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    gcongr
    exact_mod_cast Nat.descFactorial_le_pow (k + j) j
  have hsum : Summable (fun k : ℕ => ((k + j : ℝ) ^ j) * ‖q‖ ^ k) := by
    have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ j) * ‖q‖ ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one j (by simpa using hq)
    have hshift : Summable (fun k : ℕ => ((k + j : ℝ) ^ j) * ‖q‖ ^ (k + j)) := by
      have h2 := h1.comp_injective (add_left_injective j)
      simpa [Function.comp_def, Nat.cast_add, add_comm] using h2
    by_cases hq0 : ‖q‖ = 0
    · refine summable_of_ne_finset_zero (s := {0}) ?_
      intro k hk
      simp only [Finset.mem_singleton] at hk
      simp [hq0, zero_pow hk]
    · have hpow_ne : ‖q‖ ^ j ≠ 0 := pow_ne_zero j hq0
      have := hshift.mul_right ((‖q‖ ^ j)⁻¹)
      refine this.congr fun k => ?_
      rw [pow_add]
      field_simp [hpow_ne]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hsum
private def convSubring (q : ℂ) : Subring ℂ⟦X⟧ where
  carrier := {g | Summable (fun k => ‖PowerSeries.coeff k g * q ^ k‖)}
  zero_mem' := by simp [summable_zero]
  one_mem' := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [PowerSeries.coeff_one, hk]
  neg_mem' {g} hg := by
    simpa [map_neg] using hg
  add_mem' {g h} hg hh := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hg.add hh)
    rw [map_add, add_mul]
    exact norm_add_le _ _
  mul_mem' {g h} hg hh := by
    let fg : ℕ → ℝ := fun k => ‖PowerSeries.coeff k g * q ^ k‖
    let fh : ℕ → ℝ := fun k => ‖PowerSeries.coeff k h * q ^ k‖
    have hanti : Summable (fun k : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, fg p.1 * fh p.2) := by
      refine summable_of_sum_le (c := (∑' a, fg a) * (∑' b, fh b)) (fun k =>
        Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun s => ?_
      let M : ℕ := s.sup id
      have hdisj : (s.biUnion fun k => Finset.HasAntidiagonal.antidiagonal k) ⊆
          Finset.range (M + 1) ×ˢ Finset.range (M + 1) := by
        intro p hp
        rw [Finset.mem_biUnion] at hp
        obtain ⟨k, hk, hpk⟩ := hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpk
        have hkM : k ≤ M := Finset.le_sup (f := id) hk
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      have hpw : Set.PairwiseDisjoint (s : Set ℕ) (fun k => Finset.HasAntidiagonal.antidiagonal k) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro p hpa hpb
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpa hpb
        exact hab (hpa.symm.trans hpb)
      calc ∑ k ∈ s, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, fg p.1 * fh p.2
          = ∑ p ∈ s.biUnion (fun k => Finset.HasAntidiagonal.antidiagonal k), fg p.1 * fh p.2 :=
            (Finset.sum_biUnion hpw).symm
        _ ≤ ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), fg p.1 * fh p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hdisj fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        _ = (∑ a ∈ Finset.range (M + 1), fg a) * (∑ b ∈ Finset.range (M + 1), fh b) := by
            rw [Finset.sum_product, ← Finset.sum_mul_sum]
        _ ≤ (∑' a, fg a) * (∑' b, fh b) :=
            mul_le_mul (hg.sum_le_tsum _ fun _ _ => norm_nonneg _)
              (hh.sum_le_tsum _ fun _ _ => norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (tsum_nonneg fun _ => norm_nonneg _)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hanti
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h * q ^ k‖
        ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            ‖PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h * q ^ k‖ :=
          norm_sum_le _ _
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, fg p.1 * fh p.2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          dsimp only [fg, fh]
          rw [← norm_mul]
          congr 1
          rw [← hp, pow_add]
          ring
private noncomputable def evalConv (q : ℂ) : convSubring q →+* ℂ where
  toFun g := ∑' k : ℕ, PowerSeries.coeff k g.1 * q ^ k
  map_zero' := by simp
  map_one' := by
    change ∑' k : ℕ, PowerSeries.coeff k (1 : ℂ⟦X⟧) * q ^ k = 1
    rw [tsum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro k hk; simp [PowerSeries.coeff_one, hk]
  map_add' g h := by
    change ∑' k : ℕ, PowerSeries.coeff k (g.1 + h.1) * q ^ k = _
    have hg : Summable (fun k => PowerSeries.coeff k g.1 * q ^ k) := g.2.of_norm
    have hh : Summable (fun k => PowerSeries.coeff k h.1 * q ^ k) := h.2.of_norm
    simp_rw [map_add, add_mul]
    exact hg.tsum_add hh
  map_mul' g h := by
    change ∑' k : ℕ, PowerSeries.coeff k (g.1 * h.1) * q ^ k =
      (∑' k : ℕ, PowerSeries.coeff k g.1 * q ^ k) * (∑' k : ℕ, PowerSeries.coeff k h.1 * q ^ k)
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm g.2 h.2
    rw [hprod]
    congr 1
    ext k
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
private lemma C_mem_convSubring (q : ℂ) (c : ℂ) : PowerSeries.C c ∈ convSubring q := by
  change Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.C c) * q ^ k‖)
  refine summable_of_ne_finset_zero (s := {0}) ?_
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [PowerSeries.coeff_C, hk]
private lemma X_mem_convSubring (q : ℂ) : (PowerSeries.X : ℂ⟦X⟧) ∈ convSubring q := by
  change Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.X : ℂ⟦X⟧) * q ^ k‖)
  refine summable_of_ne_finset_zero (s := {1}) ?_
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [PowerSeries.coeff_X, hk]
private lemma deriv_cubeSeries_mem_convSubring (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (PowerSeries.derivative ℂ)^[j] cubeSeries ∈ convSubring q := by
  change Summable (fun k => ‖PowerSeries.coeff k ((PowerSeries.derivative ℂ)^[j] cubeSeries) * q ^ k‖)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_norm_pow_mul_poly j hq)
  rw [coeff_iter_derivative]
  have hc : ‖PowerSeries.coeff (k + j) cubeSeries‖ ≤ 1 := by
    classical
    unfold cubeSeries
    rw [PowerSeries.coeff_mk]
    split_ifs <;> simp
  calc ‖(((k + j).descFactorial j : ℕ) : ℂ) * PowerSeries.coeff (k + j) cubeSeries * q ^ k‖
      = ‖(((k + j).descFactorial j : ℕ) : ℂ) * q ^ k‖ * ‖PowerSeries.coeff (k + j) cubeSeries‖ := by
        rw [mul_right_comm, norm_mul]
    _ ≤ ‖(((k + j).descFactorial j : ℕ) : ℂ) * q ^ k‖ * 1 := by gcongr
    _ = ‖(((k + j).descFactorial j : ℕ) : ℂ) * q ^ k‖ := mul_one _
private lemma evalConv_deriv_cubeSeries (j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    evalConv q ⟨(PowerSeries.derivative ℂ)^[j] cubeSeries, deriv_cubeSeries_mem_convSubring j hq⟩ =
      F_fun j q := by
  classical
  change ∑' k : ℕ, PowerSeries.coeff k ((PowerSeries.derivative ℂ)^[j] cubeSeries) * q ^ k =
    ∑' n : ℕ, (((n ^ 3).descFactorial j : ℕ) : ℂ) * q ^ (n ^ 3 - j)
  have h1 : ∀ k : ℕ, PowerSeries.coeff k ((PowerSeries.derivative ℂ)^[j] cubeSeries) * q ^ k =
      if ∃ n : ℕ, n ^ 3 = k + j then (((k + j).descFactorial j : ℕ) : ℂ) * q ^ k else 0 := by
    intro k
    rw [coeff_iter_derivative]
    unfold cubeSeries
    rw [PowerSeries.coeff_mk]
    split_ifs <;> simp
  simp_rw [h1]
  have hsum_k : Summable (fun k : ℕ =>
      if ∃ n : ℕ, n ^ 3 = k + j then (((k + j).descFactorial j : ℕ) : ℂ) * q ^ k else 0) := by
    have := (deriv_cubeSeries_mem_convSubring j hq).of_norm
    simpa [h1] using this
  have hcube_inj : Function.Injective (fun n : ℕ => n ^ 3) := by
    intro a b hab
    exact (Nat.pow_left_strictMono (by norm_num : 3 ≠ 0)).injective hab
  let g_k : ℕ → ℂ := fun k =>
    if ∃ n : ℕ, n ^ 3 = k + j then (((k + j).descFactorial j : ℕ) : ℂ) * q ^ k else 0
  let g_n : ℕ → ℂ := fun n => (((n ^ 3).descFactorial j : ℕ) : ℂ) * q ^ (n ^ 3 - j)
  refine (tsum_eq_tsum_of_ne_zero_bij (fun n => n.1 ^ 3 - j) ?_ ?_ ?_)
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [Function.mem_support, ne_eq] at ha hb
    have ha_ge : j ≤ a ^ 3 := by
      by_contra hlt
      have hlt' : a ^ 3 < j := Nat.lt_of_not_ge hlt
      have h0 : (a ^ 3).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt'
      exact ha (by simp [h0])
    have hb_ge : j ≤ b ^ 3 := by
      by_contra hlt
      have hlt' : b ^ 3 < j := Nat.lt_of_not_ge hlt
      have h0 : (b ^ 3).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt'
      exact hb (by simp [h0])
    have hab' : a ^ 3 - j = b ^ 3 - j := hab
    have h3 : a ^ 3 = b ^ 3 := by omega
    exact Subtype.ext (hcube_inj h3)
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    have hex : ∃ n : ℕ, n ^ 3 = k + j := by
      by_contra h
      exact hk (if_neg h)
    obtain ⟨n, hn⟩ := hex
    have hne : (((n ^ 3).descFactorial j : ℕ) : ℂ) * q ^ (n ^ 3 - j) ≠ 0 := by
      rw [if_pos ⟨n, hn⟩] at hk
      have hsub : n ^ 3 - j = k := by omega
      rw [hsub, hn]
      exact hk
    refine ⟨⟨n, hne⟩, ?_⟩
    change n ^ 3 - j = k
    omega
  · rintro ⟨n, hn⟩
    simp only [Function.mem_support, ne_eq] at hn
    have hge : j ≤ n ^ 3 := by
      by_contra hlt
      have hlt' : n ^ 3 < j := Nat.lt_of_not_ge hlt
      have h0 : (n ^ 3).descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt'
      exact hn (by simp [h0])
    have hadd : n ^ 3 - j + j = n ^ 3 := Nat.sub_add_cancel hge
    simp [hadd]
theorem eval_cubeSeries_eq_zero (r : ℕ)
    (P : MvPolynomial (Option (Fin (r + 1))) ℂ)
    (hP : P.eval₂ PowerSeries.C (differentialVariable r) = 0)
    (q : ℂ) (hq : ‖q‖ < 1) :
    MvPolynomial.eval (fun
      | none => q
      | some i => F_fun i.val q) P = 0 := by
  let fC : ℂ →+* convSubring q :=
    (PowerSeries.C (R := ℂ)).codRestrict (convSubring q) (C_mem_convSubring q)
  let vars : Option (Fin (r + 1)) → convSubring q
    | none => ⟨PowerSeries.X, X_mem_convSubring q⟩
    | some i => ⟨(PowerSeries.derivative ℂ)^[i.val] cubeSeries,
        deriv_cubeSeries_mem_convSubring i.val hq⟩
  have hlift : (MvPolynomial.eval₂ fC vars P).1 =
      P.eval₂ PowerSeries.C (differentialVariable r) := by
    have h1 := MvPolynomial.hom_eval₂ P fC (convSubring q).subtype vars
    have hcomp : (convSubring q).subtype.comp fC = PowerSeries.C := by ext c; rfl
    have hvars : (fun i => ((convSubring q).subtype (vars i))) = differentialVariable r := by
      ext x; cases x <;> rfl
    change (convSubring q).subtype (MvPolynomial.eval₂ fC vars P) = _
    rw [h1, hcomp, hvars]
  have hzero : MvPolynomial.eval₂ fC vars P = 0 := Subtype.ext (by rw [hlift, hP]; rfl)
  have h2 := congr_arg (evalConv q) hzero
  rw [map_zero] at h2
  have h3 := MvPolynomial.hom_eval₂ P fC (evalConv q) vars
  rw [h2] at h3
  have hC : (evalConv q).comp fC = RingHom.id ℂ := by
    ext c
    change ∑' k : ℕ, PowerSeries.coeff k (PowerSeries.C c) * q ^ k = c
    rw [tsum_eq_single 0]
    · simp [PowerSeries.coeff_C]
    · intro k hk; simp [PowerSeries.coeff_C, hk]
  have hV : (fun i => evalConv q (vars i)) = fun
      | none => q
      | some i => F_fun i.val q := by
    ext x
    cases x with
    | none =>
      change ∑' k : ℕ, PowerSeries.coeff k (PowerSeries.X : ℂ⟦X⟧) * q ^ k = q
      rw [tsum_eq_single 1]
      · simp [PowerSeries.coeff_X]
      · intro k hk; simp [PowerSeries.coeff_X, hk]
    | some i =>
      exact evalConv_deriv_cubeSeries i.val hq
  rw [hC, hV] at h3
  exact h3.symm
private noncomputable def descPoly (k : ℕ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (i : ℂ))
private lemma descPoly_eval (k m : ℕ) :
    (descPoly k).eval (m : ℂ) = ((m.descFactorial k : ℕ) : ℂ) := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    unfold descPoly at ih ⊢
    rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases hmk : k ≤ m
    · rw [Nat.cast_mul, Nat.cast_sub hmk, mul_comm]
    · have hmk' : m < k := Nat.lt_of_not_ge hmk
      have h0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hmk'
      simp [h0]
private lemma descPoly_monic (k : ℕ) : (descPoly k).Monic := by
  unfold descPoly
  exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
private lemma descPoly_natDegree (k : ℕ) : (descPoly k).natDegree = k := by
  induction k with
  | zero => simp [descPoly]
  | succ k ih =>
    have hstep : descPoly (k + 1) = descPoly k * (Polynomial.X - Polynomial.C (k : ℂ)) := by
      simp [descPoly, Finset.prod_range_succ]
    rw [hstep, Polynomial.natDegree_mul
      (Polynomial.Monic.ne_zero (descPoly_monic k))
      (Polynomial.X_sub_C_ne_zero _), ih, Polynomial.natDegree_X_sub_C]
private lemma summable_f_fun (j : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => (-(n : ℂ) ^ 3) ^ j * Complex.exp (-z * (n : ℂ) ^ 3)) := by
  have hnorm : ∀ n : ℕ, ‖(-(n : ℂ) ^ 3) ^ j * Complex.exp (-z * (n : ℂ) ^ 3)‖ =
      ((n : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ) ^ 3) := by
    intro n
    rw [norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_natCast, ← pow_mul,
      Complex.norm_exp]
    congr 2
    have hre : (-z * (((n : ℝ) ^ 3 : ℝ) : ℂ)).re = -z.re * (n : ℝ) ^ 3 := by
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simpa using hre
  refine Summable.of_norm ?_
  simp_rw [hnorm]
  have hq : ‖Real.exp (-z.re)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (3 * j)) * (Real.exp (-z.re)) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (3 * j) hq
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum
  gcongr
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : n ≤ n ^ 3 := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
        nlinarith
    exact_mod_cast this
  nlinarith
theorem stirling_rel :
    ∃ a : ℕ → ℕ → ℂ, (∀ k, a k k ≠ 0) ∧
      ∀ (k : ℕ) (z : ℂ), 0 < z.re →
        Complex.exp (-(k : ℂ) * z) * F_fun k (Complex.exp (-z)) =
          ∑ j ∈ Finset.range (k + 1), a k j * f_fun j z := by
  refine ⟨fun k j => (-1 : ℂ) ^ j * (descPoly k).coeff j, ?_, ?_⟩
  · intro k
    dsimp only
    have hcoeff : (descPoly k).coeff k = 1 := by
      have := descPoly_monic k
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff, descPoly_natDegree] at this
      exact this
    rw [hcoeff, mul_one]
    exact pow_ne_zero k (by norm_num)
  · intro k z hz
    unfold F_fun f_fun
    rw [← tsum_mul_left]
    have hterm : ∀ n : ℕ,
        Complex.exp (-(k : ℂ) * z) *
          ((((n ^ 3).descFactorial k : ℕ) : ℂ) * Complex.exp (-z) ^ (n ^ 3 - k)) =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ j * (descPoly k).coeff j) *
            ((-(n : ℂ) ^ 3) ^ j * Complex.exp (-z * (n : ℂ) ^ 3)) := by
      intro n
      have hpoly : (((n ^ 3).descFactorial k : ℕ) : ℂ) =
          ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ j * (descPoly k).coeff j) * (-(n : ℂ) ^ 3) ^ j := by
        rw [← descPoly_eval k (n ^ 3)]
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (descPoly_natDegree k).le)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpow : (-(n : ℂ) ^ 3) ^ j = (-1 : ℂ) ^ j * ((n ^ 3 : ℕ) : ℂ) ^ j := by
          rw [neg_eq_neg_one_mul, mul_pow]
          congr 1
          norm_cast
        rw [hpow]
        have h1 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        calc (descPoly k).coeff j * ((n ^ 3 : ℕ) : ℂ) ^ j
            = 1 * ((descPoly k).coeff j * ((n ^ 3 : ℕ) : ℂ) ^ j) := (one_mul _).symm
          _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * ((descPoly k).coeff j * ((n ^ 3 : ℕ) : ℂ) ^ j) := by
              rw [h1]
          _ = (-1 : ℂ) ^ j * (descPoly k).coeff j * ((-1 : ℂ) ^ j * ((n ^ 3 : ℕ) : ℂ) ^ j) := by
              ring
      have hsum_rhs : ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ j * (descPoly k).coeff j) *
              ((-(n : ℂ) ^ 3) ^ j * Complex.exp (-z * (n : ℂ) ^ 3)) =
          (((n ^ 3).descFactorial k : ℕ) : ℂ) * Complex.exp (-z * (n : ℂ) ^ 3) := by
        rw [hpoly, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_rhs]
      by_cases hkn : k ≤ n ^ 3
      · rw [← Complex.exp_nat_mul]
        have hexp : Complex.exp (-(k : ℂ) * z) * Complex.exp (((n ^ 3 - k : ℕ) : ℂ) * (-z)) =
            Complex.exp (-z * (n : ℂ) ^ 3) := by
          rw [← Complex.exp_add]
          congr 1
          rw [Nat.cast_sub hkn]
          push_cast
          ring
        calc Complex.exp (-(k : ℂ) * z) *
              ((((n ^ 3).descFactorial k : ℕ) : ℂ) * Complex.exp (((n ^ 3 - k : ℕ) : ℂ) * (-z)))
            = (((n ^ 3).descFactorial k : ℕ) : ℂ) *
              (Complex.exp (-(k : ℂ) * z) * Complex.exp (((n ^ 3 - k : ℕ) : ℂ) * (-z))) := by ring
          _ = (((n ^ 3).descFactorial k : ℕ) : ℂ) * Complex.exp (-z * (n : ℂ) ^ 3) := by rw [hexp]
      · have hkn' : n ^ 3 < k := Nat.lt_of_not_ge hkn
        have h0 : (n ^ 3).descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hkn'
        simp [h0]
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun j _ => (summable_f_fun j hz).mul_left _)]
    refine Finset.sum_congr rfl fun j _ => by rw [tsum_mul_left]
end OMA.Mo252570.Main
end
section
namespace OMA.Mo252570.Alg
private lemma exists_inj_eval_ne_zero :
    ∀ (D : ℕ) (F : MvPolynomial (Fin D) ℂ), F ≠ 0 →
      ∀ (S : Set ℂ), S.Infinite →
        ∃ x : Fin D → ℂ, Function.Injective x ∧ (∀ i, x i ∈ S) ∧ MvPolynomial.eval x F ≠ 0
  | 0, F, hF, _S, _hS => by
      refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      intro h0
      apply hF
      have h1 : F = MvPolynomial.C (MvPolynomial.eval Fin.elim0 F) := by
        ext m
        have hm : m = 0 := by ext i; exact i.elim0
        subst hm
        rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          exfalso
          apply hb
          ext i
          exact i.elim0
        · intro h0s
          simp [MvPolynomial.notMem_support_iff.mp h0s]
      rw [h1, h0, map_zero]
  | D + 1, F, hF, S, hS => by
      let G := MvPolynomial.finSuccEquiv ℂ D F
      have hG : G ≠ 0 := by
        intro h
        exact hF ((MvPolynomial.finSuccEquiv ℂ D).injective (by simpa [G] using h))
      have hlc : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG
      obtain ⟨x', hx'_inj, hx'_mem, hx'_eval⟩ := exists_inj_eval_ne_zero D G.leadingCoeff hlc S hS
      let g : Polynomial ℂ := G.map (MvPolynomial.eval x')
      have hg : g ≠ 0 := by
        intro hg0
        have hcoeff : g.coeff G.natDegree = 0 := by simp [hg0]
        rw [Polynomial.coeff_map] at hcoeff
        exact hx'_eval hcoeff
      have hfin : (Set.range x' ∪ {z : ℂ | g.IsRoot z}).Finite :=
        (Set.finite_range x').union (Polynomial.finite_setOfPred_isRoot hg)
      obtain ⟨x₀, hx₀S, hx₀not⟩ := (hS.sdiff hfin).nonempty
      have hx₀_range : x₀ ∉ Set.range x' := fun h => hx₀not (Or.inl h)
      have hx₀_root : ¬ g.IsRoot x₀ := fun h => hx₀not (Or.inr h)
      refine ⟨Fin.cons x₀ x', ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro hij; exfalso; exact hx₀_range ⟨j', hij.symm⟩
        · intro hij; exfalso; exact hx₀_range ⟨i', hij⟩
        · intro hij
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hx'_inj hij)
      · intro i
        refine Fin.cases hx₀S (fun i' => hx'_mem i') i
      · have hev : MvPolynomial.eval (Fin.cons x₀ x') F = g.eval x₀ := by
          have := MvPolynomial.eval_eq_eval_mv_eval' x' x₀ F
          simpa [g, G, Polynomial.eval_map] using this
        rw [hev]
        exact hx₀_root
private noncomputable def triSolve (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) : ℕ → ℂ
  | k => (b k - ∑ j : Fin k, a k j.val * triSolve a b j.val) / a k k
private lemma triSolve_spec (a : ℕ → ℕ → ℂ) (ha : ∀ k, a k k ≠ 0) (b : ℕ → ℂ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), a k j * triSolve a b j = b k := by
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  conv_lhs => rhs; rw [triSolve]
  rw [mul_div_cancel₀ _ (ha k)]
  ring
private lemma eval_poly_change_aux (r : ℕ)
    (P : MvPolynomial (Option (Fin (r + 1))) ℂ)
    (a : ℕ → ℕ → ℂ)
    (D_max : ℕ)
    (hD : ∀ m ∈ P.support, ∑ i : Fin (r + 1), i.val * m (some i) ≤ D_max)
    (x : ℂ) (F_val f_val : Fin (r + 1) → ℂ)
    (hrel : ∀ i : Fin (r + 1),
      x ^ i.val * F_val i =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val),
          a i.val j.val * f_val j) :
    MvPolynomial.eval (Option.elim' x f_val)
      (∑ m ∈ P.support,
        MvPolynomial.C (P.coeff m) *
          (MvPolynomial.X none) ^ (m none + (D_max - ∑ i : Fin (r + 1), i.val * m (some i))) *
          ∏ i : Fin (r + 1),
            (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val),
              MvPolynomial.C (a i.val j.val) * MvPolynomial.X (some j)) ^ (m (some i))) =
      x ^ D_max * MvPolynomial.eval (Option.elim' x F_val) P := by
  rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [map_mul, map_pow, map_prod, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Option.elim'_none, Option.elim'_some]
  have hprod :
      ∏ i : Fin (r + 1),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val),
          a i.val j.val * f_val j) ^ (m (some i)) =
      x ^ (∑ i : Fin (r + 1), i.val * m (some i)) *
        ∏ i : Fin (r + 1), (F_val i) ^ (m (some i)) := by
    calc ∏ i : Fin (r + 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val),
            a i.val j.val * f_val j) ^ (m (some i))
        = ∏ i : Fin (r + 1), (x ^ i.val * F_val i) ^ (m (some i)) := by
            refine Finset.prod_congr rfl fun i _ => by rw [← hrel i]
      _ = (∏ i : Fin (r + 1), x ^ (i.val * m (some i))) *
            ∏ i : Fin (r + 1), (F_val i) ^ (m (some i)) := by
            simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib]
      _ = x ^ (∑ i : Fin (r + 1), i.val * m (some i)) *
            ∏ i : Fin (r + 1), (F_val i) ^ (m (some i)) := by
            rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod, Fintype.prod_option]
  simp only [Option.elim'_none, Option.elim'_some]
  have hle := hD m hm
  have hexp : m none + (D_max - ∑ i : Fin (r + 1), i.val * m (some i)) +
      ∑ i : Fin (r + 1), i.val * m (some i) = D_max + m none := by omega
  calc P.coeff m * x ^ (m none + (D_max - ∑ i : Fin (r + 1), i.val * m (some i))) *
        (x ^ (∑ i : Fin (r + 1), i.val * m (some i)) * ∏ i : Fin (r + 1), F_val i ^ m (some i))
      = P.coeff m * (x ^ (m none + (D_max - ∑ i : Fin (r + 1), i.val * m (some i))) *
          x ^ (∑ i : Fin (r + 1), i.val * m (some i))) *
          ∏ i : Fin (r + 1), F_val i ^ m (some i) := by ring
    _ = P.coeff m * x ^ (D_max + m none) * ∏ i : Fin (r + 1), F_val i ^ m (some i) := by
          rw [← pow_add, hexp]
    _ = x ^ D_max * (P.coeff m * (x ^ m none * ∏ i : Fin (r + 1), F_val i ^ m (some i))) := by
          rw [pow_add]; ring
private lemma sum_filter_le_eq_range (r : ℕ) (i : Fin (r + 1)) (g : ℕ → ℂ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val), g j.val) =
      ∑ j ∈ Finset.range (i.val + 1), g j := by
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro n hn
    have hle : n ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    exact ⟨⟨n, lt_of_le_of_lt hle i.isLt⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hle, rfl⟩
  · intro _ _; rfl
theorem poly_change_of_vars (r : ℕ)
    (P : MvPolynomial (Option (Fin (r + 1))) ℂ) (hP : P ≠ 0)
    (F f : ℕ → ℂ → ℂ)
    (a : ℕ → ℕ → ℂ) (ha : ∀ k, a k k ≠ 0)
    (hrel : ∀ (k : ℕ) (z : ℂ), 0 < z.re →
      Complex.exp (-(k : ℂ) * z) * F k (Complex.exp (-z)) =
        ∑ j ∈ Finset.range (k + 1), a k j * f j z)
    (heval : ∀ z : ℂ, 0 < z.re →
      MvPolynomial.eval (fun
        | none => Complex.exp (-z)
        | some i => F i.val (Complex.exp (-z))) P = 0) :
    ∃ Q : MvPolynomial (Option (Fin (r + 1))) ℂ,
      Q ≠ 0 ∧
      (∃ m ∈ Q.support, ∃ i : Fin (r + 1), m (some i) ≠ 0) ∧
      ∀ z : ℂ, 0 < z.re →
        MvPolynomial.eval (fun
          | none => Complex.exp (-z)
          | some i => f i.val z) Q = 0 := by
  let D_max : ℕ := P.support.sup (fun m => ∑ i : Fin (r + 1), i.val * m (some i))
  have hD : ∀ m ∈ P.support, ∑ i : Fin (r + 1), i.val * m (some i) ≤ D_max :=
    fun m hm => Finset.le_sup (f := fun m => ∑ i : Fin (r + 1), i.val * m (some i)) hm
  let Q : MvPolynomial (Option (Fin (r + 1))) ℂ :=
    ∑ m ∈ P.support,
      MvPolynomial.C (P.coeff m) *
        (MvPolynomial.X none) ^ (m none + (D_max - ∑ i : Fin (r + 1), i.val * m (some i))) *
        ∏ i : Fin (r + 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val ≤ i.val),
            MvPolynomial.C (a i.val j.val) * MvPolynomial.X (some j)) ^ (m (some i))
  have hQ_eval : ∀ z : ℂ, 0 < z.re →
      MvPolynomial.eval (fun
        | none => Complex.exp (-z)
        | some i => f i.val z) Q = 0 := by
    intro z hz
    have hfun : (fun | none => Complex.exp (-z) | some i => f i.val z) =
        Option.elim' (Complex.exp (-z)) (fun i : Fin (r + 1) => f i.val z) := by
      ext x; cases x <;> rfl
    rw [hfun, eval_poly_change_aux r P a D_max hD (Complex.exp (-z))
      (fun i => F i.val (Complex.exp (-z))) (fun i => f i.val z)]
    · have hfunF : Option.elim' (Complex.exp (-z)) (fun i : Fin (r + 1) => F i.val (Complex.exp (-z))) =
          (fun | none => Complex.exp (-z) | some i => F i.val (Complex.exp (-z))) := by
        ext x; cases x <;> rfl
      rw [hfunF, heval z hz, mul_zero]
    · intro i
      rw [sum_filter_le_eq_range r i (fun j => a i.val j * f j z)]
      rw [← hrel i.val z hz, ← Complex.exp_nat_mul]
      congr 2; ring
  have hQ_ne : Q ≠ 0 := by
    let e : Option (Fin (r + 1)) ≃ Fin (r + 2) :=
      Equiv.optionCongr (Equiv.refl _) |>.trans (finSuccEquiv' 0).symm
    let R : MvPolynomial (Fin (r + 2)) ℂ := MvPolynomial.rename e (MvPolynomial.X none * P)
    have hR : R ≠ 0 := by
      intro hR0
      have hXP : MvPolynomial.X none * P = 0 :=
        MvPolynomial.rename_injective e e.injective (by simpa [R] using hR0)
      rcases mul_eq_zero.mp hXP with hX | hP0
      · exact MvPolynomial.X_ne_zero (R := ℂ) none hX
      · exact hP hP0
    obtain ⟨u, _, _, hu⟩ := exists_inj_eval_ne_zero (r + 2) R hR Set.univ Set.infinite_univ
    let v : Option (Fin (r + 1)) → ℂ := u ∘ e
    have hv : MvPolynomial.eval v (MvPolynomial.X none * P) ≠ 0 := by
      simpa [R, v, MvPolynomial.eval_rename] using hu
    rw [map_mul, MvPolynomial.eval_X] at hv
    have hv0 : v none ≠ 0 := left_ne_zero_of_mul hv
    have hvP : MvPolynomial.eval v P ≠ 0 := right_ne_zero_of_mul hv
    let b : ℕ → ℂ := fun k =>
      (v none) ^ k * if hk : k < r + 1 then v (some ⟨k, hk⟩) else 0
    let w_f : Fin (r + 1) → ℂ := fun i => triSolve a b i.val
    have hevQ : MvPolynomial.eval (Option.elim' (v none) w_f) Q =
        (v none) ^ D_max * MvPolynomial.eval v P := by
      have hv_eq : Option.elim' (v none) (fun i : Fin (r + 1) => v (some i)) = v := by
        ext x; cases x <;> rfl
      rw [← hv_eq]
      refine eval_poly_change_aux r P a D_max hD (v none) (fun i => v (some i)) w_f ?_
      intro i
      rw [sum_filter_le_eq_range r i (fun j => a i.val j * triSolve a b j)]
      rw [triSolve_spec a ha b i.val]
      simp only [b, i.isLt, ↓reduceDIte]
    intro hQ0
    rw [hQ0, map_zero] at hevQ
    exact mul_ne_zero (pow_ne_zero D_max hv0) hvP hevQ.symm
  have hQ_deg : ∃ m ∈ Q.support, ∃ i : Fin (r + 1), m (some i) ≠ 0 := by
    by_contra hno
    push Not at hno
    let q : Polynomial ℂ :=
      ∑ m ∈ Q.support, Polynomial.C (Q.coeff m) * Polynomial.X ^ (m none)
    have hq_ne : q ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
      intro hq0
      have hcoeff : q.coeff (m₀ none) = 0 := by simp [hq0]
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow] at hcoeff
      rw [Finset.sum_eq_single m₀] at hcoeff
      · simp only [↓reduceIte, mul_one] at hcoeff
        exact MvPolynomial.mem_support_iff.mp hm₀ hcoeff
      · intro m hm hne
        have hnone_ne : m none ≠ m₀ none := by
          intro heq
          apply hne
          ext x
          cases x with
          | none => exact heq
          | some i => rw [hno m hm i, hno m₀ hm₀ i]
        rw [if_neg hnone_ne.symm, mul_zero]
      · intro hnot; exact absurd hm₀ hnot
    have hroots : ∀ n : ℕ, q.IsRoot (Complex.exp (-((n + 1 : ℕ) : ℂ))) := by
      intro n
      change q.eval (Complex.exp (-((n + 1 : ℕ) : ℂ))) = 0
      have hz : (0 : ℝ) < (((n + 1 : ℕ) : ℂ)).re := by
        rw [Complex.natCast_re]; exact Nat.cast_pos.mpr (Nat.succ_pos n)
      have h0 := hQ_eval ((n + 1 : ℕ) : ℂ) hz
      rw [MvPolynomial.eval_eq'] at h0
      rw [← h0]
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 1
      rw [Fintype.prod_option]
      simp [hno m hm]
    have hfin := Polynomial.finite_setOfPred_isRoot hq_ne
    have hinj : Function.Injective (fun n : ℕ => Complex.exp (-((n + 1 : ℕ) : ℂ))) := by
      intro n₁ n₂ h
      have hre := congrArg Complex.re h
      simp only [Complex.exp_ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_neg] at hre
      have h1 := Real.exp_injective hre
      have h2 : (n₁ : ℝ) = (n₂ : ℝ) := by push_cast at h1; linarith
      exact Nat.cast_injective h2
    exact (Set.infinite_range_of_injective hinj).not_finite
      (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hroots n))
  exact ⟨Q, hQ_ne, hQ_deg, hQ_eval⟩
private noncomputable def sqrtProd (A : Finset ℕ) : ℝ :=
  Real.sqrt ((∏ q ∈ A, q : ℕ) : ℝ)
private lemma prod_mul_prod_eq_inter_symmDiff (A B : Finset ℕ) :
    (∏ q ∈ A, q) * (∏ q ∈ B, q) =
      (∏ q ∈ A ∩ B, q) ^ 2 * (∏ q ∈ symmDiff A B, q) := by
  have hAu : A ∩ B ∪ A \ B = A := by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hBu : A ∩ B ∪ B \ A = B := by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hA : ∏ q ∈ A, q = (∏ q ∈ A ∩ B, q) * (∏ q ∈ A \ B, q) := by
    rw [← Finset.prod_union disjoint_inf_sdiff, hAu]
  have hB : ∏ q ∈ B, q = (∏ q ∈ A ∩ B, q) * (∏ q ∈ B \ A, q) := by
    have hdisj : Disjoint (A ∩ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    rw [← Finset.prod_union hdisj, hBu]
  have hSD : ∏ q ∈ symmDiff A B, q = (∏ q ∈ A \ B, q) * (∏ q ∈ B \ A, q) := by
    rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  rw [hA, hB, hSD]; ring
private lemma sqrtProd_mul (A B : Finset ℕ) :
    sqrtProd A * sqrtProd B = ((∏ q ∈ A ∩ B, q : ℕ) : ℝ) * sqrtProd (symmDiff A B) := by
  unfold sqrtProd
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, prod_mul_prod_eq_inter_symmDiff,
    Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
private noncomputable def evalS (S : Finset ℕ) (c : Finset ℕ → ℚ) : ℝ :=
  ∑ A ∈ S.powerset, (c A : ℝ) * sqrtProd A
private def mulS (S : Finset ℕ) (c₁ c₂ : Finset ℕ → ℚ) (C : Finset ℕ) : ℚ :=
  ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
    if symmDiff A B = C then c₁ A * c₂ B * ((∏ q ∈ A ∩ B, q : ℕ) : ℚ) else 0
private lemma symmDiff_subset_of_subset {A B S : Finset ℕ} (hA : A ⊆ S) (hB : B ⊆ S) :
    symmDiff A B ⊆ S := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  rcases hx with ⟨h, _⟩ | ⟨h, _⟩
  · exact hA h
  · exact hB h
private lemma evalS_mulS (S : Finset ℕ) (c₁ c₂ : Finset ℕ → ℚ) :
    evalS S (mulS S c₁ c₂) = evalS S c₁ * evalS S c₂ := by
  unfold evalS mulS
  simp only [Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  trans ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
      ((c₁ A : ℝ) * sqrtProd A) * ((c₂ B : ℝ) * sqrtProd B)
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hSD_mem : symmDiff A B ∈ S.powerset :=
      Finset.mem_powerset.mpr (symmDiff_subset_of_subset (Finset.mem_powerset.mp hA)
        (Finset.mem_powerset.mp hB))
    rw [Finset.sum_eq_single (symmDiff A B)]
    · rw [if_pos rfl, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast]
      calc (c₁ A : ℝ) * (c₂ B : ℝ) * ((∏ q ∈ A ∩ B, q : ℕ) : ℝ) * sqrtProd (symmDiff A B)
          = (c₁ A : ℝ) * (c₂ B : ℝ) * (((∏ q ∈ A ∩ B, q : ℕ) : ℝ) * sqrtProd (symmDiff A B)) := by ring
        _ = (c₁ A : ℝ) * (c₂ B : ℝ) * (sqrtProd A * sqrtProd B) := by rw [← sqrtProd_mul]
        _ = (c₁ A : ℝ) * sqrtProd A * ((c₂ B : ℝ) * sqrtProd B) := by ring
    · intro C _ hne; rw [if_neg hne.symm]; simp
    · intro hnot; exact absurd hSD_mem hnot
  · simp_rw [Finset.mul_sum]
private def signS (T A : Finset ℕ) : ℚ :=
  if Even (A ∩ T).card then 1 else -1
private def flipS (T : Finset ℕ) (c : Finset ℕ → ℚ) (A : Finset ℕ) : ℚ :=
  signS T A * c A
private lemma even_card_symmDiff (U V : Finset ℕ) :
    Even (symmDiff U V).card ↔ (Even U.card ↔ Even V.card) := by
  have h1 : (U \ V).card + (U ∩ V).card = U.card := Finset.card_sdiff_add_card_inter U V
  have h2 : (V \ U).card + (U ∩ V).card = V.card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter V U
  have h3 : (symmDiff U V).card = (U \ V).card + (V \ U).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  simp only [Nat.even_iff]
  omega
private lemma signS_symmDiff (T A B : Finset ℕ) :
    signS T (symmDiff A B) = signS T A * signS T B := by
  have hinter : symmDiff A B ∩ T = symmDiff (A ∩ T) (B ∩ T) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
  simp only [signS, hinter, even_card_symmDiff]
  by_cases hA : Even (A ∩ T).card <;> by_cases hB : Even (B ∩ T).card <;> simp [hA, hB]
private lemma signS_symmDiff_left (T₁ T₂ A : Finset ℕ) :
    signS (symmDiff T₁ T₂) A = signS T₁ A * signS T₂ A := by
  have hinter : A ∩ symmDiff T₁ T₂ = symmDiff (A ∩ T₁) (A ∩ T₂) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_symmDiff]; tauto
  simp only [signS, hinter, even_card_symmDiff]
  by_cases h1 : Even (A ∩ T₁).card <;> by_cases h2 : Even (A ∩ T₂).card <;> simp [h1, h2]
private lemma flipS_mulS (S T : Finset ℕ) (c₁ c₂ : Finset ℕ → ℚ) :
    flipS T (mulS S c₁ c₂) = mulS S (flipS T c₁) (flipS T c₂) := by
  funext C
  unfold flipS mulS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rw [← h, signS_symmDiff]; ring
  · ring
private lemma flipS_flipS (T₁ T₂ : Finset ℕ) (c : Finset ℕ → ℚ) :
    flipS T₁ (flipS T₂ c) = flipS (symmDiff T₁ T₂) c := by
  funext A
  unfold flipS
  rw [signS_symmDiff_left, mul_assoc]
private lemma flipS_empty (c : Finset ℕ → ℚ) : flipS ∅ c = c := by
  funext A; simp [flipS, signS]
private def prodMulS (S : Finset ℕ) : List (Finset ℕ → ℚ) → (Finset ℕ → ℚ)
  | [] => fun A => if A = ∅ then 1 else 0
  | c :: cs => mulS S c (prodMulS S cs)
private lemma evalS_prodMulS (S : Finset ℕ) :
    ∀ cs : List (Finset ℕ → ℚ), evalS S (prodMulS S cs) = (cs.map (evalS S)).prod
  | [] => by
      simp only [prodMulS, evalS, List.map_nil, List.prod_nil]
      rw [Finset.sum_eq_single ∅]
      · simp [sqrtProd]
      · intro A _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.empty_mem_powerset S) hnot
  | c :: cs => by
      simp only [prodMulS, List.map_cons, List.prod_cons, evalS_mulS, evalS_prodMulS]
private lemma flipS_prodMulS (S T : Finset ℕ) :
    ∀ cs : List (Finset ℕ → ℚ), flipS T (prodMulS S cs) = prodMulS S (cs.map (flipS T))
  | [] => by
      funext A
      simp only [prodMulS, List.map_nil, flipS]
      split_ifs with h
      · subst h; simp [signS]
      · ring
  | c :: cs => by
      simp only [prodMulS, List.map_cons, flipS_mulS, flipS_prodMulS]
private lemma list_map_prod_toList {α : Type*} (F : Finset α) (g : α → ℝ) :
    (F.toList.map g).prod = ∏ x ∈ F, g x := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList, Finset.prod_eq_multiset_prod]
private lemma sqrtProd_linIndep (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) :
    ∀ c : Finset ℕ → ℚ, evalS S c = 0 → ∀ A ∈ S.powerset, c A = 0 := by
  induction S using Finset.induction_on with
  | empty =>
      intro c hc A hA
      rw [Finset.powerset_empty, Finset.mem_singleton] at hA
      subst hA
      simp only [evalS, Finset.powerset_empty, Finset.sum_singleton, sqrtProd,
        Finset.prod_empty, Nat.cast_one, Real.sqrt_one, mul_one, Rat.cast_eq_zero] at hc
      exact hc
  | @insert p S hp_not IH =>
      have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
      have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      specialize IH hS'
      intro c hc
      let c₁ : Finset ℕ → ℚ := c
      let c₂ : Finset ℕ → ℚ := fun A => c (insert p A)
      have heval_split : evalS (insert p S) c = evalS S c₁ + evalS S c₂ * Real.sqrt (p : ℝ) := by
        unfold evalS
        rw [Finset.powerset_insert, Finset.sum_union]
        · congr 1
          rw [Finset.sum_image, Finset.sum_mul]
          · refine Finset.sum_congr rfl fun A hA => ?_
            have hpA : p ∉ A := fun h => hp_not (Finset.mem_powerset.mp hA h)
            simp only [c₂, sqrtProd, Finset.prod_insert hpA, Nat.cast_mul,
              Real.sqrt_mul (Nat.cast_nonneg _)]
            ring
          · intro A hA B hB hAB
            have hpA : p ∉ A := fun h => hp_not (Finset.mem_powerset.mp hA h)
            have hpB : p ∉ B := fun h => hp_not (Finset.mem_powerset.mp hB h)
            have := congrArg (fun X => X.erase p) hAB
            simpa [Finset.erase_insert hpA, Finset.erase_insert hpB] using this
        · rw [Finset.disjoint_left]
          intro A hA hAimg
          rcases Finset.mem_image.mp hAimg with ⟨B, _, rfl⟩
          exact hp_not (Finset.mem_powerset.mp hA (Finset.mem_insert_self p B))
      have hc₂_zero : evalS S c₂ = 0 := by
        by_contra hY
        let L : List (Finset ℕ) := (S.powerset.erase ∅).toList
        let prod_flip := prodMulS S (L.map (fun T => flipS T c₂))
        let norm_c := mulS S c₂ prod_flip
        have hnorm_eval : ∀ R : Finset ℕ,
            evalS S (flipS R norm_c) = ∏ T ∈ S.powerset, evalS S (flipS (symmDiff R T) c₂) := by
          intro R
          simp only [norm_c, prod_flip, flipS_mulS, flipS_prodMulS, evalS_mulS, evalS_prodMulS,
            List.map_map]
          have hLprod : ((L.map (evalS S ∘ flipS R ∘ fun T => flipS T c₂)).prod) =
              ∏ T ∈ S.powerset.erase ∅, evalS S (flipS (symmDiff R T) c₂) := by
            rw [← list_map_prod_toList (S.powerset.erase ∅) (fun T => evalS S (flipS (symmDiff R T) c₂))]
            congr 1
            exact List.map_congr_left (fun T _ => by simp only [Function.comp_apply, flipS_flipS])
          rw [hLprod]
          have h0 : symmDiff R ∅ = R := by ext x; simp [Finset.mem_symmDiff]
          conv_lhs => lhs; rw [← h0]
          exact Finset.mul_prod_erase S.powerset
            (fun T => evalS S (flipS (symmDiff R T) c₂)) (Finset.empty_mem_powerset S)
        have hnorm_ne : evalS S norm_c ≠ 0 := by
          have h1 := hnorm_eval ∅
          rw [flipS_empty] at h1
          rw [h1, Finset.prod_ne_zero_iff]
          intro T _ hT0
          apply hY
          have hzero := IH (flipS (symmDiff ∅ T) c₂) hT0
          have hc₂_all : ∀ A ∈ S.powerset, c₂ A = 0 := by
            intro A hA
            have hA0 := hzero A hA
            unfold flipS signS at hA0
            split_ifs at hA0 <;> linarith
          simp only [evalS]
          exact Finset.sum_eq_zero fun A hA => by simp [hc₂_all A hA]
        have hnorm_inv : ∀ q ∈ S, evalS S (flipS {q} norm_c) = evalS S norm_c := by
          intro q hq
          rw [hnorm_eval {q}]
          have h0 := hnorm_eval ∅
          rw [flipS_empty] at h0
          rw [h0]
          refine Finset.prod_bij (fun T _ => symmDiff {q} T) ?_ ?_ ?_ ?_
          · intro T hT
            exact Finset.mem_powerset.mpr (symmDiff_subset_of_subset
              (Finset.singleton_subset_iff.mpr hq) (Finset.mem_powerset.mp hT))
          · intro T₁ _ T₂ _ h
            have := congrArg (symmDiff {q}) h
            simpa using this
          · intro T hT
            refine ⟨symmDiff {q} T, ?_, by simp⟩
            exact Finset.mem_powerset.mpr (symmDiff_subset_of_subset
              (Finset.singleton_subset_iff.mpr hq) (Finset.mem_powerset.mp hT))
          · intro T _
            have h0 : symmDiff ∅ (symmDiff {q} T) = symmDiff {q} T := by
              ext x; simp [Finset.mem_symmDiff]
            rw [h0]
        have hnorm_coeff : ∀ A ∈ S.powerset, A ≠ ∅ → norm_c A = 0 := by
          intro A hA hAne
          obtain ⟨q, hqA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
          have hqS : q ∈ S := Finset.mem_powerset.mp hA hqA
          have hdiff : evalS S (fun B => flipS {q} norm_c B - norm_c B) = 0 := by
            have : evalS S (fun B => flipS {q} norm_c B - norm_c B) =
                evalS S (flipS {q} norm_c) - evalS S norm_c := by
              simp [evalS, sub_mul, Finset.sum_sub_distrib]
            rw [this, hnorm_inv q hqS, sub_self]
          have hAeq := IH _ hdiff A hA
          have hsign : signS {q} A = -1 := by
            unfold signS
            have : A ∩ {q} = {q} := by ext x; simp [hqA]
            rw [this, Finset.card_singleton]; simp
          simp only [flipS, hsign] at hAeq
          linarith
        have hnorm_rat : evalS S norm_c = (norm_c ∅ : ℝ) := by
          unfold evalS
          rw [Finset.sum_eq_single ∅]
          · simp [sqrtProd]
          · intro A hA hne; simp [hnorm_coeff A hA hne]
          · intro hnot; exact absurd (Finset.empty_mem_powerset S) hnot
        let r : ℚ := norm_c ∅
        have hr : r ≠ 0 := by
          intro hr0; apply hnorm_ne; rw [hnorm_rat]; simp [r, hr0]
        let d : Finset ℕ → ℚ := fun A => (- r⁻¹) * mulS S c₁ prod_flip A
        have hd_eval : evalS S d = Real.sqrt (p : ℝ) := by
          have hd_smul : evalS S d = (- (r : ℝ)⁻¹) * evalS S (mulS S c₁ prod_flip) := by
            simp [d, evalS, Finset.mul_sum, mul_assoc]
          have hc₁_eq : evalS S c₁ = - (evalS S c₂ * Real.sqrt (p : ℝ)) := by
            linarith [heval_split, hc]
          rw [hd_smul, evalS_mulS, hc₁_eq]
          have hr_eq : (r : ℝ) = evalS S c₂ * evalS S prod_flip := by
            rw [← hnorm_rat]; exact evalS_mulS S c₂ prod_flip
          have hr_ne : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr
          calc (- (r : ℝ)⁻¹) * (-(evalS S c₂ * Real.sqrt (p : ℝ)) * evalS S prod_flip)
              = (r : ℝ)⁻¹ * (evalS S c₂ * evalS S prod_flip) * Real.sqrt (p : ℝ) := by ring
            _ = (r : ℝ)⁻¹ * (r : ℝ) * Real.sqrt (p : ℝ) := by rw [← hr_eq]
            _ = Real.sqrt (p : ℝ) := by rw [inv_mul_cancel₀ hr_ne, one_mul]
        let const_p : Finset ℕ → ℚ := fun A => if A = ∅ then (p : ℚ) else 0
        have hconst_p_eval : evalS S const_p = (p : ℝ) := by
          unfold evalS const_p
          rw [Finset.sum_eq_single ∅]
          · simp [sqrtProd]
          · intro A _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.empty_mem_powerset S) hnot
        have hd_sq : ∀ A ∈ S.powerset, mulS S d d A = const_p A := by
          have h0 : evalS S (fun A => mulS S d d A - const_p A) = 0 := by
            have : evalS S (fun A => mulS S d d A - const_p A) =
                evalS S (mulS S d d) - evalS S const_p := by
              simp [evalS, sub_mul, Finset.sum_sub_distrib]
            rw [this, evalS_mulS, hd_eval, Real.mul_self_sqrt (Nat.cast_nonneg p),
              hconst_p_eval, sub_self]
          intro A hA
          have := IH _ h0 A hA
          linarith
        have hflip_pm : ∀ q ∈ S, evalS S (flipS {q} d) = evalS S d ∨
            evalS S (flipS {q} d) = - evalS S d := by
          intro q _
          have hsq : evalS S (flipS {q} d) * evalS S (flipS {q} d) = evalS S d * evalS S d := by
            rw [← evalS_mulS, ← flipS_mulS]
            have heq_f : ∀ A ∈ S.powerset, flipS {q} (mulS S d d) A = const_p A := by
              intro A hA
              rw [flipS, hd_sq A hA]
              unfold const_p
              split_ifs with hA0
              · subst hA0; simp [signS]
              · ring
            have h1 : evalS S (flipS {q} (mulS S d d)) = evalS S const_p :=
              Finset.sum_congr rfl fun A hA => by rw [heq_f A hA]
            rw [h1, hconst_p_eval, hd_eval, Real.mul_self_sqrt (Nat.cast_nonneg p)]
          exact mul_self_eq_mul_self_iff.mp hsq
        let A₀ : Finset ℕ := S.filter (fun q => evalS S (flipS {q} d) = - evalS S d)
        have hA₀_mem : A₀ ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ S)
        have hd_zero_ne : ∀ A ∈ S.powerset, A ≠ A₀ → d A = 0 := by
          intro A hA hne
          have hex : ∃ q ∈ S, (q ∈ A ∧ q ∉ A₀) ∨ (q ∉ A ∧ q ∈ A₀) := by
            by_contra hall
            push Not at hall
            apply hne
            ext q
            by_cases hqS : q ∈ S
            · obtain ⟨h1, h2⟩ := hall q hqS
              exact ⟨h1, by tauto⟩
            · have hqA : q ∉ A := fun h => hqS (Finset.mem_powerset.mp hA h)
              have hqA₀ : q ∉ A₀ := fun h => hqS (Finset.mem_powerset.mp hA₀_mem h)
              simp [hqA, hqA₀]
          rcases hex with ⟨q, hqS, ⟨hqA, hqnot⟩ | ⟨hqnotA, hqA₀⟩⟩
          · have hplus : evalS S (flipS {q} d) = evalS S d := by
              rcases hflip_pm q hqS with h | h
              · exact h
              · exfalso; exact hqnot (Finset.mem_filter.mpr ⟨hqS, h⟩)
            have h0 : evalS S (fun B => flipS {q} d B - d B) = 0 := by
              have : evalS S (fun B => flipS {q} d B - d B) = evalS S (flipS {q} d) - evalS S d := by
                simp [evalS, sub_mul, Finset.sum_sub_distrib]
              rw [this, hplus, sub_self]
            have hA0 := IH _ h0 A hA
            have hsign : signS {q} A = -1 := by
              unfold signS
              have : A ∩ {q} = {q} := by ext x; simp [hqA]
              rw [this, Finset.card_singleton]; simp
            simp only [flipS, hsign] at hA0
            linarith
          · have hminus : evalS S (flipS {q} d) = - evalS S d := (Finset.mem_filter.mp hqA₀).2
            have h0 : evalS S (fun B => flipS {q} d B + d B) = 0 := by
              have : evalS S (fun B => flipS {q} d B + d B) = evalS S (flipS {q} d) + evalS S d := by
                simp [evalS, add_mul, Finset.sum_add_distrib]
              rw [this, hminus, neg_add_cancel]
            have hA0 := IH _ h0 A hA
            have hsign : signS {q} A = 1 := by
              unfold signS
              have : A ∩ {q} = ∅ := by ext x; simp [hqnotA]
              rw [this]; simp
            simp only [flipS, hsign] at hA0
            linarith
        have hsqrt_single : Real.sqrt (p : ℝ) = (d A₀ : ℝ) * sqrtProd A₀ := by
          rw [← hd_eval]
          unfold evalS
          rw [Finset.sum_eq_single A₀]
          · intro A hA hne; simp [hd_zero_ne A hA hne]
          · intro hnot; exact absurd hA₀_mem hnot
        have hsq_real : (p : ℝ) = ((d A₀ : ℝ) ^ 2) * ((∏ q ∈ A₀, q : ℕ) : ℝ) := by
          have h1 := congrArg (fun t : ℝ => t ^ 2) hsqrt_single
          rw [Real.sq_sqrt (Nat.cast_nonneg p), mul_pow, sqrtProd,
            Real.sq_sqrt (Nat.cast_nonneg _)] at h1
          exact h1
        have hsq_rat : (p : ℚ) = (d A₀) ^ 2 * ((∏ q ∈ A₀, q : ℕ) : ℚ) := by
          exact_mod_cast hsq_real
        set q₀ : ℚ := d A₀
        set P₀ : ℕ := ∏ q ∈ A₀, q
        have hden_ne : (q₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₀.den_nz
        have hsq_nat : p * q₀.den ^ 2 = q₀.num.natAbs ^ 2 * P₀ := by
          have hq : (p : ℚ) * (q₀.den : ℚ) ^ 2 = (q₀.num : ℚ) ^ 2 * (P₀ : ℚ) := by
            have hnd : q₀ * (q₀.den : ℚ) = (q₀.num : ℚ) := Rat.mul_den_eq_num q₀
            calc (p : ℚ) * (q₀.den : ℚ) ^ 2
                = (q₀ ^ 2 * (P₀ : ℚ)) * (q₀.den : ℚ) ^ 2 := by rw [← hsq_rat]
              _ = (q₀ * (q₀.den : ℚ)) ^ 2 * (P₀ : ℚ) := by ring
              _ = (q₀.num : ℚ) ^ 2 * (P₀ : ℚ) := by rw [hnd]
          have hz : ((p * q₀.den ^ 2 : ℕ) : ℤ) = q₀.num ^ 2 * (P₀ : ℤ) := by
            exact_mod_cast hq
          have habs := congrArg Int.natAbs hz
          simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
        have hprod_ne : P₀ ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro q hq
          exact (hS' q (Finset.mem_powerset.mp hA₀_mem hq)).ne_zero
        have hnum_ne : q₀.num.natAbs ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero, zero_mul] at hsq_nat
          exact mul_ne_zero hp.ne_zero (pow_ne_zero 2 q₀.den_nz) hsq_nat
        have hfac := congrArg (fun n : ℕ => n.factorization p) hsq_nat
        rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero 2 q₀.den_nz),
          Nat.factorization_mul (pow_ne_zero 2 hnum_ne) hprod_ne,
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          hp.factorization_self] at hfac
        have hprod_fac : P₀.factorization p = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hdvd
          rw [hp.prime.dvd_finsetProd_iff] at hdvd
          rcases hdvd with ⟨q, hqA₀, hqp⟩
          have hqS : q ∈ S := Finset.mem_powerset.mp hA₀_mem hqA₀
          have hq_prime : Nat.Prime q := hS' q hqS
          have : p = q := (hq_prime.dvd_iff_eq hp.ne_one).mp hqp |>.symm
          exact hp_not (this ▸ hqS)
        rw [hprod_fac] at hfac
        omega
      have hc₁_zero : evalS S c₁ = 0 := by
        rw [hc₂_zero, zero_mul, add_zero] at heval_split
        linarith
      intro A hA
      rw [Finset.powerset_insert, Finset.mem_union] at hA
      rcases hA with hA | hA
      · exact IH c₁ hc₁_zero A hA
      · rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
        exact IH c₂ hc₂_zero B hB
private lemma nat_sqfree_decomp (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : Finset ℕ) (u : ℕ),
      A ⊆ n.primeFactors ∧ 1 ≤ u ∧ n = (∏ q ∈ A, q) * u ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  let A : Finset ℕ := n.primeFactors.filter (fun q => Odd (n.factorization q))
  let u : ℕ := ∏ q ∈ n.primeFactors, q ^ (n.factorization q / 2)
  refine ⟨A, u, Finset.filter_subset _ _, ?_, ?_⟩
  · have hu0 : u ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
    omega
  · have hfac := (Nat.prod_factorization_pow_eq_self hn0).symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have hA_eq : ∏ q ∈ A, q = ∏ q ∈ n.primeFactors, q ^ (n.factorization q % 2) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun q _ => ?_
      rcases Nat.even_or_odd (n.factorization q) with hev | hodd
      · rw [if_neg (Nat.not_odd_iff_even.mpr hev), Nat.even_iff.mp hev, pow_zero]
      · rw [if_pos hodd, Nat.odd_iff.mp hodd, pow_one]
    rw [hA_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [hfac]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
private lemma rpow_three_halves_nat (n : ℕ) :
    ((n : ℝ) ^ ((3 : ℝ) / 2)) = (n : ℝ) * Real.sqrt (n : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases h0 : n = 0
  · subst h0; norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
theorem sum_pow_three_halves_eq_primes {d D : ℕ}
    (p : Fin D → ℕ) (hp_inj : Function.Injective p) (hp_prime : ∀ i, Nat.Prime (p i))
    (m : Fin d → ℕ) (hm_pos : ∀ k, 1 ≤ m k)
    (heq : ∑ k : Fin d, ((m k : ℝ) ^ ((3 : ℝ) / 2)) =
           ∑ i : Fin D, ((p i : ℝ) ^ ((3 : ℝ) / 2))) :
    ∃ (_ : d = D) (σ : Fin d ≃ Fin D), ∀ k, m k = p (σ k) := by
  have hdec : ∀ k : Fin d, ∃ (A : Finset ℕ) (u : ℕ),
      A ⊆ (m k).primeFactors ∧ 1 ≤ u ∧ m k = (∏ q ∈ A, q) * u ^ 2 :=
    fun k => nat_sqfree_decomp (m k) (hm_pos k)
  choose A u hA_sub hu_pos hm_eq using hdec
  let S : Finset ℕ :=
    (Finset.univ.image p) ∪ (Finset.univ.biUnion (fun k : Fin d => (m k).primeFactors))
  have hS_prime : ∀ q ∈ S, Nat.Prime q := by
    intro q hq
    rw [Finset.mem_union] at hq
    rcases hq with hq | hq
    · rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      exact hp_prime i
    · rcases Finset.mem_biUnion.mp hq with ⟨k, _, hqk⟩
      exact Nat.prime_of_mem_primeFactors hqk
  have hA_mem : ∀ k : Fin d, A k ∈ S.powerset := by
    intro k
    rw [Finset.mem_powerset]
    exact (hA_sub k).trans
      ((Finset.subset_biUnion_of_mem (fun k : Fin d => (m k).primeFactors) (Finset.mem_univ k)).trans
        Finset.subset_union_right)
  have hp_mem : ∀ i : Fin D, ({p i} : Finset ℕ) ∈ S.powerset := by
    intro i
    rw [Finset.mem_powerset, Finset.singleton_subset_iff]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  let c : Finset ℕ → ℚ := fun X =>
    (∑ k ∈ Finset.univ.filter (fun k : Fin d => A k = X),
        (((∏ q ∈ A k, q) * (u k) ^ 3 : ℕ) : ℚ)) -
    (∑ i ∈ Finset.univ.filter (fun i : Fin D => ({p i} : Finset ℕ) = X), ((p i : ℕ) : ℚ))
  have heval_c : evalS S c = 0 := by
    have hm_term : ∀ k : Fin d,
        ((m k : ℝ) ^ ((3 : ℝ) / 2)) =
          ((((∏ q ∈ A k, q) * (u k) ^ 3 : ℕ) : ℚ) : ℝ) * sqrtProd (A k) := by
      intro k
      rw [rpow_three_halves_nat, hm_eq k]
      simp only [sqrtProd, Nat.cast_mul, Nat.cast_pow,
        Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      push_cast
      ring
    have hp_term : ∀ i : Fin D,
        ((p i : ℝ) ^ ((3 : ℝ) / 2)) = (((p i : ℕ) : ℚ) : ℝ) * sqrtProd {p i} := by
      intro i
      rw [rpow_three_halves_nat]
      simp [sqrtProd]
    have hsum1 : ∑ X ∈ S.powerset,
        (∑ k ∈ Finset.univ.filter (fun k : Fin d => A k = X),
          ((((∏ q ∈ A k, q) * (u k) ^ 3 : ℕ) : ℚ) : ℝ)) * sqrtProd X =
        ∑ k : Fin d, ((m k : ℝ) ^ ((3 : ℝ) / 2)) := by
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := A) (fun k _ => hA_mem k)]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun k hk => ?_
      have hAk : A k = X := (Finset.mem_filter.mp hk).2
      rw [← hAk, hm_term k]
    have hsum2 : ∑ X ∈ S.powerset,
        (∑ i ∈ Finset.univ.filter (fun i : Fin D => ({p i} : Finset ℕ) = X),
          (((p i : ℕ) : ℚ) : ℝ)) * sqrtProd X =
        ∑ i : Fin D, ((p i : ℝ) ^ ((3 : ℝ) / 2)) := by
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin D => ({p i} : Finset ℕ))
        (fun i _ => hp_mem i)]
      refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun i hi => ?_
      have hpi : ({p i} : Finset ℕ) = X := (Finset.mem_filter.mp hi).2
      rw [← hpi, hp_term i]
    calc evalS S c
        = (∑ X ∈ S.powerset,
            (∑ k ∈ Finset.univ.filter (fun k : Fin d => A k = X),
              ((((∏ q ∈ A k, q) * (u k) ^ 3 : ℕ) : ℚ) : ℝ)) * sqrtProd X) -
          (∑ X ∈ S.powerset,
            (∑ i ∈ Finset.univ.filter (fun i : Fin D => ({p i} : Finset ℕ) = X),
              (((p i : ℕ) : ℚ) : ℝ)) * sqrtProd X) := by
          simp only [evalS, c, Rat.cast_sub, Rat.cast_sum, sub_mul, Finset.sum_sub_distrib]
      _ = (∑ k : Fin d, ((m k : ℝ) ^ ((3 : ℝ) / 2))) -
            ∑ i : Fin D, ((p i : ℝ) ^ ((3 : ℝ) / 2)) := by rw [hsum1, hsum2]
      _ = 0 := sub_eq_zero.mpr heq
  have hc_zero := sqrtProd_linIndep S hS_prime c heval_c
  have hmatch : ∀ k : Fin d, ∃ i : Fin D, A k = {p i} := by
    intro k
    have h0 := hc_zero (A k) (hA_mem k)
    have hpos1 : (0 : ℚ) < ∑ k' ∈ Finset.univ.filter (fun k' : Fin d => A k' = A k),
        (((∏ q ∈ A k', q) * (u k') ^ 3 : ℕ) : ℚ) := by
      refine Finset.sum_pos' (fun k' _ => Nat.cast_nonneg _) ⟨k, by simp, ?_⟩
      have hprod_pos : 0 < ∏ q ∈ A k, q := Finset.prod_pos fun q hq =>
        (hS_prime q (Finset.mem_powerset.mp (hA_mem k) hq)).pos
      have huk := hu_pos k
      have hu3 : 0 < (u k) ^ 3 := pow_pos (by omega) 3
      exact Nat.cast_pos.mpr (Nat.mul_pos hprod_pos hu3)
    have hpos2 : (0 : ℚ) < ∑ i ∈ Finset.univ.filter (fun i : Fin D => ({p i} : Finset ℕ) = A k),
        ((p i : ℕ) : ℚ) := by
      have : (∑ k' ∈ Finset.univ.filter (fun k' : Fin d => A k' = A k),
            (((∏ q ∈ A k', q) * (u k') ^ 3 : ℕ) : ℚ)) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin D => ({p i} : Finset ℕ) = A k),
            ((p i : ℕ) : ℚ)) := sub_eq_zero.mp h0
      linarith
    have hne : (Finset.univ.filter (fun i : Fin D => ({p i} : Finset ℕ) = A k)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hpos2
    rcases hne with ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2.symm⟩
  choose f hf using hmatch
  have hfiber_sum : ∀ i : Fin D,
      ∑ k ∈ Finset.univ.filter (fun k : Fin d => f k = i), (u k) ^ 3 = 1 := by
    intro i
    have h0 := hc_zero {p i} (hp_mem i)
    have heq_q : (∑ k ∈ Finset.univ.filter (fun k : Fin d => A k = {p i}),
          (((∏ q ∈ A k, q) * (u k) ^ 3 : ℕ) : ℚ)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin D => ({p j} : Finset ℕ) = {p i}),
          ((p j : ℕ) : ℚ)) := sub_eq_zero.mp h0
    have hrhs : (∑ j ∈ Finset.univ.filter (fun j : Fin D => ({p j} : Finset ℕ) = {p i}),
          ((p j : ℕ) : ℚ)) = ((p i : ℕ) : ℚ) := by
      rw [Finset.sum_eq_single i]
      · intro j hj hne
        exfalso
        have hsing := (Finset.mem_filter.mp hj).2
        exact hne (hp_inj (Finset.singleton_injective hsing))
      · intro hnot; exfalso; exact hnot (by simp)
    have hfilt : Finset.univ.filter (fun k : Fin d => A k = {p i}) =
        Finset.univ.filter (fun k : Fin d => f k = i) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf k]
      exact ⟨fun h => hp_inj (Finset.singleton_injective h), fun h => by rw [h]⟩
    rw [hfilt, hrhs] at heq_q
    have hlhs : (∑ k ∈ Finset.univ.filter (fun k : Fin d => f k = i),
          (((∏ q ∈ A k, q) * (u k) ^ 3 : ℕ) : ℚ)) =
        ((p i : ℕ) : ℚ) * ∑ k ∈ Finset.univ.filter (fun k : Fin d => f k = i),
          (((u k) ^ 3 : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hfk : f k = i := (Finset.mem_filter.mp hk).2
      rw [hf k, hfk, Finset.prod_singleton, Nat.cast_mul]
    rw [hlhs] at heq_q
    have hp_ne : ((p i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_prime i).ne_zero
    have h1 : (∑ k ∈ Finset.univ.filter (fun k : Fin d => f k = i), (((u k) ^ 3 : ℕ) : ℚ)) = 1 :=
      mul_left_cancel₀ hp_ne (by rw [heq_q, mul_one])
    exact_mod_cast h1
  have hfiber_card : ∀ i : Fin D,
      (Finset.univ.filter (fun k : Fin d => f k = i)).card = 1 ∧
      ∀ k, f k = i → u k = 1 := by
    intro i
    have hsum := hfiber_sum i
    have hge1 : ∀ k ∈ Finset.univ.filter (fun k : Fin d => f k = i), 1 ≤ (u k) ^ 3 := by
      intro k _
      have := hu_pos k
      exact Nat.one_le_pow 3 (u k) (by omega)
    have hcard_le : (Finset.univ.filter (fun k : Fin d => f k = i)).card ≤ 1 := by
      have hle := Finset.card_nsmul_le_sum (Finset.univ.filter (fun k : Fin d => f k = i))
        (fun k => (u k) ^ 3) 1 hge1
      simpa [hsum] using hle
    have hne : (Finset.univ.filter (fun k : Fin d => f k = i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hsum
    have hcard1 : (Finset.univ.filter (fun k : Fin d => f k = i)).card = 1 := by
      have := hne.card_pos; omega
    refine ⟨hcard1, fun k hfk => ?_⟩
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
    have hk_eq : k = k₀ := by
      have : k ∈ ({k₀} : Finset (Fin d)) := hk₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfk⟩
      exact Finset.mem_singleton.mp this
    rw [hk₀, Finset.sum_singleton, ← hk_eq] at hsum
    have hu_le : u k ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : 2 ^ 3 ≤ (u k) ^ 3 := Nat.pow_le_pow_left hgt 3
      omega
    have := hu_pos k
    omega
  have hf_bij : Function.Bijective f := by
    constructor
    · intro k₁ k₂ h
      obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (hfiber_card (f k₂)).1
      have h1 : k₁ ∈ ({k₀} : Finset (Fin d)) := hk₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, h⟩
      have h2 : k₂ ∈ ({k₀} : Finset (Fin d)) := hk₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, rfl⟩
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    · intro i
      have hcard1 := (hfiber_card i).1
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun k : Fin d => f k = i)).card)
      exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  let σ : Fin d ≃ Fin D := Equiv.ofBijective f hf_bij
  have hdD : d = D := by
    simpa using Fintype.card_congr σ
  refine ⟨hdD, σ, fun k => ?_⟩
  have hu1 : u k = 1 := (hfiber_card (f k)).2 k rfl
  rw [hm_eq k, hf k, Finset.prod_singleton, hu1]
  simp [σ]
private noncomputable def modeAmp (c₀ : ℝ) (j m : ℕ) : ℂ :=
  (((m + 1 : ℝ) ^ ((3 * (j : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
private lemma summable_norm_modeAmp {c₀ : ℝ} (hc₀ : 0 < c₀) (j : ℕ) :
    Summable (fun m : ℕ => ‖modeAmp c₀ j m‖) := by
  let K : ℕ := 2 * j + 2
  have hbase : Summable (fun m : ℕ =>
      ((K.factorial : ℝ) / (c₀ / 2) ^ K) * (1 / ((m + 1 : ℝ) ^ 2))) := by
    have h1 : Summable (fun m : ℕ => 1 / ((m + 1 : ℝ) ^ 2)) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact h1.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hbase
  set x : ℝ := (m + 1 : ℝ)
  have hx1 : (1 : ℝ) ≤ x := by simp [x]
  have hx0 : (0 : ℝ) < x := by linarith
  have hc2 : (0 : ℝ) < c₀ / 2 := by linarith
  have hnorm : ‖modeAmp c₀ j m‖ =
      x ^ (3 * (j : ℝ) / 2 - 1 / 4) * Real.exp (-(c₀ / 2 * x ^ ((3 : ℝ) / 2))) := by
    unfold modeAmp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  rw [hnorm]
  have hpow : x ^ (3 * (j : ℝ) / 2 - 1 / 4) ≤ x ^ (2 * j) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hx_le : x ≤ x ^ ((3 : ℝ) / 2) := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hexp_le : Real.exp (-(c₀ / 2 * x ^ ((3 : ℝ) / 2))) ≤ Real.exp (-(c₀ / 2 * x)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hterm_le : ((c₀ / 2 * x) ^ K / (K.factorial : ℝ)) ≤ Real.exp (c₀ / 2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c₀ / 2 * x) (K + 1)
    have hmem : K ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_self K)
    exact (Finset.single_le_sum (fun i _ => by positivity) hmem).trans hsum
  have hexp_inv : Real.exp (-(c₀ / 2 * x)) ≤ (K.factorial : ℝ) / (c₀ / 2 * x) ^ K := by
    rw [Real.exp_neg, inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
    have := (div_le_iff₀ hfac_pos).mp hterm_le
    linarith
  calc x ^ (3 * (j : ℝ) / 2 - 1 / 4) * Real.exp (-(c₀ / 2 * x ^ ((3 : ℝ) / 2)))
      ≤ x ^ (2 * j) * ((K.factorial : ℝ) / (c₀ / 2 * x) ^ K) := by
        exact mul_le_mul hpow (hexp_le.trans hexp_inv) (Real.exp_pos _).le (by positivity)
    _ = ((K.factorial : ℝ) / (c₀ / 2) ^ K) * (1 / x ^ 2) := by
        have hK : K = 2 * j + 2 := rfl
        rw [hK, mul_pow, pow_add]
        have hxne : x ≠ 0 := hx0.ne'
        have hcne : c₀ / 2 ≠ 0 := hc2.ne'
        field_simp [hxne, hcne]
        rw [pow_add]
private lemma norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private def finConsEquiv (d : ℕ) : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun k => f k.succ)
  left_inv p := by ext <;> simp
  right_inv f := by
    ext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp
private lemma summable_prod_norm :
    ∀ (d : ℕ) (a : Fin d → ℕ → ℂ),
      (∀ k, Summable (fun m => ‖a k m‖)) →
      Summable (fun f : Fin d → ℕ => ‖∏ k : Fin d, a k (f k)‖)
  | 0, _a, _ha =>
      ⟨‖∏ k : Fin 0, _a k (Fin.elim0 k)‖,
        hasSum_single Fin.elim0 fun f hf => absurd (Subsingleton.elim f Fin.elim0) hf⟩
  | d + 1, a, ha => by
      have htail : Summable (fun g : Fin d → ℕ => ‖∏ k : Fin d, a k.succ (g k)‖) :=
        summable_prod_norm d (fun k => a k.succ) (fun k => ha k.succ)
      have hpair :=
        Summable.mul_of_nonneg (ha 0) htail (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      rw [← (finConsEquiv d).summable_iff]
      have heq : ((fun f : Fin (d + 1) → ℕ => ‖∏ k : Fin (d + 1), a k (f k)‖) ∘ finConsEquiv d) =
          fun p : ℕ × (Fin d → ℕ) => ‖a 0 p.1‖ * ‖∏ k : Fin d, a k.succ (p.2 k)‖ := by
        ext p
        simp only [Function.comp_apply, finConsEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, norm_mul]
      rw [heq]
      exact hpair
private lemma prod_tsum_exp :
    ∀ (d : ℕ) (a : Fin d → ℕ → ℂ),
      (∀ k, Summable (fun m => ‖a k m‖)) →
      ∀ (ω : ℕ → ℝ) (T : ℝ),
        (∏ k : Fin d, ∑' m : ℕ, a k m * Complex.exp (Complex.I * ((ω m * T : ℝ) : ℂ))) =
        ∑' f : Fin d → ℕ, (∏ k : Fin d, a k (f k)) *
          Complex.exp (Complex.I * (((∑ k : Fin d, ω (f k)) * T : ℝ) : ℂ))
  | 0, _a, _ha, _ω, _T => by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ)
        (fun f hf => absurd (Subsingleton.elim f Fin.elim0) hf)]
      simp
  | d + 1, a, ha, ω, T => by
      rw [Fin.prod_univ_succ, prod_tsum_exp d (fun k => a k.succ) (fun k => ha k.succ) ω T]
      have h1 : Summable (fun m : ℕ =>
          ‖a 0 m * Complex.exp (Complex.I * ((ω m * T : ℝ) : ℂ))‖) := by
        have heq : (fun m : ℕ => ‖a 0 m * Complex.exp (Complex.I * ((ω m * T : ℝ) : ℂ))‖) =
            fun m : ℕ => ‖a 0 m‖ := by
          ext m; rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
        rw [heq]; exact ha 0
      have h2 : Summable (fun g : Fin d → ℕ =>
          ‖(∏ k : Fin d, a k.succ (g k)) *
            Complex.exp (Complex.I * (((∑ k : Fin d, ω (g k)) * T : ℝ) : ℂ))‖) := by
        have heq : (fun g : Fin d → ℕ =>
            ‖(∏ k : Fin d, a k.succ (g k)) *
              Complex.exp (Complex.I * (((∑ k : Fin d, ω (g k)) * T : ℝ) : ℂ))‖) =
            fun g : Fin d → ℕ => ‖∏ k : Fin d, a k.succ (g k)‖ := by
          ext g; rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
        rw [heq]; exact summable_prod_norm d (fun k => a k.succ) (fun k => ha k.succ)
      rw [tsum_mul_tsum_of_summable_norm h1 h2, ← (finConsEquiv d).tsum_eq]
      refine tsum_congr fun p => ?_
      change (a 0 p.1 * Complex.exp (Complex.I * ((ω p.1 * T : ℝ) : ℂ))) *
          ((∏ k : Fin d, a k.succ (p.2 k)) *
            Complex.exp (Complex.I * (((∑ k : Fin d, ω (p.2 k)) * T : ℝ) : ℂ))) =
        (∏ k : Fin (d + 1), a k (finConsEquiv d p k)) *
          Complex.exp (Complex.I * (((∑ k : Fin (d + 1), ω (finConsEquiv d p k)) * T : ℝ) : ℂ))
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
      simp only [finConsEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
      rw [show (a 0 p.1 * Complex.exp (Complex.I * ((ω p.1 * T : ℝ) : ℂ))) *
          ((∏ k : Fin d, a k.succ (p.2 k)) *
            Complex.exp (Complex.I * (((∑ k : Fin d, ω (p.2 k)) * T : ℝ) : ℂ))) =
        (a 0 p.1 * ∏ k : Fin d, a k.succ (p.2 k)) *
          (Complex.exp (Complex.I * ((ω p.1 * T : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((∑ k : Fin d, ω (p.2 k)) * T : ℝ) : ℂ))) by ring]
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
private lemma continuous_trig_tsum {ι : Type*} (a : ι → ℂ) (ha : Summable (fun x => ‖a x‖))
    (ω : ι → ℝ) :
    Continuous (fun T : ℝ => ∑' x : ι, a x * Complex.exp (Complex.I * ((ω x * T : ℝ) : ℂ))) := by
  refine continuous_tsum (fun x => by fun_prop) ha (fun x T => ?_)
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
private lemma cesaro_tendsto_zero_of_tendsto_zero {H : ℝ → ℂ} (hH_cont : Continuous H)
    (hH_lim : Filter.Tendsto H Filter.atTop (nhds 0)) (lam0 : ℝ) :
    Filter.Tendsto
      (fun L : ℝ => ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
        H T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hH_lim) (ε / 2) (by linarith)
  let T₀ : ℝ := max T₁ 0
  have hT₀_nonneg : 0 ≤ T₀ := le_max_right T₁ 0
  let g : ℝ → ℂ := fun T => H T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))
  have hg_cont : Continuous g := by fun_prop
  have hg_norm : ∀ T : ℝ, ‖g T‖ = ‖H T‖ := by
    intro T
    simp only [g, norm_mul]
    have : -Complex.I * ((lam0 * T : ℝ) : ℂ) = Complex.I * ((-(lam0 * T) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, norm_exp_I_mul_ofReal, mul_one]
  let C₁ : ℝ := ‖∫ T in (0 : ℝ)..T₀, g T‖
  let L₀ : ℝ := max (T₀ + 1) (2 * (C₁ + 1) / ε)
  refine ⟨L₀, fun L hL => ?_⟩
  have hL_gt : T₀ < L := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hL)
  have hL_pos : 0 < L := lt_of_le_of_lt hT₀_nonneg hL_gt
  have hL_big : 2 * (C₁ + 1) / ε ≤ L := (le_max_right _ _).trans hL
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)]
  have hsplit : (∫ T in (0 : ℝ)..L, g T) = (∫ T in (0 : ℝ)..T₀, g T) + (∫ T in T₀..L, g T) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
  have htail : ‖∫ T in T₀..L, g T‖ ≤ (ε / 2) * (L - T₀) := by
    have hbound : ∀ T ∈ Set.uIoc T₀ L, ‖g T‖ ≤ ε / 2 := by
      intro T hT
      rw [Set.uIoc_of_le hL_gt.le] at hT
      rw [hg_norm]
      have hT_ge : T₁ ≤ T := (le_max_left T₁ 0).trans hT.1.le
      have := hT₁ T hT_ge
      rw [dist_zero_right] at this
      exact this.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rwa [abs_of_nonneg (sub_nonneg.mpr hL_gt.le)] at hle
  have hnorm_tot : ‖∫ T in (0 : ℝ)..L, g T‖ ≤ C₁ + (ε / 2) * L := by
    rw [hsplit]
    calc ‖(∫ T in (0 : ℝ)..T₀, g T) + (∫ T in T₀..L, g T)‖
        ≤ C₁ + ‖∫ T in T₀..L, g T‖ := norm_add_le _ _
      _ ≤ C₁ + (ε / 2) * (L - T₀) := by linarith
      _ ≤ C₁ + (ε / 2) * L := by nlinarith
  have hC₁L : C₁ / L < ε / 2 := by
    rw [div_lt_iff₀ hL_pos]
    have h1 : 2 * (C₁ + 1) ≤ L * ε := (div_le_iff₀ hε).mp hL_big
    linarith
  calc L⁻¹ * ‖∫ T in (0 : ℝ)..L, g T‖
      ≤ L⁻¹ * (C₁ + (ε / 2) * L) := mul_le_mul_of_nonneg_left hnorm_tot (inv_nonneg.mpr hL_pos.le)
    _ = C₁ / L + ε / 2 := by field_simp [hL_pos.ne']
    _ < ε := by linarith
private lemma cesaro_exp_tendsto (δ : ℝ) :
    Filter.Tendsto
      (fun L : ℝ => ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
        Complex.exp (Complex.I * ((δ * T : ℝ) : ℂ)))
      Filter.atTop (nhds (if δ = 0 then (1 : ℂ) else 0)) := by
  by_cases hδ : δ = 0
  · subst hδ
    rw [if_pos rfl]
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, mul_one, Complex.real_smul]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hL.ne', Complex.ofReal_one]
  · rw [if_neg hδ, Metric.tendsto_atTop]
    intro ε hε
    let den : ℂ := Complex.I * (δ : ℂ)
    have hden_ne : den ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hδ)
    have hden_norm : ‖den‖ = |δ| := by
      simp [den, Complex.norm_I, Complex.norm_real]
    refine ⟨max 1 (3 / (|δ| * ε)), fun L hL => ?_⟩
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hL)
    have hL_big : 3 / (|δ| * ε) ≤ L := (le_max_right _ _).trans hL
    let F : ℝ → ℂ := fun T => Complex.exp (Complex.I * ((δ * T : ℝ) : ℂ)) / den
    have hderiv : ∀ T ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt F (Complex.exp (Complex.I * ((δ * T : ℝ) : ℂ))) T := by
      intro T _
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((δ * t : ℝ) : ℂ)) den T := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 T := Complex.ofRealCLM.hasDerivAt
        have h2 := h1.const_mul den
        have hfun : (fun t : ℝ => den * (t : ℂ)) = (fun t : ℝ => Complex.I * ((δ * t : ℝ) : ℂ)) := by
          ext t; simp only [den, Complex.ofReal_mul]; ring
        rw [hfun, mul_one] at h2
        exact h2
      have hexp := hlin.cexp
      have hdiv := hexp.div_const den
      simpa [F, mul_div_cancel_right₀ _ hden_ne] using hdiv
    have hcont : Continuous (fun T : ℝ => Complex.exp (Complex.I * ((δ * T : ℝ) : ℂ))) := by fun_prop
    have hint : ∫ T in (0 : ℝ)..L, Complex.exp (Complex.I * ((δ * T : ℝ) : ℂ)) = F L - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L)
    rw [hint, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    have hF_bound : ‖F L - F 0‖ ≤ 2 / |δ| := by
      have hFL : ‖F L‖ = 1 / |δ| := by
        dsimp only [F]; rw [norm_div, norm_exp_I_mul_ofReal, hden_norm]
      have hF0 : ‖F 0‖ = 1 / |δ| := by
        dsimp only [F]; rw [norm_div, norm_exp_I_mul_ofReal, hden_norm]
      calc ‖F L - F 0‖ ≤ ‖F L‖ + ‖F 0‖ := norm_sub_le _ _
        _ = 2 / |δ| := by rw [hFL, hF0]; ring
    have habs_pos : 0 < |δ| := abs_pos.mpr hδ
    calc L⁻¹ * ‖F L - F 0‖
        ≤ L⁻¹ * (2 / |δ|) := mul_le_mul_of_nonneg_left hF_bound (inv_nonneg.mpr hL_pos.le)
      _ < ε := by
          have h1 : 3 ≤ L * (|δ| * ε) := (div_le_iff₀ (mul_pos habs_pos hε)).mp hL_big
          rw [inv_mul_eq_div, div_div, mul_comm |δ| L, div_lt_iff₀ (mul_pos hL_pos habs_pos)]
          linarith
private lemma continuous_exp_neg_I_mul (lam0 : ℝ) :
    Continuous (fun T : ℝ => Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
private lemma continuous_exp_I_mul (δ : ℝ) :
    Continuous (fun T : ℝ => Complex.exp (Complex.I * ((δ * T : ℝ) : ℂ))) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
private lemma bohr_mean_value {ι : Type*} (a : ι → ℂ) (ha : Summable (fun x => ‖a x‖))
    (ω : ι → ℝ) (lam0 : ℝ) :
    Filter.Tendsto
      (fun L : ℝ => ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
        (∑' x : ι, a x * Complex.exp (Complex.I * ((ω x * T : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)))
      Filter.atTop (nhds (∑' x : ι, if ω x = lam0 then a x else 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((Metric.tendsto_nhds.mp ha.hasSum) (ε / 3) (by linarith)).exists
  let tail : ℝ := ∑' x : ↥((F : Set ι)ᶜ), ‖a x.1‖
  have htail_eq : (∑ x ∈ F, ‖a x‖) + tail = ∑' x : ι, ‖a x‖ := ha.sum_add_tsum_compl (s := F)
  have htail_lt : tail < ε / 3 := by
    rw [Real.dist_eq, abs_lt] at hF
    linarith
  have ha_sub : ∀ T : ℝ, Summable (fun x : ι => a x * Complex.exp (Complex.I * ((ω x * T : ℝ) : ℂ))) := by
    intro T
    refine Summable.of_norm ?_
    have heq : (fun x : ι => ‖a x * Complex.exp (Complex.I * ((ω x * T : ℝ) : ℂ))‖) =
        fun x : ι => ‖a x‖ := by
      ext x; rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
    rw [heq]; exact ha
  have hfilt_summ : Summable (fun x : ι => if ω x = lam0 then a x else 0) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) ha)
    split_ifs <;> simp
  have ha_compl : Summable (fun x : ↥((F : Set ι)ᶜ) => ‖a x.1‖) :=
    ha.comp_injective Subtype.val_injective
  let S_full : ℝ → ℂ := fun T => ∑' x : ι, a x * Complex.exp (Complex.I * ((ω x * T : ℝ) : ℂ))
  let S_F : ℝ → ℂ := fun T => ∑ x ∈ F, a x * Complex.exp (Complex.I * ((ω x * T : ℝ) : ℂ))
  have hS_full_cont : Continuous S_full := continuous_trig_tsum a ha ω
  have hS_F_cont : Continuous S_F :=
    continuous_finsetSum F fun x _ => continuous_const.mul (continuous_exp_I_mul (ω x))
  have hdiff_bound : ∀ T : ℝ,
      ‖(S_full T - S_F T) * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))‖ ≤ tail := by
    intro T
    rw [norm_mul]
    have hunit : ‖Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))‖ = 1 := by
      have : -Complex.I * ((lam0 * T : ℝ) : ℂ) = Complex.I * ((-(lam0 * T) : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, norm_exp_I_mul_ofReal]
    rw [hunit, mul_one]
    have hsplit := (ha_sub T).sum_add_tsum_compl (s := F)
    have hsub : S_full T - S_F T =
        ∑' x : ↥((F : Set ι)ᶜ), a x.1 * Complex.exp (Complex.I * ((ω x.1 * T : ℝ) : ℂ)) := by
      dsimp only [S_full, S_F]; rw [← hsplit]; ring
    rw [hsub]
    have hsub_norm : Summable (fun x : ↥((F : Set ι)ᶜ) =>
        ‖a x.1 * Complex.exp (Complex.I * ((ω x.1 * T : ℝ) : ℂ))‖) := by
      have heq : (fun x : ↥((F : Set ι)ᶜ) =>
          ‖a x.1 * Complex.exp (Complex.I * ((ω x.1 * T : ℝ) : ℂ))‖) =
          fun x : ↥((F : Set ι)ᶜ) => ‖a x.1‖ := by
        ext x; rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
      rw [heq]; exact ha_compl
    calc ‖∑' x : ↥((F : Set ι)ᶜ), a x.1 * Complex.exp (Complex.I * ((ω x.1 * T : ℝ) : ℂ))‖
        ≤ ∑' x : ↥((F : Set ι)ᶜ), ‖a x.1 * Complex.exp (Complex.I * ((ω x.1 * T : ℝ) : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsub_norm
      _ = tail := by
          refine tsum_congr fun x => ?_
          rw [norm_mul, norm_exp_I_mul_ofReal, mul_one]
  have hM_bound : ‖(∑' x : ι, if ω x = lam0 then a x else 0) -
      (∑ x ∈ F, if ω x = lam0 then a x else 0)‖ ≤ tail := by
    have hsplit := hfilt_summ.sum_add_tsum_compl (s := F)
    have hsub : (∑' x : ι, if ω x = lam0 then a x else 0) - (∑ x ∈ F, if ω x = lam0 then a x else 0) =
        ∑' x : ↥((F : Set ι)ᶜ), if ω x.1 = lam0 then a x.1 else 0 := by
      rw [← hsplit]; ring
    rw [hsub]
    have hs1 : Summable (fun x : ↥((F : Set ι)ᶜ) => ‖if ω x.1 = lam0 then a x.1 else 0‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) ha_compl
      split_ifs <;> simp
    calc ‖∑' x : ↥((F : Set ι)ᶜ), if ω x.1 = lam0 then a x.1 else 0‖
        ≤ ∑' x : ↥((F : Set ι)ᶜ), ‖if ω x.1 = lam0 then a x.1 else 0‖ :=
          norm_tsum_le_tsum_norm hs1
      _ ≤ tail := by
          refine Summable.tsum_le_tsum (fun x => ?_) hs1 ha_compl
          split_ifs <;> simp
  have hfin_lim : Filter.Tendsto
      (fun L : ℝ => ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
        S_F T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)))
      Filter.atTop (nhds (∑ x ∈ F, if ω x = lam0 then a x else 0)) := by
    have hrewrite : ∀ L : ℝ,
        ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
          S_F T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)) =
        ∑ x ∈ F, a x * (((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
          Complex.exp (Complex.I * (((ω x - lam0) * T : ℝ) : ℂ))) := by
      intro L
      have hfun : (fun T : ℝ => S_F T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))) =
          fun T : ℝ => ∑ x ∈ F, a x * Complex.exp (Complex.I * (((ω x - lam0) * T : ℝ) : ℂ)) := by
        ext T
        simp only [S_F, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have hint_x : ∀ x ∈ F, IntervalIntegrable
          (fun T : ℝ => a x * Complex.exp (Complex.I * (((ω x - lam0) * T : ℝ) : ℂ)))
          MeasureTheory.volume 0 L :=
        fun x _ => (Continuous.mul continuous_const (continuous_exp_I_mul (ω x - lam0))).intervalIntegrable 0 L
      rw [hfun, intervalIntegral.integral_finsetSum hint_x]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    simp_rw [hrewrite]
    have htarget : (∑ x ∈ F, if ω x = lam0 then a x else 0) =
        ∑ x ∈ F, a x * (if ω x - lam0 = 0 then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : ω x = lam0
      · simp [h]
      · have hne : ω x - lam0 ≠ 0 := sub_ne_zero.mpr h
        simp [h, hne]
    rw [htarget]
    refine tendsto_finsetSum F fun x _ => ?_
    exact (cesaro_exp_tendsto (ω x - lam0)).const_mul (a x)
  obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 3) (by linarith)
  refine ⟨max L₁ 1, fun L hL => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_right L₁ 1).trans hL)
  have hL_ge : L₁ ≤ L := (le_max_left L₁ 1).trans hL
  let I_full := ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
    S_full T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))
  let I_F := ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
    S_F T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))
  let M_full := ∑' x : ι, if ω x = lam0 then a x else 0
  let M_F := ∑ x ∈ F, if ω x = lam0 then a x else 0
  have h1 : dist I_full I_F ≤ tail := by
    rw [dist_eq_norm]
    have hsub : I_full - I_F = ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
        (S_full T - S_F T) * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)) := by
      dsimp only [I_full, I_F]
      have h1_int : IntervalIntegrable
          (fun T : ℝ => S_full T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)))
          MeasureTheory.volume 0 L :=
        (Continuous.mul hS_full_cont (continuous_exp_neg_I_mul lam0)).intervalIntegrable 0 L
      have h2_int : IntervalIntegrable
          (fun T : ℝ => S_F T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)))
          MeasureTheory.volume 0 L :=
        (Continuous.mul hS_F_cont (continuous_exp_neg_I_mul lam0)).intervalIntegrable 0 L
      rw [← mul_sub, ← intervalIntegral.integral_sub h1_int h2_int]
      congr 1
      refine intervalIntegral.integral_congr fun T _ => by ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
      (C := tail) (fun T _ => hdiff_bound T)
    rw [sub_zero, abs_of_nonneg hL_pos.le] at hle
    calc L⁻¹ * ‖∫ T in (0 : ℝ)..L, (S_full T - S_F T) * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))‖
        ≤ L⁻¹ * (tail * L) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hL_pos.le)
      _ = tail := by field_simp [hL_pos.ne']
  have h2 : dist I_F M_F < ε / 3 := hL₁ L hL_ge
  have h3 : dist M_F M_full ≤ tail := by
    rw [dist_comm, dist_eq_norm]; exact hM_bound
  calc dist I_full M_full
      ≤ dist I_full I_F + dist I_F M_full := dist_triangle _ _ _
    _ ≤ dist I_full I_F + (dist I_F M_F + dist M_F M_full) := by linarith [dist_triangle I_F M_F M_full]
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring
private def slotList {r : ℕ} (β : Fin (r + 1) →₀ ℕ) : List (Fin (r + 1)) :=
  (List.finRange (r + 1)).flatMap (fun j => List.replicate (β j) j)
private lemma list_finRange_map_sum :
    ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ,
        list_finRange_map_sum (f ∘ Fin.succ)]
      rfl
private lemma slotList_length {r : ℕ} (β : Fin (r + 1) →₀ ℕ) :
    (slotList β).length = ∑ j : Fin (r + 1), β j := by
  unfold slotList
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact list_finRange_map_sum (fun j => β j)
private lemma slotList_count {r : ℕ} (β : Fin (r + 1) →₀ ℕ) (j : Fin (r + 1)) :
    (Finset.univ.filter (fun k : Fin (slotList β).length => (slotList β).get k = j)).card = β j := by
  have h1 : (Finset.univ.filter (fun k : Fin (slotList β).length => (slotList β).get k = j)).card =
      (slotList β).count j := by
    rw [List.count_eq_length_filter]
    have hcard : ∀ (l : List (Fin (r + 1))),
        (Finset.univ.filter (fun k : Fin l.length => l.get k = j)).card =
          (l.filter (· == j)).length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
          rw [List.filter_cons]
          have hsplit : (Finset.univ.filter (fun k : Fin (a :: t).length => (a :: t).get k = j)).card =
              (if a = j then 1 else 0) +
                (Finset.univ.filter (fun k : Fin t.length => t.get k = j)).card := by
            rw [Finset.card_filter, Finset.card_filter]
            change (∑ k : Fin (t.length + 1), if (a :: t).get k = j then 1 else 0) = _
            rw [Fin.sum_univ_succ]
            by_cases haj : a = j <;> simp [haj]
          rw [hsplit, ih]
          by_cases haj : a = j <;> simp [haj, Nat.add_comm]
    exact hcard (slotList β)
  rw [h1]
  unfold slotList
  rw [List.count_flatMap]
  have hmap : ((List.finRange (r + 1)).map (fun i => (List.replicate (β i) i).count j)) =
      (List.finRange (r + 1)).map (fun i => if i = j then β i else 0) := by
    refine List.map_congr_left fun i _ => ?_
    rw [List.count_replicate]
    by_cases h : i = j <;> simp [h]
  change ((List.finRange (r + 1)).map (fun i => (List.replicate (β i) i).count j)).sum = β j
  rw [hmap, list_finRange_map_sum]
  simp
private lemma prod_pow_eq_prod_slotList {r : ℕ} (β : Fin (r + 1) →₀ ℕ) (v : Fin (r + 1) → ℂ) :
    (∏ j : Fin (r + 1), (v j) ^ (β j)) =
      ∏ k : Fin (slotList β).length, v ((slotList β).get k) := by
  have h1 : (∏ k : Fin (slotList β).length, v ((slotList β).get k)) =
      ∏ j : Fin (r + 1), ∏ k ∈ Finset.univ.filter (fun k : Fin (slotList β).length => (slotList β).get k = j),
        v ((slotList β).get k) := by
    rw [Finset.prod_fiberwise_of_maps_to (g := fun k => (slotList β).get k) (fun _ _ => Finset.mem_univ _)]
  rw [h1]
  refine Finset.prod_congr rfl fun j _ => ?_
  calc (v j) ^ (β j)
      = (v j) ^ (Finset.univ.filter (fun k : Fin (slotList β).length => (slotList β).get k = j)).card := by
          rw [slotList_count]
    _ = ∏ _k ∈ Finset.univ.filter (fun k : Fin (slotList β).length => (slotList β).get k = j), v j := by
          rw [Finset.prod_const]
    _ = ∏ k ∈ Finset.univ.filter (fun k : Fin (slotList β).length => (slotList β).get k = j),
          v ((slotList β).get k) := by
          refine Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
theorem prime_modes_contradiction {r : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (A : Fin (r + 1) → ℂ) (hA : ∀ j, A j ≠ 0)
    (M : Finset (Fin (r + 1) →₀ ℕ)) (hM_ne : M.Nonempty) (hM_pos : ∀ β ∈ M, β ≠ 0)
    (c : (Fin (r + 1) →₀ ℕ) → ℂ) (hc : ∀ β ∈ M, c β ≠ 0)
    (c0_const : ℂ)
    (hlim : Filter.Tendsto (fun T : ℝ =>
      c0_const + ∑ β ∈ M, c β * ∏ j : Fin (r + 1),
        (A j * ∑' m : ℕ,
          (((m + 1 : ℝ) ^ ((3 * (j.val : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
            Complex.I * ((c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ))) ^ (β j))
      Filter.atTop (nhds 0)) :
    False := by
  let ω : ℕ → ℝ := fun m => c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2)
  let H : ℝ → ℂ := fun T =>
    c0_const + ∑ β ∈ M, c β * ∏ j : Fin (r + 1),
      (A j * ∑' m : ℕ,
        (((m + 1 : ℝ) ^ ((3 * (j.val : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
          Complex.I * ((c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ))) ^ (β j)
  have hH_expand : ∀ T : ℝ,
      H T = c0_const + ∑ β ∈ M, (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
        ∑' f : Fin (slotList β).length → ℕ,
          (∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)) *
            Complex.exp (Complex.I * (((∑ k : Fin (slotList β).length, ω (f k)) * T : ℝ) : ℂ)) := by
    intro T
    dsimp only [H]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    have hterm : ∀ j : Fin (r + 1),
        (A j * ∑' m : ℕ,
          (((m + 1 : ℝ) ^ ((3 * (j.val : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
            Complex.I * ((c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ))) =
        A j * ∑' m : ℕ, modeAmp c₀ j.val m * Complex.exp (Complex.I * ((ω m * T : ℝ) : ℂ)) := by
      intro j
      congr 1
      refine tsum_congr fun m => ?_
      simp only [modeAmp, ω, Complex.exp_add]
      ring
    simp_rw [hterm, mul_pow, Finset.prod_mul_distrib]
    rw [← mul_assoc, prod_pow_eq_prod_slotList β (fun j =>
      ∑' m : ℕ, modeAmp c₀ j.val m * Complex.exp (Complex.I * ((ω m * T : ℝ) : ℂ)))]
    congr 1
    exact prod_tsum_exp (slotList β).length
      (fun k m => modeAmp c₀ ((slotList β).get k).val m)
      (fun k => summable_norm_modeAmp hc₀ ((slotList β).get k).val) ω T
  have hH_cont : Continuous H := by
    have hfun : H = fun T : ℝ =>
        c0_const + ∑ β ∈ M, (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
          ∑' f : Fin (slotList β).length → ℕ,
            (∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)) *
              Complex.exp (Complex.I * (((∑ k : Fin (slotList β).length, ω (f k)) * T : ℝ) : ℂ)) :=
      funext hH_expand
    rw [hfun]
    refine continuous_const.add (continuous_finsetSum M fun β _ => continuous_const.mul ?_)
    exact continuous_trig_tsum
      (fun f : Fin (slotList β).length → ℕ =>
        ∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k))
      (summable_prod_norm _ _ (fun k => summable_norm_modeAmp hc₀ _))
      (fun f => ∑ k : Fin (slotList β).length, ω (f k))
  have hfourier_zero : ∀ lam0 : ℝ, 0 < lam0 →
      ∑ β ∈ M, (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
        (∑' f : Fin (slotList β).length → ℕ,
          if (∑ k : Fin (slotList β).length, ω (f k)) = lam0
          then ∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)
          else 0) = 0 := by
    intro lam0 hlam0
    have hlim0 := cesaro_tendsto_zero_of_tendsto_zero hH_cont hlim lam0
    have hlim1 : Filter.Tendsto
        (fun L : ℝ => ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
          H T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)))
        Filter.atTop
        (nhds (0 + ∑ β ∈ M, (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
          (∑' f : Fin (slotList β).length → ℕ,
            if (∑ k : Fin (slotList β).length, ω (f k)) = lam0
            then ∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)
            else 0))) := by
      have hsplit_int : ∀ L : ℝ,
          ((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
            H T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)) =
          (c0_const * (((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
            Complex.exp (Complex.I * (((-lam0) * T : ℝ) : ℂ)))) +
          ∑ β ∈ M, (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
            (((L⁻¹ : ℝ) : ℂ) * ∫ T in (0 : ℝ)..L,
              (∑' f : Fin (slotList β).length → ℕ,
                (∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)) *
                  Complex.exp (Complex.I * (((∑ k : Fin (slotList β).length, ω (f k)) * T : ℝ) : ℂ))) *
                Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))) := by
        intro L
        have hcont_β : ∀ β ∈ M, Continuous (fun T : ℝ =>
            (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
              ((∑' f : Fin (slotList β).length → ℕ,
                (∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)) *
                  Complex.exp (Complex.I * (((∑ k : Fin (slotList β).length, ω (f k)) * T : ℝ) : ℂ))) *
                Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ)))) := by
          intro β _
          refine continuous_const.mul ((continuous_trig_tsum _
            (summable_prod_norm _ _ (fun k => summable_norm_modeAmp hc₀ _)) _).mul (by fun_prop))
        have hfun : (fun T : ℝ => H T * Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))) =
            fun T : ℝ =>
              c0_const * Complex.exp (Complex.I * (((-lam0) * T : ℝ) : ℂ)) +
              ∑ β ∈ M, (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
                ((∑' f : Fin (slotList β).length → ℕ,
                  (∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)) *
                    Complex.exp (Complex.I * (((∑ k : Fin (slotList β).length, ω (f k)) * T : ℝ) : ℂ))) *
                  Complex.exp (-Complex.I * ((lam0 * T : ℝ) : ℂ))) := by
          ext T
          rw [hH_expand T, add_mul, Finset.sum_mul]
          congr 1
          · congr 2; push_cast; ring
          · refine Finset.sum_congr rfl fun β _ => by ring
        rw [hfun, intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((continuous_finsetSum M hcont_β).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun β hβ => (hcont_β β hβ).intervalIntegrable _ _),
          mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun β _ => ?_
          rw [intervalIntegral.integral_const_mul]
          ring
      simp_rw [hsplit_int]
      refine Filter.Tendsto.add ?_ (tendsto_finsetSum M fun β _ => ?_)
      · have h0 := (cesaro_exp_tendsto (-lam0)).const_mul c0_const
        have hne : -lam0 ≠ 0 := by linarith
        simpa [hne] using h0
      · exact (bohr_mean_value _
          (summable_prod_norm _ _ (fun k => summable_norm_modeAmp hc₀ _)) _ lam0).const_mul _
    have heq := tendsto_nhds_unique hlim1 hlim0
    simpa using heq
  let D : ℕ := M.sup (fun β => (slotList β).length)
  have hD_pos : 1 ≤ D := by
    rcases hM_ne with ⟨β₀, hβ₀⟩
    have hne0 := hM_pos β₀ hβ₀
    have hex : ∃ j : Fin (r + 1), 1 ≤ β₀ j := by
      by_contra h
      push Not at h
      apply hne0
      ext j
      exact Nat.lt_one_iff.mp (h j)
    rcases hex with ⟨j₀, hj₀⟩
    have hle1 : 1 ≤ ∑ j : Fin (r + 1), β₀ j :=
      hj₀.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
    have hle2 : (slotList β₀).length ≤ D :=
      Finset.le_sup (f := fun β => (slotList β).length) hβ₀
    rw [slotList_length] at hle2
    omega
  let M_top : Finset (Fin (r + 1) →₀ ℕ) := M.filter (fun β => (slotList β).length = D)
  have hM_top_ne : M_top.Nonempty := by
    obtain ⟨β₀, hβ₀, hmax⟩ := Finset.exists_mem_eq_sup M hM_ne (fun β => (slotList β).length)
    exact ⟨β₀, Finset.mem_filter.mpr ⟨hβ₀, hmax.symm⟩⟩
  let F_sym : MvPolynomial (Fin D) ℂ :=
    ∑ β ∈ M_top.attach,
      MvPolynomial.C (c β.1 * ∏ j : Fin (r + 1), (A j) ^ (β.1 j)) *
        ∑ σ : Equiv.Perm (Fin D),
          ∏ i : Fin D, (MvPolynomial.X i) ^
            (((slotList β.1).get (Fin.cast (Finset.mem_filter.mp β.2).2.symm (σ i))).val)
  have hF_sym_ne : F_sym ≠ 0 := by
    rcases hM_top_ne with ⟨β₀, hβ₀⟩
    have hβ₀M : β₀ ∈ M := (Finset.mem_filter.mp hβ₀).1
    have hβ₀D : (slotList β₀).length = D := (Finset.mem_filter.mp hβ₀).2
    let μ₀ : Fin D →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (fun i : Fin D =>
        ((slotList β₀).get (Fin.cast hβ₀D.symm i)).val)
    intro hF0
    have hcoeff : MvPolynomial.coeff μ₀ F_sym = 0 := by simp [hF0]
    have hmon : ∀ (e : Fin D → ℕ),
        (∏ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℂ) ^ (e i)) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
      intro e
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    have hcoeff_calc : MvPolynomial.coeff μ₀ F_sym =
        (c β₀ * ∏ j : Fin (r + 1), (A j) ^ (β₀ j)) *
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin D) =>
            ∀ i : Fin D, ((slotList β₀).get (Fin.cast hβ₀D.symm (σ i))).val = μ₀ i)).card : ℂ) := by
      dsimp only [F_sym]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single ⟨β₀, hβ₀⟩]
      · simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        congr 1
        simp_rw [hmon, MvPolynomial.coeff_monomial]
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hiff : Finsupp.equivFunOnFinite.symm
            (fun i => ((slotList β₀).get (Fin.cast hβ₀D.symm (σ i))).val) = μ₀ ↔
            ∀ i : Fin D, ((slotList β₀).get (Fin.cast hβ₀D.symm (σ i))).val = μ₀ i := by
          constructor
          · intro h i; rw [← h]; rfl
          · intro h; ext i; exact h i
        by_cases h : ∀ i : Fin D, ((slotList β₀).get (Fin.cast hβ₀D.symm (σ i))).val = μ₀ i
        · rw [if_pos (hiff.mpr h), if_pos h]; simp
        · rw [if_neg (mt hiff.mp h), if_neg h]; simp
      · intro β _ hne
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        have hzero : ∀ σ : Equiv.Perm (Fin D),
            MvPolynomial.coeff μ₀ (∏ i : Fin D, (MvPolynomial.X i : MvPolynomial (Fin D) ℂ) ^
              ((slotList β.1).get (Fin.cast (Finset.mem_filter.mp β.2).2.symm (σ i))).val) = 0 := by
          intro σ
          rw [hmon, MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hne
          apply Subtype.ext
          ext j
          have hval : ∀ i : Fin D,
              (slotList β.1).get (Fin.cast (Finset.mem_filter.mp β.2).2.symm (σ i)) =
              (slotList β₀).get (Fin.cast hβ₀D.symm i) := by
            intro i
            apply Fin.ext
            have := congrArg (fun f : Fin D →₀ ℕ => f i) heq
            simpa [μ₀] using this
          rw [← slotList_count β.1 j, ← slotList_count β₀ j]
          refine Finset.card_bij
            (fun k _ => Fin.cast hβ₀D.symm (σ.symm (Fin.cast (Finset.mem_filter.mp β.2).2 k)))
            ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            have h1 := (hval (σ.symm (Fin.cast (Finset.mem_filter.mp β.2).2 k))).symm
            have hk_eq : Fin.cast (Finset.mem_filter.mp β.2).2.symm
                (σ (σ.symm (Fin.cast (Finset.mem_filter.mp β.2).2 k))) = k := by
              apply Fin.ext; simp
            rw [hk_eq, hk] at h1
            exact h1
          · intro k₁ _ k₂ _ h
            have h1 : σ.symm (Fin.cast (Finset.mem_filter.mp β.2).2 k₁) =
                σ.symm (Fin.cast (Finset.mem_filter.mp β.2).2 k₂) :=
              Fin.ext (by simpa using congrArg Fin.val h)
            exact Fin.ext (by simpa using congrArg Fin.val (σ.symm.injective h1))
          · intro k₀ hk₀
            refine ⟨Fin.cast (Finset.mem_filter.mp β.2).2.symm (σ (Fin.cast hβ₀D k₀)), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₀ ⊢
              have h1 := hval (Fin.cast hβ₀D k₀)
              have hk₀_eq : Fin.cast hβ₀D.symm (Fin.cast hβ₀D k₀) = k₀ := Fin.ext rfl
              rw [hk₀_eq, hk₀] at h1
              exact h1
            · apply Fin.ext; simp
        rw [Finset.sum_eq_zero (fun σ _ => hzero σ), mul_zero]
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    rw [hcoeff_calc] at hcoeff
    have hcard_pos : 0 < (Finset.univ.filter (fun σ : Equiv.Perm (Fin D) =>
        ∀ i : Fin D, ((slotList β₀).get (Fin.cast hβ₀D.symm (σ i))).val = μ₀ i)).card := by
      refine Finset.card_pos.mpr ⟨1, ?_⟩
      simp [μ₀]
    have hc_ne : c β₀ * ∏ j : Fin (r + 1), (A j) ^ (β₀ j) ≠ 0 := by
      refine mul_ne_zero (hc β₀ hβ₀M) ?_
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact pow_ne_zero _ (hA j)
    exact mul_ne_zero hc_ne (Nat.cast_ne_zero.mpr hcard_pos.ne') hcoeff
  let S_primes : Set ℂ :=
    (fun q : ℕ => (((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) '' {q : ℕ | Nat.Prime q}
  have hS_inf : S_primes.Infinite := by
    refine Nat.infinite_setOfPred_prime.image ?_
    intro q₁ _ q₂ _ h
    have hreal : (q₁ : ℝ) ^ ((3 : ℝ) / 2) = (q₂ : ℝ) ^ ((3 : ℝ) / 2) := Complex.ofReal_injective h
    have hpow := congrArg (fun t : ℝ => t ^ ((2 : ℝ) / 3)) hreal
    rw [← Real.rpow_mul (Nat.cast_nonneg q₁), ← Real.rpow_mul (Nat.cast_nonneg q₂)] at hpow
    norm_num at hpow
    exact Nat.cast_injective hpow
  obtain ⟨x, hx_inj, hx_mem, hx_eval⟩ := exists_inj_eval_ne_zero D F_sym hF_sym_ne S_primes hS_inf
  have hp_ex : ∀ i : Fin D, ∃ q : ℕ, Nat.Prime q ∧ (((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) = x i :=
    fun i => hx_mem i
  choose p hp_prime hp_eq using hp_ex
  have hp_inj : Function.Injective p := by
    intro i₁ i₂ h
    apply hx_inj
    rw [← hp_eq i₁, ← hp_eq i₂, h]
  let lam0 : ℝ := c₀ * ∑ i : Fin D, ((p i : ℝ) ^ ((3 : ℝ) / 2))
  have hlam0_pos : 0 < lam0 := by
    refine mul_pos hc₀ ?_
    have i₀ : Fin D := ⟨0, by omega⟩
    refine Finset.sum_pos' (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ⟨i₀, Finset.mem_univ _, ?_⟩
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hp_prime i₀).pos) _
  have hzero := hfourier_zero lam0 hlam0_pos
  let common : ℕ → ℂ := fun n =>
    (((n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
      Complex.exp ((-(c₀ / 2 * (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
  have hcommon_ne : (∏ i : Fin D, common (p i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hp_prime i).pos) _).ne'
  have hamp_split : ∀ (j n : ℕ), 1 ≤ n →
      modeAmp c₀ j (n - 1) =
        common n * ((((n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) ^ j := by
    intro j n hn
    have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold modeAmp common
    rw [hn_cast]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) j,
      ← Real.rpow_mul hn_pos.le]
    have hexp : (-(1 : ℝ) / 4) + (3 : ℝ) / 2 * (j : ℝ) = 3 * (j : ℝ) / 2 - 1 / 4 := by ring
    calc (((n : ℝ) ^ (3 * (j : ℝ) / 2 - 1 / 4) : ℝ) : ℂ) *
            Complex.exp ((-(c₀ / 2 * (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ))
        = ((((n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 2 * (j : ℝ)) : ℝ) : ℂ)) *
            Complex.exp ((-(c₀ / 2 * (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) := by
            rw [← Real.rpow_add hn_pos, hexp]
      _ = (((n : ℝ) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp ((-(c₀ / 2 * (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
            (((n : ℝ) ^ ((3 : ℝ) / 2 * (j : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  have htsum_not_top : ∀ β ∈ M, (slotList β).length ≠ D →
      (∑' f : Fin (slotList β).length → ℕ,
        if (∑ k : Fin (slotList β).length, ω (f k)) = lam0
        then ∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)
        else 0) = 0 := by
    intro β _ hne
    have hfun0 : (fun f : Fin (slotList β).length → ℕ =>
        if (∑ k : Fin (slotList β).length, ω (f k)) = lam0
        then ∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)
        else 0) = 0 := by
      ext f
      rw [Pi.zero_apply, if_neg]
      intro heq
      have hsum_eq : ∑ k : Fin (slotList β).length, (((f k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) =
          ∑ i : Fin D, ((p i : ℝ) ^ ((3 : ℝ) / 2)) := by
        have h1 : c₀ * ∑ k : Fin (slotList β).length, (((f k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) =
            c₀ * ∑ i : Fin D, ((p i : ℝ) ^ ((3 : ℝ) / 2)) := by
          simpa [ω, lam0, Finset.mul_sum] using heq
        exact mul_left_cancel₀ hc₀.ne' h1
      obtain ⟨hD_eq, _, _⟩ := sum_pow_three_halves_eq_primes p hp_inj hp_prime
        (fun k => f k + 1) (fun _ => Nat.succ_le_succ (Nat.zero_le _)) hsum_eq
      exact hne hD_eq
    rw [hfun0]
    exact tsum_zero
  have htsum_top : ∀ β (hβ : β ∈ M_top),
      (∑' f : Fin (slotList β).length → ℕ,
        if (∑ k : Fin (slotList β).length, ω (f k)) = lam0
        then ∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)
        else 0) =
      (∏ i : Fin D, common (p i)) *
        ∑ σ : Equiv.Perm (Fin D),
          ∏ i : Fin D, (x i) ^
            (((slotList β).get (Fin.cast (Finset.mem_filter.mp hβ).2.symm (σ i))).val) := by
    intro β hβ
    have hβD : (slotList β).length = D := (Finset.mem_filter.mp hβ).2
    let emb : Equiv.Perm (Fin D) → (Fin (slotList β).length → ℕ) :=
      fun σ k => p (σ.symm (Fin.cast hβD k)) - 1
    have hemb_inj : Function.Injective emb := by
      intro σ₁ σ₂ h
      have hsymm : σ₁.symm = σ₂.symm := by
        ext i
        have hk := congrFun h (Fin.cast hβD.symm i)
        dsimp only [emb] at hk
        have hcast : Fin.cast hβD (Fin.cast hβD.symm i) = i := Fin.ext rfl
        rw [hcast] at hk
        have hp1 : 1 ≤ p (σ₁.symm i) := (hp_prime _).one_lt.le
        have hp2 : 1 ≤ p (σ₂.symm i) := (hp_prime _).one_lt.le
        have hpeq : p (σ₁.symm i) = p (σ₂.symm i) := by omega
        exact congrArg Fin.val (hp_inj hpeq)
      exact Equiv.symm_bijective.injective hsymm
    let S_fin : Finset (Fin (slotList β).length → ℕ) := Finset.univ.image emb
    rw [tsum_eq_sum (s := S_fin)]
    · rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => hemb_inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hfreq_eq : (∑ k : Fin (slotList β).length, ω (emb σ k)) = lam0 := by
        dsimp only [ω, lam0, emb]
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun k _ => σ.symm (Fin.cast hβD k))
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ h => Fin.cast_injective _ (σ.symm.injective h))
          (fun i _ => ⟨Fin.cast hβD.symm (σ i), Finset.mem_univ _, by simp⟩)
          (fun k _ => ?_)
        have hpos : 1 ≤ p (σ.symm (Fin.cast hβD k)) := (hp_prime _).one_lt.le
        have hcast : ((p (σ.symm (Fin.cast hβD k)) - 1 : ℕ) : ℝ) + 1 =
            (p (σ.symm (Fin.cast hβD k)) : ℝ) := by
          rw [Nat.cast_sub hpos]; push_cast; ring
        rw [hcast]
      rw [if_pos hfreq_eq]
      have hprod_reindex :
          (∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (emb σ k)) =
          ∏ i : Fin D, modeAmp c₀ ((slotList β).get (Fin.cast hβD.symm (σ i))).val (p i - 1) := by
        refine Finset.prod_bij (fun k _ => σ.symm (Fin.cast hβD k))
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ _ k₂ _ h => Fin.cast_injective _ (σ.symm.injective h))
          (fun i _ => ⟨Fin.cast hβD.symm (σ i), Finset.mem_univ _, by simp⟩)
          (fun k _ => ?_)
        simp [emb]
      rw [hprod_reindex]
      simp_rw [fun i : Fin D => hamp_split ((slotList β).get (Fin.cast hβD.symm (σ i))).val
        (p i) (hp_prime i).one_lt.le, hp_eq]
      rw [Finset.prod_mul_distrib]
    · intro f hf
      rw [if_neg]
      intro heq
      apply hf
      have hsum_eq : ∑ k : Fin (slotList β).length, (((f k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) =
          ∑ i : Fin D, ((p i : ℝ) ^ ((3 : ℝ) / 2)) := by
        have h1 : c₀ * ∑ k : Fin (slotList β).length, (((f k + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) =
            c₀ * ∑ i : Fin D, ((p i : ℝ) ^ ((3 : ℝ) / 2)) := by
          simpa [ω, lam0, Finset.mul_sum] using heq
        exact mul_left_cancel₀ hc₀.ne' h1
      obtain ⟨_, τ, hτ⟩ := sum_pow_three_halves_eq_primes p hp_inj hp_prime
        (fun k => f k + 1) (fun _ => Nat.succ_le_succ (Nat.zero_le _)) hsum_eq
      let σ : Equiv.Perm (Fin D) := ((finCongr hβD).symm.trans τ).symm
      refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
      ext k
      have hk := hτ k
      have hcast_eq : σ.symm (Fin.cast hβD k) = τ k := by
        simp [σ]
      dsimp only [emb]
      rw [hcast_eq, ← hk]
      omega
  have hF_eval_zero : (∏ i : Fin D, common (p i)) * MvPolynomial.eval x F_sym = 0 := by
    rw [← hzero]
    rw [show MvPolynomial.eval x F_sym =
        ∑ β ∈ M_top.attach,
          (c β.1 * ∏ j : Fin (r + 1), (A j) ^ (β.1 j)) *
            ∑ σ : Equiv.Perm (Fin D),
              ∏ i : Fin D, (x i) ^
                (((slotList β.1).get (Fin.cast (Finset.mem_filter.mp β.2).2.symm (σ i))).val) by
      simp only [F_sym, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]]
    rw [Finset.mul_sum]
    have hsplit_M : (∑ β ∈ M, (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
        (∑' f : Fin (slotList β).length → ℕ,
          if (∑ k : Fin (slotList β).length, ω (f k)) = lam0
          then ∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)
          else 0)) =
      ∑ β ∈ M_top, (c β * ∏ j : Fin (r + 1), (A j) ^ (β j)) *
        (∑' f : Fin (slotList β).length → ℕ,
          if (∑ k : Fin (slotList β).length, ω (f k)) = lam0
          then ∏ k : Fin (slotList β).length, modeAmp c₀ ((slotList β).get k).val (f k)
          else 0) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun β => (slotList β).length = D) M)]
      intro β hβM hβnot
      have hne : (slotList β).length ≠ D := fun h => hβnot (Finset.mem_filter.mpr ⟨hβM, h⟩)
      rw [htsum_not_top β hβM hne, mul_zero]
    rw [hsplit_M, ← Finset.sum_attach M_top]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [htsum_top β.1 β.2]
    ring
  exact hx_eval ((mul_eq_zero.mp hF_eval_zero).resolve_left hcommon_ne)
theorem G_mode_bdd {c₀ : ℝ} (hc₀ : 0 < c₀) (A : ℕ → ℂ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖A j * ∑' m : ℕ,
        (((m + 1 : ℝ) ^ ((3 * (j : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
          Complex.I * ((c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ))‖ ≤ C := by
  refine ⟨‖A j‖ * (∑' m : ℕ, ‖modeAmp c₀ j m‖) + 1, by
    have hnn : 0 ≤ ∑' m : ℕ, ‖modeAmp c₀ j m‖ := tsum_nonneg fun _ => norm_nonneg _
    positivity, fun T _ => ?_⟩
  rw [norm_mul]
  have hsum := summable_norm_modeAmp hc₀ j
  have hterm : ∀ m : ℕ,
      ‖(((m + 1 : ℝ) ^ ((3 * (j : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
          Complex.I * ((c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ))‖ = ‖modeAmp c₀ j m‖ := by
    intro m
    unfold modeAmp
    rw [Complex.exp_add, ← mul_assoc, norm_mul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsum_T : Summable (fun m : ℕ =>
      ‖(((m + 1 : ℝ) ^ ((3 * (j : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
          Complex.I * ((c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ))‖) :=
    hsum.congr fun m => (hterm m).symm
  have hle : ‖∑' m : ℕ,
      (((m + 1 : ℝ) ^ ((3 * (j : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
        Complex.I * ((c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ))‖ ≤
      ∑' m : ℕ, ‖modeAmp c₀ j m‖ := by
    calc ‖∑' m : ℕ, _‖ ≤ ∑' m : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_T
      _ = ∑' m : ℕ, ‖modeAmp c₀ j m‖ := by simp_rw [hterm]
  nlinarith [norm_nonneg (A j)]
end OMA.Mo252570.Alg
end
section
namespace OMA.Mo252570.Poisson
open scoped Real
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
noncomputable def f_fun (j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-(n : ℂ) ^ 3) ^ j * Complex.exp (-z * (n : ℂ) ^ 3)
noncomputable def I_int (j : ℕ) (k : ℤ) (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (-(x : ℂ) ^ 3) ^ j * Complex.exp (-z * (x : ℂ) ^ 3 - 2 * π * Complex.I * (k : ℂ) * (x : ℂ))
private noncomputable def g_fn (j : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (-(x : ℂ) ^ 3) ^ j * Complex.exp (-z * (x : ℂ) ^ 3)
private noncomputable def g_deriv1 (j : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  match j with
  | 0 => (-3 * z * (x : ℂ) ^ 2) * Complex.exp (-z * (x : ℂ) ^ 3)
  | j' + 1 =>
    ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) +
     (-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2)) * Complex.exp (-z * (x : ℂ) ^ 3)
private noncomputable def g_deriv2 (j : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  match j with
  | 0 => (-6 * z * (x : ℂ) + 9 * z ^ 2 * (x : ℂ) ^ 4) * Complex.exp (-z * (x : ℂ) ^ 3)
  | j' + 1 =>
    ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * ((3 * j' + 2 : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 1) +
     ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) +
       (-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2)) * (-3 * z * (x : ℂ) ^ 2) +
     ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) * (-3 * z * (x : ℂ) ^ 2) +
       (-(x : ℂ) ^ 3) ^ (j' + 1) * (-6 * z * (x : ℂ)))) * Complex.exp (-z * (x : ℂ) ^ 3)
private lemma hasDerivAt_cexp_neg_cube (z : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ) ^ 3))
      ((-3 * z * (x : ℂ) ^ 2) * Complex.exp (-z * (x : ℂ) ^ 3)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 3) (3 * (x : ℂ) ^ 2) x :=
    (h1.pow 3).congr_deriv (by norm_num)
  have hm : HasDerivAt (fun t : ℝ => -z * (t : ℂ) ^ 3) (-z * (3 * (x : ℂ) ^ 2)) x :=
    h3.const_mul (-z)
  have he := hm.cexp
  convert he using 1
  ring
private lemma hasDerivAt_neg_cube_pow (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (-(t : ℂ) ^ 3) ^ j)
      (match j with
       | 0 => 0
       | j' + 1 => (-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2)) x := by
  cases j with
  | zero => simpa using hasDerivAt_const x (1 : ℂ)
  | succ j' =>
    have hfun : (fun t : ℝ => (-(t : ℂ) ^ 3) ^ (j' + 1)) =
        (fun t : ℝ => (-1 : ℂ) ^ (j' + 1) * (t : ℂ) ^ (3 * (j' + 1))) := by
      ext t
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (3 * (j' + 1)))
        (((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * (j' + 1) - 1) * 1) x :=
      h1.pow (3 * (j' + 1))
    have hsub : 3 * (j' + 1) - 1 = 3 * j' + 2 := by omega
    rw [hsub, mul_one] at hp
    simpa [mul_assoc] using hp.const_mul ((-1 : ℂ) ^ (j' + 1))
private lemma hasDerivAt_g_fn (j : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (g_fn j z) (g_deriv1 j z x) x := by
  unfold g_fn g_deriv1
  cases j with
  | zero =>
    simpa using hasDerivAt_cexp_neg_cube z x
  | succ j' =>
    have h1 := (hasDerivAt_neg_cube_pow (j' + 1) x).mul (hasDerivAt_cexp_neg_cube z x)
    exact h1.congr_deriv (by dsimp only; ring)
private lemma hasDerivAt_g_deriv1 (j : ℕ) (z : ℂ) (x : ℝ) :
    HasDerivAt (g_deriv1 j z) (g_deriv2 j z x) x := by
  unfold g_deriv1 g_deriv2
  have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have he := hasDerivAt_cexp_neg_cube z x
  cases j with
  | zero =>
    have h1 : HasDerivAt (fun t : ℝ => -3 * z * (t : ℂ) ^ 2) (-3 * z * (2 * (x : ℂ))) x :=
      ((hx.pow 2).const_mul (-3 * z)).congr_deriv (by simp)
    exact (h1.mul he).congr_deriv (by ring)
  | succ j' =>
    have ha : HasDerivAt (fun t : ℝ => (-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (t : ℂ) ^ (3 * j' + 2))
        ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (((3 * j' + 2 : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 1))) x := by
      have hp := hx.pow (3 * j' + 2)
      have hsub : 3 * j' + 2 - 1 = 3 * j' + 1 := by omega
      rw [hsub, mul_one] at hp
      exact hp.const_mul _
    have hb1 := hasDerivAt_neg_cube_pow (j' + 1) x
    dsimp only at hb1
    have hb2 : HasDerivAt (fun t : ℝ => -3 * z * (t : ℂ) ^ 2) (-3 * z * (2 * (x : ℂ))) x :=
      ((hx.pow 2).const_mul (-3 * z)).congr_deriv (by simp)
    have hb := hb1.mul hb2
    have hsum := ha.add hb
    exact (hsum.mul he).congr_deriv (by dsimp only [Pi.add_apply, Pi.mul_apply]; ring)
private lemma g_deriv1_zero (j : ℕ) (z : ℂ) : g_deriv1 j z 0 = 0 := by
  unfold g_deriv1
  cases j <;> simp
private lemma re_neg_z_cube (z : ℂ) (x : ℝ) : (-z * (x : ℂ) ^ 3).re = -z.re * x ^ 3 := by
  have : (x : ℂ) ^ 3 = ((x ^ 3 : ℝ) : ℂ) := by norm_cast
  rw [this, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
private lemma norm_exp_neg_z_cube_osc (z : ℂ) (k : ℤ) (x : ℝ) :
    ‖Complex.exp (-z * (x : ℂ) ^ 3 - 2 * π * Complex.I * (k : ℂ) * (x : ℂ))‖ =
      Real.exp (-z.re * x ^ 3) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (-z * (x : ℂ) ^ 3 - 2 * π * Complex.I * (k : ℂ) * (x : ℂ)).re =
      (-z * (x : ℂ) ^ 3).re - (2 * π * Complex.I * (k : ℂ) * (x : ℂ)).re :=
    Complex.sub_re _ _
  have h2 : (2 * π * Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
    have : 2 * π * Complex.I * (k : ℂ) * (x : ℂ) =
        Complex.I * (((2 * π * (k : ℝ) * x : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  rw [h1, h2, sub_zero, re_neg_z_cube]
private lemma integrableOn_pow_mul_exp_neg_cube (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-a * x ^ 3)) (Set.Ioi 0) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hlim : Tendsto (fun x : ℝ => x ^ m * Real.exp (-(a / 2) * x)) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => ((a / 2) * x) ^ m * Real.exp (-((a / 2) * x))) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        (Filter.Tendsto.const_mul_atTop ha2 tendsto_id)
    have h2 : Tendsto (fun x : ℝ => (1 / (a / 2) ^ m) * (((a / 2) * x) ^ m * Real.exp (-((a / 2) * x))))
        atTop (nhds 0) := by simpa using h1.const_mul (1 / (a / 2) ^ m)
    refine h2.congr fun x => ?_
    have hne : (a / 2) ^ m ≠ 0 := pow_ne_zero m ha2.ne'
    rw [mul_pow, neg_mul]
    field_simp [hne]
  have hev : ∀ᶠ x in atTop, x ^ m * Real.exp (-(a / 2) * x) < 1 :=
    (hlim.eventually (gt_mem_nhds zero_lt_one))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  let R₀ : ℝ := max R 0
  let B : ℝ := max 1 (R₀ ^ m)
  have hB_bound : ∀ x : ℝ, 0 ≤ x → x ^ m * Real.exp (-(a / 2) * x) ≤ B := by
    intro x hx0
    by_cases hxR : R₀ ≤ x
    · have h1 : R ≤ x := le_trans (le_max_left R 0) hxR
      exact le_trans (le_of_lt (hR x h1)) (le_max_left 1 (R₀ ^ m))
    · push Not at hxR
      have hexp1 : Real.exp (-(a / 2) * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hpow : x ^ m ≤ R₀ ^ m := pow_le_pow_left₀ hx0 (le_of_lt hxR) m
      calc x ^ m * Real.exp (-(a / 2) * x) ≤ R₀ ^ m * 1 :=
            mul_le_mul hpow hexp1 (Real.exp_pos _).le (pow_nonneg (le_max_right R 0) m)
        _ = R₀ ^ m := mul_one _
        _ ≤ B := le_max_right 1 (R₀ ^ m)
  have hint_exp : IntegrableOn (fun x : ℝ => (Real.exp a * B) * Real.exp (-(a / 2) * x)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul (Real.exp a * B)
  refine hint_exp.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_of_nonneg (by positivity)]
  have hcube : x ≤ x ^ 3 + 1 := by
    by_cases h1 : x ≤ 1
    · nlinarith [pow_nonneg hx0 3]
    · push Not at h1
      have : x ^ 2 ≥ 1 := by nlinarith
      nlinarith
  have hexp : Real.exp (-a * x ^ 3) ≤ Real.exp a * (Real.exp (-(a / 2) * x) * Real.exp (-(a / 2) * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc x ^ m * Real.exp (-a * x ^ 3)
      ≤ x ^ m * (Real.exp a * (Real.exp (-(a / 2) * x) * Real.exp (-(a / 2) * x))) := by gcongr
    _ = Real.exp a * (x ^ m * Real.exp (-(a / 2) * x)) * Real.exp (-(a / 2) * x) := by ring
    _ ≤ Real.exp a * B * Real.exp (-(a / 2) * x) := by gcongr; exact hB_bound x hx0
    _ = (Real.exp a * B) * Real.exp (-(a / 2) * x) := by ring
private lemma tendsto_pow_mul_exp_neg_cube (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ m * Real.exp (-a * x ^ 3)) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.exp a * (x ^ m * Real.exp (-a * x))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => (a * x) ^ m * Real.exp (-(a * x))) atTop (nhds 0) := by
      have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
      have hmul : Tendsto (fun x : ℝ => a * x) atTop atTop :=
        Filter.Tendsto.const_mul_atTop ha tendsto_id
      exact hbase.comp hmul
    have h2 : Tendsto (fun x : ℝ => (Real.exp a / a ^ m) * ((a * x) ^ m * Real.exp (-(a * x))))
        atTop (nhds 0) := by simpa using h1.const_mul (Real.exp a / a ^ m)
    refine h2.congr fun x => ?_
    have ha_ne : a ^ m ≠ 0 := pow_ne_zero m ha.ne'
    rw [mul_pow, neg_mul]
    field_simp [ha_ne]
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hcube : x ≤ x ^ 3 + 1 := by
    have : 1 ≤ x ^ 2 := by nlinarith
    nlinarith
  have hexp : Real.exp (-a * x ^ 3) ≤ Real.exp a * Real.exp (-a * x) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc x ^ m * Real.exp (-a * x ^ 3) ≤ x ^ m * (Real.exp a * Real.exp (-a * x)) := by gcongr
    _ = Real.exp a * (x ^ m * Real.exp (-a * x)) := by ring
private lemma integrableOn_g_fn_osc (j : ℕ) (k : ℤ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => g_fn j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)))
      (Set.Ioi 0) := by
  have hcont : Continuous (fun x : ℝ => g_fn j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))) := by
    unfold g_fn; fun_prop
  refine (integrableOn_pow_mul_exp_neg_cube (3 * j) hz).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  unfold g_fn
  have hexp_eq : -z * (x : ℂ) ^ 3 + -2 * π * Complex.I * (k : ℂ) * (x : ℂ) =
      -z * (x : ℂ) ^ 3 - 2 * π * Complex.I * (k : ℂ) * (x : ℂ) := by ring
  rw [mul_assoc, ← Complex.exp_add, hexp_eq, norm_mul, norm_pow, norm_neg, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx), ← pow_mul, norm_exp_neg_z_cube_osc]
private lemma integrableOn_g_deriv1_osc (j : ℕ) (k : ℤ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => g_deriv1 j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)))
      (Set.Ioi 0) := by
  have hcont : Continuous (fun x : ℝ => g_deriv1 j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))) := by
    unfold g_deriv1; cases j <;> fun_prop
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    have : (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
      have h1 : -2 * π * Complex.I * (k : ℂ) * (x : ℂ) =
          Complex.I * (((-2 * π * (k : ℝ) * x : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rw [this, Real.exp_zero]
  cases j with
  | zero =>
    refine ((integrableOn_pow_mul_exp_neg_cube 2 hz).const_mul (3 * ‖z‖)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold g_deriv1
    rw [norm_mul, hexp_norm, mul_one, norm_mul, norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx),
      Complex.norm_exp, re_neg_z_cube]
    ring_nf; exact le_rfl
  | succ j' =>
    let C1 : ℝ := (3 * (j' + 1) : ℕ)
    let C2 : ℝ := 3 * ‖z‖
    have hint : IntegrableOn (fun x : ℝ =>
        C1 * (x ^ (3 * j' + 2) * Real.exp (-z.re * x ^ 3)) +
        C2 * (x ^ (3 * (j' + 1) + 2) * Real.exp (-z.re * x ^ 3))) (Set.Ioi 0) :=
      ((integrableOn_pow_mul_exp_neg_cube (3 * j' + 2) hz).const_mul C1).add
        ((integrableOn_pow_mul_exp_neg_cube (3 * (j' + 1) + 2) hz).const_mul C2)
    refine hint.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold g_deriv1
    rw [norm_mul, hexp_norm, mul_one, norm_mul, Complex.norm_exp, re_neg_z_cube]
    have htri := norm_add_le
      ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2))
      ((-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2))
    have h1 : ‖(-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2)‖ =
        C1 * x ^ (3 * j' + 2) := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx)]
    have h2 : ‖(-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2)‖ =
        C2 * x ^ (3 * (j' + 1) + 2) := by
      rw [norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx),
        ← pow_mul, pow_add]
      dsimp only [C2]; ring
    rw [h1, h2] at htri
    calc ‖_‖ * Real.exp (-z.re * x ^ 3)
        ≤ (C1 * x ^ (3 * j' + 2) + C2 * x ^ (3 * (j' + 1) + 2)) * Real.exp (-z.re * x ^ 3) := by
          gcongr
      _ = _ := by ring
private lemma integrableOn_g_deriv2_norm (j : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => ‖g_deriv2 j z x‖) (Set.Ioi 0) := by
  have hcont : Continuous (fun x : ℝ => ‖g_deriv2 j z x‖) := by
    unfold g_deriv2; cases j <;> fun_prop
  cases j with
  | zero =>
    have hint : IntegrableOn (fun x : ℝ =>
        (6 * ‖z‖) * (x ^ 1 * Real.exp (-z.re * x ^ 3)) +
        (9 * ‖z‖ ^ 2) * (x ^ 4 * Real.exp (-z.re * x ^ 3))) (Set.Ioi 0) :=
      ((integrableOn_pow_mul_exp_neg_cube 1 hz).const_mul _).add
        ((integrableOn_pow_mul_exp_neg_cube 4 hz).const_mul _)
    refine hint.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    unfold g_deriv2
    rw [norm_mul, Complex.norm_exp, re_neg_z_cube]
    have htri := norm_add_le (-6 * z * (x : ℂ)) (9 * z ^ 2 * (x : ℂ) ^ 4)
    have h1 : ‖-6 * z * (x : ℂ)‖ = 6 * ‖z‖ * x ^ 1 := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hx), pow_one]
    have h2 : ‖9 * z ^ 2 * (x : ℂ) ^ 4‖ = 9 * ‖z‖ ^ 2 * x ^ 4 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hx)]
    rw [h1, h2] at htri
    calc ‖-6 * z * (x : ℂ) + 9 * z ^ 2 * (x : ℂ) ^ 4‖ * Real.exp (-z.re * x ^ 3)
        ≤ (6 * ‖z‖ * x ^ 1 + 9 * ‖z‖ ^ 2 * x ^ 4) * Real.exp (-z.re * x ^ 3) := by gcongr
      _ = 6 * ‖z‖ * (x ^ 1 * Real.exp (-z.re * x ^ 3)) +
          9 * ‖z‖ ^ 2 * (x ^ 4 * Real.exp (-z.re * x ^ 3)) := by ring
  | succ j' =>
    let A1 : ℝ := (3 * (j' + 1) : ℕ) * (3 * j' + 2 : ℕ)
    let A2 : ℝ := 2 * (3 * (j' + 1) : ℕ) * (3 * ‖z‖) + 6 * ‖z‖
    let A3 : ℝ := 9 * ‖z‖ ^ 2
    have hint : IntegrableOn (fun x : ℝ =>
        A1 * (x ^ (3 * j' + 1) * Real.exp (-z.re * x ^ 3)) +
        A2 * (x ^ (3 * j' + 4) * Real.exp (-z.re * x ^ 3)) +
        A3 * (x ^ (3 * j' + 7) * Real.exp (-z.re * x ^ 3))) (Set.Ioi 0) :=
      (((integrableOn_pow_mul_exp_neg_cube (3 * j' + 1) hz).const_mul A1).add
        ((integrableOn_pow_mul_exp_neg_cube (3 * j' + 4) hz).const_mul A2)).add
        ((integrableOn_pow_mul_exp_neg_cube (3 * j' + 7) hz).const_mul A3)
    refine hint.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    unfold g_deriv2
    rw [norm_mul, Complex.norm_exp, re_neg_z_cube]
    have hxnn : 0 ≤ x := le_of_lt hx
    have hn1 : ‖(-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * ((3 * j' + 2 : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 1)‖ =
        A1 * x ^ (3 * j' + 1) := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hxnn]
    have hn2 : ‖((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2)) * (-3 * z * (x : ℂ) ^ 2)‖ =
        (3 * (j' + 1) : ℕ) * (3 * ‖z‖) * x ^ (3 * j' + 4) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, Complex.norm_natCast, norm_neg, Complex.norm_ofNat, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hxnn]
      have hpow : x ^ (3 * j' + 2) * x ^ 2 = x ^ (3 * j' + 4) := by rw [← pow_add]
      calc ((3 * (j' + 1) : ℕ) : ℝ) * x ^ (3 * j' + 2) * (3 * ‖z‖ * x ^ 2)
          = ((3 * (j' + 1) : ℕ) : ℝ) * (3 * ‖z‖) * (x ^ (3 * j' + 2) * x ^ 2) := by ring
        _ = ((3 * (j' + 1) : ℕ) : ℝ) * (3 * ‖z‖) * x ^ (3 * j' + 4) := by rw [hpow]
    have hn3 : ‖((-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2)) * (-3 * z * (x : ℂ) ^ 2)‖ =
        A3 * x ^ (3 * j' + 7) := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hxnn, ← pow_mul]
      have hpow : x ^ (3 * (j' + 1)) * x ^ 2 * x ^ 2 = x ^ (3 * j' + 7) := by
        rw [← pow_add, ← pow_add]
        have : 3 * (j' + 1) + 2 + 2 = 3 * j' + 7 := by omega
        rw [this]
      dsimp only [A3]
      calc x ^ (3 * (j' + 1)) * (3 * ‖z‖ * x ^ 2) * (3 * ‖z‖ * x ^ 2)
          = 9 * ‖z‖ ^ 2 * (x ^ (3 * (j' + 1)) * x ^ 2 * x ^ 2) := by ring
        _ = 9 * ‖z‖ ^ 2 * x ^ (3 * j' + 7) := by rw [hpow]
    have hn4 : ‖(-(x : ℂ) ^ 3) ^ (j' + 1) * (-6 * z * (x : ℂ))‖ = 6 * ‖z‖ * x ^ (3 * j' + 4) := by
      rw [norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hxnn, ← pow_mul]
      have hpow : x ^ (3 * (j' + 1)) * x = x ^ (3 * j' + 4) := by
        rw [← pow_succ]
        have : 3 * (j' + 1) + 1 = 3 * j' + 4 := by omega
        rw [this]
      calc x ^ (3 * (j' + 1)) * (6 * ‖z‖ * x) = 6 * ‖z‖ * (x ^ (3 * (j' + 1)) * x) := by ring
        _ = 6 * ‖z‖ * x ^ (3 * j' + 4) := by rw [hpow]
    have htri : ‖(-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * ((3 * j' + 2 : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 1) +
        ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) +
          (-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2)) * (-3 * z * (x : ℂ) ^ 2) +
        ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) * (-3 * z * (x : ℂ) ^ 2) +
          (-(x : ℂ) ^ 3) ^ (j' + 1) * (-6 * z * (x : ℂ)))‖ ≤
        A1 * x ^ (3 * j' + 1) + A2 * x ^ (3 * j' + 4) + A3 * x ^ (3 * j' + 7) := by
      rw [add_mul]
      dsimp only [A2]
      linarith [hn1, hn2, hn3, hn4,
        norm_add_le ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * ((3 * j' + 2 : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 1) +
          ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) * (-3 * z * (x : ℂ) ^ 2) +
            (-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2) * (-3 * z * (x : ℂ) ^ 2)))
          ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) * (-3 * z * (x : ℂ) ^ 2) +
            (-(x : ℂ) ^ 3) ^ (j' + 1) * (-6 * z * (x : ℂ))),
        norm_add_le ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * ((3 * j' + 2 : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 1))
          ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) * (-3 * z * (x : ℂ) ^ 2) +
            (-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2) * (-3 * z * (x : ℂ) ^ 2)),
        norm_add_le ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) * (-3 * z * (x : ℂ) ^ 2))
          ((-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2) * (-3 * z * (x : ℂ) ^ 2)),
        norm_add_le ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) * (-3 * z * (x : ℂ) ^ 2))
          ((-(x : ℂ) ^ 3) ^ (j' + 1) * (-6 * z * (x : ℂ)))]
    calc _ * Real.exp (-z.re * x ^ 3)
        ≤ (A1 * x ^ (3 * j' + 1) + A2 * x ^ (3 * j' + 4) + A3 * x ^ (3 * j' + 7)) * Real.exp (-z.re * x ^ 3) := by
          gcongr
      _ = A1 * (x ^ (3 * j' + 1) * Real.exp (-z.re * x ^ 3)) +
          A2 * (x ^ (3 * j' + 4) * Real.exp (-z.re * x ^ 3)) +
          A3 * (x ^ (3 * j' + 7) * Real.exp (-z.re * x ^ 3)) := by ring
private lemma tendsto_g_fn_zero (j : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun x : ℝ => ‖g_fn j z x‖) atTop (nhds 0) := by
  have h := tendsto_pow_mul_exp_neg_cube (3 * j) hz
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  unfold g_fn
  rw [norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx,
    ← pow_mul, Complex.norm_exp, re_neg_z_cube]
private lemma tendsto_g_deriv1_zero (j : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun x : ℝ => ‖g_deriv1 j z x‖) atTop (nhds 0) := by
  cases j with
  | zero =>
    have h := (tendsto_pow_mul_exp_neg_cube 2 hz).const_mul (3 * ‖z‖)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    unfold g_deriv1
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hx, Complex.norm_exp, re_neg_z_cube]
    ring
  | succ j' =>
    have h1 := ((tendsto_pow_mul_exp_neg_cube (3 * j' + 2) hz).const_mul ((3 * (j' + 1) : ℕ) : ℝ)).add
      ((tendsto_pow_mul_exp_neg_cube (3 * (j' + 1) + 2) hz).const_mul (3 * ‖z‖))
    rw [mul_zero, mul_zero, add_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    unfold g_deriv1
    rw [norm_mul, Complex.norm_exp, re_neg_z_cube]
    have htri := norm_add_le
      ((-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2))
      ((-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2))
    have ha : ‖(-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2)‖ =
        ((3 * (j' + 1) : ℕ) : ℝ) * x ^ (3 * j' + 2) := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx]
    have hb : ‖(-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2)‖ =
        3 * ‖z‖ * x ^ (3 * (j' + 1) + 2) := by
      rw [norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx, ← pow_mul, pow_add]
      ring
    rw [ha, hb] at htri
    calc ‖(-1 : ℂ) ^ (j' + 1) * ((3 * (j' + 1) : ℕ) : ℂ) * (x : ℂ) ^ (3 * j' + 2) +
            (-(x : ℂ) ^ 3) ^ (j' + 1) * (-3 * z * (x : ℂ) ^ 2)‖ * Real.exp (-z.re * x ^ 3)
        ≤ (((3 * (j' + 1) : ℕ) : ℝ) * x ^ (3 * j' + 2) + 3 * ‖z‖ * x ^ (3 * (j' + 1) + 2)) *
            Real.exp (-z.re * x ^ 3) := by gcongr
      _ = ((3 * (j' + 1) : ℕ) : ℝ) * (x ^ (3 * j' + 2) * Real.exp (-z.re * x ^ 3)) +
          3 * ‖z‖ * (x ^ (3 * (j' + 1) + 2) * Real.exp (-z.re * x ^ 3)) := by ring
private lemma I_int_ibp_eq (j : ℕ) {k : ℤ} (hk : k ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    I_int j k z + (if j = 0 then (Complex.I / (2 * π * (k : ℂ))) else 0) =
      (1 / (-2 * π * Complex.I * (k : ℂ)) ^ 2) *
        ∫ x in Set.Ioi (0 : ℝ), g_deriv2 j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) := by
  let ω : ℂ := -2 * π * Complex.I * (k : ℂ)
  have hω_ne : ω ≠ 0 := by
    dsimp only [ω]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) (by exact_mod_cast hk)
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (ω * (x : ℂ))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    have : (ω * (x : ℂ)).re = 0 := by
      have h1 : ω * (x : ℂ) = Complex.I * (((-2 * π * (k : ℝ) * x : ℝ) : ℂ)) := by
        dsimp only [ω]; push_cast; ring
      rw [h1, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
    rw [this, Real.exp_zero]
  have hderiv1 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => g_fn j z t * Complex.exp (ω * (t : ℂ)))
        ((g_deriv1 j z x + ω * g_fn j z x) * Complex.exp (ω * (x : ℂ))) x := by
    intro x _
    have h1 := hasDerivAt_g_fn j z x
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)))
        (ω * Complex.exp (ω * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) (ω * 1) x :=
        Complex.ofRealCLM.hasDerivAt.const_mul ω
      simpa [mul_comm] using hlin.cexp
    exact (h1.mul h2).congr_deriv (by ring)
  have hint_g : IntegrableOn (fun x : ℝ => g_fn j z x * Complex.exp (ω * (x : ℂ))) (Set.Ioi 0) :=
    integrableOn_g_fn_osc j k hz
  have hint_g1 : IntegrableOn (fun x : ℝ => g_deriv1 j z x * Complex.exp (ω * (x : ℂ))) (Set.Ioi 0) :=
    integrableOn_g_deriv1_osc j k hz
  have hint_sum1 : IntegrableOn (fun x : ℝ => (g_deriv1 j z x + ω * g_fn j z x) * Complex.exp (ω * (x : ℂ)))
      (Set.Ioi 0) := by
    have : (fun x : ℝ => (g_deriv1 j z x + ω * g_fn j z x) * Complex.exp (ω * (x : ℂ))) =
        (fun x : ℝ => g_deriv1 j z x * Complex.exp (ω * (x : ℂ)) +
          ω * (g_fn j z x * Complex.exp (ω * (x : ℂ)))) := by ext x; ring
    rw [this]
    exact hint_g1.add (hint_g.const_mul ω)
  have htend1 : Tendsto (fun x : ℝ => g_fn j z x * Complex.exp (ω * (x : ℂ))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_mul, hexp_norm] using tendsto_g_fn_zero j hz
  have hftc1 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv1 hint_sum1 htend1
  have hI_eq : I_int j k z = ∫ x in Set.Ioi (0 : ℝ), g_fn j z x * Complex.exp (ω * (x : ℂ)) := by
    unfold I_int g_fn
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [mul_assoc ((-(x : ℂ) ^ 3) ^ j), ← Complex.exp_add]
    congr 2
    dsimp only [ω]
    ring
  have hsum1_split : ∫ x in Set.Ioi (0 : ℝ), (g_deriv1 j z x + ω * g_fn j z x) * Complex.exp (ω * (x : ℂ)) =
      (∫ x in Set.Ioi (0 : ℝ), g_deriv1 j z x * Complex.exp (ω * (x : ℂ))) +
      ω * ∫ x in Set.Ioi (0 : ℝ), g_fn j z x * Complex.exp (ω * (x : ℂ)) := by
    have : (fun x : ℝ => (g_deriv1 j z x + ω * g_fn j z x) * Complex.exp (ω * (x : ℂ))) =
        (fun x : ℝ => g_deriv1 j z x * Complex.exp (ω * (x : ℂ)) +
          ω * (g_fn j z x * Complex.exp (ω * (x : ℂ)))) := by ext x; ring
    rw [this, integral_add hint_g1 (hint_g.const_mul ω), integral_const_mul]
  rw [hsum1_split, ← hI_eq, zero_sub] at hftc1
  have hderiv2 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => g_deriv1 j z t * Complex.exp (ω * (t : ℂ)))
        ((g_deriv2 j z x + ω * g_deriv1 j z x) * Complex.exp (ω * (x : ℂ))) x := by
    intro x _
    have h1 := hasDerivAt_g_deriv1 j z x
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)))
        (ω * Complex.exp (ω * (x : ℂ))) x := by
      have hlin : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) (ω * 1) x :=
        Complex.ofRealCLM.hasDerivAt.const_mul ω
      simpa [mul_comm] using hlin.cexp
    exact (h1.mul h2).congr_deriv (by ring)
  have hint_g2 : IntegrableOn (fun x : ℝ => g_deriv2 j z x * Complex.exp (ω * (x : ℂ))) (Set.Ioi 0) := by
    have hcont : Continuous (fun x : ℝ => g_deriv2 j z x * Complex.exp (ω * (x : ℂ))) := by
      unfold g_deriv2; cases j <;> fun_prop
    refine (integrableOn_g_deriv2_norm j hz).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul, hexp_norm, mul_one]
  have hint_sum2 : IntegrableOn (fun x : ℝ => (g_deriv2 j z x + ω * g_deriv1 j z x) * Complex.exp (ω * (x : ℂ)))
      (Set.Ioi 0) := by
    have : (fun x : ℝ => (g_deriv2 j z x + ω * g_deriv1 j z x) * Complex.exp (ω * (x : ℂ))) =
        (fun x : ℝ => g_deriv2 j z x * Complex.exp (ω * (x : ℂ)) +
          ω * (g_deriv1 j z x * Complex.exp (ω * (x : ℂ)))) := by ext x; ring
    rw [this]
    exact hint_g2.add (hint_g1.const_mul ω)
  have htend2 : Tendsto (fun x : ℝ => g_deriv1 j z x * Complex.exp (ω * (x : ℂ))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_mul, hexp_norm] using tendsto_g_deriv1_zero j hz
  have hftc2 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv2 hint_sum2 htend2
  have hsum2_split : ∫ x in Set.Ioi (0 : ℝ), (g_deriv2 j z x + ω * g_deriv1 j z x) * Complex.exp (ω * (x : ℂ)) =
      (∫ x in Set.Ioi (0 : ℝ), g_deriv2 j z x * Complex.exp (ω * (x : ℂ))) +
      ω * ∫ x in Set.Ioi (0 : ℝ), g_deriv1 j z x * Complex.exp (ω * (x : ℂ)) := by
    have : (fun x : ℝ => (g_deriv2 j z x + ω * g_deriv1 j z x) * Complex.exp (ω * (x : ℂ))) =
        (fun x : ℝ => g_deriv2 j z x * Complex.exp (ω * (x : ℂ)) +
          ω * (g_deriv1 j z x * Complex.exp (ω * (x : ℂ)))) := by ext x; ring
    rw [this, integral_add hint_g2 (hint_g1.const_mul ω), integral_const_mul]
  rw [hsum2_split, g_deriv1_zero, zero_mul, sub_zero] at hftc2
  have hg0 : g_fn j z 0 * Complex.exp (ω * ((0 : ℝ) : ℂ)) = if j = 0 then 1 else 0 := by
    unfold g_fn; cases j <;> simp
  rw [hg0] at hftc1
  have hcorr : (if j = 0 then (Complex.I / (2 * π * (k : ℂ))) else 0) =
      (if j = 0 then (1 : ℂ) else 0) / ω := by
    split_ifs
    · dsimp only [ω]
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      field_simp [hpi, hk', Complex.I_ne_zero]
      simp only [Complex.I_sq]
    · simp
  rw [hcorr]
  have hI1 : ∫ x in Set.Ioi (0 : ℝ), g_deriv1 j z x * Complex.exp (ω * (x : ℂ)) =
      -(∫ x in Set.Ioi (0 : ℝ), g_deriv2 j z x * Complex.exp (ω * (x : ℂ))) / ω := by
    field_simp [hω_ne]
    linear_combination hftc2
  have hI0 : I_int j k z + (if j = 0 then (1 : ℂ) else 0) / ω =
      -(∫ x in Set.Ioi (0 : ℝ), g_deriv1 j z x * Complex.exp (ω * (x : ℂ))) / ω := by
    field_simp [hω_ne]
    linear_combination hftc1
  rw [hI0, hI1]
  have hgoal_rew : (1 / (-2 * π * Complex.I * (k : ℂ)) ^ 2) *
      ∫ x in Set.Ioi (0 : ℝ), g_deriv2 j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) =
      (1 / ω ^ 2) * ∫ x in Set.Ioi (0 : ℝ), g_deriv2 j z x * Complex.exp (ω * (x : ℂ)) := rfl
  rw [hgoal_rew]
  field_simp [hω_ne]
private lemma intervalIntegral_u_mul_cexp (k : ℤ) :
    ∫ u in (0 : ℝ)..1, Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ) =
      if k = 0 then (1 / 2 : ℂ) else Complex.I / (2 * π * (k : ℂ)) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, ite_true]
    have h1 := intervalIntegral.integral_ofReal (μ := volume) (a := (0 : ℝ)) (b := 1) (f := fun u : ℝ => u)
    rw [h1]
    simp [integral_id]
  · rw [if_neg hk]
    let ω : ℂ := -2 * π * Complex.I * (k : ℂ)
    have hω_ne : ω ≠ 0 := by
      dsimp only [ω]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) (by exact_mod_cast hk)
    let F : ℝ → ℂ := fun u => ((u : ℂ) / ω - 1 / ω ^ 2) * Complex.exp (ω * (u : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (ω * (u : ℂ)) * (u : ℂ)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) / ω - 1 / ω ^ 2) (1 / ω) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt.div_const ω).sub_const (1 / ω ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)))
          (ω * Complex.exp (ω * (u : ℂ))) u := by
        have hlin : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) (ω * 1) u :=
          Complex.ofRealCLM.hasDerivAt.const_mul ω
        simpa [mul_comm] using hlin.cexp
      exact (h1.mul h2).congr_deriv (by field_simp [hω_ne]; ring)
    have hcont : Continuous (fun u : ℝ => Complex.exp (ω * (u : ℂ)) * (u : ℂ)) := by fun_prop
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    have hexp1 : Complex.exp (ω * (1 : ℂ)) = 1 := by
      dsimp only [ω]
      have : -2 * π * Complex.I * (k : ℂ) * (1 : ℂ) = (-k : ℤ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    have hF1 : F 1 = 1 / ω - 1 / ω ^ 2 := by dsimp only [F]; rw [Complex.ofReal_one, hexp1, mul_one]
    have hF0 : F 0 = -(1 / ω ^ 2) := by dsimp only [F]; simp
    have hrew : (∫ u in (0 : ℝ)..1, Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * (u : ℂ)) =
        F 1 - F 0 := hint
    rw [hrew, hF1, hF0]
    have hsub : (1 / ω - 1 / ω ^ 2) - -(1 / ω ^ 2) = 1 / ω := by ring
    rw [hsub]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    dsimp only [ω]
    field_simp [hpi, hk', Complex.I_ne_zero]
    simp only [Complex.I_sq]
private lemma summable_int_const_div_sq (C : ℝ) : Summable (fun k : ℤ => C / (k : ℝ) ^ 2) := by
  have hint : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simp, by simp⟩
  have hmul := hint.mul_left C
  refine hmul.congr fun k => ?_
  ring
private lemma tsum_int_split (c : ℤ → ℂ) (hc : Summable c) :
    (∑' k : ℤ, c k) = c 0 + ∑' m : ℕ, (c (m + 1 : ℤ) + c (-(m + 1 : ℤ))) := by
  let s : Set ℤ := {k : ℤ | 0 ≤ k}
  have hsplit := Summable.tsum_add_tsum_compl (s := s) (hc.subtype s) (hc.subtype sᶜ)
  let ePos : ℕ ≃ s :=
    { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
      invFun := fun x => x.1.toNat
      left_inv := fun n => by simp
      right_inv := fun x => Subtype.ext (Int.toNat_of_nonneg x.2) }
  let eNeg : ℕ ≃ (sᶜ : Set ℤ) :=
    { toFun := fun n => ⟨-((n : ℤ) + 1), by show ¬ (0 : ℤ) ≤ -((n : ℤ) + 1); omega⟩
      invFun := fun x => (-x.1 - 1).toNat
      left_inv := fun n => by dsimp only; omega
      right_inv := fun x => Subtype.ext (by
        have hx : ¬ (0 : ℤ) ≤ x.1 := x.2
        dsimp only
        omega) }
  have hpos_eq : (∑' x : s, c x.1) = ∑' n : ℕ, c (n : ℤ) :=
    (ePos.tsum_eq (fun x : s => c x.1)).symm
  have hneg_eq : (∑' x : (sᶜ : Set ℤ), c x.1) = ∑' n : ℕ, c (-((n : ℤ) + 1)) :=
    (eNeg.tsum_eq (fun x : (sᶜ : Set ℤ) => c x.1)).symm
  have hsum_inl : Summable (fun n : ℕ => c (n : ℤ)) :=
    hc.comp_injective Int.ofNat_injective
  have hsum_inr : Summable (fun n : ℕ => c (-((n : ℤ) + 1))) :=
    hc.comp_injective (fun a b h => by omega)
  have hsum_pos : Summable (fun m : ℕ => c ((m : ℤ) + 1)) :=
    hc.comp_injective (fun a b h => by omega)
  have hshift0 : (∑' n : ℕ, c (n : ℤ)) = c 0 + ∑' m : ℕ, c ((m : ℤ) + 1) := by
    have := hsum_inl.tsum_eq_zero_add
    simpa [Nat.cast_add, Nat.cast_one] using this
  rw [← hsplit, hpos_eq, hneg_eq, hshift0, add_assoc, ← hsum_pos.tsum_add hsum_inr]
private lemma norm_fourierCoeff_I_int_le (j : ℕ) {k : ℤ} (hk : k ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    ‖I_int j k z + (if j = 0 then Complex.I / (2 * π * (k : ℂ)) else 0)‖ ≤
      ((∫ x in Set.Ioi (0 : ℝ), ‖g_deriv2 j z x‖) / (4 * π ^ 2)) / (k : ℝ) ^ 2 := by
  let M2 : ℝ := ∫ x in Set.Ioi (0 : ℝ), ‖g_deriv2 j z x‖
  rw [I_int_ibp_eq j hk hz, norm_mul]
  have hω_norm : ‖(1 : ℂ) / (-2 * π * Complex.I * (k : ℂ)) ^ 2‖ =
      1 / (4 * π ^ 2 * (k : ℝ) ^ 2) := by
    rw [norm_div, norm_one, norm_pow, norm_mul, norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow, mul_pow, sq_abs]
    ring
  have hint_le : ‖∫ x in Set.Ioi (0 : ℝ),
        g_deriv2 j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))‖ ≤ M2 := by
    calc ‖∫ x in Set.Ioi (0 : ℝ), _‖
        ≤ ∫ x in Set.Ioi (0 : ℝ), ‖g_deriv2 j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = M2 := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          rw [norm_mul, Complex.norm_exp]
          have : (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
            have h1 : -2 * π * Complex.I * (k : ℂ) * (x : ℂ) =
                Complex.I * (((-2 * π * (k : ℝ) * x : ℝ) : ℂ)) := by push_cast; ring
            rw [h1, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
          rw [this, Real.exp_zero, mul_one]
  rw [hω_norm]
  calc (1 / (4 * π ^ 2 * (k : ℝ) ^ 2)) * ‖∫ x in Set.Ioi (0 : ℝ), _‖
      ≤ (1 / (4 * π ^ 2 * (k : ℝ) ^ 2)) * M2 := by gcongr
    _ = (M2 / (4 * π ^ 2)) / (k : ℝ) ^ 2 := by ring
theorem poisson_sum_f_fun (j : ℕ) (z : ℂ) (hz : 0 < z.re) :
    f_fun j z =
      (if j = 0 then (1 / 2 : ℂ) else 0) +
      I_int j 0 z +
      ∑' m : ℕ, (I_int j (m + 1 : ℤ) z + I_int j (-(m + 1 : ℤ)) z) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let H_raw : ℝ → ℂ := fun u => ∑' n : ℕ, g_fn j z ((n : ℝ) + u)
  let H_adj : ℝ → ℂ := fun u => H_raw u + (if j = 0 then (u : ℂ) else 0)
  have hbound_n : ∀ (n : ℕ) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      ‖g_fn j z ((n : ℝ) + u)‖ ≤ ((n + 1 : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ) ^ 3) := by
    intro n u hu
    unfold g_fn
    have hnu_nn : 0 ≤ (n : ℝ) + u := by linarith [hu.1]
    have hnu_le : (n : ℝ) + u ≤ (n : ℝ) + 1 := by linarith [hu.2]
    rw [norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnu_nn,
      ← pow_mul, Complex.norm_exp, re_neg_z_cube]
    have h1 : ((n : ℝ) + u) ^ (3 * j) ≤ ((n : ℝ) + 1) ^ (3 * j) :=
      pow_le_pow_left₀ hnu_nn hnu_le (3 * j)
    have h2 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + u) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith [hu.1]) 3
    have h3 : Real.exp (-z.re * ((n : ℝ) + u) ^ 3) ≤ Real.exp (-z.re * (n : ℝ) ^ 3) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
  have hsum_bound : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ) ^ 3)) := by
    have hq : ‖Real.exp (-z.re)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 * j)) * (Real.exp (-z.re)) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one (3 * j) hq
    have hshift : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (3 * j)) * (Real.exp (-z.re)) ^ (n + 1)) :=
      h1.comp_injective (Nat.succ_injective)
    have hmul := hshift.mul_right (Real.exp z.re)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hmul
    have hexp_eq : (Real.exp (-z.re)) ^ (n + 1) * Real.exp z.re = Real.exp (-z.re * (n : ℝ)) := by
      rw [pow_succ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
        ← Real.exp_nat_mul]
      congr 1; ring
    have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : n ≤ n ^ 3 := by
        cases n with
        | zero => simp
        | succ m =>
          have h1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
          nlinarith
      exact_mod_cast this
    have hexp_le : Real.exp (-z.re * (n : ℝ) ^ 3) ≤ Real.exp (-z.re * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ((n + 1 : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ) ^ 3)
        ≤ ((n + 1 : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ)) := by gcongr
      _ = (((n + 1 : ℕ) : ℝ) ^ (3 * j)) * (Real.exp (-z.re)) ^ (n + 1) * Real.exp z.re := by
          push_cast; rw [mul_assoc, hexp_eq]
  have hcont_raw : ContinuousOn H_raw (Set.Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcts : Continuous (fun u : Set.Icc (0 : ℝ) 1 => ∑' n : ℕ, g_fn j z ((n : ℝ) + u.1)) :=
      continuous_tsum (fun n => by unfold g_fn; fun_prop) hsum_bound (fun n u => hbound_n n u.1 u.2)
    exact hcts
  have hcont_adj : ContinuousOn H_adj (Set.Icc 0 1) := by
    dsimp only [H_adj]
    refine hcont_raw.add ?_
    split_ifs
    · exact Complex.continuous_ofReal.continuousOn
    · exact continuousOn_const
  have hH0 : H_adj 0 = f_fun j z := by
    dsimp only [H_adj, H_raw, f_fun, g_fn]
    simp
  have hH1 : H_adj 1 = f_fun j z := by
    have hsum0 : Summable (fun n : ℕ => g_fn j z (n : ℝ)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_bound
      simpa using hbound_n n 0 ⟨le_rfl, zero_le_one⟩
    have hshift : H_raw 1 = (∑' n : ℕ, g_fn j z (n : ℝ)) - g_fn j z 0 := by
      dsimp only [H_raw]
      have hts := hsum0.tsum_eq_zero_add
      rw [Nat.cast_zero] at hts
      have h1 : (∑' n : ℕ, g_fn j z ((n : ℝ) + 1)) = ∑' n : ℕ, g_fn j z ((n + 1 : ℕ) : ℝ) := by
        congr 1; ext n; push_cast; rfl
      rw [h1]
      linear_combination -hts
    have hg0 : g_fn j z 0 = if j = 0 then 1 else 0 := by unfold g_fn; cases j <;> simp
    have hf_eq : (∑' n : ℕ, g_fn j z (n : ℝ)) = f_fun j z := by unfold f_fun g_fn; rfl
    dsimp only [H_adj]
    rw [hshift, hg0, hf_eq]
    split_ifs <;> simp
  let F_circ : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 H_adj,
      AddCircle.liftIco_continuous (by rw [zero_add, hH0, hH1]) (by simpa using hcont_adj)⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff F_circ k =
      I_int j k z + (if j = 0 then (if k = 0 then (1 / 2 : ℂ) else Complex.I / (2 * π * (k : ℂ))) else 0) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral F_circ k 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    have hcongr : ∫ u in (0 : ℝ)..1, (fourier (-k) (u : AddCircle (1 : ℝ))) • F_circ (u : AddCircle (1 : ℝ)) =
        ∫ u in (0 : ℝ)..1, Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * H_adj u := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      rw [← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
      have hlift : F_circ (u : AddCircle (1 : ℝ)) = H_adj u := by
        change AddCircle.liftIco 1 0 H_adj (u : AddCircle (1 : ℝ)) = H_adj u
        exact AddCircle.liftIco_coe_apply (by simpa using hu)
      rw [hlift, smul_eq_mul, fourier_coe_apply]
      congr 2
      push_cast
      ring
    rw [hcongr]
    have hint_raw : IntervalIntegrable (fun u : ℝ =>
        Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * H_raw u) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (by fun_prop : Continuous (fun u : ℝ =>
        Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)))).continuousOn.mul hcont_raw
    have hint_lin : IntervalIntegrable (fun u : ℝ =>
        Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * (if j = 0 then (u : ℂ) else 0)) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      split_ifs <;> fun_prop
    have hsplit : (∫ u in (0 : ℝ)..1, Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * H_adj u) =
        (∫ u in (0 : ℝ)..1, Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * H_raw u) +
        (∫ u in (0 : ℝ)..1, Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * (if j = 0 then (u : ℂ) else 0)) := by
      simp_rw [H_adj, mul_add]
      exact intervalIntegral.integral_add hint_raw hint_lin
    rw [hsplit]
    congr 1
    · -- Compute ∫_0^1 exp(-2πi k u) * H_raw u du = I_int j k z
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hswap : (∫ u in Set.Ioc (0 : ℝ) 1,
            Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * H_raw u) =
          ∑' n : ℕ, ∫ u in Set.Ioc (0 : ℝ) 1,
            Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * g_fn j z ((n : ℝ) + u) := by
        have hrew : (fun u : ℝ => Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * H_raw u) =
            (fun u : ℝ => ∑' n : ℕ, Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) *
              g_fn j z ((n : ℝ) + u)) := by
          ext u; dsimp only [H_raw]; rw [← tsum_mul_left]
        rw [hrew]
        refine integral_tsum (fun n => (by unfold g_fn; fun_prop : Continuous _).aestronglyMeasurable) ?_
        have hbound_int : ∀ n : ℕ,
            ∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) *
              g_fn j z ((n : ℝ) + u)‖ₑ ≤
            ENNReal.ofReal (((n + 1 : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ) ^ 3)) := by
          intro n
          have hle : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
              ‖Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * g_fn j z ((n : ℝ) + u)‖ₑ ≤
              ENNReal.ofReal (((n + 1 : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ) ^ 3)) := by
            intro u hu
            rw [← ofReal_norm]
            apply ENNReal.ofReal_le_ofReal
            rw [norm_mul, Complex.norm_exp]
            have hre0 : (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)).re = 0 := by
              have : -2 * π * Complex.I * (k : ℂ) * (u : ℂ) =
                  Complex.I * (((-2 * π * (k : ℝ) * u : ℝ) : ℂ)) := by push_cast; ring
              rw [this, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
            rw [hre0, Real.exp_zero, one_mul]
            exact hbound_n n u ⟨le_of_lt hu.1, hu.2⟩
          calc ∫⁻ u in Set.Ioc (0 : ℝ) 1, _
              ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1,
                  ENNReal.ofReal (((n + 1 : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ) ^ 3)) :=
                setLIntegral_mono' measurableSet_Ioc hle
            _ = ENNReal.ofReal (((n + 1 : ℝ) ^ (3 * j)) * Real.exp (-z.re * (n : ℝ) ^ 3)) := by
                simp [Real.volume_Ioc]
        refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound_int) ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_bound]
        exact ENNReal.ofReal_lt_top
      rw [hswap]
      have hshift_int : ∀ n : ℕ,
          (∫ u in Set.Ioc (0 : ℝ) 1,
            Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * g_fn j z ((n : ℝ) + u)) =
          ∫ x in Set.Ioc (n : ℝ) ((n : ℝ) + 1),
            g_fn j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) := by
        intro n
        have hper : ∀ u : ℝ,
            Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) =
            Complex.exp (-2 * π * Complex.I * (k : ℂ) * (((n : ℝ) + u : ℝ) : ℂ)) := by
          intro u
          have hexp_n : Complex.exp (-2 * π * Complex.I * (k : ℂ) * (n : ℂ)) = 1 := by
            have : -2 * π * Complex.I * (k : ℂ) * (n : ℂ) =
                ((-k * (n : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
            rw [this]
            exact Complex.exp_int_mul_two_pi_mul_I (-k * (n : ℤ))
          have hadd : -2 * π * Complex.I * (k : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) =
              -2 * π * Complex.I * (k : ℂ) * (n : ℂ) +
              -2 * π * Complex.I * (k : ℂ) * (u : ℂ) := by push_cast; ring
          rw [hadd, Complex.exp_add, hexp_n, one_mul]
        have h1 : (∫ u in Set.Ioc (0 : ℝ) 1,
              Complex.exp (-2 * π * Complex.I * (k : ℂ) * (u : ℂ)) * g_fn j z ((n : ℝ) + u)) =
            ∫ u in Set.Ioc (0 : ℝ) 1,
              g_fn j z ((n : ℝ) + u) * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (((n : ℝ) + u : ℝ) : ℂ)) :=
          setIntegral_congr_fun measurableSet_Ioc fun u _ => by rw [hper u, mul_comm]
        rw [h1]
        rw [← intervalIntegral.integral_of_le zero_le_one,
            ← intervalIntegral.integral_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)]
        simpa [add_zero] using intervalIntegral.integral_comp_add_left
          (fun x : ℝ => g_fn j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)))
          (n : ℝ) (a := (0 : ℝ)) (b := 1)
      simp_rw [hshift_int]
      have hunion : (⋃ n : ℕ, Set.Ioc (n : ℝ) ((n : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro ⟨n, hn, _⟩; linarith [Nat.cast_nonneg (α := ℝ) n]
        · intro hx
          refine ⟨Nat.ceil x - 1, ?_, ?_⟩
          · have hpos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
            have hcast : ((Nat.ceil x - 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 1 := by
              rw [Nat.cast_sub hpos, Nat.cast_one]
            rw [hcast]
            have hlt := Nat.lt_ceil.mp (show Nat.ceil x - 1 < Nat.ceil x by omega)
            rw [hcast] at hlt
            exact hlt
          · have hpos : 1 ≤ Nat.ceil x := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
            have hcast : ((Nat.ceil x - 1 : ℕ) : ℝ) + 1 = (Nat.ceil x : ℝ) := by
              rw [Nat.cast_sub hpos, Nat.cast_one]; ring
            rw [hcast]
            exact Nat.le_ceil x
      have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => Set.Ioc (n : ℝ) ((n : ℝ) + 1)) := by
        intro a b hab
        rw [Function.onFun, Set.disjoint_left]
        intro x hxa hxb
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hxa.2, hxb.1]
        · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [hxb.2, hxa.1]
      have hI_eq : I_int j k z =
          ∫ x in Set.Ioi (0 : ℝ), g_fn j z x * Complex.exp (-2 * π * Complex.I * (k : ℂ) * (x : ℂ)) := by
        unfold I_int g_fn
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        rw [mul_assoc ((-(x : ℂ) ^ 3) ^ j), ← Complex.exp_add]
        congr 2; ring
      rw [hI_eq, ← hunion]
      exact (MeasureTheory.integral_iUnion (fun _ => measurableSet_Ioc) hdisj
        (by rw [hunion]; exact integrableOn_g_fn_osc j k hz)).symm
    · -- Second integral: linear correction if j = 0
      by_cases hj : j = 0
      · simp only [hj, ite_true]
        simpa [one_div] using intervalIntegral_u_mul_cexp k
      · simp [hj]
  have hsum_fc : Summable (fourierCoeff F_circ) := by
    let M2 : ℝ := ∫ x in Set.Ioi (0 : ℝ), ‖g_deriv2 j z x‖
    have h0_sum : Summable (fun k : ℤ => if k = 0 then ‖fourierCoeff F_circ 0‖ else 0) :=
      summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun k hk => by
        rw [Finset.mem_singleton] at hk; simp [hk]
    have hmaj : Summable (fun k : ℤ =>
        (M2 / (4 * π ^ 2)) / (k : ℝ) ^ 2 + (if k = 0 then ‖fourierCoeff F_circ 0‖ else 0)) :=
      (summable_int_const_div_sq (M2 / (4 * π ^ 2))).add h0_sum
    refine Summable.of_norm_bounded hmaj fun k => ?_
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk, add_zero, hcoeff k, if_neg hk]
      exact norm_fourierCoeff_I_int_le j hk hz
  have hhasSum := hasSum_fourier_series_of_summable (f := F_circ) hsum_fc
  have hhasSum0 := (ContinuousMap.evalCLM ℂ (0 : AddCircle (1 : ℝ))).hasSum hhasSum
  have hval0 : (ContinuousMap.evalCLM ℂ (0 : AddCircle (1 : ℝ))) F_circ = f_fun j z := by
    change AddCircle.liftIco 1 0 H_adj (0 : AddCircle (1 : ℝ)) = f_fun j z
    have h0 : (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := rfl
    rw [h0, AddCircle.liftIco_coe_apply (by simp), hH0]
  have hterm0 : ∀ k : ℤ,
      (ContinuousMap.evalCLM ℂ (0 : AddCircle (1 : ℝ))) (fourierCoeff F_circ k • fourier k) =
        fourierCoeff F_circ k := by
    intro k
    change fourierCoeff F_circ k * fourier k (0 : AddCircle (1 : ℝ)) = fourierCoeff F_circ k
    simp [fourier_apply]
  simp_rw [hterm0] at hhasSum0
  rw [hval0] at hhasSum0
  have htsum_eq : f_fun j z = fourierCoeff F_circ 0 +
      ∑' m : ℕ, (fourierCoeff F_circ (m + 1 : ℤ) + fourierCoeff F_circ (-(m + 1 : ℤ))) := by
    rw [← hhasSum0.tsum_eq]
    exact tsum_int_split (fourierCoeff F_circ) hsum_fc
  rw [htsum_eq, hcoeff 0]
  simp only [ite_true]
  have hpair : ∀ m : ℕ,
      fourierCoeff F_circ (m + 1 : ℤ) + fourierCoeff F_circ (-(m + 1 : ℤ)) =
        I_int j (m + 1 : ℤ) z + I_int j (-(m + 1 : ℤ)) z := by
    intro m
    have hm1 : (m + 1 : ℤ) ≠ 0 := by omega
    have hm2 : (-(m + 1 : ℤ)) ≠ 0 := by omega
    rw [hcoeff (m + 1 : ℤ), hcoeff (-(m + 1 : ℤ)), if_neg hm1, if_neg hm2]
    split_ifs
    · have hneg : 2 * π * ((-(m + 1 : ℤ) : ℤ) : ℂ) = -(2 * π * (((m + 1 : ℤ) : ℤ) : ℂ)) := by
        push_cast; ring
      rw [hneg, div_neg]
      ring
    · ring
  simp_rw [hpair]
  ring
end OMA.Mo252570.Poisson
end
section
namespace OMA.Mo252570.Saddle
open Real (sqrt cos sin arctan)
open scoped Real
noncomputable def zT (T : ℝ) : ℂ :=
  ((T ^ 3 : ℝ)⁻¹ : ℂ) + Complex.I * ((T ^ 2 : ℝ)⁻¹ : ℂ)
noncomputable def I_int (j : ℕ) (k : ℤ) (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (-(x : ℂ) ^ 3) ^ j * Complex.exp (-z * (x : ℂ) ^ 3 - 2 * π * Complex.I * (k : ℂ) * (x : ℂ))
noncomputable def c₀ : ℝ :=
  (4 * π / 3) * sqrt (2 * π / 3)
theorem c₀_pos : 0 < c₀ := by
  unfold c₀
  positivity
noncomputable def A_const (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * (((2 * π / 3 : ℝ) ^ ((3 * (j : ℝ) / 2 : ℝ)) : ℝ) : ℂ) *
    (((π / 6 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (π / 4 : ℝ))
theorem A_const_ne_zero (j : ℕ) : A_const j ≠ 0 := by
  unfold A_const
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (Complex.exp_ne_zero _)
  · exact pow_ne_zero j (by norm_num)
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
noncomputable def G_mode (j : ℕ) (T : ℝ) : ℂ :=
  A_const j * ∑' m : ℕ,
    (((m + 1 : ℝ) ^ ((3 * (j : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((-(c₀ / 2 * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
      Complex.I * ((c₀ * (m + 1 : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ))
private noncomputable def δT (T : ℝ) : ℝ := arctan T⁻¹
private noncomputable def vRay : ℂ := Complex.exp (-Complex.I * (π / 4 : ℝ))
private lemma zT_re (T : ℝ) : (zT T).re = (T ^ 3)⁻¹ := by
  rw [zT, ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
private lemma zT_im (T : ℝ) : (zT T).im = (T ^ 2)⁻¹ := by
  rw [zT, ← Complex.ofReal_inv, ← Complex.ofReal_inv, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring
private lemma norm_zT_eq (T : ℝ) (hT : 0 < T) :
    ‖zT T‖ = (T ^ 2)⁻¹ * sqrt (1 + T⁻¹ ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, zT_re, zT_im]
  have h1 : (T ^ 3)⁻¹ * (T ^ 3)⁻¹ + (T ^ 2)⁻¹ * (T ^ 2)⁻¹ =
      ((T ^ 2)⁻¹) ^ 2 * (1 + T⁻¹ ^ 2) := by
    field_simp
    ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
private lemma norm_zT_pos (T : ℝ) (hT : 0 < T) : 0 < ‖zT T‖ := by
  rw [norm_zT_eq T hT]
  positivity
private lemma norm_zT_ge (T : ℝ) (hT : 0 < T) : (T ^ 2)⁻¹ ≤ ‖zT T‖ := by
  rw [norm_zT_eq T hT]
  have h1 : (1 : ℝ) ≤ sqrt (1 + T⁻¹ ^ 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg T⁻¹])
  nlinarith [inv_pos.mpr (pow_pos hT 2)]
private lemma norm_zT_le (T : ℝ) (hT : 1 ≤ T) : ‖zT T‖ ≤ 2 * (T ^ 2)⁻¹ := by
  rw [norm_zT_eq T (by linarith)]
  have hT1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT
  have hT0 : 0 ≤ T⁻¹ := by positivity
  have hsq : T⁻¹ ^ 2 ≤ 1 := by nlinarith
  have h1 : sqrt (1 + T⁻¹ ^ 2) ≤ 2 := by
    calc sqrt (1 + T⁻¹ ^ 2) ≤ sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by norm_num
  nlinarith [inv_pos.mpr (pow_pos (by linarith : 0 < T) 2)]
private lemma δT_pos (T : ℝ) (hT : 0 < T) : 0 < δT T :=
  Real.arctan_pos.mpr (inv_pos.mpr hT)
private lemma δT_le_inv (T : ℝ) (hT : 0 < T) : δT T ≤ T⁻¹ := by
  have hx : 0 ≤ T⁻¹ := by positivity
  have hcont : Continuous (fun t : ℝ => 1 / (1 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have hftc : ∫ t in (0 : ℝ)..T⁻¹, (1 / (1 + t ^ 2)) = arctan T⁻¹ - arctan 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => Real.hasDerivAt_arctan t)
      (hcont.intervalIntegrable 0 T⁻¹)
  rw [Real.arctan_zero, sub_zero] at hftc
  rw [δT, ← hftc]
  have hle : ∫ t in (0 : ℝ)..T⁻¹, (1 / (1 + t ^ 2)) ≤ ∫ _ in (0 : ℝ)..T⁻¹, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hx (hcont.intervalIntegrable 0 T⁻¹)
      intervalIntegrable_const (fun t _ => ?_)
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  simpa using hle
private lemma δT_lt_pi_div_six (T : ℝ) (hT : 10 ≤ T) : δT T < π / 6 := by
  have h1 : δT T ≤ T⁻¹ := δT_le_inv T (by linarith)
  have h2 : T⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hT
  have h3 : (3 : ℝ) < π := Real.pi_gt_three
  linarith
private lemma zT_polar (T : ℝ) (hT : 0 < T) :
    zT T = (‖zT T‖ : ℂ) * Complex.exp (Complex.I * ((π / 2 - δT T : ℝ) : ℂ)) := by
  have hcomm : Complex.I * ((π / 2 - δT T : ℝ) : ℂ) =
      ((π / 2 - δT T : ℝ) : ℂ) * Complex.I := mul_comm _ _
  apply Complex.ext
  · rw [zT_re, hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub, δT, Real.sin_arctan, norm_zT_eq T hT]
    have hsq : 0 < sqrt (1 + T⁻¹ ^ 2) := by positivity
    field_simp
  · rw [zT_im, hcomm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two_sub, δT, Real.cos_arctan, norm_zT_eq T hT]
    have hsq : 0 < sqrt (1 + T⁻¹ ^ 2) := by positivity
    field_simp
private lemma vRay_eq :
    vRay = ((sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((sqrt 2 / 2 : ℝ) : ℂ) := by
  unfold vRay
  have h : -Complex.I * ((π / 4 : ℝ) : ℂ) = (((-(π / 4) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring
private lemma norm_vRay : ‖vRay‖ = 1 := by
  unfold vRay
  have h : -Complex.I * ((π / 4 : ℝ) : ℂ) = (((-(π / 4) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
private lemma vRay_sq : vRay ^ 2 = -Complex.I := by
  unfold vRay
  rw [← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (-Complex.I * ((π / 4 : ℝ) : ℂ)) =
      (((-(π / 2) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp
private lemma vRay_cube :
    vRay ^ 3 = -((sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((sqrt 2 / 2 : ℝ) : ℂ) := by
  have h : vRay ^ 3 = vRay ^ 2 * vRay := by ring
  rw [h, vRay_sq, vRay_eq]
  ring_nf
  simp only [Complex.I_sq]
  ring
private lemma re_zT_mul_vRay_cube (T : ℝ) :
    (zT T * vRay ^ 3).re = (sqrt 2 / 2) * ((T ^ 2)⁻¹ - (T ^ 3)⁻¹) := by
  rw [vRay_cube, Complex.mul_re, zT_re, zT_im]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.neg_im, Complex.mul_im]
  ring
private lemma re_zT_mul_vRay_cube_ge (T : ℝ) (hT : 10 ≤ T) :
    (1 / 2 : ℝ) * (T ^ 2)⁻¹ ≤ (zT T * vRay ^ 3).re := by
  rw [re_zT_mul_vRay_cube]
  have hTpos : 0 < T := by linarith
  have h1 : (T ^ 3)⁻¹ ≤ (1 / 10 : ℝ) * (T ^ 2)⁻¹ := by
    have : (T ^ 3)⁻¹ = T⁻¹ * (T ^ 2)⁻¹ := by field_simp
    rw [this]
    have hinv : T⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hT
    nlinarith [inv_pos.mpr (pow_pos hTpos 2)]
  have hsq2 : (1.4 : ℝ) ≤ sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith [inv_pos.mpr (pow_pos hTpos 2)]
private lemma re_zT_mul_exp_three_I_ge (T θ : ℝ) (hT : 10 ≤ T)
    (hθ1 : -(π / 4) ≤ θ) (hθ2 : θ ≤ 0) :
    (T ^ 3)⁻¹ ≤ (zT T * Complex.exp (3 * Complex.I * (θ : ℂ))).re := by
  have hexp : 3 * Complex.I * (θ : ℂ) = (((3 * θ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [hexp, Complex.mul_re, zT_re, zT_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hTpos : 0 < T := by linarith
  have hT23 : (T ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (pow_pos hTpos 3) (pow_pos hTpos 2)]
    nlinarith
  by_cases hmid : -(π / 2) ≤ 3 * θ
  · have hcos : 0 ≤ cos (3 * θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨hmid, by linarith⟩
    have hsin : sin (3 * θ) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos])
    have hsum : 1 ≤ cos (3 * θ) - sin (3 * θ) := by
      have hsq : cos (3 * θ) ^ 2 + sin (3 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      nlinarith
    have hmul : (T ^ 3)⁻¹ * (-sin (3 * θ)) ≤ (T ^ 2)⁻¹ * (-sin (3 * θ)) :=
      mul_le_mul_of_nonneg_right hT23 (by linarith)
    nlinarith [inv_pos.mpr (pow_pos hTpos 3)]
  · push Not at hmid
    have hcos : -1 ≤ cos (3 * θ) := Real.neg_one_le_cos _
    have hsin : sin (3 * θ) ≤ -(sqrt 2 / 2) := by
      have h1 : 3 * θ + π ∈ Set.Icc (π / 4) (π / 2) := by
        constructor <;> linarith
      have h2 : sin (π / 4) ≤ sin (3 * θ + π) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1.2 h1.1
      rw [Real.sin_add_pi, Real.sin_pi_div_four] at h2
      linarith
    have hsq2 : (1.4 : ℝ) ≤ sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h10 : 10 * (T ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
      have : (T ^ 2)⁻¹ = T * (T ^ 3)⁻¹ := by field_simp
      rw [this]
      nlinarith [inv_pos.mpr (pow_pos hTpos 3)]
    nlinarith [inv_pos.mpr (pow_pos hTpos 3)]
private lemma pow_mul_exp_cubic_le (a P Q : ℝ) (ha : 0 < a) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 0 ≤ u →
      u ^ n * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u) ≤ D * Real.exp (-u) := by
  let R : ℝ := max 1 ((P + Q + (n : ℝ) + 1) / a)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : (P + Q + (n : ℝ) + 1) / a ≤ R := le_max_right _ _
  have hRpos : 0 < R := by linarith
  refine ⟨max 1 (R ^ n * Real.exp (P * R ^ 2 + Q * R + R)), by positivity, fun u hu => ?_⟩
  by_cases hRu : R ≤ u
  · have hu1 : 1 ≤ u := le_trans hR1 hRu
    have haR : P + Q + (n : ℝ) + 1 ≤ a * R := by
      have := (div_le_iff₀ ha).mp hR2
      linarith
    have hcub : P * u ^ 2 + (Q + (n : ℝ) + 1) * u ≤ a * u ^ 3 := by
      have hu_le_sq : u ≤ u ^ 2 := by nlinarith
      have hQpos : 0 ≤ Q + (n : ℝ) + 1 := by positivity
      have h1 : P * u ^ 2 + (Q + (n : ℝ) + 1) * u ≤ (P + Q + (n : ℝ) + 1) * u ^ 2 := by
        have := mul_le_mul_of_nonneg_left hu_le_sq hQpos
        linarith
      have h2 : (P + Q + (n : ℝ) + 1) * u ^ 2 ≤ a * R * u ^ 2 :=
        mul_le_mul_of_nonneg_right haR (sq_nonneg u)
      have h3 : a * R * u ^ 2 ≤ a * u ^ 3 := by
        have : a * u ^ 3 = a * u * u ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRu (le_of_lt ha)) (sq_nonneg u)
      linarith
    have hexp_le : Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u) ≤
        Real.exp (-(n : ℝ) * u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hpow_le : u ^ n * Real.exp (-(n : ℝ) * u) ≤ 1 := by
      have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h2 : u ^ n ≤ (Real.exp u) ^ n := pow_le_pow_left₀ hu h1 n
      rw [← Real.exp_nat_mul] at h2
      calc u ^ n * Real.exp (-(n : ℝ) * u)
          ≤ Real.exp ((n : ℝ) * u) * Real.exp (-(n : ℝ) * u) :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
        _ = Real.exp 0 := by rw [← Real.exp_add]; ring_nf
        _ = 1 := Real.exp_zero
    calc u ^ n * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)
        ≤ u ^ n * (Real.exp (-(n : ℝ) * u) * Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hu n)
      _ = (u ^ n * Real.exp (-(n : ℝ) * u)) * Real.exp (-u) := by ring
      _ ≤ 1 * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _))
      _ ≤ max 1 (R ^ n * Real.exp (P * R ^ 2 + Q * R + R)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))
  · push Not at hRu
    have hpow : u ^ n ≤ R ^ n := pow_le_pow_left₀ hu (le_of_lt hRu) n
    have harg : -a * u ^ 3 + P * u ^ 2 + Q * u ≤ P * R ^ 2 + Q * R + R - u := by
      have h1 : 0 ≤ a * u ^ 3 := by positivity
      have h2 : P * u ^ 2 ≤ P * R ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) (le_of_lt hRu)) hP
      have h3 : Q * u ≤ Q * R := mul_le_mul_of_nonneg_left (le_of_lt hRu) hQ
      linarith
    calc u ^ n * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)
        ≤ R ^ n * Real.exp (P * R ^ 2 + Q * R + R - u) :=
          mul_le_mul hpow (Real.exp_le_exp.mpr harg) (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_of_lt hRpos) n)
      _ = (R ^ n * Real.exp (P * R ^ 2 + Q * R + R)) * Real.exp (-u) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ max 1 (R ^ n * Real.exp (P * R ^ 2 + Q * R + R)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))
private lemma integrableOn_pow_mul_exp_cubic (a P Q : ℝ) (ha : 0 < a) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (n : ℕ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨D, _, hD⟩ := pow_mul_exp_cubic_le a P Q ha hP hQ n
  have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => D * Real.exp (-1 * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul D
  refine hdom.mono' ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hnn : 0 ≤ u ^ n * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u) := by positivity
    rw [Real.norm_of_nonneg hnn]
    simpa [neg_one_mul] using hD u hu0
private lemma tendsto_pow_mul_exp_cubic (a P Q : ℝ) (ha : 0 < a) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (n : ℕ) :
    Filter.Tendsto (fun u : ℝ => u ^ n * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u))
      Filter.atTop (nhds 0) := by
  obtain ⟨D, _, hD⟩ := pow_mul_exp_cubic_le a P Q ha hP hQ n
  refine squeeze_zero' ?_ ?_ (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D))
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
    exact hD u hu
private lemma pow_mul_exp_neg_linear_le (a : ℝ) (ha : 0 < a) (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u ^ n * Real.exp (-a * u) ≤ ((2 / a) ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * u) := by
  have h1 : ((a / 2) * u) ^ n / (n.factorial : ℝ) ≤ Real.exp ((a / 2) * u) :=
    Real.pow_div_factorial_le_exp ((a / 2) * u) (by positivity) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h3 : (a / 2) ^ n * u ^ n ≤ (n.factorial : ℝ) * Real.exp ((a / 2) * u) := by
    rw [← mul_pow]
    exact ((div_le_iff₀ hfac).mp h1).trans_eq (mul_comm _ _)
  have h4 : u ^ n ≤ (2 / a) ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * u) := by
    calc u ^ n = ((2 / a) * (a / 2)) ^ n * u ^ n := by
            have hmul : (2 / a) * (a / 2) = 1 := by field_simp
            rw [hmul, one_pow, one_mul]
      _ = (2 / a) ^ n * ((a / 2) ^ n * u ^ n) := by rw [mul_pow, mul_assoc]
      _ ≤ (2 / a) ^ n * ((n.factorial : ℝ) * Real.exp ((a / 2) * u)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 / a) ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * u) := by ring
  have h2 : u ^ n * Real.exp (-(a / 2) * u) ≤ (2 / a) ^ n * (n.factorial : ℝ) := by
    calc u ^ n * Real.exp (-(a / 2) * u)
        ≤ ((2 / a) ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * u)) * Real.exp (-(a / 2) * u) :=
          mul_le_mul_of_nonneg_right h4 (le_of_lt (Real.exp_pos _))
      _ = (2 / a) ^ n * (n.factorial : ℝ) := by
          rw [mul_assoc, ← Real.exp_add]; simp
  calc u ^ n * Real.exp (-a * u)
      = (u ^ n * Real.exp (-(a / 2) * u)) * Real.exp (-(a / 2) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((2 / a) ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * u) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
private lemma integrableOn_pow_mul_exp_neg_linear (a : ℝ) (ha : 0 < a) (n : ℕ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-a * u)) (Set.Ioi (0 : ℝ)) := by
  have hdom : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((2 / a) ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_mul_exp_neg_linear_le a ha n u hu0
private lemma tendsto_pow_mul_exp_neg_linear (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Filter.Tendsto (fun u : ℝ => u ^ n * Real.exp (-a * u)) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun u : ℝ => ((2 / a) ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * u))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => (-(a / 2)) * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((2 / a) ^ n * (n.factorial : ℝ))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
    exact pow_mul_exp_neg_linear_le a ha n u hu
private lemma integral_pow_mul_exp_neg_complex (lam : ℂ) (hlam : 0 < lam.re) :
    ∀ n : ℕ, ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ n * Complex.exp (-lam * (u : ℂ)) =
      (n.factorial : ℂ) / lam ^ (n + 1) := by
  have hlam0 : lam ≠ 0 := fun h => by rw [h] at hlam; simp at hlam
  have hint : ∀ k : ℕ, MeasureTheory.IntegrableOn
      (fun u : ℝ => (u : ℂ) ^ k * Complex.exp (-lam * (u : ℂ))) (Set.Ioi (0 : ℝ)) := by
    intro k
    refine (integrableOn_pow_mul_exp_neg_linear lam.re hlam k).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu),
      Complex.norm_exp]
    have hre : (-lam * (u : ℂ)).re = -lam.re * u := by simp
    rw [hre]
  intro n
  induction n with
  | zero =>
    let F : ℝ → ℂ := fun u => -Complex.exp (-lam * (u : ℂ)) / lam
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt F ((u : ℂ) ^ 0 * Complex.exp (-lam * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => -lam * (x : ℂ)) (-lam) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-lam)
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-lam * (x : ℂ)))
          (Complex.exp (-lam * (u : ℂ)) * (-lam)) u := h1.cexp
      have h3 : HasDerivAt F (-(Complex.exp (-lam * (u : ℂ)) * (-lam)) / lam) u :=
        (h2.neg).div_const lam
      convert h3 using 1
      field_simp
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim := (tendsto_pow_mul_exp_neg_linear lam.re hlam 0).div_const ‖lam‖
      simp only [pow_zero, one_mul, zero_div] at hlim
      refine squeeze_zero (fun u => norm_nonneg _) (fun u => ?_) hlim
      simp only [F, norm_div, norm_neg, Complex.norm_exp]
      have hre : (-lam * (u : ℂ)).re = -lam.re * u := by simp
      rw [hre]
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint 0) htend
    rw [hftc]
    simp [F, div_eq_mul_inv]
  | succ n ih =>
    let F : ℝ → ℂ := fun u => -(u : ℂ) ^ (n + 1) * Complex.exp (-lam * (u : ℂ)) / lam
    let f' : ℝ → ℂ := fun u =>
      (u : ℂ) ^ (n + 1) * Complex.exp (-lam * (u : ℂ)) -
      (((n + 1 : ℕ) : ℂ) / lam) * ((u : ℂ) ^ n * Complex.exp (-lam * (u : ℂ)))
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (f' u) u := by
      intro u _
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (u : ℂ) ^ n) u := by
        simpa using h0.fun_pow (n + 1)
      have he : HasDerivAt (fun x : ℝ => Complex.exp (-lam * (x : ℂ)))
          (Complex.exp (-lam * (u : ℂ)) * (-lam)) u := by
        have h1 : HasDerivAt (fun x : ℝ => -lam * (x : ℂ)) (-lam) u := by
          simpa using h0.const_mul (-lam)
        exact h1.cexp
      refine ((hp.fun_neg).fun_mul he).div_const lam |>.congr_deriv ?_
      change _ = (u : ℂ) ^ (n + 1) * Complex.exp (-lam * (u : ℂ)) -
        (((n + 1 : ℕ) : ℂ) / lam) * ((u : ℂ) ^ n * Complex.exp (-lam * (u : ℂ)))
      field_simp
      ring
    have hf'int : MeasureTheory.IntegrableOn f' (Set.Ioi (0 : ℝ)) :=
      (hint (n + 1)).sub ((hint n).const_mul _)
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim := (tendsto_pow_mul_exp_neg_linear lam.re hlam (n + 1)).div_const ‖lam‖
      simp only [zero_div] at hlim
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
      simp only [F, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hu, Complex.norm_exp]
      have hre : (-lam * (u : ℂ)).re = -lam.re * u := by simp
      rw [hre]
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'int htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsub : ∫ u in Set.Ioi (0 : ℝ), f' u =
        (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (n + 1) * Complex.exp (-lam * (u : ℂ))) -
        (((n + 1 : ℕ) : ℂ) / lam) * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ n * Complex.exp (-lam * (u : ℂ)) := by
      change ∫ u in Set.Ioi (0 : ℝ),
          ((u : ℂ) ^ (n + 1) * Complex.exp (-lam * (u : ℂ)) -
            (((n + 1 : ℕ) : ℂ) / lam) * ((u : ℂ) ^ n * Complex.exp (-lam * (u : ℂ)))) = _
      rw [MeasureTheory.integral_sub (hint (n + 1)) ((hint n).const_mul _),
        MeasureTheory.integral_const_mul]
    rw [hsub] at hftc
    have heq := sub_eq_zero.mp hftc
    rw [heq, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring
private lemma taylor_rem_bound :
    ∀ (K : ℕ) (f : ℕ → ℝ → ℂ) (r M : ℝ),
      0 ≤ r → 0 ≤ M →
      (∀ k < K, ∀ t ∈ Set.Icc (0 : ℝ) r, HasDerivAt (f k) (f (k + 1) t) t) →
      ContinuousOn (f K) (Set.Icc (0 : ℝ) r) →
      (∀ t ∈ Set.Icc (0 : ℝ) r, ‖f K t‖ ≤ M) →
      ∀ t ∈ Set.Icc (0 : ℝ) r,
        ‖f 0 t - ∑ k ∈ Finset.range K, (f k 0 / (k.factorial : ℂ)) * (t : ℂ) ^ k‖ ≤
          M * t ^ K / (K.factorial : ℝ) := by
  intro K
  induction K with
  | zero =>
    intro f r M _ _ _ _ hM t ht
    simpa using hM t ht
  | succ K ih =>
    intro f r M hr hM hderiv hcont hbound t ht
    let R : ℝ → ℂ := fun s =>
      f 0 s - ∑ k ∈ Finset.range (K + 1), (f k 0 / (k.factorial : ℂ)) * (s : ℂ) ^ k
    let R' : ℝ → ℂ := fun s =>
      f 1 s - ∑ k ∈ Finset.range K, (f (k + 1) 0 / (k.factorial : ℂ)) * (s : ℂ) ^ k
    have hR0 : R 0 = 0 := by
      simp only [R, Finset.sum_range_succ']
      simp
    have hRderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt R (R' s) s := by
      intro s hs
      have hs' : s ∈ Set.Icc (0 : ℝ) r := by
        rw [Set.uIcc_of_le ht.1] at hs
        exact ⟨hs.1, le_trans hs.2 ht.2⟩
      have hsum_deriv : HasDerivAt
          (fun x : ℝ => ∑ k ∈ Finset.range (K + 1), (f k 0 / (k.factorial : ℂ)) * (x : ℂ) ^ k)
          (∑ k ∈ Finset.range K, (f (k + 1) 0 / (k.factorial : ℂ)) * (s : ℂ) ^ k) s := by
        have hrew : (fun x : ℝ => ∑ k ∈ Finset.range (K + 1),
            (f k 0 / (k.factorial : ℂ)) * (x : ℂ) ^ k) =
            (fun x : ℝ => f 0 0 + ∑ k ∈ Finset.range K,
              (f (k + 1) 0 / ((k + 1).factorial : ℂ)) * (x : ℂ) ^ (k + 1)) := by
          ext x
          rw [Finset.sum_range_succ']
          simp [add_comm]
        rw [hrew]
        have h0 : HasDerivAt (fun _ : ℝ => f 0 0) 0 s := hasDerivAt_const s _
        have hsum : HasDerivAt
            (fun x : ℝ => ∑ k ∈ Finset.range K,
              (f (k + 1) 0 / ((k + 1).factorial : ℂ)) * (x : ℂ) ^ (k + 1))
            (∑ k ∈ Finset.range K, (f (k + 1) 0 / (k.factorial : ℂ)) * (s : ℂ) ^ k) s := by
          refine HasDerivAt.fun_sum (fun k _ => ?_)
          have hp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (k + 1))
              (((k + 1 : ℕ) : ℂ) * (s : ℂ) ^ k) s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).fun_pow (k + 1)
          refine (hp.const_mul (f (k + 1) 0 / ((k + 1).factorial : ℂ))).congr_deriv ?_
          rw [Nat.factorial_succ]
          push_cast
          have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          field_simp
        simpa using h0.fun_add hsum
      exact (hderiv 0 (Nat.zero_lt_succ K) s hs').fun_sub hsum_deriv
    have hR'cont : ContinuousOn R' (Set.Icc (0 : ℝ) r) := by
      have hf1cont : ContinuousOn (f 1) (Set.Icc (0 : ℝ) r) := by
        cases K with
        | zero => exact hcont
        | succ K' =>
          exact fun s hs => (hderiv 1 (Nat.succ_lt_succ (Nat.zero_lt_succ K')) s hs).continuousAt.continuousWithinAt
      refine hf1cont.sub ?_
      exact continuousOn_finsetSum _ fun k _ => Continuous.continuousOn (by fun_prop)
    have hR'int : IntervalIntegrable R' MeasureTheory.volume 0 t :=
      (hR'cont.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hRderiv hR'int
    have hR'bound : ∀ s ∈ Set.Icc (0 : ℝ) r, ‖R' s‖ ≤ M * s ^ K / (K.factorial : ℝ) := by
      intro s hs
      exact ih (fun k => f (k + 1)) r M hr hM
        (fun k hk => hderiv (k + 1) (Nat.succ_lt_succ hk)) hcont hbound s hs
    have hnorm : ‖R t‖ ≤ ∫ s in (0 : ℝ)..t, M * s ^ K / (K.factorial : ℝ) := by
      have hRt : R t = ∫ s in (0 : ℝ)..t, R' s := by rw [hftc, hR0, sub_zero]
      rw [hRt]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ ?_
      · filter_upwards with s hs
        exact hR'bound s ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩
      · exact (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hint_val : ∫ s in (0 : ℝ)..t, M * s ^ K / (K.factorial : ℝ) =
        M * t ^ (K + 1) / ((K + 1).factorial : ℝ) := by
      have hrew : (fun s : ℝ => M * s ^ K / (K.factorial : ℝ)) =
          (fun s : ℝ => (M / (K.factorial : ℝ)) * s ^ K) := by ext s; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
      rw [zero_pow (Nat.succ_ne_zero K), sub_zero, Nat.factorial_succ]
      push_cast
      have hfac : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
      have hk1 : (K : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    simpa only [R] using hnorm.trans_eq hint_val
private lemma norm_exp_sub_taylor_le (w : ℂ) (hw : w.re ≤ 0) (K : ℕ) :
    ‖Complex.exp w - ∑ k ∈ Finset.range K, w ^ k / (k.factorial : ℂ)‖ ≤
      ‖w‖ ^ K / (K.factorial : ℝ) := by
  let f : ℕ → ℝ → ℂ := fun k t => w ^ k * Complex.exp ((t : ℂ) * w)
  have h := taylor_rem_bound K f 1 (‖w‖ ^ K) zero_le_one (by positivity)
    (fun k _ t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      refine ((h1.cexp).const_mul (w ^ k)).congr_deriv ?_
      change _ = w ^ (k + 1) * Complex.exp ((t : ℂ) * w)
      rw [pow_succ]
      ring)
    (Continuous.continuousOn (by fun_prop))
    (fun t ht => by
      simp only [f, norm_mul, norm_pow, Complex.norm_exp]
      have hre : ((t : ℂ) * w).re = t * w.re := by simp
      rw [hre]
      have hle : Real.exp (t * w.re) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hw)
      nlinarith [pow_nonneg (norm_nonneg w) K])
    1 ⟨zero_le_one, le_refl 1⟩
  simpa [f] using h
private lemma norm_exp_sub_exp_le (u w : ℂ) (A : ℝ) (hu : u.re ≤ A) (hw : w.re ≤ A) :
    ‖Complex.exp u - Complex.exp w‖ ≤ ‖u - w‖ * Real.exp A := by
  let g : ℝ → ℂ := fun t => Complex.exp (w + (t : ℂ) * (u - w))
  let g' : ℝ → ℂ := fun t => (u - w) * Complex.exp (w + (t : ℂ) * (u - w))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => w + (x : ℂ) * (u - w)) (u - w) t := by
      simpa using (hasDerivAt_const t w).fun_add
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (u - w))
    refine h1.cexp.congr_deriv ?_
    change _ = (u - w) * Complex.exp (w + (t : ℂ) * (u - w))
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have heq : Complex.exp u - Complex.exp w = ∫ t in (0 : ℝ)..1, g' t := by
    rw [hftc]; simp [g]
  rw [heq]
  have hbound : ‖∫ t in (0 : ℝ)..1, g' t‖ ≤ ∫ _ in (0 : ℝ)..1, ‖u - w‖ * Real.exp A := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => ?_) intervalIntegrable_const
    dsimp only [g']
    rw [norm_mul, Complex.norm_exp]
    have hre : (w + (t : ℂ) * (u - w)).re ≤ A := by
      have : (w + (t : ℂ) * (u - w)).re = (1 - t) * w.re + t * u.re := by
        rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_re, zero_mul, sub_zero]
        ring
      rw [this]
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      have ht0 : 0 ≤ t := le_of_lt ht.1
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
  simpa using hbound
private noncomputable def binomCoeff (α : ℝ) (k : ℕ) : ℂ :=
  (-Complex.I) ^ k * (∏ r ∈ Finset.range k, (-(α : ℂ) - (r : ℂ))) / (k.factorial : ℂ)
private lemma norm_one_sub_I_mul_cpow_sub_taylor (α : ℝ) (hα : 0 < α) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖(1 - Complex.I * (t : ℂ)) ^ (-(α : ℂ)) -
        ∑ k ∈ Finset.range K, binomCoeff α k * (t : ℂ) ^ k‖ ≤ C * t ^ K := by
  let P : ℕ → ℂ := fun k => (-Complex.I) ^ k * ∏ r ∈ Finset.range k, (-(α : ℂ) - (r : ℂ))
  let f : ℕ → ℝ → ℂ := fun k t => P k * (1 - Complex.I * (t : ℂ)) ^ (-((α + (k : ℝ) : ℝ) : ℂ))
  have hslit : ∀ t : ℝ, 1 - Complex.I * (t : ℂ) ∈ Complex.slitPlane := by
    intro t
    left
    simp
  have hnorm_ge : ∀ t : ℝ, 1 ≤ ‖1 - Complex.I * (t : ℂ)‖ := by
    intro t
    have hre : (1 - Complex.I * (t : ℂ)).re = 1 := by simp
    calc (1 : ℝ) = |(1 - Complex.I * (t : ℂ)).re| := by rw [hre]; norm_num
      _ ≤ ‖1 - Complex.I * (t : ℂ)‖ := Complex.abs_re_le_norm _
  have hnorm_cpow_le : ∀ (k : ℕ) (t : ℝ),
      ‖(1 - Complex.I * (t : ℂ)) ^ (-((α + (k : ℝ) : ℝ) : ℂ))‖ ≤ 1 := by
    intro k t
    have hne : 1 - Complex.I * (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (hslit t)
    rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp]
    have hre : (Complex.log (1 - Complex.I * (t : ℂ)) * -((α + (k : ℝ) : ℝ) : ℂ)).re =
        -(α + (k : ℝ)) * Real.log ‖1 - Complex.I * (t : ℂ)‖ := by
      rw [Complex.mul_re, Complex.log_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im]
      ring
    rw [hre]
    have hlog : 0 ≤ Real.log ‖1 - Complex.I * (t : ℂ)‖ := Real.log_nonneg (hnorm_ge t)
    exact Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ α + (k : ℝ) by positivity])
  refine ⟨(‖P K‖ + 1) / (K.factorial : ℝ), by positivity, fun t ht => ?_⟩
  have h := taylor_rem_bound K f t (‖P K‖ + 1) ht (by positivity)
    (fun k _ s _ => by
      have hlin : HasDerivAt (fun x : ℝ => 1 - Complex.I * (x : ℂ)) (-Complex.I) s := by
        simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub
          ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I)
      have hcpow : HasDerivAt (fun x : ℝ => (1 - Complex.I * (x : ℂ)) ^ (-((α + (k : ℝ) : ℝ) : ℂ)))
          (-((α + (k : ℝ) : ℝ) : ℂ) * (1 - Complex.I * (s : ℂ)) ^ (-((α + (k : ℝ) : ℝ) : ℂ) - 1) * (-Complex.I)) s := by
        exact ((Complex.hasStrictDerivAt_cpow_const (hslit s)).hasDerivAt.comp s hlin)
      refine (hcpow.const_mul (P k)).congr_deriv ?_
      change _ = P (k + 1) * (1 - Complex.I * (s : ℂ)) ^ (-((α + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ))
      have hexp : -((α + ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) = -((α + (k : ℝ) : ℝ) : ℂ) - 1 := by
        push_cast; ring
      rw [hexp]
      simp only [P, pow_succ, Finset.prod_range_succ]
      push_cast
      ring)
    (by
      refine ContinuousOn.mul continuousOn_const ?_
      intro s _
      have hlin : ContinuousAt (fun x : ℝ => 1 - Complex.I * (x : ℂ)) s := by fun_prop
      have hc : ContinuousAt (fun z : ℂ => z ^ (-((α + (K : ℝ) : ℝ) : ℂ))) (1 - Complex.I * (s : ℂ)) :=
        (Complex.hasStrictDerivAt_cpow_const (hslit s)).hasDerivAt.continuousAt
      exact (ContinuousAt.comp (g := fun z : ℂ => z ^ (-((α + (K : ℝ) : ℝ) : ℂ)))
        (f := fun x : ℝ => 1 - Complex.I * (x : ℂ)) hc hlin).continuousWithinAt)
    (fun s _ => by
      simp only [f, norm_mul]
      have h1 := hnorm_cpow_le K s
      nlinarith [norm_nonneg (P K)])
    t ⟨ht, le_refl t⟩
  have hf0 : ∀ k, f k 0 = P k := by
    intro k
    simp [f]
  have hf0t : f 0 t = (1 - Complex.I * (t : ℂ)) ^ (-(α : ℂ)) := by
    simp [f, P]
  rw [hf0t] at h
  have hsum_eq : ∑ k ∈ Finset.range K, (f k 0 / (k.factorial : ℂ)) * (t : ℂ) ^ k =
      ∑ k ∈ Finset.range K, binomCoeff α k * (t : ℂ) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf0 k]
    rfl
  rw [hsum_eq] at h
  calc _ ≤ (‖P K‖ + 1) * t ^ K / (K.factorial : ℝ) := h
    _ = (‖P K‖ + 1) / (K.factorial : ℝ) * t ^ K := by ring
private lemma pow_le_one_add_pow {u : ℝ} (hu : 0 ≤ u) {r m : ℕ} (h : r ≤ m) :
    u ^ r ≤ 1 + u ^ m := by
  by_cases hu1 : u ≤ 1
  · have : u ^ r ≤ 1 := pow_le_one₀ hu hu1
    linarith [pow_nonneg hu m]
  · push Not at hu1
    have : u ^ r ≤ u ^ m := pow_le_pow_right₀ (le_of_lt hu1) h
    linarith
private noncomputable def fInt (j : ℕ) (k : ℤ) (z w : ℂ) : ℂ :=
  (-w ^ 3) ^ j * Complex.exp (-z * w ^ 3 - 2 * π * Complex.I * (k : ℂ) * w)
private noncomputable def fInt' (j : ℕ) (k : ℤ) (z w : ℂ) : ℂ :=
  ((j : ℂ) * (-w ^ 3) ^ (j - 1) * (-3 * w ^ 2) +
    (-w ^ 3) ^ j * (-3 * z * w ^ 2 - 2 * π * Complex.I * (k : ℂ))) *
    Complex.exp (-z * w ^ 3 - 2 * π * Complex.I * (k : ℂ) * w)
private lemma hasDerivAt_fInt (j : ℕ) (k : ℤ) (z w : ℂ) :
    HasDerivAt (fInt j k z) (fInt' j k z w) w := by
  unfold fInt fInt'
  have h1 : HasDerivAt (fun x : ℂ => -x ^ 3) (-3 * w ^ 2) w := by
    have hp : HasDerivAt (fun x : ℂ => x ^ 3) ((3 : ℕ) * w ^ 2) w := by
      simpa using (hasDerivAt_id w).fun_pow 3
    refine hp.fun_neg.congr_deriv ?_
    push_cast; ring
  have hpow : HasDerivAt (fun x : ℂ => (-x ^ 3) ^ j)
      ((j : ℂ) * (-w ^ 3) ^ (j - 1) * (-3 * w ^ 2)) w := by
    simpa using h1.fun_pow j
  have harg : HasDerivAt (fun x : ℂ => -z * x ^ 3 - 2 * π * Complex.I * (k : ℂ) * x)
      (-3 * z * w ^ 2 - 2 * π * Complex.I * (k : ℂ)) w := by
    have hp : HasDerivAt (fun x : ℂ => x ^ 3) ((3 : ℕ) * w ^ 2) w := by
      simpa using (hasDerivAt_id w).fun_pow 3
    have ha := hp.const_mul (-z)
    have hb : HasDerivAt (fun x : ℂ => 2 * π * Complex.I * (k : ℂ) * x)
        (2 * π * Complex.I * (k : ℂ)) w := by
      simpa using (hasDerivAt_id w).const_mul (2 * π * Complex.I * (k : ℂ))
    refine (ha.fun_sub hb).congr_deriv ?_
    push_cast; ring
  refine (hpow.fun_mul harg.cexp).congr_deriv ?_
  ring
private lemma norm_fInt_eq (j : ℕ) (k : ℤ) (z w : ℂ) :
    ‖fInt j k z w‖ = ‖w‖ ^ (3 * j) *
      Real.exp ((-z * w ^ 3 - 2 * π * Complex.I * (k : ℂ) * w).re) := by
  unfold fInt
  rw [norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_exp, ← pow_mul]
private lemma norm_fInt'_le (j : ℕ) (k : ℤ) (z w : ℂ) :
    ‖fInt' j k z w‖ ≤
      ((3 * (j : ℝ) + 3 * ‖z‖ + 2 * π * |(k : ℝ)|) * (1 + ‖w‖ ^ (3 * j + 2))) *
      Real.exp ((-z * w ^ 3 - 2 * π * Complex.I * (k : ℂ) * w).re) := by
  unfold fInt'
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
  have hw : 0 ≤ ‖w‖ := norm_nonneg w
  have h1 : ‖(j : ℂ) * (-w ^ 3) ^ (j - 1) * (-3 * w ^ 2)‖ ≤
      3 * (j : ℝ) * (1 + ‖w‖ ^ (3 * j + 2)) := by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, norm_neg, norm_pow,
      Complex.norm_natCast, Complex.norm_ofNat]
    have hpow : (‖w‖ ^ 3) ^ (j - 1) * ‖w‖ ^ 2 = ‖w‖ ^ (3 * (j - 1) + 2) := by
      rw [← pow_mul, ← pow_add]
    have hle : ‖w‖ ^ (3 * (j - 1) + 2) ≤ 1 + ‖w‖ ^ (3 * j + 2) :=
      pow_le_one_add_pow hw (by omega)
    calc (j : ℝ) * (‖w‖ ^ 3) ^ (j - 1) * (3 * ‖w‖ ^ 2)
        = 3 * (j : ℝ) * ((‖w‖ ^ 3) ^ (j - 1) * ‖w‖ ^ 2) := by ring
      _ = 3 * (j : ℝ) * ‖w‖ ^ (3 * (j - 1) + 2) := by rw [hpow]
      _ ≤ 3 * (j : ℝ) * (1 + ‖w‖ ^ (3 * j + 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  have h2 : ‖(-w ^ 3) ^ j * (-3 * z * w ^ 2 - 2 * π * Complex.I * (k : ℂ))‖ ≤
      (3 * ‖z‖ + 2 * π * |(k : ℝ)|) * (1 + ‖w‖ ^ (3 * j + 2)) := by
    rw [norm_mul, norm_pow, norm_neg, norm_pow, ← pow_mul]
    have htri : ‖-3 * z * w ^ 2 - 2 * π * Complex.I * (k : ℂ)‖ ≤
        3 * ‖z‖ * ‖w‖ ^ 2 + 2 * π * |(k : ℝ)| := by
      calc ‖-3 * z * w ^ 2 - 2 * π * Complex.I * (k : ℂ)‖
          ≤ ‖-3 * z * w ^ 2‖ + ‖2 * π * Complex.I * (k : ℂ)‖ := norm_sub_le _ _
        _ = 3 * ‖z‖ * ‖w‖ ^ 2 + 2 * π * |(k : ℝ)| := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
              norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I, mul_one,
              Complex.norm_intCast]
    have hle1 : ‖w‖ ^ (3 * j + 2) ≤ 1 + ‖w‖ ^ (3 * j + 2) := by linarith
    have hle2 : ‖w‖ ^ (3 * j) ≤ 1 + ‖w‖ ^ (3 * j + 2) := pow_le_one_add_pow hw (by omega)
    calc ‖w‖ ^ (3 * j) * ‖-3 * z * w ^ 2 - 2 * π * Complex.I * (k : ℂ)‖
        ≤ ‖w‖ ^ (3 * j) * (3 * ‖z‖ * ‖w‖ ^ 2 + 2 * π * |(k : ℝ)|) :=
          mul_le_mul_of_nonneg_left htri (pow_nonneg hw _)
      _ = 3 * ‖z‖ * ‖w‖ ^ (3 * j + 2) + 2 * π * |(k : ℝ)| * ‖w‖ ^ (3 * j) := by
          rw [pow_add]; ring
      _ ≤ 3 * ‖z‖ * (1 + ‖w‖ ^ (3 * j + 2)) + 2 * π * |(k : ℝ)| * (1 + ‖w‖ ^ (3 * j + 2)) := by
          gcongr
      _ = (3 * ‖z‖ + 2 * π * |(k : ℝ)|) * (1 + ‖w‖ ^ (3 * j + 2)) := by ring
  calc ‖(j : ℂ) * (-w ^ 3) ^ (j - 1) * (-3 * w ^ 2) +
          (-w ^ 3) ^ j * (-3 * z * w ^ 2 - 2 * π * Complex.I * (k : ℂ))‖
      ≤ ‖(j : ℂ) * (-w ^ 3) ^ (j - 1) * (-3 * w ^ 2)‖ +
          ‖(-w ^ 3) ^ j * (-3 * z * w ^ 2 - 2 * π * Complex.I * (k : ℂ))‖ := norm_add_le _ _
    _ ≤ 3 * (j : ℝ) * (1 + ‖w‖ ^ (3 * j + 2)) +
          (3 * ‖z‖ + 2 * π * |(k : ℝ)|) * (1 + ‖w‖ ^ (3 * j + 2)) := add_le_add h1 h2
    _ = (3 * (j : ℝ) + 3 * ‖z‖ + 2 * π * |(k : ℝ)|) * (1 + ‖w‖ ^ (3 * j + 2)) := by ring
private lemma rotate_ray_integral (j : ℕ) (k : ℤ) (T θ : ℝ) (hT : 10 ≤ T)
    (hθ1 : -(π / 4) ≤ θ) (hθ2 : θ ≤ 0) :
    I_int j k (zT T) = Complex.exp (Complex.I * (θ : ℂ)) *
      ∫ u in Set.Ioi (0 : ℝ), fInt j k (zT T) (Complex.exp (Complex.I * (θ : ℂ)) * (u : ℂ)) := by
  let F : ℝ → ℝ → ℂ := fun φ u =>
    Complex.exp (Complex.I * (φ : ℂ)) * fInt j k (zT T) (Complex.exp (Complex.I * (φ : ℂ)) * (u : ℂ))
  let F' : ℝ → ℝ → ℂ := fun φ u =>
    Complex.I * Complex.exp (Complex.I * (φ : ℂ)) *
      (fInt j k (zT T) (Complex.exp (Complex.I * (φ : ℂ)) * (u : ℂ)) +
        (u : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
          fInt' j k (zT T) (Complex.exp (Complex.I * (φ : ℂ)) * (u : ℂ)))
  let G : ℝ → ℂ := fun φ => ∫ u in Set.Ioi (0 : ℝ), F φ u
  have hTpos : 0 < T := by linarith
  have hGderiv : ∀ φ ∈ Set.uIcc θ 0, HasDerivAt G 0 φ := by
    intro φ hφ
    rw [Set.uIcc_of_le hθ2] at hφ
    have hφ_ge : (T ^ 3)⁻¹ ≤ (zT T * Complex.exp (3 * Complex.I * (φ : ℂ))).re :=
      re_zT_mul_exp_three_I_ge T φ hT (le_trans hθ1 hφ.1) hφ.2
    let a : ℝ := (T ^ 3)⁻¹ / 2
    have ha : 0 < a := by positivity
    let s : Set ℝ := {ψ : ℝ | a < (zT T * Complex.exp (3 * Complex.I * (ψ : ℂ))).re}
    have hs_open : IsOpen s :=
      isOpen_lt continuous_const (by fun_prop)
    have hφ_mem : φ ∈ s := by
      show a < (zT T * Complex.exp (3 * Complex.I * (φ : ℂ))).re
      dsimp only [a]; linarith [inv_pos.mpr (pow_pos hTpos 3)]
    have hs_nhds : s ∈ nhds φ := hs_open.mem_nhds hφ_mem
    let Q : ℝ := 2 * π * |(k : ℝ)|
    have hQ : 0 ≤ Q := by positivity
    have hexp_re : ∀ ψ ∈ s, ∀ u : ℝ, 0 ≤ u →
        (-zT T * (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)) ^ 3 -
          2 * π * Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))).re ≤
          -a * u ^ 3 + Q * u := by
      intro ψ hψ u hu
      have hcube : -zT T * (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)) ^ 3 =
          -(zT T * Complex.exp (3 * Complex.I * (ψ : ℂ))) * ((u ^ 3 : ℝ) : ℂ) := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        push_cast
        ring_nf
      rw [Complex.sub_re, hcube, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.neg_re]
      have h1 : -(zT T * Complex.exp (3 * Complex.I * (ψ : ℂ))).re * u ^ 3 ≤ -a * u ^ 3 := by
        have hlt : a < (zT T * Complex.exp (3 * Complex.I * (ψ : ℂ))).re := hψ
        nlinarith [pow_nonneg hu 3]
      have h2 : -(2 * π * Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))).re ≤
          Q * u := by
        have hnorm_e : ‖Complex.exp (Complex.I * (ψ : ℂ))‖ = 1 := by
          rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
        calc -(2 * π * Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))).re
            ≤ ‖2 * π * Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))‖ :=
              (neg_le_abs _).trans (Complex.abs_re_le_norm _)
          _ = Q * u := by
              rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
                Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I,
                mul_one, Complex.norm_intCast, hnorm_e, one_mul, Complex.norm_real,
                Real.norm_of_nonneg hu]
      linarith
    let C0 : ℝ := 1 + 2 * (3 * (j : ℝ) + 3 * ‖zT T‖ + Q)
    let bound : ℝ → ℝ := fun u => C0 * (1 + u ^ (3 * j + 3)) * Real.exp (-a * u ^ 3 + Q * u)
    have hbound_int : MeasureTheory.IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
      have h0 := (integrableOn_pow_mul_exp_cubic a 0 Q ha (le_refl 0) hQ 0).const_mul C0
      have hd := (integrableOn_pow_mul_exp_cubic a 0 Q ha (le_refl 0) hQ (3 * j + 3)).const_mul C0
      refine (h0.add hd).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.add_apply, bound, pow_zero, one_mul, zero_mul, add_zero]
      ring
    have hF_int : MeasureTheory.IntegrableOn (F φ) (Set.Ioi (0 : ℝ)) := by
      refine (integrableOn_pow_mul_exp_cubic a 0 Q ha (le_refl 0) hQ (3 * j)).mono'
        (Continuous.aestronglyMeasurable (by unfold F fInt; fun_prop)) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      have hnorm_e : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      simp only [F, norm_mul, hnorm_e, one_mul, norm_fInt_eq, Complex.norm_real,
        Real.norm_of_nonneg hu0, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp_re φ hφ_mem u hu0)) (pow_nonneg hu0 _)
    have hF'_bound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ ψ ∈ s, ‖F' ψ u‖ ≤ bound u := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu ψ hψ
      have hu0 : 0 ≤ u := le_of_lt hu
      have hnorm_e : ‖Complex.exp (Complex.I * (ψ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hw_norm : ‖Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)‖ = u := by
        rw [norm_mul, hnorm_e, one_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, hnorm_e, one_mul]
      have htri := norm_add_le
        (fInt j k (zT T) (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)))
        ((u : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) *
          fInt' j k (zT T) (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)))
      have hf1 : ‖fInt j k (zT T) (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))‖ ≤
          (1 + u ^ (3 * j + 3)) * Real.exp (-a * u ^ 3 + Q * u) := by
        rw [norm_fInt_eq, hw_norm]
        exact mul_le_mul (pow_le_one_add_pow hu0 (by omega))
          (Real.exp_le_exp.mpr (hexp_re ψ hψ u hu0)) (le_of_lt (Real.exp_pos _)) (by positivity)
      have hf2 : ‖(u : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) *
          fInt' j k (zT T) (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))‖ ≤
          2 * (3 * (j : ℝ) + 3 * ‖zT T‖ + Q) * (1 + u ^ (3 * j + 3)) * Real.exp (-a * u ^ 3 + Q * u) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0, hnorm_e, mul_one]
        have hle' := norm_fInt'_le j k (zT T) (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))
        rw [hw_norm] at hle'
        have hu_mul : u * (1 + u ^ (3 * j + 2)) ≤ 2 * (1 + u ^ (3 * j + 3)) := by
          have h1 : u ≤ 1 + u ^ (3 * j + 3) := by
            simpa using pow_le_one_add_pow hu0 (r := 1) (m := 3 * j + 3) (by omega)
          have h2 : u * u ^ (3 * j + 2) = u ^ (3 * j + 3) := by rw [← pow_succ']
          linarith
        have hC_nn : 0 ≤ 3 * (j : ℝ) + 3 * ‖zT T‖ + Q := by positivity
        have hexp_le : Real.exp ((-zT T * (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)) ^ 3 -
            2 * π * Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))).re) ≤
            Real.exp (-a * u ^ 3 + Q * u) := Real.exp_le_exp.mpr (hexp_re ψ hψ u hu0)
        calc u * ‖fInt' j k (zT T) (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ))‖
            ≤ u * (((3 * (j : ℝ) + 3 * ‖zT T‖ + Q) * (1 + u ^ (3 * j + 2))) *
                Real.exp (-a * u ^ 3 + Q * u)) := by
              refine mul_le_mul_of_nonneg_left ?_ hu0
              exact hle'.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          _ = (3 * (j : ℝ) + 3 * ‖zT T‖ + Q) * (u * (1 + u ^ (3 * j + 2))) *
                Real.exp (-a * u ^ 3 + Q * u) := by ring
          _ ≤ (3 * (j : ℝ) + 3 * ‖zT T‖ + Q) * (2 * (1 + u ^ (3 * j + 3))) *
                Real.exp (-a * u ^ 3 + Q * u) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hu_mul hC_nn) (le_of_lt (Real.exp_pos _))
          _ = 2 * (3 * (j : ℝ) + 3 * ‖zT T‖ + Q) * (1 + u ^ (3 * j + 3)) *
                Real.exp (-a * u ^ 3 + Q * u) := by ring
      calc _ ≤ (1 + u ^ (3 * j + 3)) * Real.exp (-a * u ^ 3 + Q * u) +
              2 * (3 * (j : ℝ) + 3 * ‖zT T‖ + Q) * (1 + u ^ (3 * j + 3)) * Real.exp (-a * u ^ 3 + Q * u) :=
            htri.trans (add_le_add hf1 hf2)
        _ = C0 * (1 + u ^ (3 * j + 3)) * Real.exp (-a * u ^ 3 + Q * u) := by dsimp only [C0]; ring
    have hF_deriv : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ ψ ∈ s, HasDerivAt (fun x : ℝ => F x u) (F' ψ u) ψ := by
      refine Filter.Eventually.of_forall fun u ψ _ => ?_
      have he : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
          (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.I) ψ := by
        have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I ψ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := ψ)).const_mul Complex.I
        exact h1.cexp
      have harg : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) * (u : ℂ))
          (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.I * (u : ℂ)) ψ := he.mul_const (u : ℂ)
      have hf : HasDerivAt (fun x : ℝ => fInt j k (zT T) (Complex.exp (Complex.I * (x : ℂ)) * (u : ℂ)))
          (fInt' j k (zT T) (Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ)) *
            (Complex.exp (Complex.I * (ψ : ℂ)) * Complex.I * (u : ℂ))) ψ :=
        (hasDerivAt_fInt j k (zT T) _).comp ψ harg
      refine (he.fun_mul hf).congr_deriv ?_
      dsimp only [F']
      ring
    have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Filter.Eventually.of_forall fun ψ => Continuous.aestronglyMeasurable (by unfold F fInt; fun_prop))
      hF_int
      (Continuous.aestronglyMeasurable (by unfold F' fInt fInt'; fun_prop))
      hF'_bound hbound_int hF_deriv
    let H : ℝ → ℂ := fun u =>
      Complex.I * (u : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        fInt j k (zT T) (Complex.exp (Complex.I * (φ : ℂ)) * (u : ℂ))
    have hHderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt H (F' φ u) u := by
      intro u _
      have hu1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (φ : ℂ))) u := by
        have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
        exact h1.mul_const _
      have harg : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (φ : ℂ)) * (x : ℂ))
          (Complex.exp (Complex.I * (φ : ℂ))) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.exp (Complex.I * (φ : ℂ)))
      have hf : HasDerivAt (fun x : ℝ => fInt j k (zT T) (Complex.exp (Complex.I * (φ : ℂ)) * (x : ℂ)))
          (fInt' j k (zT T) (Complex.exp (Complex.I * (φ : ℂ)) * (u : ℂ)) *
            Complex.exp (Complex.I * (φ : ℂ))) u :=
        (hasDerivAt_fInt j k (zT T) _).comp u harg
      refine (hu1.fun_mul hf).congr_deriv ?_
      dsimp only [F']
      ring
    have hHtend : Filter.Tendsto H Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (tendsto_pow_mul_exp_cubic a 0 Q ha (le_refl 0) hQ (3 * j + 1))
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
      have hnorm_e : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hw_norm : ‖Complex.exp (Complex.I * (φ : ℂ)) * (u : ℂ)‖ = u := by
        rw [norm_mul, hnorm_e, one_mul, Complex.norm_real, Real.norm_of_nonneg hu]
      simp only [H, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hu,
        hnorm_e, mul_one, norm_fInt_eq, hw_norm, zero_mul, add_zero]
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hexp_re φ hφ_mem u hu)) (pow_nonneg hu _)
    have hzero : ∫ u in Set.Ioi (0 : ℝ), F' φ u = 0 := by
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hHderiv hleib.1 hHtend
      have hH0 : H 0 = 0 := by simp [H]
      rw [hftc, hH0, sub_zero]
    rw [hzero] at hleib
    exact hleib.2
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hconst
  have hGeq : G 0 = G θ := sub_eq_zero.mp hconst.symm
  have hG0 : G 0 = I_int j k (zT T) := by
    simp [G, F, I_int, fInt]
  have hGθ : G θ = Complex.exp (Complex.I * (θ : ℂ)) *
      ∫ u in Set.Ioi (0 : ℝ), fInt j k (zT T) (Complex.exp (Complex.I * (θ : ℂ)) * (u : ℂ)) := by
    simp only [G, F, MeasureTheory.integral_const_mul]
  rw [← hG0, hGeq, hGθ]
private lemma shift_ray_integral (j : ℕ) (k : ℤ) (T y₁ : ℝ) (hT : 10 ≤ T) (hy₁ : 0 ≤ y₁) :
    vRay * ∫ u in Set.Ioi (0 : ℝ), fInt j k (zT T) (vRay * (u : ℂ)) =
      (∫ t in (0 : ℝ)..y₁, Complex.I * fInt j k (zT T) (Complex.I * (t : ℂ))) +
      vRay * ∫ u in Set.Ioi (0 : ℝ), fInt j k (zT T) (Complex.I * (y₁ : ℂ) + vRay * (u : ℂ)) := by
  let F : ℝ → ℝ → ℂ := fun y u => vRay * fInt j k (zT T) (Complex.I * (y : ℂ) + vRay * (u : ℂ))
  let F' : ℝ → ℝ → ℂ := fun y u =>
    Complex.I * vRay * fInt' j k (zT T) (Complex.I * (y : ℂ) + vRay * (u : ℂ))
  let G : ℝ → ℂ := fun y =>
    (∫ t in (0 : ℝ)..y, Complex.I * fInt j k (zT T) (Complex.I * (t : ℂ))) +
      ∫ u in Set.Ioi (0 : ℝ), F y u
  have hTpos : 0 < T := by linarith
  have ha_ge : (1 / 2 : ℝ) * (T ^ 2)⁻¹ ≤ (zT T * vRay ^ 3).re := re_zT_mul_vRay_cube_ge T hT
  let a : ℝ := (1 / 2 : ℝ) * (T ^ 2)⁻¹
  have ha : 0 < a := by positivity
  have hGderiv : ∀ y ∈ Set.uIcc (0 : ℝ) y₁, HasDerivAt G 0 y := by
    intro y hy
    rw [Set.uIcc_of_le hy₁] at hy
    let s : Set ℝ := Set.Ioo (y - 1) (y + 1)
    have hs_nhds : s ∈ nhds y := Ioo_mem_nhds (by linarith) (by linarith)
    let Y : ℝ := y₁ + 1
    have hY : 0 ≤ Y := by dsimp only [Y]; linarith
    have hy'_bound : ∀ y' ∈ s, |y'| ≤ Y := by
      intro y' hy'
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
    let P : ℝ := 3 * ‖zT T‖ * Y
    let Q : ℝ := 3 * ‖zT T‖ * Y ^ 2 + 2 * π * |(k : ℝ)|
    let R0 : ℝ := ‖zT T‖ * Y ^ 3 + 2 * π * |(k : ℝ)| * Y
    have hP : 0 ≤ P := by positivity
    have hQ : 0 ≤ Q := by positivity
    have hexp_re : ∀ y' ∈ s, ∀ u : ℝ, 0 ≤ u →
        (-zT T * (Complex.I * (y' : ℂ) + vRay * (u : ℂ)) ^ 3 -
          2 * π * Complex.I * (k : ℂ) * (Complex.I * (y' : ℂ) + vRay * (u : ℂ))).re ≤
          -a * u ^ 3 + P * u ^ 2 + Q * u + R0 := by
      intro y' hy' u hu
      have hy'abs : |y'| ≤ Y := hy'_bound y' hy'
      have hnorm_y' : ‖Complex.I * (y' : ℂ)‖ = |y'| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexpand : -zT T * (Complex.I * (y' : ℂ) + vRay * (u : ℂ)) ^ 3 -
          2 * π * Complex.I * (k : ℂ) * (Complex.I * (y' : ℂ) + vRay * (u : ℂ)) =
          -(zT T * vRay ^ 3) * ((u ^ 3 : ℝ) : ℂ) +
            (-3 * zT T * vRay ^ 2 * (Complex.I * (y' : ℂ)) * ((u ^ 2 : ℝ) : ℂ) +
              (-3 * zT T * vRay * (Complex.I * (y' : ℂ)) ^ 2 * (u : ℂ) -
                2 * π * Complex.I * (k : ℂ) * (vRay * (u : ℂ))) +
              (-zT T * (Complex.I * (y' : ℂ)) ^ 3 -
                2 * π * Complex.I * (k : ℂ) * (Complex.I * (y' : ℂ)))) := by
        push_cast; ring
      rw [hexpand, Complex.add_re]
      have hlead : (-(zT T * vRay ^ 3) * ((u ^ 3 : ℝ) : ℂ)).re ≤ -a * u ^ 3 := by
        rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        dsimp only [a]
        nlinarith [pow_nonneg hu 3]
      have hrest_norm : ‖-3 * zT T * vRay ^ 2 * (Complex.I * (y' : ℂ)) * ((u ^ 2 : ℝ) : ℂ) +
            (-3 * zT T * vRay * (Complex.I * (y' : ℂ)) ^ 2 * (u : ℂ) -
              2 * π * Complex.I * (k : ℂ) * (vRay * (u : ℂ))) +
            (-zT T * (Complex.I * (y' : ℂ)) ^ 3 -
              2 * π * Complex.I * (k : ℂ) * (Complex.I * (y' : ℂ)))‖ ≤
          P * u ^ 2 + Q * u + R0 := by
        have ht1 : ‖-3 * zT T * vRay ^ 2 * (Complex.I * (y' : ℂ)) * ((u ^ 2 : ℝ) : ℂ)‖ ≤ P * u ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow,
            norm_vRay, one_pow, mul_one, hnorm_y', Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg u)]
          dsimp only [P]
          gcongr
        have ht2 : ‖-3 * zT T * vRay * (Complex.I * (y' : ℂ)) ^ 2 * (u : ℂ) -
            2 * π * Complex.I * (k : ℂ) * (vRay * (u : ℂ))‖ ≤ Q * u := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_vRay,
            mul_one, norm_pow, hnorm_y', Complex.norm_real, Real.norm_of_nonneg hu,
            norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I,
            mul_one, Complex.norm_intCast, norm_vRay, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hu]
          dsimp only [Q]
          have hsq : |y'| ^ 2 ≤ Y ^ 2 := sq_le_sq' (by linarith [abs_nonneg y']) hy'abs
          have h1 : 3 * ‖zT T‖ * |y'| ^ 2 * u ≤ 3 * ‖zT T‖ * Y ^ 2 * u := by gcongr
          linarith
        have ht3 : ‖-zT T * (Complex.I * (y' : ℂ)) ^ 3 -
            2 * π * Complex.I * (k : ℂ) * (Complex.I * (y' : ℂ))‖ ≤ R0 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_neg, norm_pow, hnorm_y', norm_mul, norm_mul, norm_mul, norm_mul,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos),
            Complex.norm_I, mul_one, Complex.norm_intCast, hnorm_y']
          dsimp only [R0]
          have hcb : |y'| ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (abs_nonneg y') hy'abs 3
          gcongr
        calc _ ≤ ‖-3 * zT T * vRay ^ 2 * (Complex.I * (y' : ℂ)) * ((u ^ 2 : ℝ) : ℂ)‖ +
              ‖-3 * zT T * vRay * (Complex.I * (y' : ℂ)) ^ 2 * (u : ℂ) -
                2 * π * Complex.I * (k : ℂ) * (vRay * (u : ℂ))‖ +
              ‖-zT T * (Complex.I * (y' : ℂ)) ^ 3 -
                2 * π * Complex.I * (k : ℂ) * (Complex.I * (y' : ℂ))‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ P * u ^ 2 + Q * u + R0 := by linarith
      have hrest_re := (Complex.re_le_norm _).trans hrest_norm
      linarith
    have hw_norm_le : ∀ y' ∈ s, ∀ u : ℝ, 0 ≤ u →
        ‖Complex.I * (y' : ℂ) + vRay * (u : ℂ)‖ ≤ Y + u := by
      intro y' hy' u hu
      calc ‖Complex.I * (y' : ℂ) + vRay * (u : ℂ)‖
          ≤ ‖Complex.I * (y' : ℂ)‖ + ‖vRay * (u : ℂ)‖ := norm_add_le _ _
        _ = |y'| + u := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_mul, norm_vRay, one_mul, Complex.norm_real, Real.norm_of_nonneg hu]
        _ ≤ Y + u := by linarith [hy'_bound y' hy']
    let C1 : ℝ := (3 * (j : ℝ) + 3 * ‖zT T‖ + 2 * π * |(k : ℝ)|) *
        (1 + (2 * (Y + 1)) ^ (3 * j + 2)) * Real.exp R0
    let bound : ℝ → ℝ := fun u => C1 * (1 + u ^ (3 * j + 2)) * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)
    have hbound_int : MeasureTheory.IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
      have h0 := (integrableOn_pow_mul_exp_cubic a P Q ha hP hQ 0).const_mul C1
      have hd := (integrableOn_pow_mul_exp_cubic a P Q ha hP hQ (3 * j + 2)).const_mul C1
      refine (h0.add hd).congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.add_apply, bound, pow_zero, one_mul]
      ring
    have hpoly_bound : ∀ u : ℝ, 0 ≤ u → ∀ m : ℕ,
        (Y + u) ^ m ≤ (2 * (Y + 1)) ^ m * (1 + u ^ m) := by
      intro u hu m
      by_cases hu1 : u ≤ 1
      · have h1 : Y + u ≤ 2 * (Y + 1) := by linarith
        have h2 : (Y + u) ^ m ≤ (2 * (Y + 1)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        have h3 : (1 : ℝ) ≤ 1 + u ^ m := by linarith [pow_nonneg hu m]
        nlinarith [pow_nonneg (show 0 ≤ 2 * (Y + 1) by linarith) m]
      · push Not at hu1
        have h1 : Y + u ≤ 2 * (Y + 1) * u := by nlinarith
        have h2 : (Y + u) ^ m ≤ (2 * (Y + 1)) ^ m * u ^ m := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by linarith) h1 m
        have h3 : u ^ m ≤ 1 + u ^ m := by linarith
        nlinarith [pow_nonneg (show 0 ≤ 2 * (Y + 1) by linarith) m]
    have hF_int : MeasureTheory.IntegrableOn (F y) (Set.Ioi (0 : ℝ)) := by
      have h0 := (integrableOn_pow_mul_exp_cubic a P Q ha hP hQ 0).const_mul
        ((2 * (Y + 1)) ^ (3 * j) * Real.exp R0)
      have hd := (integrableOn_pow_mul_exp_cubic a P Q ha hP hQ (3 * j)).const_mul
        ((2 * (Y + 1)) ^ (3 * j) * Real.exp R0)
      refine (h0.add hd).mono' (Continuous.aestronglyMeasurable (by unfold F fInt; fun_prop)) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      have hy_mem : y ∈ s := ⟨by linarith, by linarith⟩
      dsimp only [F]
      rw [norm_mul, norm_vRay, one_mul, norm_fInt_eq]
      have hp1 : ‖Complex.I * (y : ℂ) + vRay * (u : ℂ)‖ ^ (3 * j) ≤
          (2 * (Y + 1)) ^ (3 * j) * (1 + u ^ (3 * j)) :=
        (pow_le_pow_left₀ (norm_nonneg _) (hw_norm_le y hy_mem u hu0) _).trans
          (hpoly_bound u hu0 (3 * j))
      have he1 : Real.exp ((-zT T * (Complex.I * (y : ℂ) + vRay * (u : ℂ)) ^ 3 -
          2 * π * Complex.I * (k : ℂ) * (Complex.I * (y : ℂ) + vRay * (u : ℂ))).re) ≤
          Real.exp R0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hexp_re y hy_mem u hu0])
      calc ‖Complex.I * (y : ℂ) + vRay * (u : ℂ)‖ ^ (3 * j) *
            Real.exp ((-zT T * (Complex.I * (y : ℂ) + vRay * (u : ℂ)) ^ 3 -
              2 * π * Complex.I * (k : ℂ) * (Complex.I * (y : ℂ) + vRay * (u : ℂ))).re)
          ≤ ((2 * (Y + 1)) ^ (3 * j) * (1 + u ^ (3 * j))) *
              (Real.exp R0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)) :=
            mul_le_mul hp1 he1 (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (2 * (Y + 1)) ^ (3 * j) * Real.exp R0 * (u ^ 0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)) +
            (2 * (Y + 1)) ^ (3 * j) * Real.exp R0 * (u ^ (3 * j) * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)) := by
            simp; ring
    have hF'_bound : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ y' ∈ s, ‖F' y' u‖ ≤ bound u := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu y' hy'
      have hu0 : 0 ≤ u := le_of_lt hu
      dsimp only [F', bound, C1]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_vRay, one_mul]
      have hle' := norm_fInt'_le j k (zT T) (Complex.I * (y' : ℂ) + vRay * (u : ℂ))
      have hp1 : 1 + ‖Complex.I * (y' : ℂ) + vRay * (u : ℂ)‖ ^ (3 * j + 2) ≤
          (1 + (2 * (Y + 1)) ^ (3 * j + 2)) * (1 + u ^ (3 * j + 2)) := by
        have h1 : ‖Complex.I * (y' : ℂ) + vRay * (u : ℂ)‖ ^ (3 * j + 2) ≤
            (2 * (Y + 1)) ^ (3 * j + 2) * (1 + u ^ (3 * j + 2)) :=
          (pow_le_pow_left₀ (norm_nonneg _) (hw_norm_le y' hy' u hu0) _).trans
            (hpoly_bound u hu0 (3 * j + 2))
        nlinarith [pow_nonneg hu0 (3 * j + 2)]
      have he1 : Real.exp ((-zT T * (Complex.I * (y' : ℂ) + vRay * (u : ℂ)) ^ 3 -
          2 * π * Complex.I * (k : ℂ) * (Complex.I * (y' : ℂ) + vRay * (u : ℂ))).re) ≤
          Real.exp R0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hexp_re y' hy' u hu0])
      calc ‖fInt' j k (zT T) (Complex.I * (y' : ℂ) + vRay * (u : ℂ))‖
          ≤ ((3 * (j : ℝ) + 3 * ‖zT T‖ + 2 * π * |(k : ℝ)|) *
              (1 + ‖Complex.I * (y' : ℂ) + vRay * (u : ℂ)‖ ^ (3 * j + 2))) *
              Real.exp ((-zT T * (Complex.I * (y' : ℂ) + vRay * (u : ℂ)) ^ 3 -
                2 * π * Complex.I * (k : ℂ) * (Complex.I * (y' : ℂ) + vRay * (u : ℂ))).re) := hle'
        _ ≤ ((3 * (j : ℝ) + 3 * ‖zT T‖ + 2 * π * |(k : ℝ)|) *
              ((1 + (2 * (Y + 1)) ^ (3 * j + 2)) * (1 + u ^ (3 * j + 2)))) *
              (Real.exp R0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hp1 (by positivity)) he1
              (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (3 * (j : ℝ) + 3 * ‖zT T‖ + 2 * π * |(k : ℝ)|) *
              (1 + (2 * (Y + 1)) ^ (3 * j + 2)) * Real.exp R0 *
              (1 + u ^ (3 * j + 2)) * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u) := by ring
    have hF_deriv : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ y' ∈ s, HasDerivAt (fun x : ℝ => F x u) (F' y' u) y' := by
      refine Filter.Eventually.of_forall fun u y' _ => ?_
      have harg : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) + vRay * (u : ℂ)) Complex.I y' := by
        have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I y' := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y')).const_mul Complex.I
        simpa using h1.add_const (vRay * (u : ℂ))
      have hf := (hasDerivAt_fInt j k (zT T) _).comp y' harg
      refine (hf.const_mul vRay).congr_deriv ?_
      dsimp only [F']
      ring
    have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Filter.Eventually.of_forall fun y' => Continuous.aestronglyMeasurable (by unfold F fInt; fun_prop))
      hF_int
      (Continuous.aestronglyMeasurable (by unfold F' fInt'; fun_prop))
      hF'_bound hbound_int hF_deriv
    let H : ℝ → ℂ := fun u => Complex.I * fInt j k (zT T) (Complex.I * (y : ℂ) + vRay * (u : ℂ))
    have hHderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt H (F' y u) u := by
      intro u _
      have harg : HasDerivAt (fun x : ℝ => Complex.I * (y : ℂ) + vRay * (x : ℂ)) vRay u := by
        have h1 : HasDerivAt (fun x : ℝ => vRay * (x : ℂ)) vRay u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul vRay
        simpa using (hasDerivAt_const u (Complex.I * (y : ℂ))).fun_add h1
      have hf := (hasDerivAt_fInt j k (zT T) _).comp u harg
      refine (hf.const_mul Complex.I).congr_deriv ?_
      dsimp only [F']
      ring
    have hHtend : Filter.Tendsto H Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Filter.Tendsto
          (fun u : ℝ => (2 * (Y + 1)) ^ (3 * j) * Real.exp R0 *
              (u ^ 0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)) +
            (2 * (Y + 1)) ^ (3 * j) * Real.exp R0 *
              (u ^ (3 * j) * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)))
          Filter.atTop (nhds 0) := by
        simpa using
          ((tendsto_pow_mul_exp_cubic a P Q ha hP hQ 0).const_mul ((2 * (Y + 1)) ^ (3 * j) * Real.exp R0)).add
          ((tendsto_pow_mul_exp_cubic a P Q ha hP hQ (3 * j)).const_mul ((2 * (Y + 1)) ^ (3 * j) * Real.exp R0))
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
      have hy_mem : y ∈ s := ⟨by linarith, by linarith⟩
      dsimp only [H]
      rw [norm_mul, Complex.norm_I, one_mul, norm_fInt_eq]
      have hp1 : ‖Complex.I * (y : ℂ) + vRay * (u : ℂ)‖ ^ (3 * j) ≤
          (2 * (Y + 1)) ^ (3 * j) * (1 + u ^ (3 * j)) :=
        (pow_le_pow_left₀ (norm_nonneg _) (hw_norm_le y hy_mem u hu) _).trans
          (hpoly_bound u hu (3 * j))
      have he1 : Real.exp ((-zT T * (Complex.I * (y : ℂ) + vRay * (u : ℂ)) ^ 3 -
          2 * π * Complex.I * (k : ℂ) * (Complex.I * (y : ℂ) + vRay * (u : ℂ))).re) ≤
          Real.exp R0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hexp_re y hy_mem u hu])
      calc ‖Complex.I * (y : ℂ) + vRay * (u : ℂ)‖ ^ (3 * j) *
            Real.exp ((-zT T * (Complex.I * (y : ℂ) + vRay * (u : ℂ)) ^ 3 -
              2 * π * Complex.I * (k : ℂ) * (Complex.I * (y : ℂ) + vRay * (u : ℂ))).re)
          ≤ ((2 * (Y + 1)) ^ (3 * j) * (1 + u ^ (3 * j))) *
              (Real.exp R0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)) :=
            mul_le_mul hp1 he1 (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (2 * (Y + 1)) ^ (3 * j) * Real.exp R0 * (u ^ 0 * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)) +
            (2 * (Y + 1)) ^ (3 * j) * Real.exp R0 * (u ^ (3 * j) * Real.exp (-a * u ^ 3 + P * u ^ 2 + Q * u)) := by
            simp; ring
    have hftc2 : ∫ u in Set.Ioi (0 : ℝ), F' y u = -(Complex.I * fInt j k (zT T) (Complex.I * (y : ℂ))) := by
      have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hHderiv hleib.1 hHtend
      have hH0 : H 0 = Complex.I * fInt j k (zT T) (Complex.I * (y : ℂ)) := by simp [H]
      rw [h, hH0, zero_sub]
    have hpart1 : HasDerivAt
        (fun x : ℝ => ∫ t in (0 : ℝ)..x, Complex.I * fInt j k (zT T) (Complex.I * (t : ℂ)))
        (Complex.I * fInt j k (zT T) (Complex.I * (y : ℂ))) y :=
      intervalIntegral.integral_hasDerivAt_right
        (Continuous.intervalIntegrable (by unfold fInt; fun_prop) 0 y)
        (Continuous.stronglyMeasurableAtFilter (by unfold fInt; fun_prop) _ _)
        (Continuous.continuousAt (by unfold fInt; fun_prop))
    rw [hftc2] at hleib
    refine (hpart1.fun_add hleib.2).congr_deriv ?_
    ring
  have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hconst
  have hGeq : G 0 = G y₁ := (sub_eq_zero.mp hconst.symm).symm
  have hG0 : G 0 = vRay * ∫ u in Set.Ioi (0 : ℝ), fInt j k (zT T) (vRay * (u : ℂ)) := by
    simp only [G, F, intervalIntegral.integral_same, zero_add, Complex.ofReal_zero, mul_zero,
      MeasureTheory.integral_const_mul]
  have hGy : G y₁ = (∫ t in (0 : ℝ)..y₁, Complex.I * fInt j k (zT T) (Complex.I * (t : ℂ))) +
      vRay * ∫ u in Set.Ioi (0 : ℝ), fInt j k (zT T) (Complex.I * (y₁ : ℂ) + vRay * (u : ℂ)) := by
    simp only [G, F, MeasureTheory.integral_const_mul]
  rw [← hG0, hGeq, hGy]
private noncomputable def E_term (j m : ℕ) (T : ℝ) : ℂ :=
  Complex.I * ∫ u in Set.Ioi (0 : ℝ),
    (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
      Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * π * ((m + 1 : ℕ) : ℂ) * (u : ℂ))
private noncomputable def x0 (m : ℕ) (T : ℝ) : ℂ :=
  (sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖)) : ℂ) *
    Complex.exp (Complex.I * ((δT T / 2 : ℝ) : ℂ))
private noncomputable def y1 (m : ℕ) (T : ℝ) : ℝ :=
  (x0 m T).re + (x0 m T).im
private noncomputable def sMin (m : ℕ) (T : ℝ) : ℝ :=
  -sqrt 2 * (x0 m T).re
private noncomputable def tail_term (j m : ℕ) (T : ℝ) : ℂ :=
  Complex.I * ∫ u in Set.Ioi (y1 m T),
    (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
      Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * π * ((m + 1 : ℕ) : ℂ) * (u : ℂ))
private noncomputable def S_term (j m : ℕ) (T : ℝ) : ℂ :=
  vRay * ∫ s in Set.Ioi (sMin m T),
    fInt j (-(m + 1 : ℤ)) (zT T) (x0 m T + vRay * (s : ℂ))
private noncomputable def I0_const (j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j *
    (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3))) *
    Complex.exp (-Complex.I * ((π / 6 * (3 * (j : ℝ) + 1) : ℝ) : ℂ))
private noncomputable def r_coeff_zero (j : ℕ) (n : ℤ) : ℂ :=
  if 0 ≤ n + (6 * (j : ℤ) + 2) ∧ (n + (6 * (j : ℤ) + 2)) % 3 = 0 then
    I0_const j * binomCoeff ((j : ℝ) + 1 / 3) ((n + (6 * (j : ℤ) + 2)) / 3).toNat
  else 0
private noncomputable def seriesZCoeff (j s : ℕ) : ℂ :=
  if j + s = 0 then 0
  else
    ((-1 : ℂ) ^ (j + s) / Complex.I ^ (3 * (j + s) + 1) + Complex.I ^ (j + s + 1)) *
      (((3 * (j + s)).factorial : ℂ) /
        ((s.factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1))) *
      ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ)
private noncomputable def r_coeff_series (j : ℕ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ n % 3 = 0 then
    let p : ℕ := (n / 3).toNat
    ∑ s ∈ Finset.range (p + 1),
      if 2 * s ≤ p ∧ p ≤ 3 * s then
        seriesZCoeff j s * (Nat.choose s (p - 2 * s) : ℂ) * Complex.I ^ (3 * s - p)
      else 0
  else 0
noncomputable def R_part (j : ℕ) (T : ℝ) : ℂ :=
  (if j = 0 then (1 / 2 : ℂ) else 0) + I_int j 0 (zT T) +
    ∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + E_term j m T)
noncomputable def S_part (j : ℕ) (T : ℝ) : ℂ :=
  ∑' m : ℕ, (S_term j m T - tail_term j m T)
noncomputable def r_coeff (j : ℕ) (n : ℤ) : ℂ :=
  (if j = 0 ∧ n = 0 then (1 / 2 : ℂ) else 0) + r_coeff_zero j n + r_coeff_series j n
private lemma x0_re (m : ℕ) (T : ℝ) :
    (x0 m T).re = sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖)) * cos (δT T / 2) := by
  unfold x0
  have hcomm : Complex.I * ((δT T / 2 : ℝ) : ℂ) = ((δT T / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
private lemma x0_im (m : ℕ) (T : ℝ) :
    (x0 m T).im = sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖)) * sin (δT T / 2) := by
  unfold x0
  have hcomm : Complex.I * ((δT T / 2 : ℝ) : ℂ) = ((δT T / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hcomm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
private lemma x0_re_pos (m : ℕ) (T : ℝ) (hT : 10 ≤ T) : 0 < (x0 m T).re := by
  rw [x0_re]
  have hTpos : 0 < T := by linarith
  have hz := norm_zT_pos T hTpos
  have hδ1 : 0 < δT T := δT_pos T hTpos
  have hδ2 : δT T < π / 6 := δT_lt_pi_div_six T hT
  have hcos : 0 < cos (δT T / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity
private lemma x0_im_pos (m : ℕ) (T : ℝ) (hT : 10 ≤ T) : 0 < (x0 m T).im := by
  rw [x0_im]
  have hTpos : 0 < T := by linarith
  have hz := norm_zT_pos T hTpos
  have hδ1 : 0 < δT T := δT_pos T hTpos
  have hδ2 : δT T < π / 6 := δT_lt_pi_div_six T hT
  have hsin : 0 < sin (δT T / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity
private lemma y1_pos (m : ℕ) (T : ℝ) (hT : 10 ≤ T) : 0 < y1 m T :=
  add_pos (x0_re_pos m T hT) (x0_im_pos m T hT)
private lemma x0_add_vRay_sMin (m : ℕ) (T : ℝ) :
    x0 m T + vRay * (sMin m T : ℂ) = Complex.I * (y1 m T : ℂ) := by
  apply Complex.ext
  · rw [vRay_eq, sMin, y1]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im, zero_mul, sub_zero,
      mul_zero]
    have hsq : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h : (x0 m T).re + sqrt 2 / 2 * (-sqrt 2 * (x0 m T).re) =
        (x0 m T).re * (1 - sqrt 2 ^ 2 / 2) := by ring
    rw [h, hsq]; ring
  · rw [vRay_eq, sMin, y1]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_re, zero_mul, sub_zero,
      mul_zero, one_mul]
    have hsq : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h : (x0 m T).im + (0 + (0 - (0 + sqrt 2 / 2)) * (-sqrt 2 * (x0 m T).re)) =
        (x0 m T).im + (x0 m T).re * (sqrt 2 ^ 2 / 2) := by ring
    rw [h, hsq]; ring
private lemma fInt_neg_at_I (j m : ℕ) (T u : ℝ) :
    fInt j (-(m + 1 : ℤ)) (zT T) (Complex.I * (u : ℂ)) =
      (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
        Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * π * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) := by
  unfold fInt
  congr 2
  push_cast
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  calc -zT T * (Complex.I * (u : ℂ)) ^ 3 - 2 * ↑π * Complex.I * (-((m : ℂ) + 1)) * (Complex.I * (u : ℂ))
      = -zT T * (Complex.I ^ 3 * (u : ℂ) ^ 3) + 2 * ↑π * Complex.I ^ 2 * ((m : ℂ) + 1) * (u : ℂ) := by ring
    _ = Complex.I * zT T * (u : ℂ) ^ 3 - 2 * ↑π * ((m : ℂ) + 1) * (u : ℂ) := by
        rw [hI3, Complex.I_sq]; ring
private lemma re_I_mul_zT (T : ℝ) : (Complex.I * zT T).re = -(T ^ 2)⁻¹ := by
  rw [Complex.mul_re, Complex.I_re, Complex.I_im, zT_re, zT_im]
  ring
private lemma integrableOn_E_integrand (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
        Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * π * ((m + 1 : ℕ) : ℂ) * (u : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
  have ha : 0 < 2 * π * ((m + 1 : ℕ) : ℝ) := by positivity
  refine (integrableOn_pow_mul_exp_neg_linear (2 * π * ((m + 1 : ℕ) : ℝ)) ha (3 * j)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hu0, ← pow_mul, Complex.norm_exp]
  have hre : (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * π * ((m + 1 : ℕ) : ℂ) * (u : ℂ)).re ≤
      -(2 * π * ((m + 1 : ℕ) : ℝ)) * u := by
    have h1 : (Complex.I * zT T * (u : ℂ) ^ 3).re = -(T ^ 2)⁻¹ * u ^ 3 := by
      rw [← Complex.ofReal_pow, Complex.mul_re, re_I_mul_zT, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    have h2 : (2 * ↑π * ((m + 1 : ℕ) : ℂ) * (u : ℂ)).re = 2 * π * ((m + 1 : ℕ) : ℝ) * u := by
      have : (2 * ↑π * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) =
          ((2 * π * ((m + 1 : ℕ) : ℝ) * u : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.sub_re, h1, h2]
    have hTpos : 0 < T := by linarith
    have hnonpos : -(T ^ 2)⁻¹ * u ^ 3 ≤ 0 := by
      have : 0 ≤ (T ^ 2)⁻¹ * u ^ 3 := by positivity
      linarith
    linarith
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (pow_nonneg hu0 _)
private lemma integral_Ioi_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (c : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), g (c + u) = ∫ s in Set.Ioi c, g s := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have h := MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.volume)
    (fun s : ℝ => Set.indicator (Set.Ioi c) g s) c
  rw [← h]
  congr 1
  ext u
  by_cases hu : 0 < u
  · have hcu : c < c + u := by linarith
    simp [Set.indicator_of_mem, hu, hcu]
  · have hcu : ¬ (c < c + u) := by linarith
    simp [Set.indicator_of_notMem, hu, hcu]
private lemma contour_neg_decomp (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    I_int j (-(m + 1 : ℤ)) (zT T) = E_term j m T + (S_term j m T - tail_term j m T) := by
  have hrot := rotate_ray_integral j (-(m + 1 : ℤ)) T (-(π / 4)) hT (le_refl _)
    (by linarith [Real.pi_pos])
  have hv : Complex.exp (Complex.I * ((-(π / 4) : ℝ) : ℂ)) = vRay := by
    unfold vRay; congr 1; push_cast; ring
  rw [hv] at hrot
  have hy : 0 ≤ y1 m T := le_of_lt (y1_pos m T hT)
  have hshift := shift_ray_integral j (-(m + 1 : ℤ)) T (y1 m T) hT hy
  rw [hrot, hshift]
  let g : ℝ → ℂ := fun u =>
    (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
      Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * π * ((m + 1 : ℕ) : ℂ) * (u : ℂ))
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) := integrableOn_E_integrand j m T hT
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), g u =
      (∫ u in Set.Ioc (0 : ℝ) (y1 m T), g u) + ∫ u in Set.Ioi (y1 m T), g u := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hy]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set Set.Ioc_subset_Ioi_self)
      (hg_int.mono_set (Set.Ioi_subset_Ioi hy))
  have hint_eq : ∫ t in (0 : ℝ)..y1 m T, Complex.I * fInt j (-(m + 1 : ℤ)) (zT T) (Complex.I * (t : ℂ)) =
      E_term j m T - tail_term j m T := by
    have h1 : (fun t : ℝ => Complex.I * fInt j (-(m + 1 : ℤ)) (zT T) (Complex.I * (t : ℂ))) =
        fun t => Complex.I * g t := by
      ext t; exact congrArg (Complex.I * ·) (fInt_neg_at_I j m T t)
    rw [h1, intervalIntegral.integral_of_le hy, MeasureTheory.integral_const_mul]
    unfold E_term tail_term
    change Complex.I * (∫ t in Set.Ioc (0 : ℝ) (y1 m T), g t) =
      Complex.I * (∫ u in Set.Ioi (0 : ℝ), g u) - Complex.I * (∫ u in Set.Ioi (y1 m T), g u)
    rw [hsplit]
    ring
  have hray_eq : vRay * ∫ u in Set.Ioi (0 : ℝ),
        fInt j (-(m + 1 : ℤ)) (zT T) (Complex.I * (y1 m T : ℂ) + vRay * (u : ℂ)) = S_term j m T := by
    unfold S_term
    congr 1
    have hfun : (fun u : ℝ => fInt j (-(m + 1 : ℤ)) (zT T) (Complex.I * (y1 m T : ℂ) + vRay * (u : ℂ))) =
        fun u : ℝ => fInt j (-(m + 1 : ℤ)) (zT T) (x0 m T + vRay * ((sMin m T + u : ℝ) : ℂ)) := by
      ext u
      congr 1
      rw [← x0_add_vRay_sMin m T]
      push_cast
      ring
    rw [hfun]
    exact integral_Ioi_shift (fun s => fInt j (-(m + 1 : ℤ)) (zT T) (x0 m T + vRay * (s : ℂ))) (sMin m T)
  rw [hint_eq, hray_eq]
  ring
private lemma arg_one_sub_I_inv (T : ℝ) (hT : 0 < T) :
    Complex.arg (1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)) = -δT T := by
  have hr : 0 < sqrt (1 + T⁻¹ ^ 2) := by positivity
  have hmem : -δT T ∈ Set.Ioc (-π) π := by
    have h1 := Real.neg_pi_div_two_lt_arctan T⁻¹
    have h2 := Real.arctan_lt_pi_div_two T⁻¹
    exact ⟨by dsimp only [δT]; linarith [Real.pi_pos], by dsimp only [δT]; linarith [Real.pi_pos]⟩
  have hpolar : 1 - Complex.I * ((T⁻¹ : ℝ) : ℂ) =
      (sqrt (1 + T⁻¹ ^ 2) : ℂ) *
        (Complex.cos ((-δT T : ℝ) : ℂ) + Complex.sin ((-δT T : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, δT, Real.cos_arctan]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
        zero_mul, sub_zero, mul_zero, add_zero]
      field_simp
    · rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.sin_neg, δT, Real.sin_arctan]
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.add_re, Complex.mul_re,
        zero_mul, sub_zero, mul_zero, add_zero, one_mul, mul_one]
      field_simp
      ring
  rw [hpolar]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hmem
private lemma I_int_zero_exact (j : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    I_int j 0 (zT T) =
      I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
        (1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)) ^ (-(((j : ℝ) + 1 / 3 : ℝ) : ℂ)) := by
  have hTpos : 0 < T := by linarith
  have hzpos : 0 < ‖zT T‖ := norm_zT_pos T hTpos
  let θ₀ : ℝ := -(π / 2 - δT T) / 3
  have hδ1 : 0 < δT T := δT_pos T hTpos
  have hδ2 : δT T < π / 6 := δT_lt_pi_div_six T hT
  have hθ1 : -(π / 4) ≤ θ₀ := by dsimp only [θ₀]; linarith
  have hθ2 : θ₀ ≤ 0 := by dsimp only [θ₀]; linarith
  have hrot := rotate_ray_integral j 0 T θ₀ hT hθ1 hθ2
  have h3θ : zT T * Complex.exp (Complex.I * (θ₀ : ℂ)) ^ 3 = (‖zT T‖ : ℂ) := by
    nth_rw 1 [zT_polar T hTpos]
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    have hsum : Complex.I * ((π / 2 - δT T : ℝ) : ℂ) + (3 : ℕ) * (Complex.I * (θ₀ : ℂ)) = 0 := by
      dsimp only [θ₀]; push_cast; ring
    rw [hsum, Complex.exp_zero, mul_one]
  have hfun : (fun u : ℝ => fInt j 0 (zT T) (Complex.exp (Complex.I * (θ₀ : ℂ)) * (u : ℂ))) =
      fun u : ℝ => (-1 : ℂ) ^ j * Complex.exp (Complex.I * ((3 * (j : ℝ) * θ₀ : ℝ) : ℂ)) *
        ((u : ℂ) ^ (3 * j) * Complex.exp (-((‖zT T‖ : ℂ) * (u : ℂ) ^ 3))) := by
    ext u
    unfold fInt
    have hcube : -zT T * (Complex.exp (Complex.I * (θ₀ : ℂ)) * (u : ℂ)) ^ 3 -
        2 * ↑π * Complex.I * (0 : ℤ) * (Complex.exp (Complex.I * (θ₀ : ℂ)) * (u : ℂ)) =
        -((‖zT T‖ : ℂ) * (u : ℂ) ^ 3) := by
      rw [Int.cast_zero, mul_zero, zero_mul, sub_zero, mul_pow, ← mul_assoc, neg_mul,
        show zT T * Complex.exp (Complex.I * (θ₀ : ℂ)) ^ 3 = (‖zT T‖ : ℂ) from h3θ]
      ring
    rw [hcube]
    have hpref : (-(Complex.exp (Complex.I * (θ₀ : ℂ)) * (u : ℂ)) ^ 3) ^ j =
        (-1 : ℂ) ^ j * Complex.exp (Complex.I * ((3 * (j : ℝ) * θ₀ : ℝ) : ℂ)) * (u : ℂ) ^ (3 * j) := by
      rw [mul_pow, ← neg_one_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Complex.exp_nat_mul]
      have hexp : ((3 * j : ℕ) : ℂ) * (Complex.I * (θ₀ : ℂ)) =
          Complex.I * ((3 * (j : ℝ) * θ₀ : ℝ) : ℂ) := by push_cast; ring
      rw [hexp]
      ring
    rw [hpref]
    ring
  rw [hfun, MeasureTheory.integral_const_mul] at hrot
  let b : ℝ := ‖zT T‖ ^ ((1 : ℝ) / 3)
  have hbpos : 0 < b := Real.rpow_pos_of_pos hzpos _
  have hb3 : b ^ 3 = ‖zT T‖ := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hzpos)]
    norm_num
  have hcov : ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (3 * j) * Complex.exp (-((‖zT T‖ : ℂ) * (u : ℂ) ^ 3)) =
      (((b ^ (3 * j + 1) : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3)) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ => (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3))) 0 hbpos
    rw [mul_zero] at h1
    have h2 : (fun u : ℝ => ((b * u : ℝ) : ℂ) ^ (3 * j) * Complex.exp (-(((b * u : ℝ) : ℂ) ^ 3))) =
        fun u : ℝ => (b : ℂ) ^ (3 * j) * ((u : ℂ) ^ (3 * j) * Complex.exp (-((‖zT T‖ : ℂ) * (u : ℂ) ^ 3))) := by
      ext u
      rw [Complex.ofReal_mul, mul_pow, mul_pow, ← Complex.ofReal_pow b 3, hb3]
      ring
    rw [h2, MeasureTheory.integral_const_mul] at h1
    have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hbpos)
    have hbn : (b : ℂ) ^ (3 * j) ≠ 0 := pow_ne_zero _ hbne
    have hsmul : b⁻¹ • ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3)) =
        ((b⁻¹ : ℝ) : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3)) :=
      Complex.real_smul
    rw [hsmul] at h1
    have h3 : ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (3 * j) * Complex.exp (-((‖zT T‖ : ℂ) * (u : ℂ) ^ 3)) =
        ((b : ℂ) ^ (3 * j))⁻¹ * ((b⁻¹ : ℝ) : ℂ) *
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3)) := by
      calc ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (3 * j) * Complex.exp (-((‖zT T‖ : ℂ) * (u : ℂ) ^ 3))
          = ((b : ℂ) ^ (3 * j))⁻¹ * ((b : ℂ) ^ (3 * j) *
              ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (3 * j) * Complex.exp (-((‖zT T‖ : ℂ) * (u : ℂ) ^ 3))) := by
            rw [inv_mul_cancel_left₀ hbn]
        _ = ((b : ℂ) ^ (3 * j))⁻¹ * (((b⁻¹ : ℝ) : ℂ) *
              ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3))) := by rw [h1]
        _ = _ := by rw [mul_assoc]
    rw [h3]
    congr 1
    push_cast
    rw [pow_succ, mul_inv, mul_comm]
  rw [hcov] at hrot
  have hnorm_w : ‖1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)‖ = sqrt (1 + T⁻¹ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring_nf
  have hw_ne : (1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hcpow : (1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)) ^ (-(((j : ℝ) + 1 / 3 : ℝ) : ℂ)) =
      (((sqrt (1 + T⁻¹ ^ 2)) ^ (-((j : ℝ) + 1 / 3)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((((j : ℝ) + 1 / 3) * δT T : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.log, arg_one_sub_I_inv T hTpos, hnorm_w]
    have hsplit : (↑(Real.log (sqrt (1 + T⁻¹ ^ 2))) + ↑(-δT T) * Complex.I) *
        -(((j : ℝ) + 1 / 3 : ℝ) : ℂ) =
        ((Real.log (sqrt (1 + T⁻¹ ^ 2)) * (-((j : ℝ) + 1 / 3)) : ℝ) : ℂ) +
        Complex.I * ((((j : ℝ) + 1 / 3) * δT T : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (by positivity)]
  have hb_rpow : (b ^ (3 * j + 1))⁻¹ =
      T ^ ((6 * (j : ℝ) + 2) / 3) * (sqrt (1 + T⁻¹ ^ 2)) ^ (-((j : ℝ) + 1 / 3)) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hzpos), ← Real.rpow_neg (le_of_lt hzpos),
      norm_zT_eq T hTpos, Real.mul_rpow (by positivity) (by positivity)]
    have hexp1 : -(((1 : ℝ) / 3) * ((3 * j + 1 : ℕ) : ℝ)) = -((j : ℝ) + 1 / 3) := by
      push_cast; ring
    rw [hexp1]
    congr 1
    rw [← Real.rpow_natCast T 2, ← Real.rpow_neg (le_of_lt hTpos),
      ← Real.rpow_mul (le_of_lt hTpos)]
    congr 1
    ring
  rw [hrot, hcpow, hb_rpow]
  unfold I0_const
  have hcast_mul : (((T ^ ((6 * (j : ℝ) + 2) / 3) * sqrt (1 + T⁻¹ ^ 2) ^ (-((j : ℝ) + 1 / 3)) : ℝ) : ℂ)) =
      (((T ^ ((6 * (j : ℝ) + 2) / 3) : ℝ) : ℂ)) * (((sqrt (1 + T⁻¹ ^ 2) ^ (-((j : ℝ) + 1 / 3)) : ℝ) : ℂ)) :=
    Complex.ofReal_mul _ _
  rw [hcast_mul]
  have hexp_comb : Complex.exp (Complex.I * (θ₀ : ℂ)) *
      Complex.exp (Complex.I * ((3 * (j : ℝ) * θ₀ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((π / 6 * (3 * (j : ℝ) + 1) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((((j : ℝ) + 1 / 3) * δT T : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [θ₀]
    push_cast
    ring
  calc Complex.exp (Complex.I * (θ₀ : ℂ)) *
        ((-1 : ℂ) ^ j * Complex.exp (Complex.I * ((3 * (j : ℝ) * θ₀ : ℝ) : ℂ)) *
          ((↑(T ^ ((6 * (j : ℝ) + 2) / 3)) * ↑(sqrt (1 + T⁻¹ ^ 2) ^ (-((j : ℝ) + 1 / 3)))) *
            ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3))))
      = (-1 : ℂ) ^ j * (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (3 * j) * Complex.exp (-((t : ℂ) ^ 3))) *
          (Complex.exp (Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * ((3 * (j : ℝ) * θ₀ : ℝ) : ℂ))) *
          ↑(T ^ ((6 * (j : ℝ) + 2) / 3)) * ↑(sqrt (1 + T⁻¹ ^ 2) ^ (-((j : ℝ) + 1 / 3))) := by ring
    _ = _ := by rw [hexp_comb]; ring
private lemma I_int_zero_asymptotic (j N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖I_int j 0 (zT T) - ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff_zero j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ ≤
        C * T ^ (-((N : ℝ) + 1) / 3) := by
  let K : ℕ := 2 * j + N + 2
  obtain ⟨C0, hC0pos, hC0⟩ := norm_one_sub_I_mul_cpow_sub_taylor ((j : ℝ) + 1 / 3) (by positivity) K
  let C_extra : ℝ := ∑ k ∈ Finset.range K, ‖I0_const j * binomCoeff ((j : ℝ) + 1 / 3) k‖
  refine ⟨‖I0_const j‖ * C0 + C_extra + 1, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  rw [I_int_zero_exact j T hT]
  let P : ℕ → Prop := fun k => (3 * (k : ℤ) - (6 * (j : ℤ) + 2)) ≤ (N : ℤ)
  have hsum_match :
      ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff_zero j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      ∑ k ∈ (Finset.range K).filter P,
          I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
            (binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k) := by
    let S := (Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ)).filter
      (fun n => 0 ≤ n + (6 * (j : ℤ) + 2) ∧ (n + (6 * (j : ℤ) + 2)) % 3 = 0)
    have h1 : ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
        r_coeff_zero j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
        ∑ n ∈ S, I0_const j * binomCoeff ((j : ℝ) + 1 / 3) ((n + (6 * (j : ℤ) + 2)) / 3).toNat *
          (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold r_coeff_zero
      split_ifs <;> simp
    rw [h1]
    refine Finset.sum_bij'
      (fun n _ => ((n + (6 * (j : ℤ) + 2)) / 3).toNat)
      (fun k _ => 3 * (k : ℤ) - (6 * (j : ℤ) + 2)) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_filter, Finset.mem_range, P, K]
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, P] at hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, P] at hk
      omega
    · intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      set k : ℕ := ((n + (6 * (j : ℤ) + 2)) / 3).toNat
      have hk_eq : (n : ℝ) = 3 * (k : ℝ) - (6 * (j : ℝ) + 2) := by
        have : n = 3 * (k : ℤ) - (6 * (j : ℤ) + 2) := by omega
        exact_mod_cast this
      have hrpow : T ^ (-(n : ℝ) / 3) = T ^ ((6 * (j : ℝ) + 2) / 3) * (T⁻¹) ^ k := by
        rw [hk_eq, ← Real.rpow_natCast (T⁻¹) k, Real.inv_rpow (le_of_lt hTpos),
          ← Real.rpow_neg (le_of_lt hTpos), ← Real.rpow_add hTpos]
        congr 1; ring
      rw [hrpow, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
  rw [hsum_match]
  have hsplit_K :
      I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
        (∑ k ∈ Finset.range K, binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k) =
      (∑ k ∈ (Finset.range K).filter P,
          I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
            (binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k)) +
      (∑ k ∈ (Finset.range K).filter (fun k => ¬ P k),
          I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
            (binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k)) := by
    rw [Finset.mul_sum, Finset.sum_filter_add_sum_filter_not]
  have hdiff :
      I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
          (1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)) ^ (-(((j : ℝ) + 1 / 3 : ℝ) : ℂ)) -
        ∑ k ∈ (Finset.range K).filter P,
          I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
            (binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k) =
      I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
          ((1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)) ^ (-(((j : ℝ) + 1 / 3 : ℝ) : ℂ)) -
            ∑ k ∈ Finset.range K, binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k) +
      ∑ k ∈ (Finset.range K).filter (fun k => ¬ P k),
          I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
            (binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k) := by
    rw [mul_sub, hsplit_K]; ring
  rw [hdiff]
  have hterm1 :
      ‖I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
          ((1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)) ^ (-(((j : ℝ) + 1 / 3 : ℝ) : ℂ)) -
            ∑ k ∈ Finset.range K, binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k)‖ ≤
        ‖I0_const j‖ * C0 * T ^ (-((N : ℝ) + 1) / 3) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hTpos) _)]
    have hrem := hC0 T⁻¹ (by positivity)
    have hpow_le : T ^ ((6 * (j : ℝ) + 2) / 3) * (T⁻¹) ^ K ≤ T ^ (-((N : ℝ) + 1) / 3) := by
      rw [← Real.rpow_natCast (T⁻¹) K, Real.inv_rpow (le_of_lt hTpos),
        ← Real.rpow_neg (le_of_lt hTpos), ← Real.rpow_add hTpos]
      refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
      dsimp only [K]; push_cast; linarith
    calc ‖I0_const j‖ * T ^ ((6 * (j : ℝ) + 2) / 3) *
            ‖(1 - Complex.I * ((T⁻¹ : ℝ) : ℂ)) ^ (-(((j : ℝ) + 1 / 3 : ℝ) : ℂ)) -
              ∑ k ∈ Finset.range K, binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k‖
        ≤ ‖I0_const j‖ * T ^ ((6 * (j : ℝ) + 2) / 3) * (C0 * (T⁻¹) ^ K) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = ‖I0_const j‖ * C0 * (T ^ ((6 * (j : ℝ) + 2) / 3) * (T⁻¹) ^ K) := by ring
      _ ≤ ‖I0_const j‖ * C0 * T ^ (-((N : ℝ) + 1) / 3) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hterm2 :
      ‖∑ k ∈ (Finset.range K).filter (fun k => ¬ P k),
          I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
            (binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k)‖ ≤
        C_extra * T ^ (-((N : ℝ) + 1) / 3) := by
    refine (norm_sum_le _ _).trans ?_
    have hle : ∑ k ∈ (Finset.range K).filter (fun k => ¬ P k),
        ‖I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
          (binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k)‖ ≤
        ∑ k ∈ (Finset.range K).filter (fun k => ¬ P k),
          ‖I0_const j * binomCoeff ((j : ℝ) + 1 / 3) k‖ * T ^ (-((N : ℝ) + 1) / 3) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_range, P] at hk
      have hgt : (N : ℝ) + 1 ≤ 3 * (k : ℝ) - (6 * (j : ℝ) + 2) := by
        have : (N : ℤ) + 1 ≤ 3 * (k : ℤ) - (6 * (j : ℤ) + 2) := by omega
        exact_mod_cast this
      have hpow_le : T ^ ((6 * (j : ℝ) + 2) / 3) * (T⁻¹) ^ k ≤ T ^ (-((N : ℝ) + 1) / 3) := by
        rw [← Real.rpow_natCast (T⁻¹) k, Real.inv_rpow (le_of_lt hTpos),
          ← Real.rpow_neg (le_of_lt hTpos), ← Real.rpow_add hTpos]
        exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      have hrw : I0_const j * (((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) : ℝ) : ℂ) *
          (binomCoeff ((j : ℝ) + 1 / 3) k * ((T⁻¹ : ℝ) : ℂ) ^ k) =
          (I0_const j * binomCoeff ((j : ℝ) + 1 / 3) k) *
            ((((T : ℝ) ^ ((6 * (j : ℝ) + 2) / 3 : ℝ) * (T⁻¹) ^ k : ℝ) : ℂ)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      rw [hrw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
    calc _ ≤ _ := hle
      _ = (∑ k ∈ (Finset.range K).filter (fun k => ¬ P k),
            ‖I0_const j * binomCoeff ((j : ℝ) + 1 / 3) k‖) * T ^ (-((N : ℝ) + 1) / 3) := by
          rw [← Finset.sum_mul]
      _ ≤ C_extra * T ^ (-((N : ℝ) + 1) / 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hTpos) _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
  have hT_rpow_nn : 0 ≤ T ^ (-((N : ℝ) + 1) / 3) := Real.rpow_nonneg (le_of_lt hTpos) _
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ‖I0_const j‖ * C0 * T ^ (-((N : ℝ) + 1) / 3) + C_extra * T ^ (-((N : ℝ) + 1) / 3) :=
        add_le_add hterm1 hterm2
    _ ≤ (‖I0_const j‖ * C0 + C_extra + 1) * T ^ (-((N : ℝ) + 1) / 3) := by nlinarith
private lemma summable_inv_nat_succ_pow (p : ℕ) (hp : 2 ≤ p) :
    Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ p)⁻¹) := by
  have h := (Real.summable_one_div_nat_pow (p := p)).mpr (by omega)
  have hshift := h.comp_injective Nat.succ_injective
  refine hshift.congr fun m => by simp [one_div]
private lemma integral_pow_mul_exp_neg_real (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-a * u) = (n.factorial : ℝ) / a ^ (n + 1) := by
  have hc := integral_pow_mul_exp_neg_complex (a : ℂ) (by simpa using ha) n
  have hre : (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ n * Complex.exp (-(a : ℂ) * (u : ℂ))).re =
      ((n.factorial : ℂ) / (a : ℂ) ^ (n + 1)).re := congrArg Complex.re hc
  have hco : (fun u : ℝ => (u : ℂ) ^ n * Complex.exp (-(a : ℂ) * (u : ℂ))) =
      fun u : ℝ => Complex.ofRealCLM (u ^ n * Real.exp (-a * u)) := by
    ext u
    simp [Complex.ofReal_exp]
  rw [hco, Complex.ofRealCLM.integral_comp_comm (integrableOn_pow_mul_exp_neg_linear a ha n)] at hre
  simpa [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div] using hre
private lemma reg_pair_taylor (j m K : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖(I_int j (m + 1 : ℤ) (zT T) + E_term j m T) -
        ∑ s ∈ Finset.range K,
          (if j + s = 0 then 0
           else ((-1 : ℂ) ^ (j + s) / Complex.I ^ (3 * (j + s) + 1) + Complex.I ^ (j + s + 1)) *
             (((3 * (j + s)).factorial : ℂ) /
               ((s.factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1))) *
             ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ) * (zT T) ^ s)‖ ≤
      (2 * ((3 * (j + K)).factorial : ℝ) /
        ((K.factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + K) + 1))) *
      ‖zT T‖ ^ K * (((m + 1 : ℕ) : ℝ) ^ (3 * (j + K) + 1))⁻¹ := by
  have hTpos : 0 < T := by linarith
  have hMpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hrot := rotate_ray_integral j (m + 1 : ℤ) T (-(π / 4)) hT (le_refl _)
    (by linarith [Real.pi_pos])
  have hv : Complex.exp (Complex.I * ((-(π / 4) : ℝ) : ℂ)) = vRay := by
    unfold vRay; congr 1; push_cast; ring
  rw [hv] at hrot
  let lamPos : ℂ := 2 * π * Complex.I * ((m + 1 : ℕ) : ℂ) * vRay
  have hlamPos_re : lamPos.re = sqrt 2 * π * ((m + 1 : ℕ) : ℝ) := by
    dsimp only [lamPos]
    rw [vRay_eq]
    have h1 : 2 * (π : ℂ) * Complex.I * ((m + 1 : ℕ) : ℂ) *
        (((sqrt 2 / 2 : ℝ) : ℂ) - Complex.I * ((sqrt 2 / 2 : ℝ) : ℂ)) =
        ((sqrt 2 * π * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
        Complex.I * ((sqrt 2 * π * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h1]
    simp
  have hlamPos_pos : 0 < lamPos.re := by rw [hlamPos_re]; positivity
  let lamNeg : ℂ := ((2 * π * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  have hlamNeg_pos : 0 < lamNeg.re := by dsimp only [lamNeg]; simp; positivity
  have hP_sum :
      vRay * ∫ u in Set.Ioi (0 : ℝ),
        (-(vRay * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamPos * (u : ℂ)) =
      ∑ s ∈ Finset.range K,
        ((-1 : ℂ) ^ (j + s) / Complex.I ^ (3 * (j + s) + 1)) *
          (((3 * (j + s)).factorial : ℂ) /
            ((s.factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1))) *
          ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ) * (zT T) ^ s := by
    have hrew : (fun u : ℝ => (-(vRay * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamPos * (u : ℂ))) =
        fun u : ℝ => ∑ s ∈ Finset.range K,
          ((-vRay ^ 3) ^ j * ((-zT T * vRay ^ 3) ^ s / (s.factorial : ℂ))) *
            ((u : ℂ) ^ (3 * (j + s)) * Complex.exp (-lamPos * (u : ℂ))) := by
      ext u
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, ← neg_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
      ring
    rw [hrew, MeasureTheory.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_complex lamPos hlamPos_pos (3 * (j + s))]
      have hv0 : vRay ≠ 0 := by intro h; have := norm_vRay; rw [h, norm_zero] at this; norm_num at this
      have hlam_pow : lamPos ^ (3 * (j + s) + 1) =
          ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1) * (((m + 1 : ℕ) : ℝ) : ℂ) ^ (3 * (j + s) + 1) *
            Complex.I ^ (3 * (j + s) + 1) * vRay ^ (3 * (j + s) + 1) := by
        dsimp only [lamPos]
        rw [mul_pow, mul_pow, mul_pow, mul_pow]
        push_cast; ring
      have hnum_v : vRay * ((-vRay ^ 3) ^ j * (-zT T * vRay ^ 3) ^ s) =
          (-1 : ℂ) ^ (j + s) * (zT T) ^ s * vRay ^ (3 * (j + s) + 1) := by
        rw [← neg_one_mul (vRay ^ 3), mul_pow, ← neg_one_mul (zT T), mul_assoc (-1 : ℂ), mul_pow,
          mul_pow, ← pow_mul, ← pow_mul]
        have h1 : vRay * (vRay ^ (3 * j) * vRay ^ (3 * s)) = vRay ^ (3 * (j + s) + 1) := by
          rw [← pow_add, ← pow_succ']; congr 1; ring
        have h2 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ s = (-1 : ℂ) ^ (j + s) := (pow_add _ _ _).symm
        calc vRay * ((-1 : ℂ) ^ j * vRay ^ (3 * j) * ((-1 : ℂ) ^ s * ((zT T) ^ s * vRay ^ (3 * s))))
            = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ s) * (zT T) ^ s * (vRay * (vRay ^ (3 * j) * vRay ^ (3 * s))) := by ring
          _ = _ := by rw [h1, h2]
      rw [hlam_pow]
      have hfac0 : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hpi0 : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hM0 : (((m + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
      have hvp0 : vRay ^ (3 * (j + s) + 1) ≠ 0 := pow_ne_zero _ hv0
      have hpip0 : ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1) ≠ 0 := pow_ne_zero _ hpi0
      have hMp0 : (((m + 1 : ℕ) : ℝ) : ℂ) ^ (3 * (j + s) + 1) ≠ 0 := pow_ne_zero _ hM0
      have hIp0 : Complex.I ^ (3 * (j + s) + 1) ≠ 0 := pow_ne_zero _ hI0
      have hcastM : ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ) =
          ((((m + 1 : ℕ) : ℝ) : ℂ) ^ (3 * (j + s) + 1))⁻¹ := by
        rw [Complex.ofReal_pow]
      rw [hcastM]
      calc vRay * ((-vRay ^ 3) ^ j * ((-zT T * vRay ^ 3) ^ s / (s.factorial : ℂ)) *
              (((3 * (j + s)).factorial : ℂ) /
                (((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1) * (((m + 1 : ℕ) : ℝ) : ℂ) ^ (3 * (j + s) + 1) *
                  Complex.I ^ (3 * (j + s) + 1) * vRay ^ (3 * (j + s) + 1))))
          = (vRay * ((-vRay ^ 3) ^ j * (-zT T * vRay ^ 3) ^ s)) * ((3 * (j + s)).factorial : ℂ) /
              ((s.factorial : ℂ) * (((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1) * (((m + 1 : ℕ) : ℝ) : ℂ) ^ (3 * (j + s) + 1) *
                Complex.I ^ (3 * (j + s) + 1) * vRay ^ (3 * (j + s) + 1))) := by ring
        _ = ((-1 : ℂ) ^ (j + s) * (zT T) ^ s * vRay ^ (3 * (j + s) + 1)) * ((3 * (j + s)).factorial : ℂ) /
              ((s.factorial : ℂ) * (((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1) * (((m + 1 : ℕ) : ℝ) : ℂ) ^ (3 * (j + s) + 1) *
                Complex.I ^ (3 * (j + s) + 1) * vRay ^ (3 * (j + s) + 1))) := by rw [hnum_v]
        _ = _ := by
            field_simp
    · intro s _
      refine ((integrableOn_pow_mul_exp_neg_linear lamPos.re hlamPos_pos (3 * (j + s))).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_).const_mul _
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu), Complex.norm_exp]
      have hre : (-lamPos * (u : ℂ)).re = -lamPos.re * u := by simp
      rw [hre]
  have hQ_sum :
      Complex.I * ∫ u in Set.Ioi (0 : ℝ),
        (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamNeg * (u : ℂ)) =
      ∑ s ∈ Finset.range K,
        Complex.I ^ (j + s + 1) *
          (((3 * (j + s)).factorial : ℂ) /
            ((s.factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1))) *
          ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ) * (zT T) ^ s := by
    have hI3 : -(Complex.I ^ 3) = Complex.I := by
      calc -(Complex.I ^ 3) = -(Complex.I ^ 2 * Complex.I) := by ring
        _ = Complex.I := by rw [Complex.I_sq]; ring
    have hrew : (fun u : ℝ => (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamNeg * (u : ℂ))) =
        fun u : ℝ => ∑ s ∈ Finset.range K,
          (Complex.I ^ j * ((Complex.I * zT T) ^ s / (s.factorial : ℂ))) *
            ((u : ℂ) ^ (3 * (j + s)) * Complex.exp (-lamNeg * (u : ℂ))) := by
      ext u
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, ← neg_mul, hI3, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
      ring
    rw [hrew, MeasureTheory.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_complex lamNeg hlamNeg_pos (3 * (j + s))]
      dsimp only [lamNeg]
      rw [mul_pow, Complex.ofReal_mul, mul_pow]
      have hIpow : Complex.I * (Complex.I ^ j * Complex.I ^ s) = Complex.I ^ (j + s + 1) := by
        rw [← pow_add, ← pow_succ']
      have hcastM : ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ) =
          ((((m + 1 : ℕ) : ℝ) : ℂ) ^ (3 * (j + s) + 1))⁻¹ := by
        rw [Complex.ofReal_pow]
      rw [hcastM]
      have hfac0 : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hpip0 : ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
      have hMp0 : (((m + 1 : ℕ) : ℝ) : ℂ) ^ (3 * (j + s) + 1) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
      rw [← hIpow]
      field_simp
    · intro s _
      refine ((integrableOn_pow_mul_exp_neg_linear lamNeg.re hlamNeg_pos (3 * (j + s))).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_).const_mul _
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu), Complex.norm_exp]
      have hre : (-lamNeg * (u : ℂ)).re = -lamNeg.re * u := by simp
      rw [hre]
  have hPQ_sum :
      (vRay * ∫ u in Set.Ioi (0 : ℝ),
        (-(vRay * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamPos * (u : ℂ))) +
      (Complex.I * ∫ u in Set.Ioi (0 : ℝ),
        (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamNeg * (u : ℂ))) =
      ∑ s ∈ Finset.range K,
        (if j + s = 0 then 0
         else ((-1 : ℂ) ^ (j + s) / Complex.I ^ (3 * (j + s) + 1) + Complex.I ^ (j + s + 1)) *
           (((3 * (j + s)).factorial : ℂ) /
             ((s.factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1))) *
           ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ) * (zT T) ^ s) := by
    rw [hP_sum, hQ_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hjs
    · have hj0 : j = 0 := by omega
      have hs0 : s = 0 := by omega
      subst hj0; subst hs0
      simp only [add_zero, mul_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.cast_one,
        one_mul]
      have hcancel : (1 : ℂ) / Complex.I + Complex.I = 0 := by
        rw [one_div, Complex.inv_I]; ring
      calc 1 / Complex.I * (1 / ((2 * π : ℝ) : ℂ)) * ((((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) * 1 +
            Complex.I * (1 / ((2 * π : ℝ) : ℂ)) * ((((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) * 1
          = (1 / Complex.I + Complex.I) * (1 / ((2 * π : ℝ) : ℂ)) * ((((m + 1 : ℕ) : ℝ) : ℂ)⁻¹) := by ring
        _ = 0 := by rw [hcancel, zero_mul, zero_mul]
    · ring
  have hrem_pos :
      ‖I_int j (m + 1 : ℤ) (zT T) -
        vRay * ∫ u in Set.Ioi (0 : ℝ),
          (-(vRay * (u : ℂ)) ^ 3) ^ j *
            (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamPos * (u : ℂ))‖ ≤
      (((3 * (j + K)).factorial : ℝ) /
        ((K.factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + K) + 1))) *
      ‖zT T‖ ^ K * (((m + 1 : ℕ) : ℝ) ^ (3 * (j + K) + 1))⁻¹ := by
    rw [hrot, ← mul_sub, norm_mul, norm_vRay, one_mul]
    have hfun_rot : (fun u : ℝ => fInt j (m + 1 : ℤ) (zT T) (vRay * (u : ℂ))) =
        fun u : ℝ => (-(vRay * (u : ℂ)) ^ 3) ^ j *
          Complex.exp (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) * Complex.exp (-lamPos * (u : ℂ)) := by
      ext u
      unfold fInt
      rw [mul_assoc ((-(vRay * (u : ℂ)) ^ 3) ^ j), ← Complex.exp_add]
      congr 2
      dsimp only [lamPos]
      push_cast; ring
    rw [hfun_rot]
    have hint1 : MeasureTheory.IntegrableOn
        (fun u : ℝ => (-(vRay * (u : ℂ)) ^ 3) ^ j *
          Complex.exp (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) * Complex.exp (-lamPos * (u : ℂ)))
        (Set.Ioi (0 : ℝ)) := by
      refine (integrableOn_pow_mul_exp_neg_linear lamPos.re hlamPos_pos (3 * j)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, norm_vRay, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hu0, ← pow_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-zT T * vRay ^ 3 * (u : ℂ) ^ 3).re ≤ 0 := by
        rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, neg_mul, Complex.neg_re]
        have := re_zT_mul_vRay_cube_ge T hT
        nlinarith [pow_nonneg hu0 3, inv_pos.mpr (pow_pos hTpos 2)]
      have hre2 : (-lamPos * (u : ℂ)).re = -lamPos.re * u := by simp
      rw [hre2]
      have he1 : Real.exp (-zT T * vRay ^ 3 * (u : ℂ) ^ 3).re ≤ 1 := Real.exp_le_one_iff.mpr hre1
      calc u ^ (3 * j) * Real.exp (-zT T * vRay ^ 3 * (u : ℂ) ^ 3).re * Real.exp (-lamPos.re * u)
          ≤ u ^ (3 * j) * 1 * Real.exp (-lamPos.re * u) := by gcongr
        _ = u ^ (3 * j) * Real.exp (-lamPos.re * u) := by ring
    have hint2 : MeasureTheory.IntegrableOn
        (fun u : ℝ => (-(vRay * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamPos * (u : ℂ)))
        (Set.Ioi (0 : ℝ)) := by
      have hrew : (fun u : ℝ => (-(vRay * (u : ℂ)) ^ 3) ^ j *
            (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamPos * (u : ℂ))) =
          fun u : ℝ => ∑ s ∈ Finset.range K,
            ((-vRay ^ 3) ^ j * ((-zT T * vRay ^ 3) ^ s / (s.factorial : ℂ))) *
              ((u : ℂ) ^ (3 * (j + s)) * Complex.exp (-lamPos * (u : ℂ))) := by
        ext u; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_pow, ← neg_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]; ring
      rw [hrew]
      refine MeasureTheory.integrable_finsetSum _ fun s _ => ?_
      refine ((integrableOn_pow_mul_exp_neg_linear lamPos.re hlamPos_pos (3 * (j + s))).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_).const_mul _
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu), Complex.norm_exp]
      have hre : (-lamPos * (u : ℂ)).re = -lamPos.re * u := by simp
      rw [hre]
    rw [← MeasureTheory.integral_sub hint1 hint2]
    have hdom_int := (integrableOn_pow_mul_exp_neg_linear lamPos.re hlamPos_pos (3 * (j + K))).const_mul
      (‖zT T‖ ^ K / (K.factorial : ℝ))
    have hle_int : ‖∫ u in Set.Ioi (0 : ℝ),
          ((-(vRay * (u : ℂ)) ^ 3) ^ j * Complex.exp (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) *
              Complex.exp (-lamPos * (u : ℂ)) -
            (-(vRay * (u : ℂ)) ^ 3) ^ j *
              (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
              Complex.exp (-lamPos * (u : ℂ)))‖ ≤
        ∫ u in Set.Ioi (0 : ℝ),
          (‖zT T‖ ^ K / (K.factorial : ℝ)) * (u ^ (3 * (j + K)) * Real.exp (-lamPos.re * u)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on (hint1.sub hint2).norm hdom_int measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 ≤ u := le_of_lt hu
      have hfact : (-(vRay * (u : ℂ)) ^ 3) ^ j * Complex.exp (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) *
            Complex.exp (-lamPos * (u : ℂ)) -
          (-(vRay * (u : ℂ)) ^ 3) ^ j *
            (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamPos * (u : ℂ)) =
          (-(vRay * (u : ℂ)) ^ 3) ^ j *
            (Complex.exp (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) -
              ∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamPos * (u : ℂ)) := by ring
      rw [hfact, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, norm_vRay, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hu0, ← pow_mul, Complex.norm_exp]
      have hre1 : (-zT T * vRay ^ 3 * (u : ℂ) ^ 3).re ≤ 0 := by
        rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, neg_mul, Complex.neg_re]
        have := re_zT_mul_vRay_cube_ge T hT
        nlinarith [pow_nonneg hu0 3, inv_pos.mpr (pow_pos hTpos 2)]
      have htay := norm_exp_sub_taylor_le (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) hre1 K
      have hwnorm : ‖-zT T * vRay ^ 3 * (u : ℂ) ^ 3‖ = ‖zT T‖ * u ^ 3 := by
        rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_vRay, one_pow, mul_one, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hu0]
      rw [hwnorm, mul_pow, ← pow_mul] at htay
      have hre2 : (-lamPos * (u : ℂ)).re = -lamPos.re * u := by simp
      rw [hre2]
      calc u ^ (3 * j) *
            ‖Complex.exp (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) -
              ∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)‖ *
            Real.exp (-lamPos.re * u)
          ≤ u ^ (3 * j) * (‖zT T‖ ^ K * u ^ (3 * K) / (K.factorial : ℝ)) * Real.exp (-lamPos.re * u) := by
            gcongr
        _ = (‖zT T‖ ^ K / (K.factorial : ℝ)) * (u ^ (3 * (j + K)) * Real.exp (-lamPos.re * u)) := by
            rw [mul_add, pow_add]; ring
    rw [MeasureTheory.integral_const_mul,
      integral_pow_mul_exp_neg_real lamPos.re hlamPos_pos (3 * (j + K)), hlamPos_re, mul_pow] at hle_int
    refine hle_int.trans_eq ?_
    ring
  have hrem_neg :
      ‖E_term j m T -
        Complex.I * ∫ u in Set.Ioi (0 : ℝ),
          (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
            (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamNeg * (u : ℂ))‖ ≤
      (((3 * (j + K)).factorial : ℝ) /
        ((K.factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + K) + 1))) *
      ‖zT T‖ ^ K * (((m + 1 : ℕ) : ℝ) ^ (3 * (j + K) + 1))⁻¹ := by
    unfold E_term
    rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
    have hfun_E : (fun u : ℝ => (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
          Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * ↑π * ((m + 1 : ℕ) : ℂ) * (u : ℂ))) =
        fun u : ℝ => (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
          Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3) * Complex.exp (-lamNeg * (u : ℂ)) := by
      ext u
      rw [mul_assoc ((-(Complex.I * (u : ℂ)) ^ 3) ^ j), ← Complex.exp_add]
      congr 2; dsimp only [lamNeg]; push_cast; ring
    have hint1 : MeasureTheory.IntegrableOn
        (fun u : ℝ => (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
          Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3) * Complex.exp (-lamNeg * (u : ℂ)))
        (Set.Ioi (0 : ℝ)) := by
      rw [← hfun_E]
      exact integrableOn_E_integrand j m T hT
    have hint2 : MeasureTheory.IntegrableOn
        (fun u : ℝ => (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamNeg * (u : ℂ)))
        (Set.Ioi (0 : ℝ)) := by
      have hI3 : -(Complex.I ^ 3) = Complex.I := by
        calc -(Complex.I ^ 3) = -(Complex.I ^ 2 * Complex.I) := by ring
          _ = Complex.I := by rw [Complex.I_sq]; ring
      have hrew : (fun u : ℝ => (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
            (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamNeg * (u : ℂ))) =
          fun u : ℝ => ∑ s ∈ Finset.range K,
            (Complex.I ^ j * ((Complex.I * zT T) ^ s / (s.factorial : ℂ))) *
              ((u : ℂ) ^ (3 * (j + s)) * Complex.exp (-lamNeg * (u : ℂ))) := by
        ext u; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [mul_pow, ← neg_mul, hI3, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]; ring
      rw [hrew]
      refine MeasureTheory.integrable_finsetSum _ fun s _ => ?_
      refine ((integrableOn_pow_mul_exp_neg_linear lamNeg.re hlamNeg_pos (3 * (j + s))).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_).const_mul _
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu), Complex.norm_exp]
      have hre : (-lamNeg * (u : ℂ)).re = -lamNeg.re * u := by simp
      rw [hre]
    rw [hfun_E, ← MeasureTheory.integral_sub hint1 hint2]
    have hdom_int := (integrableOn_pow_mul_exp_neg_linear lamNeg.re hlamNeg_pos (3 * (j + K))).const_mul
      (‖zT T‖ ^ K / (K.factorial : ℝ))
    have hle_int : ‖∫ u in Set.Ioi (0 : ℝ),
          ((-(Complex.I * (u : ℂ)) ^ 3) ^ j * Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3) *
              Complex.exp (-lamNeg * (u : ℂ)) -
            (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
              (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
              Complex.exp (-lamNeg * (u : ℂ)))‖ ≤
        ∫ u in Set.Ioi (0 : ℝ),
          (‖zT T‖ ^ K / (K.factorial : ℝ)) * (u ^ (3 * (j + K)) * Real.exp (-lamNeg.re * u)) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on (hint1.sub hint2).norm hdom_int measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 ≤ u := le_of_lt hu
      have hfact : (-(Complex.I * (u : ℂ)) ^ 3) ^ j * Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3) *
            Complex.exp (-lamNeg * (u : ℂ)) -
          (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
            (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamNeg * (u : ℂ)) =
          (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
            (Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3) -
              ∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamNeg * (u : ℂ)) := by ring
      rw [hfact, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hu0, ← pow_mul, Complex.norm_exp]
      have hre1 : (Complex.I * zT T * (u : ℂ) ^ 3).re ≤ 0 := by
        rw [← Complex.ofReal_pow, Complex.mul_re, re_I_mul_zT, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        have : 0 ≤ (T ^ 2)⁻¹ * u ^ 3 := by positivity
        linarith
      have htay := norm_exp_sub_taylor_le (Complex.I * zT T * (u : ℂ) ^ 3) hre1 K
      have hwnorm : ‖Complex.I * zT T * (u : ℂ) ^ 3‖ = ‖zT T‖ * u ^ 3 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hu0]
      rw [hwnorm, mul_pow, ← pow_mul] at htay
      have hre2 : (-lamNeg * (u : ℂ)).re = -lamNeg.re * u := by simp
      rw [hre2]
      calc u ^ (3 * j) *
            ‖Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3) -
              ∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)‖ *
            Real.exp (-lamNeg.re * u)
          ≤ u ^ (3 * j) * (‖zT T‖ ^ K * u ^ (3 * K) / (K.factorial : ℝ)) * Real.exp (-lamNeg.re * u) := by
            gcongr
        _ = (‖zT T‖ ^ K / (K.factorial : ℝ)) * (u ^ (3 * (j + K)) * Real.exp (-lamNeg.re * u)) := by
            rw [mul_add, pow_add]; ring
    rw [MeasureTheory.integral_const_mul,
      integral_pow_mul_exp_neg_real lamNeg.re hlamNeg_pos (3 * (j + K))] at hle_int
    have hlamNeg_ge : sqrt 2 * π * ((m + 1 : ℕ) : ℝ) ≤ lamNeg.re := by
      dsimp only [lamNeg]; simp only [Complex.ofReal_re]
      have hsq2 : sqrt 2 ≤ 2 := by
        calc sqrt 2 ≤ sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
          _ = 2 := by norm_num
      have h1 : sqrt 2 * π ≤ 2 * π :=
        mul_le_mul_of_nonneg_right hsq2 (le_of_lt Real.pi_pos)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hMpos)
    have hdiv_le : ((3 * (j + K)).factorial : ℝ) / lamNeg.re ^ (3 * (j + K) + 1) ≤
        ((3 * (j + K)).factorial : ℝ) / (sqrt 2 * π * ((m + 1 : ℕ) : ℝ)) ^ (3 * (j + K) + 1) := by
      gcongr
    refine hle_int.trans ?_
    calc (‖zT T‖ ^ K / (K.factorial : ℝ)) * (((3 * (j + K)).factorial : ℝ) / lamNeg.re ^ (3 * (j + K) + 1))
        ≤ (‖zT T‖ ^ K / (K.factorial : ℝ)) *
            (((3 * (j + K)).factorial : ℝ) /
              (sqrt 2 * π * ((m + 1 : ℕ) : ℝ)) ^ (3 * (j + K) + 1)) := by
          gcongr
      _ = _ := by rw [mul_pow]; ring
  rw [← hPQ_sum]
  have hsplit : (I_int j (m + 1 : ℤ) (zT T) + E_term j m T) -
      ((vRay * ∫ u in Set.Ioi (0 : ℝ),
        (-(vRay * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamPos * (u : ℂ))) +
      (Complex.I * ∫ u in Set.Ioi (0 : ℝ),
        (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
          (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
          Complex.exp (-lamNeg * (u : ℂ)))) =
      (I_int j (m + 1 : ℤ) (zT T) -
        vRay * ∫ u in Set.Ioi (0 : ℝ),
          (-(vRay * (u : ℂ)) ^ 3) ^ j *
            (∑ s ∈ Finset.range K, (-zT T * vRay ^ 3 * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamPos * (u : ℂ))) +
      (E_term j m T -
        Complex.I * ∫ u in Set.Ioi (0 : ℝ),
          (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
            (∑ s ∈ Finset.range K, (Complex.I * zT T * (u : ℂ) ^ 3) ^ s / (s.factorial : ℂ)) *
            Complex.exp (-lamNeg * (u : ℂ))) := by ring
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hrem_pos hrem_neg
    _ = _ := by ring
private lemma summable_reg_series (j : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    Summable (fun m : ℕ => I_int j (m + 1 : ℤ) (zT T) + E_term j m T) := by
  let a0 : ℕ → ℂ := fun m =>
    if j + 0 = 0 then 0
    else ((-1 : ℂ) ^ (j + 0) / Complex.I ^ (3 * (j + 0) + 1) + Complex.I ^ (j + 0 + 1)) *
      (((3 * (j + 0)).factorial : ℂ) /
        (((0 : ℕ).factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + 0) + 1))) *
      ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + 0) + 1) : ℝ)⁻¹ : ℂ) * (zT T) ^ 0
  have ha0_sum : Summable a0 := by
    by_cases hj : j = 0
    · subst hj; simp [a0]
    · have hp : 2 ≤ 3 * (j + 0) + 1 := by omega
      have hreal := summable_inv_nat_succ_pow (3 * (j + 0) + 1) hp
      have hcomp : Summable (fun m : ℕ => ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + 0) + 1) : ℝ)⁻¹ : ℂ)) :=
        (Complex.summable_ofReal.mpr hreal).congr fun m => Complex.ofReal_inv _
      let c0 : ℂ := ((-1 : ℂ) ^ (j + 0) / Complex.I ^ (3 * (j + 0) + 1) + Complex.I ^ (j + 0 + 1)) *
        (((3 * (j + 0)).factorial : ℂ) /
          (((0 : ℕ).factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + 0) + 1)))
      have hmul := (hcomp.mul_left c0).mul_right ((zT T) ^ 0)
      refine hmul.congr fun m => ?_
      simp [a0, c0, hj]
  have hrem_sum : Summable (fun m : ℕ => (I_int j (m + 1 : ℤ) (zT T) + E_term j m T) - a0 m) := by
    have hdom : Summable (fun m : ℕ =>
        (2 * ((3 * (j + 1)).factorial : ℝ) /
          (((1 : ℕ).factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + 1) + 1))) *
        ‖zT T‖ ^ 1 * (((m + 1 : ℕ) : ℝ) ^ (3 * (j + 1) + 1))⁻¹) :=
      (summable_inv_nat_succ_pow (3 * (j + 1) + 1) (by omega)).mul_left _
    refine Summable.of_norm_bounded hdom fun m => ?_
    have h := reg_pair_taylor j m 1 T hT
    simpa [a0] using h
  have hadd := hrem_sum.add ha0_sum
  refine hadd.congr fun m => by ring
private lemma reg_series_z_approx (j K : ℕ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖(∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + E_term j m T)) -
        ∑ s ∈ Finset.range K, seriesZCoeff j s * (zT T) ^ s‖ ≤
      C * (T ^ 2)⁻¹ ^ K := by
  let S_inv : ℝ := ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ (3 * (j + K) + 1))⁻¹
  let C1 : ℝ := (2 * ((3 * (j + K)).factorial : ℝ) /
      ((K.factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + K) + 1))) * 2 ^ K * S_inv
  refine ⟨C1 + 1, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  let term : ℕ → ℕ → ℂ := fun m s =>
    if j + s = 0 then 0
    else ((-1 : ℂ) ^ (j + s) / Complex.I ^ (3 * (j + s) + 1) + Complex.I ^ (j + s + 1)) *
      (((3 * (j + s)).factorial : ℂ) /
        ((s.factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1))) *
      ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ) * (zT T) ^ s
  have hterm_sum : ∀ s ∈ Finset.range K, Summable (fun m : ℕ => term m s) := by
    intro s _
    by_cases hjs : j + s = 0
    · simp [term, hjs]
    · have hp : 2 ≤ 3 * (j + s) + 1 := by omega
      have hcomp : Summable (fun m : ℕ => ((((m + 1 : ℕ) : ℝ) ^ (3 * (j + s) + 1) : ℝ)⁻¹ : ℂ)) :=
        (Complex.summable_ofReal.mpr (summable_inv_nat_succ_pow _ hp)).congr fun m => Complex.ofReal_inv _
      let cs : ℂ := ((-1 : ℂ) ^ (j + s) / Complex.I ^ (3 * (j + s) + 1) + Complex.I ^ (j + s + 1)) *
        (((3 * (j + s)).factorial : ℂ) /
          ((s.factorial : ℂ) * ((2 * π : ℝ) : ℂ) ^ (3 * (j + s) + 1)))
      refine ((hcomp.mul_left cs).mul_right ((zT T) ^ s)).congr fun m => ?_
      simp only [term, cs, hjs, ↓reduceIte]
  have hterm_tsum : ∀ s ∈ Finset.range K, (∑' m : ℕ, term m s) = seriesZCoeff j s * (zT T) ^ s := by
    intro s _
    unfold seriesZCoeff
    by_cases hjs : j + s = 0
    · simp [term, hjs]
    · simp only [term, hjs, ↓reduceIte]
      rw [tsum_mul_right, tsum_mul_left]
  have hfin_tsum : (∑' m : ℕ, ∑ s ∈ Finset.range K, term m s) =
      ∑ s ∈ Finset.range K, seriesZCoeff j s * (zT T) ^ s := by
    rw [Summable.tsum_finsetSum hterm_sum]
    exact Finset.sum_congr rfl hterm_tsum
  have hsum_fin : Summable (fun m : ℕ => ∑ s ∈ Finset.range K, term m s) :=
    summable_sum fun s hs => hterm_sum s hs
  rw [← hfin_tsum, ← (summable_reg_series j T hT).tsum_sub hsum_fin]
  have hdom : Summable (fun m : ℕ =>
      (2 * ((3 * (j + K)).factorial : ℝ) /
        ((K.factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + K) + 1))) *
      ‖zT T‖ ^ K * (((m + 1 : ℕ) : ℝ) ^ (3 * (j + K) + 1))⁻¹) :=
    (summable_inv_nat_succ_pow (3 * (j + K) + 1) (by omega)).mul_left _
  have hle1 : ‖∑' m : ℕ, ((I_int j (m + 1 : ℤ) (zT T) + E_term j m T) - ∑ s ∈ Finset.range K, term m s)‖ ≤
      ∑' m : ℕ, ‖(I_int j (m + 1 : ℤ) (zT T) + E_term j m T) - ∑ s ∈ Finset.range K, term m s‖ :=
    norm_tsum_le_tsum_norm ((summable_reg_series j T hT).sub hsum_fin).norm
  have hle2 : (∑' m : ℕ, ‖(I_int j (m + 1 : ℤ) (zT T) + E_term j m T) - ∑ s ∈ Finset.range K, term m s‖) ≤
      ∑' m : ℕ, (2 * ((3 * (j + K)).factorial : ℝ) /
        ((K.factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + K) + 1))) *
        ‖zT T‖ ^ K * (((m + 1 : ℕ) : ℝ) ^ (3 * (j + K) + 1))⁻¹ := by
    refine Summable.tsum_le_tsum (fun m => reg_pair_taylor j m K T hT)
      ((summable_reg_series j T hT).sub hsum_fin).norm hdom
  rw [tsum_mul_left] at hle2
  have hzK : ‖zT T‖ ^ K ≤ 2 ^ K * (T ^ 2)⁻¹ ^ K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_zT_le T (by linarith)) K
  have hS_nn : 0 ≤ S_inv := tsum_nonneg fun m => by positivity
  calc _ ≤ _ := hle1.trans hle2
    _ = (2 * ((3 * (j + K)).factorial : ℝ) /
          ((K.factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + K) + 1))) *
        ‖zT T‖ ^ K * S_inv := rfl
    _ ≤ (2 * ((3 * (j + K)).factorial : ℝ) /
          ((K.factorial : ℝ) * (sqrt 2 * π) ^ (3 * (j + K) + 1))) *
        (2 ^ K * (T ^ 2)⁻¹ ^ K) * S_inv := by gcongr
    _ = C1 * (T ^ 2)⁻¹ ^ K := by dsimp only [C1]; ring
    _ ≤ (C1 + 1) * (T ^ 2)⁻¹ ^ K := by nlinarith [pow_nonneg (inv_nonneg.mpr (sq_nonneg T)) K]
private lemma reg_series_asymptotic (j N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖(∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + E_term j m T)) -
        ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff_series j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ ≤
      C * T ^ (-((N : ℝ) + 1) / 3) := by
  let K : ℕ := N + 1
  obtain ⟨Cz, hCzpos, hCz⟩ := reg_series_z_approx j K (by omega)
  let C_ex : ℝ := ∑ s ∈ Finset.range K, ∑ r ∈ Finset.range (s + 1),
    ‖seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)‖
  refine ⟨Cz + C_ex + 1, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hexpand :
      ∑ s ∈ Finset.range K, seriesZCoeff j s * (zT T) ^ s =
      ∑ s ∈ Finset.range K, ∑ r ∈ Finset.range (s + 1),
        (seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
          (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hzpow : (zT T) ^ s = ∑ r ∈ Finset.range (s + 1),
        ((Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
          (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ) := by
      unfold zT
      rw [add_pow]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [mul_pow, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
      have hTp : ((T ^ 3)⁻¹) ^ r * ((T ^ 2)⁻¹) ^ (s - r) =
          T ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) := by
        rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← mul_inv, ← pow_add,
          ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hTpos)]
        congr 1
        have hnat : 3 * r + 2 * (s - r) = 2 * s + r := by omega
        rw [hnat]
        push_cast; ring
      rw [← hTp, Complex.ofReal_mul]
      ring
    rw [hzpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  let P : ℕ → ℕ → Prop := fun s r => 3 * (2 * s + r) ≤ N
  have hmatch :
      ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
        r_coeff_series j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      ∑ s ∈ Finset.range K, ∑ r ∈ (Finset.range (s + 1)).filter (P s),
        (seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
          (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ) := by
    let S := (Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ)).filter (fun n => 0 ≤ n ∧ n % 3 = 0)
    have h1 : ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
        r_coeff_series j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
        ∑ p ∈ Finset.range (N / 3 + 1),
          (∑ s ∈ Finset.range (p + 1),
            if 2 * s ≤ p ∧ p ≤ 3 * s then
              (seriesZCoeff j s * (Nat.choose s (p - 2 * s) : ℂ) * Complex.I ^ (3 * s - p)) *
                (((T : ℝ) ^ (-((3 * p : ℕ) : ℝ) / 3) : ℝ) : ℂ)
            else 0) := by
      have hfilt : ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff_series j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
          ∑ n ∈ S, r_coeff_series j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold r_coeff_series
        split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij' (fun n _ => (n / 3).toNat) (fun p _ => 3 * (p : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
        simp only [Finset.mem_range]; omega
      · intro p hp
        simp only [Finset.mem_range] at hp
        simp only [S, Finset.mem_filter, Finset.mem_Icc]; omega
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn; omega
      · intro p hp
        simp only [Finset.mem_range] at hp; omega
      · intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
        unfold r_coeff_series
        simp only [hn.2, and_self, ↓reduceIte, Finset.sum_mul]
        set p : ℕ := (n / 3).toNat
        have hnp : (n : ℝ) = ((3 * p : ℕ) : ℝ) := by
          have : n = 3 * (p : ℤ) := by omega
          exact_mod_cast this
        rw [hnp]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> simp
    rw [h1]
    have h2 :
        ∑ p ∈ Finset.range (N / 3 + 1),
          (∑ s ∈ Finset.range (p + 1),
            if 2 * s ≤ p ∧ p ≤ 3 * s then
              (seriesZCoeff j s * (Nat.choose s (p - 2 * s) : ℂ) * Complex.I ^ (3 * s - p)) *
                (((T : ℝ) ^ (-((3 * p : ℕ) : ℝ) / 3) : ℝ) : ℂ)
            else 0) =
        ∑ p ∈ Finset.range (N / 3 + 1),
          ∑ s ∈ Finset.range K,
            if 2 * s ≤ p ∧ p ≤ 3 * s then
              (seriesZCoeff j s * (Nat.choose s (p - 2 * s) : ℂ) * Complex.I ^ (3 * s - p)) *
                (((T : ℝ) ^ (-((3 * p : ℕ) : ℝ) / 3) : ℝ) : ℂ)
            else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpK : p + 1 ≤ K := by simp only [Finset.mem_range] at hp; dsimp only [K]; omega
      refine Finset.sum_subset (Finset.range_mono hpK) fun s _ hs => ?_
      simp only [Finset.mem_range] at hs
      have hnot : ¬ (2 * s ≤ p ∧ p ≤ 3 * s) := by omega
      simp [hnot]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun p _ => p - 2 * s) (fun r _ => 2 * s + r) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_range, P]; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, P] at hr
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, P] at hr; omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      have h1 : 2 * s + (p - 2 * s) = p := by omega
      have h2 : s - (p - 2 * s) = 3 * s - p := by omega
      rw [h1, h2]
  have hsplit_sr :
      ∑ s ∈ Finset.range K, seriesZCoeff j s * (zT T) ^ s =
      (∑ s ∈ Finset.range K, ∑ r ∈ (Finset.range (s + 1)).filter (P s),
        (seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
          (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ)) +
      (∑ s ∈ Finset.range K, ∑ r ∈ (Finset.range (s + 1)).filter (fun r => ¬ P s r),
        (seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
          (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ)) := by
    rw [hexpand, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hmatch]
  have hrew_diff :
      (∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + E_term j m T)) -
        ∑ s ∈ Finset.range K, ∑ r ∈ (Finset.range (s + 1)).filter (P s),
          (seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
            (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ) =
      ((∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + E_term j m T)) -
        ∑ s ∈ Finset.range K, seriesZCoeff j s * (zT T) ^ s) +
      (∑ s ∈ Finset.range K, ∑ r ∈ (Finset.range (s + 1)).filter (fun r => ¬ P s r),
        (seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
          (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ)) := by
    rw [hsplit_sr]; ring
  rw [hrew_diff]
  have h1 : ‖(∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + E_term j m T)) -
        ∑ s ∈ Finset.range K, seriesZCoeff j s * (zT T) ^ s‖ ≤
      Cz * T ^ (-((N : ℝ) + 1) / 3) := by
    refine (hCz T hT).trans ?_
    have hpow : (T ^ 2)⁻¹ ^ K ≤ T ^ (-((N : ℝ) + 1) / 3) := by
      rw [inv_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hTpos)]
      refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
      dsimp only [K]; push_cast; linarith
    exact mul_le_mul_of_nonneg_left hpow (le_of_lt hCzpos)
  have h2 : ‖∑ s ∈ Finset.range K, ∑ r ∈ (Finset.range (s + 1)).filter (fun r => ¬ P s r),
        (seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
          (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ)‖ ≤
      C_ex * T ^ (-((N : ℝ) + 1) / 3) := by
    refine (norm_sum_le _ _).trans ?_
    have hle : ∑ s ∈ Finset.range K,
          ‖∑ r ∈ (Finset.range (s + 1)).filter (fun r => ¬ P s r),
            (seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
              (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ)‖ ≤
        ∑ s ∈ Finset.range K,
          (∑ r ∈ Finset.range (s + 1), ‖seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)‖) *
            T ^ (-((N : ℝ) + 1) / 3) := by
      refine Finset.sum_le_sum fun s _ => ?_
      refine (norm_sum_le _ _).trans ?_
      have hinner : ∑ r ∈ (Finset.range (s + 1)).filter (fun r => ¬ P s r),
            ‖(seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)) *
              (((T : ℝ) ^ (-((3 * (2 * s + r) : ℕ) : ℝ) / 3) : ℝ) : ℂ)‖ ≤
          ∑ r ∈ (Finset.range (s + 1)).filter (fun r => ¬ P s r),
            ‖seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)‖ *
              T ^ (-((N : ℝ) + 1) / 3) := by
        refine Finset.sum_le_sum fun r hr => ?_
        simp only [Finset.mem_filter, P] at hr
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hTpos) _)]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 ?_) (norm_nonneg _)
        have hgt : N + 1 ≤ 3 * (2 * s + r) := by omega
        have hgtR : (N : ℝ) + 1 ≤ ((3 * (2 * s + r) : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith
      calc _ ≤ _ := hinner
        _ = (∑ r ∈ (Finset.range (s + 1)).filter (fun r => ¬ P s r),
              ‖seriesZCoeff j s * (Nat.choose s r : ℂ) * Complex.I ^ (s - r)‖) *
              T ^ (-((N : ℝ) + 1) / 3) := by rw [← Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)
              (Real.rpow_nonneg (le_of_lt hTpos) _)
    calc _ ≤ _ := hle
      _ = C_ex * T ^ (-((N : ℝ) + 1) / 3) := by dsimp only [C_ex]; rw [← Finset.sum_mul]
  have hT_nn : 0 ≤ T ^ (-((N : ℝ) + 1) / 3) := Real.rpow_nonneg (le_of_lt hTpos) _
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Cz * T ^ (-((N : ℝ) + 1) / 3) + C_ex * T ^ (-((N : ℝ) + 1) / 3) := add_le_add h1 h2
    _ ≤ (Cz + C_ex + 1) * T ^ (-((N : ℝ) + 1) / 3) := by nlinarith
theorem R_part_asymptotic (j N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖R_part j T - ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ ≤
        C * T ^ (-((N : ℝ) + 1) / 3) := by
  obtain ⟨C1, hC1pos, hC1⟩ := I_int_zero_asymptotic j N
  obtain ⟨C2, hC2pos, hC2⟩ := reg_series_asymptotic j N
  refine ⟨C1 + C2, by positivity, fun T hT => ?_⟩
  have hconst_sum :
      ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
        (if j = 0 ∧ n = 0 then (1 / 2 : ℂ) else 0) * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      if j = 0 then (1 / 2 : ℂ) else 0 := by
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (0 : ℤ)]
    · by_cases hj : j = 0 <;> simp [hj]
    · intro n _ hn0
      simp [hn0]
    · intro habs; exact absurd h0mem habs
  have hsum_split :
      ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
        r_coeff j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      (if j = 0 then (1 / 2 : ℂ) else 0) +
      (∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
        r_coeff_zero j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) +
      (∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
        r_coeff_series j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) := by
    unfold r_coeff
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hconst_sum]
  rw [R_part, hsum_split]
  have hdiff :
      ((if j = 0 then (1 / 2 : ℂ) else 0) + I_int j 0 (zT T) +
        ∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + E_term j m T)) -
      ((if j = 0 then (1 / 2 : ℂ) else 0) +
        ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff_zero j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) +
        ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff_series j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) =
      (I_int j 0 (zT T) - ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff_zero j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) +
      ((∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + E_term j m T)) -
        ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff_series j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) := by ring
  rw [hdiff]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ C1 * T ^ (-((N : ℝ) + 1) / 3) + C2 * T ^ (-((N : ℝ) + 1) / 3) :=
        add_le_add (hC1 T hT) (hC2 T hT)
    _ = (C1 + C2) * T ^ (-((N : ℝ) + 1) / 3) := by ring
private lemma cos_δT_half_sq (T : ℝ) :
    cos (δT T / 2) ^ 2 = (1 + (sqrt (1 + T⁻¹ ^ 2))⁻¹) / 2 := by
  have h1 : cos (δT T) = 2 * cos (δT T / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (δT T / 2)
    rwa [show 2 * (δT T / 2) = δT T by ring] at this
  have h2 : cos (δT T) = (sqrt (1 + T⁻¹ ^ 2))⁻¹ := by
    rw [δT, Real.cos_arctan, one_div]
  linarith
private lemma sin_δT_half_sq (T : ℝ) :
    sin (δT T / 2) ^ 2 = (1 - (sqrt (1 + T⁻¹ ^ 2))⁻¹) / 2 := by
  have h1 : sin (δT T / 2) ^ 2 + cos (δT T / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [cos_δT_half_sq] at h1
  linarith
private lemma cos_δT_half_pos (T : ℝ) (hT : 10 ≤ T) : 0 < cos (δT T / 2) := by
  have h1 := δT_pos T (by linarith)
  have h2 := δT_lt_pi_div_six T hT
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
private lemma sin_δT_half_pos (T : ℝ) (hT : 10 ≤ T) : 0 < sin (δT T / 2) := by
  have h1 := δT_pos T (by linarith)
  have h2 := δT_lt_pi_div_six T hT
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
private lemma cos_δT_half_ge (T : ℝ) (hT : 10 ≤ T) : (3 / 4 : ℝ) ≤ cos (δT T / 2) := by
  have hTpos : 0 < T := by linarith
  have hT1 : T⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hT
  have hT0 : 0 ≤ T⁻¹ := by positivity
  have hR_le : sqrt (1 + T⁻¹ ^ 2) ≤ 1 + T⁻¹ ^ 2 := by
    have h1 : 1 ≤ 1 + T⁻¹ ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hR_le2 : sqrt (1 + T⁻¹ ^ 2) ≤ 101 / 100 := by
    have : T⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
    linarith
  have hinv : (100 / 101 : ℝ) ≤ (sqrt (1 + T⁻¹ ^ 2))⁻¹ := by
    rw [show (100 / 101 : ℝ) = (101 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) hR_le2
  have hsq : (3 / 4 : ℝ) ^ 2 ≤ cos (δT T / 2) ^ 2 := by
    rw [cos_δT_half_sq]; linarith
  have hpos := cos_δT_half_pos T hT
  nlinarith
private lemma inv_sqrt_zT_sin_bounds (T : ℝ) (hT : 10 ≤ T) :
    (1 / 4 : ℝ) ≤ (sqrt ‖zT T‖)⁻¹ * sin (δT T / 2) ∧
    (sqrt ‖zT T‖)⁻¹ * sin (δT T / 2) ≤ 1 / 2 ∧
    1 / 2 - (sqrt ‖zT T‖)⁻¹ * sin (δT T / 2) ≤ T⁻¹ := by
  have hTpos : 0 < T := by linarith
  have hzpos : 0 < ‖zT T‖ := norm_zT_pos T hTpos
  set R : ℝ := sqrt (1 + T⁻¹ ^ 2)
  have hRpos : 0 < R := by positivity
  have hRsq : R ^ 2 = 1 + T⁻¹ ^ 2 := Real.sq_sqrt (by positivity)
  have hR_ge1 : 1 ≤ R := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg T⁻¹])
  have hR_le : R ≤ 1 + T⁻¹ ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg T⁻¹]⟩
  have hsq_eq : ((sqrt ‖zT T‖)⁻¹ * sin (δT T / 2)) ^ 2 =
      (2 * (1 + T⁻¹ ^ 2) * (R + 1))⁻¹ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hzpos), sin_δT_half_sq, norm_zT_eq T hTpos]
    have hR1 : R + 1 ≠ 0 := by linarith
    have hdiff : R - 1 = T⁻¹ ^ 2 / (R + 1) := by
      rw [eq_div_iff hR1]; nlinarith [hRsq]
    have h1 : 1 - R⁻¹ = T⁻¹ ^ 2 / (R * (R + 1)) := by
      have : 1 - R⁻¹ = (R - 1) / R := by field_simp
      rw [this, hdiff]; field_simp
    rw [h1]
    have hRdef : sqrt (1 + T⁻¹ ^ 2) = R := rfl
    rw [hRdef, ← hRsq]
    field_simp
  have hval_pos : 0 ≤ (sqrt ‖zT T‖)⁻¹ * sin (δT T / 2) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (le_of_lt (sin_δT_half_pos T hT))
  have hT1 : T⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hT
  have hT0 : 0 ≤ T⁻¹ := by positivity
  have hTsq : T⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have hdenom_ge : 4 ≤ 2 * (1 + T⁻¹ ^ 2) * (R + 1) := by nlinarith
  have hdenom_le : 2 * (1 + T⁻¹ ^ 2) * (R + 1) ≤ 16 := by nlinarith
  have hlo : (1 / 4 : ℝ) ≤ (sqrt ‖zT T‖)⁻¹ * sin (δT T / 2) := by
    have h1 : (1 / 4 : ℝ) ^ 2 ≤ ((sqrt ‖zT T‖)⁻¹ * sin (δT T / 2)) ^ 2 := by
      rw [hsq_eq, show (1 / 4 : ℝ) ^ 2 = (16 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) hdenom_le
    nlinarith
  have hhi : (sqrt ‖zT T‖)⁻¹ * sin (δT T / 2) ≤ 1 / 2 := by
    have h1 : ((sqrt ‖zT T‖)⁻¹ * sin (δT T / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [hsq_eq, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) hdenom_ge
    nlinarith
  have herr : 1 / 2 - (sqrt ‖zT T‖)⁻¹ * sin (δT T / 2) ≤ T⁻¹ := by
    have hsq_diff : (1 / 2 : ℝ) ^ 2 - ((sqrt ‖zT T‖)⁻¹ * sin (δT T / 2)) ^ 2 ≤ T⁻¹ ^ 2 := by
      rw [hsq_eq]
      have hden_pos : 0 < 2 * (1 + T⁻¹ ^ 2) * (R + 1) := by positivity
      have hnum : 2 * (1 + T⁻¹ ^ 2) * (R + 1) - 4 ≤ 8 * T⁻¹ ^ 2 := by nlinarith
      rw [show (1 / 2 : ℝ) ^ 2 - (2 * (1 + T⁻¹ ^ 2) * (R + 1))⁻¹ =
          (2 * (1 + T⁻¹ ^ 2) * (R + 1) - 4) / (4 * (2 * (1 + T⁻¹ ^ 2) * (R + 1))) by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hTsq_le : T⁻¹ ^ 2 ≤ (1 / 2) * T⁻¹ := by nlinarith
    nlinarith
  exact ⟨hlo, hhi, herr⟩
private lemma inv_sqrt_zT_cos_bounds (T : ℝ) (hT : 10 ≤ T) :
    T / 2 ≤ (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) ∧
    (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) ≤ T ∧
    T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) ≤ T⁻¹ := by
  have hTpos : 0 < T := by linarith
  have hzpos : 0 < ‖zT T‖ := norm_zT_pos T hTpos
  set R : ℝ := sqrt (1 + T⁻¹ ^ 2)
  have hRpos : 0 < R := by positivity
  have hRsq : R ^ 2 = 1 + T⁻¹ ^ 2 := Real.sq_sqrt (by positivity)
  have hR_ge1 : 1 ≤ R := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg T⁻¹])
  have hR_le : R ≤ 1 + T⁻¹ ^ 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg T⁻¹]⟩
  have hsq_eq : ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) ^ 2 =
      T ^ 2 * (R + 1) / (2 * (1 + T⁻¹ ^ 2)) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hzpos), cos_δT_half_sq, norm_zT_eq T hTpos]
    have hRdef : sqrt (1 + T⁻¹ ^ 2) = R := rfl
    rw [hRdef, ← hRsq]
    field_simp
  have hval_pos : 0 ≤ (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (le_of_lt (cos_δT_half_pos T hT))
  have hT1 : T⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hT
  have hT0 : 0 ≤ T⁻¹ := by positivity
  have hTsq : T⁻¹ ^ 2 ≤ 1 / 100 := by nlinarith
  have hlo : T / 2 ≤ (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) := by
    have h1 : (T / 2) ^ 2 ≤ ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) ^ 2 := by
      rw [hsq_eq, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg T]
    nlinarith
  have hhi : (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) ≤ T := by
    have h1 : ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) ^ 2 ≤ T ^ 2 := by
      rw [hsq_eq, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg T]
    nlinarith
  have herr : T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) ≤ T⁻¹ := by
    have hsq_diff : T ^ 2 - ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) ^ 2 ≤ 1 := by
      rw [hsq_eq]
      have hrew : T ^ 2 - T ^ 2 * (R + 1) / (2 * (1 + T⁻¹ ^ 2)) =
          T ^ 2 * (1 - R + 2 * T⁻¹ ^ 2) / (2 * (1 + T⁻¹ ^ 2)) := by field_simp; ring
      rw [hrew, div_le_iff₀ (by positivity)]
      have hTT : T ^ 2 * T⁻¹ ^ 2 = 1 := by field_simp
      have h1 : T ^ 2 * (1 - R + 2 * T⁻¹ ^ 2) ≤ T ^ 2 * (2 * T⁻¹ ^ 2) := by
        nlinarith [sq_nonneg T]
      nlinarith
    have hprod : (T + (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) *
        (T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) ≤ 1 := by nlinarith
    have hsum_ge : T ≤ T + (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) := by linarith
    have hnonneg : 0 ≤ T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2) := by linarith
    have h2 : T * (T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hsum_ge hnonneg).trans hprod
    calc T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)
        = T⁻¹ * (T * (T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2))) := by field_simp
      _ ≤ T⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (le_of_lt hTpos))
      _ = T⁻¹ := mul_one _
  exact ⟨hlo, hhi, herr⟩
private noncomputable def ΦSad (m : ℕ) (T : ℝ) (x : ℂ) : ℂ :=
  -zT T * x ^ 3 + 2 * π * Complex.I * ((m + 1 : ℕ) : ℂ) * x
private noncomputable def ΦLead (m : ℕ) (T : ℝ) : ℂ :=
  (-(c₀ / 2 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) +
    Complex.I * ((c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * T : ℝ) : ℂ)
private noncomputable def aQuad (m : ℕ) (T : ℝ) : ℂ :=
  3 * zT T * x0 m T * vRay ^ 2
private noncomputable def aLead (m : ℕ) (T : ℝ) : ℝ :=
  sqrt (6 * π * ((m + 1 : ℕ) : ℝ)) * T⁻¹
private lemma fInt_neg_eq_ΦSad (j m : ℕ) (T : ℝ) (x : ℂ) :
    fInt j (-(m + 1 : ℤ)) (zT T) x = (-x ^ 3) ^ j * Complex.exp (ΦSad m T x) := by
  unfold fInt ΦSad
  congr 2
  push_cast; ring
private lemma saddle_eq (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    3 * zT T * (x0 m T) ^ 2 = 2 * π * Complex.I * ((m + 1 : ℕ) : ℂ) := by
  have hTpos : 0 < T := by linarith
  have hzpos : 0 < ‖zT T‖ := norm_zT_pos T hTpos
  unfold x0
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), ← Complex.exp_nat_mul]
  nth_rw 1 [zT_polar T hTpos]
  have hexp : Complex.exp (Complex.I * ((π / 2 - δT T : ℝ) : ℂ)) *
      Complex.exp ((2 : ℕ) * (Complex.I * ((δT T / 2 : ℝ) : ℂ))) = Complex.I := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((π / 2 - δT T : ℝ) : ℂ) +
        (2 : ℕ) * (Complex.I * ((δT T / 2 : ℝ) : ℂ)) = (π : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hzne : (‖zT T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hzpos)
  calc 3 * ((‖zT T‖ : ℂ) * Complex.exp (Complex.I * ((π / 2 - δT T : ℝ) : ℂ))) *
        (((2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖) : ℝ) : ℂ) *
          Complex.exp ((2 : ℕ) * (Complex.I * ((δT T / 2 : ℝ) : ℂ))))
      = (3 * (‖zT T‖ : ℂ) * ((2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((π / 2 - δT T : ℝ) : ℂ)) *
            Complex.exp ((2 : ℕ) * (Complex.I * ((δT T / 2 : ℝ) : ℂ)))) := by ring
    _ = (2 * π * ((m + 1 : ℕ) : ℂ)) * Complex.I := by
          rw [hexp]
          congr 1
          push_cast
          field_simp
    _ = _ := by ring
private lemma ΦSad_at_x0 (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ΦSad m T (x0 m T) = (4 * π * Complex.I * ((m + 1 : ℕ) : ℂ) / 3) * x0 m T := by
  unfold ΦSad
  have hs := saddle_eq m T hT
  have hcube : -zT T * (x0 m T) ^ 3 = -(3 * zT T * (x0 m T) ^ 2) * (x0 m T) / 3 := by ring
  rw [hcube, hs]
  ring
private lemma c₀_mul_rpow_three_halves (m : ℕ) :
    c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
      (4 * π * ((m + 1 : ℕ) : ℝ) / 3) * sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) := by
  unfold c₀
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM : 0 < M := by positivity
  have hrpow : M ^ ((3 : ℝ) / 2) = M * sqrt M := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hM, Real.rpow_one]
  rw [hrpow, show 2 * π * M / 3 = (2 * π / 3) * M by ring,
    Real.sqrt_mul (by positivity)]
  ring
private lemma ΦSad_at_x0_re (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    (ΦSad m T (x0 m T)).re =
      -(c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * ((sqrt ‖zT T‖)⁻¹ * sin (δT T / 2))) := by
  rw [ΦSad_at_x0 m T hT]
  have h1 : (4 * π * Complex.I * ((m + 1 : ℕ) : ℂ) / 3) =
      Complex.I * (((4 * π * ((m + 1 : ℕ) : ℝ) / 3 : ℝ) : ℂ)) := by push_cast; ring
  rw [h1, mul_assoc, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, x0_im,
    c₀_mul_rpow_three_halves]
  have hzpos : 0 < ‖zT T‖ := norm_zT_pos T (by linarith)
  rw [show 2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖) =
      (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * ‖zT T‖⁻¹ by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_inv]
  ring
private lemma ΦSad_at_x0_im (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    (ΦSad m T (x0 m T)).im =
      c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) := by
  rw [ΦSad_at_x0 m T hT]
  have h1 : (4 * π * Complex.I * ((m + 1 : ℕ) : ℂ) / 3) =
      Complex.I * (((4 * π * ((m + 1 : ℕ) : ℝ) / 3 : ℝ) : ℂ)) := by push_cast; ring
  rw [h1, mul_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, x0_re,
    c₀_mul_rpow_three_halves]
  rw [show 2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖) =
      (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * ‖zT T‖⁻¹ by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_inv]
  ring
private lemma ΦSad_at_x0_re_le (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    (ΦSad m T (x0 m T)).re ≤ -(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [ΦSad_at_x0_re m T hT]
  have h1 := (inv_sqrt_zT_sin_bounds T hT).1
  have hc := c₀_pos
  have hM : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hprod : (c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
      c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * ((sqrt ‖zT T‖)⁻¹ * sin (δT T / 2)) := by
    have : (c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
        c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * (1 / 4) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith
private lemma norm_ΦSad_sub_lead (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖ΦSad m T (x0 m T) - ΦLead m T‖ ≤
      2 * c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * T⁻¹ := by
  have hsin := inv_sqrt_zT_sin_bounds T hT
  have hcos := inv_sqrt_zT_cos_bounds T hT
  have hc := c₀_pos
  have hM : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hre_diff : |(ΦSad m T (x0 m T) - ΦLead m T).re| ≤
      c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * T⁻¹ := by
    rw [Complex.sub_re, ΦSad_at_x0_re m T hT]
    have hL : (ΦLead m T).re = -(c₀ / 2 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
      unfold ΦLead; simp
    rw [hL]
    have hdiff : -(c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * ((sqrt ‖zT T‖)⁻¹ * sin (δT T / 2))) -
        -(c₀ / 2 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) =
        c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * (1 / 2 - (sqrt ‖zT T‖)⁻¹ * sin (δT T / 2)) := by
      ring
    rw [hdiff, abs_of_nonneg (mul_nonneg (by positivity) (by linarith [hsin.2.1]))]
    exact mul_le_mul_of_nonneg_left hsin.2.2 (by positivity)
  have him_diff : |(ΦSad m T (x0 m T) - ΦLead m T).im| ≤
      c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * T⁻¹ := by
    rw [Complex.sub_im, ΦSad_at_x0_im m T hT]
    have hL : (ΦLead m T).im = c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * T := by
      unfold ΦLead; simp
    rw [hL]
    have hdiff : c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) -
        c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * T =
        -(c₀ * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * (T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2))) := by
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith [hcos.2.1]))]
    exact mul_le_mul_of_nonneg_left hcos.2.2 (by positivity)
  calc ‖ΦSad m T (x0 m T) - ΦLead m T‖
      ≤ |(ΦSad m T (x0 m T) - ΦLead m T).re| + |(ΦSad m T (x0 m T) - ΦLead m T).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by linarith
private lemma ΦSad_shift (m : ℕ) (T : ℝ) (hT : 10 ≤ T) (s : ℝ) :
    ΦSad m T (x0 m T + vRay * (s : ℂ)) =
      ΦSad m T (x0 m T) - aQuad m T * (s : ℂ) ^ 2 - zT T * vRay ^ 3 * (s : ℂ) ^ 3 := by
  unfold ΦSad aQuad
  have hs := saddle_eq m T hT
  have h1 : -zT T * (x0 m T + vRay * (s : ℂ)) ^ 3 +
        2 * ↑π * Complex.I * ↑(m + 1) * (x0 m T + vRay * (s : ℂ)) =
      (-zT T * (x0 m T) ^ 3 + 2 * ↑π * Complex.I * ↑(m + 1) * x0 m T) +
        (2 * ↑π * Complex.I * ↑(m + 1) - 3 * zT T * (x0 m T) ^ 2) * (vRay * (s : ℂ)) -
        3 * zT T * x0 m T * vRay ^ 2 * (s : ℂ) ^ 2 - zT T * vRay ^ 3 * (s : ℂ) ^ 3 := by ring
  rw [h1, hs, sub_self, zero_mul, add_zero]
private lemma aQuad_eq (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    aQuad m T = (sqrt (6 * π * ((m + 1 : ℕ) : ℝ) * ‖zT T‖) : ℂ) *
      Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) := by
  have hTpos : 0 < T := by linarith
  have hzpos : 0 < ‖zT T‖ := norm_zT_pos T hTpos
  unfold aQuad x0
  rw [vRay_sq]
  nth_rw 1 [zT_polar T hTpos]
  have hnegI : (-Complex.I : ℂ) = Complex.exp (-Complex.I * ((π / 2 : ℝ) : ℂ)) := by
    have h : -Complex.I * ((π / 2 : ℝ) : ℂ) = ((-(π / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  nth_rw 1 [hnegI]
  have hexp : Complex.exp (Complex.I * ((π / 2 - δT T : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((δT T / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((π / 2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hmag : 3 * ‖zT T‖ * sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖)) =
      sqrt (6 * π * ((m + 1 : ℕ) : ℝ) * ‖zT T‖) := by
    have h1 : 3 * ‖zT T‖ = sqrt ((3 * ‖zT T‖) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    nth_rw 1 [h1]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
    ring
  calc 3 * ((‖zT T‖ : ℂ) * Complex.exp (Complex.I * ((π / 2 - δT T : ℝ) : ℂ))) *
        ((sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖)) : ℂ) *
          Complex.exp (Complex.I * ((δT T / 2 : ℝ) : ℂ))) *
        Complex.exp (-Complex.I * ((π / 2 : ℝ) : ℂ))
      = ((3 * ‖zT T‖ * sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖)) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((π / 2 - δT T : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((δT T / 2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((π / 2 : ℝ) : ℂ))) := by push_cast; ring
    _ = (sqrt (6 * π * ((m + 1 : ℕ) : ℝ) * ‖zT T‖) : ℂ) *
          Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) := by rw [hmag, hexp]
private lemma aQuad_re (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    (aQuad m T).re = sqrt (6 * π * ((m + 1 : ℕ) : ℝ) * ‖zT T‖) * cos (δT T / 2) := by
  rw [aQuad_eq m T hT]
  have h : -Complex.I * ((δT T / 2 : ℝ) : ℂ) = ((-(δT T / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
private lemma re_ΦSad_shift_le (m : ℕ) (T : ℝ) (hT : 10 ≤ T) (s : ℝ) (hs : sMin m T ≤ s) :
    (-(aQuad m T * (s : ℂ) ^ 2) - zT T * vRay ^ 3 * (s : ℂ) ^ 3).re ≤
      -(1 / 2 : ℝ) * aLead m T * s ^ 2 := by
  have hTpos : 0 < T := by linarith
  have hzpos : 0 < ‖zT T‖ := norm_zT_pos T hTpos
  have hre : (-(aQuad m T * (s : ℂ) ^ 2) - zT T * vRay ^ 3 * (s : ℂ) ^ 3).re =
      -s ^ 2 * ((aQuad m T).re + (zT T * vRay ^ 3).re * s) := by
    rw [Complex.sub_re, Complex.neg_re, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_zero, sub_zero]
    ring
  rw [hre]
  have hb_pos : 0 ≤ (zT T * vRay ^ 3).re :=
    le_trans (by positivity) (re_zT_mul_vRay_cube_ge T hT)
  have hb_le : (zT T * vRay ^ 3).re ≤ (sqrt 2 / 2) * ‖zT T‖ := by
    rw [re_zT_mul_vRay_cube]
    have h1 : (T ^ 2)⁻¹ - (T ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by linarith [inv_pos.mpr (pow_pos hTpos 3)]
    have h2 : (T ^ 2)⁻¹ ≤ ‖zT T‖ := norm_zT_ge T hTpos
    have hsq : 0 ≤ sqrt 2 / 2 := by positivity
    nlinarith
  have hterm : -(1 / 3 : ℝ) * (aQuad m T).re ≤ (zT T * vRay ^ 3).re * s := by
    have h1 : (zT T * vRay ^ 3).re * sMin m T ≤ (zT T * vRay ^ 3).re * s :=
      mul_le_mul_of_nonneg_left hs hb_pos
    have h2 : (zT T * vRay ^ 3).re * (sqrt 2 * (x0 m T).re) ≤ (1 / 3 : ℝ) * (aQuad m T).re := by
      have hre_pos : 0 ≤ sqrt 2 * (x0 m T).re := by
        exact mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (x0_re_pos m T hT))
      have h3 : (zT T * vRay ^ 3).re * (sqrt 2 * (x0 m T).re) ≤
          ((sqrt 2 / 2) * ‖zT T‖) * (sqrt 2 * (x0 m T).re) :=
        mul_le_mul_of_nonneg_right hb_le hre_pos
      have h4 : ((sqrt 2 / 2) * ‖zT T‖) * (sqrt 2 * (x0 m T).re) =
          (1 / 3 : ℝ) * (aQuad m T).re := by
        rw [x0_re, aQuad_re m T hT]
        have hsq2 : sqrt 2 * sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hmag : ‖zT T‖ * sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖)) =
            (1 / 3 : ℝ) * sqrt (6 * π * ((m + 1 : ℕ) : ℝ) * ‖zT T‖) := by
          have hzsq : ‖zT T‖ = sqrt (‖zT T‖ ^ 2) := (Real.sqrt_sq (le_of_lt hzpos)).symm
          have h9 : (1 / 3 : ℝ) = sqrt (1 / 9) := by
            rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          nth_rw 1 [hzsq]
          rw [h9, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (by norm_num)]
          congr 1; field_simp; ring
        calc ((sqrt 2 / 2) * ‖zT T‖) * (sqrt 2 *
              (sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖)) * cos (δT T / 2)))
            = (sqrt 2 * sqrt 2 / 2) *
                (‖zT T‖ * sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖))) * cos (δT T / 2) := by ring
          _ = _ := by rw [hsq2, hmag]; ring
      linarith
    have hsMin : (zT T * vRay ^ 3).re * sMin m T = -((zT T * vRay ^ 3).re * (sqrt 2 * (x0 m T).re)) := by
      unfold sMin; ring
    linarith
  have ha_ge : (1 / 2 : ℝ) * aLead m T ≤ (2 / 3 : ℝ) * (aQuad m T).re := by
    rw [aQuad_re m T hT, aLead, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 * π * ((m + 1 : ℕ) : ℝ))]
    have hsqz : T⁻¹ ≤ sqrt ‖zT T‖ := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hTpos)), inv_pow]
      exact Real.sqrt_le_sqrt (norm_zT_ge T hTpos)
    have hcos := cos_δT_half_ge T hT
    have hMsq : 0 ≤ sqrt (6 * π * ((m + 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
    have hprod : (3 / 4 : ℝ) * T⁻¹ ≤ sqrt ‖zT T‖ * cos (δT T / 2) := by
      calc (3 / 4 : ℝ) * T⁻¹ = T⁻¹ * (3 / 4) := by ring
        _ ≤ sqrt ‖zT T‖ * cos (δT T / 2) :=
          mul_le_mul hsqz hcos (by norm_num) (Real.sqrt_nonneg _)
    nlinarith
  nlinarith [sq_nonneg s]
private lemma norm_aQuad_sub_aLead (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖aQuad m T - (aLead m T : ℂ)‖ ≤
      2 * sqrt (6 * π * ((m + 1 : ℕ) : ℝ)) * (T ^ 2)⁻¹ := by
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  rw [aQuad_eq m T hT, aLead, Real.sqrt_mul (by positivity)]
  have hfact : ((sqrt (6 * π * ((m + 1 : ℕ) : ℝ)) * sqrt ‖zT T‖ : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) -
      ((sqrt (6 * π * ((m + 1 : ℕ) : ℝ)) * T⁻¹ : ℝ) : ℂ) =
      (sqrt (6 * π * ((m + 1 : ℕ) : ℝ)) : ℂ) *
        ((sqrt ‖zT T‖ : ℂ) * (Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) - 1) +
          ((sqrt ‖zT T‖ - T⁻¹ : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hfact, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp_diff : ‖Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) - 1‖ ≤ T⁻¹ / 2 := by
    rw [← Complex.exp_zero]
    have h1 := norm_exp_sub_exp_le (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) 0 0
      (by simp) (by simp)
    simp only [sub_zero, Real.exp_zero, mul_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [δT_pos T hTpos] : 0 ≤ δT T / 2)] at h1
    linarith [δT_le_inv T hTpos]
  have hsqz_le : sqrt ‖zT T‖ ≤ 2 * T⁻¹ := by
    calc sqrt ‖zT T‖ ≤ sqrt (4 * (T ^ 2)⁻¹) :=
          Real.sqrt_le_sqrt (by linarith [norm_zT_le T hT1, inv_pos.mpr (pow_pos hTpos 2)])
      _ = 2 * T⁻¹ := by
          rw [show 4 * (T ^ 2)⁻¹ = (2 * T⁻¹) ^ 2 by field_simp; ring,
            Real.sqrt_sq (by positivity)]
  have hsqz_ge : T⁻¹ ≤ sqrt ‖zT T‖ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ T⁻¹), inv_pow]
    exact Real.sqrt_le_sqrt (norm_zT_ge T hTpos)
  have hsqz_diff : sqrt ‖zT T‖ - T⁻¹ ≤ (T ^ 2)⁻¹ := by
    have hR_le : sqrt (1 + T⁻¹ ^ 2) ≤ 1 + T⁻¹ ^ 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg T⁻¹]⟩
    have hsq_sub : sqrt ‖zT T‖ ^ 2 - (T⁻¹) ^ 2 ≤ (T ^ 2)⁻¹ * T⁻¹ ^ 2 := by
      rw [Real.sq_sqrt (norm_nonneg _), norm_zT_eq T hTpos]
      have h1 : (T ^ 2)⁻¹ * sqrt (1 + T⁻¹ ^ 2) - T⁻¹ ^ 2 =
          (T ^ 2)⁻¹ * (sqrt (1 + T⁻¹ ^ 2) - 1) := by rw [inv_pow]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hTinv1 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT1
    have hsum : 2 * T⁻¹ ≤ sqrt ‖zT T‖ + T⁻¹ := by linarith
    have hprod : (2 * T⁻¹) * (sqrt ‖zT T‖ - T⁻¹) ≤ (T ^ 2)⁻¹ * T⁻¹ ^ 2 := by
      have : (sqrt ‖zT T‖ + T⁻¹) * (sqrt ‖zT T‖ - T⁻¹) = sqrt ‖zT T‖ ^ 2 - T⁻¹ ^ 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_right hsum (by linarith : 0 ≤ sqrt ‖zT T‖ - T⁻¹)]
    have h1 : (2 * T⁻¹) * (sqrt ‖zT T‖ - T⁻¹) ≤ (2 * T⁻¹) * (T ^ 2)⁻¹ := by
      have hsq_le : T⁻¹ ^ 2 ≤ 2 * T⁻¹ := by
        have hTinv_nn : 0 ≤ T⁻¹ := by positivity
        nlinarith
      have : (T ^ 2)⁻¹ * T⁻¹ ^ 2 ≤ (T ^ 2)⁻¹ * (2 * T⁻¹) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
      linarith
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hinner : ‖(sqrt ‖zT T‖ : ℂ) * (Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) - 1) +
      ((sqrt ‖zT T‖ - T⁻¹ : ℝ) : ℂ)‖ ≤ 2 * (T ^ 2)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 : sqrt ‖zT T‖ * ‖Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) - 1‖ ≤ (T ^ 2)⁻¹ := by
      calc sqrt ‖zT T‖ * ‖Complex.exp (-Complex.I * ((δT T / 2 : ℝ) : ℂ)) - 1‖
          ≤ (2 * T⁻¹) * (T⁻¹ / 2) := mul_le_mul hsqz_le hexp_diff (norm_nonneg _) (by positivity)
        _ = (T ^ 2)⁻¹ := by field_simp
    linarith
  calc _ ≤ sqrt (6 * π * ((m + 1 : ℕ) : ℝ)) * (2 * (T ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)
    _ = _ := by ring
private lemma summable_rpow_mul_exp_neg_three_halves (p c : ℝ) (hc : 0 < c) :
    Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ p *
      Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))) := by
  let k : ℕ := Nat.ceil (max 0 (p + 2))
  have hk : p + 2 ≤ (k : ℝ) := (le_max_right 0 (p + 2)).trans (Nat.le_ceil _)
  have hdom : Summable (fun m : ℕ =>
      ((k.factorial : ℝ) / c ^ k) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_inv_nat_succ_pow 2 (le_refl 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM1 : 1 ≤ M := by
    change (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hMpos : 0 < M := by linarith
  have hM32 : M ≤ M ^ ((3 : ℝ) / 2) := by
    calc M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hexp_le : Real.exp (-c * M ^ ((3 : ℝ) / 2)) ≤ Real.exp (-c * M) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hfac := Real.pow_div_factorial_le_exp (c * M) (by positivity) k
  have hexp_inv : Real.exp (-c * M) ≤ (k.factorial : ℝ) / (c ^ k * M ^ k) := by
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 : (c * M) ^ k ≤ (k.factorial : ℝ) * Real.exp (c * M) :=
      ((div_le_iff₀ hfac_pos).mp hfac).trans_eq (mul_comm _ _)
    rw [mul_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (inv_pos.mpr (Real.exp_pos (c * M))))
    calc (Real.exp (c * M))⁻¹ * (c ^ k * M ^ k)
        ≤ (Real.exp (c * M))⁻¹ * ((k.factorial : ℝ) * Real.exp (c * M)) := h2
      _ = (k.factorial : ℝ) := by field_simp
  have hpow_le : M ^ p * (M ^ k)⁻¹ ≤ (M ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast M k, ← Real.rpow_neg (le_of_lt hMpos),
      ← Real.rpow_add hMpos, ← Real.rpow_natCast M 2, ← Real.rpow_neg (le_of_lt hMpos)]
    exact Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; linarith)
  calc M ^ p * Real.exp (-c * M ^ ((3 : ℝ) / 2))
      ≤ M ^ p * Real.exp (-c * M) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ M ^ p * ((k.factorial : ℝ) / (c ^ k * M ^ k)) := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = ((k.factorial : ℝ) / c ^ k) * (M ^ p * (M ^ k)⁻¹) := by ring
    _ ≤ ((k.factorial : ℝ) / c ^ k) * (M ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
private lemma tail_term_bound (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖tail_term j m T‖ ≤
      (((3 * j).factorial : ℝ) / π ^ (3 * j + 1)) *
        Real.exp (-((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) * T⁻¹ := by
  have hTpos : 0 < T := by linarith
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM1 : 1 ≤ M := by
    change (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hMpos : 0 < M := by linarith
  have hy1_ge : sqrt M * T / 2 ≤ y1 m T := by
    have h1 : (x0 m T).re ≤ y1 m T := by unfold y1; linarith [x0_im_pos m T hT]
    have hcos := (inv_sqrt_zT_cos_bounds T hT).1
    have h2 : (x0 m T).re = sqrt (2 * π / 3) * sqrt M *
        ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) := by
      rw [x0_re, show 2 * π * M / (3 * ‖zT T‖) = (2 * π / 3) * M * ‖zT T‖⁻¹ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv]
      ring
    have hpi : 1 ≤ sqrt (2 * π / 3) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have h3 : sqrt M * (T / 2) ≤ (x0 m T).re := by
      rw [h2]
      calc sqrt M * (T / 2)
          = 1 * sqrt M * (T / 2) := by ring
        _ ≤ sqrt (2 * π / 3) * sqrt M *
              ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) := by gcongr
    linarith
  have hpiMy : M ^ ((3 : ℝ) / 2) + T ≤ π * M * y1 m T := by
    have hrpow : M ^ ((3 : ℝ) / 2) = M * sqrt M := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hMpos, Real.rpow_one]
    have h1 : (π / 2) * (M * sqrt M) * T ≤ π * M * y1 m T := by
      have : (π / 2) * (M * sqrt M) * T = π * M * (sqrt M * T / 2) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hy1_ge (by positivity)
    have hM32_ge : 1 ≤ M * sqrt M := by
      have : 1 ≤ sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
      nlinarith
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    rw [hrpow]
    have h2 : (3 / 2 : ℝ) * (M * sqrt M) * T ≤ π / 2 * (M * sqrt M) * T := by
      gcongr
    have h3 : M * sqrt M + T ≤ (3 / 2 : ℝ) * (M * sqrt M) * T := by nlinarith
    linarith
  have hexp_y1 : Real.exp (-(π * M * y1 m T)) ≤ Real.exp (-M ^ ((3 : ℝ) / 2)) * T⁻¹ := by
    have h1 : Real.exp (-(π * M * y1 m T)) ≤ Real.exp (-M ^ ((3 : ℝ) / 2) + -T) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at h1
    have h2 : Real.exp (-T) ≤ T⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hTpos (by linarith [Real.add_one_le_exp T])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _)))
  unfold tail_term
  rw [norm_mul, Complex.norm_I, one_mul]
  have hy_nn : 0 ≤ y1 m T := le_of_lt (y1_pos m T hT)
  have hint := (integrableOn_E_integrand j m T hT).mono_set (Set.Ioi_subset_Ioi hy_nn)
  have hdom_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (-(π * M * y1 m T)) * (u ^ (3 * j) * Real.exp (-(π * M) * u)))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_pow_mul_exp_neg_linear (π * M) (by positivity) (3 * j)).const_mul
      (Real.exp (-(π * M * y1 m T)))
  have hle1 : ‖∫ u in Set.Ioi (y1 m T), (-(Complex.I * (u : ℂ)) ^ 3) ^ j *
        Complex.exp (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * ↑π * ((m + 1 : ℕ) : ℂ) * (u : ℂ))‖ ≤
      ∫ u in Set.Ioi (y1 m T), Real.exp (-(π * M * y1 m T)) * (u ^ (3 * j) * Real.exp (-(π * M) * u)) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.setIntegral_mono_on hint.norm (hdom_int.mono_set (Set.Ioi_subset_Ioi hy_nn))
      measurableSet_Ioi fun u hu => ?_
    have huy : y1 m T < u := hu
    have hu0 : 0 ≤ u := by linarith
    rw [norm_mul, norm_pow, norm_neg, norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hu0, ← pow_mul, Complex.norm_exp]
    have hre : (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * (π : ℂ) * ((m + 1 : ℕ) : ℂ) * (u : ℂ)).re ≤
        -(π * M * y1 m T) + -(π * M) * u := by
      have h1 : (Complex.I * zT T * (u : ℂ) ^ 3).re = -(T ^ 2)⁻¹ * u ^ 3 := by
        rw [← Complex.ofReal_pow, Complex.mul_re, re_I_mul_zT, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      have h2 : (2 * (π : ℂ) * ((m + 1 : ℕ) : ℂ) * (u : ℂ)).re = 2 * π * M * u := by
        have : (2 * (π : ℂ) * ((m + 1 : ℕ) : ℂ) * (u : ℂ)) = ((2 * π * M * u : ℝ) : ℂ) := by
          dsimp only [M]; push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [Complex.sub_re, h1, h2]
      have hnonpos : -(T ^ 2)⁻¹ * u ^ 3 ≤ 0 := by
        have : 0 ≤ (T ^ 2)⁻¹ * u ^ 3 := by positivity
        linarith
      nlinarith [mul_pos Real.pi_pos hMpos]
    calc u ^ (3 * j) * Real.exp (Complex.I * zT T * (u : ℂ) ^ 3 - 2 * (π : ℂ) * ((m + 1 : ℕ) : ℂ) * (u : ℂ)).re
        ≤ u ^ (3 * j) * Real.exp (-(π * M * y1 m T) + -(π * M) * u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (pow_nonneg hu0 _)
      _ = Real.exp (-(π * M * y1 m T)) * (u ^ (3 * j) * Real.exp (-(π * M) * u)) := by
          rw [Real.exp_add]; ring
  have hle2 : ∫ u in Set.Ioi (y1 m T),
        Real.exp (-(π * M * y1 m T)) * (u ^ (3 * j) * Real.exp (-(π * M) * u)) ≤
      Real.exp (-(π * M * y1 m T)) * (((3 * j).factorial : ℝ) / (π * M) ^ (3 * j + 1)) := by
    have hmono : ∫ u in Set.Ioi (y1 m T),
          Real.exp (-(π * M * y1 m T)) * (u ^ (3 * j) * Real.exp (-(π * M) * u)) ≤
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(π * M * y1 m T)) * (u ^ (3 * j) * Real.exp (-(π * M) * u)) := by
      refine MeasureTheory.setIntegral_mono_set hdom_int ?_ (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hy_nn))
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      positivity
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp_neg_real (π * M) (by positivity) (3 * j)]
  have hMpow : π ^ (3 * j + 1) ≤ (π * M) ^ (3 * j + 1) := by
    rw [mul_pow]
    have h1 : 1 ≤ M ^ (3 * j + 1) := one_le_pow₀ hM1
    nlinarith [pow_pos Real.pi_pos (3 * j + 1)]
  calc _ ≤ Real.exp (-(π * M * y1 m T)) * (((3 * j).factorial : ℝ) / (π * M) ^ (3 * j + 1)) :=
        hle1.trans hle2
    _ ≤ (Real.exp (-M ^ ((3 : ℝ) / 2)) * T⁻¹) * (((3 * j).factorial : ℝ) / π ^ (3 * j + 1)) := by
        gcongr
    _ = _ := by ring
private lemma integrable_abs_pow_mul_exp_neg_sq (α : ℝ) (hα : 0 < α) (n : ℕ) :
    MeasureTheory.Integrable (fun s : ℝ => |s| ^ n * Real.exp (-α * s ^ 2)) := by
  have hdom : MeasureTheory.Integrable
      (fun s : ℝ => (1 + (2 / α) ^ n * (n.factorial : ℝ)) * Real.exp (-(α / 2) * s ^ 2)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < α / 2)).const_mul _
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow : |s| ^ n ≤ 1 + (s ^ 2) ^ n := by
    have h1 : |s| ^ n ≤ 1 + |s| ^ (2 * n) := pow_le_one_add_pow (abs_nonneg s) (by omega)
    rw [pow_mul, sq_abs] at h1
    exact h1
  have hfac := Real.pow_div_factorial_le_exp ((α / 2) * s ^ 2) (by positivity) n
  have hexp_s : (s ^ 2) ^ n * Real.exp (-(α / 2) * s ^ 2) ≤ (2 / α) ^ n * (n.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 : (α / 2) ^ n * (s ^ 2) ^ n ≤ (n.factorial : ℝ) * Real.exp ((α / 2) * s ^ 2) := by
      rw [← mul_pow]; exact ((div_le_iff₀ hfac_pos).mp hfac).trans_eq (mul_comm _ _)
    have h2 : (s ^ 2) ^ n ≤ (2 / α) ^ n * (n.factorial : ℝ) * Real.exp ((α / 2) * s ^ 2) := by
      calc (s ^ 2) ^ n = ((2 / α) * (α / 2)) ^ n * (s ^ 2) ^ n := by
              rw [show (2 / α) * (α / 2) = 1 by field_simp, one_pow, one_mul]
        _ = (2 / α) ^ n * ((α / 2) ^ n * (s ^ 2) ^ n) := by rw [mul_pow, mul_assoc]
        _ ≤ (2 / α) ^ n * ((n.factorial : ℝ) * Real.exp ((α / 2) * s ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    calc (s ^ 2) ^ n * Real.exp (-(α / 2) * s ^ 2)
        ≤ ((2 / α) ^ n * (n.factorial : ℝ) * Real.exp ((α / 2) * s ^ 2)) * Real.exp (-(α / 2) * s ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos _))
      _ = (2 / α) ^ n * (n.factorial : ℝ) := by rw [mul_assoc, ← Real.exp_add]; simp
  have hexp1 : Real.exp (-(α / 2) * s ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
  calc |s| ^ n * Real.exp (-α * s ^ 2)
      = (|s| ^ n * Real.exp (-(α / 2) * s ^ 2)) * Real.exp (-(α / 2) * s ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((1 + (s ^ 2) ^ n) * Real.exp (-(α / 2) * s ^ 2)) * Real.exp (-(α / 2) * s ^ 2) := by gcongr
    _ = (Real.exp (-(α / 2) * s ^ 2) + (s ^ 2) ^ n * Real.exp (-(α / 2) * s ^ 2)) *
          Real.exp (-(α / 2) * s ^ 2) := by ring
    _ ≤ (1 + (2 / α) ^ n * (n.factorial : ℝ)) * Real.exp (-(α / 2) * s ^ 2) := by gcongr
private lemma integral_abs_pow_mul_exp_neg_sq_eq (α : ℝ) (hα : 0 < α) (n : ℕ) :
    ∫ s : ℝ, |s| ^ n * Real.exp (-α * s ^ 2) =
      α ^ (-(((n : ℝ) + 1) / 2)) * ∫ t : ℝ, |t| ^ n * Real.exp (-t ^ 2) := by
  let b : ℝ := sqrt α
  have hb : 0 < b := Real.sqrt_pos.mpr hα
  have hb2 : b ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  have h1 := MeasureTheory.Measure.integral_comp_mul_left (fun t : ℝ => |t| ^ n * Real.exp (-t ^ 2)) b
  have h2 : (fun s : ℝ => |b * s| ^ n * Real.exp (-(b * s) ^ 2)) =
      fun s : ℝ => b ^ n * (|s| ^ n * Real.exp (-α * s ^ 2)) := by
    ext s
    rw [abs_mul, abs_of_pos hb, mul_pow, mul_pow, hb2]
    ring
  rw [h2, MeasureTheory.integral_const_mul, abs_of_pos (inv_pos.mpr hb), smul_eq_mul] at h1
  have hbn : b ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hb)
  have h3 : ∫ s : ℝ, |s| ^ n * Real.exp (-α * s ^ 2) =
      (b ^ n)⁻¹ * b⁻¹ * ∫ t : ℝ, |t| ^ n * Real.exp (-t ^ 2) := by
    calc ∫ s : ℝ, |s| ^ n * Real.exp (-α * s ^ 2)
        = (b ^ n)⁻¹ * (b ^ n * ∫ s : ℝ, |s| ^ n * Real.exp (-α * s ^ 2)) := by
            rw [inv_mul_cancel_left₀ hbn]
      _ = (b ^ n)⁻¹ * (b⁻¹ * ∫ t : ℝ, |t| ^ n * Real.exp (-t ^ 2)) := by rw [h1]
      _ = _ := by rw [mul_assoc]
  rw [h3]
  congr 1
  dsimp only [b]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hα),
    ← Real.rpow_neg (le_of_lt hα), ← Real.rpow_neg (le_of_lt hα), ← Real.rpow_add hα]
  congr 1
  ring
private lemma norm_pow_sub_pow_le {u w : ℂ} {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ∀ n : ℕ, ‖u ^ n - w ^ n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖u - w‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hsplit : u ^ (n + 2) - w ^ (n + 2) = u * (u ^ (n + 1) - w ^ (n + 1)) + (u - w) * w ^ (n + 1) := by
        ring
      rw [hsplit]
      have h1 : ‖u * (u ^ (n + 1) - w ^ (n + 1))‖ ≤ ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) * ‖u - w‖ := by
        rw [norm_mul]
        calc ‖u‖ * ‖u ^ (n + 1) - w ^ (n + 1)‖
            ≤ R * (((n + 1 : ℕ) : ℝ) * R ^ n * ‖u - w‖) :=
              mul_le_mul hu ih (norm_nonneg _) hR
          _ = ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) * ‖u - w‖ := by rw [pow_succ']; ring
      have h2 : ‖(u - w) * w ^ (n + 1)‖ ≤ R ^ (n + 1) * ‖u - w‖ := by
        rw [norm_mul, norm_pow]
        have hwp : ‖w‖ ^ (n + 1) ≤ R ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hw _
        calc ‖u - w‖ * ‖w‖ ^ (n + 1) ≤ ‖u - w‖ * R ^ (n + 1) :=
              mul_le_mul_of_nonneg_left hwp (norm_nonneg _)
          _ = R ^ (n + 1) * ‖u - w‖ := mul_comm _ _
      calc ‖u * (u ^ (n + 1) - w ^ (n + 1)) + (u - w) * w ^ (n + 1)‖
          ≤ ‖u * (u ^ (n + 1) - w ^ (n + 1))‖ + ‖(u - w) * w ^ (n + 1)‖ := norm_add_le _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) * R ^ (n + 1) * ‖u - w‖ + R ^ (n + 1) * ‖u - w‖ := add_le_add h1 h2
        _ = ((n + 2 : ℕ) : ℝ) * R ^ (n + 1) * ‖u - w‖ := by push_cast; ring
private noncomputable def xLead (m : ℕ) (T : ℝ) : ℝ :=
  sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * T
private noncomputable def leadTerm (j m : ℕ) (T : ℝ) : ℂ :=
  (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * A_const j *
    ((((m + 1 : ℕ) : ℝ) ^ ((3 * (j : ℝ) / 2 - 1 / 4 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (ΦLead m T)
private lemma norm_x0_sub_xLead (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖x0 m T - (xLead m T : ℂ)‖ ≤ 2 * sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) := by
  have hTpos : 0 < T := by linarith
  have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hcos := inv_sqrt_zT_cos_bounds T hT
  have hsin := inv_sqrt_zT_sin_bounds T hT
  have hre : (x0 m T - (xLead m T : ℂ)).re =
      -(sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) *
        (T - (sqrt ‖zT T‖)⁻¹ * cos (δT T / 2))) := by
    rw [Complex.sub_re, Complex.ofReal_re, x0_re, xLead]
    rw [show 2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖) =
        (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * ‖zT T‖⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv]
    ring
  have him : (x0 m T - (xLead m T : ℂ)).im =
      sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) *
        ((sqrt ‖zT T‖)⁻¹ * sin (δT T / 2)) := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, x0_im]
    rw [show 2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖) =
        (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * ‖zT T‖⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv]
    ring
  have hre_abs : |(x0 m T - (xLead m T : ℂ)).re| ≤ sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) := by
    rw [hre, abs_neg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hcos.2.1]))]
    calc _ ≤ sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * T⁻¹ :=
          mul_le_mul_of_nonneg_left hcos.2.2 (Real.sqrt_nonneg _)
      _ ≤ sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * 1 :=
          mul_le_mul_of_nonneg_left hTinv (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have him_abs : |(x0 m T - (xLead m T : ℂ)).im| ≤ sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) := by
    rw [him, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith [hsin.1]))]
    calc _ ≤ sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hsin.2.1 (Real.sqrt_nonneg _)
      _ ≤ sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  calc ‖x0 m T - (xLead m T : ℂ)‖
      ≤ |(x0 m T - (xLead m T : ℂ)).re| + |(x0 m T - (xLead m T : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by linarith
private lemma norm_x0_le (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖x0 m T‖ ≤ 2 * xLead m T := by
  have h1 : ‖x0 m T‖ ≤ ‖x0 m T - (xLead m T : ℂ)‖ + ‖(xLead m T : ℂ)‖ := by
    simpa using norm_add_le (x0 m T - (xLead m T : ℂ)) (xLead m T : ℂ)
  have h2 := norm_x0_sub_xLead m T hT
  rw [Complex.norm_real, Real.norm_of_nonneg (by unfold xLead; positivity)] at h1
  unfold xLead at h1 h2 ⊢
  nlinarith [Real.sqrt_nonneg (2 * π * ((m + 1 : ℕ) : ℝ) / 3)]
private lemma ΦLead_re (m : ℕ) (T : ℝ) :
    (ΦLead m T).re = -(c₀ / 2) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) := by
  unfold ΦLead
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring
private lemma leadTerm_eq_gaussian (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    leadTerm j m T =
      vRay * ∫ s : ℝ, (-((xLead m T : ℂ) ^ 3)) ^ j * Complex.exp (ΦLead m T) *
        Complex.exp (-((aLead m T : ℂ) * (s : ℂ) ^ 2)) := by
  have hTpos : 0 < T := by linarith
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hMpos : 0 < M := by positivity
  have ha_pos : 0 < aLead m T := by unfold aLead; positivity
  have hgauss : ∫ s : ℝ, Complex.exp (-((aLead m T : ℂ) * (s : ℂ) ^ 2)) =
      ((sqrt (π / aLead m T) : ℝ) : ℂ) := by
    have hco : (fun s : ℝ => Complex.exp (-((aLead m T : ℂ) * (s : ℂ) ^ 2))) =
        fun s : ℝ => Complex.ofRealCLM (Real.exp (-aLead m T * s ^ 2)) := by
      ext s; simp [Complex.ofReal_exp]
    rw [hco, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq ha_pos),
      integral_gaussian (aLead m T)]
    rfl
  have hpull : ∫ s : ℝ, (-((xLead m T : ℂ) ^ 3)) ^ j * Complex.exp (ΦLead m T) *
        Complex.exp (-((aLead m T : ℂ) * (s : ℂ) ^ 2)) =
      (-((xLead m T : ℂ) ^ 3)) ^ j * Complex.exp (ΦLead m T) *
        ∫ s : ℝ, Complex.exp (-((aLead m T : ℂ) * (s : ℂ) ^ 2)) := by
    simp only [mul_assoc]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hpull, hgauss]
  have hsqrt_gauss : sqrt (π / aLead m T) =
      (π / 6) ^ ((1 : ℝ) / 4) * M ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) := by
    have hlhs_pos : 0 ≤ sqrt (π / aLead m T) := Real.sqrt_nonneg _
    have hrhs_pos : 0 ≤ (π / 6) ^ ((1 : ℝ) / 4) * M ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) := by
      positivity
    rw [← Real.sqrt_sq hrhs_pos]
    congr 1
    rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hMpos),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTpos)]
    have h1 : ((1 : ℝ) / 4) * (2 : ℕ) = 1 / 2 := by norm_num
    have h2 : (-(1 : ℝ) / 4) * (2 : ℕ) = -(1 / 2) := by norm_num
    have h3 : ((1 : ℝ) / 2) * (2 : ℕ) = 1 := by norm_num
    rw [h1, h2, h3, Real.rpow_one, Real.rpow_neg (le_of_lt hMpos), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow]
    unfold aLead
    have hsq6 : sqrt (6 * π * M) = sqrt (6 * π) * sqrt M :=
      Real.sqrt_mul (by positivity) _
    have hsqpi : sqrt (π / 6) = π / sqrt (6 * π) := by
      rw [eq_div_iff (by positivity)]
      rw [← Real.sqrt_mul (by positivity)]
      have : π / 6 * (6 * π) = π ^ 2 := by ring
      rw [this, Real.sqrt_sq (le_of_lt Real.pi_pos)]
    rw [hsq6, hsqpi]
    field_simp
  have hxLead_pow : (xLead m T) ^ (3 * j) =
      (2 * π / 3) ^ (3 * (j : ℝ) / 2) * M ^ (3 * (j : ℝ) / 2) * T ^ (3 * (j : ℝ)) := by
    unfold xLead
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast T]
    have h1 : (2 * π * M / 3) = (2 * π / 3) * M := by ring
    have h2 : (1 / 2 : ℝ) * ((3 * j : ℕ) : ℝ) = 3 * (j : ℝ) / 2 := by push_cast; ring
    have h3 : ((3 * j : ℕ) : ℝ) = 3 * (j : ℝ) := by push_cast; ring
    rw [h1, h2, h3, Real.mul_rpow (by positivity) (le_of_lt hMpos)]
  have hpref : (-((xLead m T : ℂ) ^ 3)) ^ j = (-1 : ℂ) ^ j * (((xLead m T) ^ (3 * j) : ℝ) : ℂ) := by
    rw [← neg_one_mul, mul_pow, ← pow_mul, ← Complex.ofReal_pow]
  rw [hpref, hxLead_pow, hsqrt_gauss]
  unfold leadTerm A_const vRay
  have hT_add : T ^ (3 * (j : ℝ) + 1 / 2) = T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2) :=
    Real.rpow_add hTpos _ _
  have hM_add : M ^ (3 * (j : ℝ) / 2 - 1 / 4) = M ^ (3 * (j : ℝ) / 2) * M ^ (-(1 : ℝ) / 4) := by
    rw [sub_eq_add_neg, Real.rpow_add hMpos]
    congr 2; ring
  have hM_eq : ((m + 1 : ℕ) : ℝ) = M := rfl
  rw [hM_eq, hT_add, hM_add]
  push_cast
  ring
private lemma sMin_lt_neg_L (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    sMin m T < -(T ^ ((3 : ℝ) / 5)) := by
  have hTpos : 0 < T := by linarith
  have hM1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hL_lt : T ^ ((3 : ℝ) / 5) < T / 2 := by
    have h2 : (2 : ℝ) < T ^ ((2 : ℝ) / 5) := by
      have hpow : (2 : ℝ) ^ (5 : ℕ) < (T ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast (T ^ ((2 : ℝ) / 5)) 5, ← Real.rpow_mul (le_of_lt hTpos)]
        have : ((2 : ℝ) / 5) * (5 : ℕ) = 2 := by norm_num
        rw [this, Real.rpow_two]
        nlinarith
      by_contra hle
      push Not at hle
      have := pow_le_pow_left₀ (by positivity) hle 5
      linarith
    have hmul : T ^ ((3 : ℝ) / 5) * T ^ ((2 : ℝ) / 5) = T := by
      rw [← Real.rpow_add hTpos]
      norm_num
    nlinarith [Real.rpow_pos_of_pos hTpos ((3 : ℝ) / 5)]
  have hxre : T / 2 ≤ (x0 m T).re := by
    rw [x0_re]
    have h1 : 2 * π * ((m + 1 : ℕ) : ℝ) / (3 * ‖zT T‖) =
        (2 * π * ((m + 1 : ℕ) : ℝ) / 3) * ‖zT T‖⁻¹ := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_inv]
    have hsq1 : 1 ≤ sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    have hcos := (inv_sqrt_zT_cos_bounds T hT).1
    calc T / 2 = 1 * (T / 2) := by ring
      _ ≤ sqrt (2 * π * ((m + 1 : ℕ) : ℝ) / 3) *
            ((sqrt ‖zT T‖)⁻¹ * cos (δT T / 2)) := by gcongr
      _ = _ := by ring
  have hsq2 : (1 : ℝ) ≤ sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  unfold sMin
  nlinarith
private noncomputable def gSad (j m : ℕ) (T s : ℝ) : ℂ :=
  (-(x0 m T + vRay * (s : ℂ)) ^ 3) ^ j * Complex.exp (ΦSad m T (x0 m T)) *
    Complex.exp (-(aQuad m T * (s : ℂ) ^ 2) - zT T * vRay ^ 3 * (s : ℂ) ^ 3)
private noncomputable def hLead (j m : ℕ) (T s : ℝ) : ℂ :=
  (-((xLead m T : ℂ) ^ 3)) ^ j * Complex.exp (ΦLead m T) *
    Complex.exp (-((aLead m T : ℂ) * (s : ℂ) ^ 2))
private lemma xLead_pow_3j (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    (xLead m T) ^ (3 * j) =
      (2 * π / 3) ^ (3 * (j : ℝ) / 2) * ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2) *
        T ^ (3 * (j : ℝ)) := by
  have hTpos : 0 < T := by linarith
  have hMpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  unfold xLead
  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast T]
  have h1 : 2 * π * ((m + 1 : ℕ) : ℝ) / 3 = (2 * π / 3) * ((m + 1 : ℕ) : ℝ) := by ring
  have h2 : (1 / 2 : ℝ) * ((3 * j : ℕ) : ℝ) = 3 * (j : ℝ) / 2 := by push_cast; ring
  have h3 : ((3 * j : ℕ) : ℝ) = 3 * (j : ℝ) := by push_cast; ring
  rw [h1, h2, h3, Real.mul_rpow (by positivity) (le_of_lt hMpos)]
private lemma aLead_rpow_neg_half (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    (aLead m T) ^ (-(1 : ℝ) / 2) =
      (6 * π) ^ (-(1 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) := by
  have hTpos : 0 < T := by linarith
  have hMpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  unfold aLead
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), Real.inv_rpow (le_of_lt hTpos),
    ← Real.rpow_neg (le_of_lt hTpos)]
  have h1 : (1 / 2 : ℝ) * (-(1 : ℝ) / 2) = -(1 : ℝ) / 4 := by norm_num
  have h2 : (6 * π * ((m + 1 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 4) =
      (6 * π) ^ (-(1 : ℝ) / 4) * ((m + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) :=
    Real.mul_rpow (by positivity) (le_of_lt hMpos)
  have h3 : -(-(1 : ℝ) / 2) = (1 : ℝ) / 2 := by ring
  rw [h1, h2, h3]
private lemma gSad_norm_le (j m : ℕ) (T s : ℝ) (hT : 10 ≤ T) (hs : sMin m T < s) :
    ‖gSad j m T s‖ ≤
      (2 ^ (3 * j) * ((2 * xLead m T) ^ (3 * j) + |s| ^ (3 * j))) *
        Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
  have hxl : 0 ≤ xLead m T := by unfold xLead; positivity
  unfold gSad
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, ← pow_mul, Complex.norm_exp, Complex.norm_exp]
  have hx_add : ‖x0 m T + vRay * (s : ℂ)‖ ≤ 2 * xLead m T + |s| := by
    calc ‖x0 m T + vRay * (s : ℂ)‖
        ≤ ‖x0 m T‖ + ‖vRay * (s : ℂ)‖ := norm_add_le _ _
      _ = ‖x0 m T‖ + |s| := by rw [norm_mul, norm_vRay, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * xLead m T + |s| := by linarith [norm_x0_le m T hT]
  have hpow_le : ‖x0 m T + vRay * (s : ℂ)‖ ^ (3 * j) ≤
      2 ^ (3 * j) * ((2 * xLead m T) ^ (3 * j) + |s| ^ (3 * j)) := by
    have hmax : 2 * xLead m T + |s| ≤ 2 * max (2 * xLead m T) |s| := by
      linarith [le_max_left (2 * xLead m T) |s|, le_max_right (2 * xLead m T) |s|]
    have h1 : ‖x0 m T + vRay * (s : ℂ)‖ ^ (3 * j) ≤ (2 * max (2 * xLead m T) |s|) ^ (3 * j) :=
      pow_le_pow_left₀ (norm_nonneg _) (hx_add.trans hmax) _
    rw [mul_pow] at h1
    have h2 : (max (2 * xLead m T) |s|) ^ (3 * j) ≤ (2 * xLead m T) ^ (3 * j) + |s| ^ (3 * j) := by
      rcases le_total (2 * xLead m T) |s| with hle | hle
      · rw [max_eq_right hle]; linarith [pow_nonneg (by linarith : 0 ≤ 2 * xLead m T) (3 * j)]
      · rw [max_eq_left hle]; linarith [pow_nonneg (abs_nonneg s) (3 * j)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have he1 : Real.exp (ΦSad m T (x0 m T)).re ≤ Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) :=
    Real.exp_le_exp.mpr (ΦSad_at_x0_re_le m T hT)
  have he2 : Real.exp (-(aQuad m T * (s : ℂ) ^ 2) - zT T * vRay ^ 3 * (s : ℂ) ^ 3).re ≤
      Real.exp (-(1 / 2) * aLead m T * s ^ 2) :=
    Real.exp_le_exp.mpr (re_ΦSad_shift_le m T hT s (le_of_lt hs))
  gcongr
private lemma integrableOn_gSad (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    MeasureTheory.IntegrableOn (gSad j m T) (Set.Ioi (sMin m T)) := by
  have ha_pos : 0 < aLead m T := by unfold aLead; positivity
  let B : ℝ := 2 ^ (3 * j) * Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))
  have h0 := (integrable_abs_pow_mul_exp_neg_sq ((1 / 2) * aLead m T) (by positivity) 0).const_mul
    (B * (2 * xLead m T) ^ (3 * j))
  have hd := (integrable_abs_pow_mul_exp_neg_sq ((1 / 2) * aLead m T) (by positivity) (3 * j)).const_mul B
  refine ((h0.add hd).integrableOn).mono'
    (Continuous.aestronglyMeasurable (by unfold gSad; fun_prop)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
  refine (gSad_norm_le j m T s hT hs).trans_eq ?_
  simp only [Pi.add_apply, B, pow_zero, one_mul]
  ring
private lemma integrable_hLead (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    MeasureTheory.Integrable (hLead j m T) := by
  have ha_pos : 0 < aLead m T := by unfold aLead; positivity
  have hdom := (integrable_exp_neg_mul_sq ha_pos).const_mul
    ((xLead m T) ^ (3 * j) * Real.exp (-(c₀ / 2) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold hLead; fun_prop))
    (Filter.Eventually.of_forall fun s => ?_)
  unfold hLead
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by unfold xLead; positivity), ← pow_mul, Complex.norm_exp, Complex.norm_exp,
    ΦLead_re]
  have hre2 : (-((aLead m T : ℂ) * (s : ℂ) ^ 2)).re = -aLead m T * s ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]; ring
  rw [hre2]
private lemma exp_outer_factor_le (m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    Real.exp (-(1 / 4) * aLead m T * (T ^ ((3 : ℝ) / 5)) ^ 2) ≤ 4 * T ^ (-(1 : ℝ) / 6) := by
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hM1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have haL2 : T ^ ((1 : ℝ) / 5) ≤ aLead m T * (T ^ ((3 : ℝ) / 5)) ^ 2 := by
    unfold aLead
    have hsq : 1 ≤ sqrt (6 * π * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    have hTp : T⁻¹ * (T ^ ((3 : ℝ) / 5)) ^ 2 = T ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_natCast (T ^ ((3 : ℝ) / 5)) 2,
        ← Real.rpow_mul (le_of_lt hTpos), ← Real.rpow_add hTpos]
      congr 1; norm_num
    rw [mul_assoc, hTp]
    nlinarith [Real.rpow_pos_of_pos hTpos ((1 : ℝ) / 5)]
  have h1 : Real.exp (-(1 / 4) * aLead m T * (T ^ ((3 : ℝ) / 5)) ^ 2) ≤
      Real.exp (-((1 / 4) * T ^ ((1 : ℝ) / 5))) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-((1 / 4) * T ^ ((1 : ℝ) / 5))) ≤ ((1 / 4) * T ^ ((1 : ℝ) / 5))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((1 / 4) * T ^ ((1 : ℝ) / 5))])
  have h3 : ((1 / 4) * T ^ ((1 : ℝ) / 5))⁻¹ ≤ 4 * T ^ (-(1 : ℝ) / 6) := by
    rw [mul_inv, inv_div, div_one, ← Real.rpow_neg (le_of_lt hTpos)]
    have : T ^ (-((1 : ℝ) / 5)) ≤ T ^ (-(1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    linarith
  exact (h1.trans h2).trans h3
private lemma S_inner_bound (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖∫ s in Set.Icc (-(T ^ ((3 : ℝ) / 5))) (T ^ ((3 : ℝ) / 5)), (gSad j m T s - hLead j m T s)‖ ≤
      (((3 * j : ℕ) : ℝ) * (3 * sqrt (2 * π / 3)) ^ (3 * j) +
        (2 * π / 3) ^ (3 * (j : ℝ) / 2) * (2 * c₀ + (2 * sqrt (6 * π) + 2))) *
      (sqrt (2 * π) * (6 * π) ^ (-(1 : ℝ) / 4)) *
      ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
      Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
      T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM1 : 1 ≤ M := by
    change (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hMpos : 0 < M := by linarith
  have ha_pos : 0 < aLead m T := by unfold aLead; positivity
  have hc0 : 0 < c₀ := c₀_pos
  set L : ℝ := T ^ ((3 : ℝ) / 5)
  have hL1 : 1 ≤ L := Real.one_le_rpow hT1 (by norm_num)
  have hLT : L ≤ T := by
    calc L = T ^ ((3 : ℝ) / 5) := rfl
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T := Real.rpow_one T
  have hIA : Set.Icc (-L) L ⊆ Set.Ioi (sMin m T) := fun s hs => lt_of_lt_of_le (sMin_lt_neg_L m T hT) hs.1
  let B_in : ℝ := (((3 * j : ℕ) : ℝ) * (3 * sqrt (2 * π / 3)) ^ (3 * j) +
      (2 * π / 3) ^ (3 * (j : ℝ) / 2) * (2 * c₀ + (2 * sqrt (6 * π) + 2))) *
      M ^ (3 * (j : ℝ) / 2 + 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
      T ^ (3 * (j : ℝ)) * T ^ (-(1 : ℝ) / 6)
  have hpt : ∀ s ∈ Set.Icc (-L) L, ‖gSad j m T s - hLead j m T s‖ ≤
      B_in * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
    intro s hs
    have hs_abs : |s| ≤ L := abs_le.mpr hs
    have hs_A : sMin m T < s := hIA hs
    let p1 : ℂ := (-(x0 m T + vRay * (s : ℂ)) ^ 3) ^ j
    let p2 : ℂ := (-((xLead m T : ℂ) ^ 3)) ^ j
    let e1 : ℂ := Complex.exp (ΦSad m T (x0 m T))
    let e2 : ℂ := Complex.exp (ΦLead m T)
    let q1 : ℂ := Complex.exp (-(aQuad m T * (s : ℂ) ^ 2) - zT T * vRay ^ 3 * (s : ℂ) ^ 3)
    let q2 : ℂ := Complex.exp (-((aLead m T : ℂ) * (s : ℂ) ^ 2))
    have htel : gSad j m T s - hLead j m T s =
        (p1 - p2) * e1 * q1 + p2 * (e1 - e2) * q1 + p2 * e2 * (q1 - q2) := by
      unfold gSad hLead; dsimp only [p1, p2, e1, e2, q1, q2]; ring
    have he1_le : ‖e1‖ ≤ Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) := by
      dsimp only [e1]; rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (ΦSad_at_x0_re_le m T hT)
    have he2_le : ‖e2‖ ≤ Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) := by
      dsimp only [e2]; rw [Complex.norm_exp, ΦLead_re]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.rpow_pos_of_pos hMpos ((3 : ℝ) / 2)])
    have hq1_le : ‖q1‖ ≤ Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
      dsimp only [q1]; rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (re_ΦSad_shift_le m T hT s (le_of_lt hs_A))
    have hp2_eq : ‖p2‖ = (2 * π / 3) ^ (3 * (j : ℝ) / 2) * M ^ (3 * (j : ℝ) / 2) * T ^ (3 * (j : ℝ)) := by
      dsimp only [p2]
      rw [norm_pow, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by unfold xLead; positivity), ← pow_mul, xLead_pow_3j j m T hT]
    have hp_diff : ‖p1 - p2‖ ≤
        ((3 * j : ℕ) : ℝ) * (3 * sqrt (2 * π / 3)) ^ (3 * j) *
          M ^ (3 * (j : ℝ) / 2 + 2) * T ^ (3 * (j : ℝ)) * T ^ (-(1 : ℝ) / 6) := by
      have hrew : p1 - p2 = (-1 : ℂ) ^ j * ((x0 m T + vRay * (s : ℂ)) ^ (3 * j) - (xLead m T : ℂ) ^ (3 * j)) := by
        dsimp only [p1, p2]
        rw [← neg_one_mul ((x0 m T + vRay * (s : ℂ)) ^ 3), mul_pow, ← pow_mul,
          ← neg_one_mul ((xLead m T : ℂ) ^ 3), mul_pow, ← pow_mul]
        ring
      rw [hrew, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      cases j with
      | zero => simp
      | succ j' =>
        have hsqpi : 1 ≤ sqrt (2 * π * M / 3) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
        have hxLead_ge : T ≤ xLead m T := by unfold xLead; nlinarith
        have hu_le : ‖x0 m T + vRay * (s : ℂ)‖ ≤ 3 * xLead m T := by
          calc ‖x0 m T + vRay * (s : ℂ)‖
              ≤ ‖x0 m T‖ + ‖vRay * (s : ℂ)‖ := norm_add_le _ _
            _ = ‖x0 m T‖ + |s| := by rw [norm_mul, norm_vRay, one_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 2 * xLead m T + L := add_le_add (norm_x0_le m T hT) hs_abs
            _ ≤ 3 * xLead m T := by linarith
        have hw_le : ‖(xLead m T : ℂ)‖ ≤ 3 * xLead m T := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by unfold xLead; positivity)]; linarith
        have hsub_le : ‖(x0 m T + vRay * (s : ℂ)) - (xLead m T : ℂ)‖ ≤
            3 * sqrt (2 * π * M / 3) * L := by
          have h1 : (x0 m T + vRay * (s : ℂ)) - (xLead m T : ℂ) =
              (x0 m T - (xLead m T : ℂ)) + vRay * (s : ℂ) := by ring
          rw [h1]
          calc _ ≤ ‖x0 m T - (xLead m T : ℂ)‖ + ‖vRay * (s : ℂ)‖ := norm_add_le _ _
            _ = ‖x0 m T - (xLead m T : ℂ)‖ + |s| := by
                rw [norm_mul, norm_vRay, one_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 2 * sqrt (2 * π * M / 3) + L := add_le_add (norm_x0_sub_xLead m T hT) hs_abs
            _ ≤ 3 * sqrt (2 * π * M / 3) * L := by nlinarith
        have hnp := norm_pow_sub_pow_le (by unfold xLead; positivity : 0 ≤ 3 * xLead m T) hu_le hw_le (3 * (j' + 1))
        have hpow_comb : (3 * xLead m T) ^ (3 * (j' + 1) - 1) * (3 * sqrt (2 * π * M / 3) * L) =
            (3 * sqrt (2 * π / 3)) ^ (3 * (j' + 1)) * M ^ (3 * ((j' + 1 : ℕ) : ℝ) / 2) *
              (T ^ (3 * (j' + 1) - 1) * L) := by
          have hpred : 3 * (j' + 1) - 1 + 1 = 3 * (j' + 1) := by omega
          have hsq_split : sqrt (2 * π * M / 3) = sqrt (2 * π / 3) * sqrt M := by
            rw [show 2 * π * M / 3 = (2 * π / 3) * M by ring, Real.sqrt_mul (by positivity)]
          have hMpow : (sqrt M) ^ (3 * (j' + 1)) = M ^ (3 * ((j' + 1 : ℕ) : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hMpos)]
            congr 1; push_cast; ring
          unfold xLead
          rw [show 3 * (sqrt (2 * π * M / 3) * T) =
              (3 * sqrt (2 * π * M / 3)) * T by ring, mul_pow]
          calc (3 * sqrt (2 * π * M / 3)) ^ (3 * (j' + 1) - 1) * T ^ (3 * (j' + 1) - 1) *
                (3 * sqrt (2 * π * M / 3) * L)
              = ((3 * sqrt (2 * π * M / 3)) ^ (3 * (j' + 1) - 1) *
                  (3 * sqrt (2 * π * M / 3))) * (T ^ (3 * (j' + 1) - 1) * L) := by ring
            _ = (3 * sqrt (2 * π * M / 3)) ^ (3 * (j' + 1)) *
                  (T ^ (3 * (j' + 1) - 1) * L) := by rw [← pow_succ, hpred]
            _ = (3 * sqrt (2 * π / 3)) ^ (3 * (j' + 1)) * (sqrt M) ^ (3 * (j' + 1)) *
                  (T ^ (3 * (j' + 1) - 1) * L) := by
                rw [hsq_split, mul_pow, mul_pow, mul_pow]; ring
            _ = _ := by rw [hMpow]
        have hT_le : T ^ (3 * (j' + 1) - 1) * L ≤ T ^ (3 * ((j' + 1 : ℕ) : ℝ)) * T ^ (-(1 : ℝ) / 6) := by
          dsimp only [L]
          rw [← Real.rpow_natCast T (3 * (j' + 1) - 1), ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
          refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
          have hpred : ((3 * (j' + 1) - 1 : ℕ) : ℝ) = 3 * ((j' + 1 : ℕ) : ℝ) - 1 := by
            have h1 : 1 ≤ 3 * (j' + 1) := by omega
            rw [Nat.cast_sub h1]; push_cast; ring
          rw [hpred]; linarith
        have hM_le : M ^ (3 * ((j' + 1 : ℕ) : ℝ) / 2) ≤ M ^ (3 * ((j' + 1 : ℕ) : ℝ) / 2 + 2) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
        calc ‖(x0 m T + vRay * (s : ℂ)) ^ (3 * (j' + 1)) - (xLead m T : ℂ) ^ (3 * (j' + 1))‖
            ≤ ((3 * (j' + 1) : ℕ) : ℝ) * (3 * xLead m T) ^ (3 * (j' + 1) - 1) *
                ‖(x0 m T + vRay * (s : ℂ)) - (xLead m T : ℂ)‖ := hnp
          _ ≤ ((3 * (j' + 1) : ℕ) : ℝ) * (3 * xLead m T) ^ (3 * (j' + 1) - 1) *
                (3 * sqrt (2 * π * M / 3) * L) :=
              mul_le_mul_of_nonneg_left hsub_le (by unfold xLead; positivity)
          _ = ((3 * (j' + 1) : ℕ) : ℝ) * (3 * sqrt (2 * π / 3)) ^ (3 * (j' + 1)) *
                M ^ (3 * ((j' + 1 : ℕ) : ℝ) / 2) * (T ^ (3 * (j' + 1) - 1) * L) := by
              rw [mul_assoc, hpow_comb]; ring
          _ ≤ ((3 * (j' + 1) : ℕ) : ℝ) * (3 * sqrt (2 * π / 3)) ^ (3 * (j' + 1)) *
                M ^ (3 * ((j' + 1 : ℕ) : ℝ) / 2 + 2) *
                (T ^ (3 * ((j' + 1 : ℕ) : ℝ)) * T ^ (-(1 : ℝ) / 6)) := by gcongr
          _ = _ := by ring
    have he_diff : ‖e1 - e2‖ ≤
        2 * c₀ * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) := by
      have h1 := norm_exp_sub_exp_le (ΦSad m T (x0 m T)) (ΦLead m T) (-(c₀ / 4) * M ^ ((3 : ℝ) / 2))
        (ΦSad_at_x0_re_le m T hT)
        (by rw [ΦLead_re]; nlinarith [Real.rpow_pos_of_pos hMpos ((3 : ℝ) / 2)])
      have h2 := norm_ΦSad_sub_lead m T hT
      have hM_le : M ^ ((3 : ℝ) / 2) ≤ M ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
      have hT_le : T⁻¹ ≤ T ^ (-(1 : ℝ) / 6) := by
        rw [← Real.rpow_neg_one T]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      have h3 : ‖ΦSad m T (x0 m T) - ΦLead m T‖ ≤ 2 * c₀ * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) := by
        calc _ ≤ 2 * c₀ * M ^ ((3 : ℝ) / 2) * T⁻¹ := h2
          _ ≤ 2 * c₀ * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) := by gcongr
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos _)))
    have hq_diff : ‖q1 - q2‖ ≤
        (2 * sqrt (6 * π) + 2) * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) *
          Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
      have h1 := norm_exp_sub_exp_le
        (-(aQuad m T * (s : ℂ) ^ 2) - zT T * vRay ^ 3 * (s : ℂ) ^ 3)
        (-((aLead m T : ℂ) * (s : ℂ) ^ 2))
        (-(1 / 2) * aLead m T * s ^ 2)
        (re_ΦSad_shift_le m T hT s (le_of_lt hs_A))
        (by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
          nlinarith [sq_nonneg s, ha_pos])
      have hdiff_eq : (-(aQuad m T * (s : ℂ) ^ 2) - zT T * vRay ^ 3 * (s : ℂ) ^ 3) -
          (-((aLead m T : ℂ) * (s : ℂ) ^ 2)) =
          -(aQuad m T - (aLead m T : ℂ)) * (s : ℂ) ^ 2 - zT T * vRay ^ 3 * (s : ℂ) ^ 3 := by ring
      have harg_le : ‖(-(aQuad m T * (s : ℂ) ^ 2) - zT T * vRay ^ 3 * (s : ℂ) ^ 3) -
          (-((aLead m T : ℂ) * (s : ℂ) ^ 2))‖ ≤
          (2 * sqrt (6 * π) + 2) * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) := by
        rw [hdiff_eq]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, norm_mul, norm_pow, norm_vRay, one_pow, mul_one, norm_pow,
          Complex.norm_real, Real.norm_eq_abs]
        have hs2 : |s| ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
        have hs3 : |s| ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (abs_nonneg s) hs_abs 3
        have hT2L2 : (T ^ 2)⁻¹ * L ^ 2 ≤ T ^ (-(1 : ℝ) / 6) := by
          dsimp only [L]
          rw [← Real.rpow_natCast T 2, ← Real.rpow_neg (le_of_lt hTpos),
            ← Real.rpow_natCast (T ^ ((3 : ℝ) / 5)) 2, ← Real.rpow_mul (le_of_lt hTpos),
            ← Real.rpow_add hTpos]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        have hT2L3 : (T ^ 2)⁻¹ * L ^ 3 ≤ T ^ (-(1 : ℝ) / 6) := by
          dsimp only [L]
          rw [← Real.rpow_natCast T 2, ← Real.rpow_neg (le_of_lt hTpos),
            ← Real.rpow_natCast (T ^ ((3 : ℝ) / 5)) 3, ← Real.rpow_mul (le_of_lt hTpos),
            ← Real.rpow_add hTpos]
          exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        have hsqM : sqrt M ≤ M ^ (2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
        have h1M : (1 : ℝ) ≤ M ^ (2 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
        have ht1 : ‖aQuad m T - (aLead m T : ℂ)‖ * |s| ^ 2 ≤
            2 * sqrt (6 * π) * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) := by
          have haq := norm_aQuad_sub_aLead m T hT
          rw [Real.sqrt_mul (by positivity)] at haq
          calc ‖aQuad m T - (aLead m T : ℂ)‖ * |s| ^ 2
              ≤ (2 * (sqrt (6 * π) * sqrt M) * (T ^ 2)⁻¹) * L ^ 2 :=
                mul_le_mul haq hs2 (sq_nonneg _) (by positivity)
            _ = 2 * sqrt (6 * π) * sqrt M * ((T ^ 2)⁻¹ * L ^ 2) := by ring
            _ ≤ 2 * sqrt (6 * π) * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) := by gcongr
        have ht2 : ‖zT T‖ * |s| ^ 3 ≤ 2 * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) := by
          calc ‖zT T‖ * |s| ^ 3
              ≤ (2 * (T ^ 2)⁻¹) * L ^ 3 :=
                mul_le_mul (norm_zT_le T hT1) hs3 (pow_nonneg (abs_nonneg _) 3) (by positivity)
            _ = 2 * 1 * ((T ^ 2)⁻¹ * L ^ 3) := by ring
            _ ≤ 2 * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) := by gcongr
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right harg_le (le_of_lt (Real.exp_pos _)))
    rw [htel]
    have hMadd : M ^ (3 * (j : ℝ) / 2) * M ^ (2 : ℝ) = M ^ (3 * (j : ℝ) / 2 + 2) :=
      (Real.rpow_add hMpos _ _).symm
    have hsum1 : ‖(p1 - p2) * e1 * q1‖ ≤
        ((3 * j : ℕ) : ℝ) * (3 * sqrt (2 * π / 3)) ^ (3 * j) *
          M ^ (3 * (j : ℝ) / 2 + 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ)) * T ^ (-(1 : ℝ) / 6) * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
      rw [norm_mul, norm_mul]
      calc ‖p1 - p2‖ * ‖e1‖ * ‖q1‖
          ≤ (((3 * j : ℕ) : ℝ) * (3 * sqrt (2 * π / 3)) ^ (3 * j) *
              M ^ (3 * (j : ℝ) / 2 + 2) * T ^ (3 * (j : ℝ)) * T ^ (-(1 : ℝ) / 6)) *
            Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by gcongr
        _ = _ := by ring
    have hsum2 : ‖p2 * (e1 - e2) * q1‖ ≤
        (2 * π / 3) ^ (3 * (j : ℝ) / 2) * (2 * c₀) *
          M ^ (3 * (j : ℝ) / 2 + 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ)) * T ^ (-(1 : ℝ) / 6) * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
      rw [norm_mul, norm_mul, hp2_eq]
      calc ((2 * π / 3) ^ (3 * (j : ℝ) / 2) * M ^ (3 * (j : ℝ) / 2) * T ^ (3 * (j : ℝ))) *
            ‖e1 - e2‖ * ‖q1‖
          ≤ ((2 * π / 3) ^ (3 * (j : ℝ) / 2) * M ^ (3 * (j : ℝ) / 2) * T ^ (3 * (j : ℝ))) *
            (2 * c₀ * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2))) *
            Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by gcongr
        _ = (2 * π / 3) ^ (3 * (j : ℝ) / 2) * (2 * c₀) *
            (M ^ (3 * (j : ℝ) / 2) * M ^ (2 : ℝ)) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
            T ^ (3 * (j : ℝ)) * T ^ (-(1 : ℝ) / 6) * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by ring
        _ = _ := by rw [hMadd]
    have hsum3 : ‖p2 * e2 * (q1 - q2)‖ ≤
        (2 * π / 3) ^ (3 * (j : ℝ) / 2) * (2 * sqrt (6 * π) + 2) *
          M ^ (3 * (j : ℝ) / 2 + 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ)) * T ^ (-(1 : ℝ) / 6) * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
      rw [norm_mul, norm_mul, hp2_eq]
      calc ((2 * π / 3) ^ (3 * (j : ℝ) / 2) * M ^ (3 * (j : ℝ) / 2) * T ^ (3 * (j : ℝ))) *
            ‖e2‖ * ‖q1 - q2‖
          ≤ ((2 * π / 3) ^ (3 * (j : ℝ) / 2) * M ^ (3 * (j : ℝ) / 2) * T ^ (3 * (j : ℝ))) *
            Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
            ((2 * sqrt (6 * π) + 2) * M ^ (2 : ℝ) * T ^ (-(1 : ℝ) / 6) *
              Real.exp (-(1 / 2) * aLead m T * s ^ 2)) := by gcongr
        _ = (2 * π / 3) ^ (3 * (j : ℝ) / 2) * (2 * sqrt (6 * π) + 2) *
            (M ^ (3 * (j : ℝ) / 2) * M ^ (2 : ℝ)) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
            T ^ (3 * (j : ℝ)) * T ^ (-(1 : ℝ) / 6) * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by ring
        _ = _ := by rw [hMadd]
    calc ‖(p1 - p2) * e1 * q1 + p2 * (e1 - e2) * q1 + p2 * e2 * (q1 - q2)‖
        ≤ ‖(p1 - p2) * e1 * q1‖ + ‖p2 * (e1 - e2) * q1‖ + ‖p2 * e2 * (q1 - q2)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by dsimp only [B_in]; linarith
  have hdom_in : MeasureTheory.Integrable (fun s : ℝ => B_in * Real.exp (-(1 / 2) * aLead m T * s ^ 2)) := by
    have h1 := (integrable_exp_neg_mul_sq (by positivity : 0 < (1 / 2) * aLead m T)).const_mul B_in
    refine h1.congr (Filter.Eventually.of_forall fun s => by
      dsimp only
      congr 2
      ring)
  have hle1 : ‖∫ s in Set.Icc (-L) L, (gSad j m T s - hLead j m T s)‖ ≤
      ∫ s in Set.Icc (-L) L, B_in * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.setIntegral_mono_on
      (((integrableOn_gSad j m T hT).mono_set hIA).sub (integrable_hLead j m T hT).integrableOn).norm
      hdom_in.integrableOn measurableSet_Icc hpt
  have hle2 : ∫ s in Set.Icc (-L) L, B_in * Real.exp (-(1 / 2) * aLead m T * s ^ 2) ≤
      B_in * (sqrt (2 * π) * (6 * π) ^ (-(1 : ℝ) / 4) * M ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2)) := by
    have hmono : ∫ s in Set.Icc (-L) L, B_in * Real.exp (-(1 / 2) * aLead m T * s ^ 2) ≤
        ∫ s : ℝ, B_in * Real.exp (-(1 / 2) * aLead m T * s ^ 2) := by
      conv_rhs => rw [← MeasureTheory.setIntegral_univ]
      refine MeasureTheory.setIntegral_mono_set hdom_in.integrableOn
        (Filter.Eventually.of_forall fun s => by dsimp only [B_in]; positivity)
        (Filter.Eventually.of_forall fun _ _ => trivial)
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hrew : (fun s : ℝ => Real.exp (-(1 / 2) * aLead m T * s ^ 2)) =
        fun s : ℝ => Real.exp (-((1 / 2) * aLead m T) * s ^ 2) := by ext s; congr 1; ring
    rw [hrew, integral_gaussian ((1 / 2) * aLead m T),
      show π / ((1 / 2) * aLead m T) = (2 * π) * (aLead m T)⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (aLead m T)⁻¹,
      Real.inv_rpow (le_of_lt ha_pos), ← Real.rpow_neg (le_of_lt ha_pos),
      show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring, aLead_rpow_neg_half m T hT]
    ring
  have hM_neg14 : M ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have hT_rpow_split : T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) =
      T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2) * T ^ (-(1 : ℝ) / 6) := by
    rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; ring
  calc ‖∫ s in Set.Icc (-L) L, (gSad j m T s - hLead j m T s)‖
      ≤ B_in * (sqrt (2 * π) * (6 * π) ^ (-(1 : ℝ) / 4) *
          M ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2)) := hle1.trans hle2
    _ ≤ B_in * (sqrt (2 * π) * (6 * π) ^ (-(1 : ℝ) / 4) *
          1 * T ^ ((1 : ℝ) / 2)) := by
        have hBnn : 0 ≤ B_in := by dsimp only [B_in]; positivity
        gcongr
    _ = _ := by rw [hT_rpow_split]; dsimp only [B_in]; ring
private lemma S_outer_g_bound (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖∫ s in Set.Ioi (sMin m T) \ Set.Icc (-(T ^ ((3 : ℝ) / 5))) (T ^ ((3 : ℝ) / 5)), gSad j m T s‖ ≤
      4 * (2 ^ (3 * j) * (2 * sqrt (2 * π / 3)) ^ (3 * j) *
          (4 ^ ((1 : ℝ) / 2) * ∫ t : ℝ, |t| ^ 0 * Real.exp (-t ^ 2)) +
        2 ^ (3 * j) *
          (4 ^ ((3 * (j : ℝ) + 1) / 2) * ∫ t : ℝ, |t| ^ (3 * j) * Real.exp (-t ^ 2))) *
      ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
      Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
      T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM1 : 1 ≤ M := by
    change (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have ha_pos : 0 < aLead m T := by unfold aLead; positivity
  set L : ℝ := T ^ ((3 : ℝ) / 5)
  let J0 : ℝ := ∫ t : ℝ, |t| ^ 0 * Real.exp (-t ^ 2)
  let Jj : ℝ := ∫ t : ℝ, |t| ^ (3 * j) * Real.exp (-t ^ 2)
  have hJ0_nn : 0 ≤ J0 := MeasureTheory.integral_nonneg fun t => by positivity
  have hJj_nn : 0 ≤ Jj := MeasureTheory.integral_nonneg fun t => by positivity
  let Cg0 : ℝ := 4 * T ^ (-(1 : ℝ) / 6) * 2 ^ (3 * j) * (2 * xLead m T) ^ (3 * j) *
    Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2))
  let Cgj : ℝ := 4 * T ^ (-(1 : ℝ) / 6) * 2 ^ (3 * j) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2))
  have hdom0 := (integrable_abs_pow_mul_exp_neg_sq ((1 / 4) * aLead m T) (by positivity) 0).const_mul Cg0
  have hdomj := (integrable_abs_pow_mul_exp_neg_sq ((1 / 4) * aLead m T) (by positivity) (3 * j)).const_mul Cgj
  have hpt : ∀ s ∈ Set.Ioi (sMin m T) \ Set.Icc (-L) L, ‖gSad j m T s‖ ≤
      Cg0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) +
      Cgj * (|s| ^ (3 * j) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) := by
    intro s hs
    have hsL : L < |s| := by
      have hnot : ¬ (-L ≤ s ∧ s ≤ L) := hs.2
      by_contra hle; push Not at hle; exact hnot (abs_le.mp hle)
    have hs2 : L ^ 2 ≤ s ^ 2 := by
      have hLnn : 0 ≤ L := by dsimp only [L]; positivity
      rw [← sq_abs s]; exact sq_le_sq' (by linarith [abs_nonneg s]) (le_of_lt hsL)
    have hexp_s : Real.exp (-(1 / 2) * aLead m T * s ^ 2) ≤
        (4 * T ^ (-(1 : ℝ) / 6)) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2) := by
      have h1 : Real.exp (-(1 / 2) * aLead m T * s ^ 2) =
          Real.exp (-(1 / 4) * aLead m T * s ^ 2) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      have h2 : Real.exp (-(1 / 4) * aLead m T * s ^ 2) ≤ Real.exp (-(1 / 4) * aLead m T * L ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right (h2.trans (exp_outer_factor_le m T hT)) (le_of_lt (Real.exp_pos _))
    calc ‖gSad j m T s‖
        ≤ (2 ^ (3 * j) * ((2 * xLead m T) ^ (3 * j) + |s| ^ (3 * j))) *
            Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
            ((4 * T ^ (-(1 : ℝ) / 6)) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) :=
          (gSad_norm_le j m T s hT hs.1).trans
            (mul_le_mul_of_nonneg_left hexp_s (by unfold xLead; positivity))
      _ = Cg0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) +
          Cgj * (|s| ^ (3 * j) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) := by
          dsimp only [Cg0, Cgj]; simp only [pow_zero, one_mul]; ring
  have hle1 : ‖∫ s in Set.Ioi (sMin m T) \ Set.Icc (-L) L, gSad j m T s‖ ≤
      ∫ s in Set.Ioi (sMin m T) \ Set.Icc (-L) L,
        (Cg0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) +
          Cgj * (|s| ^ (3 * j) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2))) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.setIntegral_mono_on ((integrableOn_gSad j m T hT).mono_set Set.sdiff_subset).norm
      (hdom0.add hdomj).integrableOn (measurableSet_Ioi.diff measurableSet_Icc) hpt
  have hle2 : ∫ s in Set.Ioi (sMin m T) \ Set.Icc (-L) L,
        (Cg0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) +
          Cgj * (|s| ^ (3 * j) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2))) ≤
      Cg0 * (∫ s : ℝ, |s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) +
        Cgj * (∫ s : ℝ, |s| ^ (3 * j) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) := by
    have hmono : ∫ s in Set.Ioi (sMin m T) \ Set.Icc (-L) L,
          (Cg0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) +
            Cgj * (|s| ^ (3 * j) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2))) ≤
        ∫ s : ℝ, (Cg0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) +
          Cgj * (|s| ^ (3 * j) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2))) := by
      conv_rhs => rw [← MeasureTheory.setIntegral_univ]
      refine MeasureTheory.setIntegral_mono_set (hdom0.add hdomj).integrableOn
        (Filter.Eventually.of_forall fun s => add_nonneg
          (by dsimp only [Cg0]; unfold xLead; positivity)
          (by dsimp only [Cgj]; positivity))
        (Filter.Eventually.of_forall fun _ _ => trivial)
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_add hdom0 hdomj, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  have hmom0 : ∫ s : ℝ, |s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2) ≤
      4 ^ ((1 : ℝ) / 2) * J0 * T ^ ((1 : ℝ) / 2) := by
    rw [integral_abs_pow_mul_exp_neg_sq_eq ((1 / 4) * aLead m T) (by positivity) 0]
    have h1 : ((1 / 4) * aLead m T) ^ (-((((0 : ℕ) : ℝ) + 1) / 2)) =
        4 ^ ((1 : ℝ) / 2) * (6 * π) ^ (-(1 : ℝ) / 4) * M ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) := by
      rw [show -((((0 : ℕ) : ℝ) + 1) / 2) = -(1 : ℝ) / 2 by norm_num,
        Real.mul_rpow (by norm_num) (le_of_lt ha_pos), aLead_rpow_neg_half m T hT]
      have h4 : (1 / 4 : ℝ) ^ (-(1 : ℝ) / 2) = 4 ^ ((1 : ℝ) / 2) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
      rw [h4]; ring
    rw [h1]
    have h6pi : (6 * π) ^ (-(1 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
    have hMneg : M ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
    calc 4 ^ ((1 : ℝ) / 2) * (6 * π) ^ (-(1 : ℝ) / 4) * M ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * J0
        ≤ 4 ^ ((1 : ℝ) / 2) * 1 * 1 * T ^ ((1 : ℝ) / 2) * J0 := by gcongr
      _ = _ := by ring
  have hmomj : ∫ s : ℝ, |s| ^ (3 * j) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2) ≤
      4 ^ ((3 * (j : ℝ) + 1) / 2) * Jj * T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2) := by
    rw [integral_abs_pow_mul_exp_neg_sq_eq ((1 / 4) * aLead m T) (by positivity) (3 * j)]
    have hexp : -((((3 * j : ℕ) : ℝ) + 1) / 2) = -((3 * (j : ℝ) + 1) / 2) := by push_cast; ring
    rw [hexp, Real.mul_rpow (by norm_num) (le_of_lt ha_pos)]
    have h4 : (1 / 4 : ℝ) ^ (-((3 * (j : ℝ) + 1) / 2)) = 4 ^ ((3 * (j : ℝ) + 1) / 2) := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
    have ha_le : (aLead m T) ^ (-((3 * (j : ℝ) + 1) / 2)) ≤ T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2) := by
      unfold aLead
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (le_of_lt hTpos),
        ← Real.rpow_neg (le_of_lt hTpos), neg_neg]
      have hsq1 : (sqrt (6 * π * M)) ^ (-((3 * (j : ℝ) + 1) / 2)) ≤ 1 := by
        refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity])
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
      have hTle : T ^ ((3 * (j : ℝ) + 1) / 2) ≤ T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hTpos]
        exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      calc (sqrt (6 * π * M)) ^ (-((3 * (j : ℝ) + 1) / 2)) * T ^ ((3 * (j : ℝ) + 1) / 2)
          ≤ 1 * (T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2)) :=
            mul_le_mul hsq1 hTle (by positivity) zero_le_one
        _ = _ := one_mul _
    rw [h4]
    calc 4 ^ ((3 * (j : ℝ) + 1) / 2) * (aLead m T) ^ (-((3 * (j : ℝ) + 1) / 2)) * Jj
        ≤ 4 ^ ((3 * (j : ℝ) + 1) / 2) * (T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2)) * Jj := by gcongr
      _ = _ := by ring
  have h2xLead : (2 * xLead m T) ^ (3 * j) =
      (2 * sqrt (2 * π / 3)) ^ (3 * j) * M ^ (3 * (j : ℝ) / 2) * T ^ (3 * (j : ℝ)) := by
    rw [mul_pow, xLead_pow_3j j m T hT, mul_pow]
    have hsq : (sqrt (2 * π / 3)) ^ (3 * j) = (2 * π / 3) ^ (3 * (j : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [hsq]; ring
  have hT_rpow_split : T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) =
      T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2) * T ^ (-(1 : ℝ) / 6) := by
    rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; ring
  have hM_le1 : M ^ (3 * (j : ℝ) / 2) ≤ M ^ (3 * (j : ℝ) / 2 + 2) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hM_le2 : (1 : ℝ) ≤ M ^ (3 * (j : ℝ) / 2 + 2) := Real.one_le_rpow hM1 (by positivity)
  calc ‖∫ s in Set.Ioi (sMin m T) \ Set.Icc (-L) L, gSad j m T s‖
      ≤ Cg0 * (4 ^ ((1 : ℝ) / 2) * J0 * T ^ ((1 : ℝ) / 2)) +
        Cgj * (4 ^ ((3 * (j : ℝ) + 1) / 2) * Jj * T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2)) := by
        refine (hle1.trans hle2).trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left hmom0 (by dsimp only [Cg0]; unfold xLead; positivity)
        · exact mul_le_mul_of_nonneg_left hmomj (by dsimp only [Cgj]; positivity)
    _ = 4 * (2 ^ (3 * j) * (2 * sqrt (2 * π / 3)) ^ (3 * j) * (4 ^ ((1 : ℝ) / 2) * J0)) *
          M ^ (3 * (j : ℝ) / 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) +
        4 * (2 ^ (3 * j) * (4 ^ ((3 * (j : ℝ) + 1) / 2) * Jj)) *
          1 * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by
        dsimp only [Cg0, Cgj]; rw [h2xLead, hT_rpow_split]; ring
    _ ≤ 4 * (2 ^ (3 * j) * (2 * sqrt (2 * π / 3)) ^ (3 * j) * (4 ^ ((1 : ℝ) / 2) * J0)) *
          M ^ (3 * (j : ℝ) / 2 + 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) +
        4 * (2 ^ (3 * j) * (4 ^ ((3 * (j : ℝ) + 1) / 2) * Jj)) *
          M ^ (3 * (j : ℝ) / 2 + 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by gcongr
    _ = _ := by ring
private lemma S_outer_h_bound (j m : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    ‖∫ s in (Set.Icc (-(T ^ ((3 : ℝ) / 5))) (T ^ ((3 : ℝ) / 5)))ᶜ, hLead j m T s‖ ≤
      4 * ((2 * π / 3) ^ (3 * (j : ℝ) / 2) *
          (4 ^ ((1 : ℝ) / 2) * ∫ t : ℝ, |t| ^ 0 * Real.exp (-t ^ 2))) *
      ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
      Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
      T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by
  have hTpos : 0 < T := by linarith
  set M : ℝ := ((m + 1 : ℕ) : ℝ)
  have hM1 : 1 ≤ M := by
    change (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hMpos : 0 < M := by linarith
  have ha_pos : 0 < aLead m T := by unfold aLead; positivity
  set L : ℝ := T ^ ((3 : ℝ) / 5)
  let J0 : ℝ := ∫ t : ℝ, |t| ^ 0 * Real.exp (-t ^ 2)
  have hJ0_nn : 0 ≤ J0 := MeasureTheory.integral_nonneg fun t => by positivity
  let Ch0 : ℝ := 4 * T ^ (-(1 : ℝ) / 6) * (xLead m T) ^ (3 * j) *
    Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2))
  have hdom0 := (integrable_abs_pow_mul_exp_neg_sq ((1 / 4) * aLead m T) (by positivity) 0).const_mul Ch0
  have hpt : ∀ s ∈ (Set.Icc (-L) L)ᶜ,
      ‖hLead j m T s‖ ≤ Ch0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) := by
    intro s hs
    have hsL : L < |s| := by
      by_contra hle; push Not at hle; exact hs (abs_le.mp hle)
    have hs2 : L ^ 2 ≤ s ^ 2 := by
      have hLnn : 0 ≤ L := by dsimp only [L]; positivity
      rw [← sq_abs s]; exact sq_le_sq' (by linarith [abs_nonneg s]) (le_of_lt hsL)
    unfold hLead
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by unfold xLead; positivity), ← pow_mul, Complex.norm_exp, Complex.norm_exp,
      ΦLead_re]
    have hre2 : (-((aLead m T : ℂ) * (s : ℂ) ^ 2)).re = -aLead m T * s ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]; ring
    rw [hre2]
    have hexp_s : Real.exp (-aLead m T * s ^ 2) ≤
        (4 * T ^ (-(1 : ℝ) / 6)) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2) := by
      have h1 : Real.exp (-aLead m T * s ^ 2) ≤ Real.exp (-(1 / 2) * aLead m T * s ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s, ha_pos])
      have h2 : Real.exp (-(1 / 2) * aLead m T * s ^ 2) =
          Real.exp (-(1 / 4) * aLead m T * s ^ 2) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2] at h1
      have h3 : Real.exp (-(1 / 4) * aLead m T * s ^ 2) ≤ Real.exp (-(1 / 4) * aLead m T * L ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact h1.trans (mul_le_mul_of_nonneg_right (h3.trans (exp_outer_factor_le m T hT)) (le_of_lt (Real.exp_pos _)))
    have h4 : Real.exp (-(c₀ / 2) * M ^ ((3 : ℝ) / 2)) ≤ Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [c₀_pos, Real.rpow_pos_of_pos hMpos ((3 : ℝ) / 2)])
    calc (xLead m T) ^ (3 * j) * Real.exp (-(c₀ / 2) * M ^ ((3 : ℝ) / 2)) * Real.exp (-aLead m T * s ^ 2)
        ≤ (xLead m T) ^ (3 * j) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
            ((4 * T ^ (-(1 : ℝ) / 6)) * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) := by
          have hxnn : 0 ≤ (xLead m T) ^ (3 * j) := by unfold xLead; positivity
          gcongr
      _ = Ch0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) := by
          dsimp only [Ch0]; simp only [pow_zero, one_mul]; ring
  have hle1 : ‖∫ s in (Set.Icc (-L) L)ᶜ, hLead j m T s‖ ≤
      ∫ s in (Set.Icc (-L) L)ᶜ, Ch0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.setIntegral_mono_on (integrable_hLead j m T hT).integrableOn.norm
      hdom0.integrableOn measurableSet_Icc.compl hpt
  have hle2 : ∫ s in (Set.Icc (-L) L)ᶜ, Ch0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) ≤
      Ch0 * ∫ s : ℝ, |s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2) := by
    have hmono : ∫ s in (Set.Icc (-L) L)ᶜ, Ch0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) ≤
        ∫ s : ℝ, Ch0 * (|s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2)) := by
      conv_rhs => rw [← MeasureTheory.setIntegral_univ]
      refine MeasureTheory.setIntegral_mono_set hdom0.integrableOn
        (Filter.Eventually.of_forall fun s => by dsimp only [Ch0]; unfold xLead; positivity)
        (Filter.Eventually.of_forall fun _ _ => trivial)
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_const_mul]
  have hmom0 : ∫ s : ℝ, |s| ^ 0 * Real.exp (-((1 / 4) * aLead m T) * s ^ 2) ≤
      4 ^ ((1 : ℝ) / 2) * J0 * T ^ ((1 : ℝ) / 2) := by
    rw [integral_abs_pow_mul_exp_neg_sq_eq ((1 / 4) * aLead m T) (by positivity) 0]
    have h1 : ((1 / 4) * aLead m T) ^ (-((((0 : ℕ) : ℝ) + 1) / 2)) =
        4 ^ ((1 : ℝ) / 2) * (6 * π) ^ (-(1 : ℝ) / 4) * M ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) := by
      rw [show -((((0 : ℕ) : ℝ) + 1) / 2) = -(1 : ℝ) / 2 by norm_num,
        Real.mul_rpow (by norm_num) (le_of_lt ha_pos), aLead_rpow_neg_half m T hT]
      have h4 : (1 / 4 : ℝ) ^ (-(1 : ℝ) / 2) = 4 ^ ((1 : ℝ) / 2) := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
      rw [h4]; ring
    rw [h1]
    have h6pi : (6 * π) ^ (-(1 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
    have hMneg : M ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
    calc 4 ^ ((1 : ℝ) / 2) * (6 * π) ^ (-(1 : ℝ) / 4) * M ^ (-(1 : ℝ) / 4) * T ^ ((1 : ℝ) / 2) * J0
        ≤ 4 ^ ((1 : ℝ) / 2) * 1 * 1 * T ^ ((1 : ℝ) / 2) * J0 := by gcongr
      _ = _ := by ring
  have hT_rpow_split : T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) =
      T ^ (3 * (j : ℝ)) * T ^ ((1 : ℝ) / 2) * T ^ (-(1 : ℝ) / 6) := by
    rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; ring
  have hM_le1 : M ^ (3 * (j : ℝ) / 2) ≤ M ^ (3 * (j : ℝ) / 2 + 2) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc ‖∫ s in (Set.Icc (-L) L)ᶜ, hLead j m T s‖
      ≤ Ch0 * (4 ^ ((1 : ℝ) / 2) * J0 * T ^ ((1 : ℝ) / 2)) :=
        (hle1.trans hle2).trans (mul_le_mul_of_nonneg_left hmom0 (by dsimp only [Ch0]; unfold xLead; positivity))
    _ = 4 * ((2 * π / 3) ^ (3 * (j : ℝ) / 2) * (4 ^ ((1 : ℝ) / 2) * J0)) *
          M ^ (3 * (j : ℝ) / 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by
        dsimp only [Ch0]; rw [xLead_pow_3j j m T hT, hT_rpow_split]; ring
    _ ≤ 4 * ((2 * π / 3) ^ (3 * (j : ℝ) / 2) * (4 ^ ((1 : ℝ) / 2) * J0)) *
          M ^ (3 * (j : ℝ) / 2 + 2) * Real.exp (-(c₀ / 4) * M ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by gcongr
private lemma S_term_sub_lead_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ∀ m : ℕ,
      ‖S_term j m T - leadTerm j m T‖ ≤
        C * ((m + 1 : ℕ) : ℝ) ^ ((3 * (j : ℝ) / 2 + 2 : ℝ)) *
          Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
          T ^ ((3 * (j : ℝ) + 1 / 2 - 1 / 6 : ℝ)) := by
  let J0 : ℝ := ∫ t : ℝ, |t| ^ 0 * Real.exp (-t ^ 2)
  let Jj : ℝ := ∫ t : ℝ, |t| ^ (3 * j) * Real.exp (-t ^ 2)
  have hJ0_nn : 0 ≤ J0 := MeasureTheory.integral_nonneg fun t => by positivity
  have hJj_nn : 0 ≤ Jj := MeasureTheory.integral_nonneg fun t => by positivity
  have hc0 : 0 < c₀ := c₀_pos
  let K_inner : ℝ :=
    (((3 * j : ℕ) : ℝ) * (3 * sqrt (2 * π / 3)) ^ (3 * j) +
      (2 * π / 3) ^ (3 * (j : ℝ) / 2) * (2 * c₀ + (2 * sqrt (6 * π) + 2))) *
    (sqrt (2 * π) * (6 * π) ^ (-(1 : ℝ) / 4))
  let K_out : ℝ :=
    4 * (2 ^ (3 * j) * (2 * sqrt (2 * π / 3)) ^ (3 * j) * (4 ^ ((1 : ℝ) / 2) * J0) +
      2 ^ (3 * j) * (4 ^ ((3 * (j : ℝ) + 1) / 2) * Jj) +
      (2 * π / 3) ^ (3 * (j : ℝ) / 2) * (4 ^ ((1 : ℝ) / 2) * J0))
  refine ⟨K_inner + K_out + 1, by positivity, fun T hT m => ?_⟩
  set L : ℝ := T ^ ((3 : ℝ) / 5)
  let I : Set ℝ := Set.Icc (-L) L
  let A : Set ℝ := Set.Ioi (sMin m T)
  have hIA : I ⊆ A := fun s hs => lt_of_lt_of_le (sMin_lt_neg_L m T hT) hs.1
  have hS_eq : S_term j m T = vRay * ∫ s in A, gSad j m T s := by
    unfold S_term
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [fInt_neg_eq_ΦSad, ΦSad_shift m T hT s]
    unfold gSad
    rw [mul_assoc ((-(x0 m T + vRay * (s : ℂ)) ^ 3) ^ j), ← Complex.exp_add]
    congr 2; ring
  have hL_eq : leadTerm j m T = vRay * ∫ s : ℝ, hLead j m T s := leadTerm_eq_gaussian j m T hT
  have hsplit_int :
      (∫ s in A, gSad j m T s) - (∫ s : ℝ, hLead j m T s) =
        (∫ s in I, (gSad j m T s - hLead j m T s)) + (∫ s in A \ I, gSad j m T s) -
          (∫ s in Iᶜ, hLead j m T s) := by
    have hA_eq : A = I ∪ (A \ I) := (Set.union_sdiff_cancel hIA).symm
    have hA_int : ∫ s in A, gSad j m T s = (∫ s in I, gSad j m T s) + (∫ s in A \ I, gSad j m T s) := by
      conv_lhs => rw [hA_eq]
      exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        (measurableSet_Ioi.diff measurableSet_Icc)
        ((integrableOn_gSad j m T hT).mono_set hIA) ((integrableOn_gSad j m T hT).mono_set Set.sdiff_subset)
    have hR_int : ∫ s : ℝ, hLead j m T s = (∫ s in I, hLead j m T s) + (∫ s in Iᶜ, hLead j m T s) := by
      rw [← MeasureTheory.setIntegral_univ, ← Set.union_compl_self I]
      exact MeasureTheory.setIntegral_union disjoint_compl_right measurableSet_Icc.compl
        (integrable_hLead j m T hT).integrableOn (integrable_hLead j m T hT).integrableOn
    rw [hA_int, hR_int, MeasureTheory.integral_sub ((integrableOn_gSad j m T hT).mono_set hIA)
      (integrable_hLead j m T hT).integrableOn]
    ring
  rw [hS_eq, hL_eq, ← mul_sub, norm_mul, norm_vRay, one_mul, hsplit_int]
  have htri : ‖(∫ s in I, (gSad j m T s - hLead j m T s)) + (∫ s in A \ I, gSad j m T s) -
        (∫ s in Iᶜ, hLead j m T s)‖ ≤
      ‖∫ s in I, (gSad j m T s - hLead j m T s)‖ + ‖∫ s in A \ I, gSad j m T s‖ +
        ‖∫ s in Iᶜ, hLead j m T s‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1 := S_inner_bound j m T hT
  have h2 := S_outer_g_bound j m T hT
  have h3 := S_outer_h_bound j m T hT
  have hfac_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
      Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
      T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by positivity
  calc _ ≤ _ := htri
    _ ≤ (K_inner + K_out) * ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
          Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by dsimp only [K_inner, K_out, J0, Jj]; linarith
    _ ≤ (K_inner + K_out + 1) * ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
          Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
          T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by nlinarith
private lemma summable_leadTerm (j : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    Summable (fun m : ℕ => leadTerm j m T) := by
  have hdom : Summable (fun m : ℕ =>
      (T ^ (3 * (j : ℝ) + 1 / 2) * ‖A_const j‖) *
        (((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 - 1 / 4) *
          Real.exp (-(c₀ / 2) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))) :=
    (summable_rpow_mul_exp_neg_three_halves (3 * (j : ℝ) / 2 - 1 / 4) (c₀ / 2) (by linarith [c₀_pos])).mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  unfold leadTerm
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Complex.norm_exp]
  rw [ΦLead_re]
  exact le_of_eq (by ring)
private lemma summable_tail_term (j : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    Summable (fun m : ℕ => tail_term j m T) := by
  have hdom : Summable (fun m : ℕ =>
      (((3 * j).factorial : ℝ) / π ^ (3 * j + 1) * T⁻¹) *
        (((m + 1 : ℕ) : ℝ) ^ (0 : ℝ) * Real.exp (-1 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))) :=
    (summable_rpow_mul_exp_neg_three_halves 0 1 one_pos).mul_left _
  refine Summable.of_norm_bounded hdom fun m => ?_
  have h := tail_term_bound j m T hT
  simpa [Real.rpow_zero, one_mul, neg_one_mul, mul_assoc, mul_left_comm, mul_comm] using h
private lemma summable_S_part (j : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    Summable (fun m : ℕ => S_term j m T - tail_term j m T) := by
  obtain ⟨C, _, hC⟩ := S_term_sub_lead_bound j
  have hdiff_sum : Summable (fun m : ℕ => S_term j m T - leadTerm j m T) := by
    have hdom : Summable (fun m : ℕ =>
        (C * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6)) *
          (((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
            Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))) :=
      (summable_rpow_mul_exp_neg_three_halves (3 * (j : ℝ) / 2 + 2) (c₀ / 4) (by linarith [c₀_pos])).mul_left _
    refine Summable.of_norm_bounded hdom fun m => ?_
    calc ‖S_term j m T - leadTerm j m T‖
        ≤ C * ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
            Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
            T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := hC T hT m
      _ = _ := by ring
  have hS_sum : Summable (fun m : ℕ => S_term j m T) :=
    (hdiff_sum.add (summable_leadTerm j T hT)).congr fun m => by ring
  exact hS_sum.sub (summable_tail_term j T hT)
theorem S_part_asymptotic (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖S_part j T - (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G_mode j T‖ ≤
        C * T ^ ((3 * (j : ℝ) + 1 / 2 - 1 / 6 : ℝ)) := by
  obtain ⟨C1, hC1pos, hC1⟩ := S_term_sub_lead_bound j
  let S1 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
    Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))
  let S2 : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (0 : ℝ) *
    Real.exp (-1 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))
  let C2 : ℝ := (((3 * j).factorial : ℝ) / π ^ (3 * j + 1)) * S2
  refine ⟨C1 * S1 + C2 + 1, by
    have hS1 : 0 ≤ S1 := tsum_nonneg fun m => by positivity
    have hS2 : 0 ≤ S2 := tsum_nonneg fun m => by positivity
    positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hG_eq : (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G_mode j T =
      ∑' m : ℕ, leadTerm j m T := by
    unfold G_mode
    rw [← mul_assoc, ← tsum_mul_left]
    congr 1; ext m
    unfold leadTerm ΦLead
    push_cast
    ring
  have hS_sum : Summable (fun m : ℕ => S_term j m T) :=
    ((summable_S_part j T hT).add (summable_tail_term j T hT)).congr fun m => by ring
  have hdiff_eq : S_part j T - (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G_mode j T =
      (∑' m : ℕ, (S_term j m T - leadTerm j m T)) - ∑' m : ℕ, tail_term j m T := by
    unfold S_part
    rw [hG_eq, hS_sum.tsum_sub (summable_tail_term j T hT), hS_sum.tsum_sub (summable_leadTerm j T hT)]
    ring
  rw [hdiff_eq]
  have hpart1 : ‖∑' m : ℕ, (S_term j m T - leadTerm j m T)‖ ≤
      C1 * S1 * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by
    have hdom : Summable (fun m : ℕ =>
        (C1 * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6)) *
          (((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
            Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))) :=
      (summable_rpow_mul_exp_neg_three_halves (3 * (j : ℝ) / 2 + 2) (c₀ / 4) (by linarith [c₀_pos])).mul_left _
    have hsub := hS_sum.sub (summable_leadTerm j T hT)
    have hle1 := norm_tsum_le_tsum_norm hsub.norm
    have hle2 : (∑' m : ℕ, ‖S_term j m T - leadTerm j m T‖) ≤
        ∑' m : ℕ, (C1 * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6)) *
          (((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
            Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))) := by
      refine Summable.tsum_le_tsum (fun m => ?_) hsub.norm hdom
      calc ‖S_term j m T - leadTerm j m T‖
          ≤ C1 * ((m + 1 : ℕ) : ℝ) ^ (3 * (j : ℝ) / 2 + 2) *
              Real.exp (-(c₀ / 4) * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) *
              T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := hC1 T hT m
        _ = _ := by ring
    rw [tsum_mul_left] at hle2
    calc _ ≤ _ := hle1.trans hle2
      _ = C1 * S1 * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by dsimp only [S1]; ring
  have hpart2 : ‖∑' m : ℕ, tail_term j m T‖ ≤
      C2 * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by
    have hdom : Summable (fun m : ℕ =>
        (((3 * j).factorial : ℝ) / π ^ (3 * j + 1) * T⁻¹) *
          (((m + 1 : ℕ) : ℝ) ^ (0 : ℝ) * Real.exp (-1 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)))) :=
      (summable_rpow_mul_exp_neg_three_halves 0 1 one_pos).mul_left _
    have hle1 := norm_tsum_le_tsum_norm (summable_tail_term j T hT).norm
    have hle2 : (∑' m : ℕ, ‖tail_term j m T‖) ≤
        ∑' m : ℕ, (((3 * j).factorial : ℝ) / π ^ (3 * j + 1) * T⁻¹) *
          (((m + 1 : ℕ) : ℝ) ^ (0 : ℝ) * Real.exp (-1 * ((m + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))) := by
      refine Summable.tsum_le_tsum (fun m => ?_) (summable_tail_term j T hT).norm hdom
      have h := tail_term_bound j m T hT
      simpa [Real.rpow_zero, one_mul, neg_one_mul, mul_assoc, mul_left_comm, mul_comm] using h
    rw [tsum_mul_left] at hle2
    have hT_le : T⁻¹ ≤ T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by
      rw [← Real.rpow_neg_one T]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity])
    have hS2_nn : 0 ≤ S2 := tsum_nonneg fun m => by positivity
    calc ‖∑' m : ℕ, tail_term j m T‖
        ≤ (((3 * j).factorial : ℝ) / π ^ (3 * j + 1) * T⁻¹) * S2 := hle1.trans hle2
      _ = C2 * T⁻¹ := by dsimp only [C2]; ring
      _ ≤ C2 * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) :=
          mul_le_mul_of_nonneg_left hT_le (by dsimp only [C2]; positivity)
  have hT_nn : 0 ≤ T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := Real.rpow_nonneg (le_of_lt hTpos) _
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ C1 * S1 * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) + C2 * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) :=
        add_le_add hpart1 hpart2
    _ ≤ (C1 * S1 + C2 + 1) * T ^ (3 * (j : ℝ) + 1 / 2 - 1 / 6) := by nlinarith
theorem decomp_eq (j : ℕ) (T : ℝ) (hT : 10 ≤ T) :
    (if j = 0 then (1 / 2 : ℂ) else 0) + I_int j 0 (zT T) +
      ∑' m : ℕ, (I_int j (m + 1 : ℤ) (zT T) + I_int j (-(m + 1 : ℤ)) (zT T)) =
    R_part j T + S_part j T := by
  unfold R_part S_part
  have hterm : (fun m : ℕ => I_int j (m + 1 : ℤ) (zT T) + I_int j (-(m + 1 : ℤ)) (zT T)) =
      fun m : ℕ => (I_int j (m + 1 : ℤ) (zT T) + E_term j m T) + (S_term j m T - tail_term j m T) := by
    ext m
    rw [contour_neg_decomp j m T hT]
    ring
  rw [hterm, (summable_reg_series j T hT).tsum_add (summable_S_part j T hT)]
  ring
end OMA.Mo252570.Saddle
end
section
namespace OMA.Mo252570.Taylor
open scoped Real
open Complex Real Filter Topology
open scoped BigOperators
noncomputable def zT (T : ℝ) : ℂ :=
  ((T ^ 3 : ℝ)⁻¹ : ℂ) + Complex.I * ((T ^ 2 : ℝ)⁻¹ : ℂ)
def HasLaurentExp (f : ℝ → ℂ) (K : ℤ) (a : ℤ → ℂ) : Prop :=
  (∀ n < K, a n = 0) ∧
  ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
    ‖f T - ∑ n ∈ Finset.Icc K (N : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ ≤
      C * T ^ (-((N : ℝ) + 1) / 3)
private lemma rpow_neg_div_three_add {T : ℝ} (hT : 0 < T) (m n : ℤ) :
    ((T ^ (-(m : ℝ) / 3) : ℝ) : ℂ) * ((T ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      ((T ^ (-((m + n : ℤ) : ℝ) / 3) : ℝ) : ℂ) := by
  norm_cast
  rw [← Real.rpow_add hT]
  congr 1
  push_cast
  ring
private lemma rpow_neg_div_three_mono {T : ℝ} (hT : 1 ≤ T) {a b : ℝ} (hab : a ≤ b) :
    T ^ a ≤ T ^ b :=
  Real.rpow_le_rpow_of_exponent_le hT hab
private lemma norm_rpow_cast {T : ℝ} (hT : 0 < T) (e : ℝ) :
    ‖((T ^ e : ℝ) : ℂ)‖ = T ^ e := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hT e).le]
private lemma hasLaurentExp_shift {f : ℝ → ℂ} {K K' : ℤ} {a : ℤ → ℂ}
    (h : HasLaurentExp f K a) (hK : K' ≤ K) : HasLaurentExp f K' a := by
  refine ⟨fun n hn => h.1 n (lt_of_lt_of_le hn hK), fun N => ?_⟩
  obtain ⟨C, hC, hbd⟩ := h.2 N
  refine ⟨C, hC, fun T hT => ?_⟩
  have hsum : ∑ n ∈ Finset.Icc K' (N : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc K (N : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc hK le_rfl) ?_
    intro n hn hnot
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn hnot
    have hlt : n < K := by omega
    simp [h.1 n hlt]
  rw [hsum]
  exact hbd T hT
private lemma hasLaurentExp_const (c : ℂ) :
    HasLaurentExp (fun _ => c) 0 (fun n => if n = 0 then c else 0) := by
  refine ⟨fun n hn => if_neg (ne_of_lt hn), fun N => ⟨1, one_pos, fun T hT => ?_⟩⟩
  have hsum : ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ),
      (if n = 0 then c else 0) * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) = c := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h0; exfalso; exact h0 (Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg N⟩)
  rw [hsum, sub_self, norm_zero]
  have hTpos : 0 < T := by linarith
  positivity
private lemma hasLaurentExp_smul {f : ℝ → ℂ} {K : ℤ} {a : ℤ → ℂ}
    (c : ℂ) (h : HasLaurentExp f K a) :
    HasLaurentExp (fun T => c * f T) K (fun n => c * a n) := by
  refine ⟨fun n hn => by simp [h.1 n hn], fun N => ?_⟩
  obtain ⟨C, hC, hbd⟩ := h.2 N
  refine ⟨(‖c‖ + 1) * C, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  have hrew : c * f T - ∑ n ∈ Finset.Icc K (N : ℤ),
      c * a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      c * (f T - ∑ n ∈ Finset.Icc K (N : ℤ),
        a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrew, norm_mul]
  calc ‖c‖ * ‖f T - ∑ n ∈ Finset.Icc K (N : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖
      ≤ ‖c‖ * (C * T ^ (-((N : ℝ) + 1) / 3)) := by gcongr; exact hbd T hT
    _ ≤ (‖c‖ + 1) * C * T ^ (-((N : ℝ) + 1) / 3) := by
        have : 0 ≤ C * T ^ (-((N : ℝ) + 1) / 3) := by positivity
        nlinarith
private lemma hasLaurentExp_add {f g : ℝ → ℂ} {K₁ K₂ : ℤ} {a b : ℤ → ℂ}
    (hf : HasLaurentExp f K₁ a) (hg : HasLaurentExp g K₂ b) :
    HasLaurentExp (fun T => f T + g T) (min K₁ K₂) (fun n => a n + b n) := by
  have hf' := hasLaurentExp_shift hf (min_le_left K₁ K₂)
  have hg' := hasLaurentExp_shift hg (min_le_right K₁ K₂)
  refine ⟨fun n hn => by simp [hf'.1 n hn, hg'.1 n hn], fun N => ?_⟩
  obtain ⟨C₁, hC₁, hbd₁⟩ := hf'.2 N
  obtain ⟨C₂, hC₂, hbd₂⟩ := hg'.2 N
  refine ⟨C₁ + C₂, by linarith, fun T hT => ?_⟩
  have hrew : f T + g T - ∑ n ∈ Finset.Icc (min K₁ K₂) (N : ℤ),
      (a n + b n) * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      (f T - ∑ n ∈ Finset.Icc (min K₁ K₂) (N : ℤ),
        a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) +
      (g T - ∑ n ∈ Finset.Icc (min K₁ K₂) (N : ℤ),
        b n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  rw [hrew]
  calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ C₁ * T ^ (-((N : ℝ) + 1) / 3) + C₂ * T ^ (-((N : ℝ) + 1) / 3) :=
        add_le_add (hbd₁ T hT) (hbd₂ T hT)
    _ = (C₁ + C₂) * T ^ (-((N : ℝ) + 1) / 3) := by ring
private lemma hasLaurentExp_bound {f : ℝ → ℂ} {K : ℤ} {a : ℤ → ℂ}
    (hf : HasLaurentExp f K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ‖f T‖ ≤ C * T ^ (-(K : ℝ) / 3) := by
  let M : ℕ := Int.toNat (max 0 K)
  obtain ⟨C₀, hC₀, hbd⟩ := hf.2 M
  let S : ℝ := ∑ n ∈ Finset.Icc K (M : ℤ), ‖a n‖
  refine ⟨S + C₀ + 1, by positivity, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hsum_le : ‖∑ n ∈ Finset.Icc K (M : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ ≤
      S * T ^ (-(K : ℝ) / 3) := by
    calc ‖∑ n ∈ Finset.Icc K (M : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc K (M : ℤ), ‖a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc K (M : ℤ), ‖a n‖ * T ^ (-(K : ℝ) / 3) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_rpow_cast hTpos]
          have hnK : K ≤ n := (Finset.mem_Icc.mp hn).1
          gcongr
      _ = S * T ^ (-(K : ℝ) / 3) := by rw [← Finset.sum_mul]
  have hMge : (K : ℝ) ≤ (M : ℝ) + 1 := by
    have : K ≤ (M : ℤ) + 1 := by dsimp only [M]; omega
    exact_mod_cast this
  have hrem_le : C₀ * T ^ (-((M : ℝ) + 1) / 3) ≤ C₀ * T ^ (-(K : ℝ) / 3) := by
    gcongr
  have htri : ‖f T‖ ≤ ‖f T - ∑ n ∈ Finset.Icc K (M : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ +
      ‖∑ n ∈ Finset.Icc K (M : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ := by
    have := norm_add_le (f T - ∑ n ∈ Finset.Icc K (M : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ))
      (∑ n ∈ Finset.Icc K (M : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ))
    simpa [sub_add_cancel] using this
  have hpow_pos : 0 < T ^ (-(K : ℝ) / 3) := Real.rpow_pos_of_pos hTpos _
  nlinarith [hbd T hT]
private noncomputable def laurentConv (K₁ K₂ : ℤ) (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc K₁ (n - K₂), a k * b (n - k)
private lemma hasLaurentExp_mul {f g : ℝ → ℂ} {K₁ K₂ : ℤ} {a b : ℤ → ℂ}
    (hf : HasLaurentExp f K₁ a) (hg : HasLaurentExp g K₂ b) :
    HasLaurentExp (fun T => f T * g T) (K₁ + K₂) (laurentConv K₁ K₂ a b) := by
  refine ⟨fun n hn => ?_, fun N => ?_⟩
  · unfold laurentConv
    have hempty : Finset.Icc K₁ (n - K₂) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]; omega
    simp [hempty]
  · let M₁ : ℕ := Int.toNat (max 0 ((N : ℤ) + 1 - K₂))
    let M₂ : ℕ := Int.toNat (max 0 ((N : ℤ) + 1 - K₁))
    obtain ⟨Cf, hCf, hbdf⟩ := hf.2 M₁
    obtain ⟨Cg, hCg, hbdg⟩ := hg.2 M₂
    obtain ⟨Bf, hBf, hBf_le⟩ := hasLaurentExp_bound hf
    let Pf : ℝ → ℂ := fun T => ∑ k ∈ Finset.Icc K₁ (M₁ : ℤ), a k * (((T : ℝ) ^ (-(k : ℝ) / 3) : ℝ) : ℂ)
    let Pg : ℝ → ℂ := fun T => ∑ l ∈ Finset.Icc K₂ (M₂ : ℤ), b l * (((T : ℝ) ^ (-(l : ℝ) / 3) : ℝ) : ℂ)
    let Sg : ℝ := ∑ l ∈ Finset.Icc K₂ (M₂ : ℤ), ‖b l‖
    let tailC : ℝ := ∑ p ∈ (Finset.Icc K₁ (M₁ : ℤ) ×ˢ Finset.Icc K₂ (M₂ : ℤ)), ‖a p.1‖ * ‖b p.2‖
    refine ⟨Bf * Cg + Cf * Sg + tailC + 1, by positivity, fun T hT => ?_⟩
    have hT1 : 1 ≤ T := by linarith
    have hTpos : 0 < T := by linarith
    have hPg_le : ‖Pg T‖ ≤ Sg * T ^ (-(K₂ : ℝ) / 3) := by
      calc ‖Pg T‖ ≤ ∑ l ∈ Finset.Icc K₂ (M₂ : ℤ), ‖b l * (((T : ℝ) ^ (-(l : ℝ) / 3) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.Icc K₂ (M₂ : ℤ), ‖b l‖ * T ^ (-(K₂ : ℝ) / 3) := by
            refine Finset.sum_le_sum fun l hl => ?_
            rw [norm_mul, norm_rpow_cast hTpos]
            gcongr
            exact (Finset.mem_Icc.mp hl).1
        _ = Sg * T ^ (-(K₂ : ℝ) / 3) := by rw [← Finset.sum_mul]
    have hsplit : f T * g T - ∑ n ∈ Finset.Icc (K₁ + K₂) (N : ℤ),
          laurentConv K₁ K₂ a b n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
        f T * (g T - Pg T) + (f T - Pf T) * Pg T +
        (Pf T * Pg T - ∑ n ∈ Finset.Icc (K₁ + K₂) (N : ℤ),
          laurentConv K₁ K₂ a b n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) := by ring
    have hprod_eq : Pf T * Pg T =
        ∑ p ∈ Finset.Icc K₁ (M₁ : ℤ) ×ˢ Finset.Icc K₂ (M₂ : ℤ),
          (a p.1 * b p.2) * (((T : ℝ) ^ (-((p.1 + p.2 : ℤ) : ℝ) / 3) : ℝ) : ℂ) := by
      dsimp only [Pf, Pg]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← rpow_neg_div_three_add hTpos p.1 p.2]
      ring
    have hconv_eq : ∑ n ∈ Finset.Icc (K₁ + K₂) (N : ℤ),
          laurentConv K₁ K₂ a b n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
        ∑ p ∈ (Finset.Icc K₁ (M₁ : ℤ) ×ˢ Finset.Icc K₂ (M₂ : ℤ)).filter (fun p => p.1 + p.2 ≤ (N : ℤ)),
          (a p.1 * b p.2) * (((T : ℝ) ^ (-((p.1 + p.2 : ℤ) : ℝ) / 3) : ℝ) : ℂ) := by
      unfold laurentConv
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
      · rintro ⟨n, k⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hM1 : (N : ℤ) + 1 - K₂ ≤ (M₁ : ℤ) := by dsimp only [M₁]; omega
        have hM2 : (N : ℤ) + 1 - K₁ ≤ (M₂ : ℤ) := by dsimp only [M₂]; omega
        refine ⟨⟨⟨hx.2.1, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> omega
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        have h1 : b₁ = b₂ := congr_arg Prod.fst h
        have h2 : a₁ - b₁ = a₂ - b₂ := congr_arg Prod.snd h
        have ha : a₁ = a₂ := by omega
        subst ha; subst h1; rfl
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, by simp⟩
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        omega
      · intro x _
        have : x.2 + (x.1 - x.2) = x.1 := by omega
        simp [this]
    have hdiff_eq : Pf T * Pg T - ∑ n ∈ Finset.Icc (K₁ + K₂) (N : ℤ),
          laurentConv K₁ K₂ a b n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
        ∑ p ∈ (Finset.Icc K₁ (M₁ : ℤ) ×ˢ Finset.Icc K₂ (M₂ : ℤ)).filter (fun p => ¬ (p.1 + p.2 ≤ (N : ℤ))),
          (a p.1 * b p.2) * (((T : ℝ) ^ (-((p.1 + p.2 : ℤ) : ℝ) / 3) : ℝ) : ℂ) := by
      rw [hprod_eq, hconv_eq]
      have := Finset.sum_filter_add_sum_filter_not
        (Finset.Icc K₁ (M₁ : ℤ) ×ˢ Finset.Icc K₂ (M₂ : ℤ))
        (fun p => p.1 + p.2 ≤ (N : ℤ))
        (fun p => (a p.1 * b p.2) * (((T : ℝ) ^ (-((p.1 + p.2 : ℤ) : ℝ) / 3) : ℝ) : ℂ))
      exact (eq_sub_of_add_eq' this).symm
    have hdiff_le : ‖Pf T * Pg T - ∑ n ∈ Finset.Icc (K₁ + K₂) (N : ℤ),
          laurentConv K₁ K₂ a b n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ ≤
        tailC * T ^ (-((N : ℝ) + 1) / 3) := by
      rw [hdiff_eq]
      calc ‖∑ p ∈ _, _‖ ≤ ∑ p ∈ (Finset.Icc K₁ (M₁ : ℤ) ×ˢ Finset.Icc K₂ (M₂ : ℤ)).filter
            (fun p => ¬ (p.1 + p.2 ≤ (N : ℤ))),
            ‖(a p.1 * b p.2) * (((T : ℝ) ^ (-((p.1 + p.2 : ℤ) : ℝ) / 3) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ (Finset.Icc K₁ (M₁ : ℤ) ×ˢ Finset.Icc K₂ (M₂ : ℤ)).filter
            (fun p => ¬ (p.1 + p.2 ≤ (N : ℤ))),
            (‖a p.1‖ * ‖b p.2‖) * T ^ (-((N : ℝ) + 1) / 3) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [norm_mul, norm_mul, norm_rpow_cast hTpos]
            gcongr
            have hp' : (N : ℤ) + 1 ≤ p.1 + p.2 := by
              have := (Finset.mem_filter.mp hp).2; omega
            exact_mod_cast hp'
        _ ≤ ∑ p ∈ (Finset.Icc K₁ (M₁ : ℤ) ×ˢ Finset.Icc K₂ (M₂ : ℤ)),
            (‖a p.1‖ * ‖b p.2‖) * T ^ (-((N : ℝ) + 1) / 3) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = tailC * T ^ (-((N : ℝ) + 1) / 3) := by rw [← Finset.sum_mul]
    have hterm1 : ‖f T * (g T - Pg T)‖ ≤ Bf * Cg * T ^ (-((N : ℝ) + 1) / 3) := by
      rw [norm_mul]
      calc ‖f T‖ * ‖g T - Pg T‖
          ≤ (Bf * T ^ (-(K₁ : ℝ) / 3)) * (Cg * T ^ (-((M₂ : ℝ) + 1) / 3)) :=
            mul_le_mul (hBf_le T hT) (hbdg T hT) (norm_nonneg _) (by positivity)
        _ = Bf * Cg * (T ^ (-(K₁ : ℝ) / 3) * T ^ (-((M₂ : ℝ) + 1) / 3)) := by ring
        _ = Bf * Cg * T ^ (-(K₁ : ℝ) / 3 + -((M₂ : ℝ) + 1) / 3) := by rw [← Real.rpow_add hTpos]
        _ ≤ Bf * Cg * T ^ (-((N : ℝ) + 1) / 3) := by
            gcongr
            have hM₂ : (N : ℤ) + 1 - K₁ ≤ (M₂ : ℤ) := by dsimp only [M₂]; omega
            have : (N : ℝ) + 1 - (K₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM₂
            linarith
    have hterm2 : ‖(f T - Pf T) * Pg T‖ ≤ Cf * Sg * T ^ (-((N : ℝ) + 1) / 3) := by
      rw [norm_mul]
      calc ‖f T - Pf T‖ * ‖Pg T‖
          ≤ (Cf * T ^ (-((M₁ : ℝ) + 1) / 3)) * (Sg * T ^ (-(K₂ : ℝ) / 3)) :=
            mul_le_mul (hbdf T hT) hPg_le (norm_nonneg _) (by positivity)
        _ = Cf * Sg * (T ^ (-((M₁ : ℝ) + 1) / 3) * T ^ (-(K₂ : ℝ) / 3)) := by ring
        _ = Cf * Sg * T ^ (-((M₁ : ℝ) + 1) / 3 + -(K₂ : ℝ) / 3) := by rw [← Real.rpow_add hTpos]
        _ ≤ Cf * Sg * T ^ (-((N : ℝ) + 1) / 3) := by
            gcongr
            have hM₁ : (N : ℤ) + 1 - K₂ ≤ (M₁ : ℤ) := by dsimp only [M₁]; omega
            have : (N : ℝ) + 1 - (K₂ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
            linarith
    rw [hsplit]
    have hpow_pos : 0 < T ^ (-((N : ℝ) + 1) / 3) := Real.rpow_pos_of_pos hTpos _
    calc ‖f T * (g T - Pg T) + (f T - Pf T) * Pg T + _‖
        ≤ ‖f T * (g T - Pg T) + (f T - Pf T) * Pg T‖ + ‖_‖ := norm_add_le _ _
      _ ≤ ‖f T * (g T - Pg T)‖ + ‖(f T - Pf T) * Pg T‖ + ‖_‖ := by gcongr; exact norm_add_le _ _
      _ ≤ Bf * Cg * T ^ (-((N : ℝ) + 1) / 3) + Cf * Sg * T ^ (-((N : ℝ) + 1) / 3) +
          tailC * T ^ (-((N : ℝ) + 1) / 3) := by linarith
      _ ≤ (Bf * Cg + Cf * Sg + tailC + 1) * T ^ (-((N : ℝ) + 1) / 3) := by nlinarith
private lemma hasLaurentExp_pow {f : ℝ → ℂ} {K : ℤ} {a : ℤ → ℂ}
    (hf : HasLaurentExp f K a) (d : ℕ) :
    ∃ b : ℤ → ℂ, HasLaurentExp (fun T => (f T) ^ d) ((d : ℤ) * K) b := by
  induction d with
  | zero =>
    refine ⟨fun n => if n = 0 then 1 else 0, ?_⟩
    simpa using hasLaurentExp_const 1
  | succ d ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨laurentConv ((d : ℤ) * K) K b a, ?_⟩
    have hmul := hasLaurentExp_mul hb hf
    have hpow : (fun T => (f T) ^ (d + 1)) = (fun T => (f T) ^ d * f T) := by
      ext T; rw [pow_succ]
    have hK : ((d + 1 : ℕ) : ℤ) * K = (d : ℤ) * K + K := by push_cast; ring
    rw [hpow, hK]
    exact hmul
private lemma hasLaurentExp_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (K : ι → ℤ) (a : ι → ℤ → ℂ)
    (h : ∀ i ∈ s, HasLaurentExp (f i) (K i) (a i)) :
    ∃ (K₀ : ℤ) (b : ℤ → ℂ), HasLaurentExp (fun T => ∑ i ∈ s, f i T) K₀ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ => 0, by simpa using hasLaurentExp_const 0⟩
  | @insert x s hx ih =>
    obtain ⟨Ks, bs, hbs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hx' := h x (Finset.mem_insert_self x s)
    refine ⟨min (K x) Ks, fun n => a x n + bs n, ?_⟩
    have hsum : (fun T => ∑ i ∈ insert x s, f i T) = (fun T => f x T + ∑ i ∈ s, f i T) := by
      ext T; rw [Finset.sum_insert hx]
    rw [hsum]
    exact hasLaurentExp_add hx' hbs
private lemma hasLaurentExp_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (K : ι → ℤ) (a : ι → ℤ → ℂ)
    (h : ∀ i ∈ s, HasLaurentExp (f i) (K i) (a i)) :
    ∃ (K₀ : ℤ) (b : ℤ → ℂ), HasLaurentExp (fun T => ∏ i ∈ s, f i T) K₀ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun n => if n = 0 then 1 else 0, by simpa using hasLaurentExp_const 1⟩
  | @insert x s hx ih =>
    obtain ⟨Ks, bs, hbs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hx' := h x (Finset.mem_insert_self x s)
    refine ⟨K x + Ks, laurentConv (K x) Ks (a x) bs, ?_⟩
    have hprod : (fun T => ∏ i ∈ insert x s, f i T) = (fun T => f x T * ∏ i ∈ s, f i T) := by
      ext T; rw [Finset.prod_insert hx]
    rw [hprod]
    exact hasLaurentExp_mul hx' hbs
private lemma norm_exp_sub_sum_le_simple (w : ℂ) (hw : ‖w‖ ≤ 1) (m : ℕ) :
    ‖Complex.exp w - ∑ k ∈ Finset.range m, w ^ k / (k.factorial : ℂ)‖ ≤
      4 * ‖w‖ ^ m := by
  by_cases hm : m = 0
  · subst hm
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    rw [Complex.norm_exp]
    have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans hw
    calc Real.exp w.re ≤ Real.exp 1 := Real.exp_le_exp.mpr hre
      _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have h2 := Complex.exp_bound hw hpos
    have hfact : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
    have hnum : (m.succ : ℝ) ≤ 2 * (m : ℝ) := by rw [Nat.cast_succ]; linarith
    have hden : (m : ℝ) ≤ (m.factorial : ℝ) * (m : ℝ) := by nlinarith
    have hfrac : (m.succ : ℝ) * ((m.factorial : ℝ) * (m : ℝ))⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    have hpow : 0 ≤ ‖w‖ ^ m := by positivity
    nlinarith
private lemma norm_neg_zT_le {T : ℝ} (hT : 10 ≤ T) : ‖-zT T‖ ≤ 2 * T ^ (-(2 : ℝ)) := by
  have hTpos : 0 < T := by linarith
  rw [norm_neg]
  unfold zT
  have h1 : ‖((T ^ 3 : ℝ)⁻¹ : ℂ)‖ = (T ^ 3)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖Complex.I * ((T ^ 2 : ℝ)⁻¹ : ℂ)‖ = (T ^ 2)⁻¹ := by
    rw [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 : (T ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  calc ‖((T ^ 3 : ℝ)⁻¹ : ℂ) + Complex.I * ((T ^ 2 : ℝ)⁻¹ : ℂ)‖
      ≤ ‖((T ^ 3 : ℝ)⁻¹ : ℂ)‖ + ‖Complex.I * ((T ^ 2 : ℝ)⁻¹ : ℂ)‖ := norm_add_le _ _
    _ = (T ^ 3)⁻¹ + (T ^ 2)⁻¹ := by rw [h1, h2]
    _ ≤ (T ^ 2)⁻¹ + (T ^ 2)⁻¹ := by linarith
    _ = 2 * T ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hTpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
private lemma hasLaurentExp_exp_neg_zT :
    ∃ a : ℤ → ℂ, HasLaurentExp (fun T => Complex.exp (-zT T)) 0 a := by
  let coeff_s : ℕ → ℤ → ℂ := fun s n =>
    if 0 ≤ n then
      ∑ j ∈ Finset.range (s + 1),
        if (6 * s + 3 * j : ℤ) = n then
          ((s.choose j : ℕ) : ℂ) * (-Complex.I) ^ (s - j) * (-1 : ℂ) ^ j / (s.factorial : ℂ)
        else 0
    else 0
  let a : ℤ → ℂ := fun n =>
    if 0 ≤ n then ∑ s ∈ Finset.range (Int.toNat n + 1), coeff_s s n else 0
  refine ⟨a, fun n hn => by simp [a, not_le.mpr hn], fun N => ?_⟩
  let m : ℕ := N + 1
  have hexpand : ∀ (s : ℕ) (T : ℝ), 0 < T →
      (-zT T) ^ s / (s.factorial : ℂ) =
      ∑ n ∈ Finset.Icc (0 : ℤ) ((9 * s : ℕ) : ℤ),
        coeff_s s n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) := by
    intro s T hTpos
    have hz : -zT T = (-1 : ℂ) * ((T ^ 3 : ℝ)⁻¹ : ℂ) + (-Complex.I) * ((T ^ 2 : ℝ)⁻¹ : ℂ) := by
      unfold zT; ring
    have hterm2 : ∀ j ∈ Finset.range (s + 1),
        ((-1 : ℂ) * ((T ^ 3 : ℝ)⁻¹ : ℂ)) ^ j *
          ((-Complex.I) * ((T ^ 2 : ℝ)⁻¹ : ℂ)) ^ (s - j) * ((s.choose j : ℕ) : ℂ) / (s.factorial : ℂ) =
        (((s.choose j : ℕ) : ℂ) * (-Complex.I) ^ (s - j) * (-1 : ℂ) ^ j / (s.factorial : ℂ)) *
          (((T : ℝ) ^ (-((6 * s + 3 * j : ℤ) : ℝ) / 3) : ℝ) : ℂ) := by
      intro j hj
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow, mul_pow]
      have hpowT : (((T ^ 3 : ℝ)⁻¹ : ℂ) ^ j) * (((T ^ 2 : ℝ)⁻¹ : ℂ) ^ (s - j)) =
          (((T : ℝ) ^ (-((6 * s + 3 * j : ℤ) : ℝ) / 3) : ℝ) : ℂ) := by
        have hreal : (T ^ 3)⁻¹ ^ j * (T ^ 2)⁻¹ ^ (s - j) = T ^ (-((6 * s + 3 * j : ℤ) : ℝ) / 3) := by
          rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← mul_inv, ← pow_add]
          have hexp : (-((6 * s + 3 * j : ℤ) : ℝ) / 3) = -((3 * j + 2 * (s - j) : ℕ) : ℝ) := by
            push_cast
            have hsub : ((s - j : ℕ) : ℝ) = (s : ℝ) - (j : ℝ) := Nat.cast_sub hjs
            rw [hsub]; ring
          rw [hexp, Real.rpow_neg hTpos.le, Real.rpow_natCast]
        exact_mod_cast hreal
      calc (-1 : ℂ) ^ j * ((T ^ 3 : ℝ)⁻¹ : ℂ) ^ j *
            ((-Complex.I) ^ (s - j) * ((T ^ 2 : ℝ)⁻¹ : ℂ) ^ (s - j)) * ((s.choose j : ℕ) : ℂ) / (s.factorial : ℂ)
          = (((s.choose j : ℕ) : ℂ) * (-Complex.I) ^ (s - j) * (-1 : ℂ) ^ j / (s.factorial : ℂ)) *
            (((T ^ 3 : ℝ)⁻¹ : ℂ) ^ j * ((T ^ 2 : ℝ)⁻¹ : ℂ) ^ (s - j)) := by ring
        _ = _ := by rw [hpowT]
    have hsum1 : (-zT T) ^ s / (s.factorial : ℂ) =
        ∑ j ∈ Finset.range (s + 1),
          (((s.choose j : ℕ) : ℂ) * (-Complex.I) ^ (s - j) * (-1 : ℂ) ^ j / (s.factorial : ℂ)) *
            (((T : ℝ) ^ (-((6 * s + 3 * j : ℤ) : ℝ) / 3) : ℝ) : ℂ) := by
      rw [hz, add_pow, Finset.sum_div]
      exact Finset.sum_congr rfl hterm2
    rw [hsum1]
    symm
    dsimp only [coeff_s]
    have hpos : ∀ n ∈ Finset.Icc (0 : ℤ) ((9 * s : ℕ) : ℤ), 0 ≤ n := fun n hn => (Finset.mem_Icc.mp hn).1
    calc ∑ n ∈ Finset.Icc (0 : ℤ) ((9 * s : ℕ) : ℤ),
          (if 0 ≤ n then ∑ j ∈ Finset.range (s + 1),
            if (6 * s + 3 * j : ℤ) = n then
              ((s.choose j : ℕ) : ℂ) * (-Complex.I) ^ (s - j) * (-1 : ℂ) ^ j / (s.factorial : ℂ)
            else 0 else 0) * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)
        = ∑ n ∈ Finset.Icc (0 : ℤ) ((9 * s : ℕ) : ℤ),
          ∑ j ∈ Finset.range (s + 1),
            (if (6 * s + 3 * j : ℤ) = n then
              ((s.choose j : ℕ) : ℂ) * (-Complex.I) ^ (s - j) * (-1 : ℂ) ^ j / (s.factorial : ℂ)
            else 0) * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun n hn => by rw [if_pos (hpos n hn), Finset.sum_mul]
      _ = ∑ j ∈ Finset.range (s + 1),
          ∑ n ∈ Finset.Icc (0 : ℤ) ((9 * s : ℕ) : ℤ),
            (if (6 * s + 3 * j : ℤ) = n then
              ((s.choose j : ℕ) : ℂ) * (-Complex.I) ^ (s - j) * (-1 : ℂ) ^ j / (s.factorial : ℂ)
            else 0) * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Finset.sum_eq_single ((6 * s + 3 * j : ℤ))]
          · simp
          · intro n _ hne; simp [Ne.symm hne]
          · intro hnot; exfalso; apply hnot
            rw [Finset.mem_Icc]; omega
  let tailC : ℝ := ∑ s ∈ Finset.range m, ∑ n ∈ Finset.Icc ((N : ℤ) + 1) ((9 * s : ℕ) : ℤ), ‖coeff_s s n‖
  refine ⟨4 * (2 : ℝ) ^ m + tailC + 1, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hw_le : ‖-zT T‖ ≤ 1 := by
    have h1 := norm_neg_zT_le hT
    have h2 : T ^ (-(2 : ℝ)) ≤ 1 / 100 := by
      rw [Real.rpow_neg hTpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]
      exact inv_anti₀ (by norm_num) (by nlinarith)
    linarith
  have hexp_rem : ‖Complex.exp (-zT T) - ∑ s ∈ Finset.range m, (-zT T) ^ s / (s.factorial : ℂ)‖ ≤
      4 * (2 : ℝ) ^ m * T ^ (-((N : ℝ) + 1) / 3) := by
    have h1 := norm_exp_sub_sum_le_simple (-zT T) hw_le m
    have h2 : ‖-zT T‖ ^ m ≤ (2 * T ^ (-(2 : ℝ))) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_neg_zT_le hT) m
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-(2 : ℝ))), ← Real.rpow_mul hTpos.le] at h2
    have h3 : T ^ (-(2 : ℝ) * (m : ℝ)) ≤ T ^ (-((N : ℝ) + 1) / 3) := by
      apply rpow_neg_div_three_mono hT1
      dsimp only [m]; push_cast; linarith
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hcoeff_zero : ∀ (s : ℕ) (n : ℤ), n < (6 * s : ℤ) → coeff_s s n = 0 := by
    intro s n hlt
    dsimp only [coeff_s]
    split_ifs with h0
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with heq
      · omega
      · rfl
    · rfl
  have hcoeff_zero_hi : ∀ s (n : ℤ), ((9 * s : ℕ) : ℤ) < n → coeff_s s n = 0 := by
    intro s n hgt
    dsimp only [coeff_s]
    split_ifs with h0
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      split_ifs with heq
      · omega
      · rfl
    · rfl
  have hsum_match : ∑ s ∈ Finset.range m, (-zT T) ^ s / (s.factorial : ℂ) -
      ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      ∑ s ∈ Finset.range m, ∑ n ∈ Finset.Icc ((N : ℤ) + 1) ((9 * s : ℕ) : ℤ),
        coeff_s s n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) := by
    have h1 : ∑ s ∈ Finset.range m, (-zT T) ^ s / (s.factorial : ℂ) =
        ∑ s ∈ Finset.range m,
          (∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), coeff_s s n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) +
           ∑ n ∈ Finset.Icc ((N : ℤ) + 1) ((9 * s : ℕ) : ℤ),
             coeff_s s n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hexpand s T hTpos]
      by_cases h9s : ((9 * s : ℕ) : ℤ) ≤ (N : ℤ)
      · have hempty : Finset.Icc ((N : ℤ) + 1) ((9 * s : ℕ) : ℤ) = ∅ := by
          rw [Finset.Icc_eq_empty_iff]; omega
        rw [hempty, Finset.sum_empty, add_zero]
        refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl h9s) ?_
        intro n hn hnot
        simp only [Finset.mem_Icc, not_and_or, not_le] at hn hnot
        have : ((9 * s : ℕ) : ℤ) < n := by omega
        simp [hcoeff_zero_hi s n this]
      · have h9s' : (N : ℤ) < ((9 * s : ℕ) : ℤ) := lt_of_not_ge h9s
        have hdisj : Disjoint (Finset.Icc (0 : ℤ) (N : ℤ))
            (Finset.Icc ((N : ℤ) + 1) ((9 * s : ℕ) : ℤ)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Icc] at hx1 hx2; omega
        rw [← Finset.sum_union hdisj]
        congr 1
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_comm]
    have h2 : ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        ∑ s ∈ Finset.range m, coeff_s s n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hn0 : 0 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ (N : ℤ) := (Finset.mem_Icc.mp hn).2
      dsimp only [a]
      rw [if_pos hn0]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : Int.toNat n + 1 ≤ m)) ?_
      intro s _ hsnot
      simp only [Finset.mem_range, not_lt] at hsnot
      exact hcoeff_zero s n (by omega)
    rw [h2, add_sub_cancel_left]
  have htail_le : ‖∑ s ∈ Finset.range m, ∑ n ∈ Finset.Icc ((N : ℤ) + 1) ((9 * s : ℕ) : ℤ),
        coeff_s s n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ ≤
      tailC * T ^ (-((N : ℝ) + 1) / 3) := by
    calc ‖∑ s ∈ Finset.range m, _‖
        ≤ ∑ s ∈ Finset.range m, ‖∑ n ∈ Finset.Icc ((N : ℤ) + 1) ((9 * s : ℕ) : ℤ),
            coeff_s s n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range m, ∑ n ∈ Finset.Icc ((N : ℤ) + 1) ((9 * s : ℕ) : ℤ),
            ‖coeff_s s n‖ * T ^ (-((N : ℝ) + 1) / 3) := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc ‖∑ n ∈ _, _‖ ≤ ∑ n ∈ _, ‖coeff_s s n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ :=
                norm_sum_le _ _
            _ ≤ _ := by
                refine Finset.sum_le_sum fun n hn => ?_
                rw [norm_mul, norm_rpow_cast hTpos]
                gcongr
                have hn1 : (N : ℤ) + 1 ≤ n := (Finset.mem_Icc.mp hn).1
                exact_mod_cast hn1
      _ = tailC * T ^ (-((N : ℝ) + 1) / 3) := by
          dsimp only [tailC]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]
  have htri : Complex.exp (-zT T) - ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
      (Complex.exp (-zT T) - ∑ s ∈ Finset.range m, (-zT T) ^ s / (s.factorial : ℂ)) +
      (∑ s ∈ Finset.range m, (-zT T) ^ s / (s.factorial : ℂ) -
        ∑ n ∈ Finset.Icc (0 : ℤ) (N : ℤ), a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)) := by ring
  rw [htri, hsum_match]
  have hpow_pos : 0 < T ^ (-((N : ℝ) + 1) / 3) := Real.rpow_pos_of_pos hTpos _
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ 4 * (2 : ℝ) ^ m * T ^ (-((N : ℝ) + 1) / 3) + tailC * T ^ (-((N : ℝ) + 1) / 3) :=
        add_le_add hexp_rem htail_le
    _ ≤ (4 * (2 : ℝ) ^ m + tailC + 1) * T ^ (-((N : ℝ) + 1) / 3) := by nlinarith
private lemma poly_exp_neg_zT_has_nonzero_laurent (P : Polynomial ℂ) (hP : P ≠ 0)
    {K : ℤ} {a : ℤ → ℂ} (hL : HasLaurentExp (fun T => P.eval (Complex.exp (-zT T))) K a) :
    ∃ n₀ : ℤ, a n₀ ≠ 0 := by
  let k : ℕ := P.rootMultiplicity 1
  obtain ⟨U, hPU, hU1⟩ : ∃ U : Polynomial ℂ, P = (Polynomial.X - Polynomial.C 1) ^ k * U ∧ U.eval 1 ≠ 0 := by
    have hdvd : (Polynomial.X - Polynomial.C 1) ^ k ∣ P := Polynomial.pow_rootMultiplicity_dvd P 1
    obtain ⟨U, hU⟩ := hdvd
    refine ⟨U, hU, ?_⟩
    intro h0
    have hd1 : Polynomial.X - Polynomial.C 1 ∣ U := Polynomial.dvd_iff_isRoot.mpr h0
    obtain ⟨V, hV⟩ := hd1
    have hdvd2 : (Polynomial.X - Polynomial.C 1) ^ (k + 1) ∣ P := by
      refine ⟨V, ?_⟩
      rw [hU, hV, pow_succ]
      ring
    have hle := (Polynomial.le_rootMultiplicity_iff hP).mpr hdvd2
    omega
  have hlim_exp : Tendsto (fun T : ℝ => Complex.exp (-zT T)) atTop (nhds 1) := by
    have hz0 : Tendsto (fun T : ℝ => -zT T) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 10 (Real.sqrt (2 / ε) + 1), fun T hT => ?_⟩
      have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
      have hTgt : Real.sqrt (2 / ε) < T := by
        have := le_trans (le_max_right _ _) hT; linarith
      rw [dist_zero_right]
      calc ‖-zT T‖ ≤ 2 * T ^ (-(2 : ℝ)) := norm_neg_zT_le hT10
        _ = 2 / T ^ 2 := by
            rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, div_eq_mul_inv]
        _ < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have hsq : 2 / ε < T ^ 2 := by
              have h1 := Real.sq_sqrt (show 0 ≤ 2 / ε by positivity)
              nlinarith [Real.sqrt_nonneg (2 / ε)]
            have := (div_lt_iff₀ hε).mp hsq
            linarith
    have hcomp := (Complex.continuous_exp.tendsto 0).comp hz0
    simpa [Function.comp_def, Complex.exp_zero] using hcomp
  have hlim_U : Tendsto (fun T : ℝ => U.eval (Complex.exp (-zT T))) atTop (nhds (U.eval 1)) :=
    (U.continuous.tendsto 1).comp hlim_exp
  have hlim_ratio : Tendsto (fun T : ℝ => (Complex.exp (-zT T) - 1) * ((T ^ 2 : ℝ) : ℂ))
      atTop (nhds (-Complex.I)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 10 (20 / ε + 1), fun T hT => ?_⟩
    have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
    have hTpos : 0 < T := by linarith
    have hw_le : ‖-zT T‖ ≤ 1 := by
      have := norm_neg_zT_le hT10
      have h2 : T ^ (-(2 : ℝ)) ≤ 1 / 100 := by
        rw [Real.rpow_neg hTpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
        exact inv_anti₀ (by norm_num) (by nlinarith)
      linarith
    have hrem := norm_exp_sub_sum_le_simple (-zT T) hw_le 2
    have hsum2 : ∑ j ∈ Finset.range 2, (-zT T) ^ j / (j.factorial : ℂ) = 1 + (-zT T) := by
      simp [Finset.sum_range_succ]
    rw [hsum2] at hrem
    have hdiff : (Complex.exp (-zT T) - 1) * ((T ^ 2 : ℝ) : ℂ) - (-Complex.I) =
        (Complex.exp (-zT T) - (1 + -zT T)) * ((T ^ 2 : ℝ) : ℂ) - ((T⁻¹ : ℝ) : ℂ) := by
      have hzt : (-zT T) * ((T ^ 2 : ℝ) : ℂ) = -Complex.I - ((T⁻¹ : ℝ) : ℂ) := by
        unfold zT
        have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
        push_cast
        field_simp [hTne]
        ring
      calc (Complex.exp (-zT T) - 1) * ((T ^ 2 : ℝ) : ℂ) - (-Complex.I)
          = (Complex.exp (-zT T) - (1 + -zT T)) * ((T ^ 2 : ℝ) : ℂ) +
              (-zT T) * ((T ^ 2 : ℝ) : ℂ) + Complex.I := by ring
        _ = (Complex.exp (-zT T) - (1 + -zT T)) * ((T ^ 2 : ℝ) : ℂ) - ((T⁻¹ : ℝ) : ℂ) := by
            rw [hzt]; ring
    rw [dist_eq_norm, hdiff]
    have h1 : ‖(Complex.exp (-zT T) - (1 + -zT T)) * ((T ^ 2 : ℝ) : ℂ)‖ ≤ 16 / T ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 := norm_neg_zT_le hT10
      have h3 : ‖-zT T‖ ^ 2 ≤ (2 * T ^ (-(2 : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : (2 * T ^ (-(2 : ℝ))) ^ 2 = 4 / T ^ 4 := by
        rw [mul_pow, Real.rpow_neg hTpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_pow, ← pow_mul, div_eq_mul_inv]
        norm_num
      rw [h4] at h3
      have : 4 * ‖-zT T‖ ^ 2 * T ^ 2 ≤ 16 / T ^ 2 := by
        have hT2ne : T ^ 2 ≠ 0 := by positivity
        calc 4 * ‖-zT T‖ ^ 2 * T ^ 2 ≤ 4 * (4 / T ^ 4) * T ^ 2 := by gcongr
          _ = 16 / T ^ 2 := by field_simp [hT2ne]; ring
      nlinarith
    have h2 : ‖((T⁻¹ : ℝ) : ℂ)‖ = 1 / T := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    have hTge : 20 / ε < T := by
      have := le_trans (le_max_right _ _) hT; linarith
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 16 / T ^ 2 + 1 / T := by linarith
      _ ≤ 16 / T + 1 / T := by
          have h16 : 16 / T ^ 2 ≤ 16 / T :=
            div_le_div_of_nonneg_left (by norm_num) hTpos (by nlinarith)
          linarith
      _ = 17 / T := by ring
      _ < ε := by
          rw [div_lt_iff₀ hTpos]
          have := (div_lt_iff₀ hε).mp hTge
          linarith
  have hlim_P : Tendsto (fun T : ℝ => P.eval (Complex.exp (-zT T)) * (((T ^ 2 : ℝ) : ℂ) ^ k))
      atTop (nhds ((-Complex.I) ^ k * U.eval 1)) := by
    have hrew : (fun T : ℝ => P.eval (Complex.exp (-zT T)) * (((T ^ 2 : ℝ) : ℂ) ^ k)) =
        (fun T : ℝ => ((Complex.exp (-zT T) - 1) * ((T ^ 2 : ℝ) : ℂ)) ^ k *
          U.eval (Complex.exp (-zT T))) := by
      ext T
      rw [hPU, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_pow]
      ring
    rw [hrew]
    exact (hlim_ratio.pow k).mul hlim_U
  by_contra hall
  push Not at hall
  obtain ⟨C, hC, hbd⟩ := hL.2 (6 * k)
  have hlim_zero : Tendsto (fun T : ℝ => P.eval (Complex.exp (-zT T)) * (((T ^ 2 : ℝ) : ℂ) ^ k))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 10 ((C / ε + 1) ^ 3), fun T hT => ?_⟩
    have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
    have hTpos : 0 < T := by linarith
    have h0 := hbd T hT10
    have hsum0 : ∑ n ∈ Finset.Icc K ((6 * k : ℕ) : ℤ),
        a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun n _ => by simp [hall n]
    rw [hsum0, sub_zero] at h0
    rw [dist_zero_right, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hpow_eq : T ^ (-(((6 * k : ℕ) : ℝ) + 1) / 3) * (T ^ 2) ^ k = T ^ (-(1 : ℝ) / 3) := by
      rw [← pow_mul, ← Real.rpow_natCast T (2 * k), ← Real.rpow_add hTpos]
      congr 1; push_cast; ring
    have hle : ‖P.eval (Complex.exp (-zT T))‖ * (T ^ 2) ^ k ≤ C * T ^ (-(1 : ℝ) / 3) := by
      calc ‖P.eval (Complex.exp (-zT T))‖ * (T ^ 2) ^ k
          ≤ (C * T ^ (-(((6 * k : ℕ) : ℝ) + 1) / 3)) * (T ^ 2) ^ k := by gcongr
        _ = C * (T ^ (-(((6 * k : ℕ) : ℝ) + 1) / 3) * (T ^ 2) ^ k) := by ring
        _ = C * T ^ (-(1 : ℝ) / 3) := by rw [hpow_eq]
    have hTgt : (C / ε + 1) ^ 3 ≤ T := le_trans (le_max_right _ _) hT
    have hTcube : C / ε < T ^ ((1 : ℝ) / 3) := by
      have hpos1 : 0 ≤ C / ε + 1 := by positivity
      have h1 : C / ε + 1 ≤ T ^ ((1 : ℝ) / 3) := by
        have := Real.rpow_le_rpow (by positivity) hTgt (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast (C / ε + 1) 3, ← Real.rpow_mul hpos1] at this
        have h31 : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by norm_num
        rwa [h31, Real.rpow_one] at this
      linarith
    have hlt : C * T ^ (-(1 : ℝ) / 3) < ε := by
      rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hTpos.le,
        ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hTpos _)]
      have := (div_lt_iff₀ hε).mp hTcube
      linarith
    exact hle.trans_lt hlt
  have heq : (-Complex.I) ^ k * U.eval 1 = 0 := tendsto_nhds_unique hlim_P hlim_zero
  have hne : (-Complex.I) ^ k * U.eval 1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr Complex.I_ne_zero)) hU1
  exact hne heq
private def w6 {r : ℕ} (β : Fin (r + 1) →₀ ℕ) (n : ℤ) : ℤ :=
  -2 * n + ∑ j : Fin (r + 1), (18 * (j.val : ℤ) + 3) * (β j : ℤ)
private lemma prod_add_pow_expand {r : ℕ} (R S : Fin (r + 1) → ℂ) (d : Fin (r + 1) → ℕ) :
    ∏ j : Fin (r + 1), (R j + S j) ^ (d j) =
      ∑ β ∈ Fintype.piFinset (fun j : Fin (r + 1) => Finset.range (d j + 1)),
        (∏ j : Fin (r + 1), ((d j).choose (β j) : ℂ) * (R j) ^ (d j - β j)) *
          (∏ j : Fin (r + 1), (S j) ^ (β j)) := by
  have h1 : ∀ j : Fin (r + 1), (R j + S j) ^ (d j) =
      ∑ k ∈ Finset.range (d j + 1), ((d j).choose k : ℂ) * (R j) ^ (d j - k) * (S j) ^ k := by
    intro j
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.prod_mul_distrib]
private lemma norm_pow_sub_pow_le {a b : ℂ} {B : ℝ} (hB : 1 ≤ B) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B)
    (d : ℕ) : ‖a ^ d - b ^ d‖ ≤ (d : ℝ) * B ^ d * ‖a - b‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hrew : a ^ (d + 1) - b ^ (d + 1) = (a - b) * a ^ d + b * (a ^ d - b ^ d) := by ring
    rw [hrew]
    have ha_pow : ‖a ^ d‖ ≤ B ^ d := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha d
    have hBd_le : B ^ d ≤ B ^ (d + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ B by linarith) d]
    calc ‖(a - b) * a ^ d + b * (a ^ d - b ^ d)‖
        ≤ ‖(a - b) * a ^ d‖ + ‖b * (a ^ d - b ^ d)‖ := norm_add_le _ _
      _ = ‖a - b‖ * ‖a ^ d‖ + ‖b‖ * ‖a ^ d - b ^ d‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖a - b‖ * B ^ d + B * ((d : ℝ) * B ^ d * ‖a - b‖) := by gcongr
      _ = (B ^ d + (d : ℝ) * B ^ (d + 1)) * ‖a - b‖ := by rw [pow_succ]; ring
      _ ≤ (B ^ (d + 1) + (d : ℝ) * B ^ (d + 1)) * ‖a - b‖ := by gcongr
      _ = ((d + 1 : ℕ) : ℝ) * B ^ (d + 1) * ‖a - b‖ := by push_cast; ring
private lemma prod_S_sub_G_bound {r : ℕ} (S G : ℕ → ℝ → ℂ)
    (hS : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖S j T - (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G j T‖ ≤
        C * T ^ ((3 * (j : ℝ) + 1 / 2 - 1 / 6 : ℝ)))
    (hG : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ‖G j T‖ ≤ C)
    (β : Fin (r + 1) →₀ ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖(∏ j : Fin (r + 1), (S j.val T) ^ (β j)) -
        (((T : ℝ) ^ (∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) : ℝ) : ℂ) *
          (∏ j : Fin (r + 1), (G j.val T) ^ (β j))‖ ≤
      C * T ^ ((∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) - 1 / 6) := by
  let s_norm : Fin (r + 1) → ℝ → ℂ := fun j T =>
    (((T : ℝ) ^ (-(3 * (j.val : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * S j.val T
  have hs_diff : ∀ j : Fin (r + 1), ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖s_norm j T - G j.val T‖ ≤ C * T ^ (-(1 : ℝ) / 6) := by
    intro j
    obtain ⟨C, hC, hbd⟩ := hS j.val
    refine ⟨C, hC, fun T hT => ?_⟩
    have hTpos : 0 < T := by linarith
    have hrew : s_norm j T - G j.val T =
        (((T : ℝ) ^ (-(3 * (j.val : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) *
          (S j.val T - (((T : ℝ) ^ ((3 * (j.val : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G j.val T) := by
      dsimp only [s_norm]
      rw [mul_sub, ← mul_assoc]
      have h1 : (((T : ℝ) ^ (-(3 * (j.val : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((T : ℝ) ^ ((3 * (j.val : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
        norm_cast
        rw [← Real.rpow_add hTpos, neg_add_cancel, Real.rpow_zero]
      rw [h1, one_mul]
    rw [hrew, norm_mul, norm_rpow_cast hTpos]
    calc T ^ (-(3 * (j.val : ℝ) + 1 / 2 : ℝ)) *
          ‖S j.val T - (((T : ℝ) ^ ((3 * (j.val : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G j.val T‖
        ≤ T ^ (-(3 * (j.val : ℝ) + 1 / 2 : ℝ)) * (C * T ^ ((3 * (j.val : ℝ) + 1 / 2 - 1 / 6 : ℝ))) := by
          gcongr; exact hbd T hT
      _ = C * (T ^ (-(3 * (j.val : ℝ) + 1 / 2 : ℝ)) * T ^ ((3 * (j.val : ℝ) + 1 / 2 - 1 / 6 : ℝ))) := by
          ring
      _ = C * T ^ (-(1 : ℝ) / 6) := by
          rw [← Real.rpow_add hTpos]; congr 2; ring
  have hs_bdd : ∀ j : Fin (r + 1), ∃ B : ℝ, 1 ≤ B ∧ ∀ T : ℝ, 10 ≤ T →
      ‖s_norm j T‖ ≤ B ∧ ‖G j.val T‖ ≤ B := by
    intro j
    obtain ⟨C, hC, hbd⟩ := hs_diff j
    obtain ⟨B, hB, hGbd⟩ := hG j.val
    refine ⟨C + B + 1, by linarith, fun T hT => ?_⟩
    have hT1 : 1 ≤ T := by linarith
    have hpow : T ^ (-(1 : ℝ) / 6) ≤ 1 := by
      calc T ^ (-(1 : ℝ) / 6) ≤ T ^ (0 : ℝ) := rpow_neg_div_three_mono hT1 (by norm_num)
        _ = 1 := Real.rpow_zero T
    refine ⟨?_, by linarith [hGbd T hT]⟩
    have htri : ‖s_norm j T‖ ≤ ‖s_norm j T - G j.val T‖ + ‖G j.val T‖ := by
      have := norm_add_le (s_norm j T - G j.val T) (G j.val T)
      simpa [sub_add_cancel] using this
    nlinarith [hbd T hT, hGbd T hT]
  choose B_fn hB_ge hB_bd using hs_bdd
  let B0 : ℝ := 1 + ∑ j : Fin (r + 1), B_fn j
  have hB0_ge : 1 ≤ B0 := by
    have : 0 ≤ ∑ j : Fin (r + 1), B_fn j := Finset.sum_nonneg fun j _ => by linarith [hB_ge j]
    linarith
  have hB0_bd : ∀ (j : Fin (r + 1)) (T : ℝ), 10 ≤ T → ‖s_norm j T‖ ≤ B0 ∧ ‖G j.val T‖ ≤ B0 := by
    intro j T hT
    have hle : B_fn j ≤ B0 := by
      have h1 : B_fn j ≤ ∑ i : Fin (r + 1), B_fn i :=
        Finset.single_le_sum (fun i _ => by linarith [hB_ge i]) (Finset.mem_univ j)
      linarith
    exact ⟨(hB_bd j T hT).1.trans hle, (hB_bd j T hT).2.trans hle⟩
  have hprod_norm : ∀ s : Finset (Fin (r + 1)), ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖(∏ j ∈ s, (s_norm j T) ^ (β j)) - (∏ j ∈ s, (G j.val T) ^ (β j))‖ ≤
        C * T ^ (-(1 : ℝ) / 6) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, one_pos, fun T hT => ?_⟩
      simp only [Finset.prod_empty, sub_self, norm_zero]
      have hTpos : 0 < T := by linarith
      positivity
    | @insert x s hx ih =>
      obtain ⟨Cs, hCs, hbds⟩ := ih
      obtain ⟨Cx, hCx, hbdx⟩ := hs_diff x
      let Bx_pow : ℝ := B0 ^ (β x)
      let Bs_pow : ℝ := ∏ j ∈ s, B0 ^ (β j)
      refine ⟨((β x : ℝ) * Bx_pow * Cx) * Bs_pow + Bx_pow * Cs + 1, by positivity, fun T hT => ?_⟩
      have hTpos : 0 < T := by linarith
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have hrew : (s_norm x T) ^ (β x) * (∏ j ∈ s, (s_norm j T) ^ (β j)) -
          (G x.val T) ^ (β x) * (∏ j ∈ s, (G j.val T) ^ (β j)) =
          ((s_norm x T) ^ (β x) - (G x.val T) ^ (β x)) * (∏ j ∈ s, (s_norm j T) ^ (β j)) +
          (G x.val T) ^ (β x) * ((∏ j ∈ s, (s_norm j T) ^ (β j)) - (∏ j ∈ s, (G j.val T) ^ (β j))) := by
        ring
      rw [hrew]
      have h1 : ‖(s_norm x T) ^ (β x) - (G x.val T) ^ (β x)‖ ≤
          (β x : ℝ) * Bx_pow * Cx * T ^ (-(1 : ℝ) / 6) := by
        have hp := norm_pow_sub_pow_le hB0_ge (hB0_bd x T hT).1 (hB0_bd x T hT).2 (β x)
        calc ‖(s_norm x T) ^ (β x) - (G x.val T) ^ (β x)‖
            ≤ (β x : ℝ) * B0 ^ (β x) * ‖s_norm x T - G x.val T‖ := hp
          _ ≤ (β x : ℝ) * Bx_pow * (Cx * T ^ (-(1 : ℝ) / 6)) := by gcongr; exact hbdx T hT
          _ = (β x : ℝ) * Bx_pow * Cx * T ^ (-(1 : ℝ) / 6) := by ring
      have h2 : ‖∏ j ∈ s, (s_norm j T) ^ (β j)‖ ≤ Bs_pow := by
        rw [norm_prod]
        refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB0_bd j T hT).1 (β j)
      have h3 : ‖(G x.val T) ^ (β x)‖ ≤ Bx_pow := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB0_bd x T hT).2 (β x)
      have hpow_pos : 0 < T ^ (-(1 : ℝ) / 6) := Real.rpow_pos_of_pos hTpos _
      calc ‖_ + _‖ ≤ ‖((s_norm x T) ^ (β x) - (G x.val T) ^ (β x)) * (∏ j ∈ s, (s_norm j T) ^ (β j))‖ +
            ‖(G x.val T) ^ (β x) * ((∏ j ∈ s, (s_norm j T) ^ (β j)) - (∏ j ∈ s, (G j.val T) ^ (β j)))‖ :=
            norm_add_le _ _
        _ = ‖(s_norm x T) ^ (β x) - (G x.val T) ^ (β x)‖ * ‖∏ j ∈ s, (s_norm j T) ^ (β j)‖ +
            ‖(G x.val T) ^ (β x)‖ * ‖(∏ j ∈ s, (s_norm j T) ^ (β j)) - (∏ j ∈ s, (G j.val T) ^ (β j))‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ ((β x : ℝ) * Bx_pow * Cx * T ^ (-(1 : ℝ) / 6)) * Bs_pow +
            Bx_pow * (Cs * T ^ (-(1 : ℝ) / 6)) := by
            gcongr; exact hbds T hT
        _ ≤ (((β x : ℝ) * Bx_pow * Cx) * Bs_pow + Bx_pow * Cs + 1) * T ^ (-(1 : ℝ) / 6) := by
            nlinarith
  obtain ⟨C, hC, hbd⟩ := hprod_norm Finset.univ
  refine ⟨C, hC, fun T hT => ?_⟩
  have hTpos : 0 < T := by linarith
  have hfactor : ∏ j : Fin (r + 1), (S j.val T) ^ (β j) =
      (((T : ℝ) ^ (∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) : ℝ) : ℂ) *
        (∏ j : Fin (r + 1), (s_norm j T) ^ (β j)) := by
    have heach : ∀ j : Fin (r + 1), (S j.val T) ^ (β j) =
        (((T : ℝ) ^ ((3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) : ℝ) : ℂ) * (s_norm j T) ^ (β j) := by
      intro j
      dsimp only [s_norm]
      rw [mul_pow, ← mul_assoc]
      have h1 : (((T : ℝ) ^ ((3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) : ℝ) : ℂ) *
          (((T : ℝ) ^ (-(3 * (j.val : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) ^ (β j) = 1 := by
        have hreal : T ^ ((3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) *
            (T ^ (-(3 * (j.val : ℝ) + 1 / 2 : ℝ))) ^ (β j) = 1 := by
          rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hTpos.le, ← Real.rpow_add hTpos]
          have : (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ) + -(3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ) = 0 := by ring
          rw [this, Real.rpow_zero]
        exact_mod_cast hreal
      rw [h1, one_mul]
    simp_rw [heach, Finset.prod_mul_distrib]
    congr 1
    norm_cast
    rw [Real.rpow_sum_of_pos hTpos]
  rw [hfactor, ← mul_sub, norm_mul, norm_rpow_cast hTpos]
  calc T ^ (∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) *
        ‖(∏ j : Fin (r + 1), (s_norm j T) ^ (β j)) - (∏ j : Fin (r + 1), (G j.val T) ^ (β j))‖
      ≤ T ^ (∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) * (C * T ^ (-(1 : ℝ) / 6)) := by
        gcongr; exact hbd T hT
    _ = C * (T ^ (∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) * T ^ (-(1 : ℝ) / 6)) := by
        ring
    _ = C * T ^ ((∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) - 1 / 6) := by
        rw [← Real.rpow_add hTpos]; congr 2; ring
private lemma prod_S_bound {r : ℕ} (S G : ℕ → ℝ → ℂ)
    (hS : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖S j T - (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G j T‖ ≤
        C * T ^ ((3 * (j : ℝ) + 1 / 2 - 1 / 6 : ℝ)))
    (hG : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ‖G j T‖ ≤ C)
    (β : Fin (r + 1) →₀ ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖∏ j : Fin (r + 1), (S j.val T) ^ (β j)‖ ≤
        C * T ^ (∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)) := by
  obtain ⟨Cd, hCd, hdiff⟩ := prod_S_sub_G_bound S G hS hG β
  choose Bg hBg hGbd using fun j : Fin (r + 1) => hG j.val
  let P_G : ℝ := ∏ j : Fin (r + 1), (Bg j) ^ (β j)
  have hP_G_nn : 0 ≤ P_G := Finset.prod_nonneg fun j _ => pow_nonneg (hBg j).le _
  refine ⟨Cd + P_G + 1, by linarith, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  let E : ℝ := ∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)
  have hGprod : ‖∏ j : Fin (r + 1), (G j.val T) ^ (β j)‖ ≤ P_G := by
    rw [norm_prod]
    refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGbd j T hT) (β j)
  have htri := norm_add_le
    ((∏ j : Fin (r + 1), (S j.val T) ^ (β j)) - (((T : ℝ) ^ E : ℝ) : ℂ) * (∏ j : Fin (r + 1), (G j.val T) ^ (β j)))
    ((((T : ℝ) ^ E : ℝ) : ℂ) * (∏ j : Fin (r + 1), (G j.val T) ^ (β j)))
  rw [sub_add_cancel] at htri
  have h1 : ‖(((T : ℝ) ^ E : ℝ) : ℂ) * (∏ j : Fin (r + 1), (G j.val T) ^ (β j))‖ ≤ P_G * T ^ E := by
    rw [norm_mul, norm_rpow_cast hTpos, mul_comm]
    gcongr
  have h2 : T ^ (E - 1 / 6) ≤ T ^ E := rpow_neg_div_three_mono hT1 (by linarith)
  have hE_pos : 0 < T ^ E := Real.rpow_pos_of_pos hTpos E
  nlinarith [hdiff T hT]
private lemma laurent_term_tendsto {r : ℕ} (S G : ℕ → ℝ → ℂ)
    (hS_asymp : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖S j T - (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G j T‖ ≤
        C * T ^ ((3 * (j : ℝ) + 1 / 2 - 1 / 6 : ℝ)))
    (hG_bdd : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ‖G j T‖ ≤ C)
    (β : Fin (r + 1) →₀ ℕ) (C_fn : ℝ → ℂ) (K : ℤ) (a : ℤ → ℂ)
    (hL : HasLaurentExp C_fn K a)
    (N_cut : ℕ) (W_max : ℤ)
    (hcut : w6 β ((N_cut : ℤ) + 1) ≤ W_max - 1)
    (hmax : ∀ n ∈ Finset.Icc K (N_cut : ℤ), a n ≠ 0 → w6 β n ≤ W_max) :
    Tendsto (fun T : ℝ =>
      (((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) *
        (C_fn T * ∏ j : Fin (r + 1), (S j.val T) ^ (β j)) -
      (∑ n ∈ Finset.Icc K (N_cut : ℤ), if w6 β n = W_max then a n else 0) *
        ∏ j : Fin (r + 1), (G j.val T) ^ (β j))
      atTop (nhds 0) := by
  obtain ⟨Crem, hCrem, hrem⟩ := hL.2 N_cut
  obtain ⟨CS, hCS, hSbd⟩ := prod_S_bound S G hS_asymp hG_bdd β
  obtain ⟨Cd, hCd, hSdiff⟩ := prod_S_sub_G_bound S G hS_asymp hG_bdd β
  let c_β : ℂ := ∑ n ∈ Finset.Icc K (N_cut : ℤ), if w6 β n = W_max then a n else 0
  let E_β : ℝ := ∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ)
  have hE_eq : ∀ n : ℤ, -(n : ℝ) / 3 + E_β - (W_max : ℝ) / 6 = ((w6 β n - W_max : ℤ) : ℝ) / 6 := by
    intro n
    dsimp only [E_β, w6]
    push_cast
    have h6 : ∑ x : Fin (r + 1), (18 * (x.val : ℝ) + 3) * (β x : ℝ) =
        6 * ∑ j : Fin (r + 1), (3 * (j.val : ℝ) + 1 / 2) * (β j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  let C_low : ℝ := ∑ n ∈ Finset.Icc K (N_cut : ℤ), ‖a n‖
  let C_tot : ℝ := Crem * CS + C_low * CS + C_low * Cd + 1
  have hbd_all : ∀ T : ℝ, 10 ≤ T →
      ‖(((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) *
          (C_fn T * ∏ j : Fin (r + 1), (S j.val T) ^ (β j)) -
        c_β * ∏ j : Fin (r + 1), (G j.val T) ^ (β j)‖ ≤
      C_tot * T ^ (-(1 : ℝ) / 6) := by
    intro T hT
    have hTpos : 0 < T := by linarith
    have hT1 : 1 ≤ T := by linarith
    let P_β : ℂ := ∑ n ∈ Finset.Icc K (N_cut : ℤ),
      a n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)
    let S_prod : ℂ := ∏ j : Fin (r + 1), (S j.val T) ^ (β j)
    let G_prod : ℂ := ∏ j : Fin (r + 1), (G j.val T) ^ (β j)
    have hrpow_mul : ∀ n : ℤ,
        (((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
        (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) := by
      intro n
      have hreal : T ^ (-(W_max : ℝ) / 6) * T ^ (-(n : ℝ) / 3) =
          T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) := (Real.rpow_add hTpos _ _).symm
      exact_mod_cast hreal
    have hsplit : (((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) * (C_fn T * S_prod) -
          c_β * G_prod =
        (((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) * ((C_fn T - P_β) * S_prod) +
        (∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n ≠ W_max),
          a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) * S_prod) +
        (∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n = W_max),
          a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) *
            (S_prod - (((T : ℝ) ^ E_β : ℝ) : ℂ) * G_prod)) := by
      have hP : (((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) * (P_β * S_prod) =
          (∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n ≠ W_max),
            a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) * S_prod) +
          (∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n = W_max),
            a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) * S_prod) := by
        dsimp only [P_β]
        rw [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc K (N_cut : ℤ))
          (fun n => w6 β n ≠ W_max)]
        congr 1
        · refine Finset.sum_congr rfl fun n _ => ?_
          rw [← hrpow_mul n]; ring
        · refine Finset.sum_congr (by ext n; simp) fun n _ => ?_
          rw [← hrpow_mul n]; ring
      have hGterm : c_β * G_prod =
          ∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n = W_max),
            a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) *
              ((((T : ℝ) ^ E_β : ℝ) : ℂ) * G_prod) := by
        dsimp only [c_β]
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hw : w6 β n = W_max := (Finset.mem_filter.mp hn).2
        have hexp0 : -(W_max : ℝ) / 6 + -(n : ℝ) / 3 + E_β = 0 := by
          have h1 := hE_eq n
          rw [hw, sub_self, Int.cast_zero, zero_div] at h1
          linarith
        have hT1eq : (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) *
            (((T : ℝ) ^ E_β : ℝ) : ℂ) = 1 := by
          have hreal : T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) * T ^ E_β = 1 := by
            rw [← Real.rpow_add hTpos, hexp0, Real.rpow_zero]
          exact_mod_cast hreal
        calc a n * G_prod = a n * 1 * G_prod := by ring
          _ = a n * ((((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) *
                (((T : ℝ) ^ E_β : ℝ) : ℂ)) * G_prod := by rw [hT1eq]
          _ = _ := by ring
      have hdiff_sum : (∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n = W_max),
            a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) * S_prod) -
          c_β * G_prod =
          ∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n = W_max),
            a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) *
              (S_prod - (((T : ℝ) ^ E_β : ℝ) : ℂ) * G_prod) := by
        rw [hGterm, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      calc (((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) * (C_fn T * S_prod) - c_β * G_prod
          = (((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) * ((C_fn T - P_β) * S_prod) +
            ((((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) * (P_β * S_prod) - c_β * G_prod) := by ring
        _ = _ := by rw [hP, add_sub_assoc, hdiff_sum]; ring
    have hpiece1 : ‖(((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) * ((C_fn T - P_β) * S_prod)‖ ≤
        Crem * CS * T ^ (-(1 : ℝ) / 6) := by
      rw [norm_mul, norm_mul, norm_rpow_cast hTpos]
      have h1 := hrem T hT
      have h2 := hSbd T hT
      have h3 : T ^ (-(W_max : ℝ) / 6) * (Crem * T ^ (-((N_cut : ℝ) + 1) / 3) * (CS * T ^ E_β)) =
          Crem * CS * T ^ (-(W_max : ℝ) / 6 + -((N_cut : ℝ) + 1) / 3 + E_β) := by
        rw [Real.rpow_add hTpos, Real.rpow_add hTpos]; ring
      have hexp_le : -(W_max : ℝ) / 6 + -((N_cut : ℝ) + 1) / 3 + E_β ≤ -(1 : ℝ) / 6 := by
        have hE := hE_eq ((N_cut : ℤ) + 1)
        have hw_le : w6 β ((N_cut : ℤ) + 1) - W_max ≤ -1 := by omega
        have hw_r : ((w6 β ((N_cut : ℤ) + 1) - W_max : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hw_le
        have hcast : (((N_cut : ℤ) + 1 : ℤ) : ℝ) = (N_cut : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hE
        linarith
      calc T ^ (-(W_max : ℝ) / 6) * (‖C_fn T - P_β‖ * ‖S_prod‖)
          ≤ T ^ (-(W_max : ℝ) / 6) * ((Crem * T ^ (-((N_cut : ℝ) + 1) / 3)) * (CS * T ^ E_β)) := by
            gcongr
        _ = Crem * CS * T ^ (-(W_max : ℝ) / 6 + -((N_cut : ℝ) + 1) / 3 + E_β) := h3
        _ ≤ Crem * CS * T ^ (-(1 : ℝ) / 6) := by
            gcongr
    have hpiece2 : ‖∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n ≠ W_max),
          a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) * S_prod‖ ≤
        C_low * CS * T ^ (-(1 : ℝ) / 6) := by
      calc ‖∑ n ∈ _, _‖
          ≤ ∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n ≠ W_max),
              ‖a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) * S_prod‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n ≠ W_max),
              ‖a n‖ * CS * T ^ (-(1 : ℝ) / 6) := by
            refine Finset.sum_le_sum fun n hn => ?_
            by_cases ha0 : a n = 0
            · simp only [ha0, zero_mul, norm_zero]; positivity
            · have hn_icc : n ∈ Finset.Icc K (N_cut : ℤ) := (Finset.mem_filter.mp hn).1
              have hne_w : w6 β n ≠ W_max := (Finset.mem_filter.mp hn).2
              have hle_w : w6 β n ≤ W_max := hmax n hn_icc ha0
              have hlt_w : w6 β n - W_max ≤ -1 := by omega
              have hexp_le : -(W_max : ℝ) / 6 + -(n : ℝ) / 3 + E_β ≤ -(1 : ℝ) / 6 := by
                have h1 := hE_eq n
                have h2 : ((w6 β n - W_max : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hlt_w
                linarith
              rw [norm_mul, norm_mul, norm_rpow_cast hTpos]
              calc ‖a n‖ * T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) * ‖S_prod‖
                  ≤ ‖a n‖ * T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) * (CS * T ^ E_β) := by
                    gcongr; exact hSbd T hT
                _ = ‖a n‖ * CS * (T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) * T ^ E_β) := by ring
                _ = ‖a n‖ * CS * T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3 + E_β) := by
                    rw [← Real.rpow_add hTpos]
                _ ≤ ‖a n‖ * CS * T ^ (-(1 : ℝ) / 6) := by gcongr
        _ ≤ ∑ n ∈ Finset.Icc K (N_cut : ℤ), ‖a n‖ * CS * T ^ (-(1 : ℝ) / 6) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = C_low * CS * T ^ (-(1 : ℝ) / 6) := by
            dsimp only [C_low]; rw [Finset.sum_mul, Finset.sum_mul]
    have hpiece3 : ‖∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n = W_max),
          a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) *
            (S_prod - (((T : ℝ) ^ E_β : ℝ) : ℂ) * G_prod)‖ ≤
        C_low * Cd * T ^ (-(1 : ℝ) / 6) := by
      calc ‖∑ n ∈ _, _‖
          ≤ ∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n = W_max),
              ‖a n * (((T : ℝ) ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) : ℝ) : ℂ) *
                (S_prod - (((T : ℝ) ^ E_β : ℝ) : ℂ) * G_prod)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ (Finset.Icc K (N_cut : ℤ)).filter (fun n => w6 β n = W_max),
              ‖a n‖ * Cd * T ^ (-(1 : ℝ) / 6) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hw : w6 β n = W_max := (Finset.mem_filter.mp hn).2
            have hexp : -(W_max : ℝ) / 6 + -(n : ℝ) / 3 + (E_β - 1 / 6) = -(1 : ℝ) / 6 := by
              have h1 := hE_eq n
              rw [hw, sub_self, Int.cast_zero, zero_div] at h1
              linarith
            rw [norm_mul, norm_mul, norm_rpow_cast hTpos]
            calc ‖a n‖ * T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) *
                  ‖S_prod - (((T : ℝ) ^ E_β : ℝ) : ℂ) * G_prod‖
                ≤ ‖a n‖ * T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) * (Cd * T ^ (E_β - 1 / 6)) := by
                  gcongr; exact hSdiff T hT
              _ = ‖a n‖ * Cd * (T ^ (-(W_max : ℝ) / 6 + -(n : ℝ) / 3) * T ^ (E_β - 1 / 6)) := by
                  ring
              _ = ‖a n‖ * Cd * T ^ (-(1 : ℝ) / 6) := by
                  rw [← Real.rpow_add hTpos, hexp]
        _ ≤ ∑ n ∈ Finset.Icc K (N_cut : ℤ), ‖a n‖ * Cd * T ^ (-(1 : ℝ) / 6) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = C_low * Cd * T ^ (-(1 : ℝ) / 6) := by
            dsimp only [C_low]; rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsplit]
    have hpow_pos : 0 < T ^ (-(1 : ℝ) / 6) := Real.rpow_pos_of_pos hTpos _
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ ‖_‖ + ‖_‖ + ‖_‖ := by gcongr; exact norm_add_le _ _
      _ ≤ Crem * CS * T ^ (-(1 : ℝ) / 6) + C_low * CS * T ^ (-(1 : ℝ) / 6) +
          C_low * Cd * T ^ (-(1 : ℝ) / 6) := by linarith
      _ ≤ C_tot * T ^ (-(1 : ℝ) / 6) := by dsimp only [C_tot]; nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 10 ((C_tot / ε + 1) ^ 6), fun T hT => ?_⟩
  have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
  have hTpos : 0 < T := by linarith
  rw [dist_zero_right]
  have hTgt : (C_tot / ε + 1) ^ 6 ≤ T := le_trans (le_max_right _ _) hT
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  have hT6 : C_tot / ε < T ^ ((1 : ℝ) / 6) := by
    have h1 : C_tot / ε + 1 ≤ T ^ ((1 : ℝ) / 6) := by
      have := Real.rpow_le_rpow (by positivity) hTgt (show (0 : ℝ) ≤ 1 / 6 by norm_num)
      rw [← Real.rpow_natCast (C_tot / ε + 1) 6, ← Real.rpow_mul (by positivity)] at this
      have h61 : ((6 : ℕ) : ℝ) * (1 / 6) = 1 := by norm_num
      rwa [h61, Real.rpow_one] at this
    linarith
  have hlt : C_tot * T ^ (-(1 : ℝ) / 6) < ε := by
    rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg hTpos.le,
      ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hTpos _)]
    have := (div_lt_iff₀ hε).mp hT6
    linarith
  exact (hbd_all T hT10).trans_lt hlt
private lemma laurent_extract_from_expansion {r : ℕ}
    (S G : ℕ → ℝ → ℂ)
    (hS_asymp : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖S j T - (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G j T‖ ≤
        C * T ^ ((3 * (j : ℝ) + 1 / 2 - 1 / 6 : ℝ)))
    (hG_bdd : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ‖G j T‖ ≤ C)
    (B_all : Finset (Fin (r + 1) →₀ ℕ)) (h0_mem : (0 : Fin (r + 1) →₀ ℕ) ∈ B_all)
    (C_beta : (Fin (r + 1) →₀ ℕ) → ℝ → ℂ)
    (K_b : (Fin (r + 1) →₀ ℕ) → ℤ) (a_b : (Fin (r + 1) →₀ ℕ) → ℤ → ℂ)
    (hL_b : ∀ β : Fin (r + 1) →₀ ℕ, HasLaurentExp (C_beta β) (K_b β) (a_b β))
    (hsum_zero : ∀ T : ℝ, 10 ≤ T →
      ∑ β ∈ B_all, C_beta β T * ∏ j : Fin (r + 1), (S j.val T) ^ (β j) = 0)
    (β_max : Fin (r + 1) →₀ ℕ) (hβ_max_in : β_max ∈ B_all)
    (n₀ : ℤ) (hn₀ : a_b β_max n₀ ≠ 0) :
    ∃ (M : Finset (Fin (r + 1) →₀ ℕ)) (_ : M.Nonempty) (_ : ∀ β ∈ M, β ≠ 0)
      (c : (Fin (r + 1) →₀ ℕ) → ℂ) (_ : ∀ β ∈ M, c β ≠ 0) (c0_const : ℂ),
      Tendsto (fun T : ℝ =>
        c0_const + ∑ β ∈ M, c β * ∏ j : Fin (r + 1), (G j.val T) ^ (β j))
        atTop (nhds 0) := by
  classical
  let weightS : (Fin (r + 1) →₀ ℕ) → ℤ := fun β =>
    ∑ j : Fin (r + 1), (18 * (j.val : ℤ) + 3) * (β j : ℤ)
  let W₀ : ℤ := w6 β_max n₀
  let maxS : ℤ := B_all.sup' ⟨0, h0_mem⟩ weightS
  let N_cut : ℕ := Int.toNat (max (max 0 n₀) (maxS - W₀ + 10))
  have hn₀_ge : K_b β_max ≤ n₀ := by
    by_contra hlt
    exact hn₀ ((hL_b β_max).1 n₀ (lt_of_not_ge hlt))
  have hn₀_le : n₀ ≤ (N_cut : ℤ) := by
    have h1 : max (max 0 n₀) (maxS - W₀ + 10) ≤ (N_cut : ℤ) := Int.self_le_toNat _
    exact le_trans (le_trans (le_max_right 0 n₀) (le_max_left _ _)) h1
  let pairs : Finset ((Fin (r + 1) →₀ ℕ) × ℤ) :=
    (B_all.sigma (fun β => Finset.Icc (K_b β) (N_cut : ℤ))).image (fun p => (p.1, p.2))
  let activePairs := pairs.filter (fun p => a_b p.1 p.2 ≠ 0)
  have hactive_ne : activePairs.Nonempty := by
    refine ⟨(β_max, n₀), Finset.mem_filter.mpr ⟨?_, hn₀⟩⟩
    rw [Finset.mem_image]
    refine ⟨⟨β_max, n₀⟩, ?_, rfl⟩
    rw [Finset.mem_sigma]
    exact ⟨hβ_max_in, Finset.mem_Icc.mpr ⟨hn₀_ge, hn₀_le⟩⟩
  let wPair : (Fin (r + 1) →₀ ℕ) × ℤ → ℤ := fun p => w6 p.1 p.2
  let W_max : ℤ := activePairs.sup' hactive_ne wPair
  have hW_max_ge : W₀ ≤ W_max := by
    have hmem : (β_max, n₀) ∈ activePairs := by
      refine Finset.mem_filter.mpr ⟨?_, hn₀⟩
      rw [Finset.mem_image]
      refine ⟨⟨β_max, n₀⟩, Finset.mem_sigma.mpr ⟨hβ_max_in, Finset.mem_Icc.mpr ⟨hn₀_ge, hn₀_le⟩⟩, rfl⟩
    exact Finset.le_sup' wPair hmem
  let c_fn : (Fin (r + 1) →₀ ℕ) → ℂ := fun β =>
    ∑ n ∈ Finset.Icc (K_b β) (N_cut : ℤ), if w6 β n = W_max then a_b β n else 0
  let M : Finset (Fin (r + 1) →₀ ℕ) := (B_all.erase 0).filter (fun β => c_fn β ≠ 0)
  let c0_const : ℂ := c_fn 0
  have hM_pos : ∀ β ∈ M, β ≠ 0 := fun β hβ => (Finset.mem_erase.mp (Finset.mem_filter.mp hβ).1).1
  have hc_ne : ∀ β ∈ M, c_fn β ≠ 0 := fun β hβ => (Finset.mem_filter.mp hβ).2
  have hlim : Tendsto (fun T : ℝ =>
      c0_const + ∑ β ∈ M, c_fn β * ∏ j : Fin (r + 1), (G j.val T) ^ (β j))
      atTop (nhds 0) := by
    have hterm_lim : ∀ β ∈ B_all,
        Tendsto (fun T : ℝ =>
          (((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) *
            (C_beta β T * ∏ j : Fin (r + 1), (S j.val T) ^ (β j)) -
          c_fn β * ∏ j : Fin (r + 1), (G j.val T) ^ (β j))
          atTop (nhds 0) := by
      intro β hβ
      have hcut : w6 β ((N_cut : ℤ) + 1) ≤ W_max - 1 := by
        have hle_maxS : weightS β ≤ maxS := Finset.le_sup' weightS hβ
        have hN : maxS - W₀ + 10 ≤ (N_cut : ℤ) :=
          le_trans (le_max_right _ _) (Int.self_le_toNat _)
        have hN_nn : 0 ≤ (N_cut : ℤ) := Int.natCast_nonneg N_cut
        have hw6_eq : w6 β ((N_cut : ℤ) + 1) = -2 * ((N_cut : ℤ) + 1) + weightS β := rfl
        rw [hw6_eq]
        linarith
      have hmax : ∀ n ∈ Finset.Icc (K_b β) (N_cut : ℤ), a_b β n ≠ 0 → w6 β n ≤ W_max := by
        intro n hn ha0
        have hmem_act : (β, n) ∈ activePairs := by
          refine Finset.mem_filter.mpr ⟨?_, ha0⟩
          rw [Finset.mem_image]
          exact ⟨⟨β, n⟩, Finset.mem_sigma.mpr ⟨hβ, hn⟩, rfl⟩
        exact Finset.le_sup' wPair hmem_act
      exact laurent_term_tendsto S G hS_asymp hG_bdd β (C_beta β) (K_b β) (a_b β) (hL_b β)
        N_cut W_max hcut hmax
    have hsum_lim0 : Tendsto (fun T : ℝ =>
        ∑ β ∈ B_all, ((((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) *
            (C_beta β T * ∏ j : Fin (r + 1), (S j.val T) ^ (β j)) -
          c_fn β * ∏ j : Fin (r + 1), (G j.val T) ^ (β j)))
        atTop (nhds (∑ _β ∈ B_all, (0 : ℂ))) :=
      tendsto_finsetSum B_all hterm_lim
    rw [Finset.sum_const_zero] at hsum_lim0
    have hevent : (fun T : ℝ =>
        -(c0_const + ∑ β ∈ M, c_fn β * ∏ j : Fin (r + 1), (G j.val T) ^ (β j))) =ᶠ[atTop]
        (fun T : ℝ =>
          ∑ β ∈ B_all, ((((T : ℝ) ^ (-(W_max : ℝ) / 6) : ℝ) : ℂ) *
              (C_beta β T * ∏ j : Fin (r + 1), (S j.val T) ^ (β j)) -
            c_fn β * ∏ j : Fin (r + 1), (G j.val T) ^ (β j))) := by
      filter_upwards [eventually_ge_atTop (10 : ℝ)] with T hT
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero T hT, mul_zero, zero_sub]
      congr 1
      rw [← Finset.add_sum_erase B_all _ h0_mem]
      congr 1
      · dsimp only [c0_const]; simp
      · dsimp only [M]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun β _ => ?_
        by_cases h : c_fn β = 0
        · rw [if_neg (not_not.mpr h), h, zero_mul]
        · rw [if_pos h]
    have hneg_lim := hsum_lim0.congr' hevent.symm
    have hpos_lim := hneg_lim.neg
    simpa [neg_neg, neg_zero] using hpos_lim
  have hM_ne : M.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hc0_zero : c0_const = 0 := by
      have h1 : Tendsto (fun _ : ℝ => c0_const) atTop (nhds 0) := by
        simpa [hemp] using hlim
      exact tendsto_nhds_unique tendsto_const_nhds h1
    obtain ⟨⟨βstar, nstar⟩, hmem_act, hw_eq⟩ :=
      Finset.exists_mem_eq_sup' hactive_ne wPair
    have hw_eq' : W_max = w6 βstar nstar := hw_eq
    have hmem_pairs := (Finset.mem_filter.mp hmem_act).1
    have ha_ne : a_b βstar nstar ≠ 0 := (Finset.mem_filter.mp hmem_act).2
    rw [Finset.mem_image] at hmem_pairs
    obtain ⟨⟨β', n'⟩, hsig, heq_pair⟩ := hmem_pairs
    have hβeq : β' = βstar := congr_arg Prod.fst heq_pair
    have hneq : n' = nstar := congr_arg Prod.snd heq_pair
    rw [hβeq, hneq] at hsig
    have hβstar_in : βstar ∈ B_all := (Finset.mem_sigma.mp hsig).1
    have hnstar_in : nstar ∈ Finset.Icc (K_b βstar) (N_cut : ℤ) := (Finset.mem_sigma.mp hsig).2
    have hcfn_eq : c_fn βstar = a_b βstar nstar := by
      dsimp only [c_fn]
      rw [Finset.sum_eq_single nstar]
      · simp [hw_eq'.symm]
      · intro n _ hne
        have hw_ne : w6 βstar n ≠ W_max := by
          rw [hw_eq']
          dsimp only [w6]
          omega
        simp [hw_ne]
      · intro hnot; exact absurd hnstar_in hnot
    have hcfn_ne : c_fn βstar ≠ 0 := by rw [hcfn_eq]; exact ha_ne
    by_cases hβ0 : βstar = 0
    · rw [hβ0] at hcfn_ne
      exact hcfn_ne hc0_zero
    · have hmem_M : βstar ∈ M :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hβ0, hβstar_in⟩, hcfn_ne⟩
      rw [hemp] at hmem_M
      exact Finset.notMem_empty βstar hmem_M
  exact ⟨M, hM_ne, hM_pos, c_fn, hc_ne, c0_const, hlim⟩
theorem laurent_taylor_extract (r : ℕ)
    (Q : MvPolynomial (Option (Fin (r + 1))) ℂ) (_hQ_ne : Q ≠ 0)
    (hQ_var : ∃ m ∈ Q.support, ∃ i : Fin (r + 1), m (some i) ≠ 0)
    (R S G : ℕ → ℝ → ℂ) (r_coeff : ℕ → ℤ → ℂ)
    (hR_asymp : ∀ j N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖R j T - ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ)‖ ≤
        C * T ^ (-((N : ℝ) + 1) / 3))
    (hS_asymp : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖S j T - (((T : ℝ) ^ ((3 * (j : ℝ) + 1 / 2 : ℝ)) : ℝ) : ℂ) * G j T‖ ≤
        C * T ^ ((3 * (j : ℝ) + 1 / 2 - 1 / 6 : ℝ)))
    (hG_bdd : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T → ‖G j T‖ ≤ C)
    (hQ_zero : ∀ T : ℝ, 10 ≤ T →
      MvPolynomial.eval (fun
        | none => Complex.exp (-zT T)
        | some i => R i.val T + S i.val T) Q = 0) :
    ∃ (M : Finset (Fin (r + 1) →₀ ℕ)) (_ : M.Nonempty) (_ : ∀ β ∈ M, β ≠ 0)
      (c : (Fin (r + 1) →₀ ℕ) → ℂ) (_ : ∀ β ∈ M, c β ≠ 0) (c0_const : ℂ),
      Tendsto (fun T : ℝ =>
        c0_const + ∑ β ∈ M, c β * ∏ j : Fin (r + 1), (G j.val T) ^ (β j))
        atTop (nhds 0) := by
  classical
  let restrictSome : (Option (Fin (r + 1)) →₀ ℕ) → (Fin (r + 1) →₀ ℕ) := fun m =>
    Finsupp.equivFunOnFinite.symm (fun j => m (some j))
  let D_max : Fin (r + 1) → ℕ := fun j => Q.support.sup (fun m => m (some j))
  let B_all : Finset (Fin (r + 1) →₀ ℕ) :=
    (Fintype.piFinset (fun j : Fin (r + 1) => Finset.range (D_max j + 1))).image
      (Finsupp.equivFunOnFinite.symm)
  have hmem_B_all : ∀ β : Fin (r + 1) →₀ ℕ,
      (∀ j, β j ≤ D_max j) → β ∈ B_all := by
    intro β hβ
    rw [Finset.mem_image]
    refine ⟨fun j => β j, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hβ j))
    · ext j; simp
  have h0_mem : (0 : Fin (r + 1) →₀ ℕ) ∈ B_all := hmem_B_all 0 (fun _ => Nat.zero_le _)
  let C_beta : (Fin (r + 1) →₀ ℕ) → ℝ → ℂ := fun β T =>
    ∑ m ∈ Q.support.filter (fun m => ∀ j : Fin (r + 1), β j ≤ m (some j)),
      Q.coeff m * (Complex.exp (-zT T)) ^ (m none) *
        ∏ j : Fin (r + 1), ((m (some j)).choose (β j) : ℂ) * (R j.val T) ^ (m (some j) - β j)
  have hexpand_Q : ∀ T : ℝ,
      MvPolynomial.eval (fun | none => Complex.exp (-zT T) | some i => R i.val T + S i.val T) Q =
      ∑ β ∈ B_all, C_beta β T * ∏ j : Fin (r + 1), (S j.val T) ^ (β j) := by
    intro T
    rw [MvPolynomial.eval_eq']
    have hmon : ∀ m ∈ Q.support,
        Q.coeff m * (∏ x : Option (Fin (r + 1)), (match x with
            | none => Complex.exp (-zT T)
            | some i => R i.val T + S i.val T) ^ (m x)) =
        ∑ β ∈ B_all,
          (if ∀ j : Fin (r + 1), β j ≤ m (some j) then
            Q.coeff m * (Complex.exp (-zT T)) ^ (m none) *
              (∏ j : Fin (r + 1), ((m (some j)).choose (β j) : ℂ) * (R j.val T) ^ (m (some j) - β j))
           else 0) * (∏ j : Fin (r + 1), (S j.val T) ^ (β j)) := by
      intro m hm
      have hprod_split : ∏ x : Option (Fin (r + 1)), (match x with
            | none => Complex.exp (-zT T)
            | some i => R i.val T + S i.val T) ^ (m x) =
          (Complex.exp (-zT T)) ^ (m none) * ∏ j : Fin (r + 1), (R j.val T + S j.val T) ^ (m (some j)) := by
        rw [Fintype.prod_option]
      rw [hprod_split, prod_add_pow_expand (fun j => R j.val T) (fun j => S j.val T) (fun j => m (some j))]
      rw [← mul_assoc, Finset.mul_sum]
      have hsub : (Fintype.piFinset (fun j : Fin (r + 1) => Finset.range (m (some j) + 1))).image
          Finsupp.equivFunOnFinite.symm ⊆ B_all := by
        intro β hβ
        rw [Finset.mem_image] at hβ
        obtain ⟨f, hf, rfl⟩ := hβ
        apply hmem_B_all
        intro j
        have h1 : f j ≤ m (some j) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf j))
        have h2 : m (some j) ≤ D_max j := Finset.le_sup (f := fun m => m (some j)) hm
        simpa using h1.trans h2
      symm
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ hab => Finsupp.equivFunOnFinite.symm.injective hab)]
        refine Finset.sum_congr rfl fun f hf => ?_
        have hle : ∀ j : Fin (r + 1), (Finsupp.equivFunOnFinite.symm f) j ≤ m (some j) := by
          intro j
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf j))
          simpa using this
        rw [if_pos hle]
        have hf_eq : ∀ j : Fin (r + 1), (Finsupp.equivFunOnFinite.symm f) j = f j := fun j => rfl
        simp_rw [hf_eq]
        ring
      · intro β _ hnot
        have hnotle : ¬ ∀ j : Fin (r + 1), β j ≤ m (some j) := by
          intro hle
          apply hnot
          rw [Finset.mem_image]
          refine ⟨fun j => β j, ?_, by ext j; simp⟩
          rw [Fintype.mem_piFinset]
          intro j; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle j))
        simp [if_neg hnotle]
    calc ∑ m ∈ Q.support, Q.coeff m * ∏ x : Option (Fin (r + 1)), (match x with
            | none => Complex.exp (-zT T)
            | some i => R i.val T + S i.val T) ^ (m x)
        = ∑ m ∈ Q.support, ∑ β ∈ B_all,
            (if ∀ j : Fin (r + 1), β j ≤ m (some j) then
              Q.coeff m * (Complex.exp (-zT T)) ^ (m none) *
                (∏ j : Fin (r + 1), ((m (some j)).choose (β j) : ℂ) * (R j.val T) ^ (m (some j) - β j))
             else 0) * (∏ j : Fin (r + 1), (S j.val T) ^ (β j)) := Finset.sum_congr rfl hmon
      _ = ∑ β ∈ B_all, ∑ m ∈ Q.support,
            (if ∀ j : Fin (r + 1), β j ≤ m (some j) then
              Q.coeff m * (Complex.exp (-zT T)) ^ (m none) *
                (∏ j : Fin (r + 1), ((m (some j)).choose (β j) : ℂ) * (R j.val T) ^ (m (some j) - β j))
             else 0) * (∏ j : Fin (r + 1), (S j.val T) ^ (β j)) := Finset.sum_comm
      _ = ∑ β ∈ B_all, C_beta β T * ∏ j : Fin (r + 1), (S j.val T) ^ (β j) := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          dsimp only [C_beta]
          rw [Finset.sum_filter]
  obtain ⟨ae, hae⟩ := hasLaurentExp_exp_neg_zT
  have hR_laurent : ∀ j : ℕ, HasLaurentExp (R j) (-(6 * (j : ℤ) + 2))
      (fun n => if -(6 * (j : ℤ) + 2) ≤ n then r_coeff j n else 0) := by
    intro j
    refine ⟨fun n hn => if_neg (not_le.mpr hn), fun N => ?_⟩
    obtain ⟨C, hC, hbd⟩ := hR_asymp j N
    refine ⟨C, hC, fun T hT => ?_⟩
    have hsum : ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          (if -(6 * (j : ℤ) + 2) ≤ n then r_coeff j n else 0) * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc (-(6 * (j : ℤ) + 2)) (N : ℤ),
          r_coeff j n * (((T : ℝ) ^ (-(n : ℝ) / 3) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_Icc.mp hn).1]
    rw [hsum]
    exact hbd T hT
  have hC_laurent : ∀ β : Fin (r + 1) →₀ ℕ,
      ∃ (K : ℤ) (a : ℤ → ℂ), HasLaurentExp (C_beta β) K a := by
    intro β
    have hterm : ∀ m ∈ Q.support.filter (fun m => ∀ j : Fin (r + 1), β j ≤ m (some j)),
        ∃ (Km : ℤ) (am : ℤ → ℂ),
          HasLaurentExp (fun T => Q.coeff m * (Complex.exp (-zT T)) ^ (m none) *
            ∏ j : Fin (r + 1), ((m (some j)).choose (β j) : ℂ) * (R j.val T) ^ (m (some j) - β j))
            Km am := by
      intro m _
      obtain ⟨ae_pow, hae_pow⟩ := hasLaurentExp_pow hae (m none)
      have hfac : ∀ j ∈ (Finset.univ : Finset (Fin (r + 1))),
          ∃ (Kj : ℤ) (aj : ℤ → ℂ),
            HasLaurentExp (fun T => ((m (some j)).choose (β j) : ℂ) * (R j.val T) ^ (m (some j) - β j))
              Kj aj := by
        intro j _
        obtain ⟨b, hb⟩ := hasLaurentExp_pow (hR_laurent j.val) (m (some j) - β j)
        exact ⟨_, _, hasLaurentExp_smul _ hb⟩
      choose K_j a_j h_j using hfac
      obtain ⟨Kp, ap, hp⟩ := hasLaurentExp_finset_prod Finset.univ
        (fun j T => ((m (some j)).choose (β j) : ℂ) * (R j.val T) ^ (m (some j) - β j))
        (fun j => K_j j (Finset.mem_univ j))
        (fun j => a_j j (Finset.mem_univ j))
        (fun j hj => h_j j hj)
      have h1 := hasLaurentExp_smul (Q.coeff m) hae_pow
      exact ⟨_, _, hasLaurentExp_mul h1 hp⟩
    choose K_m a_m h_m using hterm
    let s := Q.support.filter (fun m => ∀ j : Fin (r + 1), β j ≤ m (some j))
    exact hasLaurentExp_finset_sum s
      (fun m T => Q.coeff m * (Complex.exp (-zT T)) ^ (m none) *
        ∏ j : Fin (r + 1), ((m (some j)).choose (β j) : ℂ) * (R j.val T) ^ (m (some j) - β j))
      (fun m => if hm : m ∈ s then K_m m hm else 0)
      (fun m => if hm : m ∈ s then a_m m hm else fun _ => 0)
      (fun m hm => by simp only [dif_pos hm]; exact h_m m hm)
  choose K_b a_b hL_b using hC_laurent
  let someSet : Finset (Fin (r + 1) →₀ ℕ) := Q.support.image restrictSome
  have hsome_ne : someSet.Nonempty := by
    obtain ⟨m0, hm0, _⟩ := hQ_var
    exact ⟨restrictSome m0, Finset.mem_image_of_mem _ hm0⟩
  obtain ⟨β_max, hβ_max_mem, hβ_max_ge⟩ :=
    Finset.exists_max_image someSet (fun β => ∑ j : Fin (r + 1), β j) hsome_ne
  have hβ_max_in_Ball : β_max ∈ B_all := by
    rw [Finset.mem_image] at hβ_max_mem
    obtain ⟨m0, hm0, rfl⟩ := hβ_max_mem
    apply hmem_B_all
    intro j
    simpa [restrictSome] using Finset.le_sup (f := fun m => m (some j)) hm0
  have hβ_max_ne0 : β_max ≠ 0 := by
    obtain ⟨m0, hm0, i0, hi0⟩ := hQ_var
    have hge := hβ_max_ge (restrictSome m0) (Finset.mem_image_of_mem _ hm0)
    have hpos : 0 < ∑ j : Fin (r + 1), restrictSome m0 j := by
      have h1 : 0 < restrictSome m0 i0 := by
        have : restrictSome m0 i0 = m0 (some i0) := by simp [restrictSome]
        omega
      exact lt_of_lt_of_le h1 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
    intro h0
    rw [h0] at hge
    have hsum0 : ∑ j : Fin (r + 1), (0 : Fin (r + 1) →₀ ℕ) j = 0 := by simp
    rw [hsum0] at hge
    omega
  let S_max := Q.support.filter (fun m => restrictSome m = β_max)
  have hS_max_eq : Q.support.filter (fun m => ∀ j : Fin (r + 1), β_max j ≤ m (some j)) = S_max := by
    ext m
    simp only [S_max, Finset.mem_filter]
    constructor
    · rintro ⟨hm, hle⟩
      refine ⟨hm, ?_⟩
      have hsum_le : ∑ j : Fin (r + 1), restrictSome m j ≤ ∑ j : Fin (r + 1), β_max j :=
        hβ_max_ge (restrictSome m) (Finset.mem_image_of_mem _ hm)
      have hle' : ∀ j : Fin (r + 1), β_max j ≤ restrictSome m j := fun j => by simpa [restrictSome] using hle j
      ext j
      by_contra hne
      have hlt : β_max j < restrictSome m j := lt_of_le_of_ne (hle' j) (Ne.symm hne)
      have hsum_lt : ∑ i : Fin (r + 1), β_max i < ∑ i : Fin (r + 1), restrictSome m i :=
        Finset.sum_lt_sum (fun i _ => hle' i) ⟨j, Finset.mem_univ j, hlt⟩
      omega
    · rintro ⟨hm, heq⟩
      refine ⟨hm, fun j => ?_⟩
      rw [← heq]; simp [restrictSome]
  let P_max : Polynomial ℂ := ∑ m ∈ S_max, Polynomial.C (Q.coeff m) * Polynomial.X ^ (m none)
  have hP_max_ne : P_max ≠ 0 := by
    rw [Finset.mem_image] at hβ_max_mem
    obtain ⟨m0, hm0, hm0_eq⟩ := hβ_max_mem
    have hm0_in : m0 ∈ S_max := Finset.mem_filter.mpr ⟨hm0, hm0_eq⟩
    intro h0
    have hc := congr_arg (fun p : Polynomial ℂ => p.coeff (m0 none)) h0
    simp only [P_max, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    rw [Finset.sum_eq_single m0] at hc
    · simp only [ite_true, mul_one] at hc
      exact (MvPolynomial.mem_support_iff.mp hm0) hc
    · intro m hm hne
      have hnone_ne : m none ≠ m0 none := by
        intro heq_none
        apply hne
        ext x
        cases x with
        | none => exact heq_none
        | some j =>
          have h1 := (Finset.mem_filter.mp hm).2
          have h2 := (Finset.mem_filter.mp hm0_in).2
          have := congr_arg (fun f : Fin (r + 1) →₀ ℕ => f j) (h1.trans h2.symm)
          simpa [restrictSome] using this
      rw [if_neg (Ne.symm hnone_ne), mul_zero]
    · intro hnot; exact absurd hm0_in hnot
  have hC_max_eq : C_beta β_max = fun T => P_max.eval (Complex.exp (-zT T)) := by
    ext T
    dsimp only [C_beta, P_max]
    rw [hS_max_eq, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have heq : ∀ j : Fin (r + 1), m (some j) = β_max j := by
      intro j
      have := congr_arg (fun f : Fin (r + 1) →₀ ℕ => f j) (Finset.mem_filter.mp hm).2
      simpa [restrictSome] using this
    have hprod1 : ∏ j : Fin (r + 1), ((m (some j)).choose (β_max j) : ℂ) *
        (R j.val T) ^ (m (some j) - β_max j) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      rw [heq j, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
    rw [hprod1, mul_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℤ, a_b β_max n₀ ≠ 0 := by
    have hL := hL_b β_max
    rw [hC_max_eq] at hL
    exact poly_exp_neg_zT_has_nonzero_laurent P_max hP_max_ne hL
  exact laurent_extract_from_expansion S G hS_asymp hG_bdd B_all h0_mem C_beta K_b a_b hL_b
    (fun T hT => by rw [← hexpand_Q T]; exact hQ_zero T hT) β_max hβ_max_in_Ball n₀ hn₀
end OMA.Mo252570.Taylor
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252570.main) := by
  rintro ⟨r, P, hP_ne, hP_zero⟩
  have heval_z : ∀ z : ℂ, 0 < z.re →
      MvPolynomial.eval (fun
        | none => Complex.exp (-z)
        | some i => OMA.Mo252570.Main.F_fun i.val (Complex.exp (-z))) P = 0 := by
    intro z hz
    have hnorm : ‖Complex.exp (-z)‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
      linarith
    exact OMA.Mo252570.Main.eval_cubeSeries_eq_zero r P hP_zero (Complex.exp (-z)) hnorm
  obtain ⟨a, ha, hrel⟩ := OMA.Mo252570.Main.stirling_rel
  obtain ⟨Q, hQ_ne, hQ_var, hQ_eval⟩ := OMA.Mo252570.Alg.poly_change_of_vars r P hP_ne
    OMA.Mo252570.Main.F_fun OMA.Mo252570.Main.f_fun a ha hrel heval_z
  have hQ_RS : ∀ T : ℝ, 10 ≤ T →
      MvPolynomial.eval (fun
        | none => Complex.exp (-OMA.Mo252570.Taylor.zT T)
        | some i => OMA.Mo252570.Saddle.R_part i.val T + OMA.Mo252570.Saddle.S_part i.val T) Q = 0 := by
    intro T hT
    have hz_pos : 0 < (OMA.Mo252570.Saddle.zT T).re := by
      have hre : (OMA.Mo252570.Saddle.zT T).re = (T ^ 3)⁻¹ := by
        unfold OMA.Mo252570.Saddle.zT
        rw [Complex.add_re, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
          Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
      rw [hre]
      positivity
    have hval := hQ_eval (OMA.Mo252570.Saddle.zT T) hz_pos
    have hfun_eq : (fun
        | none => Complex.exp (-OMA.Mo252570.Saddle.zT T)
        | some (i : Fin (r + 1)) => OMA.Mo252570.Main.f_fun i.val (OMA.Mo252570.Saddle.zT T)) =
      (fun
        | none => Complex.exp (-OMA.Mo252570.Taylor.zT T)
        | some (i : Fin (r + 1)) =>
          OMA.Mo252570.Saddle.R_part i.val T + OMA.Mo252570.Saddle.S_part i.val T) := by
      funext v
      cases v with
      | none => rfl
      | some i =>
        have hpoiss := OMA.Mo252570.Poisson.poisson_sum_f_fun i.val (OMA.Mo252570.Saddle.zT T) hz_pos
        have hdec := OMA.Mo252570.Saddle.decomp_eq i.val T hT
        exact hpoiss.trans hdec
    exact (congr_arg (fun g => MvPolynomial.eval g Q) hfun_eq).symm.trans hval
  have hG_bdd : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 10 ≤ T →
      ‖OMA.Mo252570.Saddle.G_mode j T‖ ≤ C := fun j =>
    OMA.Mo252570.Alg.G_mode_bdd OMA.Mo252570.Saddle.c₀_pos OMA.Mo252570.Saddle.A_const j
  obtain ⟨M, hM_ne, hM_pos, c, hc, c0_const, hlim⟩ := OMA.Mo252570.Taylor.laurent_taylor_extract
    r Q hQ_ne hQ_var
    OMA.Mo252570.Saddle.R_part OMA.Mo252570.Saddle.S_part
    OMA.Mo252570.Saddle.G_mode OMA.Mo252570.Saddle.r_coeff
    OMA.Mo252570.Saddle.R_part_asymptotic OMA.Mo252570.Saddle.S_part_asymptotic
    hG_bdd hQ_RS
  exact OMA.Mo252570.Alg.prime_modes_contradiction OMA.Mo252570.Saddle.c₀_pos
    (fun j => OMA.Mo252570.Saddle.A_const j.val)
    (fun j => OMA.Mo252570.Saddle.A_const_ne_zero j.val)
    M hM_ne hM_pos c hc c0_const hlim
