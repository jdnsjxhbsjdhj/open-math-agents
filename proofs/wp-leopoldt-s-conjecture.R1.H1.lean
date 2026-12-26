-- Credit: @longvvy
import OMAReductions.R_wp_leopoldt_s_conjecture_R1

namespace BrumerPhase1

open NumberField IsDedekindDomain Filter Topology OMA.S_wp_leopoldt_s_conjecture
open scoped BigOperators

section NormedCompletion

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime] (w : PlaceAbove L p)

private abbrev Comp {L : Type} [Field L] [NumberField L] {p : ℕ} (w : PlaceAbove L p) :=
  w.val.adicCompletion L

omit [Fact p.Prime] in
private lemma charZero_comp : CharZero (Comp w) :=
  ⟨fun a b hab => by
    apply Nat.cast_injective (R := L)
    exact (algebraMap L (Comp w)).injective (by simpa using hab)⟩

omit [Fact p.Prime] in
private lemma norm_add_le_max (x y : Comp w) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  simp only [FinitePlace.norm_def]
  have h := (Valued.v : Valuation (Comp w) (WithZero (Multiplicative ℤ))).map_add x y
  have hmono : Monotone (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.val)) :=
    (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w.val)).monotone
  rcases le_total (Valued.v x) (Valued.v y) with hxy | hyx
  · rw [max_eq_right hxy] at h
    exact le_max_of_le_right (by exact_mod_cast hmono h)
  · rw [max_eq_left hyx] at h
    exact le_max_of_le_left (by exact_mod_cast hmono h)

private lemma norm_sub_le_max (x y : Comp w) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using norm_add_le_max w x (-y)

private lemma norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → Comp w) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_add_le_max w _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma norm_tsum_le {f : ℕ → Comp w} {C : ℝ} (hC : 0 ≤ C)
    (hf : Summable f) (hbound : ∀ k, ‖f k‖ ≤ C) : ‖∑' k, f k‖ ≤ C := by
  have htend : Tendsto (fun N => ‖∑ k ∈ Finset.range N, f k‖) atTop (𝓝 ‖∑' k, f k‖) :=
    (hf.hasSum.tendsto_sum_nat).norm
  exact le_of_tendsto htend (Eventually.of_forall fun N =>
    norm_finset_sum_le w (Finset.range N) f hC fun k _ => hbound k)

omit [Fact p.Prime] in
private lemma norm_intCast_le_one (m : ℤ) : ‖(m : Comp w)‖ ≤ 1 := by
  have h : (m : Comp w) = FinitePlace.embedding w.val (algebraMap (𝓞 L) L (m : 𝓞 L)) := by
    simp
  rw [h]
  exact FinitePlace.norm_le_one L w.val (m : 𝓞 L)

omit [Fact p.Prime] in
private lemma norm_natCast_le_one (m : ℕ) : ‖(m : Comp w)‖ ≤ 1 := by
  simpa using norm_intCast_le_one w (m : ℤ)

private lemma norm_prime_pos : 0 < ‖(p : Comp w)‖ := by
  have := charZero_comp w
  have hp0 : (p : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  exact norm_pos_iff.mpr hp0

omit [Fact p.Prime] in
private lemma norm_prime_lt_one : ‖(p : Comp w)‖ < 1 := by
  have h : (p : Comp w) = FinitePlace.embedding w.val (algebraMap (𝓞 L) L (p : 𝓞 L)) := by
    simp
  rw [h, FinitePlace.norm_lt_one_iff_mem]
  exact w.property

private lemma norm_natCast_eq_one_of_not_dvd {d : ℕ} (hnd : ¬ p ∣ d) : ‖(d : Comp w)‖ = 1 := by
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hnd
  have hd_not_mem : (d : 𝓞 L) ∉ w.val.asIdeal := by
    intro hd_mem
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p d + (d : ℤ) * Nat.gcdB p d := by
      have h := Nat.gcd_eq_gcd_ab p d
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h
    have hone_ok : (1 : 𝓞 L) =
        (p : 𝓞 L) * (Nat.gcdA p d : 𝓞 L) + (d : 𝓞 L) * (Nat.gcdB p d : 𝓞 L) := by
      exact_mod_cast hbez
    have hone_mem : (1 : 𝓞 L) ∈ w.val.asIdeal := by
      rw [hone_ok]
      exact w.val.asIdeal.add_mem
        (w.val.asIdeal.mul_mem_right _ w.property)
        (w.val.asIdeal.mul_mem_right _ hd_mem)
    exact w.val.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone_mem)
  have h : (d : Comp w) = FinitePlace.embedding w.val (algebraMap (𝓞 L) L (d : 𝓞 L)) := by
    simp
  rw [h, FinitePlace.norm_eq_one_iff_notMem]
  exact hd_not_mem

private lemma norm_natCast_eq_pow_padicValNat {m : ℕ} (hm : m ≠ 0) :
    ‖(m : Comp w)‖ = ‖(p : Comp w)‖ ^ (padicValNat p m) := by
  have hdvd : p ^ padicValNat p m ∣ m := pow_padicValNat_dvd
  rcases hdvd with ⟨d, hd⟩
  have hnd : ¬ p ∣ d := by
    intro hpd
    have hp1 : p ^ (padicValNat p m + 1) ∣ m := by
      conv_rhs => rw [hd]
      rw [pow_succ]
      exact mul_dvd_mul_left (p ^ padicValNat p m) hpd
    have hle := (padicValNat_dvd_iff_le hm).mp hp1
    omega
  conv_lhs => rw [hd]
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_natCast_eq_one_of_not_dvd w hnd, mul_one]

private lemma norm_factorial_ge (k : ℕ) : ‖(p : Comp w)‖ ^ k ≤ ‖((k.factorial : ℕ) : Comp w)‖ := by
  rw [norm_natCast_eq_pow_padicValNat w (Nat.factorial_ne_zero k)]
  exact pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt (norm_prime_lt_one w))
    (padicValNat_factorial_le (p := p) k)

private lemma exists_nat_norm_inv_le :
    ∃ D : ℕ, ∀ m : ℕ, m ≠ 0 → ‖(m : Comp w)‖⁻¹ ≤ (m : ℝ) ^ D := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.Prime.one_lt Fact.out)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hp_gt).eventually_gt_atTop ‖(p : Comp w)‖⁻¹
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp ht
  refine ⟨D, fun m hm => ?_⟩
  rw [norm_natCast_eq_pow_padicValNat w hm, ← inv_pow]
  have h1 : (‖(p : Comp w)‖⁻¹) ^ padicValNat p m ≤ ((p : ℝ) ^ D) ^ padicValNat p m :=
    pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (le_of_lt (hD D le_rfl)) _
  have h2 : (p ^ padicValNat p m : ℕ) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) pow_padicValNat_dvd
  have h2' : (p : ℝ) ^ padicValNat p m ≤ (m : ℝ) := by exact_mod_cast h2
  calc
    (‖(p : Comp w)‖⁻¹) ^ padicValNat p m ≤ ((p : ℝ) ^ D) ^ padicValNat p m := h1
    _ = ((p : ℝ) ^ padicValNat p m) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (m : ℝ) ^ D := pow_le_pow_left₀ (by positivity) h2' D

private lemma summable_of_tendsto_zero {f : ℕ → Comp w} (hf : Tendsto f atTop (𝓝 0)) :
    Summable f := by
  have : NonarchimedeanAddGroup (Comp w) := by
    refine ⟨fun U hU => ?_⟩
    rw [Metric.mem_nhds_iff] at hU
    rcases hU with ⟨ε, hε, hball⟩
    refine ⟨{
      carrier := {x : Comp w | ‖x‖ < ε}
      add_mem' := fun {a b} ha hb => (norm_add_le_max w a b).trans_lt (max_lt ha hb)
      zero_mem' := by simpa using hε
      neg_mem' := fun {a} ha => by simpa [norm_neg] using ha
      isOpen' := isOpen_lt continuous_norm continuous_const
    }, fun x hx => hball (by
      change ‖x‖ < ε at hx
      simpa [Metric.mem_ball, dist_zero_right] using hx)⟩
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  simpa [Nat.cofinite_eq_atTop] using hf

/-! ### `padicExp` and `padicLog` on `Comp w` -/

private noncomputable def padicExp (x : Comp w) : Comp w :=
  ∑' k : ℕ, x ^ k / ((k.factorial : ℕ) : Comp w)

private noncomputable def padicLog1 (z : Comp w) : Comp w :=
  ∑' k : ℕ, (-1 : Comp w) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : Comp w)

private lemma norm_exp_term_le {x : Comp w} {r : ℝ} (hr0 : 0 ≤ r) (hx : ‖x‖ ≤ r * ‖(p : Comp w)‖) (k : ℕ) :
    ‖x ^ k / ((k.factorial : ℕ) : Comp w)‖ ≤ r ^ k := by
  have := charZero_comp w
  rw [norm_div, norm_pow]
  have hfac_pos : 0 < ‖((k.factorial : ℕ) : Comp w)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [div_le_iff₀ hfac_pos]
  calc
    ‖x‖ ^ k ≤ (r * ‖(p : Comp w)‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx k
    _ = r ^ k * ‖(p : Comp w)‖ ^ k := mul_pow _ _ _
    _ ≤ r ^ k * ‖((k.factorial : ℕ) : Comp w)‖ :=
      mul_le_mul_of_nonneg_left (norm_factorial_ge w k) (pow_nonneg hr0 k)

private lemma summable_exp {x : Comp w} (hx : ‖x‖ ≤ ‖(p : Comp w)‖ ^ 2) :
    Summable (fun k : ℕ => x ^ k / ((k.factorial : ℕ) : Comp w)) := by
  apply summable_of_tendsto_zero w
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _)
    (fun k => norm_exp_term_le w (norm_nonneg _) (by simpa [sq] using hx) k) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt_one w)

private lemma summable_log1 {z : Comp w} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => (-1 : Comp w) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : Comp w)) := by
  apply summable_of_tendsto_zero w
  rw [tendsto_zero_iff_norm_tendsto_zero]
  obtain ⟨D, hD⟩ := exists_nat_norm_inv_le w
  have hbound : ∀ k : ℕ,
      ‖(-1 : Comp w) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : Comp w)‖ ≤ ((k + 1 : ℕ) : ℝ) ^ D * ‖z‖ ^ (k + 1) := by
    intro k
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD (k + 1) (Nat.succ_ne_zero k)) (pow_nonneg (norm_nonneg _) _)
  refine squeeze_zero (fun k => norm_nonneg _) hbound ?_
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one D (norm_nonneg z) hz
  exact (tendsto_add_atTop_iff_nat 1).mpr (by simpa using ht)

private lemma padicExp_add {x y : Comp w} (hx : ‖x‖ ≤ ‖(p : Comp w)‖ ^ 2) (hy : ‖y‖ ≤ ‖(p : Comp w)‖ ^ 2) :
    padicExp w (x + y) = padicExp w x * padicExp w y := by
  have := charZero_comp w
  have hsx := summable_exp w hx
  have hsy := summable_exp w hy
  have hxy : ‖x + y‖ ≤ ‖(p : Comp w)‖ ^ 2 := (norm_add_le_max w x y).trans (max_le hx hy)
  have hsxy := summable_exp w hxy
  let E_part (u : Comp w) (N : ℕ) : Comp w := ∑ k ∈ Finset.range N, u ^ k / ((k.factorial : ℕ) : Comp w)
  have ht_lhs : Tendsto (E_part (x + y)) atTop (𝓝 (padicExp w (x + y))) := hsxy.hasSum.tendsto_sum_nat
  have ht_rhs : Tendsto (fun N => E_part x N * E_part y N) atTop (𝓝 (padicExp w x * padicExp w y)) :=
    (hsx.hasSum.tendsto_sum_nat).mul (hsy.hasSum.tendsto_sum_nat)
  have hdiff_zero : Tendsto (fun N => E_part x N * E_part y N - E_part (x + y) N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt_one w))
    have hexp_eq : E_part (x + y) N =
        ∑ ab ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ab => ab.1 + ab.2 < N),
          (x ^ ab.1 / ((ab.1.factorial : ℕ) : Comp w)) * (y ^ ab.2 / ((ab.2.factorial : ℕ) : Comp w)) := by
      have hterm : ∀ n : ℕ, (x + y) ^ n / ((n.factorial : ℕ) : Comp w) =
          ∑ k ∈ Finset.range (n + 1),
            (x ^ k / ((k.factorial : ℕ) : Comp w)) * (y ^ (n - k) / (((n - k).factorial : ℕ) : Comp w)) := by
        intro n
        rw [add_pow, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hchoose : ((n.choose k : ℕ) : Comp w) * ((k.factorial : ℕ) : Comp w) *
            (((n - k).factorial : ℕ) : Comp w) = ((n.factorial : ℕ) : Comp w) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hfn : ((n.factorial : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hfk : ((k.factorial : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hfnk : (((n - k).factorial : ℕ) : Comp w) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
        field_simp [hfn, hfk, hfnk]
        rw [← hchoose]; ring
      dsimp only [E_part]
      simp_rw [hterm]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro ⟨n, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro ⟨n₁, k₁⟩ hp₁ ⟨n₂, k₂⟩ hp₂ h
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        simp only [Prod.mk.injEq] at h
        have hn : n₁ = n₂ := by omega
        have hk : k₁ = k₂ := h.1
        subst hn; subst hk; rfl
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        refine ⟨⟨a + b, a⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp
      · intro _ _; rfl
    have hprod_eq : E_part x N * E_part y N =
        ∑ ab ∈ Finset.range N ×ˢ Finset.range N,
          (x ^ ab.1 / ((ab.1.factorial : ℕ) : Comp w)) * (y ^ ab.2 / ((ab.2.factorial : ℕ) : Comp w)) := by
      dsimp only [E_part]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hsub_eq : E_part x N * E_part y N - E_part (x + y) N =
        ∑ ab ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ab => ¬ ab.1 + ab.2 < N),
          (x ^ ab.1 / ((ab.1.factorial : ℕ) : Comp w)) * (y ^ ab.2 / ((ab.2.factorial : ℕ) : Comp w)) := by
      rw [hprod_eq, hexp_eq]
      exact sub_eq_iff_eq_add.mpr
        ((Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
          (fun ab => ab.1 + ab.2 < N) _).symm.trans (add_comm _ _))
    rw [hsub_eq]
    refine norm_finset_sum_le w _ _ (pow_nonneg (norm_nonneg _) N) fun ab hab => ?_
    have hge : N ≤ ab.1 + ab.2 := by
      have := (Finset.mem_filter.mp hab).2
      omega
    rw [norm_mul]
    have h1 := norm_exp_term_le w (norm_nonneg _) (by simpa [sq] using hx) ab.1
    have h2 := norm_exp_term_le w (norm_nonneg _) (by simpa [sq] using hy) ab.2
    calc
      ‖x ^ ab.1 / ((ab.1.factorial : ℕ) : Comp w)‖ * ‖y ^ ab.2 / ((ab.2.factorial : ℕ) : Comp w)‖
        ≤ ‖(p : Comp w)‖ ^ ab.1 * ‖(p : Comp w)‖ ^ ab.2 :=
          mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ = ‖(p : Comp w)‖ ^ (ab.1 + ab.2) := (pow_add _ _ _).symm
      _ ≤ ‖(p : Comp w)‖ ^ N := pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt (norm_prime_lt_one w)) hge
  have ht_diff := ht_rhs.sub ht_lhs
  have hzero : padicExp w x * padicExp w y - padicExp w (x + y) = 0 :=
    tendsto_nhds_unique ht_diff hdiff_zero
  exact (sub_eq_zero.mp hzero).symm

omit [Fact p.Prime] in
private lemma padicExp_zero : padicExp w 0 = 1 := by
  unfold padicExp
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-! ### 1-Variable Ultrametric Power Series & $p$-adic Schwarz Lemma -/

private structure ConvergentPS (R : ℝ) where
  coeff : ℕ → Comp w
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  coeff_le : ∀ k, ‖coeff k‖ * R ^ k ≤ bound
  tendsto_zero : Tendsto (fun k => ‖coeff k‖ * R ^ k) atTop (𝓝 0)

private lemma ConvergentPS.summable_eval {R : ℝ} (f : ConvergentPS w R)
    {z : Comp w} (hz : ‖z‖ ≤ R) : Summable (fun k => f.coeff k * z ^ k) := by
  apply summable_of_tendsto_zero w
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) f.tendsto_zero
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_nonneg _)

private noncomputable def ConvergentPS.eval {R : ℝ} (f : ConvergentPS w R) (z : Comp w) : Comp w :=
  ∑' k : ℕ, f.coeff k * z ^ k

private lemma ConvergentPS.norm_eval_le {R : ℝ} (f : ConvergentPS w R)
    {z : Comp w} (hz : ‖z‖ ≤ R) : ‖f.eval w z‖ ≤ f.bound := by
  refine norm_tsum_le w f.bound_nonneg (f.summable_eval w hz) fun k => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz k) (norm_nonneg _)).trans
    (f.coeff_le k)

private lemma ConvergentPS.factor_root {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (f : ConvergentPS w R) {z₀ : Comp w} (hz₀ : ‖z₀‖ ≤ r) (hroot : f.eval w z₀ = 0) :
    ∃ g : ConvergentPS w R,
      g.bound = f.bound / R ∧
      (∀ z : Comp w, ‖z‖ ≤ r → f.eval w z = (z - z₀) * g.eval w z) ∧
      (∀ k : ℕ, g.coeff k = ∑' j : ℕ, f.coeff (k + 1 + j) * z₀ ^ j) := by
  have hR : 0 < R := lt_of_le_of_lt hr0 hrR
  have hsum_tail : ∀ k : ℕ, Summable (fun j : ℕ => f.coeff (k + 1 + j) * z₀ ^ j) := by
    intro k
    apply summable_of_tendsto_zero w
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ j : ℕ, ‖f.coeff (k + 1 + j) * z₀ ^ j‖ ≤
        (f.bound / R ^ (k + 1)) * (r / R) ^ j := by
      intro j
      rw [norm_mul, norm_pow]
      have h1 : ‖f.coeff (k + 1 + j)‖ ≤ f.bound / R ^ (k + 1 + j) := by
        rw [le_div_iff₀ (pow_pos hR _)]
        exact f.coeff_le (k + 1 + j)
      have h2 : ‖z₀‖ ^ j ≤ r ^ j := pow_le_pow_left₀ (norm_nonneg _) hz₀ j
      calc
        ‖f.coeff (k + 1 + j)‖ * ‖z₀‖ ^ j
          ≤ (f.bound / R ^ (k + 1 + j)) * r ^ j :=
            mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) j) (div_nonneg f.bound_nonneg (pow_nonneg hR.le _))
        _ = (f.bound / R ^ (k + 1)) * (r / R) ^ j := by
            rw [pow_add, div_pow]; field_simp [hR.ne']
    refine squeeze_zero (fun j => norm_nonneg _) hbd ?_
    have hrR_lt : r / R < 1 := (div_lt_one hR).mpr hrR
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hR.le) hrR_lt).const_mul
      (f.bound / R ^ (k + 1))
  let b : ℕ → Comp w := fun k => ∑' j : ℕ, f.coeff (k + 1 + j) * z₀ ^ j
  have hb_norm : ∀ k : ℕ, ‖b k‖ * R ^ k ≤ f.bound / R := by
    intro k
    have h1 : ‖b k‖ ≤ f.bound / R ^ (k + 1) := by
      refine norm_tsum_le w (div_nonneg f.bound_nonneg (pow_nonneg hR.le _)) (hsum_tail k) fun j => ?_
      rw [norm_mul, norm_pow]
      have hc : ‖f.coeff (k + 1 + j)‖ ≤ f.bound / R ^ (k + 1 + j) := by
        rw [le_div_iff₀ (pow_pos hR _)]
        exact f.coeff_le _
      have hz : ‖z₀‖ ^ j ≤ R ^ j := pow_le_pow_left₀ (norm_nonneg _) (hz₀.trans hrR.le) j
      calc
        ‖f.coeff (k + 1 + j)‖ * ‖z₀‖ ^ j ≤ (f.bound / R ^ (k + 1 + j)) * R ^ j :=
          mul_le_mul hc hz (pow_nonneg (norm_nonneg _) j) (div_nonneg f.bound_nonneg (pow_nonneg hR.le _))
        _ = f.bound / R ^ (k + 1) := by rw [pow_add]; field_simp [hR.ne']
    calc
      ‖b k‖ * R ^ k ≤ (f.bound / R ^ (k + 1)) * R ^ k :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hR.le k)
      _ = f.bound / R := by rw [pow_succ]; field_simp [hR.ne']
  have hb_tendsto : Tendsto (fun k => ‖b k‖ * R ^ k) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp f.tendsto_zero) ((ε / 2) * R) (mul_pos (half_pos hε) hR)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le k))]
    have hbk : ‖b k‖ ≤ ((ε / 2) * R) / R ^ (k + 1) := by
      refine norm_tsum_le w (div_nonneg (mul_pos (half_pos hε) hR).le (pow_nonneg hR.le _)) (hsum_tail k) fun j => ?_
      have hkj : N ≤ k + 1 + j := by omega
      have hfj := hN (k + 1 + j) hkj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _))] at hfj
      rw [norm_mul, norm_pow]
      have hc : ‖f.coeff (k + 1 + j)‖ ≤ ((ε / 2) * R) / R ^ (k + 1 + j) := by
        rw [le_div_iff₀ (pow_pos hR _)]
        exact le_of_lt hfj
      have hz : ‖z₀‖ ^ j ≤ R ^ j := pow_le_pow_left₀ (norm_nonneg _) (hz₀.trans hrR.le) j
      calc
        ‖f.coeff (k + 1 + j)‖ * ‖z₀‖ ^ j ≤ (((ε / 2) * R) / R ^ (k + 1 + j)) * R ^ j :=
          mul_le_mul hc hz (pow_nonneg (norm_nonneg _) j) (div_nonneg (mul_pos (half_pos hε) hR).le (pow_nonneg hR.le _))
        _ = ((ε / 2) * R) / R ^ (k + 1) := by rw [pow_add]; field_simp [hR.ne']
    calc
      ‖b k‖ * R ^ k ≤ (((ε / 2) * R) / R ^ (k + 1)) * R ^ k :=
        mul_le_mul_of_nonneg_right hbk (pow_nonneg hR.le k)
      _ = ε / 2 := by rw [pow_succ]; field_simp [hR.ne']
      _ < ε := half_lt_self hε
  let g : ConvergentPS w R := ⟨b, f.bound / R, div_nonneg f.bound_nonneg hR.le, hb_norm, hb_tendsto⟩
  refine ⟨g, rfl, ?_, fun _ => rfl⟩
  intro z hz
  have hb_rec : ∀ k : ℕ, b k - z₀ * b (k + 1) = f.coeff (k + 1) := by
    intro k
    dsimp only [b]
    rw [← tsum_mul_left]
    have hsplit := (hsum_tail k).tsum_eq_zero_add
    rw [hsplit]
    have hshift : (∑' j : ℕ, f.coeff (k + 1 + (j + 1)) * z₀ ^ (j + 1)) =
        ∑' j : ℕ, z₀ * (f.coeff (k + 1 + 1 + j) * z₀ ^ j) := by
      refine tsum_congr fun j => ?_
      have hi : k + 1 + (j + 1) = k + 1 + 1 + j := by omega
      rw [hi, pow_succ]
      ring
    rw [hshift]
    simp
  have hb0 : -z₀ * b 0 = f.coeff 0 := by
    have hsplit := (f.summable_eval w (hz₀.trans hrR.le)).tsum_eq_zero_add
    unfold ConvergentPS.eval at hroot
    rw [hroot] at hsplit
    have htail : (∑' j : ℕ, f.coeff (j + 1) * z₀ ^ (j + 1)) = z₀ * b 0 := by
      dsimp only [b]
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      have hi : 0 + 1 + j = j + 1 := by omega
      rw [hi, pow_succ]
      ring
    rw [htail, pow_zero, mul_one] at hsplit
    linear_combination hsplit
  have hgz := g.summable_eval w (hz.trans hrR.le)
  have hfz := f.summable_eval w (hz.trans hrR.le)
  rw [ConvergentPS.eval, ConvergentPS.eval, sub_mul, ← tsum_mul_left, ← tsum_mul_left]
  rw [hfz.tsum_eq_zero_add, ← hb0]
  have hsum1 : Summable (fun k : ℕ => z * (b k * z ^ k)) := hgz.mul_left z
  have hsum2 : Summable (fun k : ℕ => z₀ * (b k * z ^ k)) := hgz.mul_left z₀
  rw [hsum2.tsum_eq_zero_add]
  have hshift2 : (∑' k : ℕ, z₀ * (b (k + 1) * z ^ (k + 1))) =
      ∑' k : ℕ, z₀ * b (k + 1) * z ^ (k + 1) := tsum_congr fun k => by ring
  have hshift1 : (∑' k : ℕ, z * (b k * z ^ k)) =
      ∑' k : ℕ, b k * z ^ (k + 1) := tsum_congr fun k => by rw [pow_succ]; ring
  rw [hshift1, hshift2, pow_zero, mul_one]
  have h1s : Summable (fun k : ℕ => b k * z ^ (k + 1)) := by
    convert hsum1 using 1; ext k; rw [pow_succ]; ring
  have h2s : Summable (fun k : ℕ => z₀ * b (k + 1) * z ^ (k + 1)) :=
    (hsum2.comp_injective Nat.succ_injective).congr fun k => by
      dsimp only [Function.comp_apply, Nat.succ_eq_add_one]; ring
  have hsub : (∑' k : ℕ, b k * z ^ (k + 1)) - (∑' k : ℕ, z₀ * b (k + 1) * z ^ (k + 1)) =
      ∑' k : ℕ, f.coeff (k + 1) * z ^ (k + 1) := by
    rw [← h1s.tsum_sub h2s]
    refine tsum_congr fun k => ?_
    rw [← sub_mul, hb_rec k]
  linear_combination hsub.symm

/-! ### Taylor Shift, Identity Theorem, and Multi-Root $p$-adic Schwarz Lemma -/

private lemma ConvergentPS.summable_shift_coeff {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (f : ConvergentPS w R) {z₀ : Comp w} (hz₀ : ‖z₀‖ ≤ r) (t : ℕ) :
    Summable (fun k : ℕ => (((k + t).choose t : ℕ) : Comp w) * f.coeff (k + t) * z₀ ^ k) := by
  have hR : 0 < R := lt_of_le_of_lt hr0 hrR
  apply summable_of_tendsto_zero w
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd : ∀ k : ℕ,
      ‖(((k + t).choose t : ℕ) : Comp w) * f.coeff (k + t) * z₀ ^ k‖ ≤
        (f.bound / R ^ t) * (r / R) ^ k := by
    intro k
    rw [norm_mul, norm_mul, norm_pow]
    have hch : ‖(((k + t).choose t : ℕ) : Comp w)‖ ≤ 1 := norm_natCast_le_one w _
    have hfc : ‖f.coeff (k + t)‖ ≤ f.bound / R ^ (k + t) := by
      rw [le_div_iff₀ (pow_pos hR _)]; exact f.coeff_le (k + t)
    have hz : ‖z₀‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) hz₀ k
    calc
      ‖(((k + t).choose t : ℕ) : Comp w)‖ * ‖f.coeff (k + t)‖ * ‖z₀‖ ^ k
        ≤ 1 * (f.bound / R ^ (k + t)) * r ^ k := by
          exact mul_le_mul (mul_le_mul hch hfc (norm_nonneg _) zero_le_one) hz
            (pow_nonneg (norm_nonneg _) k) (mul_nonneg zero_le_one (div_nonneg f.bound_nonneg (pow_nonneg hR.le _)))
      _ = (f.bound / R ^ t) * (r / R) ^ k := by
          rw [one_mul, pow_add, div_pow]; field_simp [hR.ne']
  refine squeeze_zero (fun k => norm_nonneg _) hbd ?_
  have hrR_lt : r / R < 1 := (div_lt_one hR).mpr hrR
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hR.le) hrR_lt).const_mul
    (f.bound / R ^ t)

private noncomputable def ConvergentPS.shift {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (f : ConvergentPS w R) (z₀ : Comp w) (hz₀ : ‖z₀‖ ≤ r) : ConvergentPS w R where
  coeff t := ∑' k : ℕ, (((k + t).choose t : ℕ) : Comp w) * f.coeff (k + t) * z₀ ^ k
  bound := f.bound
  bound_nonneg := f.bound_nonneg
  coeff_le t := by
    have hR : 0 < R := lt_of_le_of_lt hr0 hrR
    have h1 : ‖∑' k : ℕ, (((k + t).choose t : ℕ) : Comp w) * f.coeff (k + t) * z₀ ^ k‖ ≤
        f.bound / R ^ t := by
      refine norm_tsum_le w (div_nonneg f.bound_nonneg (pow_nonneg hR.le t))
        (f.summable_shift_coeff w hr0 hrR hz₀ t) fun k => ?_
      rw [norm_mul, norm_mul, norm_pow]
      have hch : ‖(((k + t).choose t : ℕ) : Comp w)‖ ≤ 1 := norm_natCast_le_one w _
      have hfc : ‖f.coeff (k + t)‖ ≤ f.bound / R ^ (k + t) := by
        rw [le_div_iff₀ (pow_pos hR _)]; exact f.coeff_le (k + t)
      have hz : ‖z₀‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg _) (hz₀.trans hrR.le) k
      calc
        ‖(((k + t).choose t : ℕ) : Comp w)‖ * ‖f.coeff (k + t)‖ * ‖z₀‖ ^ k
          ≤ 1 * (f.bound / R ^ (k + t)) * R ^ k := by
            exact mul_le_mul (mul_le_mul hch hfc (norm_nonneg _) zero_le_one) hz
              (pow_nonneg (norm_nonneg _) k) (mul_nonneg zero_le_one (div_nonneg f.bound_nonneg (pow_nonneg hR.le _)))
        _ = f.bound / R ^ t := by rw [one_mul, pow_add]; field_simp [hR.ne']
    calc
      ‖∑' k : ℕ, (((k + t).choose t : ℕ) : Comp w) * f.coeff (k + t) * z₀ ^ k‖ * R ^ t
        ≤ (f.bound / R ^ t) * R ^ t := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR.le t)
      _ = f.bound := div_mul_cancel₀ _ (pow_ne_zero t hR.ne')
  tendsto_zero := by
    have hR : 0 < R := lt_of_le_of_lt hr0 hrR
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp f.tendsto_zero) (ε / 2) (half_pos hε)
    refine ⟨N, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le t))]
    have h1 : ‖∑' k : ℕ, (((k + t).choose t : ℕ) : Comp w) * f.coeff (k + t) * z₀ ^ k‖ ≤
        (ε / 2) / R ^ t := by
      refine norm_tsum_le w (div_nonneg (half_pos hε).le (pow_nonneg hR.le t))
        (f.summable_shift_coeff w hr0 hrR hz₀ t) fun k => ?_
      have hkt : N ≤ k + t := by omega
      have hfkt := hN (k + t) hkt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _))] at hfkt
      rw [norm_mul, norm_mul, norm_pow]
      have hch : ‖(((k + t).choose t : ℕ) : Comp w)‖ ≤ 1 := norm_natCast_le_one w _
      have hfc : ‖f.coeff (k + t)‖ ≤ (ε / 2) / R ^ (k + t) := by
        rw [le_div_iff₀ (pow_pos hR _)]; exact le_of_lt hfkt
      have hz : ‖z₀‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg _) (hz₀.trans hrR.le) k
      calc
        ‖(((k + t).choose t : ℕ) : Comp w)‖ * ‖f.coeff (k + t)‖ * ‖z₀‖ ^ k
          ≤ 1 * ((ε / 2) / R ^ (k + t)) * R ^ k := by
            exact mul_le_mul (mul_le_mul hch hfc (norm_nonneg _) zero_le_one) hz
              (pow_nonneg (norm_nonneg _) k) (mul_nonneg zero_le_one (div_nonneg (half_pos hε).le (pow_nonneg hR.le _)))
        _ = (ε / 2) / R ^ t := by rw [one_mul, pow_add]; field_simp [hR.ne']
    calc
      ‖∑' k : ℕ, (((k + t).choose t : ℕ) : Comp w) * f.coeff (k + t) * z₀ ^ k‖ * R ^ t
        ≤ ((ε / 2) / R ^ t) * R ^ t := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR.le t)
      _ = ε / 2 := div_mul_cancel₀ _ (pow_ne_zero t hR.ne')
      _ < ε := half_lt_self hε

private lemma ConvergentPS.eval_shift {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (f : ConvergentPS w R) {z₀ u : Comp w} (hz₀ : ‖z₀‖ ≤ r) (hu : ‖u‖ ≤ r) :
    (f.shift w hr0 hrR z₀ hz₀).eval w u = f.eval w (z₀ + u) := by
  have hR : 0 < R := lt_of_le_of_lt hr0 hrR
  have hzu : ‖z₀ + u‖ ≤ r := (norm_add_le_max w z₀ u).trans (max_le hz₀ hu)
  have hsum_f := f.summable_eval w (hzu.trans hrR.le)
  have hsum_s := (f.shift w hr0 hrR z₀ hz₀).summable_eval w (hu.trans hrR.le)
  -- Compare partial sums up to `N`:
  let S_f (N : ℕ) : Comp w := ∑ n ∈ Finset.range N, f.coeff n * (z₀ + u) ^ n
  let S_s (N : ℕ) : Comp w := ∑ t ∈ Finset.range N, (f.shift w hr0 hrR z₀ hz₀).coeff t * u ^ t
  have ht_f : Tendsto S_f atTop (𝓝 (f.eval w (z₀ + u))) := hsum_f.hasSum.tendsto_sum_nat
  have ht_s : Tendsto S_s atTop (𝓝 ((f.shift w hr0 hrR z₀ hz₀).eval w u)) := hsum_s.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun N => S_s N - S_f N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ N : ℕ, ‖S_s N - S_f N‖ ≤ f.bound * (r / R) ^ N := by
      intro N
      have hSf : S_f N = ∑ t ∈ Finset.range N,
          (∑ k ∈ Finset.range (N - t), (((k + t).choose t : ℕ) : Comp w) * f.coeff (k + t) * z₀ ^ k) * u ^ t := by
        dsimp only [S_f]
        have hbin : ∀ n : ℕ, f.coeff n * (z₀ + u) ^ n =
            ∑ t ∈ Finset.range (n + 1), (((n.choose t : ℕ) : Comp w) * f.coeff n * z₀ ^ (n - t)) * u ^ t := by
          intro n
          rw [add_comm z₀ u, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp_rw [hbin]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 - p.2⟩ : Sigma fun _ : ℕ => ℕ)) ?_ ?_ ?_ ?_
        · intro ⟨n, t⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega
        · intro ⟨n₁, t₁⟩ hp₁ ⟨n₂, t₂⟩ hp₂ h
          simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          have ht : t₁ = t₂ := h.1
          have hn : n₁ = n₂ := by omega
          subst hn; subst ht; rfl
        · intro ⟨t, k⟩ htk
          simp only [Finset.mem_sigma, Finset.mem_range] at htk
          refine ⟨⟨k + t, t⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · simp
        · intro ⟨n, t⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          have hnt : n - t + t = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp hp.2)
          simp only [hnt]
      have hsub : S_s N - S_f N = ∑ t ∈ Finset.range N,
          (∑' k : ℕ, (((k + (N - t) + t).choose t : ℕ) : Comp w) *
            f.coeff (k + (N - t) + t) * z₀ ^ (k + (N - t))) * u ^ t := by
        rw [hSf, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [← sub_mul]
        congr 1
        dsimp only [ConvergentPS.shift]
        have hsum_t := f.summable_shift_coeff w hr0 hrR hz₀ t
        have hsplit := hsum_t.sum_add_tsum_nat_add (N - t)
        exact (eq_sub_of_add_eq' hsplit).symm
      rw [hsub]
      refine norm_finset_sum_le w _ _ (mul_nonneg f.bound_nonneg (pow_nonneg (div_nonneg hr0 hR.le) N)) fun t ht => ?_
      have htN : t < N := Finset.mem_range.mp ht
      rw [norm_mul, norm_pow]
      have htail_sum : Summable (fun k : ℕ => (((k + (N - t) + t).choose t : ℕ) : Comp w) *
          f.coeff (k + (N - t) + t) * z₀ ^ (k + (N - t))) :=
        (f.summable_shift_coeff w hr0 hrR hz₀ t).comp_injective (add_left_injective (N - t))
      have htail_le : ‖∑' k : ℕ, (((k + (N - t) + t).choose t : ℕ) : Comp w) *
          f.coeff (k + (N - t) + t) * z₀ ^ (k + (N - t))‖ ≤ (f.bound / R ^ N) * r ^ (N - t) := by
        refine norm_tsum_le w (mul_nonneg (div_nonneg f.bound_nonneg (pow_nonneg hR.le N)) (pow_nonneg hr0 _))
          htail_sum fun k => ?_
        rw [norm_mul, norm_mul, norm_pow]
        have hch : ‖(((k + (N - t) + t).choose t : ℕ) : Comp w)‖ ≤ 1 := norm_natCast_le_one w _
        have hidx : k + (N - t) + t = k + N := by omega
        have hfc : ‖f.coeff (k + (N - t) + t)‖ ≤ f.bound / R ^ (k + N) := by
          rw [hidx, le_div_iff₀ (pow_pos hR _)]; exact f.coeff_le (k + N)
        have hz : ‖z₀‖ ^ (k + (N - t)) ≤ R ^ k * r ^ (N - t) := by
          rw [pow_add]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hz₀.trans hrR.le) k)
            (pow_le_pow_left₀ (norm_nonneg _) hz₀ (N - t)) (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR.le k)
        calc
          ‖(((k + (N - t) + t).choose t : ℕ) : Comp w)‖ * ‖f.coeff (k + (N - t) + t)‖ * ‖z₀‖ ^ (k + (N - t))
            ≤ 1 * (f.bound / R ^ (k + N)) * (R ^ k * r ^ (N - t)) := by
              exact mul_le_mul (mul_le_mul hch hfc (norm_nonneg _) zero_le_one) hz
                (pow_nonneg (norm_nonneg _) _) (mul_nonneg zero_le_one (div_nonneg f.bound_nonneg (pow_nonneg hR.le _)))
          _ = (f.bound / R ^ N) * r ^ (N - t) := by
              rw [one_mul, pow_add]; field_simp [hR.ne']
      calc
        ‖∑' k : ℕ, (((k + (N - t) + t).choose t : ℕ) : Comp w) *
            f.coeff (k + (N - t) + t) * z₀ ^ (k + (N - t))‖ * ‖u‖ ^ t
          ≤ ((f.bound / R ^ N) * r ^ (N - t)) * r ^ t :=
            mul_le_mul htail_le (pow_le_pow_left₀ (norm_nonneg _) hu t) (pow_nonneg (norm_nonneg _) t)
              (mul_nonneg (div_nonneg f.bound_nonneg (pow_nonneg hR.le N)) (pow_nonneg hr0 _))
        _ = f.bound * (r / R) ^ N := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel htN.le, div_pow]
            field_simp [hR.ne']
    refine squeeze_zero (fun N => norm_nonneg _) hbd ?_
    have hrR_lt : r / R < 1 := (div_lt_one hR).mpr hrR
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0 hR.le) hrR_lt).const_mul f.bound
  exact sub_eq_zero.mp (tendsto_nhds_unique (ht_s.sub ht_f) hdiff)

private lemma ConvergentPS.eval_zero {R : ℝ} (f : ConvergentPS w R) :
    f.eval w 0 = f.coeff 0 := by
  unfold ConvergentPS.eval
  rw [tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

private lemma ConvergentPS.coeff_eq_zero_of_eval_eq_zero {R r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (f : ConvergentPS w R) (hzero : ∀ u : Comp w, ‖u‖ ≤ r → f.eval w u = 0) :
    ∀ t : ℕ, f.coeff t = 0 := by
  have hR : 0 < R := lt_trans hr0 hrR
  intro t
  induction t generalizing f with
  | zero =>
    have h0 := hzero 0 (by simpa using hr0.le)
    rwa [f.eval_zero w] at h0
  | succ t ih =>
    have h0 : f.coeff 0 = 0 := by
      have h := hzero 0 (by simpa using hr0.le)
      rwa [f.eval_zero w] at h
    -- Shift coefficients down by 1: `g.coeff k = f.coeff (k + 1)`
    let g : ConvergentPS w R := {
      coeff := fun k => f.coeff (k + 1)
      bound := f.bound / R
      bound_nonneg := div_nonneg f.bound_nonneg hR.le
      coeff_le := fun k => by
        rw [le_div_iff₀ hR, mul_assoc, ← pow_succ]
        exact f.coeff_le (k + 1)
      tendsto_zero := by
        have ht := (tendsto_add_atTop_iff_nat 1).mpr f.tendsto_zero
        have ht' := ht.div_const R
        rw [zero_div] at ht'
        refine ht'.congr fun k => ?_
        rw [pow_succ]; field_simp [hR.ne']
    }
    have hfg : ∀ u : Comp w, ‖u‖ ≤ r → f.eval w u = u * g.eval w u := by
      intro u hu
      have hsf := f.summable_eval w (hu.trans hrR.le)
      have hsg := g.summable_eval w (hu.trans hrR.le)
      rw [ConvergentPS.eval, ConvergentPS.eval, hsf.tsum_eq_zero_add, h0, zero_mul, zero_add,
        ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      dsimp only [g]; rw [pow_succ]; ring
    have hg_ne : ∀ u : Comp w, u ≠ 0 → ‖u‖ ≤ r → g.eval w u = 0 := by
      intro u hu0 hu
      have h := hzero u hu
      rw [hfg u hu] at h
      exact (mul_eq_zero.mp h).resolve_left hu0
    have hg_zero : g.eval w 0 = 0 := by
      -- For `u = (p : Comp w)^m`, `‖u‖ → 0` and `g.eval u - g.coeff 0 = u * tail → 0`
      have hg_diff : ∀ u : Comp w, ‖u‖ ≤ r → ‖g.eval w u - g.coeff 0‖ ≤ (g.bound / R) * ‖u‖ := by
        intro u hu
        have hsg := g.summable_eval w (hu.trans hrR.le)
        rw [ConvergentPS.eval, hsg.tsum_eq_zero_add, pow_zero, mul_one, add_sub_cancel_left]
        have hst : Summable (fun k : ℕ => g.coeff (k + 1) * u ^ (k + 1)) :=
          hsg.comp_injective Nat.succ_injective
        refine norm_tsum_le w (mul_nonneg (div_nonneg g.bound_nonneg hR.le) (norm_nonneg u)) hst fun k => ?_
        rw [norm_mul, pow_succ, norm_mul, norm_pow]
        have hgc : ‖g.coeff (k + 1)‖ ≤ g.bound / R ^ (k + 1) := by
          rw [le_div_iff₀ (pow_pos hR _)]; exact g.coeff_le (k + 1)
        have huk : ‖u‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg _) (hu.trans hrR.le) k
        calc
          ‖g.coeff (k + 1)‖ * (‖u‖ ^ k * ‖u‖)
            ≤ (g.bound / R ^ (k + 1)) * (R ^ k * ‖u‖) :=
              mul_le_mul hgc (mul_le_mul_of_nonneg_right huk (norm_nonneg u))
                (mul_nonneg (pow_nonneg (norm_nonneg u) k) (norm_nonneg u))
                (div_nonneg g.bound_nonneg (pow_nonneg hR.le _))
          _ = (g.bound / R) * ‖u‖ := by rw [pow_succ]; field_simp [hR.ne']
      by_contra hne
      rw [g.eval_zero w] at hne
      have hpos : 0 < ‖g.coeff 0‖ := norm_pos_iff.mpr hne
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : Comp w)) (norm_prime_lt_one w)
      have hε : 0 < min r (‖g.coeff 0‖ / (g.bound / R + 1)) :=
        lt_min hr0 (div_pos hpos (by linarith [div_nonneg g.bound_nonneg hR.le]))
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const hε)
      let u : Comp w := (p : Comp w) ^ m
      have hu_norm : ‖u‖ < min r (‖g.coeff 0‖ / (g.bound / R + 1)) := by
        simpa [u, norm_pow] using hm m le_rfl
      have hu_le_r : ‖u‖ ≤ r := le_of_lt (lt_of_lt_of_le hu_norm (min_le_left _ _))
      have hu_ne : u ≠ 0 := pow_ne_zero m (norm_pos_iff.mp (norm_prime_pos w))
      have hgu0 := hg_ne u hu_ne hu_le_r
      have hbd := hg_diff u hu_le_r
      rw [hgu0, zero_sub, norm_neg] at hbd
      have hlt : (g.bound / R) * ‖u‖ < ‖g.coeff 0‖ := by
        have hu2 : ‖u‖ < ‖g.coeff 0‖ / (g.bound / R + 1) :=
          lt_of_lt_of_le hu_norm (min_le_right _ _)
        have hden : 0 < g.bound / R + 1 := by linarith [div_nonneg g.bound_nonneg hR.le]
        have hmul : (g.bound / R + 1) * ‖u‖ < ‖g.coeff 0‖ := (lt_div_iff₀' hden).mp hu2
        nlinarith [norm_nonneg u]
      linarith
    have hg_all : ∀ u : Comp w, ‖u‖ ≤ r → g.eval w u = 0 := by
      intro u hu
      by_cases hu0 : u = 0
      · rw [hu0]; exact hg_zero
      · exact hg_ne u hu0 hu
    exact ih g hg_all

/-- If `f.eval z = (z - z₀) * g.eval z` on `‖z‖ ≤ r`, then the Taylor coefficients at `z₁`
satisfy `(shift f z₁).coeff 0 = (z₁ - z₀) * (shift g z₁).coeff 0` and
`(shift f z₁).coeff (t + 1) = (z₁ - z₀) * (shift g z₁).coeff (t + 1) + (shift g z₁).coeff t`. -/
private lemma ConvergentPS.factor_shift_coeff {R r : ℝ} (hr0 : 0 < r) (hrR : r < R)
    (f g : ConvergentPS w R) {z₀ z₁ : Comp w} (hz₁ : ‖z₁‖ ≤ r)
    (hfg : ∀ z : Comp w, ‖z‖ ≤ r → f.eval w z = (z - z₀) * g.eval w z) :
    (f.shift w hr0.le hrR z₁ hz₁).coeff 0 =
      (z₁ - z₀) * (g.shift w hr0.le hrR z₁ hz₁).coeff 0 ∧
    ∀ t : ℕ, (f.shift w hr0.le hrR z₁ hz₁).coeff (t + 1) =
      (z₁ - z₀) * (g.shift w hr0.le hrR z₁ hz₁).coeff (t + 1) +
        (g.shift w hr0.le hrR z₁ hz₁).coeff t := by
  have hR : 0 < R := lt_trans hr0 hrR
  let sf := f.shift w hr0.le hrR z₁ hz₁
  let sg := g.shift w hr0.le hrR z₁ hz₁
  -- Build the difference power series `D(u) = sf(u) - (z₁ - z₀) * sg(u) - u * sg(u)`
  let D_coeff : ℕ → Comp w
    | 0 => sf.coeff 0 - (z₁ - z₀) * sg.coeff 0
    | t + 1 => sf.coeff (t + 1) - (z₁ - z₀) * sg.coeff (t + 1) - sg.coeff t
  let C_D : ℝ := max sf.bound (max (‖z₁ - z₀‖ * sg.bound) (R * sg.bound))
  have hCD0 : 0 ≤ C_D := le_max_of_le_left sf.bound_nonneg
  have hD_le : ∀ t, ‖D_coeff t‖ * R ^ t ≤ C_D := by
    intro t
    cases t with
    | zero =>
      simp only [D_coeff, pow_zero, mul_one]
      refine (norm_sub_le_max w _ _).trans (max_le ?_ ?_)
      · exact (by simpa using sf.coeff_le 0 : ‖sf.coeff 0‖ ≤ sf.bound).trans (le_max_left _ _)
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (by simpa using sg.coeff_le 0 : ‖sg.coeff 0‖ ≤ sg.bound)
          (norm_nonneg _)).trans (le_max_of_le_right (le_max_left _ _))
    | succ t =>
      simp only [D_coeff]
      have h1 : ‖sf.coeff (t + 1) - (z₁ - z₀) * sg.coeff (t + 1) - sg.coeff t‖ ≤
          max (max ‖sf.coeff (t + 1)‖ ‖(z₁ - z₀) * sg.coeff (t + 1)‖) ‖sg.coeff t‖ :=
        (norm_sub_le_max w _ _).trans (max_le_max_right _ (norm_sub_le_max w _ _))
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR.le (t + 1))
      refine h2.trans ?_
      rw [max_mul_of_nonneg _ _ (pow_nonneg hR.le _), max_mul_of_nonneg _ _ (pow_nonneg hR.le _)]
      refine max_le (max_le ?_ ?_) ?_
      · exact (sf.coeff_le (t + 1)).trans (le_max_left _ _)
      · rw [norm_mul, mul_assoc]
        exact (mul_le_mul_of_nonneg_left (sg.coeff_le (t + 1)) (norm_nonneg _)).trans
          (le_max_of_le_right (le_max_left _ _))
      · rw [pow_succ, ← mul_assoc, mul_comm (‖sg.coeff t‖ * R ^ t) R]
        exact (mul_le_mul_of_nonneg_left (sg.coeff_le t) hR.le).trans
          (le_max_of_le_right (le_max_right _ _))
  have hD_tendsto : Tendsto (fun t => ‖D_coeff t‖ * R ^ t) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero
      (g := fun t => ‖sf.coeff (t + 1)‖ * R ^ (t + 1) + ‖z₁ - z₀‖ * (‖sg.coeff (t + 1)‖ * R ^ (t + 1)) +
        R * (‖sg.coeff t‖ * R ^ t))
      (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)) (fun t => ?_) ?_
    · show ‖D_coeff (t + 1)‖ * R ^ (t + 1) ≤
        ‖sf.coeff (t + 1)‖ * R ^ (t + 1) + ‖z₁ - z₀‖ * (‖sg.coeff (t + 1)‖ * R ^ (t + 1)) +
          R * (‖sg.coeff t‖ * R ^ t)
      have h1 : ‖D_coeff (t + 1)‖ ≤
          ‖sf.coeff (t + 1)‖ + ‖z₁ - z₀‖ * ‖sg.coeff (t + 1)‖ + ‖sg.coeff t‖ := by
        dsimp only [D_coeff]
        have ha := norm_sub_le (sf.coeff (t + 1) - (z₁ - z₀) * sg.coeff (t + 1)) (sg.coeff t)
        have hb := norm_sub_le (sf.coeff (t + 1)) ((z₁ - z₀) * sg.coeff (t + 1))
        rw [norm_mul] at hb
        linarith
      calc
        ‖D_coeff (t + 1)‖ * R ^ (t + 1)
          ≤ (‖sf.coeff (t + 1)‖ + ‖z₁ - z₀‖ * ‖sg.coeff (t + 1)‖ + ‖sg.coeff t‖) * R ^ (t + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hR.le _)
        _ = ‖sf.coeff (t + 1)‖ * R ^ (t + 1) + ‖z₁ - z₀‖ * (‖sg.coeff (t + 1)‖ * R ^ (t + 1)) +
              R * (‖sg.coeff t‖ * R ^ t) := by rw [pow_succ]; ring
    · have h1 := (tendsto_add_atTop_iff_nat 1).mpr sf.tendsto_zero
      have h2 := ((tendsto_add_atTop_iff_nat 1).mpr sg.tendsto_zero).const_mul ‖z₁ - z₀‖
      have h3 := sg.tendsto_zero.const_mul R
      simpa using (h1.add h2).add h3
  let D : ConvergentPS w R := ⟨D_coeff, C_D, hCD0, hD_le, hD_tendsto⟩
  have hD_eval : ∀ u : Comp w, ‖u‖ ≤ r → D.eval w u = 0 := by
    intro u hu
    have hzu : ‖z₁ + u‖ ≤ r := (norm_add_le_max w z₁ u).trans (max_le hz₁ hu)
    have heq : sf.eval w u = ((z₁ - z₀) + u) * sg.eval w u := by
      rw [ConvergentPS.eval_shift w hr0.le hrR f hz₁ hu,
        ConvergentPS.eval_shift w hr0.le hrR g hz₁ hu, hfg (z₁ + u) hzu]
      ring
    have hsf := sf.summable_eval w (hu.trans hrR.le)
    have hsg := sg.summable_eval w (hu.trans hrR.le)
    have hD_sum := D.summable_eval w (hu.trans hrR.le)
    have hsplit : D.eval w u = sf.eval w u - (z₁ - z₀) * sg.eval w u - u * sg.eval w u := by
      rw [ConvergentPS.eval, ConvergentPS.eval, ConvergentPS.eval,
        hD_sum.tsum_eq_zero_add, hsf.tsum_eq_zero_add, ← tsum_mul_left, ← tsum_mul_left,
        (hsg.mul_left (z₁ - z₀)).tsum_eq_zero_add]
      have h1 : Summable (fun t : ℕ => sf.coeff (t + 1) * u ^ (t + 1)) :=
        hsf.comp_injective Nat.succ_injective
      have h2 : Summable (fun t : ℕ => (z₁ - z₀) * (sg.coeff (t + 1) * u ^ (t + 1))) :=
        (hsg.mul_left (z₁ - z₀)).comp_injective Nat.succ_injective
      have h3 : Summable (fun t : ℕ => u * (sg.coeff t * u ^ t)) := hsg.mul_left u
      have htsum : ∑' t : ℕ, D.coeff (t + 1) * u ^ (t + 1) =
          (∑' t : ℕ, sf.coeff (t + 1) * u ^ (t + 1)) -
          (∑' t : ℕ, (z₁ - z₀) * (sg.coeff (t + 1) * u ^ (t + 1))) -
          (∑' t : ℕ, u * (sg.coeff t * u ^ t)) := by
        rw [← h1.tsum_sub h2, ← (h1.sub h2).tsum_sub h3]
        refine tsum_congr fun t => ?_
        dsimp only [D, D_coeff]
        rw [pow_succ]; ring
      rw [htsum]
      dsimp only [D, D_coeff]
      simp only [pow_zero, mul_one]
      ring
    rw [hsplit, heq]; ring
  have hD0 := D.coeff_eq_zero_of_eval_eq_zero w hr0 hrR hD_eval
  refine ⟨sub_eq_zero.mp (hD0 0), fun t => ?_⟩
  have ht := hD0 (t + 1)
  dsimp only [D, D_coeff] at ht
  linear_combination ht

/-- Multi-root $p$-adic Schwarz Lemma: if `f : ConvergentPS w R` (`1 < R`) vanishes to order `T`
at `h` distinct points `z : Fin h → Comp w` with `‖z i‖ ≤ 1`, then for every `u` with `‖u‖ ≤ 1`,
`‖f.eval w u‖ ≤ f.bound / R ^ (h * T)`. -/
private lemma ConvergentPS.schwarz_multi {R : ℝ} (hR1 : 1 < R)
    (f : ConvergentPS w R) (h T : ℕ) (z : Fin h → Comp w)
    (hz_inj : Function.Injective z) (hz_norm : ∀ i, ‖z i‖ ≤ 1)
    (hvanish : ∀ (i : Fin h) (t : ℕ), t < T →
      (f.shift w zero_le_one hR1 (z i) (hz_norm i)).coeff t = 0) :
    ∀ u : Comp w, ‖u‖ ≤ 1 → ‖f.eval w u‖ ≤ f.bound / R ^ (h * T) := by
  have hR : 0 < R := lt_trans zero_lt_one hR1
  -- Stronger inductive statement over `h` and `T`: there exists `g` with `g.bound = f.bound / R^(h*T)`
  -- and `∀ u, ‖u‖ ≤ 1 → ‖f.eval u‖ ≤ g.bound` (in fact `f.eval u = Q(u) * g.eval u` where `‖Q(u)‖ ≤ 1`).
  suffices hmain : ∀ (k : ℕ) (pts : Fin k → Comp w),
      Function.Injective pts → ∀ (hpts : ∀ i, ‖pts i‖ ≤ 1) (f : ConvergentPS w R),
      (∀ (i : Fin k) (t : ℕ), t < T →
        (f.shift w zero_le_one hR1 (pts i) (hpts i)).coeff t = 0) →
      ∃ g : ConvergentPS w R, g.bound = f.bound / R ^ (k * T) ∧
        ∀ u : Comp w, ‖u‖ ≤ 1 → ‖f.eval w u‖ ≤ ‖g.eval w u‖ by
    obtain ⟨g, hgb, hfg⟩ := hmain h z hz_inj hz_norm f hvanish
    intro u hu
    calc
      ‖f.eval w u‖ ≤ ‖g.eval w u‖ := hfg u hu
      _ ≤ g.bound := g.norm_eval_le w (hu.trans hR1.le)
      _ = f.bound / R ^ (h * T) := hgb
  intro k
  induction k with
  | zero =>
    intro pts _ _ f _
    exact ⟨f, by simp, fun _ _ => le_rfl⟩
  | succ k ih =>
    intro pts hpts_inj hpts_norm f hvan
    -- First peel `T` copies of `(u - pts 0)` from `f`!
    have hpeel : ∀ (m : ℕ) (f₀ : ConvergentPS w R),
        (∀ t < m, (f₀.shift w zero_le_one hR1 (pts 0) (hpts_norm 0)).coeff t = 0) →
        (∀ (i : Fin k) (t : ℕ), t < T →
          (f₀.shift w zero_le_one hR1 (pts i.succ) (hpts_norm i.succ)).coeff t = 0) →
        ∃ g₀ : ConvergentPS w R, g₀.bound = f₀.bound / R ^ m ∧
          (∀ u : Comp w, ‖u‖ ≤ 1 → ‖f₀.eval w u‖ ≤ ‖g₀.eval w u‖) ∧
          (∀ (i : Fin k) (t : ℕ), t < T →
            (g₀.shift w zero_le_one hR1 (pts i.succ) (hpts_norm i.succ)).coeff t = 0) := by
      intro m
      induction m with
      | zero =>
        intro f₀ _ hrest
        exact ⟨f₀, by simp, fun _ _ => le_rfl, hrest⟩
      | succ m ihm =>
        intro f₀ hm0 hrest
        have hroot : f₀.eval w (pts 0) = 0 := by
          have h0 := hm0 0 (Nat.zero_lt_succ m)
          have hev := f₀.eval_shift w zero_le_one hR1 (hpts_norm 0) (by simp : ‖(0 : Comp w)‖ ≤ 1)
          rw [add_zero, ConvergentPS.eval_zero w] at hev
          rw [← hev, h0]
        obtain ⟨f₁, hf₁_bd, hf₁_eq, _⟩ := f₀.factor_root w zero_le_one hR1 (hpts_norm 0) hroot
        have hm1 : ∀ t < m, (f₁.shift w zero_le_one hR1 (pts 0) (hpts_norm 0)).coeff t = 0 := by
          intro t ht
          have hsc := (f₀.factor_shift_coeff w zero_lt_one hR1 f₁ (hpts_norm 0) hf₁_eq).2 t
          rw [sub_self, zero_mul, zero_add] at hsc
          rw [← hsc]
          exact hm0 (t + 1) (Nat.succ_lt_succ ht)
        have hrest1 : ∀ (i : Fin k) (t : ℕ), t < T →
            (f₁.shift w zero_le_one hR1 (pts i.succ) (hpts_norm i.succ)).coeff t = 0 := by
          intro i t ht
          have hne : pts i.succ - pts 0 ≠ 0 :=
            sub_ne_zero.mpr (fun heq => Fin.succ_ne_zero i (hpts_inj heq))
          have hsc := f₀.factor_shift_coeff w zero_lt_one hR1 f₁ (hpts_norm i.succ) hf₁_eq
          induction t with
          | zero =>
            have h0 := hsc.1
            rw [hrest i 0 ht] at h0
            exact (mul_eq_zero.mp h0.symm).resolve_left hne
          | succ t iht =>
            have hprev := iht (Nat.lt_of_succ_lt ht)
            have hstep := hsc.2 t
            rw [hrest i (t + 1) ht, hprev, add_zero] at hstep
            exact (mul_eq_zero.mp hstep.symm).resolve_left hne
        obtain ⟨g₀, hg₀_bd, hg₀_le, hg₀_rest⟩ := ihm f₁ hm1 hrest1
        refine ⟨g₀, ?_, ?_, hg₀_rest⟩
        · rw [hg₀_bd, hf₁_bd, div_div, pow_succ']
        · intro u hu
          calc
            ‖f₀.eval w u‖ = ‖(u - pts 0) * f₁.eval w u‖ := by rw [hf₁_eq u hu]
            _ = ‖u - pts 0‖ * ‖f₁.eval w u‖ := norm_mul _ _
            _ ≤ 1 * ‖f₁.eval w u‖ := by
                have hdiff : ‖u - pts 0‖ ≤ 1 := (norm_sub_le_max w u (pts 0)).trans (max_le hu (hpts_norm 0))
                exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
            _ = ‖f₁.eval w u‖ := one_mul _
            _ ≤ ‖g₀.eval w u‖ := hg₀_le u hu
    obtain ⟨g₀, hg₀_bd, hg₀_le, hg₀_rest⟩ :=
      hpeel T f (fun t ht => hvan 0 t ht) (fun i t ht => hvan i.succ t ht)
    obtain ⟨g, hg_bd, hg_le⟩ :=
      ih (fun i => pts i.succ) (hpts_inj.comp (Fin.succ_injective k))
        (fun i => hpts_norm i.succ) g₀ hg₀_rest
    refine ⟨g, ?_, fun u hu => (hg₀_le u hu).trans (hg_le u hu)⟩
    rw [hg_bd, hg₀_bd, div_div, ← pow_add]
    congr 2
    ring

/-! ### Multiplicativity of `padicLog1`, `padicExp (padicLog1 z) = 1 + z`, and `localLog` -/

private lemma norm_poly_mul_coeff_le {P Q : Polynomial (Comp w)} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP : ∀ k, ‖P.coeff k‖ ≤ C₁) (hQ : ∀ k, ‖Q.coeff k‖ ≤ C₂) (k : ℕ) :
    ‖(P * Q).coeff k‖ ≤ C₁ * C₂ := by
  rw [Polynomial.coeff_mul]
  refine norm_finset_sum_le w _ _ (mul_nonneg hC₁ hC₂) fun ab _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hP ab.1) (hQ ab.2) (norm_nonneg _) hC₁

private lemma norm_poly_pow_coeff_le {P : Polynomial (Comp w)}
    (hP : ∀ k, ‖P.coeff k‖ ≤ 1) (m k : ℕ) : ‖(P ^ m).coeff k‖ ≤ 1 := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ]
    simpa using norm_poly_mul_coeff_le w zero_le_one zero_le_one ih hP k

private lemma norm_poly_comp_coeff_le {P Q : Polynomial (Comp w)} {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ k, ‖P.coeff k‖ ≤ C) (hQ : ∀ k, ‖Q.coeff k‖ ≤ 1) (k : ℕ) :
    ‖(P.comp Q).coeff k‖ ≤ C := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  refine norm_finset_sum_le w _ _ hC fun i _ => ?_
  rw [Polynomial.coeff_C_mul, norm_mul]
  simpa using mul_le_mul (hP i) (norm_poly_pow_coeff_le w hQ i k) (norm_nonneg _) hC

private lemma padicLog1_mul {x y : Comp w} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    padicLog1 w (x + y + x * y) = padicLog1 w x + padicLog1 w y := by
  have := charZero_comp w
  let r : ℝ := max ‖x‖ ‖y‖
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg x)
  have hr1 : r < 1 := max_lt hx hy
  have hx_le : ‖x‖ ≤ r := le_max_left _ _
  have hy_le : ‖y‖ ≤ r := le_max_right _ _
  have h1y : ‖(1 : Comp w) + y‖ ≤ 1 := (norm_add_le_max w 1 y).trans (max_le (by simp) hy.le)
  have hxy_lt : ‖x + y + x * y‖ < 1 := by
    have h1 : ‖x * y‖ < 1 := by
      rw [norm_mul]
      calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy.le (norm_nonneg x)
        _ = ‖x‖ := mul_one _
        _ < 1 := hx
    exact (norm_add_le_max w _ _).trans_lt (max_lt ((norm_add_le_max w x y).trans_lt (max_lt hx hy)) h1)
  obtain ⟨D, hD⟩ := exists_nat_norm_inv_le w
  let L_poly (N : ℕ) : Polynomial (Comp w) :=
    ∑ k ∈ Finset.range N, Polynomial.C ((-1 : Comp w) ^ k / ((k + 1 : ℕ) : Comp w)) * Polynomial.X ^ (k + 1)
  have hL_eval : ∀ (N : ℕ) (z : Comp w), (L_poly N).eval z =
      ∑ k ∈ Finset.range N, (-1 : Comp w) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : Comp w) := by
    intro N z
    simp only [L_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hL_deriv : ∀ N : ℕ, (1 + Polynomial.X) * Polynomial.derivative (L_poly N) =
      1 - (-Polynomial.X) ^ N := by
    intro N
    have hd : Polynomial.derivative (L_poly N) =
        ∑ k ∈ Finset.range N, (-Polynomial.X) ^ k := by
      dsimp only [L_poly]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.derivative_C_mul_X_pow]
      have hk0 : ((k + 1 : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hsimp : (-1 : Comp w) ^ k / ((k + 1 : ℕ) : Comp w) * ((k + 1 : ℕ) : Comp w) =
          (-1 : Comp w) ^ k := div_mul_cancel₀ _ hk0
      simp only [Nat.add_sub_cancel, hsimp]
      have hneg : (-Polynomial.X : Polynomial (Comp w)) ^ k =
          Polynomial.C ((-1 : Comp w) ^ k) * Polynomial.X ^ k := by
        rw [show (-Polynomial.X : Polynomial (Comp w)) = Polynomial.C (-1 : Comp w) * Polynomial.X by simp,
          mul_pow, Polynomial.C_pow]
      rw [hneg]
    rw [hd, Finset.mul_sum]
    have htele : ∀ k : ℕ, (1 + (Polynomial.X : Polynomial (Comp w))) * (-Polynomial.X) ^ k =
        (-Polynomial.X) ^ k - (-Polynomial.X) ^ (k + 1) := by
      intro k; rw [pow_succ]; ring
    simp_rw [htele]
    simpa [pow_zero] using Finset.sum_range_sub' (fun k => (-(Polynomial.X : Polynomial (Comp w))) ^ k) N
  have hdiff_zero : Tendsto (fun N => (L_poly N).eval (x + y + x * y) - (L_poly N).eval x - (L_poly N).eval y)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ N : ℕ, 1 ≤ N →
        ‖(L_poly N).eval (x + y + x * y) - (L_poly N).eval x - (L_poly N).eval y‖ ≤
          (N : ℝ) ^ D * r ^ N := by
      intro N hN1
      let u : Polynomial (Comp w) := Polynomial.C y + Polynomial.C (1 + y) * Polynomial.X
      let P : Polynomial (Comp w) := (L_poly N).comp u - L_poly N - Polynomial.C ((L_poly N).eval y)
      have hPeval : P.eval x = (L_poly N).eval (x + y + x * y) - (L_poly N).eval x - (L_poly N).eval y := by
        simp only [P, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_C, u,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
        rw [show y + (1 + y) * x = x + y + x * y by ring]
      have hP0 : P.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp only [P, u, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero]
        have hL0 : (L_poly N).eval 0 = 0 := by rw [hL_eval]; simp
        rw [hL0, sub_zero, sub_self]
      have hPderiv : (1 + Polynomial.X) * Polynomial.derivative P =
          (-Polynomial.X) ^ N - (-u) ^ N := by
        have h1u : (1 + Polynomial.X) * Polynomial.C (1 + y) = 1 + u := by
          dsimp only [u]; rw [map_add, map_one]; ring
        have hdu : Polynomial.derivative u = Polynomial.C (1 + y) := by
          simp [u]
        have hcomp_eq : (1 + u) * (Polynomial.derivative (L_poly N)).comp u = 1 - (-u) ^ N := by
          have := congrArg (fun q => q.comp u) (hL_deriv N)
          simpa [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
            Polynomial.pow_comp, Polynomial.neg_comp] using this
        have hdP : Polynomial.derivative P =
            (Polynomial.derivative (L_poly N)).comp u * Polynomial.C (1 + y) -
              Polynomial.derivative (L_poly N) := by
          simp only [P, Polynomial.derivative_sub, Polynomial.derivative_comp, hdu,
            Polynomial.derivative_C, sub_zero]
          ring
        rw [hdP, mul_sub, ← mul_assoc, mul_comm (1 + Polynomial.X), mul_assoc,
          h1u, mul_comm _ (1 + u), hcomp_eq, hL_deriv N]
        ring
      -- Bound every term `‖P.coeff k * x ^ k‖ ≤ N ^ D * r ^ N`!
      have hL_coeff_le : ∀ k, ‖(L_poly N).coeff k‖ ≤ (N : ℝ) ^ D := by
        intro k
        dsimp only [L_poly]
        rw [Polynomial.finsetSum_coeff]
        refine norm_finset_sum_le w _ _ (by positivity) fun i hi => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with hki
        · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
          have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
          exact (hD (i + 1) (Nat.succ_ne_zero i)).trans
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hiN) D)
        · simp
      have hu_coeff_le : ∀ k, ‖u.coeff k‖ ≤ 1 := by
        intro k
        dsimp only [u]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X]
        cases k with
        | zero => simp [hy.le]
        | succ k =>
          cases k with
          | zero => simp [h1y]
          | succ k => simp
      have hP_coeff_le_all : ∀ k, ‖P.coeff k‖ ≤ (N : ℝ) ^ D := by
        intro k
        have hcomp := norm_poly_comp_coeff_le w (by positivity) hL_coeff_le hu_coeff_le k
        have hLy : ‖(L_poly N).eval y‖ ≤ (N : ℝ) ^ D := by
          rw [hL_eval]
          refine norm_finset_sum_le w _ _ (by positivity) fun i hi => ?_
          rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
            div_eq_mul_inv]
          have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
          calc
            ‖y‖ ^ (i + 1) * ‖((i + 1 : ℕ) : Comp w)‖⁻¹
              ≤ 1 * (N : ℝ) ^ D :=
                mul_le_mul (pow_le_one₀ (norm_nonneg y) hy.le)
                  ((hD (i + 1) (Nat.succ_ne_zero i)).trans
                    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hiN) D))
                  (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
            _ = (N : ℝ) ^ D := one_mul _
        have hC_le : ‖(Polynomial.C ((L_poly N).eval y)).coeff k‖ ≤ (N : ℝ) ^ D := by
          rw [Polynomial.coeff_C]; split_ifs; exact hLy; simp
        dsimp only [P]
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
        exact (norm_sub_le_max w _ _).trans (max_le ((norm_sub_le_max w _ _).trans
          (max_le hcomp (hL_coeff_le k))) hC_le)
      -- For `k < N`, use the derivative recurrence to get `‖P.coeff (k + 1) * x ^ (k + 1)‖ ≤ N ^ D * r ^ N`!
      have hrec : ∀ k : ℕ, ((k + 1 : ℕ) : Comp w) * P.coeff (k + 1) + (k : Comp w) * P.coeff k =
          ((-Polynomial.X) ^ N - (-u) ^ N).coeff k := by
        intro k
        have hc := congrArg (fun q => q.coeff k) hPderiv
        cases k with
        | zero =>
          simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
            Polynomial.coeff_derivative, add_zero] at hc
          simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
          simpa using hc
        | succ k =>
          simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
            Polynomial.coeff_derivative] at hc
          simp only [Nat.cast_add, Nat.cast_one] at hc ⊢
          linear_combination hc
      have hbk : ∀ k < N, ‖((-Polynomial.X) ^ N - (-u) ^ N).coeff k‖ ≤ r ^ (N - k) := by
        intro k hkN
        have hX0 : ((-Polynomial.X : Polynomial (Comp w)) ^ N).coeff k = 0 := by
          rw [neg_eq_neg_one_mul, mul_pow, Polynomial.coeff_mul_X_pow']
          rw [if_neg (not_le.mpr hkN)]
        rw [Polynomial.coeff_sub, hX0, zero_sub, norm_neg]
        have huN : ((-u) ^ N).coeff k =
            (-1 : Comp w) ^ N * ((N.choose k : ℕ) : Comp w) * y ^ (N - k) * (1 + y) ^ k := by
          have hneg : (-u) ^ N = Polynomial.C ((-1 : Comp w) ^ N) * u ^ N := by
            rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]
          rw [hneg, Polynomial.coeff_C_mul]
          dsimp only [u]
          rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single k]
          · simp only [mul_pow, ← map_pow]
            have hre : Polynomial.C ((1 + y) ^ k) * Polynomial.X ^ k * Polynomial.C (y ^ (N - k)) *
                ((N.choose k : ℕ) : Polynomial (Comp w)) =
                Polynomial.C ((1 + y) ^ k * y ^ (N - k) * ((N.choose k : ℕ) : Comp w)) * Polynomial.X ^ k := by
              rw [← Polynomial.C_eq_natCast, map_mul, map_mul]; ring
            rw [hre, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
            ring
          · intro j hj hjk
            simp only [mul_pow, ← map_pow]
            have hre : Polynomial.C ((1 + y) ^ j) * Polynomial.X ^ j * Polynomial.C (y ^ (N - j)) *
                ((N.choose j : ℕ) : Polynomial (Comp w)) =
                Polynomial.C ((1 + y) ^ j * y ^ (N - j) * ((N.choose j : ℕ) : Comp w)) * Polynomial.X ^ j := by
              rw [← Polynomial.C_eq_natCast, map_mul, map_mul]; ring
            rw [hre, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hjk)]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkN)) hmem
        rw [huN, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_pow, norm_pow]
        calc
          ‖((N.choose k : ℕ) : Comp w)‖ * ‖y‖ ^ (N - k) * ‖1 + y‖ ^ k
            ≤ 1 * r ^ (N - k) * 1 := by
              exact mul_le_mul
                (mul_le_mul (norm_natCast_le_one w _) (pow_le_pow_left₀ (norm_nonneg y) hy_le _)
                  (pow_nonneg (norm_nonneg y) _) zero_le_one)
                (pow_le_one₀ (norm_nonneg _) h1y) (pow_nonneg (norm_nonneg _) _)
                (mul_nonneg zero_le_one (pow_nonneg hr0 _))
          _ = r ^ (N - k) := by ring
      have hP_small : ∀ k ≤ N, ‖(k : Comp w) * P.coeff k‖ ≤ r ^ (N - k + 1) ∨ k = 0 := by
        intro k
        induction k with
        | zero => intro _; exact Or.inr rfl
        | succ k ih =>
          intro hkN
          refine Or.inl ?_
          have h1 := hrec k
          have hsub : ((k + 1 : ℕ) : Comp w) * P.coeff (k + 1) =
              ((-Polynomial.X) ^ N - (-u) ^ N).coeff k - (k : Comp w) * P.coeff k := by
            linear_combination h1
          rw [hsub]
          refine (norm_sub_le_max w _ _).trans (max_le ?_ ?_)
          · have hidx : N - k = N - (k + 1) + 1 := by omega
            rw [← hidx]
            exact hbk k (by omega)
          · rcases ih (by omega) with hprev | hk0
            · refine hprev.trans (pow_le_pow_of_le_one hr0 hr1.le (by omega))
            · subst hk0; simp; exact pow_nonneg hr0 _
      rw [← hPeval, Polynomial.eval_eq_sum_range]
      refine norm_finset_sum_le w _ _ (by positivity) fun k _ => ?_
      by_cases hk0 : k = 0
      · subst hk0; simp [hP0]; positivity
      · by_cases hkN : k ≤ N
        · rcases hP_small k hkN with hks | h0
          · have hne : (k : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr hk0
            have hPk : ‖P.coeff k‖ ≤ (N : ℝ) ^ D * r ^ (N - k + 1) := by
              have hinv : ‖(k : Comp w)‖⁻¹ ≤ (N : ℝ) ^ D :=
                (hD k hk0).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkN) D)
              calc
                ‖P.coeff k‖ = ‖(k : Comp w)‖⁻¹ * ‖(k : Comp w) * P.coeff k‖ := by
                  rw [norm_mul, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hne)]
                _ ≤ (N : ℝ) ^ D * r ^ (N - k + 1) :=
                  mul_le_mul hinv hks (norm_nonneg _) (by positivity)
            rw [norm_mul, norm_pow]
            calc
              ‖P.coeff k‖ * ‖x‖ ^ k ≤ ((N : ℝ) ^ D * r ^ (N - k + 1)) * r ^ k :=
                mul_le_mul hPk (pow_le_pow_left₀ (norm_nonneg x) hx_le k) (pow_nonneg (norm_nonneg x) k)
                  (by positivity)
              _ = (N : ℝ) ^ D * r ^ (N + 1) := by
                  rw [mul_assoc, ← pow_add]; congr 2; omega
              _ ≤ (N : ℝ) ^ D * r ^ N := by
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le (by omega)) (by positivity)
          · exact (hk0 h0).elim
        · rw [norm_mul, norm_pow]
          have hge : N ≤ k := by omega
          calc
            ‖P.coeff k‖ * ‖x‖ ^ k ≤ (N : ℝ) ^ D * r ^ k :=
              mul_le_mul (hP_coeff_le_all k) (pow_le_pow_left₀ (norm_nonneg x) hx_le k)
                (pow_nonneg (norm_nonneg x) k) (by positivity)
            _ ≤ (N : ℝ) ^ D * r ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hge) (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, hbd⟩) ?_
    exact tendsto_pow_const_mul_const_pow_of_lt_one D hr0 hr1
  have ht1 : Tendsto (fun N => (L_poly N).eval (x + y + x * y)) atTop (𝓝 (padicLog1 w (x + y + x * y))) := by
    simp_rw [hL_eval]
    exact (summable_log1 w hxy_lt).hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N => (L_poly N).eval x) atTop (𝓝 (padicLog1 w x)) := by
    simp_rw [hL_eval]
    exact (summable_log1 w hx).hasSum.tendsto_sum_nat
  have ht3 : Tendsto (fun N => (L_poly N).eval y) atTop (𝓝 (padicLog1 w y)) := by
    simp_rw [hL_eval]
    exact (summable_log1 w hy).hasSum.tendsto_sum_nat
  have hzero := tendsto_nhds_unique ((ht1.sub ht2).sub ht3) hdiff_zero
  linear_combination hzero

private lemma padicValNat_succ_le (k : ℕ) : padicValNat p (k + 1) ≤ k := by
  have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
  have h1 : p ^ padicValNat p (k + 1) ≤ k + 1 :=
    Nat.le_of_dvd (Nat.succ_pos k) pow_padicValNat_dvd
  have h2 : k + 1 ≤ 2 ^ k := by
    clear h1
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      calc k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hpos (2 ^ k)
        _ = 2 ^ (k + 1) := by ring
  have h3 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
  exact (Nat.pow_le_pow_iff_right (Nat.Prime.one_lt Fact.out)).mp (h1.trans (h2.trans h3))

private lemma norm_natCast_succ_ge (k : ℕ) :
    ‖(p : Comp w)‖ ^ k ≤ ‖((k + 1 : ℕ) : Comp w)‖ := by
  rw [norm_natCast_eq_pow_padicValNat w (Nat.succ_ne_zero k)]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_prime_lt_one w).le (padicValNat_succ_le (p := p) k)

private lemma norm_padicLog1_le {z : Comp w} (hz : ‖z‖ ≤ ‖(p : Comp w)‖ ^ 2) :
    ‖padicLog1 w z‖ ≤ ‖z‖ := by
  have hp_pos : 0 < ‖(p : Comp w)‖ := norm_prime_pos w
  have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (by nlinarith)
  refine norm_tsum_le w (norm_nonneg z) (summable_log1 w hz_lt) fun k => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, pow_succ',
    mul_div_assoc]
  have hfrac : ‖z‖ ^ k / ‖((k + 1 : ℕ) : Comp w)‖ ≤ 1 := by
    have hk_pos : 0 < ‖((k + 1 : ℕ) : Comp w)‖ := lt_of_lt_of_le (pow_pos hp_pos k) (norm_natCast_succ_ge w k)
    rw [div_le_one hk_pos]
    calc
      ‖z‖ ^ k ≤ (‖(p : Comp w)‖ ^ 2) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
      _ = (‖(p : Comp w)‖ ^ k) ^ 2 := by ring
      _ ≤ ‖(p : Comp w)‖ ^ k := by
          have hle1 : ‖(p : Comp w)‖ ^ k ≤ 1 := pow_le_one₀ hp_pos.le hp_lt.le
          nlinarith [pow_nonneg hp_pos.le k]
      _ ≤ ‖((k + 1 : ℕ) : Comp w)‖ := norm_natCast_succ_ge w k
  calc
    ‖z‖ * (‖z‖ ^ k / ‖((k + 1 : ℕ) : Comp w)‖) ≤ ‖z‖ * 1 :=
      mul_le_mul_of_nonneg_left hfrac (norm_nonneg z)
    _ = ‖z‖ := mul_one _

private lemma padicExp_padicLog1 {z : Comp w} (hz : ‖z‖ ≤ ‖(p : Comp w)‖ ^ 2) :
    padicExp w (padicLog1 w z) = 1 + z := by
  have := charZero_comp w
  have hp_pos : 0 < ‖(p : Comp w)‖ := norm_prime_pos w
  have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
  have hp_ne : (p : Comp w) ≠ 0 := norm_ne_zero_iff.mp hp_pos.ne'
  have hz_lt : ‖z‖ < 1 := hz.trans_lt (by nlinarith)
  have hlog_le : ‖padicLog1 w z‖ ≤ ‖(p : Comp w)‖ ^ 2 := (norm_padicLog1_le w hz).trans hz
  have hlog_lt : ‖padicLog1 w z‖ < ‖(p : Comp w)‖ := hlog_le.trans_lt (by nlinarith)
  let E_poly (N : ℕ) : Polynomial (Comp w) :=
    ∑ k ∈ Finset.range N, Polynomial.C (1 / ((k.factorial : ℕ) : Comp w)) * Polynomial.X ^ k
  let L_poly (N : ℕ) : Polynomial (Comp w) :=
    ∑ k ∈ Finset.range N, Polynomial.C ((-1 : Comp w) ^ k / ((k + 1 : ℕ) : Comp w)) * Polynomial.X ^ (k + 1)
  have hE_eval : ∀ (N : ℕ) (a : Comp w), (E_poly N).eval a =
      ∑ k ∈ Finset.range N, a ^ k / ((k.factorial : ℕ) : Comp w) := by
    intro N a
    simp only [E_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_div, inv_mul_eq_div]
  have hL_eval : ∀ (N : ℕ) (a : Comp w), (L_poly N).eval a =
      ∑ k ∈ Finset.range N, (-1 : Comp w) ^ k * a ^ (k + 1) / ((k + 1 : ℕ) : Comp w) := by
    intro N a
    simp only [L_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hL_eval_le : ∀ N : ℕ, ‖(L_poly N).eval z‖ ≤ ‖(p : Comp w)‖ ^ 2 := by
    intro N
    rw [hL_eval]
    refine norm_finset_sum_le w _ _ (by positivity) fun k _ => ?_
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, pow_succ',
      mul_div_assoc]
    have hfrac : ‖z‖ ^ k / ‖((k + 1 : ℕ) : Comp w)‖ ≤ 1 := by
      have hk_pos : 0 < ‖((k + 1 : ℕ) : Comp w)‖ := lt_of_lt_of_le (pow_pos hp_pos k) (norm_natCast_succ_ge w k)
      rw [div_le_one hk_pos]
      calc
        ‖z‖ ^ k ≤ (‖(p : Comp w)‖ ^ 2) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
        _ = (‖(p : Comp w)‖ ^ k) ^ 2 := by ring
        _ ≤ ‖(p : Comp w)‖ ^ k := by
            have hle1 : ‖(p : Comp w)‖ ^ k ≤ 1 := pow_le_one₀ hp_pos.le hp_lt.le
            nlinarith [pow_nonneg hp_pos.le k]
        _ ≤ ‖((k + 1 : ℕ) : Comp w)‖ := norm_natCast_succ_ge w k
    calc
      ‖z‖ * (‖z‖ ^ k / ‖((k + 1 : ℕ) : Comp w)‖) ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left hfrac (norm_nonneg z)
      _ = ‖z‖ := mul_one _
      _ ≤ ‖(p : Comp w)‖ ^ 2 := hz
  have hE_lip : ∀ (N : ℕ) (a b : Comp w), ‖a‖ ≤ ‖(p : Comp w)‖ ^ 2 → ‖b‖ ≤ ‖(p : Comp w)‖ ^ 2 →
      ‖(E_poly N).eval a - (E_poly N).eval b‖ ≤ ‖a - b‖ := by
    intro N a b ha hb
    rw [hE_eval, hE_eval, ← Finset.sum_sub_distrib]
    refine norm_finset_sum_le w _ _ (norm_nonneg _) fun k _ => ?_
    cases k with
    | zero => simp
    | succ k =>
      rw [← sub_div, norm_div]
      have hfac : a ^ (k + 1) - b ^ (k + 1) = (a - b) * ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j) := by
        rw [mul_comm]
        simpa [Nat.add_sub_cancel] using (geom_sum₂_mul a b (k + 1)).symm
      rw [hfac, norm_mul]
      have hsum_le : ‖∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)‖ ≤ (‖(p : Comp w)‖ ^ 2) ^ k := by
        refine norm_finset_sum_le w _ _ (by positivity) fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, norm_pow]
        calc
          ‖a‖ ^ j * ‖b‖ ^ (k - j) ≤ (‖(p : Comp w)‖ ^ 2) ^ j * (‖(p : Comp w)‖ ^ 2) ^ (k - j) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg a) ha j)
              (pow_le_pow_left₀ (norm_nonneg b) hb (k - j)) (pow_nonneg (norm_nonneg b) _) (by positivity)
          _ = (‖(p : Comp w)‖ ^ 2) ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
      have hk1_pos : 0 < ‖(((k + 1).factorial : ℕ) : Comp w)‖ :=
        lt_of_lt_of_le (pow_pos hp_pos (k + 1)) (norm_factorial_ge w (k + 1))
      cases k with
      | zero =>
        simp only [pow_zero] at hsum_le
        simpa using mul_le_mul_of_nonneg_left hsum_le (norm_nonneg (a - b))
      | succ k =>
        rw [mul_div_assoc]
        have hratio : ‖∑ j ∈ Finset.range (k + 1 + 1), a ^ j * b ^ (k + 1 - j)‖ /
            ‖(((k + 1 + 1).factorial : ℕ) : Comp w)‖ ≤ 1 := by
          rw [div_le_one hk1_pos]
          calc
            ‖∑ j ∈ Finset.range (k + 1 + 1), a ^ j * b ^ (k + 1 - j)‖
              ≤ (‖(p : Comp w)‖ ^ 2) ^ (k + 1) := hsum_le
            _ = ‖(p : Comp w)‖ ^ (2 * k + 2) := by rw [← pow_mul]; ring_nf
            _ ≤ ‖(p : Comp w)‖ ^ (k + 2) :=
              pow_le_pow_of_le_one hp_pos.le hp_lt.le (by omega)
            _ ≤ ‖(((k + 1 + 1).factorial : ℕ) : Comp w)‖ := norm_factorial_ge w (k + 2)
        calc
          ‖a - b‖ * (‖∑ j ∈ Finset.range (k + 1 + 1), a ^ j * b ^ (k + 1 - j)‖ /
              ‖(((k + 1 + 1).factorial : ℕ) : Comp w)‖) ≤ ‖a - b‖ * 1 :=
            mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
          _ = ‖a - b‖ := mul_one _
  -- Step 1: `(E_poly N).eval ((L_poly N).eval z) → padicExp w (padicLog1 w z)`
  have ht_exp : Tendsto (fun N => (E_poly N).eval ((L_poly N).eval z))
      atTop (𝓝 (padicExp w (padicLog1 w z))) := by
    have h1 : Tendsto (fun N => (E_poly N).eval (padicLog1 w z))
        atTop (𝓝 (padicExp w (padicLog1 w z))) := by
      simp_rw [hE_eval]
      exact (summable_exp w hlog_le).hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N => (E_poly N).eval ((L_poly N).eval z) - (E_poly N).eval (padicLog1 w z))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun N => norm_nonneg _)
        (fun N => hE_lip N _ _ (hL_eval_le N) hlog_le) ?_
      rw [← tendsto_zero_iff_norm_tendsto_zero]
      have hL_tend : Tendsto (fun N => (L_poly N).eval z) atTop (𝓝 (padicLog1 w z)) := by
        simp_rw [hL_eval]
        exact (summable_log1 w hz_lt).hasSum.tendsto_sum_nat
      simpa using hL_tend.sub (tendsto_const_nhds (x := padicLog1 w z))
    simpa using h2.add h1
  -- Step 2: `(E_poly N).eval ((L_poly N).eval z) → 1 + z`
  have hE_deriv : ∀ N : ℕ, 1 ≤ N →
      Polynomial.derivative (E_poly N) = E_poly (N - 1) := by
    intro N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    simp only [Nat.add_sub_cancel, E_poly]
    rw [Finset.sum_range_succ', map_add, map_sum, pow_zero, mul_one, Polynomial.derivative_C, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    have hk0 : ((k + 1 : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hfac : (((k + 1).factorial : ℕ) : Comp w) = ((k + 1 : ℕ) : Comp w) * ((k.factorial : ℕ) : Comp w) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hsimp : (1 : Comp w) / (((k + 1).factorial : ℕ) : Comp w) * ((k + 1 : ℕ) : Comp w) =
        1 / ((k.factorial : ℕ) : Comp w) := by
      have hkf0 : ((k.factorial : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hfac]
      field_simp [hk0, hkf0]
    simp only [Nat.add_sub_cancel, hsimp]
  have hL_deriv : ∀ N : ℕ, (1 + Polynomial.X) * Polynomial.derivative (L_poly N) =
      1 - (-Polynomial.X) ^ N := by
    intro N
    have hd : Polynomial.derivative (L_poly N) = ∑ k ∈ Finset.range N, (-Polynomial.X) ^ k := by
      dsimp only [L_poly]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.derivative_C_mul_X_pow]
      have hk0 : ((k + 1 : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hsimp : (-1 : Comp w) ^ k / ((k + 1 : ℕ) : Comp w) * ((k + 1 : ℕ) : Comp w) =
          (-1 : Comp w) ^ k := div_mul_cancel₀ _ hk0
      simp only [Nat.add_sub_cancel, hsimp]
      have hneg : (-Polynomial.X : Polynomial (Comp w)) ^ k =
          Polynomial.C ((-1 : Comp w) ^ k) * Polynomial.X ^ k := by
        rw [show (-Polynomial.X : Polynomial (Comp w)) = Polynomial.C (-1 : Comp w) * Polynomial.X by simp,
          mul_pow, Polynomial.C_pow]
      rw [hneg]
    rw [hd, Finset.mul_sum]
    have htele : ∀ k : ℕ, (1 + (Polynomial.X : Polynomial (Comp w))) * (-Polynomial.X) ^ k =
        (-Polynomial.X) ^ k - (-Polynomial.X) ^ (k + 1) := by
      intro k; rw [pow_succ]; ring
    simp_rw [htele]
    simpa [pow_zero] using Finset.sum_range_sub' (fun k => (-(Polynomial.X : Polynomial (Comp w))) ^ k) N
  have ht_one : Tendsto (fun N => (E_poly N).eval ((L_poly N).eval z) - (1 + z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ N : ℕ, 2 ≤ N → ‖(E_poly N).eval ((L_poly N).eval z) - (1 + z)‖ ≤ ‖(p : Comp w)‖ ^ N := by
      intro N hN2
      let Q : Polynomial (Comp w) := (E_poly N).comp (L_poly N) - (1 + Polynomial.X)
      have hQeval : Q.eval z = (E_poly N).eval ((L_poly N).eval z) - (1 + z) := by
        simp [Q]
      have hL0 : (L_poly N).eval 0 = 0 := by
        rw [hL_eval]; simp
      have hL_dvd_X : Polynomial.X ∣ L_poly N := by
        refine ⟨∑ k ∈ Finset.range N, Polynomial.C ((-1 : Comp w) ^ k / ((k + 1 : ℕ) : Comp w)) * Polynomial.X ^ k, ?_⟩
        dsimp only [L_poly]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']; ring
      have hQ0 : Q.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, hL0, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_X, add_zero, hE_eval]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
        rw [Finset.sum_range_succ']
        simp
      have hQ_ode : (1 + Polynomial.X) * Polynomial.derivative Q - Q =
          -((E_poly N).comp (L_poly N)) * (-Polynomial.X) ^ N -
            Polynomial.C (1 / (((N - 1).factorial : ℕ) : Comp w)) * (L_poly N) ^ (N - 1) *
              (1 - (-Polynomial.X) ^ N) := by
        have hE_split : E_poly (N - 1) = E_poly N -
            Polynomial.C (1 / (((N - 1).factorial : ℕ) : Comp w)) * Polynomial.X ^ (N - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
          simp only [Nat.succ_sub_one, E_poly, Finset.sum_range_succ]
          ring
        have hdQ : Polynomial.derivative Q =
            (E_poly (N - 1)).comp (L_poly N) * Polynomial.derivative (L_poly N) - 1 := by
          simp only [Q, Polynomial.derivative_sub, Polynomial.derivative_comp, hE_deriv N (by omega),
            Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X, zero_add]
          ring
        have hQ_def : Q = (E_poly N).comp (L_poly N) - (1 + Polynomial.X) := rfl
        have hL_d := hL_deriv N
        generalize hEL : (E_poly N).comp (L_poly N) = EL at hQ_def ⊢
        generalize hLN : L_poly N = LN at hdQ hL_d ⊢
        generalize hC : Polynomial.C (1 / (((N - 1).factorial : ℕ) : Comp w)) = CC at hE_split ⊢
        have hcomp_s : (E_poly (N - 1)).comp LN = EL - CC * LN ^ (N - 1) := by
          rw [hE_split, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.X_comp, ← hC, Polynomial.C_comp, hC, ← hLN, hEL]
        rw [hdQ, hcomp_s]
        calc
          (1 + Polynomial.X) * ((EL - CC * LN ^ (N - 1)) * Polynomial.derivative LN - 1) - Q
            = (EL - CC * LN ^ (N - 1)) * ((1 + Polynomial.X) * Polynomial.derivative LN) - (1 + Polynomial.X) - Q := by ring
          _ = (EL - CC * LN ^ (N - 1)) * (1 - (-Polynomial.X) ^ N) - (1 + Polynomial.X) - (EL - (1 + Polynomial.X)) := by
                rw [hL_d, hQ_def]
          _ = -EL * (-Polynomial.X) ^ N - CC * LN ^ (N - 1) * (1 - (-Polynomial.X) ^ N) := by ring
      have hQ_rhs_zero : ∀ k < N - 1, ((1 + Polynomial.X) * Polynomial.derivative Q - Q).coeff k = 0 := by
        intro k hk
        rw [hQ_ode, Polynomial.coeff_sub]
        have h1 : (-(E_poly N).comp (L_poly N) * (-Polynomial.X) ^ N).coeff k = 0 := by
          have : -(E_poly N).comp (L_poly N) * (-Polynomial.X) ^ N =
              (-(E_poly N).comp (L_poly N) * Polynomial.C ((-1 : Comp w) ^ N)) * Polynomial.X ^ N := by
            rw [show (-Polynomial.X : Polynomial (Comp w)) = Polynomial.C (-1 : Comp w) * Polynomial.X by simp,
              mul_pow, ← Polynomial.C_pow]
            ring
          rw [this, Polynomial.coeff_mul_X_pow', if_neg (by omega)]
        have h2 : (Polynomial.C (1 / (((N - 1).factorial : ℕ) : Comp w)) * (L_poly N) ^ (N - 1) *
            (1 - (-Polynomial.X) ^ N)).coeff k = 0 := by
          rcases hL_dvd_X with ⟨R, hR⟩
          have hpow : (L_poly N) ^ (N - 1) = R ^ (N - 1) * Polynomial.X ^ (N - 1) := by
            rw [hR, mul_pow, mul_comm]
          have : Polynomial.C (1 / (((N - 1).factorial : ℕ) : Comp w)) * (L_poly N) ^ (N - 1) *
              (1 - (-Polynomial.X) ^ N) =
              (Polynomial.C (1 / (((N - 1).factorial : ℕ) : Comp w)) * R ^ (N - 1) *
                (1 - (-Polynomial.X) ^ N)) * Polynomial.X ^ (N - 1) := by
            rw [hpow]; ring
          rw [this, Polynomial.coeff_mul_X_pow', if_neg (by omega)]
        rw [h1, h2, sub_self]
      have hQ_zero_lt : ∀ k < N, Q.coeff k = 0 := by
        intro k
        induction k with
        | zero => intro _; exact hQ0
        | succ k ih =>
          intro hk
          have hode_k := hQ_rhs_zero k (by omega)
          have hprev : Q.coeff k = 0 := ih (by omega)
          cases k with
          | zero =>
            simp only [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
              Polynomial.coeff_X_mul_zero, Polynomial.coeff_derivative, add_zero, hprev,
              sub_zero, Nat.cast_zero, zero_add, mul_one] at hode_k
            exact hode_k
          | succ k =>
            simp only [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
              Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hode_k
            rw [hprev] at hode_k
            have hk1 : ((k + 1 + 1 : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
            have hmul0 : Q.coeff (k + 1 + 1) * ((k + 1 + 1 : ℕ) : Comp w) = 0 := by
              simp only [Nat.cast_add, Nat.cast_one] at hode_k ⊢
              linear_combination hode_k
            exact (mul_eq_zero.mp hmul0).resolve_right hk1
      -- Scale by `p`: `((E_poly N).comp (L_poly N)).comp (C p * X) = T.comp S` with coeff norms `≤ 1`
      let T : Polynomial (Comp w) :=
        ∑ k ∈ Finset.range N, Polynomial.C ((p : Comp w) ^ k / ((k.factorial : ℕ) : Comp w)) * Polynomial.X ^ k
      let S : Polynomial (Comp w) :=
        ∑ k ∈ Finset.range N, Polynomial.C ((-1 : Comp w) ^ k * (p : Comp w) ^ k / ((k + 1 : ℕ) : Comp w)) * Polynomial.X ^ (k + 1)
      have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (Comp w)) (q : Polynomial (Comp w)),
          (∑ k ∈ s, f k).comp q = ∑ k ∈ s, (f k).comp q := by
        intro s f q
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]
      have hT_eq : (E_poly N).comp (Polynomial.C (p : Comp w) * Polynomial.X) = T := by
        dsimp only [E_poly, T]
        rw [hsum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
        congr 2; ring
      have hS_eq : (L_poly N).comp (Polynomial.C (p : Comp w) * Polynomial.X) =
          Polynomial.C (p : Comp w) * S := by
        dsimp only [L_poly, S]
        rw [hsum_comp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
        congr 2; rw [pow_succ']; ring
      have hTS_comp : ((E_poly N).comp (L_poly N)).comp (Polynomial.C (p : Comp w) * Polynomial.X) =
          T.comp S := by
        rw [Polynomial.comp_assoc, hS_eq, ← hT_eq, Polynomial.comp_assoc]
        simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      have hT_le : ∀ k, ‖T.coeff k‖ ≤ 1 := by
        intro k
        dsimp only [T]
        rw [Polynomial.finsetSum_coeff]
        refine norm_finset_sum_le w _ _ zero_le_one fun i _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · rw [norm_div, norm_pow]
          have hi_pos : 0 < ‖((i.factorial : ℕ) : Comp w)‖ :=
            lt_of_lt_of_le (pow_pos hp_pos i) (norm_factorial_ge w i)
          exact (div_le_one hi_pos).mpr (norm_factorial_ge w i)
        · simp
      have hS_le : ∀ k, ‖S.coeff k‖ ≤ 1 := by
        intro k
        dsimp only [S]
        rw [Polynomial.finsetSum_coeff]
        refine norm_finset_sum_le w _ _ zero_le_one fun i _ => ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
          have hi_pos : 0 < ‖((i + 1 : ℕ) : Comp w)‖ :=
            lt_of_lt_of_le (pow_pos hp_pos i) (norm_natCast_succ_ge w i)
          exact (div_le_one hi_pos).mpr (norm_natCast_succ_ge w i)
        · simp
      have hEL_coeff : ∀ k, ‖((E_poly N).comp (L_poly N)).coeff k‖ * ‖(p : Comp w)‖ ^ k ≤ 1 := by
        intro k
        have hcomp_coeff : (((E_poly N).comp (L_poly N)).comp (Polynomial.C (p : Comp w) * Polynomial.X)).coeff k =
            ((E_poly N).comp (L_poly N)).coeff k * (p : Comp w) ^ k := by
          rw [Polynomial.comp_C_mul_X_coeff]
        have hle := norm_poly_comp_coeff_le w zero_le_one hT_le hS_le k
        rw [← hTS_comp, hcomp_coeff, norm_mul, norm_pow] at hle
        exact hle
      rw [← hQeval, Polynomial.eval_eq_sum_range]
      refine norm_finset_sum_le w _ _ (by positivity) fun k _ => ?_
      by_cases hkN : k < N
      · rw [hQ_zero_lt k hkN, zero_mul, norm_zero]; positivity
      · have hge : N ≤ k := by omega
        have hQ_eq : Q.coeff k = ((E_poly N).comp (L_poly N)).coeff k := by
          dsimp only [Q]
          rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
            if_neg (by omega), if_neg (by omega), add_zero, sub_zero]
        rw [hQ_eq, norm_mul, norm_pow]
        have hzk : ‖z‖ ^ k ≤ ‖(p : Comp w)‖ ^ k * ‖(p : Comp w)‖ ^ k := by
          calc
            ‖z‖ ^ k ≤ (‖(p : Comp w)‖ ^ 2) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
            _ = ‖(p : Comp w)‖ ^ k * ‖(p : Comp w)‖ ^ k := by ring
        calc
          ‖((E_poly N).comp (L_poly N)).coeff k‖ * ‖z‖ ^ k
            ≤ ‖((E_poly N).comp (L_poly N)).coeff k‖ * (‖(p : Comp w)‖ ^ k * ‖(p : Comp w)‖ ^ k) :=
              mul_le_mul_of_nonneg_left hzk (norm_nonneg _)
          _ = (‖((E_poly N).comp (L_poly N)).coeff k‖ * ‖(p : Comp w)‖ ^ k) * ‖(p : Comp w)‖ ^ k := by ring
          _ ≤ 1 * ‖(p : Comp w)‖ ^ k :=
              mul_le_mul_of_nonneg_right (hEL_coeff k) (pow_nonneg hp_pos.le k)
          _ = ‖(p : Comp w)‖ ^ k := one_mul _
          _ ≤ ‖(p : Comp w)‖ ^ N := pow_le_pow_of_le_one hp_pos.le hp_lt.le hge
    refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨2, hbd⟩) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hp_pos.le hp_lt
  have ht_one' : Tendsto (fun N => (E_poly N).eval ((L_poly N).eval z)) atTop (𝓝 (1 + z)) := by
    simpa using ht_one.add (tendsto_const_nhds (x := (1 + z : Comp w)))
  exact tendsto_nhds_unique ht_exp ht_one'

/-! ### `localLog` properties -/

omit [Fact p.Prime] in
private lemma norm_lt_one_iff_mem_maximalIdeal (x : w.val.adicCompletionIntegers L) :
    ‖(x : Comp w)‖ < 1 ↔ x ∈ IsLocalRing.maximalIdeal (w.val.adicCompletionIntegers L) := by
  have hmem : x ∈ IsLocalRing.maximalIdeal (w.val.adicCompletionIntegers L) ↔
      Valued.v (x : Comp w) < 1 := by
    unfold HeightOneSpectrum.adicCompletionIntegers
    exact Valuation.mem_maximalIdeal_iff (Comp w) Valued.v
  rw [hmem]
  simp only [FinitePlace.norm_def]
  have h1 := WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal w.val)
    (m := Valued.v (x : Comp w))
  exact_mod_cast h1

omit [Fact p.Prime] in
private lemma finite_residueField_adicCompletionIntegers :
    Finite (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L)) := by
  let φ : 𝓞 L →+* IsLocalRing.ResidueField (w.val.adicCompletionIntegers L) :=
    (IsLocalRing.residue _).comp (algebraMap (𝓞 L) (w.val.adicCompletionIntegers L))
  have hker : w.val.asIdeal ≤ RingHom.ker φ := by
    intro a ha
    rw [RingHom.mem_ker]
    change IsLocalRing.residue _ (algebraMap (𝓞 L) (w.val.adicCompletionIntegers L) a) = 0
    have hmem : algebraMap (𝓞 L) (w.val.adicCompletionIntegers L) a ∈
        IsLocalRing.maximalIdeal (w.val.adicCompletionIntegers L) := by
      rw [← norm_lt_one_iff_mem_maximalIdeal w]
      change ‖FinitePlace.embedding w.val (algebraMap (𝓞 L) L a)‖ < 1
      exact (FinitePlace.norm_lt_one_iff_mem L w.val a).mpr ha
    rw [← IsLocalRing.ker_residue] at hmem
    exact RingHom.mem_ker.mp hmem
  have hsurj : Function.Surjective φ := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hopen : IsOpen (Metric.ball (x : Comp w) 1) := Metric.isOpen_ball
    have hne : (Metric.ball (x : Comp w) 1).Nonempty := ⟨x, Metric.mem_ball_self zero_lt_one⟩
    obtain ⟨y, hy⟩ := (w.val.denseRange_algebraMap L).exists_mem_open hopen hne
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hx_le : ‖(x : Comp w)‖ ≤ 1 := by
      have hxv : Valued.v (x : Comp w) ≤ 1 :=
        (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 L) (K := L) w.val).mp x.2
      simp only [FinitePlace.norm_def]
      exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal w.val)).mpr hxv
    have hy_le : ‖algebraMap L (Comp w) y‖ ≤ 1 := by
      have h1 : algebraMap L (Comp w) y = (algebraMap L (Comp w) y - (x : Comp w)) + (x : Comp w) := by ring
      rw [h1]
      exact (norm_add_le_max w _ _).trans (max_le hy.le hx_le)
    have hy_val : w.val.valuation L y ≤ 1 := by
      rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w.val y]
      have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.val)
          (Valued.v (algebraMap L (Comp w) y)) : ℝ) ≤ 1 := by
        simpa [FinitePlace.norm_def] using hy_le
      exact (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal w.val)).mp
        (by exact_mod_cast h2)
    have hy_mem : y ∈ w.val.valuationSubringAtPrime L := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hy_val
    obtain ⟨⟨num, den⟩, hnumden⟩ := IsLocalization.surj w.val.asIdeal.primeCompl
      (⟨y, hy_mem⟩ : w.val.valuationSubringAtPrime L)
    have hden_not : den.1 ∉ w.val.asIdeal := den.2
    obtain ⟨t, i, hi, hti⟩ := w.val.isMaximal.exists_inv hden_not
    have hst : den.1 * t - 1 ∈ w.val.asIdeal := by
      have heq : den.1 * t - 1 = -i := by linear_combination hti
      rw [heq]
      exact w.val.asIdeal.neg_mem hi
    refine ⟨num * t, ?_⟩
    change IsLocalRing.residue _ (algebraMap (𝓞 L) (w.val.adicCompletionIntegers L) (num * t)) =
      IsLocalRing.residue _ x
    rw [← sub_eq_zero, ← map_sub]
    have hmem : algebraMap (𝓞 L) (w.val.adicCompletionIntegers L) (num * t) - x ∈
        IsLocalRing.maximalIdeal (w.val.adicCompletionIntegers L) := by
      rw [← norm_lt_one_iff_mem_maximalIdeal w]
      have hsub_eq : ((algebraMap (𝓞 L) (w.val.adicCompletionIntegers L) (num * t) - x : w.val.adicCompletionIntegers L) : Comp w) =
          (algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * t) - y)) + (algebraMap L (Comp w) y - (x : Comp w)) := by
        rw [AddSubgroupClass.coe_sub]
        change algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * t)) - (x : Comp w) = _
        rw [map_sub]; ring
      rw [hsub_eq]
      refine (norm_add_le_max w _ _).trans_lt (max_lt ?_ hy)
      have hden_val : ‖algebraMap L (Comp w) (algebraMap (𝓞 L) L den.1)‖ = 1 :=
        (FinitePlace.norm_eq_one_iff_notMem L w.val den.1).mpr hden_not
      have hmul_eq : (algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * t) - y)) *
          algebraMap L (Comp w) (algebraMap (𝓞 L) L den.1) =
          algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * (den.1 * t - 1))) := by
        have hy_eq : y * algebraMap (𝓞 L) L den.1 = algebraMap (𝓞 L) L num := by
          have hsub := congrArg Subtype.val hnumden
          simpa only [MulMemClass.coe_mul, ValuationSubring.algebraMap_apply,
            IsScalarTower.algebraMap_apply (𝓞 L) (w.val.valuationSubringAtPrime L) L] using hsub
        rw [← map_mul, sub_mul, hy_eq, ← map_mul, ← map_sub]
        congr 2; ring
      have hlt_num : ‖algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * (den.1 * t - 1)))‖ < 1 :=
        (FinitePlace.norm_lt_one_iff_mem L w.val _).mpr (w.val.asIdeal.mul_mem_left num hst)
      calc
        ‖algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * t) - y)‖
          = ‖algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * t) - y)‖ * 1 := (mul_one _).symm
        _ = ‖algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * t) - y)‖ *
              ‖algebraMap L (Comp w) (algebraMap (𝓞 L) L den.1)‖ := by rw [hden_val]
        _ = ‖algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * t) - y) *
              algebraMap L (Comp w) (algebraMap (𝓞 L) L den.1)‖ := (norm_mul _ _).symm
        _ = ‖algebraMap L (Comp w) (algebraMap (𝓞 L) L (num * (den.1 * t - 1)))‖ := by rw [hmul_eq]
        _ < 1 := hlt_num
    rw [← IsLocalRing.ker_residue] at hmem
    exact RingHom.mem_ker.mp hmem
  have : Finite (𝓞 L ⧸ w.val.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.val.asIdeal w.val.ne_bot
  let ψ : (𝓞 L ⧸ w.val.asIdeal) →+* IsLocalRing.ResidueField (w.val.adicCompletionIntegers L) :=
    Ideal.Quotient.lift w.val.asIdeal φ hker
  have hψ_surj : Function.Surjective ψ := fun y => by
    obtain ⟨a, rfl⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk w.val.asIdeal a, rfl⟩
  exact Finite.of_surjective ψ hψ_surj

omit [Fact p.Prime] in
private lemma residueCard_ge_two :
    2 ≤ Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L)) := by
  have : Finite (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L)) :=
    finite_residueField_adicCompletionIntegers w
  let _ : Fintype (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

omit [Fact p.Prime] in
private lemma norm_unit_pow_sub_one_lt_one (u : (𝓞 L)ˣ) :
    let q := Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))
    ‖(algebraMap L (Comp w) ((u : 𝓞 L) : L)) ^ (q - 1) - 1‖ < 1 := by
  classical
  intro q
  have : Finite (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L)) :=
    finite_residueField_adicCompletionIntegers w
  let _ : Fintype (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L)) := Fintype.ofFinite _
  let u_int : (w.val.adicCompletionIntegers L)ˣ :=
    Units.map (algebraMap (𝓞 L) (w.val.adicCompletionIntegers L)).toMonoidHom u
  let r : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))ˣ :=
    Units.map (IsLocalRing.residue _).toMonoidHom u_int
  have hcard : Fintype.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))ˣ = q - 1 := by
    dsimp only [q]
    rw [Fintype.card_units, Nat.card_eq_fintype_card]
  have hr_pow : r ^ (q - 1) = 1 := by
    rw [← hcard]; exact pow_card_eq_one
  have hres : IsLocalRing.residue _ ((u_int : w.val.adicCompletionIntegers L) ^ (q - 1) - 1) = 0 := by
    rw [map_sub, map_pow, map_one]
    have h1 : (IsLocalRing.residue _ (u_int : w.val.adicCompletionIntegers L)) ^ (q - 1) =
        ((r ^ (q - 1) : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))ˣ) : _) := by
      simp [r]
    rw [h1, hr_pow, Units.val_one, sub_self]
  have hmem : (u_int : w.val.adicCompletionIntegers L) ^ (q - 1) - 1 ∈
      IsLocalRing.maximalIdeal (w.val.adicCompletionIntegers L) := by
    rw [← IsLocalRing.ker_residue]
    exact RingHom.mem_ker.mpr hres
  have hlt := (norm_lt_one_iff_mem_maximalIdeal w _).mpr hmem
  have hcoe : (((u_int : w.val.adicCompletionIntegers L) ^ (q - 1) - 1 : w.val.adicCompletionIntegers L) : Comp w) =
      (algebraMap L (Comp w) ((u : 𝓞 L) : L)) ^ (q - 1) - 1 := by
    rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    congr 2
  rwa [hcoe] at hlt

omit [Fact p.Prime] in
private lemma localLog_eq_inv_mul_padicLog1 (u : (𝓞 L)ˣ) :
    let q := Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))
    localLog w.val u = ((q - 1 : ℕ) : Comp w)⁻¹ *
      padicLog1 w ((algebraMap L (Comp w) ((u : 𝓞 L) : L)) ^ (q - 1) - 1) := rfl

private lemma padicLog1_pow {x : Comp w} (hx : ‖x - 1‖ < 1) (m : ℕ) :
    padicLog1 w (x ^ m - 1) = (m : Comp w) * padicLog1 w (x - 1) := by
  induction m with
  | zero => simp [padicLog1]
  | succ m ih =>
    have hxm : ‖x ^ m - 1‖ < 1 := by
      clear ih
      induction m with
      | zero => simp
      | succ k ihk =>
        have heq : x ^ (k + 1) - 1 = (x ^ k - 1) + (x - 1) + (x ^ k - 1) * (x - 1) := by ring
        rw [heq]
        have hmul : ‖(x ^ k - 1) * (x - 1)‖ < 1 := by
          rw [norm_mul]
          calc ‖x ^ k - 1‖ * ‖x - 1‖ ≤ ‖x ^ k - 1‖ * 1 :=
                mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
            _ = ‖x ^ k - 1‖ := mul_one _
            _ < 1 := ihk
        exact (norm_add_le_max w _ _).trans_lt (max_lt ((norm_add_le_max w _ _).trans_lt (max_lt ihk hx)) hmul)
    have heq : x ^ (m + 1) - 1 = (x ^ m - 1) + (x - 1) + (x ^ m - 1) * (x - 1) := by ring
    rw [heq, padicLog1_mul w hxm hx, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma localLog_eq_padicLog1_of_lt_one (u : (𝓞 L)ˣ)
    (hu : ‖algebraMap L (Comp w) ((u : 𝓞 L) : L) - 1‖ < 1) :
    localLog w.val u = padicLog1 w (algebraMap L (Comp w) ((u : 𝓞 L) : L) - 1) := by
  have := charZero_comp w
  let q := Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))
  have hq : 2 ≤ q := residueCard_ge_two w
  have hq0 : ((q - 1 : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [localLog_eq_inv_mul_padicLog1 w u, padicLog1_pow w hu (q - 1), inv_mul_cancel_left₀ hq0]

private lemma localLog_mul (u v : (𝓞 L)ˣ) :
    localLog w.val (u * v) = localLog w.val u + localLog w.val v := by
  let q := Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))
  let xu := algebraMap L (Comp w) ((u : 𝓞 L) : L)
  let xv := algebraMap L (Comp w) ((v : 𝓞 L) : L)
  have hu : ‖xu ^ (q - 1) - 1‖ < 1 := norm_unit_pow_sub_one_lt_one w u
  have hv : ‖xv ^ (q - 1) - 1‖ < 1 := norm_unit_pow_sub_one_lt_one w v
  have hmul : (algebraMap L (Comp w) (((u * v : (𝓞 L)ˣ) : 𝓞 L) : L)) ^ (q - 1) - 1 =
      (xu ^ (q - 1) - 1) + (xv ^ (q - 1) - 1) + (xu ^ (q - 1) - 1) * (xv ^ (q - 1) - 1) := by
    have hxy : algebraMap L (Comp w) (((u * v : (𝓞 L)ˣ) : 𝓞 L) : L) = xu * xv := by
      simp [xu, xv]
    rw [hxy, mul_pow]; ring
  rw [localLog_eq_inv_mul_padicLog1 w (u * v), localLog_eq_inv_mul_padicLog1 w u,
    localLog_eq_inv_mul_padicLog1 w v]
  change ((q - 1 : ℕ) : Comp w)⁻¹ * padicLog1 w ((algebraMap L (Comp w) (((u * v : (𝓞 L)ˣ) : 𝓞 L) : L)) ^ (q - 1) - 1) =
    ((q - 1 : ℕ) : Comp w)⁻¹ * padicLog1 w (xu ^ (q - 1) - 1) +
    ((q - 1 : ℕ) : Comp w)⁻¹ * padicLog1 w (xv ^ (q - 1) - 1)
  rw [hmul, padicLog1_mul w hu hv, mul_add]

private lemma localLog_one : localLog w.val (1 : (𝓞 L)ˣ) = 0 := by
  have h := localLog_mul w 1 1
  rw [mul_one] at h
  linear_combination h.symm

private lemma localLog_pow (u : (𝓞 L)ˣ) (k : ℕ) :
    localLog w.val (u ^ k) = (k : Comp w) * localLog w.val u := by
  induction k with
  | zero => simp [localLog_one]
  | succ k ih =>
    rw [pow_succ, localLog_mul w, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma localLog_inv (u : (𝓞 L)ˣ) :
    localLog w.val u⁻¹ = - localLog w.val u := by
  have h := localLog_mul w u u⁻¹
  rw [mul_inv_cancel, localLog_one] at h
  linear_combination -h

private lemma localLog_zpow (u : (𝓞 L)ˣ) (k : ℤ) :
    localLog w.val (u ^ k) = (k : Comp w) * localLog w.val u := by
  cases k with
  | ofNat k => simpa using localLog_pow w u k
  | negSucc k =>
    rw [zpow_negSucc, localLog_inv w, localLog_pow w]
    push_cast
    ring

private lemma localLog_eq_zero_of_isOfFinOrder {u : (𝓞 L)ˣ} (hu : IsOfFinOrder u) :
    localLog w.val u = 0 := by
  have := charZero_comp w
  obtain ⟨k, hk_pos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have h := localLog_pow w u k
  rw [hk, localLog_one] at h
  have hk0 : (k : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  exact (mul_eq_zero.mp h.symm).resolve_left hk0

private lemma norm_one_add_pow_prime_pow_sub_one_le {z : Comp w} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r < 1) (k : ℕ) :
    ‖(1 + z) ^ (p ^ k) - 1‖ ≤ (max ‖(p : Comp w)‖ r) ^ k * r := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
  have hs0 : 0 ≤ max ‖(p : Comp w)‖ r := le_max_of_le_right hr0
  have hs_lt : max ‖(p : Comp w)‖ r < 1 := max_lt hp_lt hr
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    let y : Comp w := (1 + z) ^ (p ^ k) - 1
    have hy : ‖y‖ ≤ (max ‖(p : Comp w)‖ r) ^ k * r := ih
    have hy_le_s : ‖y‖ ≤ max ‖(p : Comp w)‖ r := by
      calc ‖y‖ ≤ (max ‖(p : Comp w)‖ r) ^ k * r := hy
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hs0 hs_lt.le) hr0
        _ = r := one_mul r
        _ ≤ max ‖(p : Comp w)‖ r := le_max_right _ _
    have hpow : (1 + z) ^ (p ^ (k + 1)) - 1 = (1 + y) ^ p - 1 := by
      rw [pow_succ, pow_mul]; simp [y]
    rw [hpow, add_comm 1 y, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine norm_finset_sum_le w _ _ (by positivity) fun j hj => ?_
    have hj_lt : j < p := Finset.mem_range.mp hj
    rw [norm_mul, norm_pow]
    by_cases hjp : j + 1 = p
    · rw [hjp, Nat.choose_self, Nat.cast_one, norm_one, mul_one]
      have hp2 : 2 ≤ p := Nat.Prime.two_le Fact.out
      have hp_split : ‖y‖ ^ p = ‖y‖ ^ (p - 1) * ‖y‖ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hp_split]
      have h1 : ‖y‖ ^ (p - 1) ≤ max ‖(p : Comp w)‖ r := by
        calc ‖y‖ ^ (p - 1) ≤ (max ‖(p : Comp w)‖ r) ^ (p - 1) :=
              pow_le_pow_left₀ (norm_nonneg y) hy_le_s _
          _ ≤ (max ‖(p : Comp w)‖ r) ^ 1 :=
              pow_le_pow_of_le_one hs0 hs_lt.le (by omega)
          _ = max ‖(p : Comp w)‖ r := pow_one _
      calc
        ‖y‖ ^ (p - 1) * ‖y‖ ≤ max ‖(p : Comp w)‖ r * ((max ‖(p : Comp w)‖ r) ^ k * r) :=
          mul_le_mul h1 hy (norm_nonneg y) hs0
        _ = (max ‖(p : Comp w)‖ r) ^ (k + 1) * r := by rw [pow_succ']; ring
    · have hdvd : p ∣ p.choose (j + 1) :=
        Nat.Prime.dvd_choose_self Fact.out (Nat.succ_ne_zero j) (by omega)
      rcases hdvd with ⟨c, hc⟩
      have hch_le : ‖((p.choose (j + 1) : ℕ) : Comp w)‖ ≤ ‖(p : Comp w)‖ := by
        rw [hc, Nat.cast_mul, norm_mul]
        calc ‖(p : Comp w)‖ * ‖(c : Comp w)‖ ≤ ‖(p : Comp w)‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_natCast_le_one w c) (norm_nonneg _)
          _ = ‖(p : Comp w)‖ := mul_one _
      have hyj : ‖y‖ ^ (j + 1) ≤ ‖y‖ := by
        calc ‖y‖ ^ (j + 1) ≤ ‖y‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg y) (hy_le_s.trans hs_lt.le) (by omega)
          _ = ‖y‖ := pow_one _
      calc
        ‖y‖ ^ (j + 1) * ‖((p.choose (j + 1) : ℕ) : Comp w)‖
          ≤ ‖y‖ * ‖(p : Comp w)‖ :=
            mul_le_mul hyj hch_le (norm_nonneg _) (norm_nonneg y)
        _ ≤ ((max ‖(p : Comp w)‖ r) ^ k * r) * max ‖(p : Comp w)‖ r :=
            mul_le_mul hy (le_max_left _ _) (norm_nonneg _) (by positivity)
        _ = (max ‖(p : Comp w)‖ r) ^ (k + 1) * r := by rw [pow_succ']; ring

private lemma exists_pow_unit_close {n : ℕ} (u : Fin n → (𝓞 L)ˣ) (M : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i : Fin n,
      ‖algebraMap L (Comp w) (((u i ^ N : (𝓞 L)ˣ) : 𝓞 L) : L) - 1‖ ≤ ‖(p : Comp w)‖ ^ M := by
  let q := Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers L))
  have hq : 2 ≤ q := residueCard_ge_two w
  have hp_pos : 0 < ‖(p : Comp w)‖ := norm_prime_pos w
  have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
  let z : Fin n → Comp w := fun i => (algebraMap L (Comp w) ((u i : 𝓞 L) : L)) ^ (q - 1) - 1
  have hz_lt : ∀ i, ‖z i‖ < 1 := fun i => norm_unit_pow_sub_one_lt_one w (u i)
  let r₀ : ℝ := max ‖(p : Comp w)‖ (Finset.univ.fold max (0 : ℝ) (fun i : Fin n => ‖z i‖))
  have hzi_le : ∀ i : Fin n, ‖z i‖ ≤ Finset.univ.fold max (0 : ℝ) (fun i : Fin n => ‖z i‖) := by
    intro i
    have hle := Finset.le_fold_max (b := (0 : ℝ)) (f := fun i : Fin n => ‖z i‖) (s := Finset.univ)
    exact (hle _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  have hfold_lt : Finset.univ.fold max (0 : ℝ) (fun i : Fin n => ‖z i‖) < 1 := by
    rw [Finset.fold_max_lt]
    exact ⟨zero_lt_one, fun i _ => hz_lt i⟩
  have hfold_nonneg : 0 ≤ Finset.univ.fold max (0 : ℝ) (fun i : Fin n => ‖z i‖) := by
    have hle := Finset.le_fold_max (b := (0 : ℝ)) (f := fun i : Fin n => ‖z i‖) (s := Finset.univ)
    exact (hle 0).mpr (Or.inl le_rfl)
  have hr₀_lt : r₀ < 1 := max_lt hp_lt hfold_lt
  have hr₀_nonneg : 0 ≤ r₀ := le_max_of_le_left hp_pos.le
  have htend : Tendsto (fun k : ℕ => r₀ ^ k * Finset.univ.fold max (0 : ℝ) (fun i : Fin n => ‖z i‖))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_nonneg hr₀_lt).mul_const _
  have hev := (tendsto_order.mp htend).2 (‖(p : Comp w)‖ ^ M) (pow_pos hp_pos M)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
  refine ⟨(q - 1) * p ^ k, Nat.mul_pos (by omega) (pow_pos (Nat.Prime.pos Fact.out) k), fun i => ?_⟩
  have h1 : algebraMap L (Comp w) (((u i ^ ((q - 1) * p ^ k) : (𝓞 L)ˣ) : 𝓞 L) : L) - 1 =
      (1 + z i) ^ (p ^ k) - 1 := by
    simp only [z, add_sub_cancel, ← pow_mul]
    simp [Units.val_pow_eq_pow_val]
  rw [h1]
  exact (norm_one_add_pow_prime_pow_sub_one_le w (hzi_le i) hfold_lt k).trans (hk k le_rfl).le

private lemma localLog_ne_zero_of_not_isOfFinOrder {u : (𝓞 L)ˣ} (hu : ¬ IsOfFinOrder u) :
    localLog w.val u ≠ 0 := by
  intro h0
  have := charZero_comp w
  obtain ⟨N, hN_pos, hN⟩ := exists_pow_unit_close w (fun _ : Fin 1 => u) 2
  have hclose : ‖algebraMap L (Comp w) (((u ^ N : (𝓞 L)ˣ) : 𝓞 L) : L) - 1‖ ≤ ‖(p : Comp w)‖ ^ 2 := hN 0
  have hlt1 : ‖algebraMap L (Comp w) (((u ^ N : (𝓞 L)ˣ) : 𝓞 L) : L) - 1‖ < 1 :=
    hclose.trans_lt (by nlinarith [norm_prime_pos w, norm_prime_lt_one w])
  have hlog : padicLog1 w (algebraMap L (Comp w) (((u ^ N : (𝓞 L)ˣ) : 𝓞 L) : L) - 1) = 0 := by
    rw [← localLog_eq_padicLog1_of_lt_one w (u ^ N) hlt1, localLog_pow w, h0, mul_zero]
  have hexp := padicExp_padicLog1 w hclose
  rw [hlog, padicExp_zero w] at hexp
  have hx1 : algebraMap L (Comp w) (((u ^ N : (𝓞 L)ˣ) : 𝓞 L) : L) = 1 := by
    linear_combination -hexp
  have huN : u ^ N = 1 := by
    have hx1' : algebraMap L (Comp w) (((u ^ N : (𝓞 L)ˣ) : 𝓞 L) : L) = algebraMap L (Comp w) 1 := by
      simpa using hx1
    have hL1 : (((u ^ N : (𝓞 L)ˣ) : 𝓞 L) : L) = 1 := (algebraMap L (Comp w)).injective hx1'
    apply Units.ext
    apply Subtype.ext
    exact hL1
  exact hu (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN_pos, huN⟩)

/-! ### Exponential-sum `ConvergentPS` -/

private noncomputable def expSumPS {ι : Type*} (s : Finset ι) (c A : ι → Comp w) {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ i ∈ s, ‖c i‖ ≤ B) (hA : ∀ i ∈ s, ‖A i‖ ≤ ‖(p : Comp w)‖ ^ 3) :
    ConvergentPS w (‖(p : Comp w)‖⁻¹) where
  coeff k := (∑ i ∈ s, c i * (A i) ^ k) / ((k.factorial : ℕ) : Comp w)
  bound := B
  bound_nonneg := hB
  coeff_le k := by
    have hp_pos : 0 < ‖(p : Comp w)‖ := norm_prime_pos w
    have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
    have hk_pos : 0 < ‖((k.factorial : ℕ) : Comp w)‖ :=
      lt_of_lt_of_le (pow_pos hp_pos k) (norm_factorial_ge w k)
    have hsum : ‖∑ i ∈ s, c i * (A i) ^ k‖ ≤ B * (‖(p : Comp w)‖ ^ 3) ^ k := by
      refine norm_finset_sum_le w _ _ (by positivity) fun i hi => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc i hi) (pow_le_pow_left₀ (norm_nonneg _) (hA i hi) k)
        (pow_nonneg (norm_nonneg _) k) hB
    rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    calc
      ‖∑ i ∈ s, c i * (A i) ^ k‖ * (‖(p : Comp w)‖⁻¹) ^ k
        ≤ (B * (‖(p : Comp w)‖ ^ 3) ^ k) * (‖(p : Comp w)‖⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right hsum (pow_nonneg (inv_nonneg.mpr hp_pos.le) k)
      _ = B * (‖(p : Comp w)‖ ^ k * ‖(p : Comp w)‖ ^ k) := by
          rw [mul_assoc, ← mul_pow]
          congr 1
          rw [← mul_pow]
          congr 1
          field_simp [hp_pos.ne']
      _ ≤ B * (1 * ‖(p : Comp w)‖ ^ k) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp_pos.le k)) hB
          exact pow_le_one₀ hp_pos.le hp_lt.le
      _ = B * ‖(p : Comp w)‖ ^ k := by rw [one_mul]
      _ ≤ B * ‖((k.factorial : ℕ) : Comp w)‖ :=
          mul_le_mul_of_nonneg_left (norm_factorial_ge w k) hB
  tendsto_zero := by
    have hp_pos : 0 < ‖(p : Comp w)‖ := norm_prime_pos w
    have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
    refine squeeze_zero (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (inv_nonneg.mpr hp_pos.le) k))
      (fun k => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp_pos.le hp_lt).const_mul B)
    have hk_pos : 0 < ‖((k.factorial : ℕ) : Comp w)‖ :=
      lt_of_lt_of_le (pow_pos hp_pos k) (norm_factorial_ge w k)
    have hsum : ‖∑ i ∈ s, c i * (A i) ^ k‖ ≤ B * (‖(p : Comp w)‖ ^ 3) ^ k := by
      refine norm_finset_sum_le w _ _ (by positivity) fun i hi => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hc i hi) (pow_le_pow_left₀ (norm_nonneg _) (hA i hi) k)
        (pow_nonneg (norm_nonneg _) k) hB
    rw [norm_div, div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    calc
      ‖∑ i ∈ s, c i * (A i) ^ k‖ * (‖(p : Comp w)‖⁻¹) ^ k
        ≤ (B * (‖(p : Comp w)‖ ^ 3) ^ k) * (‖(p : Comp w)‖⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right hsum (pow_nonneg (inv_nonneg.mpr hp_pos.le) k)
      _ = B * ‖(p : Comp w)‖ ^ k * ‖(p : Comp w)‖ ^ k := by
          rw [mul_assoc, mul_assoc, ← mul_pow]
          congr 1
          rw [← mul_pow]
          congr 1
          field_simp [hp_pos.ne']
      _ ≤ B * ‖(p : Comp w)‖ ^ k * ‖((k.factorial : ℕ) : Comp w)‖ :=
          mul_le_mul_of_nonneg_left (norm_factorial_ge w k) (by positivity)

private lemma expSumPS_eval {ι : Type*} (s : Finset ι) (c A : ι → Comp w) {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ i ∈ s, ‖c i‖ ≤ B) (hA : ∀ i ∈ s, ‖A i‖ ≤ ‖(p : Comp w)‖ ^ 3)
    {z : Comp w} (hz : ‖z‖ ≤ 1) :
    (expSumPS w s c A hB hc hA).eval w z = ∑ i ∈ s, c i * padicExp w (z * A i) := by
  have hp_pos : 0 < ‖(p : Comp w)‖ := norm_prime_pos w
  have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
  have hsum_i : ∀ i ∈ s, Summable (fun k : ℕ => c i * ((z * A i) ^ k / ((k.factorial : ℕ) : Comp w))) := by
    intro i hi
    have hzA : ‖z * A i‖ ≤ ‖(p : Comp w)‖ ^ 2 := by
      rw [norm_mul]
      calc ‖z‖ * ‖A i‖ ≤ 1 * ‖(p : Comp w)‖ ^ 3 :=
            mul_le_mul hz (hA i hi) (norm_nonneg _) zero_le_one
        _ = ‖(p : Comp w)‖ ^ 3 := one_mul _
        _ ≤ ‖(p : Comp w)‖ ^ 2 := pow_le_pow_of_le_one hp_pos.le hp_lt.le (by omega)
    exact (summable_exp w hzA).mul_left (c i)
  have hrewrite : (fun k : ℕ => (expSumPS w s c A hB hc hA).coeff k * z ^ k) =
      fun k : ℕ => ∑ i ∈ s, c i * ((z * A i) ^ k / ((k.factorial : ℕ) : Comp w)) := by
    funext k
    simp only [expSumPS, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]; ring
  change ∑' k, (expSumPS w s c A hB hc hA).coeff k * z ^ k = _
  rw [hrewrite, Summable.tsum_finsetSum hsum_i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_mul_left]
  rfl

private lemma expSumPS_shift_coeff {ι : Type*} (s : Finset ι) (c A : ι → Comp w) {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ i ∈ s, ‖c i‖ ≤ B) (hA : ∀ i ∈ s, ‖A i‖ ≤ ‖(p : Comp w)‖ ^ 3)
    {z₀ : Comp w} (hz₀ : ‖z₀‖ ≤ 1) (t : ℕ) :
    ((expSumPS w s c A hB hc hA).shift w zero_le_one
      ((one_lt_inv₀ (norm_prime_pos w)).mpr (norm_prime_lt_one w)) z₀ hz₀).coeff t =
      (∑ i ∈ s, c i * (A i) ^ t * padicExp w (z₀ * A i)) / ((t.factorial : ℕ) : Comp w) := by
  have := charZero_comp w
  have hp_pos : 0 < ‖(p : Comp w)‖ := norm_prime_pos w
  have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
  have hsum_i : ∀ i ∈ s, Summable (fun k : ℕ =>
      (c i * (A i) ^ t / ((t.factorial : ℕ) : Comp w)) * ((z₀ * A i) ^ k / ((k.factorial : ℕ) : Comp w))) := by
    intro i hi
    have hzA : ‖z₀ * A i‖ ≤ ‖(p : Comp w)‖ ^ 2 := by
      rw [norm_mul]
      calc ‖z₀‖ * ‖A i‖ ≤ 1 * ‖(p : Comp w)‖ ^ 3 :=
            mul_le_mul hz₀ (hA i hi) (norm_nonneg _) zero_le_one
        _ = ‖(p : Comp w)‖ ^ 3 := one_mul _
        _ ≤ ‖(p : Comp w)‖ ^ 2 := pow_le_pow_of_le_one hp_pos.le hp_lt.le (by omega)
    exact (summable_exp w hzA).mul_left _
  have hterm : ∀ k : ℕ, (((k + t).choose t : ℕ) : Comp w) *
      (expSumPS w s c A hB hc hA).coeff (k + t) * z₀ ^ k =
      ∑ i ∈ s, (c i * (A i) ^ t / ((t.factorial : ℕ) : Comp w)) *
        ((z₀ * A i) ^ k / ((k.factorial : ℕ) : Comp w)) := by
    intro k
    simp only [expSumPS, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hch : (((k + t).choose t : ℕ) : Comp w) * (((t.factorial : ℕ) : Comp w) * ((k.factorial : ℕ) : Comp w)) =
        (((k + t).factorial : ℕ) : Comp w) := by
      have hnat : (k + t).choose t * (t.factorial * k.factorial) = (k + t).factorial := by
        rw [← mul_assoc]
        simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left t k)
      exact_mod_cast hnat
    have ht0 : ((t.factorial : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hk0 : ((k.factorial : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have htk0 : (((k + t).factorial : ℕ) : Comp w) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + t))
    have hratio : (((k + t).choose t : ℕ) : Comp w) / (((k + t).factorial : ℕ) : Comp w) =
        1 / (((t.factorial : ℕ) : Comp w) * ((k.factorial : ℕ) : Comp w)) := by
      rw [div_eq_div_iff htk0 (mul_ne_zero ht0 hk0), one_mul]
      exact hch
    calc
      (((k + t).choose t : ℕ) : Comp w) * (c i * A i ^ (k + t) / (((k + t).factorial : ℕ) : Comp w)) * z₀ ^ k
        = ((((k + t).choose t : ℕ) : Comp w) / (((k + t).factorial : ℕ) : Comp w)) *
            (c i * A i ^ (k + t) * z₀ ^ k) := by ring
      _ = (1 / (((t.factorial : ℕ) : Comp w) * ((k.factorial : ℕ) : Comp w))) *
            (c i * A i ^ (k + t) * z₀ ^ k) := by rw [hratio]
      _ = (c i * A i ^ t / ((t.factorial : ℕ) : Comp w)) *
            ((z₀ * A i) ^ k / ((k.factorial : ℕ) : Comp w)) := by
          rw [pow_add, mul_pow]; field_simp
  change ∑' k, (((k + t).choose t : ℕ) : Comp w) * (expSumPS w s c A hB hc hA).coeff (k + t) * z₀ ^ k = _
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum hsum_i, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_mul_left]
  change (c i * A i ^ t / ((t.factorial : ℕ) : Comp w)) * padicExp w (z₀ * A i) = _
  ring

/-! ## Phase 2: Liouville's Height Inequality, Coordinate Bound, and Brumer's `p`-adic Baker Theorem -/

private lemma liouville_bound {x : 𝓞 L} (hx : x ≠ 0) :
    1 ≤ NumberField.house (x : L) ^ (Module.finrank ℚ L) * ‖algebraMap L (Comp w) (x : L)‖ := by
  have hprod := NumberField.FinitePlace.prod_eq_inv_abs_norm_int hx
  let w_fp : NumberField.FinitePlace L := NumberField.FinitePlace.equivHeightOneSpectrum.symm w.val
  have hw_apply : w_fp (x : L) = ‖algebraMap L (Comp w) (x : L)‖ := by
    simp [w_fp, NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply]
    rfl
  have hfin_supp : (fun v : NumberField.FinitePlace L => v (x : L)).mulSupport.Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport_int hx
  have hprod_le_w : ∏ᶠ v : NumberField.FinitePlace L, v (x : L) ≤ w_fp (x : L) := by
    classical
    let s : Finset (NumberField.FinitePlace L) := insert w_fp hfin_supp.toFinset
    have hsub : (fun v : NumberField.FinitePlace L => v (x : L)).mulSupport ⊆ (s : Set _) := by
      intro v hv
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin_supp.mem_toFinset.mpr hv))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub, ← Finset.mul_prod_erase s _ (Finset.mem_insert_self _ _)]
    have hrest : ∏ v ∈ s.erase w_fp, v (x : L) ≤ 1 := by
      refine Finset.prod_le_one (fun v _ => apply_nonneg v (x : L)) (fun v _ => ?_)
      have hv_eq : v (x : L) = ‖NumberField.FinitePlace.embedding (NumberField.FinitePlace.equivHeightOneSpectrum v) (x : L)‖ := by
        rw [← NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply, Equiv.symm_apply_apply]
      rw [hv_eq]
      exact NumberField.FinitePlace.norm_le_one L _ x
    calc
      w_fp (x : L) * ∏ v ∈ s.erase w_fp, v (x : L) ≤ w_fp (x : L) * 1 :=
        mul_le_mul_of_nonneg_left hrest (apply_nonneg w_fp (x : L))
      _ = w_fp (x : L) := mul_one _
  have hnorm_ne0 : Algebra.norm ℤ x ≠ 0 := by
    intro h0
    exact hx ((Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 L)).mp h0)
  have hnorm_abs_pos : (0 : ℝ) < (|Algebra.norm ℤ x| : ℝ) := by
    exact_mod_cast abs_pos.mpr hnorm_ne0
  have hnorm_le_house : (|Algebra.norm ℤ x| : ℝ) ≤ NumberField.house (x : L) ^ (Module.finrank ℚ L) := by
    have hne : Nonempty (L →+* ℂ) := Fintype.card_pos_iff.mp (by rw [NumberField.Embeddings.card]; exact Module.finrank_pos)
    let σ : L →+* ℂ := Classical.arbitrary (L →+* ℂ)
    have h1 := NumberField.norm_norm_le_norm_mul_house_pow (x : L) σ
    have h2 : ‖σ (x : L)‖ ≤ NumberField.house (x : L) := NumberField.norm_embedding_le_house (x : L) σ
    have h3 : ‖Algebra.norm ℚ (x : L)‖ = (|Algebra.norm ℤ x| : ℝ) := by
      rw [← Algebra.coe_norm_int x]
      simpa using (Int.norm_eq_abs (Algebra.norm ℤ x))
    rw [h3] at h1
    have hd1 : 1 ≤ Module.finrank ℚ L := Module.finrank_pos
    calc
      (|Algebra.norm ℤ x| : ℝ) ≤ ‖σ (x : L)‖ * NumberField.house (x : L) ^ (Module.finrank ℚ L - 1) := h1
      _ ≤ NumberField.house (x : L) * NumberField.house (x : L) ^ (Module.finrank ℚ L - 1) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (NumberField.house_nonneg _) _)
      _ = NumberField.house (x : L) ^ (Module.finrank ℚ L) := by
        rw [← pow_succ', Nat.sub_add_cancel hd1]
  rw [← hw_apply]
  calc
    (1 : ℝ) = (|Algebra.norm ℤ x| : ℝ) * (|Algebra.norm ℤ x| : ℝ)⁻¹ :=
      (mul_inv_cancel₀ hnorm_abs_pos.ne').symm
    _ = (|Algebra.norm ℤ x| : ℝ) * ∏ᶠ v : NumberField.FinitePlace L, v (x : L) := by rw [hprod]
    _ ≤ NumberField.house (x : L) ^ (Module.finrank ℚ L) * w_fp (x : L) :=
      mul_le_mul hnorm_le_house hprod_le_w
        (by rw [hprod]; exact inv_nonneg.mpr hnorm_abs_pos.le)
        (pow_nonneg (NumberField.house_nonneg _) _)

omit [Fact p.Prime] in
private lemma exists_repr_le_const_mul_house :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : 𝓞 L) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 L)),
      |(((NumberField.RingOfIntegers.basis L).repr x i : ℤ) : ℝ)| ≤ C * NumberField.house (x : L) := by
  let B := NumberField.canonicalEmbedding.latticeBasis L
  let φ : ((L →+* ℂ) → ℂ) →L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 L) → ℂ) :=
    LinearMap.toContinuousLinearMap B.equivFun.toLinearMap
  refine ⟨max 1 ‖φ‖, le_max_left _ _, fun x i => ?_⟩
  have hsum : NumberField.canonicalEmbedding L (x : L) =
      ∑ j, (((NumberField.RingOfIntegers.basis L).repr x j : ℤ) : ℂ) • B j := by
    have hx : x = ∑ j, ((NumberField.RingOfIntegers.basis L).repr x j) • NumberField.RingOfIntegers.basis L j :=
      ((NumberField.RingOfIntegers.basis L).sum_repr x).symm
    conv_lhs => rw [hx]
    change (NumberField.canonicalEmbedding L) (algebraMap (𝓞 L) L _) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_zsmul, NumberField.canonicalEmbedding.latticeBasis_apply,
      NumberField.integralBasis_apply]
    simp only [zsmul_eq_mul]
    ext σ
    simp
  have hφ_apply : φ (NumberField.canonicalEmbedding L (x : L)) i =
      (((NumberField.RingOfIntegers.basis L).repr x i : ℤ) : ℂ) := by
    change B.equivFun (NumberField.canonicalEmbedding L (x : L)) i = _
    rw [hsum, map_sum]
    simp only [LinearEquiv.map_smul, Module.Basis.equivFun_apply, Module.Basis.repr_self,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    simp
  have hnorm_i : |(((NumberField.RingOfIntegers.basis L).repr x i : ℤ) : ℝ)| =
      ‖φ (NumberField.canonicalEmbedding L (x : L)) i‖ := by
    rw [hφ_apply, Complex.norm_intCast]
  rw [hnorm_i]
  calc
    ‖φ (NumberField.canonicalEmbedding L (x : L)) i‖
      ≤ ‖φ (NumberField.canonicalEmbedding L (x : L))‖ := norm_le_pi_norm _ i
    _ ≤ ‖φ‖ * ‖NumberField.canonicalEmbedding L (x : L)‖ := φ.le_opNorm _
    _ = ‖φ‖ * NumberField.house (x : L) := rfl
    _ ≤ max 1 ‖φ‖ * NumberField.house (x : L) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (NumberField.house_nonneg _)

omit [Fact p.Prime] in
private lemma exists_nat_mul_mem_ringOfIntegers (x : L) :
    ∃ d : ℕ, 0 < d ∧ ∃ y : 𝓞 L, (d : L) * x = (y : L) := by
  let b := NumberField.integralBasis L
  let d : ℕ := ∏ i, (b.repr x i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (b.repr x i).pos
  have hdvd : ∀ i, (b.repr x i).den ∣ d := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let c : Module.Free.ChooseBasisIndex ℤ (𝓞 L) → ℤ :=
    fun i => ((d / (b.repr x i).den : ℕ) : ℤ) * (b.repr x i).num
  have hc_eq : ∀ i, (c i : ℚ) = (d : ℚ) * b.repr x i := by
    intro i
    have hmul : (d / (b.repr x i).den) * (b.repr x i).den = d := Nat.div_mul_cancel (hdvd i)
    have hden0 : ((b.repr x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (b.repr x i).den_nz
    have hmulq : ((d / (b.repr x i).den : ℕ) : ℚ) * ((b.repr x i).den : ℚ) = (d : ℚ) := by
      exact_mod_cast hmul
    have hrat : b.repr x i = ((b.repr x i).num : ℚ) / ((b.repr x i).den : ℚ) := (Rat.num_div_den _).symm
    dsimp only [c]
    rw [Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [hrat, ← hmulq]
    field_simp [hden0]
  refine ⟨d, hd_pos, ∑ i, c i • NumberField.RingOfIntegers.basis L i, ?_⟩
  have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
  conv_lhs => rw [hx]
  change (d : L) * ∑ i, b.repr x i • b i = algebraMap (𝓞 L) L (∑ i, c i • NumberField.RingOfIntegers.basis L i)
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ← NumberField.integralBasis_apply, Algebra.smul_def, ← mul_assoc]
  have h1 : (algebraMap ℚ L) (c i : ℚ) = (algebraMap ℚ L) ((d : ℚ) * b.repr x i) :=
    congrArg (algebraMap ℚ L) (hc_eq i)
  simp only [map_intCast, map_mul, map_natCast] at h1
  rw [zsmul_eq_mul, h1]

omit [Fact p.Prime] in
private lemma exists_common_nat_mul_ringOfIntegers {r : ℕ} (γ : Fin r → L) :
    ∃ D : ℕ, 0 < D ∧ ∃ γ_int : Fin r → 𝓞 L, ∀ i, (D : L) * γ i = (γ_int i : L) := by
  choose d hd_pos y hy using fun i => exists_nat_mul_mem_ringOfIntegers (L := L) (γ i)
  let D : ℕ := ∏ i : Fin r, d i
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => hd_pos i
  let q : Fin r → ℕ := fun i => D / d i
  have hq : ∀ i, q i * d i = D := fun i => Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  refine ⟨D, hD_pos, fun i => (q i : 𝓞 L) * y i, fun i => ?_⟩
  have hqL : (D : L) = (q i : L) * (d i : L) := by exact_mod_cast (hq i).symm
  rw [hqL, mul_assoc, hy i]
  change (q i : L) * algebraMap (𝓞 L) L (y i) = algebraMap (𝓞 L) L ((q i : 𝓞 L) * y i)
  rw [map_mul, map_natCast]

private lemma padicExp_nat_mul_padicLog1 {z : Comp w} (hz : ‖z‖ ≤ ‖(p : Comp w)‖ ^ 2) (k : ℕ) :
    padicExp w ((k : Comp w) * padicLog1 w z) = (1 + z) ^ k := by
  have hlog : ‖padicLog1 w z‖ ≤ ‖(p : Comp w)‖ ^ 2 := (norm_padicLog1_le w hz).trans hz
  induction k with
  | zero => simp [padicExp_zero]
  | succ k ih =>
    have hk : ‖(k : Comp w) * padicLog1 w z‖ ≤ ‖(p : Comp w)‖ ^ 2 := by
      rw [norm_mul]
      calc ‖(k : Comp w)‖ * ‖padicLog1 w z‖ ≤ 1 * ‖(p : Comp w)‖ ^ 2 :=
            mul_le_mul (norm_natCast_le_one w k) hlog (norm_nonneg _) zero_le_one
        _ = ‖(p : Comp w)‖ ^ 2 := one_mul _
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, padicExp_add w hk hlog, ih,
      padicExp_padicLog1 w hz, pow_succ]

private lemma padicExp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Comp w)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ ‖(p : Comp w)‖ ^ 2) :
    padicExp w (∑ i ∈ s, f i) = ∏ i ∈ s, padicExp w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicExp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : ‖f a‖ ≤ ‖(p : Comp w)‖ ^ 2 := hf a (Finset.mem_insert_self a s)
    have hfs : ‖∑ i ∈ s, f i‖ ≤ ‖(p : Comp w)‖ ^ 2 :=
      norm_finset_sum_le w s f (by positivity) fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [padicExp_add w hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

omit [Fact p.Prime] in
private lemma house_prod_le' {ι : Type*} (s : Finset ι) (f : ι → L) :
    NumberField.house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, NumberField.house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : NumberField.house (1 : L) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (NumberField.house_nonneg _))

private lemma finset_sum_pow_pi {ι R : Type*} [Fintype ι] [CommSemiring R] (f : ι → R) (t : ℕ) :
    (∑ i : ι, f i) ^ t = ∑ σ : Fin t → ι, ∏ a : Fin t, f (σ a) := by
  simpa using Fintype.sum_pow f t

private lemma prod_comp_eq_prod_pow_card {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid R]
    {t : ℕ} (f : ι → R) (σ : Fin t → ι) :
    ∏ a : Fin t, f (σ a) = ∏ i : ι, f i ^ (Finset.univ.filter (fun a : Fin t => σ a = i)).card := by
  have hfib : (∏ i : ι, ∏ a ∈ Finset.univ.filter (fun a : Fin t => σ a = i), f (σ a)) =
      ∏ a : Fin t, f (σ a) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := σ) (t := Finset.univ)
      (fun a _ => Finset.mem_univ (σ a))]
  rw [← hfib]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc
    ∏ a ∈ Finset.univ.filter (fun a : Fin t => σ a = i), f (σ a)
      = ∏ _a ∈ Finset.univ.filter (fun a : Fin t => σ a = i), f i :=
        Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
    _ = f i ^ (Finset.univ.filter (fun a : Fin t => σ a = i)).card := Finset.prod_const _

private lemma sum_card_fiber_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} (σ : Fin t → ι) :
    ∑ i : ι, (Finset.univ.filter (fun a : Fin t => σ a = i)).card = t := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := σ)
    (fun a _ => Finset.mem_univ (σ a))
  simpa using h.symm

private lemma brumer_baker_choose_H {n d K C_0 : ℕ} {C_b C₁ rp : ℝ}
    (hn2 : 2 ≤ n) (hC1_ge2 : 2 ≤ C₁) (hCb_ge1 : 1 ≤ C_b)
    (hrp_pos : 0 < rp) (hrp_lt : rp < 1) :
    ∃ H : ℕ,
      (((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) * (C₁ + 1) ≤ C₁ ^ H) ∧
      (C_b * (((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n)) ≤ C₁ ^ H) ∧
      (C₁ ^ (d * (1 + 2 * 2 ^ K + 2 * n * C_0)) * rp ^ H < 1) ∧
      max 2 (C_0 + 2) ≤ H := by
  have hC1_pos : 0 < C₁ := by linarith
  have hC1_inv_lt : C₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hC1_inv_pos : 0 < C₁⁻¹ := inv_pos.mpr hC1_pos
  have hev1 : ∀ᶠ H : ℕ in atTop, (((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) * (C₁ + 1)) ≤ C₁ ^ H := by
    have ht : Tendsto (fun H : ℕ => ((C_0 + 1 : ℝ) * (C₁ + 1)) * ((H : ℝ) ^ (4 * n - 2) * (C₁⁻¹) ^ H))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (4 * n - 2) hC1_inv_pos.le hC1_inv_lt).const_mul _
    filter_upwards [(tendsto_order.mp ht).2 1 zero_lt_one, Filter.eventually_ge_atTop 1] with H hH1 hHge
    have hpow1 : (1 : ℝ) ≤ (H : ℝ) ^ (4 * n - 2) := one_le_pow₀ (by exact_mod_cast hHge)
    have hlin : ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) * (C₁ + 1) ≤
        ((C_0 + 1 : ℝ) * (C₁ + 1)) * (H : ℝ) ^ (4 * n - 2) := by
      push_cast; nlinarith
    have hinv_le : ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) * (C₁ + 1) * (C₁⁻¹) ^ H ≤ 1 := by
      calc
        ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) * (C₁ + 1) * (C₁⁻¹) ^ H
          ≤ (((C_0 + 1 : ℝ) * (C₁ + 1)) * (H : ℝ) ^ (4 * n - 2)) * (C₁⁻¹) ^ H :=
            mul_le_mul_of_nonneg_right hlin (pow_nonneg hC1_inv_pos.le H)
        _ = ((C_0 + 1 : ℝ) * (C₁ + 1)) * ((H : ℝ) ^ (4 * n - 2) * (C₁⁻¹) ^ H) := by ring
        _ ≤ 1 := hH1.le
    calc
      ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) * (C₁ + 1)
        = (((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) * (C₁ + 1) * (C₁⁻¹) ^ H) * C₁ ^ H := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hC1_pos.ne', one_pow, mul_one]
      _ ≤ 1 * C₁ ^ H := mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hC1_pos.le H)
      _ = C₁ ^ H := one_mul _
  have hev2 : ∀ᶠ H : ℕ in atTop, C_b * (((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n)) ≤ C₁ ^ H := by
    have ht : Tendsto (fun H : ℕ => (C_b * (C_0 + 1 : ℝ) ^ (2 * n)) * ((H : ℝ) ^ ((4 * n - 2) * (2 * n)) * (C₁⁻¹) ^ H))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_mul_const_pow_of_lt_one ((4 * n - 2) * (2 * n))
        hC1_inv_pos.le hC1_inv_lt).const_mul _
    filter_upwards [(tendsto_order.mp ht).2 1 zero_lt_one, Filter.eventually_ge_atTop 1] with H hH1 hHge
    have hpow1 : (1 : ℝ) ≤ (H : ℝ) ^ (4 * n - 2) := one_le_pow₀ (by exact_mod_cast hHge)
    have hbase : ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ≤ (C_0 + 1 : ℝ) * (H : ℝ) ^ (4 * n - 2) := by
      push_cast; nlinarith
    have hpow_le : ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n) ≤
        (C_0 + 1 : ℝ) ^ (2 * n) * (H : ℝ) ^ ((4 * n - 2) * (2 * n)) := by
      calc
        ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n)
          ≤ ((C_0 + 1 : ℝ) * (H : ℝ) ^ (4 * n - 2)) ^ (2 * n) :=
            pow_le_pow_left₀ (by positivity) hbase (2 * n)
        _ = (C_0 + 1 : ℝ) ^ (2 * n) * (H : ℝ) ^ ((4 * n - 2) * (2 * n)) := by
            rw [mul_pow, ← pow_mul]
    have hinv_le : C_b * ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n) * (C₁⁻¹) ^ H ≤ 1 := by
      calc
        C_b * ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n) * (C₁⁻¹) ^ H
          ≤ C_b * ((C_0 + 1 : ℝ) ^ (2 * n) * (H : ℝ) ^ ((4 * n - 2) * (2 * n))) * (C₁⁻¹) ^ H := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by linarith))
              (pow_nonneg hC1_inv_pos.le H)
        _ = (C_b * (C_0 + 1 : ℝ) ^ (2 * n)) * ((H : ℝ) ^ ((4 * n - 2) * (2 * n)) * (C₁⁻¹) ^ H) := by ring
        _ ≤ 1 := hH1.le
    calc
      C_b * ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n)
        = (C_b * ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n) * (C₁⁻¹) ^ H) * C₁ ^ H := by
          rw [mul_assoc, mul_assoc, ← mul_pow, inv_mul_cancel₀ hC1_pos.ne', one_pow, mul_one]
      _ ≤ 1 * C₁ ^ H := mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hC1_pos.le H)
      _ = C₁ ^ H := one_mul _
  have hev3 : ∀ᶠ H : ℕ in atTop, C₁ ^ (d * (1 + 2 * 2 ^ K + 2 * n * C_0)) * rp ^ H < 1 := by
    have ht : Tendsto (fun H : ℕ => C₁ ^ (d * (1 + 2 * 2 ^ K + 2 * n * C_0)) * rp ^ H) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrp_pos.le hrp_lt).const_mul _
    exact (tendsto_order.mp ht).2 1 zero_lt_one
  have hev_all := ((hev1.and hev2).and hev3).and (Filter.eventually_ge_atTop (max 2 (C_0 + 2)))
  obtain ⟨H, hH⟩ := Filter.eventually_atTop.mp hev_all
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hH H le_rfl
  exact ⟨H, h1, h2, h3, h4⟩

private lemma brumer_padic_baker_int {r : ℕ} (hr : 1 ≤ r)
    (α : Fin (r + 1) → (𝓞 L)ˣ)
    (hα : ∀ a : Fin (r + 1) → ℤ, (∏ j, α j ^ a j) = 1 → ∀ j, a j = 0)
    (γ : Fin r → 𝓞 L)
    (hrel : localLog w.val (α (Fin.last r)) =
      ∑ i : Fin r, algebraMap L (Comp w) (γ i : L) * localLog w.val (α (Fin.castSucc i))) :
    False := by
  classical
  have := charZero_comp w
  have hp_pos : 0 < ‖(p : Comp w)‖ := norm_prime_pos w
  have hp_lt : ‖(p : Comp w)‖ < 1 := norm_prime_lt_one w
  -- Step 1: Raise all units to a common power `N₀ > 0` so `‖α' j - 1‖ ≤ ‖p‖^3`
  obtain ⟨N₀, hN₀_pos, hN₀_close⟩ := exists_pow_unit_close w α 3
  let α' : Fin (r + 1) → (𝓞 L)ˣ := fun j => α j ^ N₀
  have hα'_indep : ∀ a : Fin (r + 1) → ℤ, (∏ j, α' j ^ a j) = 1 → ∀ j, a j = 0 := by
    intro a ha j
    have ha' : (∏ k, α k ^ ((N₀ : ℤ) * a k)) = 1 := by
      simpa only [α', ← zpow_natCast, ← zpow_mul] using ha
    have h0 := hα (fun k => (N₀ : ℤ) * a k) ha' j
    exact (mul_eq_zero.mp h0).resolve_left (Int.natCast_ne_zero.mpr hN₀_pos.ne')
  have hα'_close : ∀ j : Fin (r + 1),
      ‖algebraMap L (Comp w) ((α' j : 𝓞 L) : L) - 1‖ ≤ ‖(p : Comp w)‖ ^ 3 := hN₀_close
  have hα'_close2 : ∀ j : Fin (r + 1),
      ‖algebraMap L (Comp w) ((α' j : 𝓞 L) : L) - 1‖ ≤ ‖(p : Comp w)‖ ^ 2 := fun j =>
    (hα'_close j).trans (pow_le_pow_of_le_one hp_pos.le hp_lt.le (by omega))
  have hα'_lt1 : ∀ j : Fin (r + 1),
      ‖algebraMap L (Comp w) ((α' j : 𝓞 L) : L) - 1‖ < 1 := fun j =>
    (hα'_close2 j).trans_lt (by nlinarith)
  let Λ : Fin (r + 1) → Comp w := fun j => localLog w.val (α' j)
  have hΛ_eq : ∀ j, Λ j = padicLog1 w (algebraMap L (Comp w) ((α' j : 𝓞 L) : L) - 1) :=
    fun j => localLog_eq_padicLog1_of_lt_one w (α' j) (hα'_lt1 j)
  have hΛ_norm3 : ∀ j, ‖Λ j‖ ≤ ‖(p : Comp w)‖ ^ 3 := fun j => by
    rw [hΛ_eq j]
    exact (norm_padicLog1_le w (hα'_close2 j)).trans (hα'_close j)
  have hΛ_rel : Λ (Fin.last r) =
      ∑ i : Fin r, algebraMap L (Comp w) (γ i : L) * Λ (Fin.castSucc i) := by
    simp only [Λ, α', localLog_pow w, hrel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Step 2: Fixed constants independent of `H`
  let n : ℕ := r + 1
  have hn2 : 2 ≤ n := by omega
  let d : ℕ := Module.finrank ℚ L
  have hd_pos : 0 < d := Module.finrank_pos
  let K : ℕ := 4 * n ^ 2
  have hK_pos : 0 < K := by dsimp [K]; nlinarith
  let C_0 : ℕ := 2 * d * 2 ^ (r * K) + 1
  have hC0_pos : 0 < C_0 := Nat.succ_pos _
  obtain ⟨C_b, hCb_ge1, hCb⟩ := exists_repr_le_const_mul_house (L := L)
  let C₁ : ℝ := max 2 (max (Finset.univ.fold max (0 : ℝ) fun i : Fin r => NumberField.house ((γ i : 𝓞 L) : L))
    (Finset.univ.fold max (0 : ℝ) fun j : Fin (r + 1) => NumberField.house ((α' j : 𝓞 L) : L)))
  have hC1_ge2 : 2 ≤ C₁ := le_max_left _ _
  have hC1_pos : 0 < C₁ := by linarith
  have hγ_house : ∀ i : Fin r, NumberField.house ((γ i : 𝓞 L) : L) ≤ C₁ := by
    intro i
    have h1 : NumberField.house ((γ i : 𝓞 L) : L) ≤
        Finset.univ.fold max (0 : ℝ) fun i : Fin r => NumberField.house ((γ i : 𝓞 L) : L) :=
      (Finset.le_fold_max (b := (0 : ℝ)) (s := Finset.univ)
        (f := fun i : Fin r => NumberField.house ((γ i : 𝓞 L) : L)) _).mpr
        (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hα'_house : ∀ j : Fin (r + 1), NumberField.house ((α' j : 𝓞 L) : L) ≤ C₁ := by
    intro j
    have h1 : NumberField.house ((α' j : 𝓞 L) : L) ≤
        Finset.univ.fold max (0 : ℝ) fun j : Fin (r + 1) => NumberField.house ((α' j : 𝓞 L) : L) :=
      (Finset.le_fold_max (b := (0 : ℝ)) (s := Finset.univ)
        (f := fun j : Fin (r + 1) => NumberField.house ((α' j : 𝓞 L) : L)) _).mpr
        (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)
    exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Step 3: Pick a single large integer `H ≥ 2` satisfying all 4 asymptotic inequalities
  let E_const : ℕ := d * (1 + 2 * 2 ^ K + 2 * n * C_0)
  obtain ⟨H, hH_bd1, hH_bd2, hH_contra, hH_ge⟩ :=
    brumer_baker_choose_H (n := n) (d := d) (K := K) (C_0 := C_0) hn2 hC1_ge2 hCb_ge1 hp_pos hp_lt
  have hH2 : 2 ≤ H := (le_max_left 2 (C_0 + 2)).trans hH_ge
  have hH_gtC0 : C_0 + 1 < H := by
    have := (le_max_right 2 (C_0 + 2)).trans hH_ge
    omega
  -- Step 4: Define the polynomial parameters at `H`
  let L_deg : ℕ := C_0 * H ^ (4 * n - 2)
  let M : ℕ → ℕ := fun k => 2 ^ (K - k) * H ^ (4 * n)
  let h : ℕ → ℕ := fun k => H ^ (2 * n + k)
  let Idx := Fin (r + 1) → Fin (L_deg + 1)
  have hIdx_card : Fintype.card Idx = (L_deg + 1) ^ n := by
    simp [Idx, n]
  let γ_lam : Idx → Fin r → 𝓞 L :=
    fun lam i => ((lam (Fin.castSucc i)).1 : 𝓞 L) + ((lam (Fin.last r)).1 : 𝓞 L) * γ i
  let v_lam : Idx → 𝓞 L := fun lam => ∏ j : Fin (r + 1), ((α' j : 𝓞 L)) ^ (lam j).1
  let ψ : (Idx → ℤ) → (Fin r → ℕ) → ℕ → 𝓞 L := fun P m l =>
    ∑ lam : Idx, (P lam : 𝓞 L) * (∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l
  -- House bounds for `γ_lam` and `v_lam`
  have hγ_lam_house : ∀ (lam : Idx) (i : Fin r),
      NumberField.house ((γ_lam lam i : 𝓞 L) : L) ≤ ((L_deg + 1 : ℕ) : ℝ) * (C₁ + 1) := by
    intro lam i
    have hcast : ((γ_lam lam i : 𝓞 L) : L) =
        ((lam (Fin.castSucc i)).1 : L) + ((lam (Fin.last r)).1 : L) * ((γ i : 𝓞 L) : L) := by
      simp [γ_lam]
    rw [hcast]
    have h1 : NumberField.house (((lam (Fin.castSucc i)).1 : ℕ) : L) ≤ (L_deg + 1 : ℝ) := by
      have hi : (lam (Fin.castSucc i)).1 ≤ L_deg + 1 := (lam (Fin.castSucc i)).2.le
      have hcastZ : (((lam (Fin.castSucc i)).1 : ℕ) : L) = (((lam (Fin.castSucc i)).1 : ℤ) : L) := by simp
      rw [hcastZ, NumberField.house_intCast]
      have hZ : |((lam (Fin.castSucc i)).1 : ℤ)| ≤ ((L_deg + 1 : ℕ) : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hi
      exact_mod_cast hZ
    have h2 : NumberField.house (((lam (Fin.last r)).1 : ℕ) : L) ≤ (L_deg + 1 : ℝ) := by
      have hi : (lam (Fin.last r)).1 ≤ L_deg + 1 := (lam (Fin.last r)).2.le
      have hcastZ : (((lam (Fin.last r)).1 : ℕ) : L) = (((lam (Fin.last r)).1 : ℤ) : L) := by simp
      rw [hcastZ, NumberField.house_intCast]
      have hZ : |((lam (Fin.last r)).1 : ℤ)| ≤ ((L_deg + 1 : ℕ) : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hi
      exact_mod_cast hZ
    calc
      NumberField.house (((lam (Fin.castSucc i)).1 : L) + ((lam (Fin.last r)).1 : L) * ((γ i : 𝓞 L) : L))
        ≤ NumberField.house (((lam (Fin.castSucc i)).1 : ℕ) : L) +
            NumberField.house (((lam (Fin.last r)).1 : ℕ) : L) * NumberField.house ((γ i : 𝓞 L) : L) :=
          (NumberField.house_add_le _ _).trans (add_le_add le_rfl (NumberField.house_mul_le _ _))
      _ ≤ (L_deg + 1 : ℝ) + (L_deg + 1 : ℝ) * C₁ :=
          add_le_add h1 (mul_le_mul h2 (hγ_house i) (NumberField.house_nonneg _) (by positivity))
      _ = ((L_deg + 1 : ℕ) : ℝ) * (C₁ + 1) := by push_cast; ring
  have hv_lam_house : ∀ lam : Idx,
      NumberField.house ((v_lam lam : 𝓞 L) : L) ≤ C₁ ^ (n * L_deg) := by
    intro lam
    have hcast : ((v_lam lam : 𝓞 L) : L) = ∏ j : Fin (r + 1), (((α' j : 𝓞 L) : L) ^ (lam j).1) := by
      simp [v_lam]
    rw [hcast]
    calc
      NumberField.house (∏ j : Fin (r + 1), (((α' j : 𝓞 L) : L) ^ (lam j).1))
        ≤ ∏ j : Fin (r + 1), NumberField.house (((α' j : 𝓞 L) : L) ^ (lam j).1) :=
          house_prod_le' _ _
      _ ≤ ∏ j : Fin (r + 1), C₁ ^ L_deg := by
          refine Finset.prod_le_prod (fun j _ => NumberField.house_nonneg _) fun j _ => ?_
          have hle : (lam j).1 ≤ L_deg := Nat.lt_succ_iff.mp (lam j).2
          calc
            NumberField.house (((α' j : 𝓞 L) : L) ^ (lam j).1)
              ≤ NumberField.house ((α' j : 𝓞 L) : L) ^ (lam j).1 := NumberField.house_pow_le _ _
            _ ≤ C₁ ^ (lam j).1 := pow_le_pow_left₀ (NumberField.house_nonneg _) (hα'_house j) _
            _ ≤ C₁ ^ L_deg := pow_le_pow_right₀ (by linarith) hle
      _ = C₁ ^ (n * L_deg) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  have hterm_house : ∀ (lam : Idx) (m : Fin r → ℕ) (M_bd l : ℕ),
      (∑ i : Fin r, m i) ≤ M_bd →
      NumberField.house ((((∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l : 𝓞 L) : L)) ≤
        C₁ ^ (H * M_bd + n * L_deg * l) := by
    intro lam m M_bd l hm
    have hcast : (((∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l : 𝓞 L) : L) =
        (∏ i : Fin r, ((γ_lam lam i : 𝓞 L) : L) ^ (m i)) * ((v_lam lam : 𝓞 L) : L) ^ l := by
      simp
    rw [hcast]
    have hprod_γ : NumberField.house (∏ i : Fin r, ((γ_lam lam i : 𝓞 L) : L) ^ (m i)) ≤ C₁ ^ (H * M_bd) := by
      calc
        NumberField.house (∏ i : Fin r, ((γ_lam lam i : 𝓞 L) : L) ^ (m i))
          ≤ ∏ i : Fin r, NumberField.house (((γ_lam lam i : 𝓞 L) : L) ^ (m i)) := house_prod_le' _ _
        _ ≤ ∏ i : Fin r, (C₁ ^ H) ^ (m i) := by
            refine Finset.prod_le_prod (fun i _ => NumberField.house_nonneg _) fun i _ => ?_
            exact (NumberField.house_pow_le _ _).trans
              (pow_le_pow_left₀ (NumberField.house_nonneg _) ((hγ_lam_house lam i).trans hH_bd1) _)
        _ = (C₁ ^ H) ^ (∑ i : Fin r, m i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ (C₁ ^ H) ^ M_bd := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) hm
        _ = C₁ ^ (H * M_bd) := (pow_mul C₁ H M_bd).symm
    have hpow_v : NumberField.house (((v_lam lam : 𝓞 L) : L) ^ l) ≤ C₁ ^ (n * L_deg * l) := by
      calc
        NumberField.house (((v_lam lam : 𝓞 L) : L) ^ l)
          ≤ NumberField.house ((v_lam lam : 𝓞 L) : L) ^ l := NumberField.house_pow_le _ _
        _ ≤ (C₁ ^ (n * L_deg)) ^ l := pow_le_pow_left₀ (NumberField.house_nonneg _) (hv_lam_house lam) l
        _ = C₁ ^ (n * L_deg * l) := (pow_mul C₁ _ l).symm
    calc
      NumberField.house ((∏ i : Fin r, ((γ_lam lam i : 𝓞 L) : L) ^ (m i)) * ((v_lam lam : 𝓞 L) : L) ^ l)
        ≤ NumberField.house (∏ i : Fin r, ((γ_lam lam i : 𝓞 L) : L) ^ (m i)) *
            NumberField.house (((v_lam lam : 𝓞 L) : L) ^ l) := NumberField.house_mul_le _ _
      _ ≤ C₁ ^ (H * M_bd) * C₁ ^ (n * L_deg * l) :=
          mul_le_mul hprod_γ hpow_v (NumberField.house_nonneg _) (by positivity)
      _ = C₁ ^ (H * M_bd + n * L_deg * l) := (pow_add C₁ _ _).symm
  -- Step 5: Construct nonzero `P : Idx → ℤ` via Siegel's Lemma (`Int.Matrix.exists_ne_zero_int_vec_norm_le`)
  let EqIdx := (Fin (h 0) × {m : Fin r → Fin (M 0) // (∑ i : Fin r, (m i).1) < M 0}) ×
    Module.Free.ChooseBasisIndex ℤ (𝓞 L)
  let A_mat : Matrix EqIdx Idx ℤ := fun eq lam =>
    (NumberField.RingOfIntegers.basis L).repr
      ((∏ i : Fin r, (γ_lam lam i) ^ (eq.1.2.1 i).1) * (v_lam lam) ^ eq.1.1.1) eq.2
  have hEq_card_le : Fintype.card EqIdx ≤ d * h 0 * (M 0) ^ r := by
    have hsub_le : Fintype.card {m : Fin r → Fin (M 0) // (∑ i : Fin r, (m i).1) < M 0} ≤
        Fintype.card (Fin r → Fin (M 0)) := Fintype.card_subtype_le _
    have hbasis_card : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) = d := by
      rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis L),
        NumberField.RingOfIntegers.rank]
    simp only [EqIdx, Fintype.card_prod, Fintype.card_fin, hbasis_card]
    calc
      h 0 * Fintype.card {m : Fin r → Fin (M 0) // (∑ i : Fin r, (m i).1) < M 0} * d
        ≤ h 0 * (M 0) ^ r * d := by
          refine Nat.mul_le_mul_right d (Nat.mul_le_mul_left (h 0) ?_)
          simpa using hsub_le
      _ = d * h 0 * (M 0) ^ r := by ring
  have hEq_pos : 0 < Fintype.card EqIdx := by
    have hh0 : 0 < h 0 := pow_pos (by omega) _
    have hM0 : 0 < M 0 := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by omega) _)
    have hsub_ne : Nonempty {m : Fin r → Fin (M 0) // (∑ i : Fin r, (m i).1) < M 0} :=
      ⟨⟨fun _ => ⟨0, hM0⟩, by simp [hM0]⟩⟩
    have hbas_ne : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) :=
      Fintype.card_pos_iff.mp (by
        rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis L),
          NumberField.RingOfIntegers.rank]; exact hd_pos)
    haveI : Nonempty EqIdx := ⟨⟨(⟨0, hh0⟩, Classical.arbitrary _), Classical.arbitrary _⟩⟩
    exact Fintype.card_pos
  have h2_le_cols : 2 * Fintype.card EqIdx ≤ Fintype.card Idx := by
    have hpow_eq : (H ^ (4 * n - 2)) ^ n = H ^ (2 * n) * (H ^ (4 * n)) ^ r := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have : r = n - 1 := by omega
      have h1 : (4 * n - 2) * n = 4 * n * n - 2 * n := by
        rw [Nat.sub_mul]
      have h2 : 2 * n + 4 * n * r = 4 * n * n - 2 * n := by
        have hnr : 4 * n * r + 4 * n = 4 * n * n := by
          calc 4 * n * r + 4 * n = 4 * n * (r + 1) := by ring
            _ = 4 * n * n := rfl
        omega
      omega
    have hC0_pow : 2 * d * 2 ^ (r * K) ≤ C_0 ^ n := by
      calc 2 * d * 2 ^ (r * K) ≤ C_0 := by dsimp [C_0]; omega
        _ = C_0 ^ 1 := (pow_one C_0).symm
        _ ≤ C_0 ^ n := Nat.pow_le_pow_right hC0_pos (by omega)
    calc
      2 * Fintype.card EqIdx ≤ 2 * (d * h 0 * (M 0) ^ r) := Nat.mul_le_mul_left 2 hEq_card_le
      _ = (2 * d * 2 ^ (r * K)) * (H ^ (2 * n) * (H ^ (4 * n)) ^ r) := by
          simp only [h, M, Nat.add_zero, Nat.sub_zero, mul_pow, ← pow_mul]
          ring
      _ ≤ C_0 ^ n * (H ^ (4 * n - 2)) ^ n := by
          rw [hpow_eq]; exact Nat.mul_le_mul_right _ hC0_pow
      _ = L_deg ^ n := (mul_pow C_0 _ n).symm
      _ ≤ (L_deg + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ L_deg) n
      _ = Fintype.card Idx := hIdx_card.symm
  have hlt_cols : Fintype.card EqIdx < Fintype.card Idx := by omega
  let A_max : ℝ := C₁ ^ (H * M 0 + n * L_deg * h 0)
  have hA_max_ge1 : 1 ≤ A_max := one_le_pow₀ (by linarith)
  letI : SeminormedAddCommGroup (Matrix EqIdx Idx ℤ) := Matrix.seminormedAddCommGroup
  have hA_mat_norm : ‖A_mat‖ ≤ C_b * A_max := by
    rw [Matrix.norm_le_iff (by positivity)]
    intro eq lam
    rw [Int.norm_eq_abs]
    have h1 := hCb ((∏ i : Fin r, (γ_lam lam i) ^ (eq.1.2.1 i).1) * (v_lam lam) ^ eq.1.1.1) eq.2
    have h2 := hterm_house lam (fun i => (eq.1.2.1 i).1) (M 0) eq.1.1.1 eq.1.2.2.le
    have h3 : C₁ ^ (H * M 0 + n * L_deg * eq.1.1.1) ≤ A_max := by
      refine pow_le_pow_right₀ (by linarith) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ eq.1.1.2.le) _
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith))
  obtain ⟨P, hP_ne0, hP_eq, hP_norm⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A_mat hlt_cols hEq_pos
  have hP_abs_le : ∀ lam : Idx, |(P lam : ℝ)| ≤ ((L_deg + 1 : ℕ) : ℝ) ^ n * (C_b * A_max) := by
    intro lam
    have h1 : |(P lam : ℝ)| ≤ ‖P‖ := by
      simpa [Int.norm_eq_abs] using norm_le_pi_norm P lam
    have hmax_le : max (1 : ℝ) ‖A_mat‖ ≤ C_b * A_max :=
      max_le (by nlinarith) hA_mat_norm
    have hexp_le : (Fintype.card EqIdx : ℝ) / ((Fintype.card Idx : ℝ) - (Fintype.card EqIdx : ℝ)) ≤ 1 := by
      have hden : (0 : ℝ) < (Fintype.card Idx : ℝ) - (Fintype.card EqIdx : ℝ) := by
        have : (Fintype.card EqIdx : ℝ) < (Fintype.card Idx : ℝ) := by exact_mod_cast hlt_cols
        linarith
      rw [div_le_one hden]
      have : (2 : ℝ) * (Fintype.card EqIdx : ℝ) ≤ (Fintype.card Idx : ℝ) := by exact_mod_cast h2_le_cols
      linarith
    have hbase_ge1 : 1 ≤ (Fintype.card Idx : ℝ) * max (1 : ℝ) ‖A_mat‖ := by
      have hcard1 : (1 : ℝ) ≤ (Fintype.card Idx : ℝ) := by
        exact_mod_cast (show 1 ≤ Fintype.card Idx by omega)
      have hm1 : (1 : ℝ) ≤ max (1 : ℝ) ‖A_mat‖ := le_max_left _ _
      nlinarith
    calc
      |(P lam : ℝ)| ≤ ‖P‖ := h1
      _ ≤ ((Fintype.card Idx : ℝ) * max 1 ‖A_mat‖) ^
            ((Fintype.card EqIdx : ℝ) / ((Fintype.card Idx : ℝ) - (Fintype.card EqIdx : ℝ))) := hP_norm
      _ ≤ ((Fintype.card Idx : ℝ) * max 1 ‖A_mat‖) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
      _ = (Fintype.card Idx : ℝ) * max 1 ‖A_mat‖ := Real.rpow_one _
      _ ≤ ((L_deg + 1 : ℕ) : ℝ) ^ n * (C_b * A_max) := by
          rw [hIdx_card, Nat.cast_pow]
          exact mul_le_mul_of_nonneg_left hmax_le (by positivity)
  have hP_van0 : ∀ (m : Fin r → ℕ) (l : ℕ), (∑ i : Fin r, m i) < M 0 → l < h 0 → ψ P m l = 0 := by
    intro m l hm hl
    have hm_i : ∀ i : Fin r, m i < M 0 := fun i =>
      lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hm
    let m_fin : {m' : Fin r → Fin (M 0) // (∑ i : Fin r, (m' i).1) < M 0} :=
      ⟨fun i => ⟨m i, hm_i i⟩, hm⟩
    apply (NumberField.RingOfIntegers.basis L).repr.injective
    ext j
    rw [map_zero, Finsupp.zero_apply]
    have hrow := congrFun hP_eq ((⟨l, hl⟩, m_fin), j)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A_mat] at hrow
    have hrhs : (NumberField.RingOfIntegers.basis L).repr (ψ P m l) j =
        ∑ lam : Idx, (NumberField.RingOfIntegers.basis L).repr
          ((∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l) j * P lam := by
      simp only [ψ, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun lam _ => ?_
      have hmul : (P lam : 𝓞 L) * (∏ i : Fin r, γ_lam lam i ^ m i) * v_lam lam ^ l =
          P lam • ((∏ i : Fin r, γ_lam lam i ^ m i) * v_lam lam ^ l) := by
        rw [zsmul_eq_mul, mul_assoc]
      rw [hmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hrhs]
    simpa [m_fin] using hrow
  -- Step 6: Extrapolation induction from `k = 0` to `k = K`
  have hA_lam : ∀ lam : Idx,
      ∑ i : Fin r, algebraMap L (Comp w) ((γ_lam lam i : 𝓞 L) : L) * Λ (Fin.castSucc i) =
      ∑ j : Fin (r + 1), ((lam j).1 : Comp w) * Λ j := by
    intro lam
    rw [Fin.sum_univ_castSucc, hΛ_rel, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [γ_lam, map_add, map_mul, map_natCast]
    ring
  have hA_lam_norm : ∀ lam : Idx,
      ‖∑ i : Fin r, algebraMap L (Comp w) ((γ_lam lam i : 𝓞 L) : L) * Λ (Fin.castSucc i)‖ ≤
        ‖(p : Comp w)‖ ^ 3 := by
    intro lam
    rw [hA_lam lam]
    refine norm_finset_sum_le w _ _ (by positivity) fun j _ => ?_
    rw [norm_mul]
    calc
      ‖((lam j).1 : Comp w)‖ * ‖Λ j‖ ≤ 1 * ‖(p : Comp w)‖ ^ 3 :=
        mul_le_mul (norm_natCast_le_one w _) (hΛ_norm3 j) (norm_nonneg _) zero_le_one
      _ = ‖(p : Comp w)‖ ^ 3 := one_mul _
  have hexp_eval_nat : ∀ (lam : Idx) (l : ℕ),
      padicExp w ((l : Comp w) *
        (∑ i : Fin r, algebraMap L (Comp w) ((γ_lam lam i : 𝓞 L) : L) * Λ (Fin.castSucc i))) =
      algebraMap L (Comp w) (((v_lam lam) ^ l : 𝓞 L) : L) := by
    intro lam l
    rw [hA_lam lam, Finset.mul_sum, padicExp_finset_sum]
    · simp only [v_lam, map_pow, map_prod]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← Nat.cast_mul, hΛ_eq j, padicExp_nat_mul_padicLog1 w (hα'_close2 j),
        add_sub_cancel, pow_mul']
    · intro j _
      rw [norm_mul, norm_mul, ← mul_assoc]
      calc
        ‖(l : Comp w)‖ * ‖((lam j).1 : Comp w)‖ * ‖Λ j‖
          ≤ 1 * 1 * ‖(p : Comp w)‖ ^ 3 :=
            mul_le_mul (mul_le_mul (norm_natCast_le_one w l) (norm_natCast_le_one w _) (norm_nonneg _) zero_le_one)
              (hΛ_norm3 j) (norm_nonneg _) (by norm_num)
        _ = ‖(p : Comp w)‖ ^ 3 := by ring
        _ ≤ ‖(p : Comp w)‖ ^ 2 := pow_le_pow_of_le_one hp_pos.le hp_lt.le (by omega)
  have hextrap : ∀ k : ℕ, k ≤ K →
      ∀ (m : Fin r → ℕ) (l : ℕ), (∑ i : Fin r, m i) < M k → l < h k → ψ P m l = 0 := by
    intro k
    induction k with
    | zero => intro _ m l hm hl; exact hP_van0 m l hm hl
    | succ k ih =>
      intro hkK m l' hm' hl'
      have hk_lt : k < K := by omega
      have hMk_eq : M k = 2 * M (k + 1) := by
        dsimp only [M]
        have hsub : K - k = (K - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ']; ring
      have hprev := ih (by omega)
      -- Build the 1-variable `expSumPS` for `m`
      let c_m : Idx → Comp w := fun lam =>
        algebraMap L (Comp w) (((P lam : 𝓞 L) * ∏ i : Fin r, (γ_lam lam i) ^ (m i) : 𝓞 L) : L)
      let A_fn : Idx → Comp w := fun lam =>
        ∑ i : Fin r, algebraMap L (Comp w) ((γ_lam lam i : 𝓞 L) : L) * Λ (Fin.castSucc i)
      have hc_m_le : ∀ lam ∈ (Finset.univ : Finset Idx), ‖c_m lam‖ ≤ 1 := fun lam _ =>
        NumberField.FinitePlace.norm_le_one L w.val _
      let f_m : ConvergentPS w (‖(p : Comp w)‖⁻¹) :=
        expSumPS w Finset.univ c_m A_fn zero_le_one hc_m_le (fun lam _ => hA_lam_norm lam)
      have hf_eval : ∀ l : ℕ, f_m.eval w (l : Comp w) = algebraMap L (Comp w) ((ψ P m l : 𝓞 L) : L) := by
        intro l
        rw [expSumPS_eval w _ _ _ _ _ _ (norm_natCast_le_one w l)]
        simp only [ψ, map_sum, map_mul]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [hexp_eval_nat lam l]
        simp only [c_m, map_mul, mul_assoc]
      have hR1 : (1 : ℝ) < ‖(p : Comp w)‖⁻¹ := (one_lt_inv₀ hp_pos).mpr hp_lt
      have hf_van : ∀ (j : Fin (h k)) (t : ℕ), t < M (k + 1) →
          (f_m.shift w zero_le_one hR1 (j.1 : Comp w) (norm_natCast_le_one w j.1)).coeff t = 0 := by
        intro j t ht
        rw [expSumPS_shift_coeff w _ _ _ _ _ _ (norm_natCast_le_one w j.1) t]
        have hnum0 : ∑ lam : Idx, c_m lam * (A_fn lam) ^ t * padicExp w ((j.1 : Comp w) * A_fn lam) = 0 := by
          have hexpand : ∀ lam : Idx, (A_fn lam) ^ t =
              ∑ σ : Fin t → Fin r,
                (∏ a : Fin t, Λ (Fin.castSucc (σ a))) *
                algebraMap L (Comp w) ((∏ i : Fin r, (γ_lam lam i) ^ (Finset.univ.filter (fun a : Fin t => σ a = i)).card : 𝓞 L) : L) := by
            intro lam
            dsimp only [A_fn]
            rw [finset_sum_pow_pi]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.prod_mul_distrib, mul_comm]
            congr 1
            rw [prod_comp_eq_prod_pow_card (fun i : Fin r => algebraMap L (Comp w) ((γ_lam lam i : 𝓞 L) : L)) σ]
            simp only [map_prod, map_pow]
          simp_rw [hexpand, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun σ _ => ?_
          let mult : Fin r → ℕ := fun i => (Finset.univ.filter (fun a : Fin t => σ a = i)).card
          have hsum_mult : ∑ i : Fin r, mult i = t := sum_card_fiber_eq σ
          have hsum_add : ∑ i : Fin r, (m i + mult i) < M k := by
            rw [Finset.sum_add_distrib, hsum_mult]; omega
          have hψ0 : ψ P (fun i => m i + mult i) j.1 = 0 := hprev _ j.1 hsum_add j.2
          calc
            ∑ lam : Idx,
                c_m lam * ((∏ a : Fin t, Λ (Fin.castSucc (σ a))) *
                  algebraMap L (Comp w) ((∏ i : Fin r, (γ_lam lam i) ^ (mult i) : 𝓞 L) : L)) *
                padicExp w ((j.1 : Comp w) * A_fn lam)
              = (∏ a : Fin t, Λ (Fin.castSucc (σ a))) *
                  algebraMap L (Comp w) ((ψ P (fun i => m i + mult i) j.1 : 𝓞 L) : L) := by
                simp only [ψ, map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun lam _ => ?_
                rw [hexp_eval_nat lam j.1]
                simp only [c_m, map_mul, map_prod, map_pow, pow_add, Finset.prod_mul_distrib]
                ring
            _ = 0 := by rw [hψ0]; simp
        rw [hnum0, zero_div]
      -- Apply multi-root `p`-adic Schwarz lemma to `f_m`!
      let pts : Fin (h k) → Comp w := fun j => (j.1 : Comp w)
      have hpts_inj : Function.Injective pts := fun a b hab =>
        Fin.ext (Nat.cast_injective hab)
      have hpts_norm : ∀ j, ‖pts j‖ ≤ 1 := fun j => norm_natCast_le_one w j.1
      have hschwarz := f_m.schwarz_multi w hR1 (h k) (M (k + 1)) pts hpts_inj hpts_norm hf_van
        (l' : Comp w) (norm_natCast_le_one w l')
      rw [hf_eval l'] at hschwarz
      have hschwarz' : ‖algebraMap L (Comp w) ((ψ P m l' : 𝓞 L) : L)‖ ≤
          ‖(p : Comp w)‖ ^ (h k * M (k + 1)) := by
        simpa [f_m, expSumPS, one_div, inv_pow, inv_inv] using hschwarz
      -- Suppose `ψ P m l' ≠ 0` and contradict via Liouville!
      by_contra hne0
      have hliouv := liouville_bound w hne0
      have hhouse_ψ : NumberField.house ((ψ P m l' : 𝓞 L) : L) ≤
          C₁ ^ ((1 + 2 * 2 ^ K + 2 * n * C_0) * H ^ (6 * n + k - 1)) := by
        have hψ_cast : ((ψ P m l' : 𝓞 L) : L) =
            ∑ lam : Idx, ((P lam : ℤ) : L) *
              (((∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l' : 𝓞 L) : L) := by
          simp only [ψ, map_sum, map_mul, map_intCast, mul_assoc]
        rw [hψ_cast]
        have hsum_le : NumberField.house (∑ lam : Idx, ((P lam : ℤ) : L) *
            (((∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l' : 𝓞 L) : L)) ≤
            ((L_deg + 1 : ℕ) : ℝ) ^ n *
              (((L_deg + 1 : ℕ) : ℝ) ^ n * (C_b * A_max) * C₁ ^ (H * M 0 + n * L_deg * h (k + 1))) := by
          refine (NumberField.house_sum_le_sum_house _ _).trans ?_
          have hcard_r : (Finset.univ : Finset Idx).card = (L_deg + 1) ^ n := by
            rw [Finset.card_univ, hIdx_card]
          calc
            ∑ lam : Idx, NumberField.house (((P lam : ℤ) : L) *
                (((∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l' : 𝓞 L) : L))
              ≤ ∑ _lam : Idx, (((L_deg + 1 : ℕ) : ℝ) ^ n * (C_b * A_max) *
                  C₁ ^ (H * M 0 + n * L_deg * h (k + 1))) := by
                refine Finset.sum_le_sum fun lam _ => ?_
                have hP_h : NumberField.house ((P lam : ℤ) : L) ≤
                    ((L_deg + 1 : ℕ) : ℝ) ^ n * (C_b * A_max) := by
                  rw [NumberField.house_intCast, Int.cast_abs]; exact hP_abs_le lam
                have ht_h : NumberField.house ((((∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l' : 𝓞 L) : L)) ≤
                    C₁ ^ (H * M 0 + n * L_deg * h (k + 1)) := by
                  have hM_le : M (k + 1) ≤ M 0 := by
                    dsimp only [M]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
                  refine (hterm_house lam m (M 0) l' (hm'.le.trans hM_le)).trans ?_
                  exact pow_le_pow_right₀ (by linarith)
                    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl'.le) _)
                exact (NumberField.house_mul_le _ _).trans
                  (mul_le_mul hP_h ht_h (NumberField.house_nonneg _) (by positivity))
            _ = ((L_deg + 1 : ℕ) : ℝ) ^ n *
                  (((L_deg + 1 : ℕ) : ℝ) ^ n * (C_b * A_max) * C₁ ^ (H * M 0 + n * L_deg * h (k + 1))) := by
                rw [Finset.sum_const, hcard_r, nsmul_eq_mul, Nat.cast_pow]
        have hpref : ((L_deg + 1 : ℕ) : ℝ) ^ n * ((L_deg + 1 : ℕ) : ℝ) ^ n * C_b ≤ C₁ ^ H := by
          have : ((L_deg + 1 : ℕ) : ℝ) ^ n * ((L_deg + 1 : ℕ) : ℝ) ^ n * C_b =
              C_b * ((C_0 * H ^ (4 * n - 2) + 1 : ℕ) : ℝ) ^ (2 * n) := by
            dsimp only [L_deg]
            rw [← pow_add, show n + n = 2 * n by ring, mul_comm]
          rw [this]; exact hH_bd2
        have hexp_bound : H + (H * M 0 + n * L_deg * h 0) + (H * M 0 + n * L_deg * h (k + 1)) ≤
            (1 + 2 * 2 ^ K + 2 * n * C_0) * H ^ (6 * n + k - 1) := by
          have hH_le : H ≤ H ^ (6 * n + k - 1) := by
            calc H = H ^ 1 := (pow_one H).symm
              _ ≤ H ^ (6 * n + k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hHM0 : H * M 0 ≤ 2 ^ K * H ^ (6 * n + k - 1) := by
            have : H * M 0 = 2 ^ K * H ^ (4 * n + 1) := by
              dsimp only [M]; rw [Nat.sub_zero, pow_succ']; ring
            rw [this]
            exact Nat.mul_le_mul_left (2 ^ K) (Nat.pow_le_pow_right (by omega) (by omega))
          have hLh0 : n * L_deg * h 0 ≤ n * C_0 * H ^ (6 * n + k - 1) := by
            have heq : n * L_deg * h 0 = n * C_0 * H ^ (6 * n - 2) := by
              dsimp only [L_deg, h]
              have hexp : 4 * n - 2 + (2 * n + 0) = 6 * n - 2 := by omega
              calc n * (C_0 * H ^ (4 * n - 2)) * H ^ (2 * n + 0)
                  = n * C_0 * (H ^ (4 * n - 2) * H ^ (2 * n + 0)) := by ring
                _ = n * C_0 * H ^ (4 * n - 2 + (2 * n + 0)) := by rw [← pow_add]
                _ = n * C_0 * H ^ (6 * n - 2) := by rw [hexp]
            rw [heq]
            exact Nat.mul_le_mul_left (n * C_0) (Nat.pow_le_pow_right (by omega) (by omega))
          have hLhk : n * L_deg * h (k + 1) = n * C_0 * H ^ (6 * n + k - 1) := by
            dsimp only [L_deg, h]
            have hexp : 4 * n - 2 + (2 * n + (k + 1)) = 6 * n + k - 1 := by omega
            calc n * (C_0 * H ^ (4 * n - 2)) * H ^ (2 * n + (k + 1))
                = n * C_0 * (H ^ (4 * n - 2) * H ^ (2 * n + (k + 1))) := by ring
              _ = n * C_0 * H ^ (4 * n - 2 + (2 * n + (k + 1))) := by rw [← pow_add]
              _ = n * C_0 * H ^ (6 * n + k - 1) := by rw [hexp]
          calc
            H + (H * M 0 + n * L_deg * h 0) + (H * M 0 + n * L_deg * h (k + 1))
              ≤ H ^ (6 * n + k - 1) + (2 ^ K * H ^ (6 * n + k - 1) + n * C_0 * H ^ (6 * n + k - 1)) +
                  (2 ^ K * H ^ (6 * n + k - 1) + n * C_0 * H ^ (6 * n + k - 1)) := by omega
            _ = (1 + 2 * 2 ^ K + 2 * n * C_0) * H ^ (6 * n + k - 1) := by ring
        have hreassoc : ((L_deg + 1 : ℕ) : ℝ) ^ n *
            (((L_deg + 1 : ℕ) : ℝ) ^ n * (C_b * A_max) * C₁ ^ (H * M 0 + n * L_deg * h (k + 1))) =
            (((L_deg + 1 : ℕ) : ℝ) ^ n * ((L_deg + 1 : ℕ) : ℝ) ^ n * C_b) *
            (A_max * C₁ ^ (H * M 0 + n * L_deg * h (k + 1))) := by ring
        calc
          NumberField.house (∑ lam : Idx, ((P lam : ℤ) : L) *
              (((∏ i : Fin r, (γ_lam lam i) ^ (m i)) * (v_lam lam) ^ l' : 𝓞 L) : L))
            ≤ (((L_deg + 1 : ℕ) : ℝ) ^ n * ((L_deg + 1 : ℕ) : ℝ) ^ n * C_b) *
                (A_max * C₁ ^ (H * M 0 + n * L_deg * h (k + 1))) := hreassoc ▸ hsum_le
          _ ≤ C₁ ^ H * (C₁ ^ (H * M 0 + n * L_deg * h 0) * C₁ ^ (H * M 0 + n * L_deg * h (k + 1))) :=
              mul_le_mul_of_nonneg_right hpref (by positivity)
          _ = C₁ ^ (H + (H * M 0 + n * L_deg * h 0) + (H * M 0 + n * L_deg * h (k + 1))) := by
              rw [← pow_add, ← pow_add, ← add_assoc]
          _ ≤ C₁ ^ ((1 + 2 * 2 ^ K + 2 * n * C_0) * H ^ (6 * n + k - 1)) :=
              pow_le_pow_right₀ (by linarith) hexp_bound
      have hschwarz_exp : H ^ (6 * n + k) ≤ h k * M (k + 1) := by
        have h1 : h k * M (k + 1) = 2 ^ (K - (k + 1)) * H ^ (6 * n + k) := by
          dsimp only [h, M]
          rw [mul_left_comm, ← pow_add]
          congr 2; omega
        rw [h1]
        exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
      have hnorm_p_le : ‖(p : Comp w)‖ ^ (h k * M (k + 1)) ≤ ‖(p : Comp w)‖ ^ (H ^ (6 * n + k)) :=
        pow_le_pow_of_le_one hp_pos.le hp_lt.le hschwarz_exp
      have hprod_lt1 : NumberField.house ((ψ P m l' : 𝓞 L) : L) ^ d *
          ‖algebraMap L (Comp w) ((ψ P m l' : 𝓞 L) : L)‖ < 1 := by
        have hpow_split : H ^ (6 * n + k) = H * H ^ (6 * n + k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        calc
          NumberField.house ((ψ P m l' : 𝓞 L) : L) ^ d *
              ‖algebraMap L (Comp w) ((ψ P m l' : 𝓞 L) : L)‖
            ≤ (C₁ ^ ((1 + 2 * 2 ^ K + 2 * n * C_0) * H ^ (6 * n + k - 1))) ^ d *
                ‖(p : Comp w)‖ ^ (H ^ (6 * n + k)) :=
              mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_ψ d)
                (hschwarz'.trans hnorm_p_le) (norm_nonneg _) (by positivity)
          _ = (C₁ ^ E_const * ‖(p : Comp w)‖ ^ H) ^ (H ^ (6 * n + k - 1)) := by
              rw [hpow_split, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              dsimp only [E_const]
              congr 1; congr 1; ring
          _ < 1 := pow_lt_one₀ (by positivity) hH_contra (pow_ne_zero _ (by omega))
      exact not_lt_of_ge hliouv hprod_lt1
  -- Step 7: At `k = K`, apply Vandermonde determinant to deduce `P = 0`!
  have hN_lt_hK : Fintype.card Idx < h K := by
    rw [hIdx_card]
    dsimp only [h]
    have hL1 : L_deg + 1 < H ^ (4 * n - 1) := by
      have hpow1 : 1 ≤ H ^ (4 * n - 2) := Nat.one_le_pow _ _ (by omega)
      have hmul : (C_0 + 1) * H ^ (4 * n - 2) < H * H ^ (4 * n - 2) :=
        Nat.mul_lt_mul_of_pos_right hH_gtC0 (by omega)
      have hexp1 : 4 * n - 2 + 1 = 4 * n - 1 := by omega
      calc L_deg + 1 = C_0 * H ^ (4 * n - 2) + 1 := rfl
        _ ≤ C_0 * H ^ (4 * n - 2) + H ^ (4 * n - 2) := Nat.add_le_add_left hpow1 _
        _ = (C_0 + 1) * H ^ (4 * n - 2) := by ring
        _ < H * H ^ (4 * n - 2) := hmul
        _ = H ^ (4 * n - 1) := by rw [← pow_succ', hexp1]
    calc
      (L_deg + 1) ^ n < (H ^ (4 * n - 1)) ^ n := Nat.pow_lt_pow_left hL1 (by omega)
      _ = H ^ ((4 * n - 1) * n) := (pow_mul H _ n).symm
      _ ≤ H ^ (2 * n + K) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          dsimp only [K]
          have : (4 * n - 1) * n ≤ 4 * n * n := Nat.mul_le_mul_right n (Nat.sub_le _ _)
          nlinarith
  have hv_inj : Function.Injective (fun lam : Idx => ((v_lam lam : 𝓞 L) : L)) := by
    intro lam₁ lam₂ heq
    have hv_eq : v_lam lam₁ = v_lam lam₂ := Subtype.ext heq
    have hprod_eq : (∏ j : Fin (r + 1), α' j ^ (lam₁ j).1) =
        ∏ j : Fin (r + 1), α' j ^ (lam₂ j).1 := by
      apply Units.ext
      change (Units.coeHom (𝓞 L)) (∏ j : Fin (r + 1), α' j ^ (lam₁ j).1) =
        (Units.coeHom (𝓞 L)) (∏ j : Fin (r + 1), α' j ^ (lam₂ j).1)
      simp only [map_prod, map_pow]
      exact hv_eq
    have hprod1 : (∏ j : Fin (r + 1), α' j ^ (((lam₁ j).1 : ℤ) - ((lam₂ j).1 : ℤ))) = 1 := by
      have hterm : ∀ j : Fin (r + 1),
          α' j ^ (((lam₁ j).1 : ℤ) - ((lam₂ j).1 : ℤ)) = α' j ^ (lam₁ j).1 / α' j ^ (lam₂ j).1 :=
        fun j => by rw [zpow_sub, zpow_natCast, zpow_natCast, div_eq_mul_inv]
      simp_rw [hterm, Finset.prod_div_distrib, hprod_eq, div_self']
    funext j
    have hj := hα'_indep _ hprod1 j
    exact Fin.ext (by omega)
  let N := Fintype.card Idx
  let e : Fin N ≃ Idx := (Fintype.equivFin Idx).symm
  let wv : Fin N → L := fun a => ((v_lam (e a) : 𝓞 L) : L)
  have hwv_inj : Function.Injective wv := hv_inj.comp e.injective
  have hdet_ne0 : (Matrix.vandermonde wv).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hwv_inj
  let VM : Matrix (Fin N) (Fin N) L := (Matrix.vandermonde wv).transpose
  have hM_mulVec : VM.mulVec (fun a : Fin N => (P (e a) : L)) = 0 := by
    ext b
    simp only [VM, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hb_lt : b.1 < h K := lt_trans b.2 hN_lt_hK
    have hMK_pos : 0 < M K := by dsimp [M]; positivity
    have hψ0 := hextrap K le_rfl (fun _ => 0) b.1 (by simpa using hMK_pos) hb_lt
    have hcast0 : ((ψ P (fun _ => 0) b.1 : 𝓞 L) : L) = 0 := by rw [hψ0]; simp
    rw [← hcast0]
    simp only [ψ, pow_zero, Finset.prod_const_one, mul_one, map_sum, map_mul, map_intCast, map_pow]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => by simp [wv]; ring
  have hdetT_ne0 : VM.det ≠ 0 := by dsimp only [VM]; rwa [Matrix.det_transpose]
  have hPe0 : (fun a : Fin N => (P (e a) : L)) = 0 := by
    have hinv : VM⁻¹ * VM = 1 := Matrix.nonsing_inv_mul VM (isUnit_iff_ne_zero.mpr hdetT_ne0)
    calc
      (fun a : Fin N => (P (e a) : L))
        = (1 : Matrix (Fin N) (Fin N) L).mulVec (fun a : Fin N => (P (e a) : L)) :=
            (Matrix.one_mulVec _).symm
      _ = (VM⁻¹ * VM).mulVec (fun a : Fin N => (P (e a) : L)) := by rw [hinv]
      _ = VM⁻¹.mulVec (VM.mulVec (fun a : Fin N => (P (e a) : L))) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = VM⁻¹.mulVec 0 := by rw [hM_mulVec]
      _ = 0 := Matrix.mulVec_zero _
  apply hP_ne0
  funext lam
  have ha := congrFun hPe0 (e.symm lam)
  simp only [Equiv.apply_symm_apply, Pi.zero_apply] at ha
  exact Int.cast_eq_zero.mp ha

private theorem brumer_padic_baker {n : ℕ} (α : Fin n → (𝓞 L)ˣ)
    (hα : ∀ a : Fin n → ℤ, (∏ i, α i ^ a i) = 1 → ∀ i, a i = 0)
    (β : Fin n → L)
    (hrel : ∑ i, algebraMap L (Comp w) (β i) * localLog w.val (α i) = 0) :
    ∀ i, β i = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ r =>
    cases r with
    | zero =>
      have hi0 : i₀ = 0 := Fin.ext (by omega)
      subst hi0
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hrel
      have hnot_fin : ¬ IsOfFinOrder (α 0) := by
        intro hfin
        obtain ⟨k, hk_pos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
        have h0 := hα (fun _ => (k : ℤ)) (by simpa [zpow_natCast] using hk) 0
        omega
      have hlog_ne0 : localLog w.val (α 0) ≠ 0 := localLog_ne_zero_of_not_isOfFinOrder w hnot_fin
      have hβ0 : algebraMap L (Comp w) (β 0) = 0 := (mul_eq_zero.mp hrel).resolve_right hlog_ne0
      exact hi₀ ((algebraMap L (Comp w)).injective (by simpa using hβ0))
    | succ r' =>
      let r := r' + 1
      let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap i₀ (Fin.last r)
      let α₁ : Fin (r + 1) → (𝓞 L)ˣ := fun j => α (σ j)
      let β₁ : Fin (r + 1) → L := fun j => β (σ j)
      have hβ_last : β₁ (Fin.last r) ≠ 0 := by simpa [β₁, σ] using hi₀
      have hα₁_indep : ∀ a : Fin (r + 1) → ℤ, (∏ j, α₁ j ^ a j) = 1 → ∀ j, a j = 0 := by
        intro a ha j
        have ha' : (∏ k, α k ^ a (σ.symm k)) = 1 := by
          rw [← Equiv.prod_comp σ]
          simpa [α₁] using ha
        simpa using hα (fun k => a (σ.symm k)) ha' (σ j)
      have hrel₁ : ∑ j, algebraMap L (Comp w) (β₁ j) * localLog w.val (α₁ j) = 0 := by
        rw [← hrel]
        exact Equiv.sum_comp σ (fun k => algebraMap L (Comp w) (β k) * localLog w.val (α k))
      rw [Fin.sum_univ_castSucc] at hrel₁
      let γ : Fin r → L := fun i => -β₁ (Fin.castSucc i) / β₁ (Fin.last r)
      have hrel_γ : localLog w.val (α₁ (Fin.last r)) =
          ∑ i : Fin r, algebraMap L (Comp w) (γ i) * localLog w.val (α₁ (Fin.castSucc i)) := by
        have hlast_ne : algebraMap L (Comp w) (β₁ (Fin.last r)) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap L (Comp w)).injective).mpr hβ_last
        apply mul_left_cancel₀ hlast_ne
        rw [Finset.mul_sum]
        have hsum_eq : ∑ i : Fin r, algebraMap L (Comp w) (β₁ (Fin.last r)) *
            (algebraMap L (Comp w) (γ i) * localLog w.val (α₁ (Fin.castSucc i))) =
            -∑ i : Fin r, algebraMap L (Comp w) (β₁ (Fin.castSucc i)) * localLog w.val (α₁ (Fin.castSucc i)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [γ]
          rw [map_div₀, map_neg, ← mul_assoc, mul_div_cancel₀ _ hlast_ne, neg_mul]
        rw [hsum_eq]
        linear_combination hrel₁
      obtain ⟨D, hD_pos, γ_int, hγ_int⟩ := exists_common_nat_mul_ringOfIntegers (L := L) γ
      let α₂ : Fin (r + 1) → (𝓞 L)ˣ :=
        Fin.snoc (fun i : Fin r => α₁ (Fin.castSucc i)) (α₁ (Fin.last r) ^ D)
      have hα₂_indep : ∀ a : Fin (r + 1) → ℤ, (∏ j, α₂ j ^ a j) = 1 → ∀ j, a j = 0 := by
        intro a ha
        let a' : Fin (r + 1) → ℤ :=
          Fin.snoc (fun i : Fin r => a (Fin.castSucc i)) ((D : ℤ) * a (Fin.last r))
        have ha' : (∏ j, α₁ j ^ a' j) = 1 := by
          rw [Fin.prod_univ_castSucc] at ha ⊢
          simpa [α₂, a', Fin.snoc_castSucc, Fin.snoc_last, ← zpow_natCast, ← zpow_mul] using ha
        have h0 := hα₁_indep a' ha'
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · have hlast := h0 (Fin.last r)
          simp only [a', Fin.snoc_last] at hlast
          exact (mul_eq_zero.mp hlast).resolve_left (Int.natCast_ne_zero.mpr hD_pos.ne')
        · simpa [a', Fin.snoc_castSucc] using h0 (Fin.castSucc i)
      have hrel₂ : localLog w.val (α₂ (Fin.last r)) =
          ∑ i : Fin r, algebraMap L (Comp w) (γ_int i : L) * localLog w.val (α₂ (Fin.castSucc i)) := by
        simp only [α₂, Fin.snoc_last, Fin.snoc_castSucc, localLog_pow w, hrel_γ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← map_natCast (algebraMap L (Comp w)) D, ← map_mul, hγ_int i]
      exact brumer_padic_baker_int w (Nat.succ_pos r') α₂ hα₂_indep γ_int hrel₂

end NormedCompletion

/-! ## Phase 3: Abelian Galois Character Reduction (Ax 1965 / Brumer 1967) -/

section GaloisReduction

private lemma exists_placeAbove (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime] :
    Nonempty (PlaceAbove L p) := by
  have hp_not_unit : ¬ IsUnit (p : 𝓞 L) := by
    intro hunit
    have hnorm_unit : IsUnit (Algebra.norm ℤ (p : 𝓞 L)) := hunit.map (Algebra.norm ℤ)
    have hnorm_val : Algebra.norm ℤ (p : 𝓞 L) = (p : ℤ) ^ (Module.finrank ℚ L) := by
      have h1 : (p : 𝓞 L) = algebraMap ℤ (𝓞 L) (p : ℤ) := by simp
      rw [h1, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
    rw [hnorm_val] at hnorm_unit
    have hdvd : (p : ℤ) ∣ 1 := by
      have hd : 1 ≤ Module.finrank ℚ L := Module.finrank_pos
      have hpow_dvd : (p : ℤ) ^ Module.finrank ℚ L ∣ 1 := isUnit_iff_dvd_one.mp hnorm_unit
      exact (dvd_pow_self (p : ℤ) (by omega)).trans hpow_dvd
    have hp_dvd : p ∣ 1 := by exact_mod_cast hdvd
    exact Nat.Prime.not_dvd_one Fact.out hp_dvd
  have hspan_ne_top : Ideal.span {(p : 𝓞 L)} ≠ ⊤ := by
    intro htop
    exact hp_not_unit (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨M, hM_max, hle⟩ := Ideal.exists_le_maximal _ hspan_ne_top
  have hp_mem : (p : 𝓞 L) ∈ M := hle (Ideal.subset_span (Set.mem_singleton _))
  have hp_ne0 : (p : 𝓞 L) ≠ 0 := by
    intro h0
    have hL0 : (p : L) = 0 := by exact_mod_cast congrArg (algebraMap (𝓞 L) L) h0
    exact Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out) hL0
  have hM_ne_bot : M ≠ ⊥ := fun hbot => hp_ne0 (by rwa [hbot] at hp_mem)
  exact ⟨⟨⟨M, hM_max.isPrime, hM_ne_bot⟩, hp_mem⟩⟩

private def mapRingOfIntegers {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) : 𝓞 K₁ →+* 𝓞 K₂ where
  toFun x := ⟨φ (x : K₁), (NumberField.RingOfIntegers.isIntegral_coe x).map φ.toIntAlgHom⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ (x : K₁) (y : K₁))
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ (x : K₁) (y : K₁))

private lemma mapRingOfIntegers_coe {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) (x : 𝓞 K₁) :
    ((mapRingOfIntegers φ x : 𝓞 K₂) : K₂) = φ (x : K₁) := rfl

private lemma mapRingOfIntegers_injective {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) :
    Function.Injective (mapRingOfIntegers φ) := fun x y h =>
  Subtype.ext (φ.injective (congrArg Subtype.val h))

private def mapUnits {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) : (𝓞 K₁)ˣ →* (𝓞 K₂)ˣ :=
  Units.map (mapRingOfIntegers φ).toMonoidHom

private lemma mapUnits_injective {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (φ : K₁ →+* K₂) :
    Function.Injective (mapUnits φ) := fun u v h =>
  Units.ext (mapRingOfIntegers_injective φ (congrArg Units.val h))

private def comapPlaceAbove {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] {p : ℕ} [Fact p.Prime]
    (φ : K₁ →+* K₂) (v₂ : PlaceAbove K₂ p) : PlaceAbove K₁ p :=
  let I : Ideal (𝓞 K₁) := Ideal.comap (mapRingOfIntegers φ) v₂.val.asIdeal
  have hp_mem : (p : 𝓞 K₁) ∈ I := by
    change mapRingOfIntegers φ (p : 𝓞 K₁) ∈ v₂.val.asIdeal
    rw [map_natCast]; exact v₂.property
  have hp_ne0 : (p : 𝓞 K₁) ≠ 0 := by
    intro h0
    have hK0 : (p : K₁) = 0 := by exact_mod_cast congrArg (algebraMap (𝓞 K₁) K₁) h0
    exact Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out) hK0
  ⟨⟨I, Ideal.IsPrime.comap _, fun hbot => hp_ne0 (by rwa [hbot] at hp_mem)⟩, hp_mem⟩

private lemma exists_continuous_completion_map {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] {p : ℕ} [Fact p.Prime]
    (φ : K₁ →+* K₂) (v₂ : PlaceAbove K₂ p) :
    let v₁ := comapPlaceAbove φ v₂
    ∃ Ψ : v₁.val.adicCompletion K₁ →+* v₂.val.adicCompletion K₂,
      Continuous Ψ ∧
      (∀ x : K₁, Ψ (algebraMap K₁ (v₁.val.adicCompletion K₁) x) =
        algebraMap K₂ (v₂.val.adicCompletion K₂) (φ x)) ∧
      (∀ u : (𝓞 K₁)ˣ, Ψ (localLog v₁.val u) = localLog v₂.val (mapUnits φ u)) := by
  intro v₁
  have hmem_iff : ∀ a : 𝓞 K₁, a ∈ v₁.val.asIdeal ↔ mapRingOfIntegers φ a ∈ v₂.val.asIdeal :=
    fun _ => Iff.rfl
  -- Step 1: Valuation dominance `v₁ x ≤ exp(-N) → v₂ (φ x) ≤ exp(-N)`
  obtain ⟨π_K, hπ_K⟩ := v₁.val.valuation_exists_uniformizer K₁
  have hπ_mem : π_K ∈ v₁.val.valuationSubringAtPrime K₁ := by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    show v₁.val.valuation K₁ π_K ≤ 1
    rw [hπ_K]
    exact le_of_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  obtain ⟨⟨π, π_den⟩, hπ_eq⟩ := IsLocalization.surj v₁.val.asIdeal.primeCompl
    (⟨π_K, hπ_mem⟩ : v₁.val.valuationSubringAtPrime K₁)
  have hπ_den_val : v₁.val.valuation K₁ (π_den.1 : K₁) = 1 := by
    have h1 := v₁.val.valuation_of_algebraMap (K := K₁) π_den.1
    exact h1.trans ((HeightOneSpectrum.intValuation_eq_one_iff (v := v₁.val)).mpr π_den.2)
  have hπ_val : v₁.val.valuation K₁ (π : K₁) = WithZero.exp (-1 : ℤ) := by
    have heq : π_K * (π_den.1 : K₁) = (π : K₁) := by
      have hsub := congrArg Subtype.val hπ_eq
      simpa only [MulMemClass.coe_mul, ValuationSubring.algebraMap_apply,
        IsScalarTower.algebraMap_apply (𝓞 K₁) (v₁.val.valuationSubringAtPrime K₁) K₁] using hsub
    rw [← heq, map_mul, hπ_K, hπ_den_val, mul_one]
  have hπ_ne0 : (π : K₁) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ_val; exact WithZero.zero_ne_coe hπ_val
  have hπ_ideal : π ∈ v₁.val.asIdeal := by
    rw [← v₁.val.valuation_lt_one_iff_mem (K := K₁)]
    change v₁.val.valuation K₁ (π : K₁) < 1
    rw [hπ_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hφπ_val : v₂.val.valuation K₂ (φ (π : K₁)) ≤ WithZero.exp (-1 : ℤ) := by
    have hlt : v₂.val.valuation K₂ (φ (π : K₁)) < 1 := by
      rw [← mapRingOfIntegers_coe φ π]
      exact (v₂.val.valuation_lt_one_iff_mem _).mpr ((hmem_iff π).mp hπ_ideal)
    by_cases h0 : v₂.val.valuation K₂ (φ (π : K₁)) = 0
    · simp [h0]
    · rw [← WithZero.exp_log h0] at hlt ⊢
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      exact WithZero.exp_le_exp.mpr (by omega)
  have hval_dom : ∀ (N : ℕ) (x : K₁),
      v₁.val.valuation K₁ x ≤ WithZero.exp (-(N : ℤ)) →
      v₂.val.valuation K₂ (φ x) ≤ WithZero.exp (-(N : ℤ)) := by
    intro N x hx
    let r : K₁ := x / (π : K₁) ^ N
    have hx_eq : x = r * (π : K₁) ^ N := (div_mul_cancel₀ x (pow_ne_zero N hπ_ne0)).symm
    have hπN : (v₁.val.valuation K₁ (π : K₁)) ^ N = WithZero.exp (-(N : ℤ)) := by
      rw [hπ_val, ← WithZero.exp_nsmul]; exact congrArg WithZero.exp (by simp)
    have hr_le : v₁.val.valuation K₁ r ≤ 1 := by
      have hmul : v₁.val.valuation K₁ r * WithZero.exp (-(N : ℤ)) ≤ WithZero.exp (-(N : ℤ)) := by
        calc v₁.val.valuation K₁ r * WithZero.exp (-(N : ℤ))
            = v₁.val.valuation K₁ r * (v₁.val.valuation K₁ (π : K₁)) ^ N := by rw [hπN]
          _ = v₁.val.valuation K₁ (r * (π : K₁) ^ N) := by rw [map_mul, map_pow]
          _ = v₁.val.valuation K₁ x := by rw [← hx_eq]
          _ ≤ WithZero.exp (-(N : ℤ)) := hx
      have hmul' := mul_le_mul' hmul (le_refl (WithZero.exp (N : ℤ)))
      simpa [mul_assoc, ← WithZero.exp_add] using hmul'
    have hr_mem : r ∈ v₁.val.valuationSubringAtPrime K₁ := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]; exact hr_le
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj v₁.val.asIdeal.primeCompl
      (⟨r, hr_mem⟩ : v₁.val.valuationSubringAtPrime K₁)
    have hr_eq : r * (b.1 : K₁) = (a : K₁) := by
      have hsub := congrArg Subtype.val hab
      simpa only [MulMemClass.coe_mul, ValuationSubring.algebraMap_apply,
        IsScalarTower.algebraMap_apply (𝓞 K₁) (v₁.val.valuationSubringAtPrime K₁) K₁] using hsub
    have hφb_val : v₂.val.valuation K₂ (φ (b.1 : K₁)) = 1 := by
      rw [← mapRingOfIntegers_coe φ b.1, HeightOneSpectrum.valuation_of_algebraMap]
      exact (HeightOneSpectrum.intValuation_eq_one_iff (v := v₂.val)).mpr (mt (hmem_iff b.1).mpr b.2)
    have hφa_le : v₂.val.valuation K₂ (φ (a : K₁)) ≤ 1 := by
      rw [← mapRingOfIntegers_coe φ a]
      exact v₂.val.valuation_le_one (mapRingOfIntegers φ a)
    have hφr_le : v₂.val.valuation K₂ (φ r) ≤ 1 := by
      calc v₂.val.valuation K₂ (φ r)
          = v₂.val.valuation K₂ (φ r) * 1 := (mul_one _).symm
        _ = v₂.val.valuation K₂ (φ r) * v₂.val.valuation K₂ (φ (b.1 : K₁)) := by rw [hφb_val]
        _ = v₂.val.valuation K₂ (φ (r * (b.1 : K₁))) := by rw [map_mul, map_mul]
        _ = v₂.val.valuation K₂ (φ (a : K₁)) := by rw [hr_eq]
        _ ≤ 1 := hφa_le
    calc v₂.val.valuation K₂ (φ x)
        = v₂.val.valuation K₂ (φ (r * (π : K₁) ^ N)) := by rw [← hx_eq]
      _ = v₂.val.valuation K₂ (φ r) * (v₂.val.valuation K₂ (φ (π : K₁))) ^ N := by
            rw [map_mul, map_pow, map_mul, map_pow]
      _ ≤ 1 * (WithZero.exp (-1 : ℤ)) ^ N := mul_le_mul' hφr_le (pow_le_pow_left' hφπ_val N)
      _ = WithZero.exp (-(N : ℤ)) := by
            rw [one_mul, ← WithZero.exp_nsmul]; exact congrArg WithZero.exp (by simp)
  -- Step 2: Uniform continuity on `WithVal (v₁.val.valuation K₁)` and extension to completion
  let α := WithVal (v₁.val.valuation K₁)
  let e_coe : α →+* v₁.val.adicCompletion K₁ :=
    (HeightOneSpectrum.adicCompletion.equiv K₁ v₁.val).symm.toRingHom.comp
      UniformSpace.Completion.coeRingHom
  have h_ui : IsUniformInducing e_coe :=
    (HeightOneSpectrum.adicCompletion.uniformEquiv K₁ v₁.val).symm.isUniformInducing.comp
      (UniformSpace.Completion.isUniformInducing_coe α)
  have h_dense : DenseRange e_coe :=
    (HeightOneSpectrum.adicCompletion.uniformEquiv K₁ v₁.val).symm.surjective.denseRange.comp
      UniformSpace.Completion.denseRange_coe
      (HeightOneSpectrum.adicCompletion.uniformEquiv K₁ v₁.val).symm.continuous
  let f : α →+* v₂.val.adicCompletion K₂ :=
    (algebraMap K₂ (v₂.val.adicCompletion K₂)).comp
      (φ.comp (WithVal.equiv (v₁.val.valuation K₁)).toRingHom)
  have hf_val : ∀ x : α,
      Valued.v (f x) = v₂.val.valuation K₂ (φ (WithVal.equiv (v₁.val.valuation K₁) x)) := fun x =>
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v₂.val _
  have hf_uc : UniformContinuous f := by
    refine uniformContinuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero,
      (Valued.hasBasis_nhds_zero α _).tendsto_iff
        (Valued.hasBasis_nhds_zero (v₂.val.adicCompletion K₂) _)]
    intro γ _
    let emb := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
    have hemb0 : emb ≠ 0 := MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ
    let N : ℕ := (WithZero.log emb).natAbs + 1
    have hN_lt : WithZero.exp (-(N : ℤ)) < emb := by
      rw [← WithZero.exp_log hemb0, WithZero.exp_lt_exp]; dsimp [N]; omega
    let πN : α := (WithVal.equiv (v₁.val.valuation K₁)).symm ((π : K₁) ^ N)
    have hπN_val : Valued.v (R := α) πN = WithZero.exp (-(N : ℤ)) := by
      change v₁.val.valuation K₁ ((π : K₁) ^ N) = WithZero.exp (-(N : ℤ))
      rw [map_pow, hπ_val, ← WithZero.exp_nsmul]
      exact congrArg WithZero.exp (by simp)
    refine ⟨Units.mk0 (Valued.v.restrict πN) (by
      intro h0
      have hv0 : Valued.v πN = 0 := by simpa [Valuation.restrict_def] using h0
      rw [hπN_val] at hv0
      exact WithZero.coe_ne_zero hv0), trivial, ?_⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff, hπN_val] at hx
    have hx_v1 : v₁.val.valuation K₁ (WithVal.equiv (v₁.val.valuation K₁) x) ≤ WithZero.exp (-(N : ℤ)) :=
      le_of_lt hx
    simp only [Set.mem_ofPred_eq]
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact lt_of_le_of_lt (by rw [hf_val x]; exact hval_dom N _ hx_v1) hN_lt
  let Ψ : v₁.val.adicCompletion K₁ →+* v₂.val.adicCompletion K₂ :=
    IsDenseInducing.extendRingHom h_ui h_dense hf_uc
  have hΨ_cont : Continuous Ψ :=
    (uniformContinuous_uniformly_extend h_ui h_dense hf_uc).continuous
  have hΨ_coe : ∀ x : K₁, Ψ (algebraMap K₁ (v₁.val.adicCompletion K₁) x) =
      algebraMap K₂ (v₂.val.adicCompletion K₂) (φ x) := by
    intro x
    let a : α := (WithVal.equiv (v₁.val.valuation K₁)).symm x
    have ha : e_coe a = algebraMap K₁ (v₁.val.adicCompletion K₁) x := rfl
    rw [← ha]
    have hext : Ψ (e_coe a) = f a :=
      IsDenseInducing.extend_eq ⟨h_ui.isInducing, h_dense⟩ hf_uc.continuous a
    have hfa : f a = algebraMap K₂ (v₂.val.adicCompletion K₂) (φ x) := by
      change algebraMap K₂ (v₂.val.adicCompletion K₂)
        (φ (WithVal.equiv (v₁.val.valuation K₁) ((WithVal.equiv (v₁.val.valuation K₁)).symm x))) = _
      rw [RingEquiv.apply_symm_apply]
    rw [hext, hfa]
  refine ⟨Ψ, hΨ_cont, hΨ_coe, fun u => ?_⟩
  -- Step 3: `Ψ (localLog v₁ u) = localLog v₂ (mapUnits φ u)`
  have := charZero_comp v₂
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := exists_pow_unit_close v₁ (fun _ : Fin 1 => u) 2
  obtain ⟨N₂, hN₂_pos, hN₂⟩ := exists_pow_unit_close v₂ (fun _ : Fin 1 => mapUnits φ u) 2
  let N : ℕ := N₁ * N₂
  have hN_pos : 0 < N := Nat.mul_pos hN₁_pos hN₂_pos
  have hpow_lt1 : ∀ {K : Type} [Field K] [NumberField K] (v : PlaceAbove K p) (x : Comp v),
      ‖x - 1‖ < 1 → ∀ k : ℕ, ‖x ^ k - 1‖ < 1 := by
    intro K _ _ v x hx k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : x ^ (k + 1) - 1 = (x ^ k - 1) + (x - 1) + (x ^ k - 1) * (x - 1) := by ring
      rw [heq]
      have hmul : ‖(x ^ k - 1) * (x - 1)‖ < 1 := by
        rw [norm_mul]
        calc ‖x ^ k - 1‖ * ‖x - 1‖ ≤ ‖x ^ k - 1‖ * 1 :=
              mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
          _ = ‖x ^ k - 1‖ := mul_one _
          _ < 1 := ih
      exact (norm_add_le_max v _ _).trans_lt (max_lt ((norm_add_le_max v _ _).trans_lt (max_lt ih hx)) hmul)
  have hu1_lt : ‖algebraMap K₁ (Comp v₁) (((u ^ N : (𝓞 K₁)ˣ) : 𝓞 K₁) : K₁) - 1‖ < 1 := by
    have h1 : ‖algebraMap K₁ (Comp v₁) (((u ^ N₁ : (𝓞 K₁)ˣ) : 𝓞 K₁) : K₁) - 1‖ < 1 :=
      (hN₁ 0).trans_lt (by nlinarith [norm_prime_pos v₁, norm_prime_lt_one v₁])
    have heq : algebraMap K₁ (Comp v₁) (((u ^ N : (𝓞 K₁)ˣ) : 𝓞 K₁) : K₁) =
        (algebraMap K₁ (Comp v₁) (((u ^ N₁ : (𝓞 K₁)ˣ) : 𝓞 K₁) : K₁)) ^ N₂ := by
      simp [N, pow_mul]
    rw [heq]
    exact hpow_lt1 v₁ _ h1 N₂
  have hu2_lt : ‖algebraMap K₂ (Comp v₂) ((((mapUnits φ u) ^ N : (𝓞 K₂)ˣ) : 𝓞 K₂) : K₂) - 1‖ < 1 := by
    have h2 : ‖algebraMap K₂ (Comp v₂) ((((mapUnits φ u) ^ N₂ : (𝓞 K₂)ˣ) : 𝓞 K₂) : K₂) - 1‖ < 1 :=
      (hN₂ 0).trans_lt (by nlinarith [norm_prime_pos v₂, norm_prime_lt_one v₂])
    have heq : algebraMap K₂ (Comp v₂) ((((mapUnits φ u) ^ N : (𝓞 K₂)ˣ) : 𝓞 K₂) : K₂) =
        (algebraMap K₂ (Comp v₂) ((((mapUnits φ u) ^ N₂ : (𝓞 K₂)ˣ) : 𝓞 K₂) : K₂)) ^ N₁ := by
      simp [N, mul_comm N₁ N₂, pow_mul]
    rw [heq]
    exact hpow_lt1 v₂ _ h2 N₁
  have hlogN : Ψ (localLog v₁.val (u ^ N)) = localLog v₂.val ((mapUnits φ u) ^ N) := by
    rw [localLog_eq_padicLog1_of_lt_one v₁ (u ^ N) hu1_lt,
      localLog_eq_padicLog1_of_lt_one v₂ ((mapUnits φ u) ^ N) hu2_lt]
    let z₁ : Comp v₁ := algebraMap K₁ (Comp v₁) (((u ^ N : (𝓞 K₁)ˣ) : 𝓞 K₁) : K₁) - 1
    let z₂ : Comp v₂ := algebraMap K₂ (Comp v₂) ((((mapUnits φ u) ^ N : (𝓞 K₂)ˣ) : 𝓞 K₂) : K₂) - 1
    have hΨz : Ψ z₁ = z₂ := by
      simp only [z₁, z₂, map_sub, map_one, hΨ_coe]
      congr 2
      have hpow : (((mapUnits φ u ^ N : (𝓞 K₂)ˣ) : 𝓞 K₂) : K₂) =
          φ (((u ^ N : (𝓞 K₁)ˣ) : 𝓞 K₁) : K₁) := by
        simp only [Units.val_pow_eq_pow_val, map_pow, mapUnits, Units.coe_map]
        rfl
      rw [hpow]
    have hsum1 := (summable_log1 v₁ hu1_lt).hasSum
    have hsum2 := hsum1.map Ψ.toAddMonoidHom hΨ_cont
    have htsum_eq : Ψ (padicLog1 v₁ z₁) = ∑' k : ℕ, Ψ ((-1 : Comp v₁) ^ k * z₁ ^ (k + 1) / ((k + 1 : ℕ) : Comp v₁)) :=
      hsum2.tsum_eq.symm
    rw [htsum_eq]
    refine tsum_congr fun k => ?_
    simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast, hΨz]
    rfl
  have hmulN : (N : Comp v₂) * Ψ (localLog v₁.val u) = (N : Comp v₂) * localLog v₂.val (mapUnits φ u) := by
    calc (N : Comp v₂) * Ψ (localLog v₁.val u)
        = Ψ ((N : Comp v₁) * localLog v₁.val u) := by rw [map_mul, map_natCast]
      _ = Ψ (localLog v₁.val (u ^ N)) := by rw [← localLog_pow v₁]
      _ = localLog v₂.val ((mapUnits φ u) ^ N) := hlogN
      _ = (N : Comp v₂) * localLog v₂.val (mapUnits φ u) := localLog_pow v₂ _ N
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne') hmulN

/-! ### Elementary Linear Algebra Helpers: Simultaneous Eigenvectors & Kernel Base-Change -/

private lemma exists_eigenvector_of_list_prod {L E : Type*} [Field L] [Field E] (φ : L →+* E)
    {r : ℕ} (A : Matrix (Fin r) (Fin r) E) (W : Submodule E (Fin r → E))
    (hW : ∀ v ∈ W, A.mulVec v ∈ W) :
    ∀ (l : List L) (v : Fin r → E), v ∈ W → v ≠ 0 →
      (l.map fun a => A - φ a • (1 : Matrix (Fin r) (Fin r) E)).prod.mulVec v = 0 →
      ∃ a ∈ l, ∃ w ∈ W, w ≠ 0 ∧ A.mulVec w = φ a • w := by
  intro l
  induction l with
  | nil =>
    intro v _ hv0 h0
    simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec] at h0
    exact (hv0 h0).elim
  | cons a t ih =>
    intro v hvW hv0 h0
    simp only [List.map_cons, List.prod_cons] at h0
    rw [← Matrix.mulVec_mulVec] at h0
    let u : Fin r → E := (t.map fun b => A - φ b • (1 : Matrix (Fin r) (Fin r) E)).prod.mulVec v
    have huW : u ∈ W := by
      dsimp only [u]
      clear h0 ih hv0
      induction t with
      | nil => simpa using hvW
      | cons b t' iht =>
        simp only [List.map_cons, List.prod_cons]
        rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact W.sub_mem (hW _ iht) (W.smul_mem _ iht)
    by_cases hu0 : u = 0
    · obtain ⟨b, hb, w, hwW, hw0, hAw⟩ := ih v hvW hv0 hu0
      exact ⟨b, List.mem_cons_of_mem a hb, w, hwW, hw0, hAw⟩
    · refine ⟨a, List.mem_cons_self, u, huW, hu0, ?_⟩
      change (A - φ a • (1 : Matrix (Fin r) (Fin r) E)).mulVec u = 0 at h0
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
      exact h0

private lemma exists_common_eigenvector {L E : Type*} [Field L] [Field E] (φ : L →+* E)
    {G : Type*} [Fintype G] [CommGroup G]
    (hsplit : (Polynomial.X ^ Fintype.card G - 1 : Polynomial L).Splits)
    {r : ℕ} (M : G → Matrix (Fin r) (Fin r) L)
    (hM_comm : ∀ σ τ : G, M σ * M τ = M τ * M σ)
    (hM_pow : ∀ σ : G, (M σ) ^ Fintype.card G = 1)
    (W : Submodule E (Fin r → E)) (hW_ne : W ≠ ⊥)
    (hW_inv : ∀ σ : G, ∀ v ∈ W, ((M σ).map φ).mulVec v ∈ W) :
    ∃ (χ : G → L) (v : Fin r → E), v ∈ W ∧ v ≠ 0 ∧
      ∀ σ : G, ((M σ).map φ).mulVec v = φ (χ σ) • v := by
  classical
  let g := Fintype.card G
  have hg_pos : 0 < g := Fintype.card_pos
  let f : Polynomial L := Polynomial.X ^ g - 1
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hg_pos)
  have hf_prod : f = (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    Polynomial.Splits.eq_prod_roots_of_monic hsplit hf_monic
  let l_roots : List L := Quotient.out f.roots
  have hl_roots : (l_roots : Multiset L) = f.roots := Quotient.out_eq f.roots
  have hlist_kill : ∀ σ : G,
      (l_roots.map fun a => (M σ).map φ - φ a • (1 : Matrix (Fin r) (Fin r) E)).prod = 0 := by
    intro σ
    letI : Algebra L E := φ.toAlgebra
    let A : Matrix (Fin r) (Fin r) E := (M σ).map φ
    have hA_pow : A ^ g = 1 := by
      have h1 : ((M σ) ^ g).map φ = (1 : Matrix (Fin r) (Fin r) L).map φ :=
        congrArg (Matrix.map · φ) (hM_pow σ)
      simpa [A, Matrix.map_pow, Matrix.map_one] using h1
    have haeval0 : Polynomial.aeval A f = 0 := by
      simp [f, hA_pow]
    have haeval_prod : Polynomial.aeval A f =
        (l_roots.map fun a => A - φ a • (1 : Matrix (Fin r) (Fin r) E)).prod := by
      rw [hf_prod, ← hl_roots, Multiset.map_coe, Multiset.prod_coe, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      ext i j
      simp only [Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      change A i j - φ a * (if i = j then 1 else 0) = A i j - φ a * (if i = j then 1 else 0)
      rfl
    rw [← haeval_prod, haeval0]
  -- Induct on a list of group elements
  have hmain : ∀ (l : List G) (W' : Submodule E (Fin r → E)), W' ≠ ⊥ →
      (∀ σ : G, ∀ v ∈ W', ((M σ).map φ).mulVec v ∈ W') →
      ∃ (χ : G → L) (v : Fin r → E), v ∈ W' ∧ v ≠ 0 ∧
        ∀ σ ∈ l, ((M σ).map φ).mulVec v = φ (χ σ) • v := by
    intro l
    induction l with
    | nil =>
      intro W' hW' _
      obtain ⟨v, hvW', hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'
      exact ⟨0, v, hvW', hv0, fun _ h => absurd h List.not_mem_nil⟩
    | cons σ rest ih =>
      intro W' hW' hW'_inv
      obtain ⟨v₀, hv₀W', hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'
      have hkill : (l_roots.map fun a => (M σ).map φ - φ a • (1 : Matrix (Fin r) (Fin r) E)).prod.mulVec v₀ = 0 := by
        rw [hlist_kill σ, Matrix.zero_mulVec]
      obtain ⟨a, _, w, hwW', hw0, hMw⟩ :=
        exists_eigenvector_of_list_prod φ ((M σ).map φ) W' (hW'_inv σ) l_roots v₀ hv₀W' hv₀0 hkill
      let W'' : Submodule E (Fin r → E) :=
        W' ⊓ LinearMap.ker (((M σ).map φ - φ a • (1 : Matrix (Fin r) (Fin r) E)).mulVecLin)
      have hwW'' : w ∈ W'' := by
        refine ⟨hwW', ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, hMw, sub_self]
      have hW''_ne : W'' ≠ ⊥ := fun hbot => hw0 (by rwa [hbot] at hwW'')
      have hW''_inv : ∀ τ : G, ∀ v ∈ W'', ((M τ).map φ).mulVec v ∈ W'' := by
        intro τ v ⟨hv1, hv2⟩
        refine ⟨hW'_inv τ v hv1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv2 ⊢
        have hcomm : (M σ).map φ * (M τ).map φ = (M τ).map φ * (M σ).map φ := by
          rw [← Matrix.map_mul, ← Matrix.map_mul, hM_comm σ τ]
        calc
          ((M σ).map φ).mulVec (((M τ).map φ).mulVec v)
            = ((M σ).map φ * (M τ).map φ).mulVec v := Matrix.mulVec_mulVec _ _ _
          _ = ((M τ).map φ * (M σ).map φ).mulVec v := by rw [hcomm]
          _ = ((M τ).map φ).mulVec (((M σ).map φ).mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = ((M τ).map φ).mulVec (φ a • v) := by rw [hv2]
          _ = φ a • ((M τ).map φ).mulVec v := Matrix.mulVec_smul _ _ _
      obtain ⟨χ', v, hvW'', hv0, hrest⟩ := ih W'' hW''_ne hW''_inv
      have hv_eig_σ : ((M σ).map φ).mulVec v = φ a • v := by
        have h2 := hvW''.2
        rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h2
        exact h2
      refine ⟨Function.update χ' σ a, v, hvW''.1, hv0, fun τ hτ => ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτ_rest
      · simpa using hv_eig_σ
      · by_cases hτσ : τ = σ
        · subst hτσ; simpa using hv_eig_σ
        · simp only [Function.update_of_ne hτσ]; exact hrest τ hτ_rest
  obtain ⟨χ, v, hvW, hv0, hall⟩ := hmain (Finset.univ : Finset G).toList W hW_ne hW_inv
  exact ⟨χ, v, hvW, hv0, fun σ => hall σ (Finset.mem_toList.mpr (Finset.mem_univ σ))⟩

private lemma linearIndependent_map_ringHom {L F : Type*} [Field L] [Field F] (φ : L →+* F)
    {k : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q] {u : Fin k → Q → L}
    (hu : LinearIndependent L u) :
    LinearIndependent F (fun i q => φ (u i q)) := by
  classical
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (Submodule.span L (Set.range u))
  let m := Module.finrank L V
  let bV : Module.Basis (Fin m) L V := Module.finBasis L V
  let w : Fin (k + m) → (Q → L) := Fin.append u (fun j => (bV j : Q → L))
  have hw_indep : LinearIndependent L w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ i : Fin k, c (Fin.castAdd m i) • u i +
        ∑ j : Fin m, c (Fin.natAdd k j) • (bV j : Q → L) = 0 := by
      simpa [w, Fin.sum_univ_add, Fin.append_left, Fin.append_right] using hc
    have h1_mem : ∑ i : Fin k, c (Fin.castAdd m i) • u i ∈ Submodule.span L (Set.range u) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h2_mem : ∑ j : Fin m, c (Fin.natAdd k j) • (bV j : Q → L) ∈ V :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bV j).2
    have h1_eq : ∑ i : Fin k, c (Fin.castAdd m i) • u i = 0 := by
      have hmem_neg : ∑ i : Fin k, c (Fin.castAdd m i) • u i ∈ V := by
        have : ∑ i : Fin k, c (Fin.castAdd m i) • u i =
            -(∑ j : Fin m, c (Fin.natAdd k j) • (bV j : Q → L)) := eq_neg_of_add_eq_zero_left hsplit
        rw [this]; exact V.neg_mem h2_mem
      have hbot := hV.inf_eq_bot
      have hmem : ∑ i : Fin k, c (Fin.castAdd m i) • u i ∈ (⊥ : Submodule L (Q → L)) := by
        rw [← hbot]; exact ⟨h1_mem, hmem_neg⟩
      simpa using hmem
    have h2_eq : ∑ j : Fin m, c (Fin.natAdd k j) • (bV j : Q → L) = 0 := by
      rw [h1_eq, zero_add] at hsplit; exact hsplit
    have hc1 : ∀ i : Fin k, c (Fin.castAdd m i) = 0 :=
      Fintype.linearIndependent_iff.mp hu _ h1_eq
    have hc2 : ∀ j : Fin m, c (Fin.natAdd k j) = 0 := by
      have h2V : ∑ j : Fin m, c (Fin.natAdd k j) • bV j = 0 := by
        apply Subtype.ext; simpa using h2_eq
      exact Fintype.linearIndependent_iff.mp bV.linearIndependent _ h2V
    intro x
    refine Fin.addCases (fun i => hc1 i) (fun j => hc2 j) x
  have hw_span : Submodule.span L (Set.range w) = ⊤ := by
    rw [eq_top_iff, ← hV.sup_eq_top, sup_le_iff]
    constructor
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Fin.castAdd m i, by simp [w]⟩
    · intro x hx
      have hx' : (⟨x, hx⟩ : V) = ∑ j : Fin m, bV.repr ⟨x, hx⟩ j • bV j := (bV.sum_repr ⟨x, hx⟩).symm
      have hx_eq : x = ∑ j : Fin m, bV.repr ⟨x, hx⟩ j • (bV j : Q → L) := by
        have hval := congrArg Subtype.val hx'
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hval
      rw [hx_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.natAdd k j, by simp [w]⟩)
  let bw : Module.Basis (Fin (k + m)) L (Q → L) := Module.Basis.mk hw_indep hw_span.ge
  have hcard : k + m = Fintype.card Q := by
    have := Module.finrank_eq_card_basis bw
    rw [Module.finrank_pi, Fintype.card_fin] at this
    exact this.symm
  let e : Fin (k + m) ≃ Q := (finCongr hcard).trans (Fintype.equivFin Q).symm
  let B : Matrix (Fin (k + m)) (Fin (k + m)) L := fun i j => w i (e j)
  have hB_det : B.det ≠ 0 := by
    intro hdet0
    have hBT_det : B.transpose.det = 0 := by rw [Matrix.det_transpose, hdet0]
    obtain ⟨c, hc0, hBc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBT_det
    apply hc0
    have hsum : ∑ i : Fin (k + m), c i • w i = 0 := by
      ext q
      have hrow := congrFun hBc (e.symm q)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow
      simpa [B, Equiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hrow
    funext i
    exact Fintype.linearIndependent_iff.mp hw_indep c hsum i
  have hBF_det : (B.map φ).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    change (φ.mapMatrix B).det ≠ 0
    rw [← RingHom.map_det φ B]
    exact (map_ne_zero_iff φ φ.injective).mpr hB_det
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let c' : Fin (k + m) → F := Fin.append c (fun _ => 0)
  have hBFc : (B.map φ).transpose.mulVec c' = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Pi.zero_apply]
    have hj := congrFun hc (e j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [Fin.sum_univ_add]
    simp only [c', B, w, Fin.append_left, Fin.append_right, mul_zero, Finset.sum_const_zero, add_zero]
    simpa [mul_comm] using hj
  have hinv : (B.map φ).transpose⁻¹ * (B.map φ).transpose = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBF_det)
  have hc'0 : c' = 0 := by
    calc c' = (1 : Matrix (Fin (k + m)) (Fin (k + m)) F).mulVec c' := (Matrix.one_mulVec _).symm
      _ = ((B.map φ).transpose⁻¹ * (B.map φ).transpose).mulVec c' := by rw [hinv]
      _ = (B.map φ).transpose⁻¹.mulVec ((B.map φ).transpose.mulVec c') := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (B.map φ).transpose⁻¹.mulVec 0 := by rw [hBFc]
      _ = 0 := Matrix.mulVec_zero _
  intro i
  have := congrFun hc'0 (Fin.castAdd m i)
  simpa [c'] using this

private lemma kernel_finrank_map_eq {L F : Type*} [Field L] [Field F] (φ : L →+* F)
    {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (M : Matrix P Q L) :
    Module.finrank F (LinearMap.ker (M.map φ).mulVecLin) =
      Module.finrank L (LinearMap.ker M.mulVecLin) := by
  let d_ker := Module.finrank L (LinearMap.ker M.mulVecLin)
  let d_im := Module.finrank L (LinearMap.range M.mulVecLin)
  let b_ker := Module.finBasis L (LinearMap.ker M.mulVecLin)
  let b_im := Module.finBasis L (LinearMap.range M.mulVecLin)
  have hker_ind : LinearIndependent F (fun i : Fin d_ker =>
      (⟨fun q => φ ((b_ker i).1 q), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext p
        have h0 := congrFun (LinearMap.mem_ker.mp (b_ker i).2) p
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
        simpa [Matrix.map_apply, map_sum, map_mul] using congrArg φ h0⟩ :
      LinearMap.ker (M.map φ).mulVecLin)) := by
    have h1 : LinearIndependent L (fun i : Fin d_ker => (b_ker i).1) :=
      b_ker.linearIndependent.map' (LinearMap.ker M.mulVecLin).subtype (Submodule.ker_subtype _)
    have h2 := linearIndependent_map_ringHom φ h1
    exact LinearIndependent.of_comp (LinearMap.ker (M.map φ).mulVecLin).subtype h2
  have him_ind : LinearIndependent F (fun i : Fin d_im =>
      (⟨fun p => φ ((b_im i).1 p), by
        obtain ⟨x, hx⟩ := (b_im i).2
        refine ⟨fun q => φ (x q), ?_⟩
        ext p
        have hp := congrFun hx p
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hp ⊢
        simpa [Matrix.map_apply, map_sum, map_mul] using congrArg φ hp⟩ :
      LinearMap.range (M.map φ).mulVecLin)) := by
    have h1 : LinearIndependent L (fun i : Fin d_im => (b_im i).1) :=
      b_im.linearIndependent.map' (LinearMap.range M.mulVecLin).subtype (Submodule.ker_subtype _)
    have h2 := linearIndependent_map_ringHom φ h1
    exact LinearIndependent.of_comp (LinearMap.range (M.map φ).mulVecLin).subtype h2
  have hker_le : d_ker ≤ Module.finrank F (LinearMap.ker (M.map φ).mulVecLin) := by
    simpa using hker_ind.fintype_card_le_finrank
  have him_le : d_im ≤ Module.finrank F (LinearMap.range (M.map φ).mulVecLin) := by
    simpa using him_ind.fintype_card_le_finrank
  have hsumL : d_im + d_ker = Fintype.card Q := by
    simpa [d_im, d_ker, Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hsumF : Module.finrank F (LinearMap.range (M.map φ).mulVecLin) +
      Module.finrank F (LinearMap.ker (M.map φ).mulVecLin) = Fintype.card Q := by
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker (M.map φ).mulVecLin
  omega

private lemma kernel_dim_one_lift {L F : Type*} [Field L] [Field F] (φ : L →+* F)
    {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (M : Matrix P Q L)
    (hdim : Module.finrank L (LinearMap.ker M.mulVecLin) = 1) :
    ∃ c : Q → L, c ≠ 0 ∧ M.mulVec c = 0 ∧
      ∀ v : Q → F, (M.map φ).mulVec v = 0 → ∃ a : F, v = a • (fun q => φ (c q)) := by
  have hne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨c, hc_ker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hMc : M.mulVec c = 0 := LinearMap.mem_ker.mp hc_ker
  refine ⟨c, hc0, hMc, fun v hv => ?_⟩
  let cF : LinearMap.ker (M.map φ).mulVecLin := ⟨fun q => φ (c q), by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext p
    have hp := congrFun hMc p
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hp ⊢
    simpa [Matrix.map_apply, map_sum, map_mul] using congrArg φ hp⟩
  have hcF_ne0 : cF ≠ 0 := by
    intro h0
    apply hc0
    funext q
    have hq := congrFun (congrArg Subtype.val h0) q
    exact φ.injective (by simpa [cF] using hq)
  have hdimF : Module.finrank F (LinearMap.ker (M.map φ).mulVecLin) = 1 := by
    rw [kernel_finrank_map_eq φ M, hdim]
  have hspan_top : Submodule.span F ({cF} : Set (LinearMap.ker (M.map φ).mulVecLin)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hcF_ne0, hdimF]
  let vK : LinearMap.ker (M.map φ).mulVecLin := ⟨v, LinearMap.mem_ker.mpr hv⟩
  have hv_mem : vK ∈ Submodule.span F ({cF} : Set (LinearMap.ker (M.map φ).mulVecLin)) := by
    rw [hspan_top]; trivial
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv_mem
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

/-! ### Multiplicity-Free Archimedean Bound on Abelian Number Field Units -/

private lemma dim_unit_eigenspace_le_one {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (M : (K ≃ₐ[ℚ] K) → Matrix (Fin (NumberField.Units.rank K)) (Fin (NumberField.Units.rank K)) ℤ)
    (hM_def : ∀ (σ : K ≃ₐ[ℚ] K) (k : Fin (NumberField.Units.rank K)),
      ∃ ζ ∈ NumberField.Units.torsion K,
        mapUnits σ.toRingHom (NumberField.Units.fundSystem K k) =
          ζ * ∏ j : Fin (NumberField.Units.rank K), (NumberField.Units.fundSystem K j) ^ (M σ j k))
    (χ : (K ≃ₐ[ℚ] K) → ℂ) :
    let r := NumberField.Units.rank K
    let B : Matrix ((K ≃ₐ[ℚ] K) × Fin r) (Fin r) ℂ :=
      fun p k => (M p.1 p.2 k : ℂ) - if p.2 = k then χ p.1 else 0
    Module.finrank ℂ (LinearMap.ker B.mulVecLin) ≤ 1 := by
  classical
  intro r B
  let G := K ≃ₐ[ℚ] K
  let ε := NumberField.Units.fundSystem K
  have hne : Nonempty (K →+* ℂ) :=
    Fintype.card_pos_iff.mp (by rw [NumberField.Embeddings.card]; exact Module.finrank_pos)
  let τ₀ : K →+* ℂ := Classical.arbitrary (K →+* ℂ)
  let logVal : G → Fin r → ℝ := fun σ j => Real.log ‖τ₀ (σ ((ε j : 𝓞 K) : K))‖
  let Φ : (Fin r → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun v σ => ∑ j : Fin r, v j * (logVal σ j : ℂ)
      map_add' := fun v w => by ext σ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by ext σ; simp [Finset.mul_sum, mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hreal_inj : ∀ w : Fin r → ℝ, (∀ σ : G, ∑ j : Fin r, w j * logVal σ j = 0) → w = 0 := by
      intro w hw
      let bFund := NumberField.Units.basisOfIsMaxRank (NumberField.Units.isMaxRank_fundSystem K)
      have hlog_zero : ∑ j : Fin r, w j • bFund j = 0 := by
        ext v_inf
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          bFund, NumberField.Units.basisOfIsMaxRank_apply]
        have hcomp : τ₀.comp (algebraMap ℚ K) = v_inf.val.embedding.comp (algebraMap ℚ K) := by
          ext; simp
        obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq τ₀ v_inf.val.embedding hcomp
        have hcomp_eq : ∀ j : Fin r,
            NumberField.Units.logEmbedding K (Additive.ofMul (NumberField.Units.fundSystem K j)) v_inf =
              NumberField.InfinitePlace.mult v_inf.val * logVal σ⁻¹ j := by
          intro j
          change NumberField.InfinitePlace.mult v_inf.val * Real.log (v_inf.val ((ε j : 𝓞 K) : K)) = _
          rw [← NumberField.InfinitePlace.norm_embedding_eq, ← hσ]
          rfl
        simp_rw [hcomp_eq]
        calc
          ∑ j : Fin r, w j * (NumberField.InfinitePlace.mult v_inf.val * logVal σ⁻¹ j)
            = NumberField.InfinitePlace.mult v_inf.val * ∑ j : Fin r, w j * logVal σ⁻¹ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = NumberField.InfinitePlace.mult v_inf.val * 0 := by rw [hw σ⁻¹]
          _ = 0 := mul_zero _
      funext j
      exact Fintype.linearIndependent_iff.mp bFund.linearIndependent w hlog_zero j
    have hre : (fun j => (v j).re) = 0 := hreal_inj _ fun σ => by
      have h0 := congrArg Complex.re (congrFun hv σ)
      simpa [Φ] using h0
    have him : (fun j => (v j).im) = 0 := hreal_inj _ fun σ => by
      have h0 := congrArg Complex.im (congrFun hv σ)
      simpa [Φ] using h0
    funext j
    exact Complex.ext (congrFun hre j) (congrFun him j)
  -- `G`-equivariance of `Φ` on `ker B.mulVecLin`: `Φ v σ = χ σ * Φ v 1`
  have hlog_action : ∀ (σ : G) (k : Fin r),
      logVal σ k = ∑ j : Fin r, (M σ j k : ℝ) * logVal 1 j := by
    intro σ k
    obtain ⟨ζ, hζ_tors, hζ_eq⟩ := hM_def σ k
    have hζ_norm : ‖τ₀ ((ζ : 𝓞 K) : K)‖ = 1 := by
      have h1 := ((NumberField.Units.mem_torsion K).mp hζ_tors) (NumberField.InfinitePlace.mk τ₀)
      exact h1
    have hε_pos : ∀ j : Fin r, 0 < ‖τ₀ ((ε j : 𝓞 K) : K)‖ := fun j =>
      norm_pos_iff.mpr (map_ne_zero_iff τ₀ τ₀.injective |>.mpr
        (by
          intro h0
          have h1 : (ε j : 𝓞 K) = 0 := Subtype.ext h0
          exact (ε j).ne_zero h1))
    have hval_eq : τ₀ (σ ((ε k : 𝓞 K) : K)) =
        τ₀ ((ζ : 𝓞 K) : K) * ∏ j : Fin r, (τ₀ ((ε j : 𝓞 K) : K)) ^ (M σ j k) := by
      let ψ : (𝓞 K)ˣ →* ℂˣ := Units.map (τ₀.comp (algebraMap (𝓞 K) K)).toMonoidHom
      have hψ_val : ∀ u : (𝓞 K)ˣ, (ψ u : ℂ) = τ₀ ((u : 𝓞 K) : K) := fun _ => rfl
      have h1 := congrArg (fun u => (ψ u : ℂ)) hζ_eq
      have h2 : (ψ (ζ * ∏ j : Fin r, ε j ^ (M σ j k)) : ℂ) =
          τ₀ ((ζ : 𝓞 K) : K) * ∏ j : Fin r, (τ₀ ((ε j : 𝓞 K) : K)) ^ (M σ j k) := by
        rw [map_mul, map_prod, Units.val_mul, Units.coe_prod, hψ_val]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_zpow, Units.val_zpow_eq_zpow_val, hψ_val]
      have hlhs : (ψ (mapUnits σ.toRingHom (ε k)) : ℂ) = τ₀ (σ ((ε k : 𝓞 K) : K)) := rfl
      rw [hlhs, h2] at h1
      exact h1
    dsimp only [logVal]
    rw [hval_eq, norm_mul, hζ_norm, one_mul, norm_prod]
    rw [Real.log_prod fun j _ => by rw [norm_zpow]; exact (zpow_pos (hε_pos j) _).ne']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_zpow, Real.log_zpow]
    rfl
  let ev1 : LinearMap.ker B.mulVecLin →ₗ[ℂ] ℂ :=
    { toFun := fun v => Φ v.1 1
      map_add' := fun v w => by simp [map_add]
      map_smul' := fun a v => by simp [map_smul] }
  have hev1_inj : Function.Injective ev1 := by
    rw [injective_iff_map_eq_zero]
    intro ⟨v, hv⟩ hv1
    apply Subtype.ext
    change v = 0
    apply hΦ_inj
    rw [map_zero]
    ext σ
    have hM_eig : ∀ j : Fin r, ∑ k : Fin r, (M σ j k : ℂ) * v k = χ σ * v j := by
      intro j
      have h0 : B.mulVec v (σ, j) = 0 := congrFun (LinearMap.mem_ker.mp hv) (σ, j)
      simp only [Matrix.mulVec, dotProduct, B, sub_mul, Finset.sum_sub_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_eq_zero] at h0
      exact h0
    have hΦσ : Φ v σ = χ σ * Φ v 1 := by
      change ∑ k : Fin r, v k * (logVal σ k : ℂ) = χ σ * ∑ j : Fin r, v j * (logVal 1 j : ℂ)
      have hlogC : ∀ k : Fin r, (logVal σ k : ℂ) = ∑ j : Fin r, (M σ j k : ℂ) * (logVal 1 j : ℂ) := by
        intro k
        rw [hlog_action σ k]
        push_cast
        rfl
      simp_rw [hlogC, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        ∑ k : Fin r, v k * ((M σ j k : ℂ) * (logVal 1 j : ℂ))
          = (∑ k : Fin r, (M σ j k : ℂ) * v k) * (logVal 1 j : ℂ) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = (χ σ * v j) * (logVal 1 j : ℂ) := by rw [hM_eig j]
        _ = χ σ * (v j * (logVal 1 j : ℂ)) := by ring
    have hv1' : Φ v 1 = 0 := hv1
    rw [hΦσ, hv1', mul_zero]
    rfl
  calc
    Module.finrank ℂ (LinearMap.ker B.mulVecLin) ≤ Module.finrank ℂ ℂ :=
      LinearMap.finrank_le_finrank_of_injective hev1_inj
    _ = 1 := Module.finrank_self ℂ

private lemma prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι) (a : G) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]

/-! ### Main Theorem: Brumer's Theorem (`OMA.R_wp_leopoldt_s_conjecture_R1.H1`) -/

private theorem brumer_leopoldt_abelian : OMA.R_wp_leopoldt_s_conjecture_R1.H1 := by
  classical
  intro K _ _ _ hgal p _ scalar hcont huniq m hm1 u hu b hb
  obtain ⟨hIsGalois, hab⟩ := hgal
  haveI : IsGalois ℚ K := hIsGalois
  let G := K ≃ₐ[ℚ] K
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hab }
  by_contra hb_ne
  push Not at hb_ne
  obtain ⟨i₀, hi₀⟩ := hb_ne
  -- Step 1: Build the finite cyclotomic extension `L = SplittingField (X ^ |G| - 1)` over `K`
  let g : ℕ := Fintype.card G
  let L : Type := Polynomial.SplittingField (Polynomial.X ^ g - 1 : Polynomial K)
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : NumberField L := {}
  have hsplit_L : (Polynomial.X ^ g - 1 : Polynomial L).Splits := by
    have hsp := Polynomial.SplittingField.splits (Polynomial.X ^ g - 1 : Polynomial K)
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using hsp
  -- Step 2: Pick a place `w₀` of `L` above `p`, pull down to `v₀` of `K`, and get `Ψ₀ : K_{v₀} →+* L_{w₀}`
  obtain ⟨w₀⟩ := exists_placeAbove L p
  let v₀ : PlaceAbove K p := comapPlaceAbove (algebraMap K L) w₀
  obtain ⟨Ψ₀, hΨ₀_cont, hΨ₀_coe, hΨ₀_log⟩ := exists_continuous_completion_map (algebraMap K L) w₀
  -- Step 3: For every `σ : G`, push `hb (comapPlaceAbove σ v₀)` to `L_{w₀}`!
  let s₀ : ℚ_[p] →+* Comp w₀ := Ψ₀.comp (scalar v₀)
  have hall_σ : ∀ σ : G,
      ∑ i : Fin m, s₀ (b i) * localLog w₀.val (mapUnits (algebraMap K L) (mapUnits σ.toRingHom (u i))) = 0 := by
    intro σ
    let vσ : PlaceAbove K p := comapPlaceAbove σ.toRingHom v₀
    obtain ⟨Φσ, hΦσ_cont, _, hΦσ_log⟩ := exists_continuous_completion_map σ.toRingHom v₀
    have hsc_eq : Φσ.comp (scalar vσ) = scalar v₀ :=
      huniq v₀ (Φσ.comp (scalar vσ)) (hΦσ_cont.comp (hcont vσ))
    have h0 := congrArg (fun x => Ψ₀ (Φσ x)) (hb vσ)
    rw [map_zero, map_zero, map_sum, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hΦσ_log, hΨ₀_log]
    have hsc_i : Φσ (scalar vσ (b i)) = scalar v₀ (b i) := congrArg (fun f => f (b i)) hsc_eq
    rw [hsc_i]
    rfl
  -- Step 4: Express `u i` and `σ (ε k)` in terms of `fundSystem K`
  let r : ℕ := NumberField.Units.rank K
  let ε : Fin r → (𝓞 K)ˣ := NumberField.Units.fundSystem K
  have hε_indep : ∀ a : Fin r → ℤ, (∏ j, ε j ^ a j) = 1 → ∀ j, a j = 0 := by
    intro a ha j
    have h1 : (⟨(1 : NumberField.Units.torsion K), a⟩ : NumberField.Units.torsion K × (Fin r → ℤ)) =
        ⟨1, 0⟩ :=
      (NumberField.Units.exist_unique_eq_mul_prod K 1).unique
        (y₁ := ⟨1, a⟩) (y₂ := ⟨1, 0⟩) (by simpa [ε] using ha.symm) (by simp)
    exact congrFun (congrArg Prod.snd h1) j
  choose U_pair hU_eq _ using fun i : Fin m => NumberField.Units.exist_unique_eq_mul_prod K (u i)
  let U_mat : Matrix (Fin r) (Fin m) ℤ := fun j i => (U_pair i).2 j
  choose M_pair hM_eq _ using fun (σ : G) (k : Fin r) =>
    NumberField.Units.exist_unique_eq_mul_prod K (mapUnits σ.toRingHom (ε k))
  let M_int : G → Matrix (Fin r) (Fin r) ℤ := fun σ j k => (M_pair σ k).2 j
  have hM_def : ∀ (σ : G) (k : Fin r), ∃ ζ ∈ NumberField.Units.torsion K,
      mapUnits σ.toRingHom (ε k) = ζ * ∏ j : Fin r, (ε j) ^ (M_int σ j k) :=
    fun σ k => ⟨(M_pair σ k).1.1, (M_pair σ k).1.2, hM_eq σ k⟩
  have hM_mul : ∀ σ τ : G, M_int (σ * τ) = M_int σ * M_int τ := by
    intro σ τ
    ext j k
    obtain ⟨ζ₁, hζ₁, h1⟩ := hM_def τ k
    have hστ : mapUnits (σ * τ).toRingHom (ε k) =
        mapUnits σ.toRingHom (mapUnits τ.toRingHom (ε k)) := by
      apply Units.ext; apply Subtype.ext; rfl
    rw [h1, map_mul, map_prod] at hστ
    have hprod_expand : (∏ l : Fin r, mapUnits σ.toRingHom (ε l ^ M_int τ l k)) =
        (∏ l : Fin r, (M_pair σ l).1.1 ^ M_int τ l k) *
          ∏ j : Fin r, (ε j) ^ (∑ l : Fin r, M_int σ j l * M_int τ l k) := by
      have hterm : ∀ l : Fin r, mapUnits σ.toRingHom (ε l ^ M_int τ l k) =
          (M_pair σ l).1.1 ^ M_int τ l k * ∏ j : Fin r, (ε j) ^ (M_int σ j l * M_int τ l k) := by
        intro l
        rw [map_zpow, hM_eq σ l, mul_zpow, ← Finset.prod_zpow]
        congr 1
        refine Finset.prod_congr rfl fun j _ => (zpow_mul _ _ _).symm
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => prod_zpow_eq_zpow_sum _ _ _
    rw [hprod_expand, ← mul_assoc] at hστ
    have htors_mem : mapUnits σ.toRingHom ζ₁ * ∏ l : Fin r, (M_pair σ l).1.1 ^ M_int τ l k ∈
        NumberField.Units.torsion K := by
      refine Subgroup.mul_mem _ ?_ (Subgroup.prod_mem _ fun l _ =>
        Subgroup.zpow_mem _ (M_pair σ l).1.2 _)
      have : Finite (NumberField.Units.torsion K) := inferInstance
      obtain ⟨d, hd_pos, hd⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (isOfFinOrder_of_finite (⟨ζ₁, hζ₁⟩ : NumberField.Units.torsion K))
      have hd' : ζ₁ ^ d = 1 := by simpa using congrArg Subtype.val hd
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd_pos, by rw [← map_pow, hd', map_one]⟩
    have hpair := (NumberField.Units.exist_unique_eq_mul_prod K (mapUnits (σ * τ).toRingHom (ε k))).unique
      (y₁ := M_pair (σ * τ) k)
      (y₂ := ⟨⟨_, htors_mem⟩, fun j => ∑ l : Fin r, M_int σ j l * M_int τ l k⟩)
      (hM_eq (σ * τ) k) hστ
    have hj := congrFun (congrArg Prod.snd hpair) j
    rw [Matrix.mul_apply]
    exact hj
  have hM_one : M_int 1 = 1 := by
    ext j k
    have h1 : mapUnits (1 : G).toRingHom (ε k) = (1 : NumberField.Units.torsion K).1 *
        ∏ l : Fin r, (ε l) ^ (if l = k then (1 : ℤ) else 0) := by
      have hid : mapUnits (1 : G).toRingHom (ε k) = ε k := by
        apply Units.ext; apply Subtype.ext; rfl
      rw [hid, OneMemClass.coe_one, one_mul, Finset.prod_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hpair := (NumberField.Units.exist_unique_eq_mul_prod K (mapUnits (1 : G).toRingHom (ε k))).unique
      (y₁ := M_pair 1 k) (y₂ := ⟨1, fun l => if l = k then 1 else 0⟩)
      (hM_eq 1 k) h1
    simpa [M_int, Matrix.one_apply] using congrFun (congrArg Prod.snd hpair) j
  have hM_comm : ∀ σ τ : G, M_int σ * M_int τ = M_int τ * M_int σ := fun σ τ => by
    rw [← hM_mul, ← hM_mul, hab σ τ]
  have hM_pow : ∀ σ : G, (M_int σ) ^ g = 1 := by
    intro σ
    have hpow_hom : ∀ k : ℕ, (M_int σ) ^ k = M_int (σ ^ k) := by
      intro k
      induction k with
      | zero => simpa using hM_one.symm
      | succ k ih => rw [pow_succ, pow_succ, ih, ← hM_mul]
    rw [hpow_hom g, pow_card_eq_one, hM_one]
  -- Step 5: Construct the nonzero `G`-invariant vector `v_p : Fin r → Comp w₀` in `W`
  let ι : K →+* L := algebraMap K L
  let Λ : Fin r → Comp w₀ := fun j => localLog w₀.val (mapUnits ι (ε j))
  let v_p : Fin r → Comp w₀ := fun j => ∑ i : Fin m, (U_mat j i : Comp w₀) * s₀ (b i)
  have hv_p_ne0 : v_p ≠ 0 := by
    -- Columns of `U_mat` are `ℚ`-linearly independent, hence `ℚ_[p]`-linearly independent!
    have hU_ind_Q : LinearIndependent ℚ (fun i : Fin m => fun j : Fin r => (U_mat j i : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let D : ℕ := ∏ i : Fin m, (c i).den
      have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
      let a : Fin m → ℤ := fun i => ((D / (c i).den : ℕ) : ℤ) * (c i).num
      have ha_eq : ∀ i, (a i : ℚ) = (D : ℚ) * c i := by
        intro i
        have hmul : (D / (c i).den) * (c i).den = D :=
          Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        have hden0 : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
        have hmulq : ((D / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ) = (D : ℚ) := by exact_mod_cast hmul
        have hrat : c i = ((c i).num : ℚ) / ((c i).den : ℚ) := (Rat.num_div_den _).symm
        dsimp only [a]
        rw [Int.cast_mul, Int.cast_natCast]
        conv_rhs => rw [hrat, ← hmulq]
        field_simp [hden0]
      have hUa0 : ∀ j : Fin r, ∑ i : Fin m, a i * U_mat j i = 0 := by
        intro j
        have hqj := congrFun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hqj
        have hq : (∑ i : Fin m, (a i : ℚ) * (U_mat j i : ℚ)) = 0 := by
          simp_rw [ha_eq, mul_assoc, ← Finset.mul_sum, hqj, mul_zero]
        exact_mod_cast hq
      -- Then `∏ i, u i ^ a i` is torsion, so `(∏ i, u i ^ a i) ^ t = 1` for some `t > 0`!
      have hprod_tors : (∏ i : Fin m, u i ^ a i) ∈ NumberField.Units.torsion K := by
        have hexp : ∀ i : Fin m, u i ^ a i =
            (U_pair i).1.1 ^ a i * ∏ j : Fin r, (ε j) ^ (a i * U_mat j i) := by
          intro i
          rw [hU_eq i, mul_zpow, ← Finset.prod_zpow]
          congr 1
          refine Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, mul_comm]
        simp_rw [hexp, Finset.prod_mul_distrib]
        have hε_part : (∏ i : Fin m, ∏ j : Fin r, ε j ^ (a i * U_mat j i)) = 1 := by
          rw [Finset.prod_comm]
          refine Finset.prod_eq_one fun j _ => ?_
          rw [prod_zpow_eq_zpow_sum, hUa0 j, zpow_zero]
        rw [hε_part, mul_one]
        exact Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (U_pair i).1.2 _
      have : Finite (NumberField.Units.torsion K) := inferInstance
      obtain ⟨t, ht_pos, ht⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (isOfFinOrder_of_finite (⟨_, hprod_tors⟩ : NumberField.Units.torsion K))
      have hprod1 : (∏ i : Fin m, u i ^ ((t : ℤ) * a i)) = 1 := by
        have h1 : (∏ i : Fin m, u i ^ a i) ^ t = 1 := by simpa using congrArg Subtype.val ht
        rw [← Finset.prod_pow] at h1
        rw [← h1]
        refine Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, ← zpow_mul, mul_comm]
      intro i
      have hta0 := hu (fun k => (t : ℤ) * a k) hprod1 i
      have ha0 : a i = 0 := (mul_eq_zero.mp hta0).resolve_left (Int.natCast_ne_zero.mpr ht_pos.ne')
      have hDc0 : (D : ℚ) * c i = 0 := by rw [← ha_eq i, ha0, Int.cast_zero]
      exact (mul_eq_zero.mp hDc0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
    have hU_ind_Qp := linearIndependent_map_ringHom (algebraMap ℚ ℚ_[p]) hU_ind_Q
    intro hv0
    have hsum_Qp : ∑ i : Fin m, b i • (fun j : Fin r => (U_mat j i : ℚ_[p])) = 0 := by
      funext j
      have hj := congrFun hv0 j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      apply s₀.injective
      rw [map_zero, map_sum]
      calc
        ∑ i : Fin m, s₀ (b i * (U_mat j i : ℚ_[p]))
          = ∑ i : Fin m, (U_mat j i : Comp w₀) * s₀ (b i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [map_mul, map_intCast, mul_comm]
        _ = 0 := hj
    exact hi₀ (Fintype.linearIndependent_iff.mp hU_ind_Qp b hsum_Qp i₀)
  let M_L : G → Matrix (Fin r) (Fin r) L := fun σ => (M_int σ).map (Int.castRingHom L)
  have hM_L_comm : ∀ σ τ : G, M_L σ * M_L τ = M_L τ * M_L σ := fun σ τ => by
    simp only [M_L, ← Matrix.map_mul, hM_comm σ τ]
  have hM_L_pow : ∀ σ : G, (M_L σ) ^ g = 1 := fun σ => by
    simp only [M_L, ← Matrix.map_pow, hM_pow σ]
    exact Matrix.map_one (Int.castRingHom L) (map_zero _) (map_one _)
  let W : Submodule (Comp w₀) (Fin r → Comp w₀) :=
    { carrier := {v | ∀ σ : G, ∑ j : Fin r, ((M_L σ).map (algebraMap L (Comp w₀))).mulVec v j * Λ j = 0}
      zero_mem' := fun σ => by simp
      add_mem' := fun {x y} hx hy σ => by
        simp only [Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hx σ, hy σ, add_zero]
      smul_mem' := fun c {x} hx σ => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          hx σ, mul_zero] }
  have hv_p_mem : v_p ∈ W := by
    intro σ
    have hlog_u : ∀ i : Fin m,
        localLog w₀.val (mapUnits ι (mapUnits σ.toRingHom (u i))) =
          ∑ j : Fin r, (∑ k : Fin r, (M_int σ j k : Comp w₀) * (U_mat k i : Comp w₀)) * Λ j := by
      intro i
      rw [hU_eq i, map_mul, map_mul, localLog_mul w₀]
      have htors0 : localLog w₀.val (mapUnits ι (mapUnits σ.toRingHom (U_pair i).1.1)) = 0 := by
        apply localLog_eq_zero_of_isOfFinOrder w₀
        have : Finite (NumberField.Units.torsion K) := inferInstance
        obtain ⟨t, ht_pos, ht⟩ := isOfFinOrder_iff_pow_eq_one.mp
          (isOfFinOrder_of_finite (U_pair i).1)
        have ht' : (U_pair i).1.1 ^ t = 1 := by simpa using congrArg Subtype.val ht
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨t, ht_pos, by
          rw [← map_pow, ← map_pow, ht', map_one, map_one]⟩
      rw [htors0, zero_add, map_prod, map_prod]
      have hlog_prod : ∀ (s : Finset (Fin r)) (f : Fin r → (𝓞 L)ˣ),
          localLog w₀.val (∏ k ∈ s, f k) = ∑ k ∈ s, localLog w₀.val (f k) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [localLog_one]
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, localLog_mul w₀, ih]
      rw [hlog_prod]
      have hterm : ∀ k : Fin r,
          localLog w₀.val (mapUnits ι (mapUnits σ.toRingHom (ε k ^ (U_pair i).2 k))) =
            ∑ j : Fin r, ((M_int σ j k : Comp w₀) * (U_mat k i : Comp w₀)) * Λ j := by
        intro k
        rw [map_zpow, map_zpow, localLog_zpow w₀, hM_eq σ k, map_mul, localLog_mul w₀]
        have htors_k : localLog w₀.val (mapUnits ι (M_pair σ k).1.1) = 0 := by
          apply localLog_eq_zero_of_isOfFinOrder w₀
          have : Finite (NumberField.Units.torsion K) := inferInstance
          obtain ⟨t, ht_pos, ht⟩ := isOfFinOrder_iff_pow_eq_one.mp
            (isOfFinOrder_of_finite (M_pair σ k).1)
          have ht' : (M_pair σ k).1.1 ^ t = 1 := by simpa using congrArg Subtype.val ht
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨t, ht_pos, by
            rw [← map_pow, ht', map_one]⟩
        rw [htors_k, zero_add, map_prod, hlog_prod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zpow, localLog_zpow w₀]
        change ((U_mat k i : Comp w₀)) * ((M_int σ j k : Comp w₀) * Λ j) = _
        ring
      have hsum_t : (∑ k : Fin r, localLog w₀.val (mapUnits ι (mapUnits σ.toRingHom (ε k ^ (U_pair i).2 k)))) =
          ∑ k : Fin r, ∑ j : Fin r, ((M_int σ j k : Comp w₀) * (U_mat k i : Comp w₀)) * Λ j :=
        Finset.sum_congr rfl fun k _ => hterm k
      rw [hsum_t, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    have h0 : ∑ i : Fin m, s₀ (b i) * localLog w₀.val (mapUnits ι (mapUnits σ.toRingHom (u i))) = 0 := hall_σ σ
    simp_rw [hlog_u] at h0
    rw [← h0]
    have hML_coe : ∀ j k : Fin r, (M_L σ).map (algebraMap L (Comp w₀)) j k = (M_int σ j k : Comp w₀) := by
      intro j k
      change (algebraMap L (Comp w₀)) ((Int.castRingHom L) (M_int σ j k)) = _
      simp
    have hlhs : (∑ j : Fin r, ((M_L σ).map (algebraMap L (Comp w₀))).mulVec v_p j * Λ j) =
        ∑ j : Fin r, ∑ k : Fin r, ∑ i : Fin m,
          (M_int σ j k : Comp w₀) * ((U_mat k i : Comp w₀) * s₀ (b i)) * Λ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mulVec, dotProduct, hML_coe, v_p, Finset.mul_sum, Finset.sum_mul]
    have hrhs : (∑ i : Fin m, s₀ (b i) *
          ∑ j : Fin r, (∑ k : Fin r, (M_int σ j k : Comp w₀) * (U_mat k i : Comp w₀)) * Λ j) =
        ∑ i : Fin m, ∑ j : Fin r, ∑ k : Fin r,
          s₀ (b i) * ((M_int σ j k : Comp w₀) * (U_mat k i : Comp w₀) * Λ j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hlhs, hrhs]
    have hswap : ∀ j : Fin r,
        (∑ k : Fin r, ∑ i : Fin m,
          (M_int σ j k : Comp w₀) * ((U_mat k i : Comp w₀) * s₀ (b i)) * Λ j) =
        ∑ i : Fin m, ∑ k : Fin r,
          s₀ (b i) * ((M_int σ j k : Comp w₀) * (U_mat k i : Comp w₀) * Λ j) := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hswap]
    rw [Finset.sum_comm]
  have hW_ne : W ≠ ⊥ := fun hbot => hv_p_ne0 (by rwa [hbot] at hv_p_mem)
  have hW_inv : ∀ τ : G, ∀ v ∈ W, ((M_L τ).map (algebraMap L (Comp w₀))).mulVec v ∈ W := by
    intro τ v hv σ
    have hmul : (M_L σ).map (algebraMap L (Comp w₀)) * (M_L τ).map (algebraMap L (Comp w₀)) =
        (M_L (σ * τ)).map (algebraMap L (Comp w₀)) := by
      rw [← Matrix.map_mul]; simp only [M_L, ← Matrix.map_mul, hM_mul σ τ]
    have hmv : ((M_L σ).map (algebraMap L (Comp w₀))).mulVec
        (((M_L τ).map (algebraMap L (Comp w₀))).mulVec v) =
        ((M_L (σ * τ)).map (algebraMap L (Comp w₀))).mulVec v := by
      rw [Matrix.mulVec_mulVec, hmul]
    rw [hmv]
    exact hv (σ * τ)
  -- Step 6: Extract a simultaneous eigenvector `v* ∈ W` with eigenvalues `χ : G → L`
  obtain ⟨χ, v_star, hv_star_W, hv_star_ne0, hv_star_eig⟩ :=
    exists_common_eigenvector (algebraMap L (Comp w₀)) hsplit_L M_L hM_L_comm hM_L_pow W hW_ne hW_inv
  -- Step 7: Use kernel base-change + Archimedean multiplicity-free bound to lift `v*` to `L`!
  let B_L : Matrix (G × Fin r) (Fin r) L :=
    fun p k => M_L p.1 p.2 k - if p.2 = k then χ p.1 else 0
  have hv_star_ker : (B_L.map (algebraMap L (Comp w₀))).mulVec v_star = 0 := by
    funext ⟨σ, j⟩
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hmap : ∀ x : Fin r,
        (B_L.map (algebraMap L (Comp w₀))) (σ, j) x =
          algebraMap L (Comp w₀) (M_L σ j x) - if j = x then algebraMap L (Comp w₀) (χ σ) else 0 := by
      intro x
      change algebraMap L (Comp w₀) (M_L σ j x - if j = x then χ σ else 0) = _
      rw [map_sub, apply_ite (algebraMap L (Comp w₀)), map_zero]
    simp only [hmap, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sub_eq_zero]
    have hj := congrFun (hv_star_eig σ) j
    simpa [Matrix.mulVec, dotProduct] using hj
  have hdim_ge1 : 1 ≤ Module.finrank L (LinearMap.ker B_L.mulVecLin) := by
    rw [← kernel_finrank_map_eq (algebraMap L (Comp w₀)) B_L]
    have hne : LinearMap.ker (B_L.map (algebraMap L (Comp w₀))).mulVecLin ≠ ⊥ := by
      intro hbot
      have hmem : v_star ∈ LinearMap.ker (B_L.map (algebraMap L (Comp w₀))).mulVecLin :=
        LinearMap.mem_ker.mpr hv_star_ker
      rw [hbot] at hmem
      exact hv_star_ne0 hmem
    exact Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.mp h0)
  have hdim_le1 : Module.finrank L (LinearMap.ker B_L.mulVecLin) ≤ 1 := by
    have hne_emb : Nonempty (L →+* ℂ) :=
      Fintype.card_pos_iff.mp (by rw [NumberField.Embeddings.card]; exact Module.finrank_pos)
    let τ_L : L →+* ℂ := Classical.arbitrary (L →+* ℂ)
    rw [← kernel_finrank_map_eq τ_L B_L]
    have hB_eq : B_L.map τ_L = (fun (p : G × Fin r) (k : Fin r) =>
        (M_int p.1 p.2 k : ℂ) - if p.2 = k then τ_L (χ p.1) else 0) := by
      funext ⟨σ, j⟩ k
      change τ_L ((Int.castRingHom L) (M_int σ j k) - if j = k then χ σ else 0) = _
      rw [map_sub, Int.coe_castRingHom, map_intCast, apply_ite τ_L, map_zero]
    rw [hB_eq]
    exact dim_unit_eigenspace_le_one M_int hM_def (fun σ => τ_L (χ σ))
  have hdim_eq1 : Module.finrank L (LinearMap.ker B_L.mulVecLin) = 1 := le_antisymm hdim_le1 hdim_ge1
  obtain ⟨c, hc_ne0, _, hlift⟩ := kernel_dim_one_lift (algebraMap L (Comp w₀)) B_L hdim_eq1
  obtain ⟨lam, hlam⟩ := hlift v_star hv_star_ker
  have hlam_ne0 : lam ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hlam; exact hv_star_ne0 hlam
  -- Step 8: Plug `v_star = lam • (algebraMap L (Comp w₀) ∘ c)` into `v_star ∈ W` at `σ = 1`!
  have hrel_star := hv_star_W 1
  have hM1 : (M_L 1).map (algebraMap L (Comp w₀)) = 1 := by
    simp [M_L, hM_one, Matrix.map_one]
  rw [hM1, Matrix.one_mulVec, hlam] at hrel_star
  have hrel_c : ∑ j : Fin r, algebraMap L (Comp w₀) (c j) * Λ j = 0 := by
    have h1 : lam * ∑ j : Fin r, algebraMap L (Comp w₀) (c j) * Λ j = 0 := by
      rw [Finset.mul_sum]
      simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hrel_star
    exact (mul_eq_zero.mp h1).resolve_left hlam_ne0
  -- Step 9: Contradict Brumer's `p`-adic Baker theorem (`brumer_padic_baker`)!
  have hεL_indep : ∀ a : Fin r → ℤ, (∏ j, (mapUnits ι (ε j)) ^ a j) = 1 → ∀ j, a j = 0 := by
    intro a ha j
    have ha' : (∏ k, ε k ^ a k) = 1 := by
      apply mapUnits_injective ι
      simpa only [map_prod, map_zpow, map_one] using ha
    exact hε_indep a ha' j
  have hc0 : ∀ j : Fin r, c j = 0 := brumer_padic_baker w₀ (fun j => mapUnits ι (ε j)) hεL_indep c hrel_c
  exact hc_ne0 (funext hc0)

end GaloisReduction

end BrumerPhase1

theorem OMA.solution : OMA.R_wp_leopoldt_s_conjecture_R1.H1 :=
  BrumerPhase1.brumer_leopoldt_abelian
