import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R2

open Filter
open scoped Asymptotics Nat

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R2.H2 := by
  intro h1 k
  refine ⟨RiemannZetaMoments.arithmeticFactor k *
    ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !, ?_, h1 k⟩
  refine mul_pos ?_ (Finset.prod_pos fun j _ =>
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos j))
      (Nat.cast_pos.mpr (Nat.factorial_pos (j + k))))
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [RiemannZetaMoments.arithmeticFactor_zero]
    norm_num
  -- Helper: elementary upper bound on (1 - t)^n for t ∈ [0, 1]
  have hpow_ub : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (1 - t) ^ n ≤ 1 - (n : ℝ) * t + (n : ℝ) ^ 2 * t ^ 2 := by
    intro n t ht0 ht1
    induction n with
    | zero => simp
    | succ n ih =>
      have h1t : 0 ≤ 1 - t := by linarith
      calc (1 - t) ^ (n + 1)
          = (1 - t) * (1 - t) ^ n := by rw [pow_succ']
        _ ≤ (1 - t) * (1 - (n : ℝ) * t + (n : ℝ) ^ 2 * t ^ 2) :=
            mul_le_mul_of_nonneg_left ih h1t
        _ = 1 - ((n : ℝ) + 1) * t + ((n : ℝ) + (n : ℝ) ^ 2) * t ^ 2 - (n : ℝ) ^ 2 * t ^ 3 := by
            ring
        _ ≤ 1 - ((n + 1 : ℕ) : ℝ) * t + ((n + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 := by
            push_cast
            nlinarith [sq_nonneg t, sq_nonneg (n : ℝ), mul_nonneg (sq_nonneg (n : ℝ)) (pow_nonneg ht0 3)]
  -- Helper: Weierstrass lower bound 1 - ∑ u ≤ ∏ (1 - u)
  have hweier : ∀ (t : Finset Nat.Primes) (u : Nat.Primes → ℝ),
      (∀ p ∈ t, 0 ≤ u p ∧ u p ≤ 1) →
      1 - ∑ p ∈ t, u p ≤ ∏ p ∈ t, (1 - u p) := by
    intro t u hu
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      have ha0 : 0 ≤ u a := (hu a (Finset.mem_cons_self a s)).1
      have ha1 : u a ≤ 1 := (hu a (Finset.mem_cons_self a s)).2
      have hs : 1 - ∑ p ∈ s, u p ≤ ∏ p ∈ s, (1 - u p) :=
        ih fun p hp => hu p (Finset.mem_cons_of_mem hp)
      have hsum_nonneg : 0 ≤ ∑ p ∈ s, u p :=
        Finset.sum_nonneg fun p hp => (hu p (Finset.mem_cons_of_mem hp)).1
      have h1a : 0 ≤ 1 - u a := by linarith
      calc 1 - (u a + ∑ p ∈ s, u p)
          ≤ (1 - u a) * (1 - ∑ p ∈ s, u p) := by nlinarith
        _ ≤ (1 - u a) * ∏ p ∈ s, (1 - u p) := mul_le_mul_of_nonneg_left hs h1a
  -- Helper: polynomial bound on multichoose
  have hmult_le : ∀ m : ℕ, k.multichoose m ≤ (k + m) ^ k := by
    intro m
    rw [Nat.multichoose_eq]
    have hsub : m ≤ k + m - 1 := by omega
    rw [← Nat.choose_symm hsub]
    calc (k + m - 1).choose (k + m - 1 - m)
        ≤ (k + m - 1) ^ (k + m - 1 - m) := by
          have := Nat.descFactorial_eq_factorial_mul_choose (k + m - 1) (k + m - 1 - m)
          have h1 : (k + m - 1).choose (k + m - 1 - m) ≤ (k + m - 1).descFactorial (k + m - 1 - m) :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos _) |>.trans_eq this.symm
          exact h1.trans (Nat.descFactorial_le_pow _ _)
      _ ≤ (k + m) ^ k := by
          have heq : k + m - 1 - m = k - 1 := by omega
          rw [heq]
          exact le_trans
            (Nat.pow_le_pow_left (by omega) _)
            (Nat.pow_le_pow_right (by omega) (by omega))
  -- Geometric-polynomial majorant
  let g : ℕ → ℝ := fun m => ((k + m + 2 : ℕ) : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ m
  have hg_summable : Summable g := by
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one (2 * k) (by norm_num)
    have hshift : Summable (fun m : ℕ =>
        ((m + (k + 2) : ℕ) : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ (m + (k + 2))) :=
      hbase.comp_injective (add_left_injective (k + 2))
    have hmul := hshift.mul_left ((2 : ℝ) ^ (k + 2))
    refine hmul.congr fun m => ?_
    dsimp [g]
    have hcomm : m + (k + 2) = k + m + 2 := by omega
    rw [hcomm, pow_add (1 / 2 : ℝ) (k + m) 2, pow_add (1 / 2 : ℝ) k m,
      pow_add (2 : ℝ) k 2]
    have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ k * 2 ^ 2 * (((k + m + 2 : ℕ) : ℝ) ^ (2 * k) *
          ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ 2))
        = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (2 ^ 2 * (1 / 2 : ℝ) ^ 2) *
          (((k + m + 2 : ℕ) : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ m) := by ring
      _ = ((k + m + 2 : ℕ) : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ m := by
          rw [hcancel]; norm_num
  -- Local factor and constants
  let f : Nat.Primes → ℝ := fun p =>
    (1 - 1 / (p : ℝ)) ^ (k ^ 2) *
      ∑' m : ℕ, (k.multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m
  let M : ℝ := ∑' m : ℕ, g m
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun m => by positivity
  let a : ℝ := (k : ℝ) ^ 2
  let C : ℝ := M + a ^ 3 + a ^ 2 * M
  -- Prime-wise bounds
  have hlocal : ∀ p : Nat.Primes,
      0 < f p ∧ 1 - a ^ 2 / (p : ℝ) ^ 2 ≤ f p ∧ f p ≤ 1 + C / (p : ℝ) ^ 2 := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast p.2.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    let x : ℝ := 1 / (p : ℝ)
    have hx_pos : 0 < x := div_pos one_pos hp_pos
    have hx_le : x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hterm_le : ∀ m : ℕ,
        (k.multichoose (m + 2) : ℝ) ^ 2 / (p : ℝ) ^ (m + 2) ≤ x ^ 2 * g m := by
      intro m
      have hm : (k.multichoose (m + 2) : ℝ) ≤ ((k + m + 2 : ℕ) : ℝ) ^ k := by
        have := hmult_le (m + 2)
        have heq : k + (m + 2) = k + m + 2 := by omega
        rw [heq] at this
        exact_mod_cast this
      have hm_sq : (k.multichoose (m + 2) : ℝ) ^ 2 ≤ ((k + m + 2 : ℕ) : ℝ) ^ (2 * k) := by
        calc (k.multichoose (m + 2) : ℝ) ^ 2
            ≤ (((k + m + 2 : ℕ) : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
          _ = ((k + m + 2 : ℕ) : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have hpow_le : (1 / (p : ℝ)) ^ m ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) hx_le m
      have hdiv_eq : (k.multichoose (m + 2) : ℝ) ^ 2 / (p : ℝ) ^ (m + 2) =
          x ^ 2 * ((k.multichoose (m + 2) : ℝ) ^ 2 * (1 / (p : ℝ)) ^ m) := by
        dsimp [x]
        rw [pow_add, one_div_pow, one_div_pow]
        ring
      rw [hdiv_eq]
      dsimp [g]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      exact mul_le_mul hm_sq hpow_le (by positivity) (by positivity)
    have hrem_summable : Summable (fun m : ℕ =>
        (k.multichoose (m + 2) : ℝ) ^ 2 / (p : ℝ) ^ (m + 2)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le (hg_summable.mul_left (x ^ 2))
    have hterm_summable : Summable (fun m : ℕ =>
        (k.multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m) :=
      (summable_nat_add_iff 2).mp hrem_summable
    have hsplit : ∑' m : ℕ, (k.multichoose m : ℝ) ^ 2 / (p : ℝ) ^ m =
        1 + a * x + ∑' m : ℕ, (k.multichoose (m + 2) : ℝ) ^ 2 / (p : ℝ) ^ (m + 2) := by
      rw [hterm_summable.tsum_eq_zero_add]
      have htail : Summable (fun m : ℕ =>
          (k.multichoose (m + 1) : ℝ) ^ 2 / (p : ℝ) ^ (m + 1)) :=
        (summable_nat_add_iff 1).mpr hterm_summable
      rw [htail.tsum_eq_zero_add]
      have hmc1 : k.multichoose 1 = k := by simp [Nat.multichoose_eq]
      simp only [Nat.multichoose_zero_right, hmc1, Nat.cast_one, one_pow, pow_zero, div_one,
        pow_one, zero_add, add_assoc]
      dsimp [a, x]
      ring
    let R : ℝ := ∑' m : ℕ, (k.multichoose (m + 2) : ℝ) ^ 2 / (p : ℝ) ^ (m + 2)
    have hR_nonneg : 0 ≤ R := tsum_nonneg fun _ => by positivity
    have hR_le : R ≤ M * x ^ 2 := by
      calc R ≤ ∑' m : ℕ, x ^ 2 * g m :=
            hrem_summable.tsum_le_tsum hterm_le (hg_summable.mul_left (x ^ 2))
        _ = x ^ 2 * M := tsum_mul_left
        _ = M * x ^ 2 := mul_comm _ _
    have hf_eq : f p = (1 - x) ^ (k ^ 2) * (1 + a * x + R) := by
      dsimp [f, x]
      rw [hsplit]
    have h1x_pos : 0 < 1 - x := by linarith
    have hpos : 0 < f p := by
      rw [hf_eq]
      exact mul_pos (pow_pos h1x_pos _) (by nlinarith [show 0 ≤ a * x by positivity])
    have hlb : 1 - a ^ 2 / (p : ℝ) ^ 2 ≤ f p := by
      have hsq : a ^ 2 / (p : ℝ) ^ 2 = a ^ 2 * x ^ 2 := by dsimp [x]; ring
      rw [hsq]
      by_cases hax : a * x ≤ 1
      · have h1 : 1 - a * x ≤ (1 - x) ^ (k ^ 2) := by
          have hb : 1 + ((k ^ 2 : ℕ) : ℝ) * (-x) ≤ (1 + (-x)) ^ (k ^ 2) :=
            one_add_mul_le_pow (by linarith only [hx_le]) (k ^ 2)
          have hcast : ((k ^ 2 : ℕ) : ℝ) = a := by dsimp [a]; push_cast; rfl
          rw [hcast, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hb
          exact hb
        have h2 : 1 + a * x ≤ 1 + a * x + R := by linarith
        rw [hf_eq]
        calc 1 - a ^ 2 * x ^ 2
            = (1 - a * x) * (1 + a * x) := by ring
          _ ≤ (1 - x) ^ (k ^ 2) * (1 + a * x + R) :=
              mul_le_mul h1 h2 (by positivity) (pow_nonneg h1x_pos.le _)
      · have hneg : 1 - a ^ 2 * x ^ 2 ≤ 0 := by
          have : 1 < a * x := not_le.mp hax
          nlinarith
        exact hneg.trans hpos.le
    have hub : f p ≤ 1 + C / (p : ℝ) ^ 2 := by
      have hsq : C / (p : ℝ) ^ 2 = C * x ^ 2 := by dsimp [x]; ring
      rw [hsq, hf_eq]
      have hpow : (1 - x) ^ (k ^ 2) ≤ 1 - a * x + a ^ 2 * x ^ 2 := by
        have hb := hpow_ub (k ^ 2) x hx_pos.le (by linarith only [hx_le])
        have hcast : ((k ^ 2 : ℕ) : ℝ) = a := by dsimp [a]; push_cast; rfl
        rw [hcast] at hb
        exact hb
      have hB_le : 1 + a * x + R ≤ 1 + a * x + M * x ^ 2 := by linarith only [hR_le]
      have hA_nn : 0 ≤ 1 - a * x + a ^ 2 * x ^ 2 := by
        have hsq : 0 ≤ (1 - a * x / 2) ^ 2 + 3 / 4 * (a * x) ^ 2 := by positivity
        linarith only [hsq]
      calc (1 - x) ^ (k ^ 2) * (1 + a * x + R)
          ≤ (1 - a * x + a ^ 2 * x ^ 2) * (1 + a * x + M * x ^ 2) :=
            mul_le_mul hpow hB_le (by positivity) hA_nn
        _ = 1 + M * x ^ 2 + (a ^ 3 - a * M) * x ^ 3 + a ^ 2 * M * x ^ 4 := by ring
        _ ≤ 1 + (M + a ^ 3 + a ^ 2 * M) * x ^ 2 := by
            have hx_le1 : x ≤ 1 := by linarith only [hx_le]
            have hx3 : x ^ 3 ≤ x ^ 2 := by
              rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg x) hx_le1
            have hx4 : x ^ 4 ≤ x ^ 2 := by
              rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
              exact (mul_le_of_le_one_right (pow_nonneg hx_pos.le 3) hx_le1).trans hx3
            have hterm1 : a ^ 3 * x ^ 3 ≤ a ^ 3 * x ^ 2 :=
              mul_le_mul_of_nonneg_left hx3 (by positivity)
            have hterm2 : 0 ≤ a * M * x ^ 3 := by positivity
            have hterm3 : a ^ 2 * M * x ^ 4 ≤ a ^ 2 * M * x ^ 2 :=
              mul_le_mul_of_nonneg_left hx4 (by positivity)
            linarith only [hterm1, hterm2, hterm3]
    exact ⟨hpos, hlb, hub⟩
  -- Summability of 1 / p^2 over primes
  have hsum_inv_sq : Summable (fun p : Nat.Primes => 1 / (p : ℝ) ^ 2) := by
    have hnat : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    exact hnat.comp_injective Subtype.val_injective
  -- Summability of |f p - 1| and Multipliability of f
  let D : ℝ := max (a ^ 2) C
  have hsum_abs : Summable (fun p : Nat.Primes => |f p - 1|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
      (hsum_inv_sq.mul_left D)
    obtain ⟨_, hlb, hub⟩ := hlocal p
    rw [abs_le]
    have h1 : a ^ 2 / (p : ℝ) ^ 2 ≤ D * (1 / (p : ℝ) ^ 2) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : C / (p : ℝ) ^ 2 ≤ D * (1 / (p : ℝ) ^ 2) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    exact ⟨by linarith, by linarith⟩
  have hmulti : Multipliable f := by
    have h := Real.multipliable_one_add_of_summable (hsum_abs.of_abs)
    simpa only [add_sub_cancel] using h
  -- Strict positivity of the infinite product via Weierstrass tail bound
  let u : Nat.Primes → ℝ := fun p => a ^ 2 / (p : ℝ) ^ 2
  have hu_summable : Summable u := by
    have := hsum_inv_sq.mul_left (a ^ 2)
    exact this.congr fun p => by dsimp [u]; ring
  have htail_tendsto : Tendsto (fun s : Finset Nat.Primes => ∑ p ∈ s, u p)
      atTop (nhds (∑' p : Nat.Primes, u p)) := hu_summable.hasSum
  have hev : ∀ᶠ s : Finset Nat.Primes in atTop,
      ∑' p : Nat.Primes, u p - 1 / 2 < ∑ p ∈ s, u p :=
    (tendsto_order.mp htail_tendsto).1 _ (by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  have hprod_lb : ∀ᶠ s : Finset Nat.Primes in atTop,
      (∏ p ∈ s₀, f p) * (1 / 2) ≤ ∏ p ∈ s, f p := by
    rw [Filter.eventually_atTop]
    refine ⟨s₀, fun s hs => ?_⟩
    have hsum_diff : ∑ p ∈ s \ s₀, u p ≤ 1 / 2 := by
      have h1 : ∑ p ∈ s₀, u p + ∑ p ∈ s \ s₀, u p = ∑ p ∈ s, u p :=
        Finset.sum_union Finset.disjoint_sdiff |>.symm.trans (by
          congr 1
          exact Finset.union_sdiff_of_subset hs)
      have h2 : ∑ p ∈ s, u p ≤ ∑' p : Nat.Primes, u p :=
        hu_summable.sum_le_tsum s (fun p _ => by dsimp [u]; positivity)
      have h3 : ∑' p : Nat.Primes, u p - 1 / 2 < ∑ p ∈ s₀, u p := hs₀ s₀ le_rfl
      linarith
    have hu_bounds : ∀ p ∈ s \ s₀, 0 ≤ u p ∧ u p ≤ 1 := by
      intro p hp
      have hup_nn : 0 ≤ u p := by dsimp [u]; positivity
      have hup_le : u p ≤ ∑ q ∈ s \ s₀, u q :=
        Finset.single_le_sum (fun q _ => by dsimp [u]; positivity) hp
      exact ⟨hup_nn, by linarith⟩
    have hdiff_lb : 1 / 2 ≤ ∏ p ∈ s \ s₀, f p := by
      calc (1 / 2 : ℝ)
          ≤ 1 - ∑ p ∈ s \ s₀, u p := by linarith
        _ ≤ ∏ p ∈ s \ s₀, (1 - u p) := hweier (s \ s₀) u hu_bounds
        _ ≤ ∏ p ∈ s \ s₀, f p := Finset.prod_le_prod
            (fun p hp => by linarith [(hu_bounds p hp).2])
            (fun p _ => (hlocal p).2.1)
    have hprod_split : ∏ p ∈ s, f p = (∏ p ∈ s₀, f p) * ∏ p ∈ s \ s₀, f p := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hs]
    rw [hprod_split]
    exact mul_le_mul_of_nonneg_left hdiff_lb
      (Finset.prod_nonneg fun p _ => (hlocal p).1.le)
  have htsum_lb : (∏ p ∈ s₀, f p) * (1 / 2) ≤ ∏' p : Nat.Primes, f p :=
    ge_of_tendsto hmulti.hasProd hprod_lb
  have hs0_pos : 0 < (∏ p ∈ s₀, f p) * (1 / 2) :=
    mul_pos (Finset.prod_pos fun p _ => (hlocal p).1) (by norm_num)
  exact lt_of_lt_of_le hs0_pos htsum_lb
