import OMAStatements.S_mo_489345

open OMA.S_mo_489345

namespace OMA.P489345

/-- Geometric sum 1 + p + ... + p^(k-1), the p-adic valuation of (p^k)!. -/
def wsum (p k : ℕ) : ℕ := ∑ j ∈ Finset.range k, p ^ j

lemma norm_sum_le_ultra {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  revert h
  refine Finset.induction_on s (by intro _; simpa using hC) ?_
  intro a s ha ih h
  rw [Finset.sum_insert ha]
  have h1 : ‖f a + ∑ i ∈ s, f i‖ ≤ max ‖f a‖ ‖∑ i ∈ s, f i‖ := by
    first
      | exact padicNormE.nonarchimedean _ _
      | exact IsUltrametricDist.norm_add_le_max _ _
  exact h1.trans (max_le (h a (Finset.mem_insert_self a s))
    (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

lemma mk_cauchyMul {K : Type*} [CommRing K] (f g : ℕ → K) :
    PowerSeries.mk (cauchyMul f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk, cauchyMul, Nat.succ_eq_add_one]

lemma derivativeFun_mk {K : Type*} [CommRing K] (f : ℕ → K) :
    PowerSeries.derivative K (PowerSeries.mk f) = PowerSeries.mk (serDeriv f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk, serDeriv]
  ring

lemma ode_unique {K : Type*} [Field K] [CharZero K] (a u v : ℕ → K)
    (hu : ∀ n, serDeriv u n = - cauchyMul a u n) (hv : ∀ n, serDeriv v n = - cauchyMul a v n)
    (h0 : u 0 = v 0) : ∀ n, u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact h0
    · have h1 := hu n
      have h2 := hv n
      simp only [serDeriv, cauchyMul] at h1 h2
      have hs : ∑ i ∈ Finset.range (n + 1), a i * u (n - i) =
          ∑ i ∈ Finset.range (n + 1), a i * v (n - i) :=
        Finset.sum_congr rfl (fun i _ => by rw [ih (n - i) (by omega)])
      have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact mul_left_cancel₀ hne (by rw [h1, h2, hs])

lemma frob_deriv {K : Type*} [CommRing K] (p : ℕ) (hp : 0 < p) (a y : ℕ → K)
    (hy : ∀ n, serDeriv y n = - cauchyMul a y n) (n : ℕ) :
    serDeriv (frobPull p y) n = - cauchyMul (formPull p a) (frobPull p y) n := by
  by_cases hd : p ∣ n + 1
  · obtain ⟨m, hm⟩ : ∃ m, n + 1 = p * (m + 1) := by
      obtain ⟨c, hc⟩ := hd
      rcases c with _ | c
      · simp at hc
      · exact ⟨c, hc⟩
    have hL : serDeriv (frobPull p y) n = (p : K) * serDeriv y m := by
      simp only [serDeriv, frobPull]
      rw [if_pos ⟨m + 1, hm⟩, hm, Nat.mul_div_cancel_left _ hp]
      have e : ((n : K) + 1) = (p : K) * ((m : K) + 1) := by
        have h := congrArg (Nat.cast : ℕ → K) hm
        push_cast at h
        exact h
      rw [e]
      ring
    have key : cauchyMul (formPull p a) (frobPull p y) n = (p : K) * cauchyMul a y m := by
      simp only [cauchyMul, Finset.mul_sum]
      have hsub : (Finset.range (m + 1)).image (fun i => p * i + (p - 1)) ⊆
          Finset.range (n + 1) := by
        intro k hk
        simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
        obtain ⟨i, hi, rfl⟩ := hk
        have h1 : p * i ≤ p * m := Nat.mul_le_mul_left p (by omega)
        have h2 : p * (m + 1) = p * m + p := by ring
        omega
      have hzero : ∀ k ∈ Finset.range (n + 1),
          k ∉ (Finset.range (m + 1)).image (fun i => p * i + (p - 1)) →
          formPull p a k * frobPull p y (n - k) = 0 := by
        intro k hk hk'
        simp only [formPull]
        split_ifs with h1
        · exfalso
          apply hk'
          obtain ⟨c, hc⟩ := h1
          rcases c with _ | j
          · simp at hc
          · simp only [Finset.mem_image, Finset.mem_range]
            have hk2 : k < n + 1 := Finset.mem_range.mp hk
            have h3 : p * (j + 1) = p * j + p := by ring
            refine ⟨j, ?_, by omega⟩
            have h4 : p * (j + 1) ≤ p * (m + 1) := by omega
            have := Nat.le_of_mul_le_mul_left h4 hp
            omega
        · simp
      have himg : ∑ k ∈ (Finset.range (m + 1)).image (fun i => p * i + (p - 1)),
            formPull p a k * frobPull p y (n - k) =
          ∑ i ∈ Finset.range (m + 1),
            formPull p a (p * i + (p - 1)) * frobPull p y (n - (p * i + (p - 1))) := by
        apply Finset.sum_image
        intro x _ z _ hxz
        have hxz' : p * x = p * z := by simp only at hxz; omega
        exact Nat.eq_of_mul_eq_mul_left hp hxz'
      rw [← Finset.sum_subset hsub hzero, himg]
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
      have e1 : p * i + (p - 1) + 1 = p * (i + 1) := by
        have : p * (i + 1) = p * i + p := by ring
        omega
      have e2 : n - (p * i + (p - 1)) = p * (m - i) := by
        have : p * (m + 1) = p * (m - i) + p * i + p := by
          rw [show m + 1 = (m - i) + i + 1 by omega]
          ring
        omega
      simp only [formPull, frobPull]
      rw [if_pos ⟨i + 1, e1⟩, e1, Nat.mul_div_cancel_left _ hp, if_pos ⟨m - i, e2⟩, e2,
        Nat.mul_div_cancel_left _ hp, Nat.add_sub_cancel]
      ring
    rw [hL, hy m, key]
    ring
  · have hL : serDeriv (frobPull p y) n = 0 := by
      simp only [serDeriv, frobPull]
      rw [if_neg hd, mul_zero]
    have hR : cauchyMul (formPull p a) (frobPull p y) n = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk2 : k < n + 1 := Finset.mem_range.mp hk
      simp only [formPull, frobPull]
      split_ifs with h1 h2 <;>
        first
          | (exfalso
             exact hd (by
               have e : n + 1 = (k + 1) + (n - k) := by omega
               rw [e]
               exact Nat.dvd_add h1 h2))
          | simp
    rw [hL, hR, neg_zero]

theorem dwork_bound (p : ℕ) [hp : Fact p.Prime] (φ y : ℕ → ℚ_[p]) (hφc : DiscAnalytic p φ)
    (h0 : φ 0 ≠ 0) (hy0 : y 0 = 1)
    (hrel : ∀ n, φ 0 * y n = cauchyMul φ (frobPull p y) n) : DiscAnalytic p y := by
  intro ρ hρ hρ1
  have hp1 : 1 < p := hp.out.one_lt
  have hρne : ρ ≠ 0 := hρ.ne'
  obtain ⟨C0, hC0⟩ := hφc ρ hρ hρ1
  have hC0' : ∀ i, ‖φ i‖ * ρ ^ i ≤ C0 := fun i => hC0 ⟨i, rfl⟩
  have hn0 : 0 < ‖φ 0‖ := norm_pos_iff.mpr h0
  obtain ⟨C, hC1, hψC⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ i, ‖φ i / φ 0‖ * ρ ^ i ≤ C := by
    refine ⟨max (C0 / ‖φ 0‖) 1, le_max_right _ _, fun i => ?_⟩
    rw [norm_div, div_mul_eq_mul_div]
    have := hC0' i
    have h2 : ‖φ i‖ * ρ ^ i / ‖φ 0‖ ≤ C0 / ‖φ 0‖ := by gcongr
    exact h2.trans (le_max_left _ _)
  have hCne : C ≠ 0 := by positivity
  have hψ0 : ‖φ 0 / φ 0‖ = 1 := by rw [div_self h0, norm_one]
  have hr_pos : ∀ k, 0 < ρ ^ (p ^ k) := fun k => pow_pos hρ _
  have hr_le : ∀ k, ρ ^ (p ^ k) ≤ ρ := fun k =>
    pow_le_of_le_one hρ.le hρ1.le (pow_ne_zero _ (by omega))
  have hψb : ∀ k i, ‖φ i / φ 0‖ * (ρ ^ (p ^ k)) ^ i ≤ max 1 (C * ρ ^ (p ^ k) / ρ) := by
    intro k i
    rcases i with _ | i
    · rw [pow_zero, mul_one, hψ0]
      exact le_max_left _ _
    · have hq0 : 0 ≤ ρ ^ (p ^ k) / ρ := div_nonneg (hr_pos k).le hρ.le
      have hq1 : ρ ^ (p ^ k) / ρ ≤ 1 := (div_le_one hρ).mpr (hr_le k)
      have e : (ρ ^ (p ^ k)) ^ (i + 1) = ρ ^ (i + 1) * (ρ ^ (p ^ k) / ρ) ^ (i + 1) := by
        rw [div_pow]
        field_simp
      calc ‖φ (i + 1) / φ 0‖ * (ρ ^ (p ^ k)) ^ (i + 1)
          = (‖φ (i + 1) / φ 0‖ * ρ ^ (i + 1)) * (ρ ^ (p ^ k) / ρ) ^ (i + 1) := by
            rw [e]; ring
        _ ≤ C * (ρ ^ (p ^ k) / ρ) ^ (i + 1) :=
            mul_le_mul_of_nonneg_right (hψC _) (pow_nonneg hq0 _)
        _ ≤ C * (ρ ^ (p ^ k) / ρ) :=
            mul_le_mul_of_nonneg_left (pow_le_of_le_one hq0 hq1 (Nat.succ_ne_zero i))
              (by linarith)
        _ = C * ρ ^ (p ^ k) / ρ := by ring
        _ ≤ max 1 (C * ρ ^ (p ^ k) / ρ) := le_max_right _ _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hρ (by linarith : (0 : ℝ) < C)) hρ1
  set b : ℕ → ℝ := fun k => max 1 (C * ρ ^ (p ^ k) / ρ) with hb
  have hb1 : ∀ k, 1 ≤ b k := fun k => le_max_left _ _
  have hbN : ∀ k, N ≤ k → b k = 1 := by
    intro k hk
    simp only [hb]
    apply max_eq_left
    have hkp : k < p ^ k := by
      first
        | exact Nat.lt_pow_self hp1
        | exact Nat.lt_pow_self hp1 k
    have h1 : N ≤ p ^ k := by omega
    have h2 : ρ ^ (p ^ k) ≤ ρ ^ N := pow_le_pow_of_le_one hρ.le hρ1.le h1
    have h4 : C * ρ ^ N < ρ := by
      calc C * ρ ^ N < C * (ρ / C) := mul_lt_mul_of_pos_left hN (by linarith)
        _ = ρ := by field_simp
    rw [div_le_one hρ]
    calc C * ρ ^ (p ^ k) ≤ C * ρ ^ N := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ ρ := h4.le
  set D : ℕ → ℝ := fun k => ∏ j ∈ Finset.Ico k N, b j with hD
  have hD1 : ∀ k, 1 ≤ D k := by
    intro k
    calc (1 : ℝ) = ∏ j ∈ Finset.Ico k N, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.Ico k N, b j :=
          Finset.prod_le_prod (fun _ _ => zero_le_one) (fun j _ => hb1 j)
  have hbD : ∀ k, b k * D (k + 1) ≤ D k := by
    intro k
    by_cases hk : k < N
    · exact le_of_eq (Finset.prod_eq_prod_Ico_succ_bot hk b).symm
    · have hk' : N ≤ k := not_lt.mp hk
      have e1 : Finset.Ico k N = ∅ := Finset.Ico_eq_empty_of_le hk'
      have e2 : Finset.Ico (k + 1) N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      show b k * ∏ j ∈ Finset.Ico (k + 1) N, b j ≤ ∏ j ∈ Finset.Ico k N, b j
      rw [e1, e2, Finset.prod_empty, hbN k hk']
      norm_num
  have main : ∀ n k, ‖y n‖ * (ρ ^ (p ^ k)) ^ n ≤ D k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        rw [hy0, norm_one, pow_zero, mul_one]
        exact hD1 k
      · have hyn : y n = ∑ i ∈ Finset.range (n + 1), φ i / φ 0 * frobPull p y (n - i) := by
          calc y n = (φ 0)⁻¹ * (φ 0 * y n) := (inv_mul_cancel_left₀ h0 _).symm
            _ = _ := by
              rw [hrel n, cauchyMul, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              ring
        have hrn : 0 < (ρ ^ (p ^ k)) ^ n := pow_pos (hr_pos k) n
        rw [hyn, ← le_div_iff₀ hrn]
        apply norm_sum_le_ultra _ _ _ (div_nonneg (by linarith [hD1 k]) hrn.le)
        intro i hi
        beta_reduce
        rw [le_div_iff₀ hrn]
        have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
        unfold frobPull
        split_ifs with hdv
        · obtain ⟨m, hm⟩ := hdv
          have hmn : m < n := by
            by_contra hc
            have h2 : 2 * n ≤ p * m := Nat.mul_le_mul hp1 (not_lt.mp hc)
            omega
          rw [hm, Nat.mul_div_cancel_left m (by omega), norm_mul]
          have hn_eq : (ρ ^ (p ^ k)) ^ n = (ρ ^ (p ^ k)) ^ i * (ρ ^ (p ^ (k + 1))) ^ m := by
            rw [pow_succ, pow_mul, ← pow_mul (ρ ^ (p ^ k)) p m, ← pow_add]
            congr 1
            omega
          rw [hn_eq]
          calc ‖φ i / φ 0‖ * ‖y m‖ * ((ρ ^ (p ^ k)) ^ i * (ρ ^ (p ^ (k + 1))) ^ m)
              = (‖φ i / φ 0‖ * (ρ ^ (p ^ k)) ^ i) * (‖y m‖ * (ρ ^ (p ^ (k + 1))) ^ m) := by
                ring
            _ ≤ b k * D (k + 1) :=
                mul_le_mul (hψb k i) (ih m hmn (k + 1))
                  (mul_nonneg (norm_nonneg _) (pow_nonneg (hr_pos (k + 1)).le _))
                  (by linarith [hb1 k])
            _ ≤ D k := hbD k
        · rw [mul_zero, norm_zero, zero_mul]
          linarith [hD1 k]
  refine ⟨D 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := main n 0
  rw [pow_zero, pow_one] at h
  exact h

theorem part1 (p : ℕ) [hp : Fact p.Prime] (a φ y : ℕ → ℚ_[p]) (_ha : DiscAnalytic p a)
    (hφc : DiscAnalytic p φ) (h0 : φ 0 ≠ 0)
    (hφ : ∀ n, serDeriv φ n = cauchyMul (fun k => formPull p a k - a k) φ n)
    (hy0 : y 0 = 1) (hy : ∀ n, serDeriv y n = - cauchyMul a y n) : DiscAnalytic p y := by
  have hp0 : 0 < p := hp.out.pos
  apply dwork_bound p φ y hφc h0 hy0
  have hE : PowerSeries.mk (serDeriv (frobPull p y)) =
      -(PowerSeries.mk (formPull p a) * PowerSeries.mk (frobPull p y)) := by
    ext n
    rw [PowerSeries.coeff_mk, frob_deriv p hp0 a y hy n, map_neg, ← mk_cauchyMul,
      PowerSeries.coeff_mk]
  have hΦ : PowerSeries.mk (serDeriv φ) =
      (PowerSeries.mk (formPull p a) - PowerSeries.mk a) * PowerSeries.mk φ := by
    have e1 : serDeriv φ = cauchyMul (fun k => formPull p a k - a k) φ := funext hφ
    have e2 : PowerSeries.mk (fun k => formPull p a k - a k) =
        PowerSeries.mk (formPull p a) - PowerSeries.mk a := by
      ext n
      simp [PowerSeries.coeff_mk]
    rw [e1, mk_cauchyMul, e2]
  have hU : ∀ n, serDeriv (cauchyMul φ (frobPull p y)) n =
      - cauchyMul a (cauchyMul φ (frobPull p y)) n := by
    have h1 : PowerSeries.mk (serDeriv (cauchyMul φ (frobPull p y))) =
        -(PowerSeries.mk a * PowerSeries.mk (cauchyMul φ (frobPull p y))) := by
      rw [← derivativeFun_mk, mk_cauchyMul, Derivation.leibniz, derivativeFun_mk,
        derivativeFun_mk, hE, hΦ]
      simp only [smul_eq_mul]
      ring
    intro n
    have h2 := PowerSeries.ext_iff.mp h1 n
    rwa [PowerSeries.coeff_mk, map_neg, ← mk_cauchyMul, PowerSeries.coeff_mk] at h2
  have hV : ∀ n, serDeriv (fun n => φ 0 * y n) n = - cauchyMul a (fun n => φ 0 * y n) n := by
    intro n
    have h := hy n
    simp only [serDeriv, cauchyMul] at h ⊢
    rw [mul_left_comm, h, mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h00 : cauchyMul φ (frobPull p y) 0 = φ 0 * y 0 := by
    simp [cauchyMul, frobPull]
  intro n
  exact (ode_unique a _ _ hU hV h00 n).symm

lemma dvd_fact_mul (p m : ℕ) (hp : 0 < p) : p ^ m * m.factorial ∣ (p * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (p * m).factorial * (p * m + p) ∣ (p * (m + 1)).factorial := by
      have e : p * (m + 1) = (p * m + p - 1) + 1 := by rw [mul_add, mul_one]; omega
      rw [e, Nat.factorial_succ]
      have e2 : p * m + p - 1 + 1 = p * m + p := by omega
      rw [e2, Nat.mul_comm (p * m + p)]
      exact Nat.mul_dvd_mul (Nat.factorial_dvd_factorial (by omega)) dvd_rfl
    have e3 : p ^ (m + 1) * (m + 1).factorial = (p ^ m * m.factorial) * (p * m + p) := by
      rw [Nat.factorial_succ, pow_succ]
      ring
    rw [e3]
    exact (Nat.mul_dvd_mul_right ih _).trans h1

theorem part2 (p : ℕ) [hp : Fact p.Prime] :
    DiscAnalytic p (fun k => if k = 0 then (-1 : ℚ_[p]) else 0) ∧
      ∀ y : ℕ → ℚ_[p], y 0 = 1 →
        (∀ n, serDeriv y n = - cauchyMul (fun k => if k = 0 then (-1 : ℚ_[p]) else 0) y n) →
        ¬ DiscAnalytic p y := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp0 : 0 < p := by omega
  refine ⟨?_, ?_⟩
  · intro ρ _ _
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    show ‖(if n = 0 then (-1 : ℚ_[p]) else 0)‖ * ρ ^ n ≤ 1
    split_ifs with h
    · subst h
      simp
    · simp
  · intro y hy0 hy hconv
    have hstep : ∀ n : ℕ, ((n : ℚ_[p]) + 1) * y (n + 1) = y n := by
      intro n
      have h := hy n
      simp only [serDeriv, cauchyMul] at h
      rw [h, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h0
        simp at h0
    have hfac : ∀ n, y n * (n.factorial : ℚ_[p]) = 1 := by
      intro n
      induction n with
      | zero => simp [hy0]
      | succ n ih =>
        calc y (n + 1) * ((n + 1).factorial : ℚ_[p])
            = (((n : ℚ_[p]) + 1) * y (n + 1)) * (n.factorial : ℚ_[p]) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
          _ = y n * (n.factorial : ℚ_[p]) := by rw [hstep n]
          _ = 1 := ih
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hq1 : 1 ≤ q := by omega
    have hw : ∀ k, q * wsum p k + 1 = p ^ k := by
      intro k
      induction k with
      | zero => simp [wsum]
      | succ k ih =>
        simp only [wsum, Finset.sum_range_succ] at ih ⊢
        calc q * (∑ j ∈ Finset.range k, p ^ j + p ^ k) + 1
            = (q * ∑ j ∈ Finset.range k, p ^ j + 1) + q * p ^ k := by ring
          _ = p ^ k + q * p ^ k := by rw [ih]
          _ = p ^ (k + 1) := by rw [pow_succ, hq]; ring
    have hwk : ∀ k, k ≤ wsum p k := by
      intro k
      induction k with
      | zero => simp [wsum]
      | succ k ih =>
        simp only [wsum, Finset.sum_range_succ] at ih ⊢
        have := pow_pos hp0 k
        omega
    have hdvd : ∀ k, p ^ wsum p k ∣ (p ^ k).factorial := by
      intro k
      induction k with
      | zero => simp [wsum]
      | succ k ih =>
        calc p ^ wsum p (k + 1) = p ^ (p ^ k) * p ^ wsum p k := by
              simp only [wsum, Finset.sum_range_succ, pow_add]
              ring
          _ ∣ p ^ (p ^ k) * (p ^ k).factorial := Nat.mul_dvd_mul_left _ ih
          _ ∣ (p * p ^ k).factorial := dvd_fact_mul p (p ^ k) hp0
          _ = (p ^ (k + 1)).factorial := by rw [pow_succ']
    have hnorm : ∀ k, (p : ℝ) ^ wsum p k ≤ ‖y (p ^ k)‖ := by
      intro k
      have hfn : ‖((p ^ k).factorial : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ wsum p k := by
        obtain ⟨c, hc⟩ := hdvd k
        rw [hc]
        push_cast
        have hnp : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
          first
            | exact Padic.norm_p
            | exact padicNormE.norm_p
            | simp
        rw [norm_mul, norm_pow, hnp]
        have hc1 : ‖(c : ℚ_[p])‖ ≤ 1 := by
          first
            | exact Padic.norm_natCast_le_one c
            | exact padicNormE.norm_nat_le_one c
            | exact_mod_cast Padic.norm_int_le_one (p := p) (c : ℤ)
            | exact_mod_cast padicNormE.norm_int_le_one (p := p) (c : ℤ)
            | exact IsUltrametricDist.norm_natCast_le_one ℚ_[p] c
        calc ((p : ℝ)⁻¹) ^ wsum p k * ‖(c : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ wsum p k * 1 :=
              mul_le_mul_of_nonneg_left hc1 (by positivity)
          _ = ((p : ℝ)⁻¹) ^ wsum p k := mul_one _
      have h2 : ‖y (p ^ k)‖ * ‖((p ^ k).factorial : ℚ_[p])‖ = 1 := by
        rw [← norm_mul, hfac, norm_one]
      have hpw : (0 : ℝ) < (p : ℝ) ^ wsum p k := by positivity
      have h3 : 1 ≤ ‖y (p ^ k)‖ * ((p : ℝ)⁻¹) ^ wsum p k := by
        calc (1 : ℝ) = ‖y (p ^ k)‖ * ‖((p ^ k).factorial : ℚ_[p])‖ := h2.symm
          _ ≤ ‖y (p ^ k)‖ * ((p : ℝ)⁻¹) ^ wsum p k :=
              mul_le_mul_of_nonneg_left hfn (norm_nonneg _)
      have hpne : (p : ℝ) ≠ 0 := by positivity
      calc (p : ℝ) ^ wsum p k = 1 * (p : ℝ) ^ wsum p k := (one_mul _).symm
        _ ≤ (‖y (p ^ k)‖ * ((p : ℝ)⁻¹) ^ wsum p k) * (p : ℝ) ^ wsum p k :=
            mul_le_mul_of_nonneg_right h3 hpw.le
        _ = ‖y (p ^ k)‖ := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hpne, one_pow, mul_one]
    -- the radius rho = 1 - 1/(2p) lies strictly between p^(-1/(p-1)) and 1
    have hq0 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hs : 1 / (2 * ((q : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hs' : 0 < 1 / (2 * ((q : ℝ) + 1)) := by positivity
    set ρ : ℝ := 1 - 1 / (2 * ((q : ℝ) + 1)) with hρdef
    have hρ0 : 0 < ρ := by rw [hρdef]; linarith
    have hρ1 : ρ < 1 := by rw [hρdef]; linarith
    have hpq : (p : ℝ) = (q : ℝ) + 1 := by rw [hq]; push_cast; ring
    have hlam : 1 < (p : ℝ) * ρ ^ q := by
      have hbern := one_add_mul_le_pow (a := -(1 / (2 * ((q : ℝ) + 1)))) (by linarith) q
      have e : (1 + -(1 / (2 * ((q : ℝ) + 1)))) = ρ := by rw [hρdef]; ring
      rw [e] at hbern
      have e2 : ((q : ℝ) + 1) * (1 + (q : ℝ) * -(1 / (2 * ((q : ℝ) + 1)))) = 1 + q / 2 := by
        field_simp
        ring
      calc (1 : ℝ) < 1 + q / 2 := by linarith
        _ = ((q : ℝ) + 1) * (1 + (q : ℝ) * -(1 / (2 * ((q : ℝ) + 1)))) := e2.symm
        _ ≤ ((q : ℝ) + 1) * ρ ^ q := mul_le_mul_of_nonneg_left hbern hq0.le
        _ = (p : ℝ) * ρ ^ q := by rw [hpq]
    obtain ⟨B, hB⟩ := hconv ρ hρ0 hρ1
    have hB' : ∀ n, ‖y n‖ * ρ ^ n ≤ B := fun n => hB ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / ρ) hlam
    have hfin : ρ * ((p : ℝ) * ρ ^ q) ^ k ≤ B := by
      calc ρ * ((p : ℝ) * ρ ^ q) ^ k ≤ ρ * ((p : ℝ) * ρ ^ q) ^ (wsum p k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam.le (hwk k)) hρ0.le
        _ = (p : ℝ) ^ wsum p k * ρ ^ (p ^ k) := by
            rw [← hw k, pow_succ, pow_mul, mul_pow]
            ring
        _ ≤ ‖y (p ^ k)‖ * ρ ^ (p ^ k) :=
            mul_le_mul_of_nonneg_right (hnorm k) (pow_nonneg hρ0.le _)
        _ ≤ B := hB' _
    have : ((p : ℝ) * ρ ^ q) ^ k ≤ B / ρ := by
      rw [le_div_iff₀ hρ0]
      linarith
    linarith

end OMA.P489345

theorem OMA.solution : type_of% @OMA.S_mo_489345.main := by
  refine ⟨?_, ?_⟩
  · intro p _ a φ y ha hφc h0 hφ hy0 hy
    exact OMA.P489345.part1 p a φ y ha hφc h0 hφ hy0 hy
  · intro p _
    exact OMA.P489345.part2 p
