import OMAReductions.R_RiemannHypothesis_robin_criterion_R1
import Mathlib

-- Credit: @GusEllerm

/-!
# Converse of Robin's Criterion (Zero-PNT Direct Proof via Landau's Theorem)

We prove that if `σ₁(n) < e^γ n log log n` for every `n > 5040`, then the Riemann Hypothesis holds.

1. For every `x ≥ 13`, we build an explicit integer `M(x) = ∏_{p ≤ x} p^{a(x,p)} > 5040` with
   `log M(x) ≤ ψ(x) + 2 √x log x` and `log (σ₁(M(x)) / M(x)) ≥ S(x) - 6 / √x`, where
   `S(x) = ∑_{1 ≤ n ≤ x} Λ(n) / (n log n)`.
2. Applying Robin's inequality to `M(x)` and `log(1 + u) ≤ u` twice yields a nonnegative function
   `g(x) = 8 / √x - (S(x) - log log x - γ - (ψ(x) - x) / (x log x)) ≥ 0` on `(13, ∞)`.
3. Its Mellin transform `G(s) = ∫_{13}^∞ g(x) x^{-s} dx` extends analytically along the real ray
   `(1/2, ∞)` using `(s - 1) ζ(s) > 0` on `(0, ∞)`.
4. By Landau's theorem for nonnegative Mellin transforms (`g ≥ 0`), `G` is holomorphic on `{Re s > 1/2}`.
5. Differentiating `G` twice eliminates the logarithm, yielding an identity of holomorphic functions on
   `{Re s > 1/2}` whose order of vanishing at any zero `ρ` of `riemannZeta₁` in `{Re s > 1/2}` gives
   `0 = ρ (ρ - 1) m c² ≠ 0`, a contradiction.
-/

namespace OMA.RobinConverse

open Real MeasureTheory Filter Topology ArithmeticFunction Finset
open scoped BigOperators ArithmeticFunction.sigma

/- ### Section 1: Elementary arithmetic definitions and `g(x) ≥ 0` -/

private noncomputable def Sfun (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n)

private noncomputable def psifun (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n

private noncomputable def expPow (x : ℝ) (p : ℕ) : ℕ :=
  if p ≤ ⌊Real.sqrt x⌋₊ then Nat.log p (⌊x⌋₊ ^ 2) + 1 else 1

private noncomputable def Mnat (x : ℝ) : ℕ :=
  ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, p ^ expPow x p

private lemma expPow_pos (x : ℝ) (p : ℕ) : 1 ≤ expPow x p := by
  unfold expPow
  split_ifs <;> omega

private lemma Mnat_pos (x : ℝ) : 0 < Mnat x := by
  unfold Mnat
  refine Finset.prod_pos fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  exact pow_pos hpr.pos _

private lemma Mnat_gt_5040 {x : ℝ} (hx : 13 ≤ x) : 5040 < Mnat x := by
  have hfl : 13 ≤ ⌊x⌋₊ := Nat.le_floor hx
  let P : Finset ℕ := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  let Q : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hsub : Q ⊆ P := by
    intro p hp
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨⟨by omega, by omega⟩, by norm_num⟩
  have hprod_le : ∏ p ∈ Q, p ≤ ∏ p ∈ Q, p ^ expPow x p := by
    refine Finset.prod_le_prod' fun p _ => ?_
    have h1 : 1 ≤ expPow x p := expPow_pos x p
    exact le_self_pow₀ (by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at *
      omega) (by omega)
  have hsub_le : ∏ p ∈ Q, p ^ expPow x p ≤ Mnat x := by
    unfold Mnat
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
      Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos
  have hQval : ∏ p ∈ Q, p = 30030 := by decide
  omega

private lemma log_one_sub_ge_neg_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -2 * t ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have h1 : Real.log (1 - t)⁻¹ ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [hpos.ne']
    ring
  have h3 : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma sum_inv_sq_tail (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  have hstep : ∀ k ∈ Icc (a + 1) b,
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    have hk0 : (0 : ℝ) < k := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp [hk0.ne', hk1.ne']
      ring
    rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ Icc (a + 1) b, (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Icc (a + 1) b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := Finset.sum_le_sum hstep
    _ ≤ 1 / (a : ℝ) := by
      by_cases hab : a + 1 ≤ b
      · have htele : ∀ m : ℕ, a ≤ m →
            ∑ k ∈ Icc (a + 1) m, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
              1 / (a : ℝ) - 1 / (m : ℝ) := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hma : a ≤ m
            · rw [Finset.sum_Icc_succ_top (by omega), ih hma]
              push_cast
              ring
            · have heq : m + 1 = a := by omega
              rw [heq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        rw [htele b (by omega)]
        have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
        linarith
      · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
        positivity

private lemma sigma_div_Mnat_eq (x : ℝ) :
    ((σ 1 (Mnat x) : ℕ) : ℝ) / (Mnat x : ℝ) =
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (1 - (p : ℝ)⁻¹ ^ (expPow x p + 1)) / (1 - (p : ℝ)⁻¹) := by
  let P : Finset ℕ := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  have hcop : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Nat.Coprime (p ^ expPow x p) (q ^ expPow x q) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq).pow _ _
  have hsig : σ 1 (∏ p ∈ P, p ^ expPow x p) = ∏ p ∈ P, σ 1 (p ^ expPow x p) :=
    isMultiplicative_sigma.map_prod (fun p => p ^ expPow x p) P
      (fun p hp q hq hpq => hcop p hp q hq hpq)
  change ((σ 1 (∏ p ∈ P, p ^ expPow x p) : ℕ) : ℝ) / ((∏ p ∈ P, p ^ expPow x p : ℕ) : ℝ) = _
  rw [hsig, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  rw [sigma_one_apply_prime_pow hpr]
  push_cast
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have h1p : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hgeom : (∑ k ∈ Finset.range (expPow x p + 1), (p : ℝ) ^ k) / (p : ℝ) ^ expPow x p =
      ∑ k ∈ Finset.range (expPow x p + 1), ((p : ℝ)⁻¹) ^ k := by
    rw [Finset.sum_div]
    have hrev := Finset.sum_range_reflect (fun k => ((p : ℝ)⁻¹) ^ k) (expPow x p + 1)
    rw [← hrev]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ expPow x p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, inv_pow, ← one_div]
    rw [div_eq_div_iff (pow_ne_zero _ hp0) (pow_ne_zero _ hp0), one_mul, ← pow_add,
      Nat.add_sub_of_le hk']
  rw [hgeom, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hp1))]
  have hden : (p : ℝ)⁻¹ - 1 ≠ 0 := by
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  rw [div_eq_div_iff hden h1p]
  ring

private lemma neg_log_one_sub_inv_ge (p N : ℕ) (hp : p.Prime) :
    ∑ k ∈ Icc 1 (Nat.log p N), (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) ≤ -Real.log (1 - (p : ℝ)⁻¹) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have habs : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ hp1
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hneg : HasSum (fun n : ℕ => ((p : ℝ)⁻¹) ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - (p : ℝ)⁻¹)) := by
    simpa [div_eq_mul_inv] using hsum
  rw [← hneg.tsum_eq]
  have hnonneg : ∀ n : ℕ, 0 ≤ ((p : ℝ)⁻¹) ^ (n + 1) / (n + 1 : ℝ) := fun n => by positivity
  have hfin : ∑ n ∈ Finset.range (Nat.log p N), ((p : ℝ)⁻¹) ^ (n + 1) / (n + 1 : ℝ) ≤
      ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) / (n + 1 : ℝ) :=
    hneg.summable.sum_le_tsum (Finset.range (Nat.log p N)) (fun n _ => hnonneg n)
  refine le_trans ?_ hfin
  have hbij : ∑ k ∈ Icc 1 (Nat.log p N), (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) =
      ∑ n ∈ Finset.range (Nat.log p N), ((p : ℝ)⁻¹) ^ (n + 1) / (n + 1 : ℝ) := by
    refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      dsimp only at hab
      omega
    · intro n hn
      refine ⟨n + 1, ?_, by dsimp only; omega⟩
      have hn' := Finset.mem_range.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub : k - 1 + 1 = k := by omega
      have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsub
      rw [hsub, hkcast, inv_pow]
      ring
  rw [hbij]

private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : (p ^ k).minFac = p := by
  have h1 : p ^ k ≠ 1 := (one_lt_pow₀ hp.one_lt (by omega)).ne'
  have hmpr : (p ^ k).minFac.Prime := Nat.minFac_prime h1
  have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  exact (Nat.prime_dvd_prime_iff_eq hmpr hp).mp (hmpr.dvd_of_dvd_pow hdvd)

private lemma Sfun_le_sum_neg_log (x : ℝ) :
    Sfun x ≤ ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹) := by
  unfold Sfun
  let P := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  let PP := (Icc 1 ⌊x⌋₊).filter IsPrimePow
  have hsupp : ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) =
      ∑ n ∈ PP, Λ n / ((n : ℝ) * Real.log n) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn1 hn => ?_
    have hnot : ¬ IsPrimePow n := fun hpp => hn (Finset.mem_filter.mpr ⟨hn1, hpp⟩)
    rw [vonMangoldt_eq_zero_iff.mpr hnot, zero_div]
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n)
      = ∑ n ∈ PP, Λ n / ((n : ℝ) * Real.log n) := hsupp
    _ = ∑ p ∈ P, ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), (1 : ℝ) / ((k : ℝ) * (p : ℝ) ^ k) := by
        symm
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun pk => pk.1 ^ pk.2)
          (fun n => ⟨n.minFac, padicValNat n.minFac n⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro pk hpk
          simp only [Finset.mem_sigma, P, PP, Finset.mem_filter, Finset.mem_Icc] at hpk ⊢
          rcases hpk with ⟨⟨⟨_, hpN⟩, hpr⟩, ⟨hk1, hklog⟩⟩
          have hN0 : 0 < ⌊x⌋₊ := lt_of_lt_of_le hpr.pos hpN
          refine ⟨⟨Nat.one_le_pow _ _ hpr.pos,
            (Nat.le_log_iff_pow_le hpr.one_lt hN0.ne').mp hklog⟩,
            hpr.isPrimePow.pow (by omega)⟩
        · intro n hn
          simp only [PP, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          rcases hn with ⟨⟨hn1, hnN⟩, hpp⟩
          rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hpr, hk0, rfl⟩
          have hm : (p ^ k).minFac = p := minFac_prime_pow hpr (by omega)
          have hpad : padicValNat p (p ^ k) = k := by
            let : Fact p.Prime := ⟨hpr⟩
            exact padicValNat.prime_pow k
          rw [hm, hpad]
          have hp_le : p ≤ p ^ k := le_self_pow₀ hpr.one_lt.le (by omega)
          have hN0 : 0 < ⌊x⌋₊ := lt_of_lt_of_le (Nat.one_le_pow _ _ hpr.pos) hnN
          exact ⟨⟨⟨hpr.pos, le_trans hp_le hnN⟩, hpr⟩,
            ⟨hk0, (Nat.le_log_iff_pow_le hpr.one_lt hN0.ne').mpr hnN⟩⟩
        · intro pk hpk
          simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc] at hpk
          rcases hpk with ⟨⟨_, hpr⟩, ⟨hk1, _⟩⟩
          have hm : (pk.1 ^ pk.2).minFac = pk.1 := minFac_prime_pow hpr (by omega)
          have hpad : padicValNat pk.1 (pk.1 ^ pk.2) = pk.2 := by
            let : Fact pk.1.Prime := ⟨hpr⟩
            exact padicValNat.prime_pow pk.2
          exact Sigma.ext hm (heq_of_eq (by rw [hm, hpad]))
        · intro n hn
          simp only [PP, Finset.mem_filter] at hn
          rcases (isPrimePow_nat_iff n).mp hn.2 with ⟨p, k, hpr, hk0, rfl⟩
          have hm : (p ^ k).minFac = p := minFac_prime_pow hpr (by omega)
          have hpad : padicValNat p (p ^ k) = k := by
            let : Fact p.Prime := ⟨hpr⟩
            exact padicValNat.prime_pow k
          rw [hm, hpad]
        · intro pk hpk
          simp only [Finset.mem_sigma, P, Finset.mem_filter, Finset.mem_Icc] at hpk
          rcases hpk with ⟨⟨_, hpr⟩, ⟨hk1, _⟩⟩
          rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hpr]
          have hp_log : Real.log (pk.1 : ℝ) ≠ 0 :=
            ne_of_gt (Real.log_pos (by exact_mod_cast hpr.one_lt))
          rw [Nat.cast_pow, Real.log_pow]
          field_simp [hp_log]
    _ ≤ ∑ p ∈ P, -Real.log (1 - (p : ℝ)⁻¹) :=
        Finset.sum_le_sum fun p hp => neg_log_one_sub_inv_ge p ⌊x⌋₊ (Finset.mem_filter.mp hp).2

private lemma log_sigma_div_Mnat_ge {x : ℝ} (hx : 13 ≤ x) :
    Sfun x - 6 / Real.sqrt x ≤ Real.log (((σ 1 (Mnat x) : ℕ) : ℝ) / (Mnat x : ℝ)) := by
  let P := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  rw [sigma_div_Mnat_eq x]
  have hterm_pos : ∀ p ∈ P,
      0 < (1 - (p : ℝ)⁻¹ ^ (expPow x p + 1)) / (1 - (p : ℝ)⁻¹) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpow : (p : ℝ)⁻¹ ^ (expPow x p + 1) < 1 := pow_lt_one₀ (by positivity) hinv (by omega)
    exact div_pos (by linarith) (by linarith)
  rw [Real.log_prod (fun p hp => (hterm_pos p hp).ne')]
  have hsplit : ∑ p ∈ P, Real.log ((1 - (p : ℝ)⁻¹ ^ (expPow x p + 1)) / (1 - (p : ℝ)⁻¹)) =
      (∑ p ∈ P, -Real.log (1 - (p : ℝ)⁻¹)) +
      (∑ p ∈ P, Real.log (1 - (p : ℝ)⁻¹ ^ (expPow x p + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpow : (p : ℝ)⁻¹ ^ (expPow x p + 1) < 1 := pow_lt_one₀ (by positivity) hinv (by omega)
    rw [Real.log_div (by linarith) (by linarith)]
    ring
  rw [hsplit]
  have hS : Sfun x ≤ ∑ p ∈ P, -Real.log (1 - (p : ℝ)⁻¹) := Sfun_le_sum_neg_log x
  -- Lower bound the error sum
  have herr : -(6 / Real.sqrt x) ≤ ∑ p ∈ P, Real.log (1 - (p : ℝ)⁻¹ ^ (expPow x p + 1)) := by
    have hstep : ∀ p ∈ P,
        -2 * ((p : ℝ)⁻¹ ^ (expPow x p + 1)) ≤ Real.log (1 - (p : ℝ)⁻¹ ^ (expPow x p + 1)) := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        linarith
      refine log_one_sub_ge_neg_two_mul (by positivity) ?_
      calc (p : ℝ)⁻¹ ^ (expPow x p + 1)
          ≤ (p : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
        _ ≤ 1 / 2 := by simpa using hinv
    refine le_trans ?_ (Finset.sum_le_sum hstep)
    rw [← Finset.mul_sum]
    suffices hsum : ∑ p ∈ P, (p : ℝ)⁻¹ ^ (expPow x p + 1) ≤ 3 / Real.sqrt x by
      have hmul : -(6 / Real.sqrt x) = -2 * (3 / Real.sqrt x) := by ring
      linarith
    let P1 := P.filter (fun p => p ≤ ⌊Real.sqrt x⌋₊)
    let P2 := P.filter (fun p => ¬ p ≤ ⌊Real.sqrt x⌋₊)
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ ⌊Real.sqrt x⌋₊)]
    have hsqx : 3 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hflsq : 3 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor hsqx
    have hflsq_ge : Real.sqrt x / 2 ≤ (⌊Real.sqrt x⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor (Real.sqrt x)
      linarith
    have hflx_ge : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor x
      linarith
    have h1 : ∑ p ∈ P1, (p : ℝ)⁻¹ ^ (expPow x p + 1) ≤ 1 / Real.sqrt x := by
      have hbound : ∀ p ∈ P1, (p : ℝ)⁻¹ ^ (expPow x p + 1) ≤ 4 / x ^ 2 := by
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hpr : p.Prime := (Finset.mem_filter.mp hmem.1).2
        have hle : p ≤ ⌊Real.sqrt x⌋₊ := hmem.2
        have hexp : expPow x p = Nat.log p (⌊x⌋₊ ^ 2) + 1 := by
          unfold expPow; simp [hle]
        have hgt : ⌊x⌋₊ ^ 2 < p ^ (Nat.log p (⌊x⌋₊ ^ 2) + 1) :=
          Nat.lt_pow_succ_log_self hpr.one_lt _
        have hgt_r : (x / 2) ^ 2 ≤ (p : ℝ) ^ (expPow x p + 1) := by
          have h1' : (⌊x⌋₊ : ℝ) ^ 2 ≤ (p : ℝ) ^ expPow x p := by
            rw [hexp]
            exact_mod_cast hgt.le
          have h2' : (p : ℝ) ^ expPow x p ≤ (p : ℝ) ^ (expPow x p + 1) := by
            rw [pow_succ]
            have : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ p by positivity) (expPow x p)]
          nlinarith
        rw [inv_pow]
        calc ((p : ℝ) ^ (expPow x p + 1))⁻¹
            ≤ ((x / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hgt_r
          _ = 4 / x ^ 2 := by field_simp; ring
      calc ∑ p ∈ P1, (p : ℝ)⁻¹ ^ (expPow x p + 1)
          ≤ ∑ _p ∈ P1, (4 / x ^ 2) := Finset.sum_le_sum hbound
        _ = (P1.card : ℝ) * (4 / x ^ 2) := by simp
        _ ≤ Real.sqrt x * (4 / x ^ 2) := by
            have hsub : P1 ⊆ Icc 1 ⌊Real.sqrt x⌋₊ := by
              intro p hp
              have hmem := Finset.mem_filter.mp hp
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).1, hmem.2⟩
            have hcard : P1.card ≤ ⌊Real.sqrt x⌋₊ := by
              simpa using Finset.card_le_card hsub
            have hcard_r : (P1.card : ℝ) ≤ Real.sqrt x :=
              le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))
            gcongr
        _ ≤ 1 / Real.sqrt x := by
            have hsqpos : 0 < Real.sqrt x := by positivity
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hsqpos]
            have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
            nlinarith
    have h2 : ∑ p ∈ P2, (p : ℝ)⁻¹ ^ (expPow x p + 1) ≤ 2 / Real.sqrt x := by
      have heq : ∑ p ∈ P2, (p : ℝ)⁻¹ ^ (expPow x p + 1) = ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hnot : ¬ p ≤ ⌊Real.sqrt x⌋₊ := (Finset.mem_filter.mp hp).2
        have hexp : expPow x p = 1 := by unfold expPow; simp [hnot]
        rw [hexp, inv_pow, one_div]
      rw [heq]
      have hsub : P2 ⊆ Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊ := by
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1
        exact Finset.mem_Icc.mpr ⟨by omega, hIcc.2⟩
      calc ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ k ∈ Icc (⌊Real.sqrt x⌋₊ + 1) ⌊x⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 / (⌊Real.sqrt x⌋₊ : ℝ) := sum_inv_sq_tail ⌊Real.sqrt x⌋₊ ⌊x⌋₊ (by omega)
        _ ≤ 2 / Real.sqrt x := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hsum3 : 1 / Real.sqrt x + 2 / Real.sqrt x = 3 / Real.sqrt x := by ring
    change ∑ p ∈ P1, (p : ℝ)⁻¹ ^ (expPow x p + 1) + ∑ p ∈ P2, (p : ℝ)⁻¹ ^ (expPow x p + 1) ≤ _
    linarith
  linarith

private lemma log_Mnat_le {x : ℝ} (hx : 13 ≤ x) :
    Real.log (Mnat x : ℝ) ≤ psifun x + 2 * Real.sqrt x * Real.log x := by
  let P := (Icc 1 ⌊x⌋₊).filter Nat.Prime
  unfold Mnat
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    have hpr := (Finset.mem_filter.mp hp).2
    exact_mod_cast (pow_pos hpr.pos _).ne')]
  have hpow_log : ∑ p ∈ P, Real.log ((p ^ expPow x p : ℕ) : ℝ) =
      (∑ p ∈ P, Real.log (p : ℝ)) +
      (∑ p ∈ P, ((expPow x p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
    have h1 : 1 ≤ expPow x p := expPow_pos x p
    have hcast : (expPow x p : ℝ) = 1 + ((expPow x p - 1 : ℕ) : ℝ) := by
      have : expPow x p = 1 + (expPow x p - 1) := by omega
      exact_mod_cast this
    rw [hcast]
    ring
  rw [hpow_log]
  have h1 : ∑ p ∈ P, Real.log (p : ℝ) ≤ psifun x := by
    unfold psifun
    have hEq : ∑ p ∈ P, Real.log (p : ℝ) = ∑ p ∈ P, Λ p :=
      Finset.sum_congr rfl fun p hp => (vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
    rw [hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      vonMangoldt_nonneg
  have h2 : ∑ p ∈ P, ((expPow x p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      2 * Real.sqrt x * Real.log x := by
    let P1 := P.filter (fun p => p ≤ ⌊Real.sqrt x⌋₊)
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ ⌊Real.sqrt x⌋₊)]
    have hzero : ∑ p ∈ P.filter (fun p => ¬ p ≤ ⌊Real.sqrt x⌋₊),
        ((expPow x p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : ¬ p ≤ ⌊Real.sqrt x⌋₊ := (Finset.mem_filter.mp hp).2
      have : expPow x p = 1 := by unfold expPow; simp [hnot]
      simp [this]
    rw [hzero, add_zero]
    have hbound : ∀ p ∈ P1, ((expPow x p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 2 * Real.log x := by
      intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hpr : p.Prime := (Finset.mem_filter.mp hmem.1).2
      have hle : p ≤ ⌊Real.sqrt x⌋₊ := hmem.2
      have hexp : expPow x p - 1 = Nat.log p (⌊x⌋₊ ^ 2) := by
        unfold expPow; simp [hle]
      rw [hexp]
      have hpow_le : (p : ℝ) ^ Nat.log p (⌊x⌋₊ ^ 2) ≤ x ^ 2 := by
        have hnat : p ^ Nat.log p (⌊x⌋₊ ^ 2) ≤ ⌊x⌋₊ ^ 2 :=
          Nat.pow_log_le_self p (by
            have : 13 ≤ ⌊x⌋₊ := Nat.le_floor hx
            positivity)
        have h1' : ((p ^ Nat.log p (⌊x⌋₊ ^ 2) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) ^ 2 := by exact_mod_cast hnat
        have h2' : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
        push_cast at h1'
        nlinarith
      have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hpr.pos) _) hpow_le
      rw [Real.log_pow, Real.log_pow] at hlog
      simpa using hlog
    calc ∑ p ∈ P1, ((expPow x p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ P1, (2 * Real.log x) := Finset.sum_le_sum hbound
      _ = (P1.card : ℝ) * (2 * Real.log x) := by simp
      _ ≤ Real.sqrt x * (2 * Real.log x) := by
          have hsub : P1 ⊆ Icc 1 ⌊Real.sqrt x⌋₊ := by
            intro p hp
            have hmem := Finset.mem_filter.mp hp
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmem.1).1).1, hmem.2⟩
          have hcard : (P1.card : ℝ) ≤ Real.sqrt x :=
            le_trans (by exact_mod_cast (by simpa using Finset.card_le_card hsub : P1.card ≤ ⌊Real.sqrt x⌋₊))
              (Nat.floor_le (by positivity))
          have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
          nlinarith
      _ = 2 * Real.sqrt x * Real.log x := by ring
  linarith

private noncomputable def gfun (x : ℝ) : ℝ :=
  8 / Real.sqrt x -
    (Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant -
      (psifun x - x) / (x * Real.log x))

private lemma gfun_nonneg
    (hRobin : ∀ n > 5040, (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n))
    {x : ℝ} (hx : 13 ≤ x) : 0 ≤ gfun x := by
  have hMgt : 5040 < Mnat x := Mnat_gt_5040 hx
  have hMpos : (0 : ℝ) < Mnat x := by exact_mod_cast Mnat_pos x
  have hlogM_gt : (1 : ℝ) < Real.log (Mnat x : ℝ) := by
    have hM3 : Real.exp 1 < (Mnat x : ℝ) := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h5 : (5040 : ℝ) < Mnat x := by exact_mod_cast hMgt
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) hM3
    simpa using this
  have hloglogM_pos : 0 < Real.log (Real.log (Mnat x : ℝ)) := Real.log_pos hlogM_gt
  have hrob := hRobin (Mnat x) hMgt
  have hsig_div : ((σ 1 (Mnat x) : ℕ) : ℝ) / (Mnat x : ℝ) <
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (Mnat x : ℝ)) := by
    rw [div_lt_iff₀ hMpos]
    linarith
  have hsig_pos : 0 < ((σ 1 (Mnat x) : ℕ) : ℝ) / (Mnat x : ℝ) := by
    have h1 : 1 ≤ σ 1 (Mnat x) := by
      have : Mnat x ∣ Mnat x := dvd_rfl
      have hmem : Mnat x ∈ (Mnat x).divisors := Nat.mem_divisors.mpr ⟨this, (Mnat_pos x).ne'⟩
      have hle : Mnat x ≤ σ 1 (Mnat x) := by
        rw [sigma_apply]
        have h1' := Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) hmem
        simpa using h1'
      omega
    positivity
  have hlog_rob : Real.log (((σ 1 (Mnat x) : ℕ) : ℝ) / (Mnat x : ℝ)) <
      Real.eulerMascheroniConstant + Real.log (Real.log (Real.log (Mnat x : ℝ))) := by
    have h1 := Real.log_lt_log hsig_pos hsig_div
    rw [Real.log_mul (Real.exp_pos _).ne' hloglogM_pos.ne', Real.log_exp] at h1
    exact h1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogM_le := log_Mnat_le hx
  have h1 : Real.log (Real.log (Mnat x : ℝ)) ≤
      Real.log x + (psifun x - x) / x + 2 * Real.log x / Real.sqrt x := by
    have hA : Real.log (Real.log (Mnat x : ℝ)) = Real.log x + Real.log (Real.log (Mnat x : ℝ) / x) := by
      rw [Real.log_div (by linarith) (by linarith)]
      ring
    have hB : Real.log (Real.log (Mnat x : ℝ) / x) ≤ Real.log (Mnat x : ℝ) / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    have hC : Real.log (Mnat x : ℝ) / x - 1 ≤ (psifun x - x) / x + 2 * Real.log x / Real.sqrt x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
      have hdiv : Real.log (Mnat x : ℝ) / x ≤ (psifun x + 2 * Real.sqrt x * Real.log x) / x :=
        div_le_div_of_nonneg_right hlogM_le (by linarith)
      have heq : (psifun x + 2 * Real.sqrt x * Real.log x) / x - 1 =
          (psifun x - x) / x + 2 * Real.log x / Real.sqrt x := by
        have hx0 : x ≠ 0 := by linarith
        have hsq0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        field_simp [hx0, hsq0]
        nlinarith [hsq]
      linarith
    linarith
  have h2 : Real.log (Real.log (Real.log (Mnat x : ℝ))) ≤
      Real.log (Real.log x) + (psifun x - x) / (x * Real.log x) + 2 / Real.sqrt x := by
    have hA : Real.log (Real.log (Real.log (Mnat x : ℝ))) =
        Real.log (Real.log x) + Real.log (Real.log (Real.log (Mnat x : ℝ)) / Real.log x) := by
      rw [Real.log_div hloglogM_pos.ne' hlogx_pos.ne']
      ring
    have hB : Real.log (Real.log (Real.log (Mnat x : ℝ)) / Real.log x) ≤
        Real.log (Real.log (Mnat x : ℝ)) / Real.log x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hloglogM_pos hlogx_pos)
    have hC : Real.log (Real.log (Mnat x : ℝ)) / Real.log x - 1 ≤
        (psifun x - x) / (x * Real.log x) + 2 / Real.sqrt x := by
      have hdiv := div_le_div_of_nonneg_right h1 hlogx_pos.le
      have heq : (Real.log x + (psifun x - x) / x + 2 * Real.log x / Real.sqrt x) / Real.log x - 1 =
          (psifun x - x) / (x * Real.log x) + 2 / Real.sqrt x := by
        have hx0 : x ≠ 0 := by linarith
        have hsq0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        field_simp [hx0, hlogx_pos.ne', hsq0]
        ring
      linarith
    linarith
  have hlow := log_sigma_div_Mnat_ge hx
  have hsum8 : 6 / Real.sqrt x + 2 / Real.sqrt x = 8 / Real.sqrt x := by ring
  unfold gfun
  linarith

/- ### Section 2: Positivity of `riemannZeta₁` on `(0, ∞)` and the Euler–Mascheroni integral -/

private lemma riemannZeta_ofReal_im (t : ℝ) : (riemannZeta (t : ℂ)).im = 0 := by
  have hconj := riemannZeta_conj (t : ℂ)
  rw [Complex.conj_ofReal] at hconj
  exact Complex.conj_eq_iff_im.mp hconj.symm

private lemma riemannZeta₁_ofReal_im (t : ℝ) : (riemannZeta₁ (t : ℂ)).im = 0 := by
  by_cases ht : t = 1
  · subst ht; simp
  · have hne : (t : ℂ) ≠ 1 := by exact_mod_cast ht
    have hmul := riemannZeta_eq_inv_sub_mul hne
    have hsub : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne
    have heq : riemannZeta₁ (t : ℂ) = ((t : ℂ) - 1) * riemannZeta (t : ℂ) := by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
    rw [heq, Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
      Complex.sub_im, Complex.ofReal_im, Complex.one_im, riemannZeta_ofReal_im]
    ring

private lemma etaTerm_norm_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖((2 * n + 1 : ℕ) : ℂ) ^ (-s) - ((2 * n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((2 * n + 1 : ℝ) ^ (-(s.re + 1))) := by
  let a : ℝ := (2 * n + 1 : ℕ)
  let b : ℝ := (2 * n + 2 : ℕ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact_mod_cast (show 2 * n + 1 ≤ 2 * n + 2 by omega)
  have hba : b - a = 1 := by
    dsimp only [a, b]
    push_cast
    ring
  let φ : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt φ ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le ha ht.1
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have h2 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) (Or.inl (by simpa using ht0))
    simpa [φ] using h2.comp_ofReal
  have hbound : ∀ t ∈ Set.Icc a b, ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le ha ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos ha ht.1 (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun t ht => hbound t ht)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hnorm_ba : ‖b - a‖ = 1 := by rw [hba, Real.norm_of_nonneg zero_le_one]
  rw [hnorm_ba, mul_one, norm_sub_rev] at hmvt
  simpa [φ, a, b] using hmvt

private lemma etaTerm_summable {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => ((2 * n + 1 : ℝ) ^ (-(u + 1)))) := by
  have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ (-(u + 1)))) := by
    have := Real.summable_nat_rpow_inv.mpr (show 1 < u + 1 by linarith)
    refine this.congr fun k => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg k)]
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by
    dsimp only at h; omega
  have h2 := h1.comp_injective hinj
  refine h2.congr fun n => ?_
  dsimp only [Function.comp_apply]
  push_cast
  rfl

private lemma riemannZeta_eta_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s =
      ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ) ^ (-s) - ((2 * n + 2 : ℕ) : ℂ) ^ (-s)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconn : IsPreconnected U :=
    (convex_halfSpace_re_gt 0).isPreconnected
  let LHS : ℂ → ℂ := fun z =>
    if z = 1 then Complex.log 2 else (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z
  let RHS : ℂ → ℂ := fun z =>
    ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ) ^ (-z) - ((2 * n + 2 : ℕ) : ℂ) ^ (-z))
  have hRHS_diff : DifferentiableOn ℂ RHS U := by
    intro z hz
    have hzre : 0 < z.re := hz
    set r : ℝ := z.re / 2 with hr_def
    have hrpos : 0 < r := by positivity
    have hdiff_on_ball : DifferentiableOn ℂ RHS (Metric.ball z r) := by
      have hbound_fn : ∀ n : ℕ, ∀ w ∈ Metric.ball z r,
          ‖((2 * n + 1 : ℕ) : ℂ) ^ (-w) - ((2 * n + 2 : ℕ) : ℂ) ^ (-w)‖ ≤
            (‖z‖ + r) * ((2 * n + 1 : ℝ) ^ (-(r + 1))) := by
        intro n w hw
        have hlt : ‖w - z‖ < r := mem_ball_iff_norm.mp hw
        have hwre : r < w.re := by
          have hre : |w.re - z.re| ≤ ‖w - z‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
          linarith [(abs_le.mp hre).1]
        have hwnorm : ‖w‖ ≤ ‖z‖ + r := by
          have := norm_sub_norm_le w z
          linarith
        calc ‖((2 * n + 1 : ℕ) : ℂ) ^ (-w) - ((2 * n + 2 : ℕ) : ℂ) ^ (-w)‖
            ≤ ‖w‖ * ((2 * n + 1 : ℝ) ^ (-(w.re + 1))) := etaTerm_norm_le (lt_trans hrpos hwre) n
          _ ≤ (‖z‖ + r) * ((2 * n + 1 : ℝ) ^ (-(r + 1))) := by
              refine mul_le_mul hwnorm ?_ (by positivity) (by positivity)
              have hbase : (1 : ℝ) ≤ (2 * n + 1 : ℝ) := by
                have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                linarith
              exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
      have hsumm : Summable (fun n : ℕ => (‖z‖ + r) * ((2 * n + 1 : ℝ) ^ (-(r + 1)))) :=
        (etaTerm_summable hrpos).mul_left _
      have htend : TendstoUniformlyOn
          (fun N w => ∑ n ∈ Finset.range N,
            (((2 * n + 1 : ℕ) : ℂ) ^ (-w) - ((2 * n + 2 : ℕ) : ℂ) ^ (-w)))
          RHS atTop (Metric.ball z r) :=
        tendstoUniformlyOn_tsum_nat hsumm hbound_fn
      have hpart : ∀ N : ℕ, DifferentiableOn ℂ
          (fun w => ∑ n ∈ Finset.range N,
            (((2 * n + 1 : ℕ) : ℂ) ^ (-w) - ((2 * n + 2 : ℕ) : ℂ) ^ (-w)))
          (Metric.ball z r) := by
        intro N
        refine DifferentiableOn.fun_sum fun n _ => DifferentiableOn.sub ?_ ?_
        · exact (Differentiable.const_cpow (by fun_prop) (Or.inl (by norm_cast))).differentiableOn
        · exact (Differentiable.const_cpow (by fun_prop) (Or.inl (by norm_cast))).differentiableOn
      exact htend.tendstoLocallyUniformlyOn.differentiableOn
        (Filter.Eventually.of_forall hpart) Metric.isOpen_ball
    exact (hdiff_on_ball z (Metric.mem_ball_self hrpos)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrpos)) |>.differentiableWithinAt
  have hLHS_diff : DifferentiableOn ℂ LHS U := by
    let q : ℂ → ℂ := fun w => if w = 1 then Complex.log 2 else (1 - (2 : ℂ) ^ (1 - w)) / (w - 1)
    have hcomp : ∀ w ∈ U, LHS w = q w * riemannZeta₁ w := by
      intro w _
      by_cases hw : w = 1
      · subst hw; simp [LHS, q]
      · simp only [LHS, q, if_neg hw]
        rw [riemannZeta_eq_inv_sub_mul hw]
        ring
    refine (DifferentiableOn.mul ?_ differentiable_riemannZeta₁.differentiableOn).congr hcomp
    have hq_diff : Differentiable ℂ q := by
      rw [← differentiableOn_univ, ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ))]
      constructor
      · have hnum : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - w)) (Set.univ \ {1}) :=
          ((differentiable_const (1 : ℂ)).sub
            (Differentiable.const_cpow (by fun_prop) (Or.inl (by norm_num)))).differentiableOn
        have hden : DifferentiableOn ℂ (fun w : ℂ => w - (1 : ℂ)) (Set.univ \ {1}) := by fun_prop
        refine (hnum.div hden (fun w hw => sub_ne_zero.mpr hw.2)).congr fun w hw => ?_
        simp only [q, if_neg (Set.mem_singleton_iff.not.mp hw.2), Pi.div_apply]
      · have hd : HasDerivAt (fun w : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - w)) (Complex.log 2) 1 := by
          have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) 1 := by
            simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
          have h2 := h1.const_cpow (c := (2 : ℂ)) (Or.inl (by norm_num))
          have h3 := h2.const_sub (1 : ℂ)
          exact h3.congr_deriv (by rw [sub_self, Complex.cpow_zero]; ring)
        rw [hasDerivAt_iff_tendsto_slope] at hd
        rw [continuousAt_iff_punctured_nhds]
        have hval1 : q 1 = Complex.log 2 := by simp [q]
        rw [hval1]
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw1 : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw
        simp only [slope_def_field, q, if_neg hw1, sub_self, Complex.cpow_zero, sub_zero]
    exact hq_diff.differentiableOn
  -- Prove LHS = RHS for Re z > 1
  have hEq_gt : ∀ z : ℂ, 1 < z.re → LHS z = RHS z := by
    intro z hz
    have hz1 : z ≠ 1 := by intro h; subst h; simp at hz
    simp only [LHS, if_neg hz1, RHS]
    rw [zeta_eq_tsum_one_div_nat_cpow hz]
    have hsum1 : Summable (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ z) :=
      Complex.summable_one_div_nat_cpow.mpr hz
    have hterm_eq : ∀ n : ℕ, (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ z = ((n + 1 : ℕ) : ℂ) ^ (-z) := by
      intro n
      rw [Complex.cpow_neg, one_div]
    have hsum_succ : ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ z = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-z) := by
      rw [hsum1.tsum_eq_zero_add]
      have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ z = 0 := by
        rw [Nat.cast_zero, Complex.zero_cpow (by intro h; subst h; norm_num at hz), div_zero]
      rw [h0, zero_add]
      exact tsum_congr hterm_eq
    have hsum_pos : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-z)) := by
      have := hsum1.comp_injective Nat.succ_injective
      exact this.congr hterm_eq
    have hsum_odd : Summable (fun n : ℕ => ((2 * n + 1 : ℕ) : ℂ) ^ (-z)) :=
      hsum_pos.comp_injective (fun a b h => by omega)
    have hsum_even : Summable (fun n : ℕ => ((2 * n + 2 : ℕ) : ℂ) ^ (-z)) :=
      hsum_pos.comp_injective (fun a b h => by omega)
    have hsplit : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-z) =
        (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-z)) + (∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-z)) := by
      have hEO := tsum_even_add_odd (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-z))
        (hsum_pos.comp_injective (fun a b h => by omega))
        (hsum_pos.comp_injective (fun a b h => by omega))
      rw [← hEO]
    have heven_scale : ∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-z) =
        (2 : ℂ) ^ (-z) * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-z) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have h2 : ((2 * n + 2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
      simp
    have h2pow : (2 : ℂ) ^ (1 - z) = 2 * (2 : ℂ) ^ (-z) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    rw [hsum_succ, hsum_odd.tsum_sub hsum_even, h2pow]
    set S0 := ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-z)
    set S1 := ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℂ) ^ (-z)
    set S2 := ∑' n : ℕ, ((2 * n + 2 : ℕ) : ℂ) ^ (-z)
    have h1 : S0 = S1 + S2 := hsplit
    have h2 : S2 = (2 : ℂ) ^ (-z) * S0 := heven_scale
    calc (1 - 2 * (2 : ℂ) ^ (-z)) * S0 = S0 - 2 * ((2 : ℂ) ^ (-z) * S0) := by ring
      _ = (S1 + S2) - 2 * S2 := by rw [← h2, h1]
      _ = S1 - S2 := by ring
  have hAnLHS : AnalyticOnNhd ℂ LHS U := hLHS_diff.analyticOnNhd hUopen
  have hAnRHS : AnalyticOnNhd ℂ RHS U := hRHS_diff.analyticOnNhd hUopen
  have h2U : (2 : ℂ) ∈ U := by
    show (0 : ℝ) < (2 : ℂ).re
    norm_num
  have hId := hAnLHS.eqOn_of_preconnected_of_eventuallyEq hAnRHS hUconn h2U
    (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
      hEq_gt)
  have hval := hId hs
  simpa [LHS, RHS, if_neg hs1] using hval

private lemma riemannZeta₁_re_pos_of_pos {t : ℝ} (ht : 0 < t) :
    0 < (riemannZeta₁ (t : ℂ)).re := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hne : (t : ℂ) ≠ 1 := by exact_mod_cast ht1.ne
    have heta := riemannZeta_eta_eq (s := (t : ℂ)) (by simpa using ht) hne
    have hre := congrArg Complex.re heta
    have h2t : (1 - (2 : ℂ) ^ (1 - (t : ℂ))) = ((1 - (2 : ℝ) ^ (1 - t) : ℝ) : ℂ) := by
      push_cast
      rw [Complex.ofReal_cpow (by norm_num)]
      simp
    rw [h2t, Complex.re_ofReal_mul] at hre
    have htsum_re : (∑' n : ℕ, (((2 * n + 1 : ℕ) : ℂ) ^ (-(t : ℂ)) -
        ((2 * n + 2 : ℕ) : ℂ) ^ (-(t : ℂ)))).re =
        ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℝ) ^ (-t) - ((2 * n + 2 : ℕ) : ℝ) ^ (-t)) := by
      have hsumm_c : Summable (fun n : ℕ =>
          (((2 * n + 1 : ℕ) : ℂ) ^ (-(t : ℂ)) - ((2 * n + 2 : ℕ) : ℂ) ^ (-(t : ℂ)))) := by
        refine Summable.of_norm_bounded (g := fun n => ‖(t : ℂ)‖ * ((2 * n + 1 : ℝ) ^ (-(t + 1))))
          ((etaTerm_summable ht).mul_left _) (fun n => by
            simpa using etaTerm_norm_le (s := (t : ℂ)) (by simpa using ht) n)
      rw [Complex.re_tsum hsumm_c]
      refine tsum_congr fun n => ?_
      rw [Complex.sub_re, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity),
        ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re, Complex.ofReal_re]
    rw [htsum_re] at hre
    have hterm_pos : ∀ n : ℕ,
        0 < ((2 * n + 1 : ℕ) : ℝ) ^ (-t) - ((2 * n + 2 : ℕ) : ℝ) ^ (-t) := by
      intro n
      have hlt : ((2 * n + 2 : ℕ) : ℝ) ^ (-t) < ((2 * n + 1 : ℕ) : ℝ) ^ (-t) :=
        Real.rpow_lt_rpow_of_neg (by positivity) (by norm_cast; omega) (by linarith)
      linarith
    have hsumm_r : Summable (fun n : ℕ =>
        ((2 * n + 1 : ℕ) : ℝ) ^ (-t) - ((2 * n + 2 : ℕ) : ℝ) ^ (-t)) := by
      have hsumm_c : Summable (fun n : ℕ =>
          (((2 * n + 1 : ℕ) : ℂ) ^ (-(t : ℂ)) - ((2 * n + 2 : ℕ) : ℂ) ^ (-(t : ℂ)))) :=
        Summable.of_norm_bounded (g := fun n => ‖(t : ℂ)‖ * ((2 * n + 1 : ℝ) ^ (-(t + 1))))
          ((etaTerm_summable ht).mul_left _) (fun n => by
            simpa using etaTerm_norm_le (s := (t : ℂ)) (by simpa using ht) n)
      refine (Complex.reCLM.summable hsumm_c).congr fun n => ?_
      change (((2 * n + 1 : ℕ) : ℂ) ^ (-(t : ℂ)) - ((2 * n + 2 : ℕ) : ℂ) ^ (-(t : ℂ))).re = _
      rw [Complex.sub_re, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity),
        ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re, Complex.ofReal_re]
    have hsum_pos : 0 < ∑' n : ℕ,
        (((2 * n + 1 : ℕ) : ℝ) ^ (-t) - ((2 * n + 2 : ℕ) : ℝ) ^ (-t)) :=
      lt_of_lt_of_le (hterm_pos 0) (hsumm_r.le_tsum 0 (fun n _ => (hterm_pos n).le))
    have hfac_neg : 1 - (2 : ℝ) ^ (1 - t) < 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (1 - t) := Real.one_lt_rpow (by norm_num) (by linarith)
      linarith
    have hzeta_neg : (riemannZeta (t : ℂ)).re < 0 := by
      nlinarith
    have hmul : riemannZeta₁ (t : ℂ) = ((t : ℂ) - 1) * riemannZeta (t : ℂ) := by
      rw [riemannZeta_eq_inv_sub_mul hne, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
    have hre1 : (riemannZeta₁ (t : ℂ)).re = (t - 1) * (riemannZeta (t : ℂ)).re := by
      rw [hmul, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
        Complex.sub_im, Complex.ofReal_im, Complex.one_im, riemannZeta_ofReal_im]
      ring
    rw [hre1]
    nlinarith
  · simp
  · have hne : (t : ℂ) ≠ 1 := by exact_mod_cast ht1.ne'
    have hmul : riemannZeta₁ (t : ℂ) = ((t : ℂ) - 1) * riemannZeta (t : ℂ) := by
      rw [riemannZeta_eq_inv_sub_mul hne, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
    have hre1 : (riemannZeta₁ (t : ℂ)).re = (t - 1) * (riemannZeta (t : ℂ)).re := by
      rw [hmul, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
        Complex.sub_im, Complex.ofReal_im, Complex.one_im, riemannZeta_ofReal_im]
      ring
    rw [hre1]
    exact mul_pos (by linarith) (riemannZeta_re_pos_of_one_lt ht1)

private lemma integral_log_mul_exp_neg :
    ∫ u in Set.Ioi (0 : ℝ), Real.log u * Real.exp (-u) = -Real.eulerMascheroniConstant := by
  have hGamma_deriv : HasDerivAt Real.Gamma (-Real.eulerMascheroniConstant) 1 :=
    Real.hasDerivAt_Gamma_one
  let F : ℝ → ℝ → ℝ := fun a u => u ^ (a - 1) * Real.exp (-u)
  let F' : ℝ → ℝ → ℝ := fun a u => Real.log u * u ^ (a - 1) * Real.exp (-u)
  let bound : ℝ → ℝ := fun u => |Real.log u| * (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) * Real.exp (-u)
  have hlog_cont : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono fun u hu => ne_of_gt hu
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-3 / 4 : ℝ) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
      have := Real.GammaIntegral_convergent (s := 1 / 4) (by norm_num)
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
      rw [mul_comm]; norm_num
    have h2 : IntegrableOn (fun u : ℝ => u ^ (1 : ℝ) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
      have := Real.GammaIntegral_convergent (s := 2) (by norm_num)
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
      rw [mul_comm]; norm_num
    refine ((h1.const_mul 8).add (h2.const_mul 4)).mono' ?_ ?_
    · refine ((hlog_cont.abs.mul
        ((continuousOn_id.rpow_const fun _ hu => Or.inl (ne_of_gt hu)).add
          (continuousOn_id.rpow_const fun _ hu => Or.inl (ne_of_gt hu)))).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [bound, Pi.add_apply]
      by_cases hu1 : u ≤ 1
      · have hlog : |Real.log u| ≤ 4 * u ^ (-1 / 4 : ℝ) := by
          rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
          have hinv : Real.log (u ^ (-1 / 4 : ℝ)) ≤ u ^ (-1 / 4 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
          rw [Real.log_rpow hu0] at hinv
          linarith
        have hsum_le : u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ) ≤ 2 * u ^ (-1 / 2 : ℝ) := by
          have : u ^ (1 / 2 : ℝ) ≤ u ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
          linarith
        have hprod : |Real.log u| * (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) ≤
            8 * u ^ (-3 / 4 : ℝ) := by
          calc |Real.log u| * (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ))
              ≤ (4 * u ^ (-1 / 4 : ℝ)) * (2 * u ^ (-1 / 2 : ℝ)) :=
                mul_le_mul hlog hsum_le (by positivity) (by positivity)
            _ = 8 * (u ^ (-1 / 4 : ℝ) * u ^ (-1 / 2 : ℝ)) := by ring
            _ = 8 * u ^ (-3 / 4 : ℝ) := by
                rw [← Real.rpow_add hu0]; norm_num
        have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
        have h2nn : 0 ≤ 4 * (u ^ (1 : ℝ) * Real.exp (-u)) := by positivity
        nlinarith
      · push Not at hu1
        have hlog : |Real.log u| ≤ 2 * u ^ (1 / 2 : ℝ) := by
          rw [abs_of_nonneg (Real.log_nonneg hu1.le)]
          have hinv : Real.log (u ^ (1 / 2 : ℝ)) ≤ u ^ (1 / 2 : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
          rw [Real.log_rpow hu0] at hinv
          linarith
        have hsum_le : u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ) ≤ 2 * u ^ (1 / 2 : ℝ) := by
          have : u ^ (-1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num)
          linarith
        have hprod : |Real.log u| * (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) ≤
            4 * u ^ (1 : ℝ) := by
          calc |Real.log u| * (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ))
              ≤ (2 * u ^ (1 / 2 : ℝ)) * (2 * u ^ (1 / 2 : ℝ)) :=
                mul_le_mul hlog hsum_le (by positivity) (by positivity)
            _ = 4 * (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by ring
            _ = 4 * u ^ (1 : ℝ) := by
                rw [← Real.rpow_add hu0]; norm_num
        have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
        have h1nn : 0 ≤ 8 * (u ^ (-3 / 4 : ℝ) * Real.exp (-u)) := by positivity
        nlinarith
  have hdiff_int : HasDerivAt (fun a => ∫ u in Set.Ioi (0 : ℝ), F a u)
      (∫ u in Set.Ioi (0 : ℝ), F' 1 u) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball (1 : ℝ) (1 / 2))
      (Metric.ball_mem_nhds 1 (by norm_num)) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.Eventually.of_forall fun a => ?_
      exact ((continuousOn_id.rpow_const fun _ hu => Or.inl (ne_of_gt hu)).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
    · have := Real.GammaIntegral_convergent (s := 1) (by norm_num)
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
      simp [F, mul_comm]
    · exact ((hlog_cont.mul
        (continuousOn_id.rpow_const fun _ hu => Or.inl (ne_of_gt hu))).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu a ha
      have ha' : 1 / 2 < a ∧ a < 3 / 2 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha
        constructor <;> linarith
      have hu0 : 0 < u := hu
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
        abs_of_pos (Real.exp_pos _)]
      have hrpow : u ^ (a - 1) ≤ u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ) := by
        by_cases hu1 : u ≤ 1
        · have : u ^ (a - 1) ≤ u ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
          linarith [Real.rpow_pos_of_pos hu0 (1 / 2 : ℝ)]
        · push Not at hu1
          have : u ^ (a - 1) ≤ u ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
          linarith [Real.rpow_pos_of_pos hu0 (-1 / 2 : ℝ)]
      have hmul1 : |Real.log u| * u ^ (a - 1) ≤ |Real.log u| * (u ^ (-1 / 2 : ℝ) + u ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hmul1 (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu a _
      have hu0 : 0 < u := hu
      have h1 : HasDerivAt (fun x : ℝ => u ^ (x - 1)) (Real.log u * u ^ (a - 1)) a := by
        have := ((hasDerivAt_id a).sub_const 1).const_rpow hu0
        simpa using this
      exact h1.mul_const (Real.exp (-u))
  have hev : (fun a => ∫ u in Set.Ioi (0 : ℝ), F a u) =ᶠ[𝓝 (1 : ℝ)] Real.Gamma := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with a ha
    rw [Real.Gamma_eq_integral ha]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [F, mul_comm]
  have hderiv_eq := hdiff_int.congr_of_eventuallyEq hev.symm
  have huniq := hderiv_eq.unique hGamma_deriv
  simpa [F'] using huniq

private lemma integral_log_log_add_gamma {s : ℝ} (hs : 1 < s) :
    ∫ x in Set.Ioi (1 : ℝ), (Real.log (Real.log x) + Real.eulerMascheroniConstant) * x ^ (-s) =
      -Real.log (s - 1) / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  let φ : ℝ → ℝ := fun u => Real.exp (u / (s - 1))
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := by
    intro u _ v _ huv
    have h1 := Real.exp_injective huv
    exact (div_left_inj' hs1.ne').mp h1
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (Real.exp (u / (s - 1)) / (s - 1)) (Set.Ioi 0) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => t / (s - 1)) (1 / (s - 1)) u :=
      (hasDerivAt_id u).div_const (s - 1)
    have h2 := h1.exp
    exact (h2.congr_deriv (by rw [mul_one_div])).hasDerivWithinAt
  have hφ_img : φ '' Set.Ioi 0 = Set.Ioi 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Real.one_lt_exp_iff.mpr (div_pos hu hs1)
    · intro hx
      refine ⟨(s - 1) * Real.log x, mul_pos hs1 (Real.log_pos hx), ?_⟩
      rw [mul_div_cancel_left₀ _ hs1.ne', Real.exp_log (by linarith)]
  rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj]
  have hcongr : ∫ u in Set.Ioi (0 : ℝ),
      |Real.exp (u / (s - 1)) / (s - 1)| •
        ((Real.log (Real.log (φ u)) + Real.eulerMascheroniConstant) * (φ u) ^ (-s)) =
      (1 / (s - 1)) * ∫ u in Set.Ioi (0 : ℝ),
        (Real.log u * Real.exp (-u) +
          (Real.eulerMascheroniConstant - Real.log (s - 1)) * Real.exp (-u)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    simp only [smul_eq_mul, φ]
    rw [abs_of_pos (div_pos (Real.exp_pos _) hs1), Real.log_exp,
      Real.log_div hu0.ne' hs1.ne', ← Real.exp_mul]
    have hexp_mul : Real.exp (u / (s - 1)) * Real.exp (u / (s - 1) * -s) = Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hs1.ne']
      ring
    calc Real.exp (u / (s - 1)) / (s - 1) *
          ((Real.log u - Real.log (s - 1) + Real.eulerMascheroniConstant) *
            Real.exp (u / (s - 1) * -s))
        = (1 / (s - 1)) * ((Real.log u - Real.log (s - 1) + Real.eulerMascheroniConstant) *
            (Real.exp (u / (s - 1)) * Real.exp (u / (s - 1) * -s))) := by ring
      _ = (1 / (s - 1)) * (Real.log u * Real.exp (-u) +
            (Real.eulerMascheroniConstant - Real.log (s - 1)) * Real.exp (-u)) := by
          rw [hexp_mul]; ring
  rw [hcongr]
  have hlog_cont : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono fun u hu => ne_of_gt hu
  have hint1 : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-1 / 2 : ℝ) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
      have := Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
      rw [mul_comm]; norm_num
    have h2 : IntegrableOn (fun u : ℝ => u ^ (1 : ℝ) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
      have := Real.GammaIntegral_convergent (s := 2) (by norm_num)
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
      rw [mul_comm]; norm_num
    refine ((h1.const_mul 2).add h2).mono'
      ((hlog_cont.mul (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp only [Pi.add_apply]
    have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    by_cases hu1 : u ≤ 1
    · have hlog : |Real.log u| ≤ 2 * u ^ (-1 / 2 : ℝ) := by
        rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
        have hinv : Real.log (u ^ (-1 / 2 : ℝ)) ≤ u ^ (-1 / 2 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
        rw [Real.log_rpow hu0] at hinv
        linarith
      have h2nn : 0 ≤ u ^ (1 : ℝ) * Real.exp (-u) := by positivity
      nlinarith
    · push Not at hu1
      have hlog : |Real.log u| ≤ u ^ (1 : ℝ) := by
        rw [abs_of_nonneg (Real.log_nonneg hu1.le), Real.rpow_one]
        linarith [Real.log_le_sub_one_of_pos hu0]
      have h1nn : 0 ≤ 2 * (u ^ (-1 / 2 : ℝ) * Real.exp (-u)) := by positivity
      nlinarith
  have hint2 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  rw [MeasureTheory.integral_add hint1 (hint2.const_mul _),
    MeasureTheory.integral_const_mul, integral_log_mul_exp_neg]
  have hexp_int : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := integral_exp_neg_Ioi_zero
  rw [hexp_int]
  ring

/- ### Section 3: Mellin differentiation and Landau's theorem for nonnegative functions -/

private noncomputable def mellinIoi (a : ℝ) (f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi a, (f x : ℂ) * (x : ℂ) ^ (-s)

private lemma log_mul_rpow_neg_le {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    Real.log x * x ^ (-δ) ≤ 1 / δ := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 δ)
  rw [Real.log_rpow hx0] at h1
  have h2 : Real.log x ≤ x ^ δ / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have h3 : x ^ δ * x ^ (-δ) = 1 := by
    rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
  calc Real.log x * x ^ (-δ) ≤ (x ^ δ / δ) * x ^ (-δ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le _)
    _ = (x ^ δ * x ^ (-δ)) / δ := by ring
    _ = 1 / δ := by rw [h3]

private lemma aestronglyMeasurable_rpow_Ioi {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    AEStronglyMeasurable (fun x : ℝ => x ^ r) (volume.restrict (Set.Ioi a)) :=
  (continuousOn_id.rpow_const fun x hx =>
    Or.inl (show x ≠ 0 by linarith [Set.mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi

private lemma aestronglyMeasurable_cpow_Ioi {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ s) (volume.restrict (Set.Ioi a)) :=
  (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
    Or.inl (by simpa using (show (0 : ℝ) < x by linarith [Set.mem_Ioi.mp hx]))).aestronglyMeasurable
    measurableSet_Ioi

private lemma integrableOn_mul_cpow_of_real {a u : ℝ} (ha : 1 ≤ a) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f x * x ^ (-u)) (Set.Ioi a)) {s : ℂ} (hs : u ≤ s.re) :
    IntegrableOn (fun x : ℝ => (f x : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi a) := by
  have ha0 : 0 ≤ a := by linarith
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi a)) := by
    have hmul : AEStronglyMeasurable (fun x : ℝ => (f x * x ^ (-u)) * x ^ u)
        (volume.restrict (Set.Ioi a)) :=
      hf.aestronglyMeasurable.mul (aestronglyMeasurable_rpow_Ioi ha0 u)
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    rw [mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, mul_one]
  refine hf.norm.mono' ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
      (aestronglyMeasurable_cpow_Ioi ha0 (-s))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := le_trans ha (Set.mem_Ioi.mp hx).le
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

private lemma integrableOn_mul_log_pow_rpow {a u v : ℝ} (ha : 1 ≤ a) (huv : u < v) (k : ℕ)
    {f : ℝ → ℝ} (hf : IntegrableOn (fun x => f x * x ^ (-u)) (Set.Ioi a)) :
    IntegrableOn (fun x => f x * (Real.log x) ^ k * x ^ (-v)) (Set.Ioi a) := by
  have ha0 : 0 ≤ a := by linarith
  have hδ : 0 < (v - u) / (k + 1 : ℝ) := div_pos (by linarith) (by positivity)
  set δ := (v - u) / (k + 1 : ℝ) with hδ_def
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi a)) := by
    have hmul : AEStronglyMeasurable (fun x : ℝ => (f x * x ^ (-u)) * x ^ u)
        (volume.restrict (Set.Ioi a)) :=
      hf.aestronglyMeasurable.mul (aestronglyMeasurable_rpow_Ioi ha0 u)
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    rw [mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, mul_one]
  have hlog_meas : AEStronglyMeasurable (fun x : ℝ => (Real.log x) ^ k)
      (volume.restrict (Set.Ioi a)) :=
    ((Real.continuousOn_log.mono fun x hx => (by linarith [Set.mem_Ioi.mp hx] : x ≠ 0)).pow
      k).aestronglyMeasurable measurableSet_Ioi
  have hrpow_meas : AEStronglyMeasurable (fun x : ℝ => x ^ (-v)) (volume.restrict (Set.Ioi a)) :=
    aestronglyMeasurable_rpow_Ioi ha0 (-v)
  refine (hf.norm.const_mul ((1 / δ) ^ k)).mono' ((hf_meas.mul hlog_meas).mul hrpow_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := le_trans ha (Set.mem_Ioi.mp hx).le
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hlog_nn k),
    abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have hpow_le : (Real.log x) ^ k * x ^ (-(k : ℝ) * δ) ≤ (1 / δ) ^ k := by
    have hrpow_pow : x ^ (-(k : ℝ) * δ) = (x ^ (-δ)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      congr 1; ring
    rw [hrpow_pow, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hlog_nn (Real.rpow_nonneg hx0.le _))
      (log_mul_rpow_neg_le hδ hx1) k
  have hexp_le : x ^ (-v) ≤ x ^ (-(k : ℝ) * δ) * x ^ (-u) := by
    rw [← Real.rpow_add hx0]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have hk1 : (k : ℝ) * δ ≤ v - u := by
      rw [hδ_def, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      nlinarith
    linarith
  calc |f x| * Real.log x ^ k * x ^ (-v)
      ≤ |f x| * Real.log x ^ k * (x ^ (-(k : ℝ) * δ) * x ^ (-u)) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (abs_nonneg _) (pow_nonneg hlog_nn k))
    _ = (Real.log x ^ k * x ^ (-(k : ℝ) * δ)) * (|f x| * x ^ (-u)) := by ring
    _ ≤ (1 / δ) ^ k * (|f x| * x ^ (-u)) :=
        mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx0.le _))

private lemma mellinIoi_hasDerivAt {a u : ℝ} (ha : 1 ≤ a) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f x * x ^ (-u)) (Set.Ioi a)) {s : ℂ} (hs : u < s.re) :
    HasDerivAt (mellinIoi a f) (mellinIoi a (fun x => -(f x * Real.log x)) s) s := by
  have ha0 : 0 ≤ a := by linarith
  set δ := (s.re - u) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  have hbound_int : IntegrableOn (fun x => (1 / δ) * ‖f x * x ^ (-u)‖) (Set.Ioi a) :=
    hf.norm.const_mul (1 / δ)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi a)) := by
    have hmul : AEStronglyMeasurable (fun x : ℝ => (f x * x ^ (-u)) * x ^ u)
        (volume.restrict (Set.Ioi a)) :=
      hf.aestronglyMeasurable.mul (aestronglyMeasurable_rpow_Ioi ha0 u)
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    rw [mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, mul_one]
  let F : ℂ → ℝ → ℂ := fun z x => (f x : ℂ) * (x : ℂ) ^ (-z)
  let F' : ℂ → ℝ → ℂ := fun z x => ((-(f x * Real.log x) : ℝ) : ℂ) * (x : ℂ) ^ (-z)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s δ)
    (Metric.ball_mem_nhds s hδ) (F := F) (F' := F')
    (bound := fun x => (1 / δ) * ‖f x * x ^ (-u)‖)
    (Filter.Eventually.of_forall fun z =>
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
        (aestronglyMeasurable_cpow_Ioi ha0 (-z)))
    (integrableOn_mul_cpow_of_real ha hf hs.le)
    (by
      have hlog_m : AEStronglyMeasurable (fun x : ℝ => -(f x * Real.log x))
          (volume.restrict (Set.Ioi a)) :=
        (hf_meas.mul ((Real.continuousOn_log.mono fun x hx =>
          (by linarith [Set.mem_Ioi.mp hx] : x ≠ 0)).aestronglyMeasurable measurableSet_Ioi)).neg
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hlog_m).mul
        (aestronglyMeasurable_cpow_Ioi ha0 (-s)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
      have hx1 : 1 ≤ x := le_trans ha (Set.mem_Ioi.mp hx).le
      have hx0 : 0 < x := by linarith
      have hzre : u + δ < z.re := by
        have hlt : ‖z - s‖ < δ := mem_ball_iff_norm.mp hz
        have hre : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s)
        linarith [(abs_le.mp hre).1]
      dsimp only [F']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_nonneg (Real.log_nonneg hx1), Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Complex.neg_re, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
      have hrpow_le : x ^ (-z.re) ≤ x ^ (-δ) * x ^ (-u) := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      calc |f x| * Real.log x * x ^ (-z.re)
          ≤ |f x| * Real.log x * (x ^ (-δ) * x ^ (-u)) :=
            mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (abs_nonneg _) (Real.log_nonneg hx1))
        _ = (Real.log x * x ^ (-δ)) * (|f x| * x ^ (-u)) := by ring
        _ ≤ (1 / δ) * (|f x| * x ^ (-u)) :=
            mul_le_mul_of_nonneg_right (log_mul_rpow_neg_le hδ hx1)
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx0.le _)))
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w))
          ((x : ℂ) ^ (-z) * Complex.log (x : ℂ) * (-1)) z :=
        (hasDerivAt_id z).neg.const_cpow (Or.inl hxne)
      have h2 := h1.const_mul (f x : ℂ)
      exact h2.congr_deriv (by
        dsimp only [F']
        rw [← Complex.ofReal_log hx0.le]
        push_cast
        ring))
  exact hmain.2

private lemma mellinIoi_iteratedDeriv {a u : ℝ} (ha : 1 ≤ a) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f x * x ^ (-u)) (Set.Ioi a)) (k : ℕ) :
    ∀ {s : ℂ}, u < s.re →
      iteratedDeriv k (mellinIoi a f) s =
        mellinIoi a (fun x => (-1 : ℝ) ^ k * f x * (Real.log x) ^ k) s := by
  induction k with
  | zero =>
    intro s _
    simp [iteratedDeriv_zero, mellinIoi]
  | succ k ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    set u' := (u + s.re) / 2 with hu'_def
    have hu'1 : u < u' := by linarith
    have hu'2 : u' < s.re := by linarith
    have hev : iteratedDeriv k (mellinIoi a f) =ᶠ[𝓝 s]
        mellinIoi a (fun x => (-1 : ℝ) ^ k * f x * (Real.log x) ^ k) := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    have hfk_int : IntegrableOn (fun x => ((-1 : ℝ) ^ k * f x * (Real.log x) ^ k) * x ^ (-u'))
        (Set.Ioi a) := by
      have h1 := integrableOn_mul_log_pow_rpow ha hu'1 k hf
      exact (h1.const_mul ((-1 : ℝ) ^ k)).congr (Filter.Eventually.of_forall fun x => by ring)
    rw [(mellinIoi_hasDerivAt ha hfk_int hu'2).deriv]
    unfold mellinIoi
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    congr 1
    push_cast
    rw [pow_succ]
    ring

private lemma landau_nonneg_mellin {a s₀ : ℝ} (ha : 1 ≤ a) (hs₀ : s₀ < 1) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi a)))
    (hg_nn : ∀ x ∈ Set.Ioi a, 0 ≤ g x)
    (hg_int1 : ∀ u : ℝ, 1 < u → IntegrableOn (fun x => g x * x ^ (-u)) (Set.Ioi a))
    (hext : ∀ b : ℝ, s₀ < b → b ≤ 1 →
      ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ Convex ℝ U ∧
        (∀ t : ℝ, b ≤ t → t ≤ 2 → (t : ℂ) ∈ U) ∧
        DifferentiableOn ℂ F U ∧
        ∀ t : ℝ, 1 < t → t ≤ 2 → F (t : ℂ) = mellinIoi a g (t : ℂ)) :
    ∀ u : ℝ, s₀ < u → IntegrableOn (fun x => g x * x ^ (-u)) (Set.Ioi a) := by
  have ha0 : 0 ≤ a := by linarith
  let E : Set ℝ := {u : ℝ | s₀ < u ∧ IntegrableOn (fun x => g x * x ^ (-u)) (Set.Ioi a)}
  have hE_ne : E.Nonempty := ⟨2, by linarith, hg_int1 2 (by norm_num)⟩
  have hE_bdd : BddBelow E := ⟨s₀, fun u hu => hu.1.le⟩
  have hE_up : ∀ u ∈ E, ∀ v : ℝ, u ≤ v → v ∈ E := by
    intro u hu v huv
    refine ⟨lt_of_lt_of_le hu.1 huv, ?_⟩
    refine hu.2.mono' (hg_meas.mul (aestronglyMeasurable_rpow_Ioi ha0 (-v))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := le_trans ha (Set.mem_Ioi.mp hx).le
    have hx0 : 0 < x := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn x hx) (Real.rpow_nonneg hx0.le _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      (hg_nn x hx)
  set c := sInf E with hc_def
  have hc_ge : s₀ ≤ c := le_csInf hE_ne fun u hu => hu.1.le
  have hc_le : c ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hmem : (1 + c) / 2 ∈ E := ⟨by linarith, hg_int1 _ (by linarith)⟩
    have := csInf_le hE_bdd hmem
    linarith
  have hc_eq : c = s₀ := by
    by_contra hne
    have hc_gt : s₀ < c := lt_of_le_of_ne hc_ge (Ne.symm hne)
    obtain ⟨U, F, hUopen, hUconv, hUmem, hFdiff, hFeq⟩ := hext ((s₀ + c) / 2) (by linarith) (by linarith)
    have hcU : (c : ℂ) ∈ U := hUmem c (by linarith) (by linarith)
    obtain ⟨r2, hr2_pos, hball2⟩ := Metric.isOpen_iff.mp hUopen (c : ℂ) hcU
    set r := min (r2 / 3) ((c - s₀) / 2) with hr_def
    have hr_pos : 0 < r := lt_min (by positivity) (by linarith)
    set c₁ := c + r / 2 with hc₁_def
    have hc₁_gt : c < c₁ := by linarith
    have hc₁_in_E : c₁ ∈ E := by
      have ⟨u, huE, hu_lt⟩ := exists_lt_of_csInf_lt hE_ne hc₁_gt
      exact hE_up u huE c₁ hu_lt.le
    -- On U ∩ {Re s > c}, both F and mellinIoi a g are analytic and agree on (1, 2)
    let V : Set ℂ := U ∩ {z : ℂ | c < z.re}
    have hVopen : IsOpen V := hUopen.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hVconn : IsPreconnected V := (hUconv.inter (convex_halfSpace_re_gt c)).isPreconnected
    have hG_diff : DifferentiableOn ℂ (mellinIoi a g) {z : ℂ | c < z.re} := by
      intro z hz
      have ⟨u, huE, hu_lt⟩ := exists_lt_of_csInf_lt hE_ne (show c < z.re from hz)
      exact (mellinIoi_hasDerivAt ha huE.2 hu_lt).differentiableAt.differentiableWithinAt
    have hF_an : AnalyticOnNhd ℂ F V := (hFdiff.mono Set.inter_subset_left).analyticOnNhd hVopen
    have hG_an : AnalyticOnNhd ℂ (mellinIoi a g) V :=
      (hG_diff.mono Set.inter_subset_right).analyticOnNhd hVopen
    have h32V : ((3 / 2 : ℝ) : ℂ) ∈ V :=
      ⟨hUmem (3 / 2) (by linarith) (by norm_num), by show c < (3 / 2 : ℝ); linarith⟩
    have hfreq : ∃ᶠ z in 𝓝[≠] ((3 / 2 : ℝ) : ℂ), F z = mellinIoi a g z := by
      rw [Filter.frequently_iff]
      intro s hs
      rw [mem_nhdsWithin] at hs
      obtain ⟨W, hWopen, h32W, hWsub⟩ := hs
      obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hWopen ((3 / 2 : ℝ) : ℂ) h32W
      set t := 3 / 2 + min (ε / 2) (1 / 4) with ht_def
      have ht_ne : (t : ℂ) ≠ ((3 / 2 : ℝ) : ℂ) := by
        intro h
        have : t = 3 / 2 := Complex.ofReal_injective h
        have : 0 < min (ε / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
        linarith
      have ht_ball : (t : ℂ) ∈ Metric.ball ((3 / 2 : ℝ) : ℂ) ε := by
        rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hmin : 0 < min (ε / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
        have hmin1 : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
        rw [abs_of_pos (by linarith)]
        linarith
      refine ⟨(t : ℂ), hWsub ⟨hεball ht_ball, ht_ne⟩, ?_⟩
      have hmin2 : min (ε / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
      have hmin0 : 0 < min (ε / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
      exact hFeq t (by linarith) (by linarith)
    have hFG_V : Set.EqOn F (mellinIoi a g) V :=
      hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hVconn h32V hfreq
    -- F and mellinIoi a g agree in a neighborhood of c₁
    have hc₁V : (c₁ : ℂ) ∈ V := by
      refine ⟨hball2 ?_, by show c < c₁; linarith⟩
      rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hr1 : r ≤ r2 / 3 := min_le_left _ _
      rw [abs_of_pos (by linarith)]
      linarith
    have hFG_nhds : F =ᶠ[𝓝 (c₁ : ℂ)] mellinIoi a g :=
      Filter.eventuallyEq_of_mem (hVopen.mem_nhds hc₁V) hFG_V
    -- Ball of radius 3*r/2 around c₁ lies inside U
    have hball_c₁ : Metric.ball (c₁ : ℂ) (3 * r / 2) ⊆ U := by
      intro z hz
      apply hball2
      have h1 : ‖z - (c₁ : ℂ)‖ < 3 * r / 2 := mem_ball_iff_norm.mp hz
      have h2 : ‖(c₁ : ℂ) - (c : ℂ)‖ = r / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        ring
      have hr1 : r ≤ r2 / 3 := min_le_left _ _
      rw [mem_ball_iff_norm]
      calc ‖z - (c : ℂ)‖ = ‖(z - (c₁ : ℂ)) + ((c₁ : ℂ) - (c : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (c₁ : ℂ)‖ + ‖(c₁ : ℂ) - (c : ℂ)‖ := norm_add_le _ _
        _ < 3 * r / 2 + r / 2 := by linarith
        _ ≤ r2 := by linarith
    have hz_in_ball : ((c₁ - r : ℝ) : ℂ) ∈ Metric.ball (c₁ : ℂ) (3 * r / 2) := by
      rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [show c₁ - r - c₁ = -r by ring, abs_neg, abs_of_pos hr_pos]
      linarith
    have htaylor := Complex.hasSum_taylorSeries_on_ball (hFdiff.mono hball_c₁) hz_in_ball
    -- Extract summability of real parts of Taylor terms
    have ⟨u0, hu0E, hu0_lt⟩ := exists_lt_of_csInf_lt hE_ne hc₁_gt
    have hterm_eq : ∀ k : ℕ,
        (((k.factorial : ℂ)⁻¹ • (((c₁ - r : ℝ) : ℂ) - (c₁ : ℂ)) ^ k • iteratedDeriv k F (c₁ : ℂ))).re =
          (r ^ k / (k.factorial : ℝ)) * ∫ x in Set.Ioi a, g x * (Real.log x) ^ k * x ^ (-c₁) := by
      intro k
      rw [hFG_nhds.iteratedDeriv_eq k, mellinIoi_iteratedDeriv ha hu0E.2 k (by simpa using hu0_lt)]
      have hsub : (((c₁ - r : ℝ) : ℂ) - (c₁ : ℂ)) = ((-r : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, ← Complex.ofReal_pow, smul_eq_mul, smul_eq_mul]
      have hint_real : mellinIoi a (fun x => (-1 : ℝ) ^ k * g x * (Real.log x) ^ k) (c₁ : ℂ) =
          (((∫ x in Set.Ioi a, (-1 : ℝ) ^ k * g x * (Real.log x) ^ k * x ^ (-c₁)) : ℝ) : ℂ) := by
        unfold mellinIoi
        have hcongr : ∫ x in Set.Ioi a,
              (((-1 : ℝ) ^ k * g x * (Real.log x) ^ k : ℝ) : ℂ) * (x : ℂ) ^ (-(c₁ : ℂ)) =
            ∫ x in Set.Ioi a,
              ((((-1 : ℝ) ^ k * g x * (Real.log x) ^ k * x ^ (-c₁)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
          have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
          rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_mul]
        rw [hcongr]
        exact integral_ofReal
      rw [hint_real, ← mul_assoc]
      have hcoeff : ((k.factorial : ℂ)⁻¹ * (((-r) ^ k : ℝ) : ℂ) *
          (((∫ x in Set.Ioi a, (-1 : ℝ) ^ k * g x * (Real.log x) ^ k * x ^ (-c₁)) : ℝ) : ℂ)).re =
          (k.factorial : ℝ)⁻¹ * (-r) ^ k *
            ∫ x in Set.Ioi a, (-1 : ℝ) ^ k * g x * (Real.log x) ^ k * x ^ (-c₁) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hcoeff]
      have hpull : ∫ x in Set.Ioi a, (-1 : ℝ) ^ k * g x * (Real.log x) ^ k * x ^ (-c₁) =
          (-1 : ℝ) ^ k * ∫ x in Set.Ioi a, g x * (Real.log x) ^ k * x ^ (-c₁) := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
      rw [hpull]
      have hsign : (-r) ^ k * (-1 : ℝ) ^ k = r ^ k := by
        rw [← mul_pow]
        simp
      calc (k.factorial : ℝ)⁻¹ * (-r) ^ k * ((-1 : ℝ) ^ k * ∫ x in Set.Ioi a, g x * Real.log x ^ k * x ^ (-c₁))
          = (k.factorial : ℝ)⁻¹ * ((-r) ^ k * (-1 : ℝ) ^ k) * ∫ x in Set.Ioi a, g x * Real.log x ^ k * x ^ (-c₁) := by ring
        _ = (r ^ k / (k.factorial : ℝ)) * ∫ x in Set.Ioi a, g x * Real.log x ^ k * x ^ (-c₁) := by
            rw [hsign]; ring
    have hsumm_real : Summable (fun k : ℕ =>
        (r ^ k / (k.factorial : ℝ)) * ∫ x in Set.Ioi a, g x * (Real.log x) ^ k * x ^ (-c₁)) := by
      have := Complex.reCLM.summable htaylor.summable
      exact this.congr hterm_eq
    -- By Tonelli (lintegral_tsum), g x * x ^ (-(c₁ - r)) is integrable on Ioi a!
    have hlint_lt : ∫⁻ x in Set.Ioi a, ENNReal.ofReal (g x * x ^ (-(c₁ - r))) < ⊤ := by
      have hterm_meas : ∀ k : ℕ,
          AEMeasurable (fun x : ℝ => ENNReal.ofReal ((r ^ k / (k.factorial : ℝ)) * (g x * (Real.log x) ^ k * x ^ (-c₁))))
            (volume.restrict (Set.Ioi a)) := by
        intro k
        refine ((((hg_meas.mul (((Real.continuousOn_log.mono fun x hx =>
          (by linarith [Set.mem_Ioi.mp hx] : x ≠ 0)).pow k).aestronglyMeasurable measurableSet_Ioi)).mul
          (aestronglyMeasurable_rpow_Ioi ha0 (-c₁))).const_mul _)).aemeasurable.ennreal_ofReal
      have hpt : ∀ x ∈ Set.Ioi a,
          ENNReal.ofReal (g x * x ^ (-(c₁ - r))) =
            ∑' k : ℕ, ENNReal.ofReal ((r ^ k / (k.factorial : ℝ)) * (g x * (Real.log x) ^ k * x ^ (-c₁))) := by
        intro x hx
        have hx1 : 1 ≤ x := le_trans ha (Set.mem_Ioi.mp hx).le
        have hx0 : 0 < x := by linarith
        have hexp_eq : x ^ (-(c₁ - r)) = Real.exp (r * Real.log x) * x ^ (-c₁) := by
          rw [show -(c₁ - r) = r + (-c₁) by ring, Real.rpow_add hx0,
            Real.rpow_def_of_pos hx0, mul_comm (Real.log x) r]
        rw [hexp_eq, show g x * (Real.exp (r * Real.log x) * x ^ (-c₁)) =
          Real.exp (r * Real.log x) * (g x * x ^ (-c₁)) by ring]
        have hsum_exp : HasSum (fun k : ℕ => (r * Real.log x) ^ k / (k.factorial : ℝ))
            (Real.exp (r * Real.log x)) := by
          rw [Real.exp_eq_exp_ℝ]
          exact NormedSpace.expSeries_div_hasSum_exp (r * Real.log x)
        have hsum_mul := hsum_exp.mul_right (g x * x ^ (-c₁))
        rw [← hsum_mul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg]
        · refine tsum_congr fun k => ?_
          congr 1
          rw [mul_pow]
          ring
        · intro k
          exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hr_pos.le (Real.log_nonneg hx1)) k)
            (Nat.cast_nonneg _)) (mul_nonneg (hg_nn x hx) (Real.rpow_nonneg hx0.le _))
        · exact hsum_mul.summable
      have hlint_eq : ∫⁻ x in Set.Ioi a, ENNReal.ofReal (g x * x ^ (-(c₁ - r))) =
          ∑' k : ℕ, ∫⁻ x in Set.Ioi a,
            ENNReal.ofReal ((r ^ k / (k.factorial : ℝ)) * (g x * (Real.log x) ^ k * x ^ (-c₁))) := by
        rw [← lintegral_tsum hterm_meas]
        exact setLIntegral_congr_fun measurableSet_Ioi hpt
      rw [hlint_eq]
      have hterm_lint : ∀ k : ℕ,
          ∫⁻ x in Set.Ioi a,
              ENNReal.ofReal ((r ^ k / (k.factorial : ℝ)) * (g x * (Real.log x) ^ k * x ^ (-c₁))) =
            ENNReal.ofReal ((r ^ k / (k.factorial : ℝ)) *
              ∫ x in Set.Ioi a, g x * (Real.log x) ^ k * x ^ (-c₁)) := by
        intro k
        have hintk : IntegrableOn (fun x => (r ^ k / (k.factorial : ℝ)) * (g x * (Real.log x) ^ k * x ^ (-c₁)))
            (Set.Ioi a) :=
          (integrableOn_mul_log_pow_rpow ha hu0_lt k hu0E.2).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hintk
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              have hx1 : 1 ≤ x := le_trans ha (Set.mem_Ioi.mp hx).le
              exact mul_nonneg (div_nonneg (pow_nonneg hr_pos.le k) (Nat.cast_nonneg _))
                (mul_nonneg (mul_nonneg (hg_nn x hx) (pow_nonneg (Real.log_nonneg hx1) k))
                  (Real.rpow_nonneg (by linarith) _))),
          MeasureTheory.integral_const_mul]
      simp_rw [hterm_lint]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
        mul_nonneg (div_nonneg (pow_nonneg hr_pos.le k) (Nat.cast_nonneg _))
          (setIntegral_nonneg measurableSet_Ioi fun x hx =>
            mul_nonneg (mul_nonneg (hg_nn x hx) (pow_nonneg (Real.log_nonneg (le_trans ha hx.le)) k))
              (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _))) hsumm_real]
      exact ENNReal.ofReal_lt_top
    have hint_new : IntegrableOn (fun x => g x * x ^ (-(c₁ - r))) (Set.Ioi a) := by
      refine ⟨hg_meas.mul (aestronglyMeasurable_rpow_Ioi ha0 (-(c₁ - r))), ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (le_of_eq ?_) hlint_lt
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      rw [Real.enorm_eq_ofReal (mul_nonneg (hg_nn x hx) (Real.rpow_nonneg hx0.le _))]
    have hmem_new : c₁ - r ∈ E := by
      have hr2 : r ≤ (c - s₀) / 2 := min_le_right _ _
      exact ⟨by linarith, hint_new⟩
    have := csInf_le hE_bdd hmem_new
    linarith
  intro u hu
  rw [← hc_eq] at hu
  obtain ⟨v, hvE, hvu⟩ := exists_lt_of_csInf_lt hE_ne hu
  exact (hE_up v hvE u hvu.le).2

/- ### Section 4: Mellin identities for `gfun` on `{1 < s.re}` -/

private lemma integrableOn_log_log_add_gamma {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun x : ℝ => (Real.log (Real.log x) + Real.eulerMascheroniConstant) * x ^ (-s))
      (Set.Ioi 1) := by
  have hs1 : 0 < s - 1 := by linarith
  let φ : ℝ → ℝ := fun u => Real.exp (u / (s - 1))
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := by
    intro u _ v _ huv
    have h1 := Real.exp_injective huv
    exact (div_left_inj' hs1.ne').mp h1
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (Real.exp (u / (s - 1)) / (s - 1)) (Set.Ioi 0) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => t / (s - 1)) (1 / (s - 1)) u :=
      (hasDerivAt_id u).div_const (s - 1)
    exact (h1.exp.congr_deriv (by rw [mul_one_div])).hasDerivWithinAt
  have hφ_img : φ '' Set.Ioi 0 = Set.Ioi 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact Real.one_lt_exp_iff.mpr (div_pos hu hs1)
    · intro hx
      refine ⟨(s - 1) * Real.log x, mul_pos hs1 (Real.log_pos hx), ?_⟩
      rw [mul_div_cancel_left₀ _ hs1.ne', Real.exp_log (by linarith)]
  rw [← hφ_img, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
  have hlog_cont : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
    Real.continuousOn_log.mono fun u hu => ne_of_gt hu
  have hint1 : IntegrableOn (fun u : ℝ => Real.log u * Real.exp (-u)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-1 / 2 : ℝ) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
      have := Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
      rw [mul_comm]; norm_num
    have h2 : IntegrableOn (fun u : ℝ => u ^ (1 : ℝ) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) := by
      have := Real.GammaIntegral_convergent (s := 2) (by norm_num)
      refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
      rw [mul_comm]; norm_num
    refine ((h1.const_mul 2).add h2).mono'
      ((hlog_cont.mul (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp only [Pi.add_apply]
    have hexp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    by_cases hu1 : u ≤ 1
    · have hlog : |Real.log u| ≤ 2 * u ^ (-1 / 2 : ℝ) := by
        rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1)]
        have hinv : Real.log (u ^ (-1 / 2 : ℝ)) ≤ u ^ (-1 / 2 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
        rw [Real.log_rpow hu0] at hinv
        linarith
      have h2nn : 0 ≤ u ^ (1 : ℝ) * Real.exp (-u) := by positivity
      nlinarith
    · push Not at hu1
      have hlog : |Real.log u| ≤ u ^ (1 : ℝ) := by
        rw [abs_of_nonneg (Real.log_nonneg hu1.le), Real.rpow_one]
        linarith [Real.log_le_sub_one_of_pos hu0]
      have h1nn : 0 ≤ 2 * (u ^ (-1 / 2 : ℝ) * Real.exp (-u)) := by positivity
      nlinarith
  have hint2 : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 0) :=
    integrableOn_exp_neg_Ioi 0
  have hsum : IntegrableOn (fun u : ℝ =>
      (1 / (s - 1)) * (Real.log u * Real.exp (-u) +
        (Real.eulerMascheroniConstant - Real.log (s - 1)) * Real.exp (-u))) (Set.Ioi 0) :=
    (hint1.add (hint2.const_mul _)).const_mul _
  refine hsum.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu0 : 0 < u := hu
  simp only [smul_eq_mul, abs_of_pos (div_pos (Real.exp_pos _) hs1), φ]
  rw [Real.log_exp, Real.log_div hu0.ne' hs1.ne', Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  have hexp_mul : Real.exp (u / (s - 1)) * Real.exp (u / (s - 1) * -s) = Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hs1.ne']
    ring
  calc (1 / (s - 1)) * (Real.log u * Real.exp (-u) +
        (Real.eulerMascheroniConstant - Real.log (s - 1)) * Real.exp (-u))
      = (1 / (s - 1)) * (Real.log u - Real.log (s - 1) + Real.eulerMascheroniConstant) *
          Real.exp (-u) := by ring
    _ = Real.exp (u / (s - 1)) / (s - 1) *
          ((Real.log u - Real.log (s - 1) + Real.eulerMascheroniConstant) *
            Real.exp (u / (s - 1) * -s)) := by
          rw [← hexp_mul]; ring

private lemma Sfun_nonneg (x : ℝ) : 0 ≤ Sfun x := by
  unfold Sfun
  refine Finset.sum_nonneg fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  exact div_nonneg vonMangoldt_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1)))

private lemma Sfun_mono : Monotone Sfun := by
  intro x y hxy
  unfold Sfun
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) ?_
  intro n hn _
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  exact div_nonneg vonMangoldt_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1)))

private lemma Sfun_le_log {x : ℝ} (hx : 1 ≤ x) : Sfun x ≤ Real.log x := by
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx : ((1 : ℕ) : ℝ) ≤ x)
  unfold Sfun
  have h1 : ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) ≤
      ∑ n ∈ Icc 2 ⌊x⌋₊, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) := by
    have hsplit : ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) =
        ∑ n ∈ Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2)) ?_
      intro n hn hn2
      have hne : n = 1 := by
        simp only [Finset.mem_Icc] at hn hn2
        omega
      subst hne
      simp
    rw [hsplit]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hΛ : Λ n / ((n : ℝ) * Real.log n) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hn_pos hlogn_pos) hn_pos]
      have hle : Λ n ≤ Real.log n := vonMangoldt_le_log
      nlinarith
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      positivity
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hlog_step : 1 / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos hnm1_pos hn_pos)
      rw [Real.log_div hnm1_pos.ne' hn_pos.ne'] at hsub
      have hrhs : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
        rw [hcast]
        field_simp [hn_pos.ne']
        ring
      linarith
    exact le_trans hΛ hlog_step
  have htele : ∑ n ∈ Icc 2 ⌊x⌋₊, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
      Real.log (⌊x⌋₊ : ℝ) := by
    have hgen : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Icc 2 m, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) = Real.log (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · have hk1 : 1 ≤ k := by omega
          have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
            ext n
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.sum_insert (by simp), ih hk1]
          simp only [Nat.add_sub_cancel]
          ring
    exact hgen ⌊x⌋₊ hfl
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by positivity
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log n)
      ≤ Real.log (⌊x⌋₊ : ℝ) := by linarith
    _ ≤ Real.log x := Real.log_le_log hfl_pos (Nat.floor_le (by linarith))

private lemma psifun_nonneg (x : ℝ) : 0 ≤ psifun x := by
  unfold psifun
  exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

private lemma psifun_mono : Monotone psifun := by
  intro x y hxy
  unfold psifun
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun _ _ _ => vonMangoldt_nonneg

private lemma psifun_le_mul_log {x : ℝ} (hx : 1 ≤ x) : psifun x ≤ x * Real.log x := by
  unfold psifun
  have hterm : ∀ n ∈ Icc 1 ⌊x⌋₊, Λ n ≤ Real.log x := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
      (Nat.floor_le (by linarith))
    exact le_trans vonMangoldt_le_log (Real.log_le_log (by positivity) hnx)
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n
      ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, Real.log x := Finset.sum_le_sum hterm
    _ = (⌊x⌋₊ : ℝ) * Real.log x := by simp
    _ ≤ x * Real.log x :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg hx)

private lemma integrableOn_Sfun_rpow {u : ℝ} (hu : 1 < u) :
    IntegrableOn (fun x : ℝ => Sfun x * x ^ (-u)) (Set.Ioi 1) := by
  set δ := (u - 1) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  have hdom : IntegrableOn (fun x : ℝ => (1 / δ) * x ^ (-(1 + δ))) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + δ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul _
  refine hdom.mono' ((Sfun_mono.measurable.aestronglyMeasurable).mul
    (aestronglyMeasurable_rpow_Ioi (by norm_num) (-u))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 ≤ x := (Set.mem_Ioi.mp hx).le
  have hx0 : 0 < x := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (Sfun_nonneg x) (Real.rpow_nonneg hx0.le _))]
  have hlog : Real.log x ≤ (1 / δ) * x ^ δ := by
    have := log_mul_rpow_neg_le hδ hx1
    have hmul := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx0.le δ)
    rw [mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    exact hmul
  calc Sfun x * x ^ (-u)
      ≤ Real.log x * x ^ (-u) :=
        mul_le_mul_of_nonneg_right (Sfun_le_log hx1) (Real.rpow_nonneg hx0.le _)
    _ ≤ ((1 / δ) * x ^ δ) * x ^ (-u) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx0.le _)
    _ = (1 / δ) * (x ^ δ * x ^ (-u)) := by ring
    _ = (1 / δ) * x ^ (δ + -u) := by rw [Real.rpow_add hx0]
    _ = (1 / δ) * x ^ (-(1 + δ)) := by congr 2; linarith

private lemma integrableOn_psi_term_rpow {u : ℝ} (hu : 1 < u) :
    IntegrableOn (fun x : ℝ => ((psifun x - x) / (x * Real.log x)) * x ^ (-u)) (Set.Ioi 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 1 + 1 / Real.log 2
  have hdom : IntegrableOn (fun x : ℝ => C * x ^ (-u)) (Set.Ioi (2 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -u < -1) (by norm_num : (0 : ℝ) < 2)).const_mul C
  have hmeas : AEStronglyMeasurable (fun x : ℝ => ((psifun x - x) / (x * Real.log x)) * x ^ (-u))
      (volume.restrict (Set.Ioi 2)) := by
    have hnum : AEStronglyMeasurable (fun x : ℝ => psifun x - x) (volume.restrict (Set.Ioi 2)) :=
      psifun_mono.measurable.aestronglyMeasurable.sub continuous_id.aestronglyMeasurable
    have hinv_den : AEStronglyMeasurable (fun x : ℝ => (x * Real.log x)⁻¹)
        (volume.restrict (Set.Ioi 2)) :=
      ((continuousOn_id.mul (Real.continuousOn_log.mono fun x hx =>
        (by linarith [Set.mem_Ioi.mp hx] : x ≠ 0))).inv₀ fun x hx =>
        mul_ne_zero (show id x ≠ 0 by dsimp only [id_eq]; linarith [Set.mem_Ioi.mp hx])
          (Real.log_pos (by linarith [Set.mem_Ioi.mp hx])).ne').aestronglyMeasurable measurableSet_Ioi
    exact (hnum.mul hinv_den).mul (aestronglyMeasurable_rpow_Ioi (by norm_num) (-u))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx2 : 2 < x := hx
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2.le
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
  rw [abs_div, abs_of_pos (mul_pos hx0 hlogx_pos)]
  have hnum_le : |psifun x - x| ≤ x * Real.log x + x := by
    calc |psifun x - x| ≤ |psifun x| + |x| := abs_sub _ _
      _ = psifun x + x := by rw [abs_of_nonneg (psifun_nonneg x), abs_of_pos hx0]
      _ ≤ x * Real.log x + x := by linarith [psifun_le_mul_log (by linarith : 1 ≤ x)]
  have hinv_le : 1 / Real.log x ≤ 1 / Real.log 2 :=
    one_div_le_one_div_of_le hlog2 hlogx
  calc |psifun x - x| / (x * Real.log x)
      ≤ (x * Real.log x + x) / (x * Real.log x) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos hx0 hlogx_pos).le
    _ = 1 + 1 / Real.log x := by field_simp [hx0.ne', hlogx_pos.ne']
    _ ≤ C := by dsimp only [C]; linarith

private lemma gfun_aestronglyMeasurable :
    AEStronglyMeasurable gfun (volume.restrict (Set.Ioi 13)) := by
  have h1 : AEStronglyMeasurable (fun x : ℝ => 8 / Real.sqrt x) (volume.restrict (Set.Ioi 13)) :=
    (continuousOn_const.div Real.continuous_sqrt.continuousOn
      fun x hx => (Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hx])).ne').aestronglyMeasurable
      measurableSet_Ioi
  have h2 : AEStronglyMeasurable Sfun (volume.restrict (Set.Ioi 13)) :=
    Sfun_mono.measurable.aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun x : ℝ => Real.log (Real.log x))
      (volume.restrict (Set.Ioi 13)) := by
    have hc : ContinuousOn (fun x : ℝ => Real.log (Real.log x)) (Set.Ioi 13) :=
      Real.continuousOn_log.comp (Real.continuousOn_log.mono fun x hx =>
        (by linarith [Set.mem_Ioi.mp hx] : x ≠ 0)) fun x hx =>
        (Real.log_pos (by linarith [Set.mem_Ioi.mp hx])).ne'
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have h4 : AEStronglyMeasurable (fun x : ℝ => (psifun x - x) / (x * Real.log x))
      (volume.restrict (Set.Ioi 13)) := by
    have hinv : AEStronglyMeasurable (fun x : ℝ => (x * Real.log x)⁻¹)
        (volume.restrict (Set.Ioi 13)) :=
      ((continuousOn_id.mul (Real.continuousOn_log.mono fun x hx =>
        (by linarith [Set.mem_Ioi.mp hx] : x ≠ 0))).inv₀ fun x hx =>
        mul_ne_zero (show id x ≠ 0 by dsimp only [id_eq]; linarith [Set.mem_Ioi.mp hx])
          (Real.log_pos (by linarith [Set.mem_Ioi.mp hx])).ne').aestronglyMeasurable measurableSet_Ioi
    exact (psifun_mono.measurable.aestronglyMeasurable.sub continuous_id.aestronglyMeasurable).mul hinv
  exact h1.sub (((h2.sub h3).sub aestronglyMeasurable_const).sub h4)

private lemma integrableOn_gfun_rpow {u : ℝ} (hu : 1 < u) :
    IntegrableOn (fun x : ℝ => gfun x * x ^ (-u)) (Set.Ioi 13) := by
  have h1 : IntegrableOn (fun x : ℝ => (8 / Real.sqrt x) * x ^ (-u)) (Set.Ioi 13) := by
    have hr : IntegrableOn (fun x : ℝ => 8 * x ^ (-(u + 1 / 2))) (Set.Ioi 13) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(u + 1 / 2) < -1)
        (by norm_num : (0 : ℝ) < 13)).const_mul 8
    refine hr.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    dsimp only
    have hsq : (8 : ℝ) / Real.sqrt x = 8 * x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hx0.le, div_eq_mul_inv]
    rw [hsq, mul_assoc, ← Real.rpow_add hx0]
    congr 2; ring
  have h2 : IntegrableOn (fun x : ℝ => Sfun x * x ^ (-u)) (Set.Ioi 13) :=
    (integrableOn_Sfun_rpow hu).mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have h3 : IntegrableOn (fun x : ℝ => (Real.log (Real.log x) + Real.eulerMascheroniConstant) * x ^ (-u))
      (Set.Ioi 13) :=
    (integrableOn_log_log_add_gamma hu).mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have h4 : IntegrableOn (fun x : ℝ => ((psifun x - x) / (x * Real.log x)) * x ^ (-u)) (Set.Ioi 13) :=
    (integrableOn_psi_term_rpow hu).mono_set (Set.Ioi_subset_Ioi (by norm_num))
  refine ((h1.sub (h2.sub h3)).add h4).congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply, Pi.sub_apply]
  unfold gfun
  ring

private lemma integrableOn_S_sub_loglog_Ioc :
    IntegrableOn (fun x : ℝ => Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant)
      (Set.Ioc 1 13) := by
  have hbase : IntegrableOn
      (fun x : ℝ => (Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant) * x ^ (-(2 : ℝ)))
      (Set.Ioc 1 13) := by
    have hIoi := (integrableOn_Sfun_rpow (by norm_num : (1 : ℝ) < 2)).sub
      (integrableOn_log_log_add_gamma (by norm_num : (1 : ℝ) < 2))
    refine (hIoi.mono_set Set.Ioc_subset_Ioi_self).congr_fun (fun x _ => ?_) measurableSet_Ioc
    dsimp only [Pi.sub_apply]
    ring
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant)
      (volume.restrict (Set.Ioc 1 13)) := by
    have hmul := hbase.aestronglyMeasurable.mul
      ((aestronglyMeasurable_rpow_Ioi (by norm_num : (0 : ℝ) ≤ 1) 2).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    dsimp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, mul_one]
  refine (hbase.norm.const_mul (13 ^ 2 : ℝ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx13 : x ≤ 13 := hx.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have hpow : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_two]
  rw [hpow]
  have h1 : (1 : ℝ) ≤ 13 ^ 2 * (x ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    nlinarith
  calc |Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant|
      = 1 * |Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant| := by ring
    _ ≤ (13 ^ 2 * (x ^ 2)⁻¹) * |Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = 13 ^ 2 * (|Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant| * (x ^ 2)⁻¹) := by ring

private lemma integrableOn_psi_term_Ioc :
    IntegrableOn (fun x : ℝ => (psifun x - x) / (x * Real.log x)) (Set.Ioc 2 13) := by
  have hbase : IntegrableOn (fun x : ℝ => ((psifun x - x) / (x * Real.log x)) * x ^ (-(2 : ℝ)))
      (Set.Ioc 2 13) :=
    (integrableOn_psi_term_rpow (by norm_num : (1 : ℝ) < 2)).mono_set Set.Ioc_subset_Ioi_self
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (psifun x - x) / (x * Real.log x))
      (volume.restrict (Set.Ioc 2 13)) := by
    have hmul := hbase.aestronglyMeasurable.mul
      ((aestronglyMeasurable_rpow_Ioi (by norm_num : (0 : ℝ) ≤ 2) 2).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
    refine hmul.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := by linarith [hx.1]
    dsimp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, mul_one]
  refine (hbase.norm.const_mul (13 ^ 2 : ℝ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx13 : x ≤ 13 := hx.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  have hpow : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_two]
  rw [hpow]
  have h1 : (1 : ℝ) ≤ 13 ^ 2 * (x ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    nlinarith
  calc |(psifun x - x) / (x * Real.log x)|
      = 1 * |(psifun x - x) / (x * Real.log x)| := by ring
    _ ≤ (13 ^ 2 * (x ^ 2)⁻¹) * |(psifun x - x) / (x * Real.log x)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = 13 ^ 2 * (|(psifun x - x) / (x * Real.log x)| * (x ^ 2)⁻¹) := by ring

private lemma differentiable_mellinIoc {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc a b)) :
    Differentiable ℂ (fun s : ℂ => ∫ x in Set.Ioc a b, (f x : ℂ) * (x : ℂ) ^ (-s)) := by
  intro s
  have hb1 : 1 ≤ b := le_trans ha hab
  have hb0 : 0 < b := by linarith
  set C : ℝ := Real.log b * b ^ (max 0 (1 - s.re))
  let F : ℂ → ℝ → ℂ := fun z x => (f x : ℂ) * (x : ℂ) ^ (-z)
  let F' : ℂ → ℝ → ℂ := fun z x => ((-(f x * Real.log x) : ℝ) : ℂ) * (x : ℂ) ^ (-z)
  have hcpow_meas : ∀ z : ℂ, AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-z))
      (volume.restrict (Set.Ioc a b)) := fun z =>
    (aestronglyMeasurable_cpow_Ioi (by linarith : 0 ≤ a) (-z)).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
  have hlog_meas : AEStronglyMeasurable (fun x : ℝ => Real.log x) (volume.restrict (Set.Ioc a b)) :=
    (Real.continuousOn_log.mono fun x hx => (by linarith [hx.1] : x ≠ 0)).aestronglyMeasurable
      measurableSet_Ioc
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s 1)
    (Metric.ball_mem_nhds s zero_lt_one) (F := F) (F' := F')
    (bound := fun x => C * ‖f x‖)
    (Filter.Eventually.of_forall fun z =>
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul (hcpow_meas z))
    (by
      refine (hf.norm.const_mul (b ^ (max 0 (-s.re)))).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
          (hcpow_meas s)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx1 : 1 ≤ x := le_trans ha hx.1.le
      have hx0 : 0 < x := by linarith
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re,
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f x))
      calc x ^ (-s.re) ≤ x ^ (max 0 (-s.re)) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
        _ ≤ b ^ (max 0 (-s.re)) :=
            Real.rpow_le_rpow hx0.le hx.2 (le_max_left _ _))
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hf.aestronglyMeasurable.mul hlog_meas).neg).mul
      (hcpow_meas s))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx z hz
      have hx1 : 1 ≤ x := le_trans ha hx.1.le
      have hx0 : 0 < x := by linarith
      have hzre : -z.re ≤ 1 - s.re := by
        have hlt : ‖z - s‖ < 1 := mem_ball_iff_norm.mp hz
        have hre : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s)
        linarith [(abs_le.mp hre).1]
      dsimp only [F']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
        abs_of_nonneg (Real.log_nonneg hx1), Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Complex.neg_re, Real.norm_eq_abs]
      have hlog_le : Real.log x ≤ Real.log b := Real.log_le_log hx0 hx.2
      have hpow_le : x ^ (-z.re) ≤ b ^ (max 0 (1 - s.re)) := by
        calc x ^ (-z.re) ≤ x ^ (max 0 (1 - s.re)) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (le_trans hzre (le_max_right _ _))
          _ ≤ b ^ (max 0 (1 - s.re)) :=
              Real.rpow_le_rpow hx0.le hx.2 (le_max_left _ _)
      calc |f x| * Real.log x * x ^ (-z.re)
          = (Real.log x * x ^ (-z.re)) * |f x| := by ring
        _ ≤ C * |f x| := mul_le_mul_of_nonneg_right
            (mul_le_mul hlog_le hpow_le (Real.rpow_nonneg hx0.le _) (Real.log_nonneg hb1))
            (abs_nonneg _))
    (hf.norm.const_mul C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx z _
      have hx0 : 0 < x := by linarith [hx.1]
      have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w))
          ((x : ℂ) ^ (-z) * Complex.log (x : ℂ) * (-1)) z :=
        (hasDerivAt_id z).neg.const_cpow (Or.inl hxne)
      have h2 := h1.const_mul (f x : ℂ)
      exact h2.congr_deriv (by
        dsimp only [F']
        rw [← Complex.ofReal_log hx0.le]
        push_cast
        ring))
  exact hmain.2.differentiableAt

private noncomputable def H_holo (s : ℂ) : ℂ :=
  8 * (13 : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) +
    (∫ x in Set.Ioc (1 : ℝ) 13,
      ((Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s)) -
    (∫ x in Set.Ioc (2 : ℝ) 13,
      (((psifun x - x) / (x * Real.log x) : ℝ) : ℂ) * (x : ℂ) ^ (-s))

private lemma H_holo_differentiableOn :
    DifferentiableOn ℂ H_holo {z : ℂ | 1 / 2 < z.re} := by
  have h1 : DifferentiableOn ℂ (fun s : ℂ => 8 * (13 : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2))
      {z : ℂ | 1 / 2 < z.re} := by
    have hnum : Differentiable ℂ (fun s : ℂ => (8 : ℂ) * (13 : ℂ) ^ ((1 / 2 : ℂ) - s)) :=
      (differentiable_const (8 : ℂ)).mul
        (((differentiable_const (1 / 2 : ℂ)).sub differentiable_id).const_cpow (Or.inl (by norm_num)))
    refine hnum.differentiableOn.div ((differentiable_id.sub (differentiable_const _)).differentiableOn) ?_
    intro z hz hsub
    have hre : (z - 1 / 2).re = 0 := by rw [hsub]; simp
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re] at hre
    have : 1 / 2 < z.re := hz
    linarith
  have h2 := (differentiable_mellinIoc (by norm_num) (by norm_num)
    integrableOn_S_sub_loglog_Ioc).differentiableOn (s := {z : ℂ | 1 / 2 < z.re})
  have h3 := (differentiable_mellinIoc (by norm_num) (by norm_num)
    integrableOn_psi_term_Ioc).differentiableOn (s := {z : ℂ | 1 / 2 < z.re})
  exact (h1.add h2).sub h3

private noncomputable def L₁ (s : ℂ) : ℂ :=
  (s - 1) * mellinIoi 1 (fun x => Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant) s

private lemma L₁_differentiableOn : DifferentiableOn ℂ L₁ {z : ℂ | 1 < z.re} := by
  intro s hs
  set u := (1 + s.re) / 2 with hu_def
  have hu1 : 1 < u := by linarith [show 1 < s.re from hs]
  have hus : u < s.re := by linarith [show 1 < s.re from hs]
  have hint : IntegrableOn
      (fun x : ℝ => (Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant) * x ^ (-u))
      (Set.Ioi 1) := by
    refine ((integrableOn_Sfun_rpow hu1).sub (integrableOn_log_log_add_gamma hu1)).congr_fun
      (fun x _ => ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    ring
  exact (((hasDerivAt_id s).sub_const (1 : ℂ)).mul
    (mellinIoi_hasDerivAt (by norm_num) hint hus)).differentiableAt.differentiableWithinAt

private lemma mellin_Sfun_ofReal {t : ℝ} (ht : 1 < t) :
    mellinIoi 1 Sfun (t : ℂ) = ((Real.log (riemannZeta (t : ℂ)).re / (t - 1) : ℝ) : ℂ) := by
  set r := (t - 1) / 2 with hr_def
  have hr_pos : 0 < r := by linarith
  let aS : ℕ → ℝ := fun n => Λ n / ((n : ℝ) * Real.log n)
  have haS_nn : ∀ n, 0 ≤ aS n := by
    intro n
    dsimp only [aS]
    by_cases hn : n = 0
    · subst hn; simp
    · exact div_nonneg vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, aS k) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1 / r, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsum_eq : ∑ k ∈ Icc 1 n, aS k = Sfun (n : ℝ) := by
      unfold Sfun
      simp [aS, Nat.floor_natCast]
    rw [hsum_eq, Real.norm_of_nonneg (Sfun_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have hlog := log_mul_rpow_neg_le hr_pos hn1
    have hmul := mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ n) r)
    rw [mul_assoc, ← Real.rpow_add (by linarith : (0 : ℝ) < n), neg_add_cancel,
      Real.rpow_zero, mul_one] at hmul
    exact le_trans (Sfun_le_log hn1) hmul
  have hLS := LSeries_eq_mul_integral_of_nonneg aS hr_pos.le (s := ((t - 1 : ℝ) : ℂ))
    (by simpa [hr_def] using (by linarith : r < t - 1)) hO haS_nn
  have hLS_lhs : LSeries (fun n => (aS n : ℂ)) ((t - 1 : ℝ) : ℂ) =
      ((Real.log (riemannZeta (t : ℂ)).re : ℝ) : ℂ) := by
    rw [log_riemannZeta_eq ht]
    unfold LSeries
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, if_neg hn, aS]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hpow_r : (n : ℝ) * (n : ℝ) ^ (t - 1) = (n : ℝ) ^ t := by
        rw [show (n : ℝ) ^ t = (n : ℝ) ^ (1 + (t - 1)) by congr 1; ring,
          Real.rpow_add hn_pos, Real.rpow_one]
      have hcpow : ((n : ℂ) ^ ((t - 1 : ℝ) : ℂ)) = (((n : ℝ) ^ (t - 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
      rw [hcpow, ← Complex.ofReal_div]
      congr 1
      rw [div_div]
      congr 1
      calc ((n : ℝ) * Real.log n) * (n : ℝ) ^ (t - 1)
          = ((n : ℝ) * (n : ℝ) ^ (t - 1)) * Real.log n := by ring
        _ = (n : ℝ) ^ t * Real.log n := by rw [hpow_r]
  have hLS_rhs : ∫ x in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊x⌋₊, (aS k : ℂ)) * (x : ℂ) ^ (-(((t - 1 : ℝ) : ℂ) + 1)) =
      mellinIoi 1 Sfun (t : ℂ) := by
    unfold mellinIoi Sfun
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have hexp : -(((t - 1 : ℝ) : ℂ) + 1) = -(t : ℂ) := by push_cast; ring
    rw [hexp, Complex.ofReal_sum]
  rw [hLS_lhs, hLS_rhs] at hLS
  have ht1 : ((t - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [Complex.ofReal_div]
  exact (eq_div_iff ht1).mpr (by rw [mul_comm]; exact hLS.symm)

private lemma L₁_ofReal {t : ℝ} (ht : 1 < t) :
    L₁ (t : ℂ) = Complex.log (riemannZeta₁ (t : ℂ)) := by
  unfold L₁
  have hS := mellin_Sfun_ofReal ht
  have hL : mellinIoi 1 (fun x => Real.log (Real.log x) + Real.eulerMascheroniConstant) (t : ℂ) =
      ((-Real.log (t - 1) / (t - 1) : ℝ) : ℂ) := by
    unfold mellinIoi
    have hcongr : ∫ x in Set.Ioi (1 : ℝ),
          ((Real.log (Real.log x) + Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-(t : ℂ)) =
        ∫ x in Set.Ioi (1 : ℝ),
          (((Real.log (Real.log x) + Real.eulerMascheroniConstant) * x ^ (-t) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_mul]
    rw [hcongr]
    have hofR : (∫ x in Set.Ioi (1 : ℝ),
          (((Real.log (Real.log x) + Real.eulerMascheroniConstant) * x ^ (-t) : ℝ) : ℂ)) =
        ((∫ x in Set.Ioi (1 : ℝ),
          (Real.log (Real.log x) + Real.eulerMascheroniConstant) * x ^ (-t) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hofR, integral_log_log_add_gamma ht]
  have hsplit : mellinIoi 1 (fun x => Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant) (t : ℂ) =
      mellinIoi 1 Sfun (t : ℂ) -
        mellinIoi 1 (fun x => Real.log (Real.log x) + Real.eulerMascheroniConstant) (t : ℂ) := by
    unfold mellinIoi
    rw [← MeasureTheory.integral_sub
      (integrableOn_mul_cpow_of_real (by norm_num) (integrableOn_Sfun_rpow ht) (by simp))
      (integrableOn_mul_cpow_of_real (by norm_num) (integrableOn_log_log_add_gamma ht) (by simp))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    push_cast
    ring
  rw [hsplit, hS, hL]
  have hlog_eq : ((t : ℂ) - 1) *
      (((Real.log (riemannZeta (t : ℂ)).re / (t - 1) : ℝ) : ℂ) -
        ((-Real.log (t - 1) / (t - 1) : ℝ) : ℂ)) =
      ((Real.log (riemannZeta₁ (t : ℂ)).re : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    have hlog := log_riemannZeta_eq_neg_log_sub_add_ofReal ht
    have ht1r : t - 1 ≠ 0 := by linarith
    field_simp [ht1r]
    linarith
  rw [hlog_eq]
  have hre_pos : 0 < (riemannZeta₁ (t : ℂ)).re := riemannZeta₁_re_pos_of_pos (by linarith)
  have him_zero : (riemannZeta₁ (t : ℂ)).im = 0 := riemannZeta₁_ofReal_im t
  have hzeta_real : riemannZeta₁ (t : ℂ) = ((riemannZeta₁ (t : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [him_zero]
  conv_rhs => rw [hzeta_real, ← Complex.ofReal_log hre_pos.le]

private lemma exp_L₁_eq_riemannZeta₁ {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (L₁ s) = riemannZeta₁ s := by
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconn : IsPreconnected U := (convex_halfSpace_re_gt 1).isPreconnected
  have h1 : AnalyticOnNhd ℂ (fun z => Complex.exp (L₁ z)) U :=
    (Complex.differentiable_exp.comp_differentiableOn L₁_differentiableOn).analyticOnNhd hUopen
  have h2 : AnalyticOnNhd ℂ riemannZeta₁ U :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hUopen
  have h2U : (2 : ℂ) ∈ U := by show (1 : ℝ) < (2 : ℂ).re; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), Complex.exp (L₁ z) = riemannZeta₁ z := by
    rw [Filter.frequently_iff]
    intro W hW
    rw [mem_nhdsWithin] at hW
    obtain ⟨V, hVopen, h2V, hVsub⟩ := hW
    obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp hVopen (2 : ℂ) h2V
    set t := 2 + ε / 2 with ht_def
    have ht_ne : (t : ℂ) ≠ (2 : ℂ) := by
      intro h
      have : t = 2 := Complex.ofReal_injective (by simpa using h)
      linarith
    have ht_ball : (t : ℂ) ∈ Metric.ball (2 : ℂ) ε := by
      rw [mem_ball_iff_norm, show (t : ℂ) - 2 = ((ε / 2 : ℝ) : ℂ) by rw [ht_def]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    refine ⟨(t : ℂ), hVsub ⟨hεball ht_ball, ht_ne⟩, ?_⟩
    rw [L₁_ofReal (by linarith), Complex.exp_log]
    have hre := riemannZeta₁_re_pos_of_pos (by linarith : 0 < t)
    intro h0
    rw [h0] at hre
    simp at hre
  exact h1.eqOn_of_preconnected_of_frequently_eq h2 hUconn h2U hfreq hs

private lemma deriv_L₁_eq {s : ℂ} (hs : 1 < s.re) :
    deriv L₁ s = deriv riemannZeta₁ s / riemannZeta₁ s := by
  have hev : (fun z => Complex.exp (L₁ z)) =ᶠ[𝓝 s] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact exp_L₁_eq_riemannZeta₁ hz
  have hdiff : DifferentiableAt ℂ L₁ s :=
    L₁_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hderiv : deriv (fun z => Complex.exp (L₁ z)) s = deriv riemannZeta₁ s := hev.deriv_eq
  have hchain : HasDerivAt (fun z => Complex.exp (L₁ z)) (Complex.exp (L₁ s) * deriv L₁ s) s :=
    hdiff.hasDerivAt.cexp
  rw [hchain.deriv, exp_L₁_eq_riemannZeta₁ hs] at hderiv
  have hne : riemannZeta₁ s ≠ 0 := by
    rw [← exp_L₁_eq_riemannZeta₁ hs]
    exact Complex.exp_ne_zero _
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hderiv)

private noncomputable def I_fun (s : ℂ) : ℂ :=
  mellinIoi 2 (fun x => (psifun x - x) / (x * Real.log x)) s

private lemma deriv_riemannZeta_div_eq {s : ℂ} (hs : 1 < s.re) :
    deriv riemannZeta s / riemannZeta s = -(s - 1)⁻¹ + deriv riemannZeta₁ s / riemannZeta₁ s := by
  have hs1 : s ≠ 1 := by
    intro h; subst h; simp at hs
  have hzeta_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hzeta1_ne : riemannZeta₁ s ≠ 0 := by
    rw [← exp_L₁_eq_riemannZeta₁ hs]
    exact Complex.exp_ne_zero _
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hrel : riemannZeta s = (s - 1)⁻¹ * riemannZeta₁ s := riemannZeta_eq_inv_sub_mul hs1
  have hder : deriv riemannZeta s =
      -((s - 1) ^ 2)⁻¹ * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s := by
    have hev : riemannZeta =ᶠ[𝓝 s] fun z => (z - 1)⁻¹ * riemannZeta₁ z := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      exact riemannZeta_eq_inv_sub_mul hz
    rw [hev.deriv_eq]
    have hinv : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-(1 / (s - 1) ^ 2)) s := by
      have h1 := ((hasDerivAt_id s).sub_const (1 : ℂ)).inv hsub
      exact h1.congr_deriv (by dsimp only [id_eq]; ring)
    have hmul : HasDerivAt (fun z : ℂ => (z - 1)⁻¹ * riemannZeta₁ z)
        (-(1 / (s - 1) ^ 2) * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s) s :=
      hinv.mul (differentiable_riemannZeta₁ s).hasDerivAt
    rw [hmul.deriv]
    ring
  rw [hder, hrel]
  field_simp [hsub, hzeta1_ne]

private lemma I_fun_hasDerivAt {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt I_fun
      ((1 / s) * (deriv riemannZeta₁ s / riemannZeta₁ s) + 1 / s -
        (1 - (2 : ℂ) ^ (1 - s)) / (s - 1)) s := by
  set u := (1 + s.re) / 2 with hu_def
  have hu1 : 1 < u := by linarith
  have hus : u < s.re := by linarith
  have hmd := mellinIoi_hasDerivAt (by norm_num : (1 : ℝ) ≤ 2) (integrableOn_psi_term_rpow hu1) hus
  refine hmd.congr_deriv ?_
  have hpsi_int : IntegrableOn (fun x : ℝ => (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Set.Ioi 2) := by
    set δ := (s.re - 1) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    have hreal : IntegrableOn (fun x : ℝ => psifun x * x ^ (-(s.re + 1))) (Set.Ioi 2) := by
      have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + δ) < -1)
        (by norm_num : (0 : ℝ) < 2)).const_mul (1 / δ)
      refine hdom.mono' (psifun_mono.measurable.aestronglyMeasurable.mul
        (aestronglyMeasurable_rpow_Ioi (by norm_num) _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 ≤ x := by linarith [Set.mem_Ioi.mp hx]
      have hx0 : 0 < x := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (psifun_nonneg x) (Real.rpow_nonneg hx0.le _))]
      have hlog := log_mul_rpow_neg_le hδ hx1
      have hmul := mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx0.le δ)
      rw [mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      calc psifun x * x ^ (-(s.re + 1))
          ≤ (x * Real.log x) * x ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right (psifun_le_mul_log hx1) (Real.rpow_nonneg hx0.le _)
        _ ≤ (x * ((1 / δ) * x ^ δ)) * x ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hx0.le)
              (Real.rpow_nonneg hx0.le _)
        _ = (1 / δ) * ((x ^ (1 : ℝ) * x ^ δ) * x ^ (-(s.re + 1))) := by
            rw [Real.rpow_one]; ring
        _ = (1 / δ) * x ^ (-(1 + δ)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
            congr 2; linarith
    exact integrableOn_mul_cpow_of_real (by norm_num) hreal (by simp)
  have hcongr : mellinIoi 2 (fun x => -((psifun x - x) / (x * Real.log x) * Real.log x)) s =
      (∫ x in Set.Ioi (2 : ℝ), (x : ℂ) ^ (-s)) -
        ∫ x in Set.Ioi (2 : ℝ), (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    unfold mellinIoi
    have hone_int : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.Ioi 2) :=
      integrableOn_Ioi_cpow_of_lt (by simpa using (by linarith : -s.re < -1)) (by norm_num)
    rw [← MeasureTheory.integral_sub hone_int hpsi_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith [Set.mem_Ioi.mp hx])).ne'
    have hdiv : -((psifun x - x) / (x * Real.log x) * Real.log x) = 1 - psifun x / x := by
      field_simp [hx0.ne', hlogx]
      ring
    dsimp only
    rw [hdiv]
    have hpow : (x : ℂ) ^ (-(s + 1)) = (x : ℂ)⁻¹ * (x : ℂ) ^ (-s) := by
      rw [show -(s + 1) = (-1 : ℂ) + (-s) by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'), Complex.cpow_neg_one]
    rw [hpow]
    push_cast
    ring
  rw [hcongr]
  -- Evaluate the first integral via LSeries_eq_mul_integral_of_nonneg Λ
  have hpsi_val : ∫ x in Set.Ioi (2 : ℝ), (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      -(1 / s) * (deriv riemannZeta s / riemannZeta s) := by
    have hIoi_eq : ∫ x in Set.Ioi (2 : ℝ), (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
        ∫ x in Set.Ioi (1 : ℝ), (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      have hunion : Set.Ioc (1 : ℝ) 2 ∪ Set.Ioi 2 = Set.Ioi 1 := by
        ext x
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro (⟨h1, _⟩ | h2) <;> linarith
        · intro h1
          by_cases h2 : x ≤ 2
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (by linarith)
      have hdisj : Disjoint (Set.Ioc (1 : ℝ) 2) (Set.Ioi 2) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
      have hzero_ae : (fun x : ℝ => (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1))) =ᵐ[volume.restrict (Set.Ioc 1 2)] 0 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hfl : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [hx.1])).mpr
          ⟨by norm_num; linarith [hx.1], by norm_num; exact hx.2⟩
        simp [psifun, hfl]
      have hzero_int : IntegrableOn (fun x : ℝ => (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1))) (Set.Ioc 1 2) :=
        (integrable_zero _ _ _).congr hzero_ae.symm
      have hzero : ∫ x in Set.Ioc (1 : ℝ) 2, (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1)) = 0 := by
        rw [integral_congr_ae hzero_ae]
        simp
      have hadd := setIntegral_union hdisj measurableSet_Ioi hzero_int hpsi_int
      rw [hunion, hzero, zero_add] at hadd
      exact hadd.symm
    rw [hIoi_eq]
    set δ := (s.re - 1) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, Λ k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 + δ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1 / δ, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hsum_eq : ∑ k ∈ Icc 1 n, Λ k = psifun (n : ℝ) := by
        unfold psifun; simp [Nat.floor_natCast]
      rw [hsum_eq, Real.norm_of_nonneg (psifun_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
      have hlog := log_mul_rpow_neg_le hδ hn1
      have hmul := mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hn0.le δ)
      rw [mul_assoc, ← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      calc psifun (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := psifun_le_mul_log hn1
        _ ≤ (n : ℝ) * ((1 / δ) * (n : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hmul hn0.le
        _ = (1 / δ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ δ) := by rw [Real.rpow_one]; ring
        _ = (1 / δ) * (n : ℝ) ^ (1 + δ) := by rw [Real.rpow_add hn0]
    have hLS := LSeries_eq_mul_integral_of_nonneg Λ (by linarith : (0 : ℝ) ≤ 1 + δ)
      (by linarith : 1 + δ < s.re) hO (fun _ => vonMangoldt_nonneg)
    have hvon := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
    have hLS_eq : LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
      simpa using hvon
    rw [hLS_eq] at hLS
    have hint_eq : ∫ x in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊x⌋₊, (Λ k : ℂ)) * (x : ℂ) ^ (-(s + 1)) =
        ∫ x in Set.Ioi (1 : ℝ), (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp [psifun, Complex.ofReal_sum]
    rw [hint_eq] at hLS
    have hs0 : s ≠ 0 := by
      intro h; subst h; norm_num at hs
    have hdiv : ∫ x in Set.Ioi (1 : ℝ), (psifun x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
        (-deriv riemannZeta s / riemannZeta s) / s :=
      (eq_div_iff hs0).mpr (by rw [mul_comm]; exact hLS.symm)
    rw [hdiv]
    ring
  -- Evaluate the second integral: ∫_2^∞ x^(-s) = 2^(1 - s) / (s - 1)
  have hone_val : ∫ x in Set.Ioi (2 : ℝ), (x : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) / (s - 1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using (by linarith : -s.re < -1)) (by norm_num)]
    have hexp : -s + 1 = 1 - s := by ring
    rw [hexp]
    have hden : -(1 - s) = s - 1 := by ring
    rw [neg_div, ← div_neg, hden]
    simp
  rw [hpsi_val, hone_val, deriv_riemannZeta_div_eq hs]
  have hs0 : s ≠ 0 := by intro h; subst h; norm_num at hs
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := sub_eq_zero.mp h
    subst this; norm_num at hs
  field_simp [hs0, hs1]
  ring

private lemma mellin_gfun_eq {s : ℂ} (hs : 1 < s.re) :
    mellinIoi 13 gfun s = H_holo s - L₁ s / (s - 1) + I_fun s := by
  set u := (1 + s.re) / 2 with hu_def
  have hu1 : 1 < u := by linarith
  have hus : u ≤ s.re := by linarith
  have h1 : IntegrableOn (fun x : ℝ => ((8 / Real.sqrt x : ℝ) : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 13) := by
    have hr : IntegrableOn (fun x : ℝ => (8 / Real.sqrt x) * x ^ (-u)) (Set.Ioi 13) := by
      have hpow : IntegrableOn (fun x : ℝ => 8 * x ^ (-(u + 1 / 2))) (Set.Ioi 13) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(u + 1 / 2) < -1)
          (by norm_num : (0 : ℝ) < 13)).const_mul 8
      refine hpow.congr_fun (fun x hx => ?_) measurableSet_Ioi
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      dsimp only
      have hsq : (8 : ℝ) / Real.sqrt x = 8 * x ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hx0.le, div_eq_mul_inv]
      rw [hsq, mul_assoc, ← Real.rpow_add hx0]
      congr 2; ring
    exact integrableOn_mul_cpow_of_real (by norm_num) hr hus
  have h2_Ioi1 : IntegrableOn
      (fun x : ℝ => ((Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s))
      (Set.Ioi 1) := by
    have hr : IntegrableOn
        (fun x : ℝ => (Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant) * x ^ (-u))
        (Set.Ioi 1) := by
      refine ((integrableOn_Sfun_rpow hu1).sub (integrableOn_log_log_add_gamma hu1)).congr_fun
        (fun x _ => ?_) measurableSet_Ioi
      dsimp only [Pi.sub_apply]; ring
    exact integrableOn_mul_cpow_of_real (by norm_num) hr hus
  have h3_Ioi2 : IntegrableOn
      (fun x : ℝ => (((psifun x - x) / (x * Real.log x) : ℝ) : ℂ) * (x : ℂ) ^ (-s)) (Set.Ioi 2) :=
    integrableOn_mul_cpow_of_real (by norm_num) (integrableOn_psi_term_rpow hu1) hus
  have hsplit_g : mellinIoi 13 gfun s =
      (∫ x in Set.Ioi (13 : ℝ), ((8 / Real.sqrt x : ℝ) : ℂ) * (x : ℂ) ^ (-s)) -
      (∫ x in Set.Ioi (13 : ℝ),
        ((Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s)) +
      (∫ x in Set.Ioi (13 : ℝ),
        (((psifun x - x) / (x * Real.log x) : ℝ) : ℂ) * (x : ℂ) ^ (-s)) := by
    unfold mellinIoi
    have h2_13 := h2_Ioi1.mono_set (Set.Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 13))
    have h3_13 := h3_Ioi2.mono_set (Set.Ioi_subset_Ioi (by norm_num : (2 : ℝ) ≤ 13))
    have h12 : IntegrableOn (fun x : ℝ =>
        ((8 / Real.sqrt x : ℝ) : ℂ) * (x : ℂ) ^ (-s) -
        ((Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s))
        (Set.Ioi 13) := h1.sub h2_13
    rw [← MeasureTheory.integral_sub h1 h2_13, ← MeasureTheory.integral_add h12 h3_13]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    unfold gfun
    push_cast
    ring
  rw [hsplit_g]
  -- Term 1: ∫_{13}^∞ (8 / √x) x^(-s) dx = 8 * 13^(1/2 - s) / (s - 1/2)
  have hterm1 : ∫ x in Set.Ioi (13 : ℝ), ((8 / Real.sqrt x : ℝ) : ℂ) * (x : ℂ) ^ (-s) =
      8 * (13 : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) := by
    have hcongr : ∫ x in Set.Ioi (13 : ℝ), ((8 / Real.sqrt x : ℝ) : ℂ) * (x : ℂ) ^ (-s) =
        8 * ∫ x in Set.Ioi (13 : ℝ), (x : ℂ) ^ (-(s + 1 / 2)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hsq : ((Real.sqrt x : ℝ) : ℂ)⁻¹ = (x : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Real.rpow_neg hx0.le,
          Complex.ofReal_cpow hx0.le]
        push_cast
        rfl
      rw [show -(s + 1 / 2) = -(1 / 2 : ℂ) + (-s) by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
      push_cast
      rw [div_eq_mul_inv, hsq]
      ring
    rw [hcongr, integral_Ioi_cpow_of_lt (by
      simp only [Complex.neg_re, Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith) (by norm_num)]
    have h1' : -(s + 1 / 2) + 1 = (1 / 2 : ℂ) - s := by ring
    have h2' : -((1 / 2 : ℂ) - s) = s - 1 / 2 := by ring
    rw [h1', neg_div, ← div_neg, h2', mul_div_assoc]
    simp
  -- Term 2: Ioi 1 = Ioc 1 13 ∪ Ioi 13
  have hterm2 : ∫ x in Set.Ioi (13 : ℝ),
        ((Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s) =
      L₁ s / (s - 1) - ∫ x in Set.Ioc (1 : ℝ) 13,
        ((Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s) := by
    have hunion : Set.Ioc (1 : ℝ) 13 ∪ Set.Ioi 13 = Set.Ioi 1 := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h2) <;> linarith
      · intro h1
        by_cases h2 : x ≤ 13
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (by linarith)
    have hdisj : Disjoint (Set.Ioc (1 : ℝ) 13) (Set.Ioi 13) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    have hadd := setIntegral_union hdisj measurableSet_Ioi
      (h2_Ioi1.mono_set Set.Ioc_subset_Ioi_self)
      (h2_Ioi1.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
    rw [hunion] at hadd
    have hs1 : s - 1 ≠ 0 := by
      intro h; have : s = 1 := sub_eq_zero.mp h; subst this; norm_num at hs
    have hL₁_div : L₁ s / (s - 1) =
        ∫ x in Set.Ioi (1 : ℝ),
          ((Sfun x - Real.log (Real.log x) - Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) ^ (-s) := by
      unfold L₁ mellinIoi
      exact mul_div_cancel_left₀ _ hs1
    rw [hL₁_div, hadd]
    ring
  -- Term 3: Ioi 2 = Ioc 2 13 ∪ Ioi 13
  have hterm3 : ∫ x in Set.Ioi (13 : ℝ),
        (((psifun x - x) / (x * Real.log x) : ℝ) : ℂ) * (x : ℂ) ^ (-s) =
      I_fun s - ∫ x in Set.Ioc (2 : ℝ) 13,
        (((psifun x - x) / (x * Real.log x) : ℝ) : ℂ) * (x : ℂ) ^ (-s) := by
    have hunion : Set.Ioc (2 : ℝ) 13 ∪ Set.Ioi 13 = Set.Ioi 2 := by
      ext x
      simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro (⟨h1, _⟩ | h2) <;> linarith
      · intro h1
        by_cases h2 : x ≤ 13
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (by linarith)
    have hdisj : Disjoint (Set.Ioc (2 : ℝ) 13) (Set.Ioi 13) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2
    have hadd := setIntegral_union hdisj measurableSet_Ioi
      (h3_Ioi2.mono_set Set.Ioc_subset_Ioi_self)
      (h3_Ioi2.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
    rw [hunion] at hadd
    unfold I_fun mellinIoi
    rw [hadd]
    ring
  rw [hterm1, hterm2, hterm3]
  unfold H_holo
  ring

/- ### Section 5: Holomorphic antiderivative on convex open sets and Landau's theorem on `{1/2 < Re s}` -/

private noncomputable def qfun (w : ℂ) : ℂ :=
  if w = 1 then Complex.log 2 else (1 - (2 : ℂ) ^ (1 - w)) / (w - 1)

private lemma qfun_differentiable : Differentiable ℂ qfun := by
  rw [← differentiableOn_univ, ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ))]
  constructor
  · have hnum : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - w)) (Set.univ \ {1}) :=
      ((differentiable_const (1 : ℂ)).sub
        (Differentiable.const_cpow (by fun_prop) (Or.inl (by norm_num)))).differentiableOn
    have hden : DifferentiableOn ℂ (fun w : ℂ => w - (1 : ℂ)) (Set.univ \ {1}) := by fun_prop
    refine (hnum.div hden (fun w hw => sub_ne_zero.mpr hw.2)).congr fun w hw => ?_
    simp only [qfun, if_neg (Set.mem_singleton_iff.not.mp hw.2), Pi.div_apply]
  · have hd : HasDerivAt (fun w : ℂ => (1 : ℂ) - (2 : ℂ) ^ (1 - w)) (Complex.log 2) 1 := by
      have h1 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) 1 := by
        simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
      have h2 := h1.const_cpow (c := (2 : ℂ)) (Or.inl (by norm_num))
      have h3 := h2.const_sub (1 : ℂ)
      exact h3.congr_deriv (by rw [sub_self, Complex.cpow_zero]; ring)
    rw [hasDerivAt_iff_tendsto_slope] at hd
    rw [continuousAt_iff_punctured_nhds]
    have hval1 : qfun 1 = Complex.log 2 := by simp [qfun]
    rw [hval1]
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw1 : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw
    simp only [slope_def_field, qfun, if_neg hw1, sub_self, Complex.cpow_zero, sub_zero]

private lemma convex_holomorphic_antideriv {U : Set ℂ} (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) :
    ∃ H : ℂ → ℂ, H z₀ = 0 ∧ ∀ s ∈ U, HasDerivAt H (h s) s := by
  let H : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, (z - z₀) * h (z₀ + (t : ℂ) * (z - z₀))
  refine ⟨H, by simp [H], fun s hs => ?_⟩
  obtain ⟨r', hr'_pos, hball'⟩ := Metric.isOpen_iff.mp hUopen s hs
  set r := r' / 2 with hr_def
  have hr_pos : 0 < r := by positivity
  have hcb : Metric.closedBall s r ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith : r < r')).trans hball'
  have hseg : ∀ z ∈ Metric.closedBall s r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      z₀ + (t : ℂ) * (z - z₀) ∈ U := by
    intro z hz t ht
    have hcomb : (1 - t) • z₀ + t • z ∈ U :=
      hUconv hz₀ (hcb hz) (by linarith [ht.2]) ht.1 (by ring)
    convert hcomb using 1
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hh_cont : ContinuousOn h U := hh.continuousOn
  have hh'_diff : DifferentiableOn ℂ (deriv h) U :=
    (hh.analyticOnNhd hUopen).deriv.differentiableOn
  have hh'_cont : ContinuousOn (deriv h) U := hh'_diff.continuousOn
  let F : ℂ → ℝ → ℂ := fun z t => (z - z₀) * h (z₀ + (t : ℂ) * (z - z₀))
  let F' : ℂ → ℝ → ℂ := fun z t =>
    h (z₀ + (t : ℂ) * (z - z₀)) + (z - z₀) * (t : ℂ) * deriv h (z₀ + (t : ℂ) * (z - z₀))
  -- Compactness bound for ‖F' z t‖ on closedBall s r × Icc 0 1
  let K : Set (ℂ × ℝ) := Metric.closedBall s r ×ˢ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall s r).prod isCompact_Icc
  have hg_cont : Continuous (fun p : ℂ × ℝ => z₀ + (p.2 : ℂ) * (p.1 - z₀)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
      (continuous_fst.sub continuous_const))
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) K := by
    have hmaps : Set.MapsTo (fun p : ℂ × ℝ => z₀ + (p.2 : ℂ) * (p.1 - z₀)) K U :=
      fun p hp => hseg p.1 hp.1 p.2 hp.2
    have h1 := hh_cont.comp hg_cont.continuousOn hmaps
    have h2 := hh'_cont.comp hg_cont.continuousOn hmaps
    exact h1.add (((continuous_fst.sub continuous_const).continuousOn.mul
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn).mul h2)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont
  have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (s := Metric.ball s r) (Metric.ball_mem_nhds s hr_pos) (F := F) (F' := F')
    (bound := fun _ => M)
    (by
      filter_upwards [Metric.ball_mem_nhds s hr_pos] with z hz
      have hcont_z : ContinuousOn (F z) (Set.Icc 0 1) := by
        have hmaps : Set.MapsTo (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) (Set.Icc 0 1) U :=
          fun t ht => hseg z (Metric.ball_subset_closedBall hz) t ht
        have hline : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (z - z₀)) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact continuousOn_const.mul (hh_cont.comp hline.continuousOn hmaps)
      rw [Set.uIoc_of_le zero_le_one]
      exact (hcont_z.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      have hcont_s : ContinuousOn (F s) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hmaps : Set.MapsTo (fun t : ℝ => z₀ + (t : ℂ) * (s - z₀)) (Set.Icc 0 1) U :=
          fun t ht => hseg s (Metric.mem_closedBall_self hr_pos.le) t ht
        have hline : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (s - z₀)) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact continuousOn_const.mul (hh_cont.comp hline.continuousOn hmaps)
      exact hcont_s.intervalIntegrable)
    (by
      have hcont_s' : ContinuousOn (F' s) (Set.Icc 0 1) := by
        have hmaps : Set.MapsTo (fun t : ℝ => z₀ + (t : ℂ) * (s - z₀)) (Set.Icc 0 1) U :=
          fun t ht => hseg s (Metric.mem_closedBall_self hr_pos.le) t ht
        have hline : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (s - z₀)) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (hh_cont.comp hline.continuousOn hmaps).add
          ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
            (hh'_cont.comp hline.continuousOn hmaps))
      rw [Set.uIoc_of_le zero_le_one]
      exact (hcont_s'.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (by
      rw [Set.uIoc_of_le zero_le_one]
      exact Filter.Eventually.of_forall fun t ht z hz =>
        hM (z, t) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (by
      rw [Set.uIoc_of_le zero_le_one]
      refine Filter.Eventually.of_forall fun t ht z hz => ?_
      have hpt : z₀ + (t : ℂ) * (z - z₀) ∈ U :=
        hseg z (Metric.ball_subset_closedBall hz) t (Set.Ioc_subset_Icc_self ht)
      have hh_d : HasDerivAt h (deriv h (z₀ + (t : ℂ) * (z - z₀))) (z₀ + (t : ℂ) * (z - z₀)) :=
        (hh.differentiableAt (hUopen.mem_nhds hpt)).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => z₀ + (t : ℂ) * (w - z₀)) (t : ℂ) z := by
        have h1 : HasDerivAt (fun w : ℂ => w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
        have h2 := (h1.const_mul (t : ℂ)).const_add z₀
        exact h2.congr_deriv (by ring)
      have hcomp := hh_d.comp z hlin
      have hprod := ((hasDerivAt_id z).sub_const z₀).mul hcomp
      exact hprod.congr_deriv (by dsimp only [F', Function.comp_apply, id_eq]; ring))
  -- Evaluate ∫_0^1 F' s t dt = h s by FTC on φ t = t * h (z₀ + t * (s - z₀))
  refine hdiff_int.2.congr_deriv ?_
  let φ : ℝ → ℂ := fun t => (t : ℂ) * h (z₀ + (t : ℂ) * (s - z₀))
  have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (F' s t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpt : z₀ + (t : ℂ) * (s - z₀) ∈ U :=
      hseg s (Metric.mem_closedBall_self hr_pos.le) t ht
    have hh_d : HasDerivAt h (deriv h (z₀ + (t : ℂ) * (s - z₀))) (z₀ + (t : ℂ) * (s - z₀)) :=
      (hh.differentiableAt (hUopen.mem_nhds hpt)).hasDerivAt
    have hofR : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t :=
      (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun x : ℝ => z₀ + (x : ℂ) * (s - z₀)) (s - z₀) t := by
      have h1 := (hofR.mul_const (s - z₀)).const_add z₀
      exact h1.congr_deriv (by ring)
    have hcomp := hh_d.comp t hlin
    have hprod := hofR.mul hcomp
    exact hprod.congr_deriv (by dsimp only [F', Function.comp_apply]; ring)
  have hF'_int : IntervalIntegrable (F' s) volume 0 1 := by
    have hcont : ContinuousOn (F' s) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hmaps : Set.MapsTo (fun t : ℝ => z₀ + (t : ℂ) * (s - z₀)) (Set.Icc 0 1) U :=
        fun t ht => hseg s (Metric.mem_closedBall_self hr_pos.le) t ht
      have hline : Continuous (fun t : ℝ => z₀ + (t : ℂ) * (s - z₀)) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (hh_cont.comp hline.continuousOn hmaps).add
        ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
          (hh'_cont.comp hline.continuousOn hmaps))
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hF'_int]
  simp [φ]

private lemma gfun_mellin_differentiableOn_half
    (hRobin : ∀ n > 5040,
      (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    DifferentiableOn ℂ (mellinIoi 13 gfun) {z : ℂ | 1 / 2 < z.re} := by
  have hint_half : ∀ u : ℝ, 1 / 2 < u → IntegrableOn (fun x => gfun x * x ^ (-u)) (Set.Ioi 13) := by
    refine landau_nonneg_mellin (a := 13) (s₀ := 1 / 2) (by norm_num) (by norm_num)
      gfun_aestronglyMeasurable
      (fun x hx => gfun_nonneg hRobin (Set.mem_Ioi.mp hx).le)
      (fun u hu => integrableOn_gfun_rpow hu) ?_
    intro b hb_gt hb_le
    -- Build an open convex rectangle U around [b, 2] where Re (riemannZeta₁ z) > 0
    let K : Set ℂ := (fun t : ℝ => (t : ℂ)) '' Set.Icc b 2
    have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
    let W : Set ℂ := {z : ℂ | 0 < (riemannZeta₁ z).re}
    have hW_open : IsOpen W :=
      isOpen_lt continuous_const (Complex.continuous_re.comp differentiable_riemannZeta₁.continuous)
    have hK_sub : K ⊆ W := by
      rintro z ⟨t, ht, rfl⟩
      exact riemannZeta₁_re_pos_of_pos (by linarith [ht.1])
    obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hW_open hK_sub
    set δ := min (δ₀ / 2) ((b - 1 / 2) / 2) with hδ_def
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    let U : Set ℂ := {z : ℂ | b - δ < z.re ∧ z.re < 2 + δ ∧ |z.im| < δ}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
    have hUconv : Convex ℝ U := by
      intro x hx y hy a c ha hc hac
      have hre : (a • x + c • y).re = a * x.re + c * y.re := by simp
      have him : (a • x + c • y).im = a * x.im + c * y.im := by simp
      refine ⟨?_, ?_, ?_⟩
      · rw [hre]
        have hx1 : b - δ < x.re := hx.1
        have hy1 : b - δ < y.re := hy.1
        have hmul : a * (b - δ) + c * (b - δ) = b - δ := by rw [← add_mul, hac, one_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hac; subst hac; simpa using hy1
        · nlinarith [mul_lt_mul_of_pos_left hx1 ha', mul_le_mul_of_nonneg_left hy1.le hc]
      · rw [hre]
        have hx2 : x.re < 2 + δ := hx.2.1
        have hy2 : y.re < 2 + δ := hy.2.1
        have hmul : a * (2 + δ) + c * (2 + δ) = 2 + δ := by rw [← add_mul, hac, one_mul]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hac; subst hac; simpa using hy2
        · nlinarith [mul_lt_mul_of_pos_left hx2 ha', mul_le_mul_of_nonneg_left hy2.le hc]
      · rw [him]
        have hx3 : |x.im| < δ := hx.2.2
        have hy3 : |y.im| < δ := hy.2.2
        calc |a * x.im + c * y.im|
            ≤ |a * x.im| + |c * y.im| := abs_add_le _ _
          _ = a * |x.im| + c * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
          _ < a * δ + c * δ := by
              rcases eq_or_lt_of_le ha with rfl | ha'
              · simp at hac; subst hac; simpa using hy3
              · nlinarith [mul_lt_mul_of_pos_left hx3 ha', mul_le_mul_of_nonneg_left hy3.le hc]
          _ = δ := by rw [← add_mul, hac, one_mul]
    have hU_mem : ∀ t : ℝ, b ≤ t → t ≤ 2 → (t : ℂ) ∈ U := by
      intro t ht1 ht2
      refine ⟨?_, ?_, ?_⟩ <;> simp [hδ_pos] <;> linarith
    have hU_re : ∀ z ∈ U, 1 / 2 < z.re := by
      intro z hz
      have hδ2 : δ ≤ (b - 1 / 2) / 2 := min_le_right _ _
      linarith [hz.1]
    have hU_zeta_re : ∀ z ∈ U, 0 < (riemannZeta₁ z).re := by
      intro z hz
      apply hthick
      rw [Metric.mem_thickening_iff]
      set t₀ := max b (min 2 z.re) with ht₀_def
      have ht₀_mem : t₀ ∈ Set.Icc b 2 := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      refine ⟨(t₀ : ℂ), ⟨t₀, ht₀_mem, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hre_dist : |z.re - t₀| < δ := by
        rw [abs_lt]
        have h1 : b - δ < z.re := hz.1
        have h2 : z.re < 2 + δ := hz.2.1
        by_cases hlow : z.re < b
        · have ht0 : t₀ = b := by
            rw [ht₀_def, min_eq_right (by linarith), max_eq_left hlow.le]
          rw [ht0]; constructor <;> linarith
        · push Not at hlow
          by_cases hhigh : 2 < z.re
          · have ht0 : t₀ = 2 := by
              rw [ht₀_def, min_eq_left hhigh.le, max_eq_right (by linarith)]
            rw [ht0]; constructor <;> linarith
          · push Not at hhigh
            have ht0 : t₀ = z.re := by
              rw [ht₀_def, min_eq_right hhigh, max_eq_right hlow]
            rw [ht0, sub_self]; constructor <;> linarith
      have him_dist : |z.im| < δ := hz.2.2
      have hδ1 : δ ≤ δ₀ / 2 := min_le_left _ _
      have hnorm : ‖z - (t₀ : ℂ)‖ ≤ |z.re - t₀| + |z.im| := by
        calc ‖z - (t₀ : ℂ)‖ ≤ |(z - (t₀ : ℂ)).re| + |(z - (t₀ : ℂ)).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ = |z.re - t₀| + |z.im| := by simp
      linarith
    have hU_zeta_ne : ∀ z ∈ U, riemannZeta₁ z ≠ 0 := by
      intro z hz h0
      have := hU_zeta_re z hz
      rw [h0] at this; simp at this
    -- Define L_ext on U: removable singularity at 1 of log(riemannZeta₁ z) / (z - 1)
    let L_ext : ℂ → ℂ := fun z =>
      if z = 1 then (Real.eulerMascheroniConstant : ℂ) else Complex.log (riemannZeta₁ z) / (z - 1)
    have hL_ext_diff : DifferentiableOn ℂ L_ext U := by
      have h1U : (1 : ℂ) ∈ U := hU_mem 1 hb_le (by norm_num)
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hUopen.mem_nhds h1U)]
      constructor
      · have hlog_diff : DifferentiableOn ℂ (fun z => Complex.log (riemannZeta₁ z)) (U \ {1}) := by
          intro z hz
          have hslit : riemannZeta₁ z ∈ Complex.slitPlane := Or.inl (hU_zeta_re z hz.1)
          exact ((Complex.hasDerivAt_log hslit).comp z
            (differentiable_riemannZeta₁ z).hasDerivAt).differentiableAt.differentiableWithinAt
        have hden : DifferentiableOn ℂ (fun z : ℂ => z - 1) (U \ {1}) := by fun_prop
        refine (hlog_diff.div hden (fun z hz => sub_ne_zero.mpr hz.2)).congr fun z hz => ?_
        simp only [L_ext, if_neg (Set.mem_singleton_iff.not.mp hz.2), Pi.div_apply]
      · have hlog_d1 : HasDerivAt (fun z => Complex.log (riemannZeta₁ z))
            (Real.eulerMascheroniConstant : ℂ) 1 := by
          have hslit : riemannZeta₁ 1 ∈ Complex.slitPlane := Or.inl (by simp)
          have hcomp := (Complex.hasDerivAt_log hslit).comp (1 : ℂ)
            (differentiable_riemannZeta₁ 1).hasDerivAt
          exact hcomp.congr_deriv (by rw [riemannZeta₁_one, deriv_riemannZeta₁_one]; simp)
        rw [hasDerivAt_iff_tendsto_slope] at hlog_d1
        rw [continuousAt_iff_punctured_nhds]
        have hval1 : L_ext 1 = (Real.eulerMascheroniConstant : ℂ) := by simp [L_ext]
        rw [hval1]
        refine hlog_d1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz1 : z ≠ 1 := Set.mem_compl_singleton_iff.mp hz
        simp only [slope_def_field, L_ext, if_neg hz1, riemannZeta₁_one, Complex.log_one, sub_zero]
    -- Define I'_ext on U and take its holomorphic antiderivative anchored at 2
    let I'_ext : ℂ → ℂ := fun z =>
      (1 / z) * (deriv riemannZeta₁ z / riemannZeta₁ z) + 1 / z - qfun z
    have hI'_diff : DifferentiableOn ℂ I'_ext U := by
      have hz_ne : ∀ z ∈ U, z ≠ 0 := fun z hz h0 => by
        have := hU_re z hz; rw [h0] at this; norm_num at this
      have h1 : DifferentiableOn ℂ (fun z : ℂ => 1 / z) U :=
        (differentiableOn_const (1 : ℂ)).div differentiableOn_id hz_ne
      have h2 : DifferentiableOn ℂ (fun z : ℂ => deriv riemannZeta₁ z / riemannZeta₁ z) U :=
        ((differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn.mono
          (Set.subset_univ U)).div differentiable_riemannZeta₁.differentiableOn hU_zeta_ne
      exact ((h1.mul h2).add h1).sub qfun_differentiable.differentiableOn
    have h2U : (2 : ℂ) ∈ U := hU_mem 2 (by linarith) le_rfl
    obtain ⟨I_ant, hI_ant2, hI_ant_deriv⟩ := convex_holomorphic_antideriv hUopen hUconv h2U hI'_diff
    let I_ext : ℂ → ℂ := fun z => I_ant z + I_fun 2
    have hI_ext_diff : DifferentiableOn ℂ I_ext U :=
      fun z hz => ((hI_ant_deriv z hz).differentiableAt.add_const _).differentiableWithinAt
    -- On V = U ∩ {1 < Re z}, I_ext and I_fun have the same derivative and agree at 2
    have hI_eq_on : ∀ t : ℝ, 1 < t → t ≤ 2 → I_ext (t : ℂ) = I_fun (t : ℂ) := by
      let V : Set ℂ := U ∩ {z : ℂ | 1 < z.re}
      have hVopen : IsOpen V := hUopen.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hVconn : IsPreconnected V := (hUconv.inter (convex_halfSpace_re_gt 1)).isPreconnected
      have h2V : (2 : ℂ) ∈ V := ⟨h2U, by show (1 : ℝ) < (2 : ℂ).re; norm_num⟩
      have hdiff_sub : DifferentiableOn ℂ (fun z => I_ext z - I_fun z) V := by
        intro z hz
        exact ((hI_ant_deriv z hz.1).add_const (I_fun 2) |>.sub
          (I_fun_hasDerivAt hz.2)).differentiableAt.differentiableWithinAt
      have hderiv_zero : V.EqOn (deriv (fun z => I_ext z - I_fun z)) 0 := by
        intro z hz
        have hd : HasDerivAt (fun w => I_ext w - I_fun w)
            (I'_ext z - ((1 / z) * (deriv riemannZeta₁ z / riemannZeta₁ z) + 1 / z -
              (1 - (2 : ℂ) ^ (1 - z)) / (z - 1))) z :=
          ((hI_ant_deriv z hz.1).add_const (I_fun 2)).sub (I_fun_hasDerivAt hz.2)
        rw [hd.deriv]
        have hz1 : z ≠ 1 := by intro h; subst h; exact absurd hz.2 (by norm_num)
        simp only [I'_ext, qfun, if_neg hz1, Pi.zero_apply]
        ring
      intro t ht1 ht2
      have htV : (t : ℂ) ∈ V := ⟨hU_mem t (by linarith) ht2, by simpa using ht1⟩
      have hconst := hVopen.is_const_of_deriv_eq_zero hVconn hdiff_sub hderiv_zero htV h2V
      have h2zero : I_ext 2 - I_fun 2 = 0 := by simp [I_ext, hI_ant2]
      exact sub_eq_zero.mp (hconst.trans h2zero)
    -- Assemble F = H_holo - L_ext + I_ext on U
    let F : ℂ → ℂ := fun z => H_holo z - L_ext z + I_ext z
    refine ⟨U, F, hUopen, hUconv, hU_mem, ?_, ?_⟩
    · exact ((H_holo_differentiableOn.mono hU_re).sub hL_ext_diff).add hI_ext_diff
    · intro t ht1 ht2
      rw [mellin_gfun_eq (by simpa using ht1)]
      have htne1 : (t : ℂ) ≠ 1 := by
        intro h
        have : t = 1 := Complex.ofReal_injective (by simpa using h)
        linarith
      dsimp only [F]
      rw [hI_eq_on t ht1 ht2]
      simp only [L_ext, if_neg htne1, L₁_ofReal ht1]
  intro z hz
  set u := (1 / 2 + z.re) / 2 with hu_def
  have hu1 : 1 / 2 < u := by linarith [show 1 / 2 < z.re from hz]
  have huz : u < z.re := by linarith [show 1 / 2 < z.re from hz]
  exact (mellinIoi_hasDerivAt (by norm_num) (hint_half u hu1) huz).differentiableAt.differentiableWithinAt

/- ### Section 6: Double-derivative algebraic identity and order-of-vanishing contradiction -/

private noncomputable def Kfun (s : ℂ) : ℂ :=
  (s - 1) ^ 2 * (deriv (mellinIoi 13 gfun) s - deriv H_holo s) -
    (s - 1) ^ 2 / s + (s - 1) * (1 - (2 : ℂ) ^ (1 - s))

private lemma Kfun_eq_on_gt_one {s : ℂ} (hs : 1 < s.re) :
    Kfun s = L₁ s - ((s - 1) / s) * (deriv riemannZeta₁ s / riemannZeta₁ s) := by
  have hopen1 : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hs1 : s - 1 ≠ 0 := by
    intro h; have : s = 1 := sub_eq_zero.mp h; subst this; norm_num at hs
  have hs0 : s ≠ 0 := by intro h; subst h; norm_num at hs
  have hev : mellinIoi 13 gfun =ᶠ[𝓝 s] fun z => H_holo z - L₁ z / (z - 1) + I_fun z := by
    filter_upwards [hopen1] with z hz
    exact mellin_gfun_eq hz
  have hH_d : DifferentiableAt ℂ H_holo s :=
    (H_holo_differentiableOn.mono fun z (hz : 1 < z.re) =>
      show (1 / 2 : ℝ) < z.re by linarith).differentiableAt hopen1
  have hL₁_d : DifferentiableAt ℂ L₁ s := L₁_differentiableOn.differentiableAt hopen1
  have hdiv_d : HasDerivAt (fun z => L₁ z / (z - 1))
      ((deriv L₁ s * (s - 1) - L₁ s * 1) / (s - 1) ^ 2) s :=
    hL₁_d.hasDerivAt.div ((hasDerivAt_id s).sub_const 1) hs1
  have hI_d := I_fun_hasDerivAt hs
  have hG_d : deriv (mellinIoi 13 gfun) s =
      deriv H_holo s - (deriv L₁ s * (s - 1) - L₁ s * 1) / (s - 1) ^ 2 +
        ((1 / s) * (deriv riemannZeta₁ s / riemannZeta₁ s) + 1 / s -
          (1 - (2 : ℂ) ^ (1 - s)) / (s - 1)) := by
    rw [hev.deriv_eq]
    exact ((hH_d.hasDerivAt.sub hdiv_d).add hI_d).deriv
  unfold Kfun
  rw [hG_d, deriv_L₁_eq hs]
  field_simp [hs0, hs1]
  ring

private lemma Kfun_deriv_identity_gt_one {s : ℂ} (hs : 1 < s.re) :
    s ^ 2 * (riemannZeta₁ s) ^ 2 * deriv Kfun s =
      (s ^ 2 - 1) * riemannZeta₁ s * deriv riemannZeta₁ s -
        s * (s - 1) * (deriv (deriv riemannZeta₁) s * riemannZeta₁ s - (deriv riemannZeta₁ s) ^ 2) := by
  have hopen1 : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hs0 : s ≠ 0 := by intro h; subst h; norm_num at hs
  have hz_ne : riemannZeta₁ s ≠ 0 := by
    rw [← exp_L₁_eq_riemannZeta₁ hs]
    exact Complex.exp_ne_zero _
  have hev : Kfun =ᶠ[𝓝 s] fun z => L₁ z - ((z - 1) / z) * (deriv riemannZeta₁ z / riemannZeta₁ z) := by
    filter_upwards [hopen1] with z hz
    exact Kfun_eq_on_gt_one hz
  rw [hev.deriv_eq]
  have hL₁_d : HasDerivAt L₁ (deriv riemannZeta₁ s / riemannZeta₁ s) s := by
    rw [← deriv_L₁_eq hs]
    exact (L₁_differentiableOn.differentiableAt hopen1).hasDerivAt
  have hrat_d : HasDerivAt (fun z : ℂ => (z - 1) / z) (1 / s ^ 2) s := by
    have h1 := ((hasDerivAt_id s).sub_const (1 : ℂ)).div (hasDerivAt_id s) hs0
    exact h1.congr_deriv (by dsimp only [id_eq]; ring)
  have hf_d : HasDerivAt riemannZeta₁ (deriv riemannZeta₁ s) s :=
    (differentiable_riemannZeta₁ s).hasDerivAt
  have hf'_d : HasDerivAt (deriv riemannZeta₁) (deriv (deriv riemannZeta₁) s) s :=
    ((differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn.differentiableAt
      Filter.univ_mem).hasDerivAt
  have hlogd : HasDerivAt (fun z => deriv riemannZeta₁ z / riemannZeta₁ z)
      ((deriv (deriv riemannZeta₁) s * riemannZeta₁ s - deriv riemannZeta₁ s * deriv riemannZeta₁ s) /
        (riemannZeta₁ s) ^ 2) s :=
    hf'_d.div hf_d hz_ne
  have htot : HasDerivAt (fun z => L₁ z - ((z - 1) / z) * (deriv riemannZeta₁ z / riemannZeta₁ z))
      (deriv riemannZeta₁ s / riemannZeta₁ s -
        ((1 / s ^ 2) * (deriv riemannZeta₁ s / riemannZeta₁ s) +
          ((s - 1) / s) * ((deriv (deriv riemannZeta₁) s * riemannZeta₁ s -
            deriv riemannZeta₁ s * deriv riemannZeta₁ s) / (riemannZeta₁ s) ^ 2))) s :=
    hL₁_d.sub (hrat_d.mul hlogd)
  rw [htot.deriv]
  field_simp [hs0, hz_ne]
  ring

private lemma Kfun_deriv_identity_half
    (hRobin : ∀ n > 5040,
      (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    s ^ 2 * (riemannZeta₁ s) ^ 2 * deriv Kfun s =
      (s ^ 2 - 1) * riemannZeta₁ s * deriv riemannZeta₁ s -
        s * (s - 1) * (deriv (deriv riemannZeta₁) s * riemannZeta₁ s - (deriv riemannZeta₁ s) ^ 2) := by
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUconn : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hG_diff := gfun_mellin_differentiableOn_half hRobin
  have hG'_diff : DifferentiableOn ℂ (deriv (mellinIoi 13 gfun)) U :=
    (hG_diff.analyticOnNhd hUopen).deriv.differentiableOn
  have hH'_diff : DifferentiableOn ℂ (deriv H_holo) U :=
    (H_holo_differentiableOn.analyticOnNhd hUopen).deriv.differentiableOn
  have hK_diff : DifferentiableOn ℂ Kfun U := by
    have hpoly : DifferentiableOn ℂ (fun z : ℂ => (z - 1) ^ 2) U := by fun_prop
    have hz_ne : ∀ z ∈ U, z ≠ 0 := fun z hz h0 => by
      have : 1 / 2 < z.re := hz; rw [h0] at this; norm_num at this
    have hdiv : DifferentiableOn ℂ (fun z : ℂ => (z - 1) ^ 2 / z) U :=
      hpoly.div differentiableOn_id hz_ne
    have hexp : DifferentiableOn ℂ (fun z : ℂ => (z - 1) * (1 - (2 : ℂ) ^ (1 - z))) U :=
      ((differentiable_id.sub (differentiable_const 1)).mul
        ((differentiable_const 1).sub
          (((differentiable_const 1).sub differentiable_id).const_cpow (Or.inl (by norm_num))))).differentiableOn
    exact ((hpoly.mul (hG'_diff.sub hH'_diff)).sub hdiv).add hexp
  have hK'_diff : DifferentiableOn ℂ (deriv Kfun) U :=
    (hK_diff.analyticOnNhd hUopen).deriv.differentiableOn
  have hf_diff : DifferentiableOn ℂ riemannZeta₁ U := differentiable_riemannZeta₁.differentiableOn
  have hf'_diff : DifferentiableOn ℂ (deriv riemannZeta₁) U :=
    (hf_diff.analyticOnNhd hUopen).deriv.differentiableOn
  have hf''_diff : DifferentiableOn ℂ (deriv (deriv riemannZeta₁)) U :=
    (hf'_diff.analyticOnNhd hUopen).deriv.differentiableOn
  let LHS : ℂ → ℂ := fun z => z ^ 2 * (riemannZeta₁ z) ^ 2 * deriv Kfun z
  let RHS : ℂ → ℂ := fun z =>
    (z ^ 2 - 1) * riemannZeta₁ z * deriv riemannZeta₁ z -
      z * (z - 1) * (deriv (deriv riemannZeta₁) z * riemannZeta₁ z - (deriv riemannZeta₁ z) ^ 2)
  have hLHS_an : AnalyticOnNhd ℂ LHS U :=
    (((differentiableOn_id.pow 2).mul (hf_diff.pow 2)).mul hK'_diff).analyticOnNhd hUopen
  have hRHS_an : AnalyticOnNhd ℂ RHS U :=
    ((((differentiableOn_id.pow 2).sub (differentiableOn_const (1 : ℂ))).mul hf_diff |>.mul hf'_diff).sub
      ((differentiableOn_id.mul (differentiableOn_id.sub (differentiableOn_const (1 : ℂ)))).mul
        ((hf''_diff.mul hf_diff).sub (hf'_diff.pow 2)))).analyticOnNhd hUopen
  have h2U : (2 : ℂ) ∈ U := by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num
  have hev2 : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact Kfun_deriv_identity_gt_one hz
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), LHS z = RHS z :=
    (hev2.filter_mono nhdsWithin_le_nhds).frequently
  exact hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hUconn h2U hfreq hs

private lemma exists_nontrivial_zero_gt_half (hnotRH : ¬ RiemannHypothesis) :
    ∃ ρ : ℂ, 1 / 2 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta₁ ρ = 0 := by
  unfold RiemannHypothesis at hnotRH
  push Not at hnotRH
  obtain ⟨ρ₀, hζ0, htriv, hne1, hre_ne⟩ := hnotRH
  have hlt1 : ρ₀.re < 1 := by
    by_contra hge
    push Not at hge
    exact riemannZeta_ne_zero_of_one_le_re hge hζ0
  rcases lt_or_gt_of_ne hre_ne with hlt_half | hgt_half
  · -- Reflect across Re s = 1/2 using riemannZeta_one_sub at s = 1 - ρ₀
    set ρ := (1 : ℂ) - ρ₀ with hρ_def
    have hρ_gt : 1 / 2 < ρ.re := by simp [hρ_def]; linarith
    have hρ_ne_neg : ∀ n : ℕ, ρ ≠ -(n : ℂ) := by
      intro n h
      have hre : ρ.re = -(n : ℝ) := by rw [h]; simp
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hρ_ne1 : ρ ≠ 1 := by
      intro h
      have h0 : ρ₀ = 0 := by rw [hρ_def] at h; linear_combination -h
      subst h0
      rw [riemannZeta_zero] at hζ0
      norm_num at hζ0
    have hfe := riemannZeta_one_sub hρ_ne_neg hρ_ne1
    have h1sub : 1 - ρ = ρ₀ := by rw [hρ_def]; ring
    rw [h1sub, hζ0] at hfe
    have hcpow_ne : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-ρ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h0, _⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (by norm_num) hpi h0
    have hGam_ne : Complex.Gamma ρ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * ρ / 2) ≠ 0 := by
      intro hcos
      rw [Complex.cos_eq_zero_iff] at hcos
      obtain ⟨k, hk⟩ := hcos
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hρ_eq : ρ = 2 * (k : ℂ) + 1 := by
        have hmul : (Real.pi : ℂ) * ρ = (2 * (k : ℂ) + 1) * (Real.pi : ℂ) := by
          linear_combination 2 * hk
        exact mul_left_cancel₀ hpi (by rw [hmul, mul_comm])
      have hk_re : (1 / 2 : ℝ) < 2 * (k : ℝ) + 1 := by
        have := congrArg Complex.re hρ_eq
        simp at this
        linarith
      have hk_pos : 1 ≤ k := by
        have hk_nn : 0 ≤ k := by
          by_contra hlt
          push Not at hlt
          have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          linarith
        by_contra hlt1'
        push Not at hlt1'
        have hk0 : k = 0 := by omega
        subst hk0
        simp at hρ_eq
        exact hρ_ne1 hρ_eq
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      apply htriv m
      have hρ₀_eq : ρ₀ = 1 - ρ := by rw [hρ_def]; ring
      rw [hρ₀_eq, hρ_eq, hm]
      push_cast
      ring
    have hζρ : riemannZeta ρ = 0 := by
      have hprod : (2 * (2 * (Real.pi : ℂ)) ^ (-ρ) * Complex.Gamma ρ * Complex.cos ((Real.pi : ℂ) * ρ / 2)) *
          riemannZeta ρ = 0 := hfe.symm
      have hcoeff_ne : 2 * (2 * (Real.pi : ℂ)) ^ (-ρ) * Complex.Gamma ρ *
          Complex.cos ((Real.pi : ℂ) * ρ / 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hcpow_ne) hGam_ne) hcos_ne
      exact (mul_eq_zero.mp hprod).resolve_left hcoeff_ne
    have hρ_lt1 : ρ.re < 1 := by
      by_contra hge
      push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hζρ
    have hζ1 : riemannZeta₁ ρ = 0 := by
      have hrel := riemannZeta_eq_inv_sub_mul hρ_ne1
      rw [hζρ] at hrel
      exact (mul_eq_zero.mp hrel.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hρ_ne1))
    exact ⟨ρ, hρ_gt, hρ_lt1, hζ1⟩
  · have hζ1 : riemannZeta₁ ρ₀ = 0 := by
      have hrel := riemannZeta_eq_inv_sub_mul hne1
      rw [hζ0] at hrel
      exact (mul_eq_zero.mp hrel.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hne1))
    exact ⟨ρ₀, hgt_half, hlt1, hζ1⟩

private theorem robin_converse : OMA.R_RiemannHypothesis_robin_criterion_R1.H2 := by
  intro hRobin
  by_contra hnotRH
  obtain ⟨ρ, hρ_gt, hρ_lt, hζ1_zero⟩ := exists_nontrivial_zero_gt_half hnotRH
  have hf_an : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  have hf_not_ev_zero : ¬ ∀ᶠ z in 𝓝 ρ, riemannZeta₁ z = 0 := by
    intro hzero
    have heq : Set.EqOn riemannZeta₁ 0 Set.univ :=
      hf_an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : ℂ)))
        isPreconnected_univ (Set.mem_univ ρ) hzero
    have h1 := heq (Set.mem_univ (1 : ℂ))
    simp at h1
  obtain ⟨m, h, hh_an, hh_ne, hfac⟩ :=
    ((hf_an ρ (Set.mem_univ ρ)).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hf_not_ev_zero
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have := hfac.self_of_nhds
    simp [hζ1_zero] at this
    exact hh_ne this.symm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hρ_ne0 : ρ ≠ 0 := by intro h0; subst h0; norm_num at hρ_gt
  have hρ_ne1 : ρ - 1 ≠ 0 := by
    intro h1; have : ρ = 1 := sub_eq_zero.mp h1; subst this; norm_num at hρ_lt
  -- Obtain a neighborhood where f(z) = (z - ρ)^(k+1) * h(z) and h is differentiable
  have hU_mem : {z : ℂ | 1 / 2 < z.re} ∈ 𝓝 ρ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hρ_gt
  have hh_diff_ev : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ h z :=
    (hh_an.eventually_analyticAt).mono fun z hz => hz.differentiableAt
  have hh'_an : AnalyticAt ℂ (deriv h) ρ := hh_an.deriv
  have hh'_diff_ev : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ (deriv h) z :=
    (hh'_an.eventually_analyticAt).mono fun z hz => hz.differentiableAt
  let u : ℂ → ℂ := fun z => ((k + 1 : ℕ) : ℂ) * h z + (z - ρ) * deriv h z
  have hu_an : AnalyticAt ℂ u ρ :=
    (analyticAt_const.mul hh_an).add ((analyticAt_id.sub analyticAt_const).mul hh'_an)
  have hu_ρ : u ρ = ((k + 1 : ℕ) : ℂ) * h ρ := by simp [u]
  have hf'_ev : deriv riemannZeta₁ =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ k * u z := by
    have hfac_ev : ∀ᶠ z in 𝓝 ρ, riemannZeta₁ =ᶠ[𝓝 z] fun w => (w - ρ) ^ (k + 1) * h w := by
      have hopen_fac := eventually_eventually_nhds.mpr hfac
      exact hopen_fac.mono fun z hz => hz.mono fun w hw => by simpa [smul_eq_mul] using hw
    filter_upwards [hfac_ev, hh_diff_ev] with z hz hhz
    rw [hz.deriv_eq]
    have hpow : HasDerivAt (fun w : ℂ => (w - ρ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k) z := by
      have h1 := ((hasDerivAt_id z).sub_const ρ).pow (k + 1)
      exact h1.congr_deriv (by simp)
    have hmul : HasDerivAt (fun w => (w - ρ) ^ (k + 1) * h w)
        (((k + 1 : ℕ) : ℂ) * (z - ρ) ^ k * h z + (z - ρ) ^ (k + 1) * deriv h z) z :=
      hpow.mul hhz.hasDerivAt
    rw [hmul.deriv]
    dsimp only [u]
    rw [pow_succ]
    ring
  -- Also deriv Kfun is continuous at ρ
  have hK'_cont : ContinuousAt (deriv Kfun) ρ := by
    let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
    have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hG_diff := gfun_mellin_differentiableOn_half hRobin
    have hG'_diff : DifferentiableOn ℂ (deriv (mellinIoi 13 gfun)) U :=
      (hG_diff.analyticOnNhd hUopen).deriv.differentiableOn
    have hH'_diff : DifferentiableOn ℂ (deriv H_holo) U :=
      (H_holo_differentiableOn.analyticOnNhd hUopen).deriv.differentiableOn
    have hK_diff : DifferentiableOn ℂ Kfun U := by
      have hpoly : DifferentiableOn ℂ (fun z : ℂ => (z - 1) ^ 2) U := by fun_prop
      have hz_ne : ∀ z ∈ U, z ≠ 0 := fun z hz h0 => by
        have : 1 / 2 < z.re := hz; rw [h0] at this; norm_num at this
      have hdiv : DifferentiableOn ℂ (fun z : ℂ => (z - 1) ^ 2 / z) U :=
        hpoly.div differentiableOn_id hz_ne
      have hexp : DifferentiableOn ℂ (fun z : ℂ => (z - 1) * (1 - (2 : ℂ) ^ (1 - z))) U :=
        ((differentiable_id.sub (differentiable_const 1)).mul
          ((differentiable_const 1).sub
            (((differentiable_const 1).sub differentiable_id).const_cpow (Or.inl (by norm_num))))).differentiableOn
      exact ((hpoly.mul (hG'_diff.sub hH'_diff)).sub hdiv).add hexp
    exact ((hK_diff.analyticOnNhd hUopen).deriv ρ hρ_gt).continuousAt
  cases k with
  | zero =>
    -- Simple zero: evaluate identity directly at ρ!
    have hid := Kfun_deriv_identity_half hRobin hρ_gt
    have hf'_ρ : deriv riemannZeta₁ ρ = h ρ := by
      have := hf'_ev.self_of_nhds
      simpa [hu_ρ] using this
    rw [hζ1_zero, hf'_ρ] at hid
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_sub] at hid
    have hhid : ρ * (ρ - 1) * (h ρ) ^ 2 = 0 := by linear_combination -hid
    have hne : ρ * (ρ - 1) * (h ρ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hρ_ne0 hρ_ne1) (pow_ne_zero 2 hh_ne)
    exact hne hhid
  | succ j =>
    -- Higher-order zero: divide identity by (z - ρ)^(2*j + 2) on 𝓝[≠] ρ and take limit z → ρ!
    have hu_diff_ev : ∀ᶠ z in 𝓝 ρ, DifferentiableAt ℂ u z :=
      (hu_an.eventually_analyticAt).mono fun z hz => hz.differentiableAt
    have hu'_cont : ContinuousAt (deriv u) ρ := hu_an.deriv.continuousAt
    have hf''_ev : deriv (deriv riemannZeta₁) =ᶠ[𝓝 ρ]
        fun z => (z - ρ) ^ j * (((j + 1 : ℕ) : ℂ) * u z + (z - ρ) * deriv u z) := by
      have hfev := eventually_eventually_nhds.mpr hf'_ev
      filter_upwards [hfev, hu_diff_ev] with z hz huz
      have hz' : deriv riemannZeta₁ =ᶠ[𝓝 z] fun w => (w - ρ) ^ (j + 1) * u w := hz
      rw [hz'.deriv_eq]
      have hpow : HasDerivAt (fun w : ℂ => (w - ρ) ^ (j + 1)) (((j + 1 : ℕ) : ℂ) * (z - ρ) ^ j) z := by
        have h1 := ((hasDerivAt_id z).sub_const ρ).pow (j + 1)
        exact h1.congr_deriv (by simp)
      have hmul : HasDerivAt (fun w => (w - ρ) ^ (j + 1) * u w)
          (((j + 1 : ℕ) : ℂ) * (z - ρ) ^ j * u z + (z - ρ) ^ (j + 1) * deriv u z) z :=
        hpow.mul huz.hasDerivAt
      rw [hmul.deriv]
      rw [pow_succ]
      ring
    -- Define the scaled LHS and RHS on 𝓝[≠] ρ; they are eventually equal
    let A : ℂ → ℂ := fun z => z ^ 2 * (z - ρ) ^ 2 * (h z) ^ 2 * deriv Kfun z
    let B : ℂ → ℂ := fun z =>
      (z ^ 2 - 1) * (z - ρ) * h z * u z -
        z * (z - 1) * ((((j + 1 : ℕ) : ℂ) * u z + (z - ρ) * deriv u z) * h z - (u z) ^ 2)
    have hAB_ev : A =ᶠ[𝓝[≠] ρ] B := by
      have hfac_nhds : ∀ᶠ z in 𝓝 ρ, riemannZeta₁ z = (z - ρ) ^ (j + 2) * h z :=
        hfac.mono fun z hz => by simpa [smul_eq_mul] using hz
      filter_upwards [nhdsWithin_le_nhds hU_mem,
        hfac_nhds.filter_mono nhdsWithin_le_nhds,
        hf'_ev.filter_mono nhdsWithin_le_nhds,
        hf''_ev.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hzU hzf hzf' hzf'' hzne
      have hsub_ne : z - ρ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hzne)
      have hpow_ne : (z - ρ) ^ (2 * j + 2) ≠ 0 := pow_ne_zero _ hsub_ne
      have hid := Kfun_deriv_identity_half hRobin hzU
      rw [hzf, hzf', hzf''] at hid
      have hmul_eq : (z - ρ) ^ (2 * j + 2) * A z = (z - ρ) ^ (2 * j + 2) * B z := by
        dsimp only [A, B]
        have hL : (z - ρ) ^ (2 * j + 2) * (z ^ 2 * (z - ρ) ^ 2 * h z ^ 2 * deriv Kfun z) =
            z ^ 2 * ((z - ρ) ^ (j + 2) * h z) ^ 2 * deriv Kfun z := by
          have : (z - ρ) ^ (2 * j + 2) * (z - ρ) ^ 2 = ((z - ρ) ^ (j + 2)) ^ 2 := by
            rw [← pow_add, ← pow_mul]; congr 1; omega
          calc (z - ρ) ^ (2 * j + 2) * (z ^ 2 * (z - ρ) ^ 2 * h z ^ 2 * deriv Kfun z)
              = z ^ 2 * (((z - ρ) ^ (2 * j + 2) * (z - ρ) ^ 2) * h z ^ 2) * deriv Kfun z := by ring
            _ = z ^ 2 * (((z - ρ) ^ (j + 2)) ^ 2 * h z ^ 2) * deriv Kfun z := by rw [this]
            _ = z ^ 2 * ((z - ρ) ^ (j + 2) * h z) ^ 2 * deriv Kfun z := by ring
        have hR : (z - ρ) ^ (2 * j + 2) *
              ((z ^ 2 - 1) * (z - ρ) * h z * u z -
                z * (z - 1) * ((((j + 1 : ℕ) : ℂ) * u z + (z - ρ) * deriv u z) * h z - u z ^ 2)) =
            (z ^ 2 - 1) * ((z - ρ) ^ (j + 2) * h z) * ((z - ρ) ^ (j + 1) * u z) -
              z * (z - 1) * ((z - ρ) ^ j * (((j + 1 : ℕ) : ℂ) * u z + (z - ρ) * deriv u z) *
                ((z - ρ) ^ (j + 2) * h z) - ((z - ρ) ^ (j + 1) * u z) ^ 2) := by
          have hp1 : (z - ρ) ^ (2 * j + 2) * (z - ρ) = (z - ρ) ^ (j + 2) * (z - ρ) ^ (j + 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          have hp2 : (z - ρ) ^ (2 * j + 2) = (z - ρ) ^ j * (z - ρ) ^ (j + 2) := by
            rw [← pow_add]; congr 1; omega
          have hp3 : (z - ρ) ^ (2 * j + 2) = ((z - ρ) ^ (j + 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          calc (z - ρ) ^ (2 * j + 2) *
                ((z ^ 2 - 1) * (z - ρ) * h z * u z -
                  z * (z - 1) * ((((j + 1 : ℕ) : ℂ) * u z + (z - ρ) * deriv u z) * h z - u z ^ 2))
              = (z ^ 2 - 1) * ((z - ρ) ^ (2 * j + 2) * (z - ρ)) * h z * u z -
                  z * (z - 1) * ((z - ρ) ^ (2 * j + 2) *
                    ((((j + 1 : ℕ) : ℂ) * u z + (z - ρ) * deriv u z) * h z) -
                    (z - ρ) ^ (2 * j + 2) * u z ^ 2) := by ring
            _ = (z ^ 2 - 1) * ((z - ρ) ^ (j + 2) * (z - ρ) ^ (j + 1)) * h z * u z -
                  z * (z - 1) * (((z - ρ) ^ j * (z - ρ) ^ (j + 2)) *
                    ((((j + 1 : ℕ) : ℂ) * u z + (z - ρ) * deriv u z) * h z) -
                    ((z - ρ) ^ (j + 1)) ^ 2 * u z ^ 2) := by rw [hp1, ← hp2, ← hp3]
            _ = _ := by ring
        rw [hL, hR]
        exact hid
      exact mul_left_cancel₀ hpow_ne hmul_eq
    have hA_cont : ContinuousAt A ρ :=
      (((continuousAt_id.pow 2).mul ((continuousAt_id.sub continuousAt_const).pow 2)).mul
        (hh_an.continuousAt.pow 2)).mul hK'_cont
    have hB_cont : ContinuousAt B ρ :=
      ((((continuousAt_id.pow 2).sub continuousAt_const).mul
        (continuousAt_id.sub continuousAt_const) |>.mul hh_an.continuousAt |>.mul
        hu_an.continuousAt).sub
        ((continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).mul
          (((continuousAt_const.mul hu_an.continuousAt).add
            ((continuousAt_id.sub continuousAt_const).mul hu'_cont)).mul hh_an.continuousAt |>.sub
            (hu_an.continuousAt.pow 2))))
    have hA_lim : Tendsto A (𝓝[≠] ρ) (𝓝 (A ρ)) :=
      hA_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hB_lim : Tendsto B (𝓝[≠] ρ) (𝓝 (B ρ)) :=
      hB_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hA_eq_B : A ρ = B ρ := tendsto_nhds_unique hA_lim (hB_lim.congr' hAB_ev.symm)
    have hA_val : A ρ = 0 := by simp [A]
    have hB_val : B ρ = ρ * (ρ - 1) * ((j + 2 : ℕ) : ℂ) * (h ρ) ^ 2 := by
      dsimp only [B]
      rw [sub_self, hu_ρ]
      push_cast
      ring
    rw [hA_val, hB_val] at hA_eq_B
    have hj_ne : ((j + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne : ρ * (ρ - 1) * ((j + 2 : ℕ) : ℂ) * (h ρ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hρ_ne0 hρ_ne1) hj_ne) (pow_ne_zero 2 hh_ne)
    exact hne hA_eq_B.symm

end OMA.RobinConverse

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1.H2 :=
  OMA.RobinConverse.robin_converse
