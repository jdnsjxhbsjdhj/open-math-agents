-- Credit: @bigdegenenergy
import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @longvvy

/-!
Elementary Rankin smooth-number upper bound for integers in `[1, N']` whose prime factors
are all at most `V = floor(exp(log x / ((20 * K + 400) * log (log x))))`.

Proof outline (100% elementary, zero analytic number theory):
1. Central binomial product bound: `∏_{p ∈ (m, 2m], p prime} p ∣ centralBinom m ≤ 4^m`.
   Setting `m = 2^j` bounds the number of primes in `(2^j, 2^(j+1)]` by `2 * 2^j / j`,
   giving `∑_{p ≤ V, p prime} 1/p ≤ 2 * log (log V) + 6`.
2. Rankin's trick with `σ = 1 - 1 / log V` and a finite Euler product:
   `Ψ(N', V) ≤ N'^σ * ∏_{p ≤ V} (1 - p^(-σ))⁻¹`.
   For `p ∈ {2, 3, 5}`, `(1 - p^(-σ))⁻¹ ≤ 4`; for `p ≥ 7`, `p^(-σ) ≤ 3/p ≤ 1/2` so
   `(1 - p^(-σ))⁻¹ ≤ exp(6/p)`. Thus the Euler product is at most `64 * exp(36) * (log V)^12`.
3. Since `N' ≥ x^(1/10)` and `log V ≤ log x / ((20 * K + 400) * log (log x))`,
   `N'^(σ - 1) ≤ (log x)^(-(2K + 40))`, giving `Ψ(N', V) ≤ N' / (log x)^K` for large `x`.
-/

namespace Erdos1057RankinH1

open Filter Real Finset
open scoped BigOperators

section PrimeRecipSum

private lemma prod_primes_Ioc_dvd_centralBinom (m : ℕ) :
    ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ∣ Nat.choose (2 * m) m := by
  have hdvd : ∀ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ∣ Nat.choose (2 * m) m := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hmp, hp2m⟩, hprime⟩ := hp
    have hdvd_fact : p ∣ (2 * m).factorial := hprime.dvd_factorial.mpr hp2m
    have hndvd_m : ¬ p ∣ m.factorial := fun h => by
      have := hprime.dvd_factorial.mp h
      omega
    have hEq : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rwa [hsub] at h
    rw [← hEq] at hdvd_fact
    rcases hprime.dvd_mul.mp hdvd_fact with h1 | h2
    · rcases hprime.dvd_mul.mp h1 with h3 | h4
      · exact h3
      · exact absurd h4 hndvd_m
    · exact absurd h2 hndvd_m
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ∣ Nat.choose (2 * m) m) →
      ∏ p ∈ s, p ∣ Nat.choose (2 * m) m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert a s ha ih =>
      intro hp hd
      rw [Finset.prod_insert ha]
      have ha_pr : a.Prime := hp a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp_s =>
          (Nat.coprime_primes ha_pr (hp p (Finset.mem_insert_of_mem hp_s))).mpr
            (fun h => ha (h ▸ hp_s))
      exact hcop.mul_dvd_of_dvd_of_dvd
        (hd a (Finset.mem_insert_self a s))
        (ih (fun p hp_s => hp p (Finset.mem_insert_of_mem hp_s))
            (fun p hp_s => hd p (Finset.mem_insert_of_mem hp_s)))
  exact hgen _ (fun p hp => (Finset.mem_filter.mp hp).2) hdvd

private lemma card_primes_dyadic_le (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
      2 * (2 ^ j : ℝ) / (j : ℝ) := by
  set m := 2 ^ j
  set P := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have h2m : 2 * m = 2 ^ (j + 1) := by dsimp [m]; ring
  have hdvd : ∏ p ∈ P, p ∣ (2 * m).choose m := prod_primes_Ioc_dvd_centralBinom m
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hprod_le_choose : ∏ p ∈ P, p ≤ (2 * m).choose m := Nat.le_of_dvd hpos hdvd
  have hchoose_le : (2 * m).choose m ≤ 2 ^ (2 * m) := by
    have h := Nat.sum_range_choose (2 * m)
    have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    calc (2 * m).choose m
        ≤ ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ (2 * m) := h
  have hpow_le_prod : m ^ P.card ≤ ∏ p ∈ P, p := by
    calc m ^ P.card = ∏ _p ∈ P, m := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
  have hpow_le : 2 ^ (j * P.card) ≤ 2 ^ (2 * m) := by
    have h1 : m ^ P.card = 2 ^ (j * P.card) := by
      dsimp [m]; rw [← pow_mul]
    rw [← h1]
    exact le_trans hpow_le_prod (le_trans hprod_le_choose hchoose_le)
  have hnat : j * P.card ≤ 2 * m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hcast : (j : ℝ) * (P.card : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
    have : ((j * P.card : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [m, Nat.cast_mul, Nat.cast_pow] using this
  have hPeq : (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime = P := by
    dsimp [P]; rw [h2m]
  rw [hPeq, le_div_iff₀ hj_pos]
  linarith

private lemma sum_inv_primes_dyadic_le (j : ℕ) (hj : 1 ≤ j) :
    ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 / (j : ℝ) := by
  set P := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ P, (1 : ℝ) / (2 ^ j : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_gt : 2 ^ j < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        exact one_div_le_one_div_of_le h2j_pos (by exact_mod_cast hp_gt.le)
    _ = (P.card : ℝ) / (2 ^ j : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * (2 ^ j : ℝ) / (j : ℝ)) / (2 ^ j : ℝ) :=
        div_le_div_of_nonneg_right (card_primes_dyadic_le j hj) h2j_pos.le
    _ = 2 / (j : ℝ) := by field_simp

private lemma harmonic_sum_le_one_add_log (L : ℕ) (hL : 1 ≤ L) :
    ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (L : ℝ) := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [inv_div]
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [this]
        field_simp
        ring
      linarith
    linarith

private lemma sum_inv_primes_le (V : ℕ) (hV : 4 ≤ V) :
    ∑ p ∈ (Finset.Icc 2 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 * Real.log (Real.log (V : ℝ)) + 6 := by
  set L := Nat.log 2 V
  have hL2 : 2 ≤ L := by
    have : 2 ^ 2 ≤ V := by omega
    exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : V ≠ 0)).mpr this
  set U := {2} ∪ (Finset.Icc 1 L).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)
  have hsub : (Finset.Icc 2 V).filter Nat.Prime ⊆ U := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp2, hpV⟩, hprime⟩ := hp
    by_cases hp_eq : p = 2
    · subst hp_eq
      exact Finset.mem_union_left _ (Finset.mem_singleton_self 2)
    · have hp3 : 3 ≤ p := by omega
      set j := Nat.log 2 (p - 1)
      have hj1 : 1 ≤ j :=
        (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : p - 1 ≠ 0)).mpr (by omega)
      have hjL : j ≤ L := Nat.log_mono_right (by omega : p - 1 ≤ V)
      have hlo : 2 ^ j < p := by
        have h := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
        change 2 ^ j ≤ p - 1 at h
        omega
      have hhi : p ≤ 2 ^ (j + 1) := by
        have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (p - 1)
        change p - 1 < 2 ^ (j + 1) at h
        omega
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjL⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hprime⟩
  have hsum_union_le : ∀ (A B : Finset ℕ),
      ∑ p ∈ A ∪ B, (1 : ℝ) / (p : ℝ) ≤
        (∑ p ∈ A, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ B, (1 : ℝ) / (p : ℝ) := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun p => (1 : ℝ) / (p : ℝ))
    have hnn : 0 ≤ ∑ p ∈ A ∩ B, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hsum_biUnion_le : ∀ (I : Finset ℕ) (g : ℕ → Finset ℕ),
      ∑ p ∈ I.biUnion g, (1 : ℝ) / (p : ℝ) ≤
        ∑ j ∈ I, ∑ p ∈ g j, (1 : ℝ) / (p : ℝ) := by
    intro I g
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact le_trans (hsum_union_le (g a) (s.biUnion g)) (add_le_add le_rfl ih)
  have hsum_le : ∑ p ∈ (Finset.Icc 2 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (1 : ℝ) / 2 + 2 * (1 + Real.log (L : ℝ)) := by
    calc ∑ p ∈ (Finset.Icc 2 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ U, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 L).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
            (1 : ℝ) / (p : ℝ) :=
          hsum_union_le _ _
      _ ≤ (1 : ℝ) / 2 +
          ∑ j ∈ Finset.Icc 1 L,
            ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          gcongr
          · simp
          · exact hsum_biUnion_le _ _
      _ ≤ (1 : ℝ) / 2 + ∑ j ∈ Finset.Icc 1 L, (2 : ℝ) / (j : ℝ) := by
          gcongr with j hj
          exact sum_inv_primes_dyadic_le j (Finset.mem_Icc.mp hj).1
      _ = (1 : ℝ) / 2 + 2 * ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (1 : ℝ) / 2 + 2 * (1 + Real.log (L : ℝ)) := by
          gcongr
          exact harmonic_sum_le_one_add_log L (by omega)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have h1 : Real.exp ((1 : ℝ) / 2) < 2 := by
      have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hlogV_pos : 0 < Real.log (V : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < V))
  have hL_le : (L : ℝ) ≤ 2 * Real.log (V : ℝ) := by
    have hpow : (2 : ℝ) ^ L ≤ (V : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : V ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hlogL_le : Real.log (L : ℝ) ≤ 1 + Real.log (Real.log (V : ℝ)) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    calc Real.log (L : ℝ)
        ≤ Real.log (2 * Real.log (V : ℝ)) := Real.log_le_log hL_pos hL_le
      _ = Real.log 2 + Real.log (Real.log (V : ℝ)) :=
          Real.log_mul (by norm_num) hlogV_pos.ne'
      _ ≤ 1 + Real.log (Real.log (V : ℝ)) := by linarith
  linarith

end PrimeRecipSum

section EulerProduct

private lemma sum_rpow_neg_le_euler (N' V : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    let P := (Finset.Icc 2 V).filter Nat.Prime
    let S := (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)
    ∑ b ∈ S, (b : ℝ) ^ (-σ) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  intro P S
  let φ : ℕ → (P → Fin (N' + 1)) := fun b p =>
    ⟨min (b.factorization p.val) N', by omega⟩
  let ψ : (P → Fin (N' + 1)) → ℝ := fun e => ∏ p : P, ((p.val : ℝ) ^ (-σ)) ^ (e p).val
  have hfac_prod : ∀ b ∈ S, b = ∏ p ∈ P, p ^ b.factorization p := by
    intro b hb
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, _⟩, hbV⟩ := hb
    have hb_ne : b ≠ 0 := by omega
    have hsub : b.factorization.support ⊆ P := by
      intro p hp
      rw [Nat.support_factorization] at hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le, hbV p hp⟩,
         Nat.prime_of_mem_primeFactors hp⟩
    calc b = b.factorization.prod (fun p e => p ^ e) := (Nat.prod_factorization_pow_eq_self hb_ne).symm
      _ = ∏ p ∈ P, p ^ b.factorization p :=
          Finsupp.prod_of_support_subset b.factorization hsub (fun p e => p ^ e) (fun _ _ => pow_zero _)
  have hfac_le : ∀ b ∈ S, ∀ p ∈ P, b.factorization p ≤ N' := by
    intro b hb p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, hbN⟩, _⟩ := hb
    have hp_ge2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpow_dvd : p ^ b.factorization p ∣ b := Nat.ordProj_dvd b p
    have hpow_le : p ^ b.factorization p ≤ b := Nat.le_of_dvd (by omega) hpow_dvd
    have h2pow_le : 2 ^ b.factorization p ≤ p ^ b.factorization p := Nat.pow_le_pow_left hp_ge2 _
    have hlt : b.factorization p < 2 ^ b.factorization p := Nat.lt_two_pow_self
    omega
  have hφ_val : ∀ b ∈ S, ∀ p : P, (φ b p).val = b.factorization p.val := by
    intro b hb p
    exact min_eq_left (hfac_le b hb p.val p.property)
  have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    rw [hfac_prod b₁ hb₁, hfac_prod b₂ hb₂]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hfp : b₁.factorization p = b₂.factorization p := by
      have h1 := hφ_val b₁ hb₁ ⟨p, hp⟩
      have h2 := hφ_val b₂ hb₂ ⟨p, hp⟩
      rw [← h1, ← h2, congrFun heq ⟨p, hp⟩]
    rw [hfp]
  have hψ_eq : ∀ b ∈ S, (b : ℝ) ^ (-σ) = ψ (φ b) := by
    intro b hb
    have hb_eq : (b : ℝ) = ∏ p ∈ P, (p : ℝ) ^ b.factorization p := by
      have := congrArg (fun n : ℕ => (n : ℝ)) (hfac_prod b hb)
      simpa [Nat.cast_prod, Nat.cast_pow] using this
    rw [hb_eq, ← Real.finsetProd_rpow P _ (fun p _ => by positivity)]
    dsimp [ψ]
    rw [← Finset.prod_coe_sort P (fun p => ((p : ℝ) ^ b.factorization p) ^ (-σ))]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_nn : (0 : ℝ) ≤ (p.val : ℝ) := by positivity
    rw [hφ_val b hb p, ← Real.rpow_natCast (p.val : ℝ), ← Real.rpow_mul hp_nn,
        mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
  have hgeom : ∀ p ∈ P, ∑ k ∈ Finset.range (N' + 1), ((p : ℝ) ^ (-σ)) ^ k ≤ (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hr_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
    have hr_lt1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
    have hpos : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    have hmul : (∑ k ∈ Finset.range (N' + 1), ((p : ℝ) ^ (-σ)) ^ k) * (1 - (p : ℝ) ^ (-σ)) =
        1 - ((p : ℝ) ^ (-σ)) ^ (N' + 1) := geom_sum_mul_neg _ _
    have hle1 : 1 - ((p : ℝ) ^ (-σ)) ^ (N' + 1) ≤ 1 := by
      have : 0 ≤ ((p : ℝ) ^ (-σ)) ^ (N' + 1) := pow_nonneg hr_nn _
      linarith
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    linarith
  calc ∑ b ∈ S, (b : ℝ) ^ (-σ)
      = ∑ b ∈ S, ψ (φ b) := Finset.sum_congr rfl hψ_eq
    _ = ∑ e ∈ S.image φ, ψ e := (Finset.sum_image hφ_inj).symm
    _ ≤ ∑ e : P → Fin (N' + 1), ψ e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => ?_
        exact Finset.prod_nonneg fun p _ => pow_nonneg (Real.rpow_nonneg (by positivity) _) _
    _ = ∏ p : P, ∑ k : Fin (N' + 1), ((p.val : ℝ) ^ (-σ)) ^ k.val := by
        dsimp [ψ]
        exact (Fintype.prod_sum fun (p : P) (k : Fin (N' + 1)) => ((p.val : ℝ) ^ (-σ)) ^ k.val).symm
    _ = ∏ p : P, ∑ k ∈ Finset.range (N' + 1), ((p.val : ℝ) ^ (-σ)) ^ k := by
        refine Finset.prod_congr rfl fun p _ => ?_
        exact Fin.sum_univ_eq_sum_range (fun k => ((p.val : ℝ) ^ (-σ)) ^ k) (N' + 1)
    _ = ∏ p ∈ P, ∑ k ∈ Finset.range (N' + 1), ((p : ℝ) ^ (-σ)) ^ k :=
        Finset.prod_coe_sort P (fun p => ∑ k ∈ Finset.range (N' + 1), ((p : ℝ) ^ (-σ)) ^ k)
    _ ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
        refine Finset.prod_le_prod ?_ hgeom
        intro p _
        exact Finset.sum_nonneg fun k _ => pow_nonneg (Real.rpow_nonneg (by positivity) _) _

private lemma inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have hpos : 0 < 1 - t := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  nlinarith

private lemma euler_prod_le (V : ℕ) (hV : 100 ≤ V) :
    let P := (Finset.Icc 2 V).filter Nat.Prime
    let σ := 1 - 1 / Real.log (V : ℝ)
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 64 * Real.exp 36 * Real.log (V : ℝ) ^ 12 := by
  intro P σ
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hlogV_gt2 : 2 < Real.log (V : ℝ) := by
    have h1 : Real.exp 2 < (V : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hV100 : (100 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
      nlinarith [Real.exp_pos 1]
    exact (Real.lt_log_iff_exp_lt hV_pos).mpr h1
  have hlogV_pos : 0 < Real.log (V : ℝ) := by linarith
  have hσ_gt_half : (1 : ℝ) / 2 < σ := by
    dsimp [σ]
    have : 1 / Real.log (V : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hlogV_gt2
    linarith
  have hσ_pos : 0 < σ := by linarith
  have hsplit : ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ =
      (∏ p ∈ P.filter (fun p => p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹) *
      (∏ p ∈ P.filter (fun p => ¬ p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun p => p < 7) _).symm
  rw [hsplit]
  have hsmall_term : ∀ p ∈ P.filter (fun p => p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 4 := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpr_le : (p : ℝ) ^ (-σ) ≤ (3 : ℝ) / 4 := by
      have h1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
        calc (p : ℝ) ^ (-σ)
            ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge2 (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (3 : ℝ) / 4 := by
        have hpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
        have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        have hge : (4 : ℝ) / 3 ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith
        have hinv : (2 : ℝ) ^ (-(1 : ℝ) / 2) = ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num)]
        rw [hinv, inv_eq_one_div, div_le_iff₀ hpos]
        linarith
      linarith
    have hpos : 0 < 1 - (p : ℝ) ^ (-σ) := by linarith
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    linarith
  have hsmall_sub : P.filter (fun p => p < 7) ⊆ {2, 3, 5} := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hp2, _⟩, hprime⟩, hp7⟩ := hp
    have : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso; norm_num at hprime
      · exact Or.inr (Or.inr rfl)
      · exfalso; norm_num at hprime
    simpa using this
  have hsmall_prod : ∏ p ∈ P.filter (fun p => p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 64 := by
    have hcard : (P.filter (fun p => p < 7)).card ≤ 3 := by
      calc (P.filter (fun p => p < 7)).card
          ≤ ({2, 3, 5} : Finset ℕ).card := Finset.card_le_card hsmall_sub
        _ = 3 := by decide
    calc ∏ p ∈ P.filter (fun p => p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ ∏ _p ∈ P.filter (fun p => p < 7), (4 : ℝ) := by
          refine Finset.prod_le_prod ?_ hsmall_term
          intro p hp
          have := hsmall_term p hp
          have hpP := (Finset.mem_filter.mp hp).1
          have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
            have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
            exact_mod_cast (by omega : 1 < p)
          have hlt1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
          exact inv_nonneg.mpr (by linarith)
      _ = (4 : ℝ) ^ (P.filter (fun p => p < 7)).card := Finset.prod_const 4
      _ ≤ (4 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hcard
      _ = 64 := by norm_num
  have hlarge_term : ∀ p ∈ P.filter (fun p => ¬ p < 7),
      (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (6 / (p : ℝ)) := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hp7 : 7 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
    have hpV : p ≤ V := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (V : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hpV)
    have h1mσ : (p : ℝ) ^ (1 - σ) ≤ 3 := by
      rw [Real.rpow_def_of_pos hp_pos]
      have hexp_le : Real.log (p : ℝ) * (1 - σ) ≤ 1 := by
        dsimp [σ]
        have : 1 - (1 - 1 / Real.log (V : ℝ)) = 1 / Real.log (V : ℝ) := by ring
        rw [this, mul_one_div, div_le_one hlogV_pos]
        exact hlogp_le
      calc Real.exp (Real.log (p : ℝ) * (1 - σ))
          ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp_le
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have ht_le : (p : ℝ) ^ (-σ) ≤ 3 / (p : ℝ) := by
      have heq : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (1 - σ) / (p : ℝ) := by
        rw [show (-σ) = (1 - σ) - 1 by ring, Real.rpow_sub hp_pos, Real.rpow_one]
      rw [heq]
      exact div_le_div_of_nonneg_right h1mσ hp_pos.le
    have ht_le_half : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
      have : 3 / (p : ℝ) ≤ 3 / 7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hp7)
      linarith
    calc (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := inv_one_sub_le_exp_two_mul (Real.rpow_nonneg hp_pos.le _) ht_le_half
      _ ≤ Real.exp (6 / (p : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [show (6 : ℝ) / (p : ℝ) = 2 * (3 / (p : ℝ)) by ring]
          linarith
  have hlarge_prod : ∏ p ∈ P.filter (fun p => ¬ p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp 36 * Real.log (V : ℝ) ^ 12 := by
    calc ∏ p ∈ P.filter (fun p => ¬ p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ ∏ p ∈ P.filter (fun p => ¬ p < 7), Real.exp (6 / (p : ℝ)) := by
          refine Finset.prod_le_prod ?_ hlarge_term
          intro p hp
          have hpP := (Finset.mem_filter.mp hp).1
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
          have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
          have hlt1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
          exact inv_nonneg.mpr (by linarith)
      _ = Real.exp (∑ p ∈ P.filter (fun p => ¬ p < 7), 6 / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ p ∈ P, 6 / (p : ℝ)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      _ = Real.exp (6 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ Real.exp (6 * (2 * Real.log (Real.log (V : ℝ)) + 6)) := by
          apply Real.exp_le_exp.mpr
          gcongr
          exact sum_inv_primes_le V (by omega)
      _ = Real.exp 36 * Real.exp (12 * Real.log (Real.log (V : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp 36 * Real.log (V : ℝ) ^ 12 := by
          congr 1
          rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hlogV_pos]
  calc (∏ p ∈ P.filter (fun p => p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹) *
       (∏ p ∈ P.filter (fun p => ¬ p < 7), (1 - (p : ℝ) ^ (-σ))⁻¹)
      ≤ 64 * (Real.exp 36 * Real.log (V : ℝ) ^ 12) := by
        refine mul_le_mul hsmall_prod hlarge_prod ?_ (by norm_num)
        refine Finset.prod_nonneg fun p hp => ?_
        have hpP := (Finset.mem_filter.mp hp).1
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
        have hlt1 : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
        exact inv_nonneg.mpr (by linarith)
    _ = 64 * Real.exp 36 * Real.log (V : ℝ) ^ 12 := by ring

end EulerProduct

private lemma tendsto_log_div_log_log (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log x / (c * Real.log (Real.log x))) atTop atTop := by
  have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
  have hev_u : ∀ᶠ u : ℝ in atTop, u ^ ((1 : ℝ) / 2) ≤ u / (c * Real.log u) := by
    have hbound := hlo.bound (show (0 : ℝ) < 1 / c by positivity)
    filter_upwards [hbound, eventually_ge_atTop (Real.exp 1)] with u hu hue
    have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hue
    have hu1 : 1 ≤ u := le_trans (by linarith [Real.exp_one_gt_d9]) hue
    have hlogu_ge1 : 1 ≤ Real.log u := by
      have := Real.log_le_log (Real.exp_pos 1) hue
      rwa [Real.log_exp] at this
    have hlogu_pos : 0 < Real.log u := by linarith
    rw [Real.norm_of_nonneg hlogu_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)] at hu
    have hden_pos : 0 < c * Real.log u := by positivity
    rw [le_div_iff₀ hden_pos]
    have hsq : u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) = u := by
      rw [← Real.rpow_add hu_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hu hc.le
    have hsimp : c * (1 / c * u ^ ((1 : ℝ) / 2)) = u ^ ((1 : ℝ) / 2) := by field_simp
    have hcl : c * Real.log u ≤ u ^ ((1 : ℝ) / 2) := by linarith
    have := mul_le_mul_of_nonneg_left hcl (Real.rpow_nonneg hu_pos.le ((1 : ℝ) / 2))
    linarith
  have htend : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  exact Filter.tendsto_atTop_mono' atTop (Real.tendsto_log_atTop.eventually hev_u) htend

end Erdos1057RankinH1

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro K hK
  set c : ℝ := ((20 * K + 400 : ℕ) : ℝ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set C₀ : ℝ := 64 * Real.exp 36
  have htend_exp := Erdos1057RankinH1.tendsto_log_div_log_log c hc_pos
  have hev_V100 : ∀ᶠ x : ℝ in Filter.atTop,
      101 ≤ Real.exp (Real.log x / (c * Real.log (Real.log x))) := by
    filter_upwards [htend_exp.eventually (Filter.eventually_ge_atTop (Real.log 101))] with x hx
    calc (101 : ℝ) = Real.exp (Real.log 101) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log x / (c * Real.log (Real.log x))) := Real.exp_le_exp.mpr hx
  filter_upwards [hev_V100,
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (max C₀ (Real.exp 1))),
    Filter.eventually_ge_atTop (1 : ℝ)] with x hxV hxlog hx1
  dsimp only
  set V : ℕ := ⌊Real.exp (Real.log x / (c * Real.log (Real.log x)))⌋₊
  have hV_ge100 : 100 ≤ V := Nat.le_floor (by linarith)
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hlogx_geC0 : C₀ ≤ Real.log x := le_trans (le_max_left _ _) hxlog
  have hlogx_gee : Real.exp 1 ≤ Real.log x := le_trans (le_max_right _ _) hxlog
  have hlogx_gt1 : 1 < Real.log x := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hlogx_gee
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll_ge1 : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_gee
    rwa [Real.log_exp] at this
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  have hlogV_pos : 0 < Real.log (V : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < V))
  have hlogV_le : Real.log (V : ℝ) ≤ Real.log x / (c * Real.log (Real.log x)) := by
    have hfl : (V : ℝ) ≤ Real.exp (Real.log x / (c * Real.log (Real.log x))) :=
      Nat.floor_le (Real.exp_pos _).le
    have := Real.log_le_log hV_pos hfl
    rwa [Real.log_exp] at this
  have hlogV_le_logx : Real.log (V : ℝ) ≤ Real.log x := by
    calc Real.log (V : ℝ)
        ≤ Real.log x / (c * Real.log (Real.log x)) := hlogV_le
      _ ≤ Real.log x / 1 := by
          apply div_le_div_of_nonneg_left hlogx_pos.le (by norm_num)
          have hc1 : (1 : ℝ) ≤ c := by dsimp [c]; exact_mod_cast (by omega : 1 ≤ 20 * K + 400)
          nlinarith
      _ = Real.log x := div_one _
  set σ : ℝ := 1 - 1 / Real.log (V : ℝ)
  have hlogV_gt2 : 2 < Real.log (V : ℝ) := by
    have h1 : Real.exp 2 < (V : ℝ) := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hV100r : (100 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_ge100
      nlinarith [Real.exp_pos 1]
    exact (Real.lt_log_iff_exp_lt hV_pos).mpr h1
  have hσ_pos : 0 < σ := by
    dsimp [σ]
    have : 1 / Real.log (V : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hlogV_gt2
    linarith
  intro N' hN'_lo _hN'_hi
  have hN'_ge1 : (1 : ℝ) ≤ (N' : ℝ) := le_trans (Real.one_le_rpow hx1 (by norm_num)) hN'_lo
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by linarith
  set S := (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)
  have hrankin : (S.card : ℝ) ≤ (N' : ℝ) ^ σ * ∑ b ∈ S, (b : ℝ) ^ (-σ) := by
    calc (S.card : ℝ) = ∑ _b ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ b ∈ S, ((N' : ℝ) / (b : ℝ)) ^ σ := by
          refine Finset.sum_le_sum fun b hb => ?_
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
          have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
          have hge1 : 1 ≤ (N' : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr (by exact_mod_cast hb.1.2)
          exact Real.one_le_rpow hge1 hσ_pos.le
      _ = (N' : ℝ) ^ σ * ∑ b ∈ S, (b : ℝ) ^ (-σ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
          have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
          rw [Real.div_rpow hN'_pos.le hb_pos.le, Real.rpow_neg hb_pos.le, div_eq_mul_inv]
  have heuler := le_trans (Erdos1057RankinH1.sum_rpow_neg_le_euler N' V σ hσ_pos)
    (Erdos1057RankinH1.euler_prod_le V hV_ge100)
  have hNσ_bound : (N' : ℝ) ^ (σ - 1) ≤ (Real.log x ^ (2 * K + 40))⁻¹ := by
    have hlogN' : Real.log x / 10 ≤ Real.log (N' : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0 < x) _) hN'_lo
      rw [Real.log_rpow (by linarith : 0 < x)] at h
      linarith
    have hratio : ((2 * K + 40 : ℕ) : ℝ) * Real.log (Real.log x) ≤ Real.log (N' : ℝ) / Real.log (V : ℝ) := by
      have hc10 : ((2 * K + 40 : ℕ) : ℝ) = c / 10 := by
        dsimp [c]; push_cast; ring
      rw [hc10, le_div_iff₀ hlogV_pos]
      calc c / 10 * Real.log (Real.log x) * Real.log (V : ℝ)
          ≤ c / 10 * Real.log (Real.log x) * (Real.log x / (c * Real.log (Real.log x))) :=
            mul_le_mul_of_nonneg_left hlogV_le (by positivity)
        _ = Real.log x / 10 := by field_simp
        _ ≤ Real.log (N' : ℝ) := hlogN'
    rw [Real.rpow_def_of_pos hN'_pos]
    have hexp_eq : Real.log (N' : ℝ) * (σ - 1) = -(Real.log (N' : ℝ) / Real.log (V : ℝ)) := by
      dsimp [σ]; ring
    rw [hexp_eq]
    calc Real.exp (-(Real.log (N' : ℝ) / Real.log (V : ℝ)))
        ≤ Real.exp (-(((2 * K + 40 : ℕ) : ℝ) * Real.log (Real.log x))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (((2 * K + 40 : ℕ) : ℝ) * Real.log (Real.log x)))⁻¹ := Real.exp_neg _
      _ = (Real.log x ^ (2 * K + 40))⁻¹ := by
          rw [Real.exp_nat_mul, Real.exp_log hlogx_pos]
  have hlogV12 : Real.log (V : ℝ) ^ 12 ≤ Real.log x ^ 12 :=
    pow_le_pow_left₀ hlogV_pos.le hlogV_le_logx 12
  have hC0_le : C₀ ≤ Real.log x ^ (K + 28) := by
    calc C₀ ≤ Real.log x := hlogx_geC0
      _ = Real.log x ^ 1 := (pow_one _).symm
      _ ≤ Real.log x ^ (K + 28) := pow_le_pow_right₀ hlogx_gt1.le (by omega)
  have hpow_split : Real.log x ^ (2 * K + 40) = Real.log x ^ K * Real.log x ^ (K + 28) * Real.log x ^ 12 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  calc (S.card : ℝ)
      ≤ (N' : ℝ) ^ σ * (C₀ * Real.log (V : ℝ) ^ 12) :=
        le_trans hrankin (mul_le_mul_of_nonneg_left heuler (Real.rpow_nonneg hN'_pos.le _))
    _ = (N' : ℝ) * ((N' : ℝ) ^ (σ - 1) * (C₀ * Real.log (V : ℝ) ^ 12)) := by
        have : (N' : ℝ) * (N' : ℝ) ^ (σ - 1) = (N' : ℝ) ^ σ := by
          nth_rw 1 [← Real.rpow_one (N' : ℝ)]
          rw [← Real.rpow_add hN'_pos]; ring_nf
        rw [← this]; ring
    _ ≤ (N' : ℝ) * ((Real.log x ^ (2 * K + 40))⁻¹ * (C₀ * Real.log x ^ 12)) := by
        apply mul_le_mul_of_nonneg_left _ hN'_pos.le
        exact mul_le_mul hNσ_bound
          (mul_le_mul_of_nonneg_left hlogV12 (by dsimp [C₀]; positivity))
          (by positivity) (by positivity)
    _ = ((N' : ℝ) / Real.log x ^ K) * (C₀ / Real.log x ^ (K + 28)) := by
        rw [hpow_split]; field_simp
    _ ≤ ((N' : ℝ) / Real.log x ^ K) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_one (pow_pos hlogx_pos _)).mpr hC0_le
    _ = (N' : ℝ) / Real.log x ^ K := mul_one _
