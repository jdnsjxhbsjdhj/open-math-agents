import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Proof of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2`:
Elementary Fundamental Lemma bound for the active Buchstab-sieve discrepancy sums (`r = 0` and
`r = 1`) at fixed endpoint `X = floor(c * x)` using Brun pure sieve (Bonferroni inequalities),
the elementary discrepancy bound `|sum_{d | n} Delta(n; q)| <= 6`, the Euler totient box bound
`sum_{u in box} 1 / phi(q(u)) <= 256`, and the elementary Chebyshev/Mertens upper bound
`sum_{p <= N} 1 / p <= 2 log log N + 4`.
-/

-- Step Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H2
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2

/- Section 1: Elementary Euler totient upper bound on `box` -/

private lemma totient_mul_ge (a b : ℕ) : Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
      have hgtot_pos : 0 < (a.gcd b).totient := Nat.totient_pos.mpr hgpos
      have hgtot_le : (a.gcd b).totient ≤ a.gcd b := Nat.totient_le _
      have heq := Nat.totient_gcd_mul_totient_mul a b
      have hmul : (a.gcd b).totient * (a.totient * b.totient) ≤ (a.gcd b).totient * (a * b).totient := by
        calc (a.gcd b).totient * (a.totient * b.totient)
            ≤ (a.gcd b) * (a.totient * b.totient) := Nat.mul_le_mul_right _ hgtot_le
          _ = a.totient * b.totient * a.gcd b := by ring
          _ = (a.gcd b).totient * (a * b).totient := heq.symm
      exact Nat.le_of_mul_le_mul_left hmul hgtot_pos

private lemma nat_div_totient_eq_powerset_sum {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  have hprod : ((Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hnat : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors n
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hpm1_pos : ∀ p ∈ n.primeFactors, (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' (Finset.prod_pos hpm1_pos).ne']
    linarith
  rw [hratio]
  have hone : ∀ p ∈ n.primeFactors,
      (p : ℝ) / ((p - 1 : ℕ) : ℝ) = 1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_cast : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
      have : p = (p - 1) + 1 := by omega
      exact_mod_cast this
    have hne : ((p - 1 : ℕ) : ℝ) ≠ 0 := (hpm1_pos p hp).ne'
    rw [hp_cast]; field_simp
  rw [Finset.prod_congr rfl hone, Finset.prod_one_add]

private lemma sum_div_totient_le (B : ℕ) :
    ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) ≤ 3 * (B : ℝ) := by
  let P := (Finset.Icc 1 B).filter Nat.Prime
  have hsub_pf : ∀ n ∈ Finset.Icc 1 B, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hnI := Finset.mem_Icc.mp hn
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le,
      le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hnI.2⟩, hpr⟩
  have hrewrite : ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ T ∈ P.powerset,
        (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    have hstep1 : ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) =
        ∑ n ∈ Finset.Icc 1 B, ∑ T ∈ P.powerset,
          if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [nat_div_totient_eq_powerset_sum (Finset.mem_Icc.mp hn).1, ← Finset.sum_filter]
      congr 1; ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hTn
        refine ⟨hTn.trans (hsub_pf n hn), Finset.prod_primes_dvd n
          (fun p hp => (Nat.prime_of_mem_primeFactors (hTn hp)).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (hTn hp))⟩
      · rintro ⟨hTP, hdvd⟩ p hpT
        have hp_prime : p.Prime := (Finset.mem_filter.mp (hTP hpT)).2
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (Finset.dvd_prod_of_mem _ hpT) hdvd,
          by have := (Finset.mem_Icc.mp hn).1; omega⟩
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hrewrite]
  have hmult_card : ∀ T ∈ P.powerset,
      (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) ≤
        (B : ℝ) / (∏ p ∈ T, (p : ℝ)) := by
    intro T hTP
    set d := ∏ p ∈ T, p
    have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hTP hp)).2.pos)
    have hcard_nat : ((Finset.Icc 1 B).filter (fun n => d ∣ n)).card ≤ B / d := by
      have himg : (Finset.Icc 1 B).filter (fun n => d ∣ n) ⊆ (Finset.Icc 1 (B / d)).image (fun k => d * k) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨hn1, hnB⟩, k, rfl⟩ := hn
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < d * k),
          (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnB)⟩, rfl⟩
      calc ((Finset.Icc 1 B).filter (fun n => d ∣ n)).card
          ≤ ((Finset.Icc 1 (B / d)).image (fun k => d * k)).card := Finset.card_le_card himg
        _ ≤ (Finset.Icc 1 (B / d)).card := Finset.card_image_le
        _ ≤ B / d := by simp only [Nat.card_Icc, Nat.add_sub_cancel, le_refl]
    have hcast : (∏ p ∈ T, (p : ℝ)) = (d : ℝ) := by simp [d]
    rw [hcast]
    exact le_trans (by exact_mod_cast hcard_nat) Nat.cast_div_le
  have hbound1 : ∑ T ∈ P.powerset,
      (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
        (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤
      (B : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_le_sum (fun T hTP => ?_)
    have hprod_nn : 0 ≤ ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    calc (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
        ≤ ((B : ℝ) / (∏ p ∈ T, (p : ℝ))) * (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hmult_card T hTP) hprod_nn
      _ = (B : ℝ) * ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
          congr 1; refine Finset.prod_congr rfl (fun p _ => by ring)
  have hprod_le_exp : ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) ≤ Real.exp 1 := by
    calc ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))
        ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => ?_)
          linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))]
      _ = Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := (Real.exp_sum P _).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hsub2 : P ⊆ Finset.Icc 2 B := fun p hp =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
          calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))
              ≤ ∑ k ∈ Finset.Icc 2 B, (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
            _ ≤ 1 := by
                have htelesc : ∀ m : ℕ, ∑ k ∈ Finset.Icc 2 m,
                    (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ih =>
                    cases m with
                    | zero => simp
                    | succ r =>
                      have hsum_eq : ∑ k ∈ Finset.Icc 2 (r + 2),
                          (1 : ℝ) / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) = 1 - (1 : ℝ) / ((r + 2 : ℕ) : ℝ) := by
                        clear ih
                        induction r with
                        | zero => norm_num [Finset.Icc_self]
                        | succ j ihj =>
                          have hsplit : Finset.Icc 2 (j + 3) = insert (j + 3) (Finset.Icc 2 (j + 2)) := by
                            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                          rw [hsplit, Finset.sum_insert (by simp), ihj]
                          have hne1 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
                          have hne2 : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
                          have hsub1 : ((j + 3 - 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by norm_cast
                          rw [hsub1]
                          have hcast : ((j + 3 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
                          rw [hcast]; field_simp; ring
                      rw [hsum_eq]
                      have : (0 : ℝ) ≤ (1 : ℝ) / ((r + 2 : ℕ) : ℝ) := by positivity
                      linarith
                exact htelesc B
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc ∑ T ∈ P.powerset,
        (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
      ≤ (B : ℝ) * Real.exp 1 := le_trans hbound1 (mul_le_mul_of_nonneg_left hprod_le_exp (Nat.cast_nonneg B))
    _ ≤ (B : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp3 (Nat.cast_nonneg B)
    _ = 3 * (B : ℝ) := by ring

private lemma sum_inv_totient_Ioc_le {A B : ℕ} (hA : 1 ≤ A) (hBA : (B : ℝ) ≤ (4 / 3 : ℝ) * (A : ℝ)) :
    ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 4 := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  calc ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / (Nat.totient n : ℝ)
      ≤ ∑ n ∈ Finset.Ioc A B, ((n : ℝ) / (A : ℝ)) / (Nat.totient n : ℝ) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have h1le : (1 : ℝ) ≤ (n : ℝ) / (A : ℝ) :=
          (one_le_div hApos).mpr (by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le)
        exact div_le_div_of_nonneg_right h1le (Nat.cast_nonneg _)
    _ = (1 / (A : ℝ)) * ∑ n ∈ Finset.Ioc A B, (n : ℝ) / (Nat.totient n : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ (1 / (A : ℝ)) * ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro n hn; have h := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    _ ≤ (1 / (A : ℝ)) * (3 * (B : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_div_totient_le B) (by positivity)
    _ ≤ (1 / (A : ℝ)) * (3 * ((4 / 3 : ℝ) * (A : ℝ))) := by gcongr
    _ = 4 := by field_simp

private lemma sum_inv_totient_box_le
    (Ir Is It Im : Finset ℕ)
    (hIr : ∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ) ≤ 4)
    (hIs : ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) ≤ 4)
    (hIt : ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) ≤ 4)
    (hIm : ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) ≤ 4)
    (hIr0 : ∀ r ∈ Ir, 0 < r) (hIs0 : ∀ s ∈ Is, 0 < s)
    (hIt0 : ∀ t ∈ It, 0 < t) (hIm0 : ∀ m ∈ Im, 0 < m) :
    ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256 := by
  have hpt : ∀ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤
        ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
          ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) := by
    intro u hu
    have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hu).1
    have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have hu3 : u.2.2.1 ∈ It :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
    have hu4 : u.2.2.2 ∈ Im :=
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
    have hp1 : 0 < Nat.totient u.1 := Nat.totient_pos.mpr (hIr0 u.1 hu1)
    have hp2 : 0 < Nat.totient u.2.1 := Nat.totient_pos.mpr (hIs0 u.2.1 hu2)
    have hp3 : 0 < Nat.totient u.2.2.1 := Nat.totient_pos.mpr (hIt0 u.2.2.1 hu3)
    have hp4 : 0 < Nat.totient u.2.2.2 := Nat.totient_pos.mpr (hIm0 u.2.2.2 hu4)
    have hmul : Nat.totient u.1 * Nat.totient u.2.1 * Nat.totient u.2.2.1 * Nat.totient u.2.2.2 ≤
        Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) := by
      have h12 := totient_mul_ge u.1 u.2.1
      have h123 := le_trans (Nat.mul_le_mul_right _ h12) (totient_mul_ge (u.1 * u.2.1) u.2.2.1)
      exact le_trans (Nat.mul_le_mul_right _ h123) (totient_mul_ge (u.1 * u.2.1 * u.2.2.1) u.2.2.2)
    have hmul_r : ((Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
        (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ)) ≤
        (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) := by exact_mod_cast hmul
    calc (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)
        ≤ (1 : ℝ) / ((Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
            (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hmul_r
      _ = ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
            ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) := by field_simp
  calc ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)
      ≤ ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
          ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
            ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ)) * (∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ)) *
          (∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ)) * (∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ)) := by
        simp_rw [Finset.sum_product]
        have h1 : ∀ r s t, ∑ m ∈ Im,
            ((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ)) *
              ((1 : ℝ) / (Nat.totient t : ℝ)) * ((1 : ℝ) / (Nat.totient m : ℝ)) =
            (((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ)) *
              ((1 : ℝ) / (Nat.totient t : ℝ))) * ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) :=
          fun r s t => (Finset.mul_sum Im _ _).symm
        simp_rw [h1, ← Finset.sum_mul]
        congr 1
        have h2 : ∀ r s, ∑ t ∈ It,
            ((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ)) *
              ((1 : ℝ) / (Nat.totient t : ℝ)) =
            (((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ))) *
              ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) :=
          fun r s => (Finset.mul_sum It _ _).symm
        simp_rw [h2, ← Finset.sum_mul]
        congr 1
        have h3 : ∀ r, ∑ s ∈ Is,
            ((1 : ℝ) / (Nat.totient r : ℝ)) * ((1 : ℝ) / (Nat.totient s : ℝ)) =
            ((1 : ℝ) / (Nat.totient r : ℝ)) * ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) :=
          fun r => (Finset.mul_sum Is _ _).symm
        simp_rw [h3, ← Finset.sum_mul]
    _ ≤ 4 * 4 * 4 * 4 := by
        have h1 : 0 ≤ ∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have h2 : 0 ≤ ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have h3 : 0 ≤ ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have h4 : 0 ≤ ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        gcongr
    _ = 256 := by norm_num

/- Section 2: Elementary Discrepancy Bound <= 6 -/

private lemma two_pow_omega_le_two_totient {q : ℕ} (hq : 1 ≤ q) :
    2 ^ q.primeFactors.card ≤ 2 * Nat.totient q := by
  have hprod_ge : ∏ p ∈ q.primeFactors, (p - 1) ≤ Nat.totient q := by
    have hmul := Nat.totient_mul_prod_primeFactors q
    have hrad_dvd : (∏ p ∈ q.primeFactors, p) ∣ q :=
      Finset.prod_primes_dvd q (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors hp)
    have hrad_le : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd (by omega) hrad_dvd
    have hrad_pos : 0 < ∏ p ∈ q.primeFactors, p :=
      Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    have hle : (∏ p ∈ q.primeFactors, (p - 1)) * (∏ p ∈ q.primeFactors, p) ≤
        Nat.totient q * (∏ p ∈ q.primeFactors, p) := by
      rw [hmul, mul_comm q]
      exact Nat.mul_le_mul_left _ hrad_le
    exact Nat.le_of_mul_le_mul_right hle hrad_pos
  have h2_le : 2 ^ q.primeFactors.card ≤ 2 * ∏ p ∈ q.primeFactors, (p - 1) := by
    by_cases h2 : 2 ∈ q.primeFactors
    · have herase : q.primeFactors = insert 2 (q.primeFactors.erase 2) := (Finset.insert_erase h2).symm
      conv_lhs => rw [herase, Finset.card_insert_of_notMem (Finset.notMem_erase 2 _), pow_succ']
      conv_rhs => rw [herase, Finset.prod_insert (Finset.notMem_erase 2 _)]
      norm_num
      calc 2 ^ (q.primeFactors.erase 2).card
          = ∏ _p ∈ q.primeFactors.erase 2, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors.erase 2, (p - 1) := by
            refine Finset.prod_le_prod' (fun p hp => ?_)
            have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
            have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
            have hp2 := hpr.two_le
            omega
    · calc 2 ^ q.primeFactors.card
          = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, (p - 1) := by
            refine Finset.prod_le_prod' (fun p hp => ?_)
            have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hne2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
            have hp2 := hpr.two_le
            omega
        _ ≤ 2 * ∏ p ∈ q.primeFactors, (p - 1) := by omega
  omega

private lemma card_modEq_Icc_error (M q r : ℕ) (hq : 1 ≤ q) :
    |(((Finset.Icc 1 M).filter (fun k => k ≡ r [MOD q])).card : ℝ) - (M : ℝ) / (q : ℝ)| ≤ 1 := by
  have hblock : ∀ a : ℕ, ((Finset.Icc (a + 1) (a + q)).filter (fun k => k ≡ r [MOD q])).card = 1 := by
    intro a
    let r' := r % q
    let t := (q + r' - (a + 1) % q) % q
    let k0 := a + 1 + t
    have hk0_mem : k0 ∈ (Finset.Icc (a + 1) (a + q)).filter (fun k => k ≡ r [MOD q]) := by
      have ht_lt : t < q := Nat.mod_lt _ (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.ModEq]
      have hsub : (a + 1) % q < q := Nat.mod_lt _ (by omega)
      have hr'_lt : r' < q := Nat.mod_lt _ (by omega)
      have hadd : (a + 1) % q + (q + r' - (a + 1) % q) = q + r' := by omega
      calc (a + 1 + t) % q
          = ((a + 1) % q + t % q) % q := Nat.add_mod _ _ _
        _ = ((a + 1) % q + (q + r' - (a + 1) % q) % q) % q := by dsimp [t]; rw [Nat.mod_mod]
        _ = (((a + 1) % q) % q + (q + r' - (a + 1) % q) % q) % q := by rw [Nat.mod_mod]
        _ = ((a + 1) % q + (q + r' - (a + 1) % q)) % q := (Nat.add_mod _ _ _).symm
        _ = (q + r') % q := by rw [hadd]
        _ = r' % q := Nat.add_mod_left q r'
        _ = r' := Nat.mod_eq_of_lt hr'_lt
    have huniq : ∀ k ∈ (Finset.Icc (a + 1) (a + q)).filter (fun k => k ≡ r [MOD q]), k = k0 := by
      intro k hk
      have hk1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hk2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk0_mem).1
      have hmod : k ≡ k0 [MOD q] := (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hk0_mem).2.symm
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : q ∣ k0 - k := (Nat.modEq_iff_dvd' hlt.le).mp hmod
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hdvd : q ∣ k - k0 := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    have hsing : (Finset.Icc (a + 1) (a + q)).filter (fun k => k ≡ r [MOD q]) = {k0} := by
      ext k; simp only [Finset.mem_singleton]
      exact ⟨huniq k, fun h => h ▸ hk0_mem⟩
    rw [hsing, Finset.card_singleton]
  have hfull : ∀ m : ℕ, ((Finset.Icc 1 (m * q)).filter (fun k => k ≡ r [MOD q])).card = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hunion : Finset.Icc 1 ((m + 1) * q) = Finset.Icc 1 (m * q) ∪ Finset.Icc (m * q + 1) (m * q + q) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; rw [add_mul, one_mul]; omega
      have hdisj : Disjoint (Finset.Icc 1 (m * q)) (Finset.Icc (m * q + 1) (m * q + q)) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, hblock (m * q)]
  have hlo : M / q ≤ ((Finset.Icc 1 M).filter (fun k => k ≡ r [MOD q])).card := by
    rw [← hfull (M / q)]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢
    exact ⟨hk.1, le_trans hk.2 (Nat.div_mul_le_self M q)⟩
  have hhi : ((Finset.Icc 1 M).filter (fun k => k ≡ r [MOD q])).card ≤ M / q + 1 := by
    rw [← hfull (M / q + 1)]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢
    have hlt : M < (M / q + 1) * q := by
      have := Nat.div_add_mod M q
      have := Nat.mod_lt M (by omega : 0 < q)
      nlinarith
    exact ⟨hk.1, by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdiv1 : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := Nat.cast_div_le
  have hdiv2 : (M : ℝ) / (q : ℝ) < ((M / q : ℕ) : ℝ) + 1 := by
    have hlt : M < (M / q + 1) * q := by
      have := Nat.div_add_mod M q; have := Nat.mod_lt M (by omega : 0 < q); nlinarith
    have hlt_r : (M : ℝ) < (((M / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hlt
    exact (div_lt_iff₀ hqpos).mpr hlt_r
  have hlo_r : ((M / q : ℕ) : ℝ) ≤ (((Finset.Icc 1 M).filter (fun k => k ≡ r [MOD q])).card : ℝ) := by
    exact_mod_cast hlo
  have hhi_r : (((Finset.Icc 1 M).filter (fun k => k ≡ r [MOD q])).card : ℝ) ≤ ((M / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhi
  rw [abs_le]; constructor <;> linarith

private lemma card_coprime_Icc_error (M q : ℕ) (hq : 1 ≤ q) :
    |(((Finset.Icc 1 M).filter (fun k => Nat.Coprime k q)).card : ℝ) / (Nat.totient q : ℝ) -
      (M : ℝ) / (q : ℝ)| ≤ 2 := by
  have hcop_mob : ∀ k ∈ Finset.Icc 1 M,
      (if Nat.Coprime k q then (1 : ℝ) else 0) =
        ∑ T ∈ q.primeFactors.powerset, if (∏ p ∈ T, p) ∣ k then (-1 : ℝ) ^ T.card else 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hfilt : q.primeFactors.powerset.filter (fun T => (∏ p ∈ T, p) ∣ k) =
        (q.primeFactors.filter (fun p => p ∣ k)).powerset := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hTq, hdvd⟩ p hpT
        exact Finset.mem_filter.mpr ⟨hTq hpT, dvd_trans (Finset.dvd_prod_of_mem _ hpT) hdvd⟩
      · intro hT
        refine ⟨fun p hp => (Finset.mem_filter.mp (hT hp)).1, ?_⟩
        refine Finset.prod_primes_dvd k
          (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hT hp)).1).prime)
          (fun p hp => (Finset.mem_filter.mp (hT hp)).2)
    rw [← Finset.sum_filter, hfilt]
    have hprod : ∑ T ∈ (q.primeFactors.filter (fun p => p ∣ k)).powerset, (-1 : ℝ) ^ T.card =
        ∏ _p ∈ q.primeFactors.filter (fun p => p ∣ k), (1 + (-1 : ℝ)) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl (fun T _ => by simp)
    rw [hprod]
    by_cases hcop : Nat.Coprime k q
    · rw [if_pos hcop]
      have hempty : q.primeFactors.filter (fun p => p ∣ k) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp hpk
        have hpd : p ∣ k.gcd q := Nat.dvd_gcd hpk (Nat.dvd_of_mem_primeFactors hp)
        rw [hcop.gcd_eq_one] at hpd
        exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.eq_one_of_dvd_one hpd)
      rw [hempty, Finset.prod_empty]
    · rw [if_neg hcop]
      have hgcd_gt1 : k.gcd q ≠ 1 := hcop
      have hmf_pr := Nat.minFac_prime hgcd_gt1
      have hmf_dvd := Nat.minFac_dvd (k.gcd q)
      have hmem : (k.gcd q).minFac ∈ q.primeFactors.filter (fun p => p ∣ k) := by
        refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hmf_pr, dvd_trans hmf_dvd (Nat.gcd_dvd_right k q), by omega⟩,
          dvd_trans hmf_dvd (Nat.gcd_dvd_left k q)⟩
      exact (Finset.prod_eq_zero hmem (by norm_num)).symm
  have hsum_eq : (((Finset.Icc 1 M).filter (fun k => Nat.Coprime k q)).card : ℝ) =
      ∑ T ∈ q.primeFactors.powerset, (-1 : ℝ) ^ T.card * ((M / (∏ p ∈ T, p) : ℕ) : ℝ) := by
    have h1 : (((Finset.Icc 1 M).filter (fun k => Nat.Coprime k q)).card : ℝ) =
        ∑ k ∈ Finset.Icc 1 M, if Nat.Coprime k q then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Finset.sum_congr rfl hcop_mob, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    set D := ∏ p ∈ T, p
    have hD_pos : 0 < D := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)).pos)
    have hcard : ((Finset.Icc 1 M).filter (fun k => D ∣ k)).card = M / D := by
      have heq : (Finset.Icc 1 M).filter (fun k => D ∣ k) = (Finset.Icc 1 (M / D)).image (fun j => D * j) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hk1, hkM⟩, j, rfl⟩
          exact ⟨j, ⟨Nat.pos_of_mul_pos_left (by omega : 0 < D * j),
            (Nat.le_div_iff_mul_le hD_pos).mpr (by linarith)⟩, rfl⟩
        · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
          exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le hD_pos).mp hjM |>.trans_eq' (mul_comm j D)⟩, dvd_mul_right D j⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ hD_pos.ne' hab)]
      simp [Nat.card_Icc]
    exact_mod_cast hcard
  have hmain_eq : (M : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) =
      ∑ T ∈ q.primeFactors.powerset, (-1 : ℝ) ^ T.card * ((M : ℝ) / (∏ p ∈ T, (p : ℝ))) := by
    have hprod_tot : ((Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ)) =
        (q : ℝ) * ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) := by
      have hnat : ((Nat.totient q * ∏ p ∈ q.primeFactors, p : ℕ) : ℝ) =
          ((q * ∏ p ∈ q.primeFactors, (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.totient_mul_prod_primeFactors q
      simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hpp_ne : (∏ p ∈ q.primeFactors, (p : ℝ)) ≠ 0 :=
      (Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)).ne'
    have hratio : (Nat.totient q : ℝ) / (q : ℝ) = ∏ p ∈ q.primeFactors, (1 + (-1 : ℝ) / (p : ℝ)) := by
      have hstep : ∀ p ∈ q.primeFactors,
          1 + (-1 : ℝ) / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
        intro p hp
        have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
        have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
        have hpne : (p : ℝ) ≠ 0 := by positivity
        field_simp; linarith
      rw [Finset.prod_congr rfl hstep, Finset.prod_div_distrib, div_eq_div_iff hq_ne hpp_ne]
      linarith
    rw [hratio, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.prod_div_distrib, Finset.prod_const]
    ring
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hdiff : (((Finset.Icc 1 M).filter (fun k => Nat.Coprime k q)).card : ℝ) -
      (M : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) =
      ∑ T ∈ q.primeFactors.powerset, (-1 : ℝ) ^ T.card *
        (((M / (∏ p ∈ T, p) : ℕ) : ℝ) - (M : ℝ) / (∏ p ∈ T, (p : ℝ))) := by
    rw [hsum_eq, hmain_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun T _ => by ring)
  have hnum_le : |(((Finset.Icc 1 M).filter (fun k => Nat.Coprime k q)).card : ℝ) -
      (M : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ))| ≤ (2 ^ q.primeFactors.card : ℝ) := by
    rw [hdiff]
    calc |∑ T ∈ q.primeFactors.powerset, (-1 : ℝ) ^ T.card *
            (((M / (∏ p ∈ T, p) : ℕ) : ℝ) - (M : ℝ) / (∏ p ∈ T, (p : ℝ)))|
        ≤ ∑ T ∈ q.primeFactors.powerset, |(-1 : ℝ) ^ T.card *
            (((M / (∏ p ∈ T, p) : ℕ) : ℝ) - (M : ℝ) / (∏ p ∈ T, (p : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ q.primeFactors.powerset, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          set D := ∏ p ∈ T, p
          have hD_pos : 0 < D := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)).pos)
          have hD_cast : (∏ p ∈ T, (p : ℝ)) = (D : ℝ) := by simp [D]
          rw [hD_cast]
          have h1 : ((M / D : ℕ) : ℝ) ≤ (M : ℝ) / (D : ℝ) := Nat.cast_div_le
          have h2 : (M : ℝ) / (D : ℝ) - 1 < ((M / D : ℕ) : ℝ) := by
            have hlt : M < (M / D + 1) * D := by
              have := Nat.div_add_mod M D; have := Nat.mod_lt M hD_pos; nlinarith
            have hlt_r : (M : ℝ) < (((M / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hlt
            have := (div_lt_iff₀ (by exact_mod_cast hD_pos : (0 : ℝ) < (D : ℝ))).mpr hlt_r
            linarith
          rw [abs_le]; constructor <;> linarith
      _ = (2 ^ q.primeFactors.card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h2om : (2 ^ q.primeFactors.card : ℝ) ≤ 2 * (Nat.totient q : ℝ) := by
    exact_mod_cast two_pow_omega_le_two_totient hq
  have hrew : (((Finset.Icc 1 M).filter (fun k => Nat.Coprime k q)).card : ℝ) / (Nat.totient q : ℝ) -
      (M : ℝ) / (q : ℝ) =
      ((((Finset.Icc 1 M).filter (fun k => Nat.Coprime k q)).card : ℝ) -
        (M : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ))) / (Nat.totient q : ℝ) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos hphi_pos, div_le_iff₀ hphi_pos]
  linarith

private lemma elem_discrepancy_le_six (X q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    |∑ n ∈ (Finset.Ioc 1 X).filter (fun n => d ∣ n),
      ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
       (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0))| ≤ 6 := by
  by_cases hcop : Nat.Coprime d q
  · -- Rewrite sum over Icc 1 X, separating n = 1
    have hIcc_diff : |(∑ n ∈ (Finset.Ioc 1 X).filter (fun n => d ∣ n),
        ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
         (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0))) -
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
        ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
         (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)))| ≤ 2 := by
      by_cases hX0 : X = 0
      · subst hX0; simp
      · have hsplit : Finset.Icc 1 X = insert 1 (Finset.Ioc 1 X) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        have hnot : (1 : ℕ) ∉ Finset.Ioc 1 X := by simp
        rw [hsplit, Finset.filter_insert]
        split_ifs with hd1
        · rw [Finset.sum_insert (by simp [hnot])]
          have hphi1 : (1 : ℝ) / (Nat.totient q : ℝ) ≤ 1 := by
            have h1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
            exact div_le_one_of_le₀ h1 (by positivity)
          have hsub : ∀ a b : ℝ, |a - (b + a)| = |b| := fun a b => by ring_nf; exact abs_neg b
          rw [hsub]
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith [show (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ) by positivity]
        · simp
    -- Reindex (Icc 1 X).filter (d ∣ ·) as k ∈ Icc 1 (X / d) via n = d * k
    have hbij : (Finset.Icc 1 X).filter (fun n => d ∣ n) = (Finset.Icc 1 (X / d)).image (fun k => d * k) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnX⟩, k, rfl⟩
        exact ⟨k, ⟨Nat.pos_of_mul_pos_left (by omega : 0 < d * k),
          (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
        exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hkX |>.trans_eq' (mul_comm k d)⟩,
          dvd_mul_right d k⟩
    -- Find inverse r of d mod q: d * r ≡ 1 [MOD q]
    have hinv : ∃ r : ℕ, d * r ≡ 1 [MOD q] := by
      have : NeZero q := ⟨by omega⟩
      let u := ZMod.unitOfCoprime d hcop
      refine ⟨(u⁻¹ : (ZMod q)ˣ).val.val, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have hcast : ((u⁻¹ : (ZMod q)ˣ).val.val : ZMod q) = (u⁻¹ : (ZMod q)ˣ).val := ZMod.natCast_zmod_val _
      rw [hcast]
      have hdu : (d : ZMod q) = (u : ZMod q) := rfl
      rw [hdu]
      exact_mod_cast Units.mul_inv u
    obtain ⟨r, hr⟩ := hinv
    have hmod_iff : ∀ k : ℕ, (d * k ≡ 1 [MOD q]) ↔ (k ≡ r [MOD q]) := by
      intro k
      constructor
      · intro hdk
        have h1 : r * (d * k) ≡ r * 1 [MOD q] := hdk.mul_left r
        have h2 : (d * r) * k ≡ 1 * k [MOD q] := hr.mul_right k
        have heq : r * (d * k) = (d * r) * k := by ring
        rw [heq, mul_one] at h1
        rw [one_mul] at h2
        exact h2.symm.trans h1
      · intro hkr
        exact (hkr.mul_left d).trans hr
    have hcop_iff : ∀ k : ℕ, Nat.Coprime (d * k) q ↔ Nat.Coprime k q := by
      intro k
      exact ⟨fun h => h.coprime_dvd_left (dvd_mul_left k d), fun h => hcop.mul_left h⟩
    have hsum_Icc : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
        ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
         (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)) =
        (((Finset.Icc 1 (X / d)).filter (fun k => k ≡ r [MOD q])).card : ℝ) -
        (((Finset.Icc 1 (X / d)).filter (fun k => Nat.Coprime k q)).card : ℝ) / (Nat.totient q : ℝ) := by
      rw [hbij, Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ (by omega) hab), Finset.sum_sub_distrib]
      congr 1
      · simp_rw [hmod_iff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      · simp_rw [hcop_iff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hIcc_bound : |∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
        ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
         (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0))| ≤ 3 := by
      rw [hsum_Icc]
      have h1 := card_modEq_Icc_error (X / d) q r hq
      have h2 := card_coprime_Icc_error (X / d) q hq
      have hsplit : (((Finset.Icc 1 (X / d)).filter (fun k => k ≡ r [MOD q])).card : ℝ) -
          (((Finset.Icc 1 (X / d)).filter (fun k => Nat.Coprime k q)).card : ℝ) / (Nat.totient q : ℝ) =
          ((((Finset.Icc 1 (X / d)).filter (fun k => k ≡ r [MOD q])).card : ℝ) - ((X / d : ℕ) : ℝ) / (q : ℝ)) -
          ((((Finset.Icc 1 (X / d)).filter (fun k => Nat.Coprime k q)).card : ℝ) / (Nat.totient q : ℝ) -
            ((X / d : ℕ) : ℝ) / (q : ℝ)) := by ring
      rw [hsplit]
      calc |_ - _| ≤ |_| + |_| := abs_sub _ _
        _ ≤ 1 + 2 := add_le_add h1 h2
        _ = 3 := by norm_num
    have htri := abs_sub_le
      (∑ n ∈ (Finset.Ioc 1 X).filter (fun n => d ∣ n),
        ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
         (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)))
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
        ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
         (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0))) 0
    simp only [sub_zero] at htri
    linarith
  · -- Not coprime: every multiple of d fails both n ≡ 1 [MOD q] and Coprime n q
    have hzero : ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => d ∣ n),
        ((if n ≡ 1 [MOD q] then (1 : ℝ) else 0) -
         (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      have hdn : d ∣ n := (Finset.mem_filter.mp hn).2
      have hncop : ¬ Nat.Coprime n q := fun h => hcop (h.coprime_dvd_left hdn)
      have hnmod : ¬ (n ≡ 1 [MOD q]) := by
        intro hmod
        apply hncop
        have h1 : n.gcd q = (1 : ℕ).gcd q := Nat.ModEq.gcd_eq hmod
        simpa [Nat.Coprime] using h1
      simp [hncop, hnmod]
    rw [hzero, abs_zero]; norm_num

/- Section 3: Brun Pure Sieve (Bonferroni Inequalities) -/

private lemma alt_choose_sum (N k : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose N j : ℝ) =
      (-1 : ℝ) ^ k * (Nat.choose (N - 1) k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hN' : N = (N - 1) + 1 := by omega
    conv_lhs => rhs; rw [hN', Nat.choose_succ_succ]
    push_cast
    rw [pow_succ]
    ring

private lemma primeFactors_prod_primes_h2 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq_pr := hs q hq
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr (fun hd => hne ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one))
    rw [hcop.primeFactors_mul, hp.primeFactors, ih hs, Finset.singleton_union]

private lemma prod_primeFactors_eq_of_squarefree_h2 {g : ℕ} (hg : Squarefree g) :
    ∏ p ∈ g.primeFactors, p = g := by
  have hg0 : g ≠ 0 := hg.ne_zero
  have h1 := Nat.prod_primeFactors_pow_factorization hg0
  have hfac : ∀ p ∈ g.primeFactors, g.factorization p = 1 := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ g.factorization p := by
      have hpos : g.factorization p ≠ 0 := (Finsupp.mem_support_iff).mp (by rwa [Nat.support_factorization])
      omega
    have hle1 : g.factorization p ≤ 1 := by
      by_contra hgt
      have hpp : p ^ 2 ∣ g := dvd_trans (pow_dvd_pow p (by omega : 2 ≤ g.factorization p)) (Nat.ordProj_dvd g p)
      rw [sq] at hpp
      exact hp_pr.not_isUnit (hg p hpp)
    omega
  calc ∏ p ∈ g.primeFactors, p
      = ∏ p ∈ g.primeFactors, p ^ (g.factorization p) :=
        Finset.prod_congr rfl (fun p hp => by rw [hfac p hp, pow_one])
    _ = g := h1.symm

private lemma brun_sum_eq_alt_choose (z₀ R k m : ℕ) (hz₀ : 1 ≤ z₀) (hk : k ≤ 2 * R) (hm : 1 ≤ m) :
    ∑ e ∈ (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
        Squarefree e ∧ e.primeFactors.card ≤ k ∧ ∀ p ∈ e.primeFactors, p ≤ z₀),
      (if e ∣ m then (-1 : ℝ) ^ e.primeFactors.card else 0) =
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose (m.primeFactors.filter (fun p => p ≤ z₀)).card j : ℝ) := by
  let Pm := m.primeFactors.filter (fun p => p ≤ z₀)
  let E_k := (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
    Squarefree e ∧ e.primeFactors.card ≤ k ∧ ∀ p ∈ e.primeFactors, p ≤ z₀)
  have hfilt : E_k.filter (fun e => e ∣ m) =
      (Pm.powerset.filter (fun T => T.card ≤ k)).image (fun T => ∏ p ∈ T, p) := by
    ext e
    simp only [E_k, Pm, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hsq, hcard, hle⟩, hem⟩
      refine ⟨e.primeFactors, ⟨fun p hp => ?_, hcard⟩, prod_primeFactors_eq_of_squarefree_h2 hsq⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_trans (Nat.dvd_of_mem_primeFactors hp) hem, by omega⟩, hle p hp⟩
    · rintro ⟨T, ⟨hTPm, hTcard⟩, rfl⟩
      have hTpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hTPm hp)).1
      have hTle : ∀ p ∈ T, p ≤ z₀ := fun p hp => (Finset.mem_filter.mp (hTPm hp)).2
      have hpf : (∏ p ∈ T, p).primeFactors = T := primeFactors_prod_primes_h2 T hTpr
      have hsq : Squarefree (∏ p ∈ T, p) := by
        have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp
          | @insert p s hps ih =>
            rw [Finset.prod_insert hps]
            have hp : p.Prime := hS p (Finset.mem_insert_self p s)
            have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
            have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right (fun q hq => by
              have hne : p ≠ q := fun heq => hps (heq ▸ hq)
              exact (hp.coprime_iff_not_dvd).mpr (fun hd =>
                hne (((hs q hq).eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)))
            exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩
        exact hgen T hTpr
      have hprod_pos : 1 ≤ ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hTpr p hp).pos)
      have hprod_le : ∏ p ∈ T, p ≤ z₀ ^ (2 * R) := by
        calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, z₀ := Finset.prod_le_prod' hTle
          _ = z₀ ^ T.card := by simp
          _ ≤ z₀ ^ (2 * R) := Nat.pow_le_pow_right hz₀ (le_trans hTcard hk)
      refine ⟨⟨⟨hprod_pos, hprod_le⟩, hsq, by rw [hpf]; exact hTcard,
        by rw [hpf]; exact hTle⟩, ?_⟩
      exact Finset.prod_primes_dvd m (fun p hp => (hTpr p hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hTPm hp)).1)
  have hinj : ∀ T₁ ∈ Pm.powerset.filter (fun T => T.card ≤ k),
      ∀ T₂ ∈ Pm.powerset.filter (fun T => T.card ≤ k),
      (∏ p ∈ T₁, p) = (∏ p ∈ T₂, p) → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 := primeFactors_prod_primes_h2 T₁ (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1 hp)).1)
    have h2 := primeFactors_prod_primes_h2 T₂ (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1 hp)).1)
    rw [← h1, ← h2, heq]
  rw [← Finset.sum_filter, hfilt, Finset.sum_image hinj]
  have hcard_eq : ∀ T ∈ Pm.powerset.filter (fun T => T.card ≤ k),
      (-1 : ℝ) ^ (∏ p ∈ T, p).primeFactors.card = (-1 : ℝ) ^ T.card := by
    intro T hT
    rw [primeFactors_prod_primes_h2 T (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp)).1)]
  rw [Finset.sum_congr rfl hcard_eq]
  have hmaps : ∀ T ∈ Pm.powerset.filter (fun T => T.card ≤ k), T.card ∈ Finset.range (k + 1) := by
    intro T hT; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfib : (Pm.powerset.filter (fun T => T.card ≤ k)).filter (fun T => T.card = j) = Pm.powersetCard j := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hj_le⟩, h2⟩
  rw [hfib]
  have hconst : ∀ T ∈ Pm.powersetCard j, (-1 : ℝ) ^ T.card = (-1 : ℝ) ^ j := by
    intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]

private lemma brun_pure_sieve (z₀ R m : ℕ) (hz₀ : 1 ≤ z₀) (hR : 1 ≤ R) (hm : 1 ≤ m) :
    (∑ e ∈ (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
        Squarefree e ∧ e.primeFactors.card ≤ 2 * R - 1 ∧ ∀ p ∈ e.primeFactors, p ≤ z₀),
      (if e ∣ m then (-1 : ℝ) ^ e.primeFactors.card else 0)) ≤
      (if ∀ q ∈ m.primeFactors, z₀ < q then (1 : ℝ) else 0) ∧
    (if ∀ q ∈ m.primeFactors, z₀ < q then (1 : ℝ) else 0) ≤
      (∑ e ∈ (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
        Squarefree e ∧ e.primeFactors.card ≤ 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀),
      (if e ∣ m then (-1 : ℝ) ^ e.primeFactors.card else 0)) := by
  rw [brun_sum_eq_alt_choose z₀ R (2 * R - 1) m hz₀ (by omega) hm,
      brun_sum_eq_alt_choose z₀ R (2 * R) m hz₀ le_rfl hm]
  set N := (m.primeFactors.filter (fun p => p ≤ z₀)).card
  have hN0_iff : (∀ q ∈ m.primeFactors, z₀ < q) ↔ N = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h q hq; have := h q hq; omega
    · intro h q hq; have := h hq; omega
  by_cases hN0 : N = 0
  · have hrough : ∀ q ∈ m.primeFactors, z₀ < q := hN0_iff.mpr hN0
    rw [if_pos hrough, hN0]
    have hsum1 : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ) = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; simp
    rw [hsum1, hsum1]
    exact ⟨le_rfl, le_rfl⟩
  · have hnrough : ¬ (∀ q ∈ m.primeFactors, z₀ < q) := fun h => hN0 (hN0_iff.mp h)
    rw [if_neg hnrough, alt_choose_sum N (2 * R - 1) (by omega), alt_choose_sum N (2 * R) (by omega)]
    have heven : (-1 : ℝ) ^ (2 * R) = 1 := by rw [pow_mul]; norm_num
    have hodd : (-1 : ℝ) ^ (2 * R - 1) = -1 := by
      have h1 : 2 * R = (2 * R - 1) + 1 := by omega
      have h2 : (-1 : ℝ) ^ (2 * R) = (-1 : ℝ) ^ (2 * R - 1) * (-1) := by
        conv_lhs => rw [h1]
        rw [pow_succ]
      linarith
    rw [heven, hodd]
    have hnn1 : (0 : ℝ) ≤ (Nat.choose (N - 1) (2 * R - 1) : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (Nat.choose (N - 1) (2 * R) : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith

/- Section 4: Elementary Chebyshev and Mertens Upper Bound -/

private lemma chebyshev_sum_log_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  -- ∏_{p ≤ N} p^(N / p) ∣ N!
  have hprod_dvd : (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (N / p)) ∣ N.factorial := by
    have hfact_all : ∀ M : ℕ, M.factorial = ∏ x ∈ Finset.Icc 1 M, x := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Nat.factorial_succ, hsplit, Finset.prod_insert (by simp), ih]
    have hpw : ∀ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (N / p) ∣ N.factorial := by
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      have hI : (Finset.Icc 1 (N / p)).image (fun k => p * k) ⊆ Finset.Icc 1 N := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        have hk' := Finset.mem_Icc.mp hk
        exact Finset.mem_Icc.mpr ⟨by nlinarith [hpr.two_le],
          le_trans (Nat.mul_le_mul_left p hk'.2) (Nat.mul_div_le N p)⟩
      rw [hfact_all N]
      have hsub_dvd : (∏ x ∈ (Finset.Icc 1 (N / p)).image (fun k => p * k), x) ∣ ∏ x ∈ Finset.Icc 1 N, x :=
        Finset.prod_dvd_prod_of_subset _ _ _ hI
      refine dvd_trans ?_ hsub_dvd
      rw [Finset.prod_image (fun a _ b _ hab => mul_left_cancel₀ hpr.ne_zero hab),
          Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
      exact dvd_mul_right _ _
    have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ^ (N / p) ∣ N.factorial) →
        (∏ p ∈ S, p ^ (N / p)) ∣ N.factorial := by
      intro S hSpr hSdvd
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p s hps ih =>
        rw [Finset.prod_insert hps]
        have hp : p.Prime := hSpr p (Finset.mem_insert_self p s)
        have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hSpr q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime (p ^ (N / p)) (∏ q ∈ s, q ^ (N / q)) := by
          refine Nat.Coprime.prod_right (fun q hq => ?_)
          have hne : p ≠ q := fun heq => hps (heq ▸ hq)
          exact ((hp.coprime_iff_not_dvd).mpr (fun hd =>
            hne (((hs_pr q hq).eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one))).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (hSdvd p (Finset.mem_insert_self p s))
          (ih hs_pr (fun q hq => hSdvd q (Finset.mem_insert_of_mem hq)))
    exact hgen _ (fun p hp => (Finset.mem_filter.mp hp).2) hpw
  have hle_pow : (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p ^ (N / p)) ≤ N ^ N :=
    le_trans (Nat.le_of_dvd (Nat.factorial_pos N) hprod_dvd) (Nat.factorial_le_pow N)
  have hlog_le : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (N : ℝ) * Real.log (N : ℝ) := by
    have hle_r : (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (N / p))) ≤ (N : ℝ) ^ N := by
      exact_mod_cast hle_pow
    have hpos_l : 0 < ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((p : ℝ) ^ (N / p)) :=
      Finset.prod_pos (fun p hp => pow_pos (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) _)
    have hlog := Real.log_le_log hpos_l hle_r
    rw [Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero)),
        Real.log_pow] at hlog
    simpa only [Real.log_pow] using hlog
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlow : (N : ℝ) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)) ≤
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hpr := (Finset.mem_filter.mp hp).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have hdiv_ge : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have hlt : N < (N / p + 1) * p := by
        have := Nat.div_add_mod N p; have := Nat.mod_lt N hpr.pos; nlinarith
      have hlt_r : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      have := (div_lt_iff₀ hppos).mpr hlt_r
      linarith
    calc (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hdiv_ge hlogp_nn
  have hsum_log : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          exact Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
            (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      _ = (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Real.log (N : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hN))
          have hcard : ((Finset.Icc 1 N).filter Nat.Prime).card ≤ N := by
            calc ((Finset.Icc 1 N).filter Nat.Prime).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
              _ = N := by simp [Nat.card_Icc]
          exact_mod_cast hcard
  have hmul_le : (N : ℝ) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) ≤
      (N : ℝ) * (2 * Real.log (N : ℝ)) := by linarith
  exact le_of_mul_le_mul_left hmul_le hNpos

private lemma mertens_upper_bound (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 * Real.log (Real.log (N : ℝ)) + 4 := by
  let S : ℕ → ℝ := fun m => ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hS_step : ∀ m ≥ 2, S m - S (m - 1) = if m.Prime then Real.log (m : ℝ) / (m : ℝ) else 0 := by
    intro m hm
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    dsimp [S]
    rw [hsplit, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp [hnot])]; ring
    · ring
  have hS1 : S 1 = 0 := by
    dsimp [S]
    have : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro h1 hp; have := hp.two_le; omega
    rw [this, Finset.sum_empty]
  -- Summation by parts from m = 2 to N
  have hab : ∀ M ≥ 2,
      ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        S M / Real.log (M : ℝ) +
        ∑ m ∈ Finset.Icc 2 (M - 1), S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have hfilt2 : (Finset.Icc 1 2).filter Nat.Prime = {2} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, h2⟩, hp⟩; have := hp.two_le; omega
        · rintro rfl; exact ⟨by norm_num, Nat.prime_two⟩
      have hemp : Finset.Icc 2 1 = ∅ := by ext x; simp
      dsimp [S]; rw [hfilt2, hemp, Finset.sum_empty, add_zero, Finset.sum_singleton, Finset.sum_singleton]
      have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      push_cast; field_simp
    | succ k hk ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hsplit2 : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot2 : k ∉ Finset.Icc 2 (k - 1) := by simp; omega
      have hsub_eq : k + 1 - 1 = k := by omega
      rw [hsub_eq, hsplit2, Finset.sum_insert hnot2]
      have hterm : (if (k + 1).Prime then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) else 0) =
          (S (k + 1) - S k) / Real.log ((k + 1 : ℕ) : ℝ) := by
        have hst := hS_step (k + 1) (by omega)
        rw [hsub_eq] at hst
        rw [hst]
        have hlog_ne : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
        split_ifs
        · field_simp
        · simp
      have hlhs : ∑ p ∈ (Finset.Icc 1 (k + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
          (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
            (if (k + 1).Prime then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) else 0) := by
        rw [hsplit, Finset.filter_insert]
        split_ifs with hp
        · rw [Finset.sum_insert (by simp [hnot])]; ring
        · ring
      rw [hlhs, ih, hterm]
      ring
  rw [hab N (by omega)]
  have hSN : S N / Real.log (N : ℝ) ≤ 2 := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [div_le_iff₀ hlogN_pos]
    exact chebyshev_sum_log_div_le N (by omega)
  have hsum_tel : ∑ m ∈ Finset.Icc 2 (N - 1),
      S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
      2 * (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (2 : ℝ))) := by
    have hstep_le : ∀ m ∈ Finset.Icc 2 (N - 1),
        S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
          2 * (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) := by
      intro m hm
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hlm1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
      have hlm_le : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast Nat.le_succ m)
      have hdiff_nn : 0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) := by
        have := one_div_le_one_div_of_le hlm_pos hlm_le; linarith
      have hSm : S m ≤ 2 * Real.log (m : ℝ) := chebyshev_sum_log_div_le m (by omega)
      have h1 : S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
          2 * (1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) := by
        calc S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))
            ≤ (2 * Real.log (m : ℝ)) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hSm hdiff_nn
          _ = 2 * (1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ)) := by field_simp
      have h2 : 1 - Real.log (m : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) ≤
          Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
        have hr_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) := div_pos hlm1_pos hlm_pos
        have hlog_inv := Real.one_sub_inv_le_log_of_pos hr_pos
        rw [inv_div, Real.log_div hlm1_pos.ne' hlm_pos.ne'] at hlog_inv
        exact hlog_inv
      linarith
    have htel : ∀ (K : ℕ), 2 ≤ K → ∑ m ∈ Finset.Icc 2 (K - 1),
        (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) =
        Real.log (Real.log (K : ℝ)) - Real.log (Real.log (2 : ℝ)) := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have : Finset.Icc 2 1 = ∅ := by ext x; simp
        rw [this, Finset.sum_empty]; push_cast; ring
      | succ k hk ih =>
        have hsub : k + 1 - 1 = k := by omega
        have hsplit : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k ∉ Finset.Icc 2 (k - 1) := by simp; omega
        rw [hsub, hsplit, Finset.sum_insert hnot, ih]
        ring
    calc ∑ m ∈ Finset.Icc 2 (N - 1), S m * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))
        ≤ ∑ m ∈ Finset.Icc 2 (N - 1),
            2 * (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) :=
          Finset.sum_le_sum hstep_le
      _ = 2 * ∑ m ∈ Finset.Icc 2 (N - 1),
            (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) := by
          rw [Finset.mul_sum]
      _ = 2 * (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (2 : ℝ))) := by rw [htel N (by omega)]
  have hloglog2 : -1 ≤ Real.log (Real.log (2 : ℝ)) := by
    have hlog2_gt : Real.exp (-1) < Real.log (2 : ℝ) := by
      have hexp : Real.exp (-1) < (1 / 2 : ℝ) := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        norm_num; linarith [Real.exp_one_gt_d9]
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have h1 : (1 : ℝ) < 2 * Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        linarith
      linarith
    have := Real.log_lt_log (Real.exp_pos (-1)) hlog2_gt
    rw [Real.log_exp] at this
    linarith
  linarith

/- Section 5: Symmetric Power Bound and Unified Active-Sum Estimate -/

private lemma factorial_mul_powersetCard_sum_le (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (k : ℕ) :
    ((k.factorial : ℕ) : ℝ) * (∑ T ∈ P.powersetCard k, ∏ p ∈ T, f p) ≤ (∑ p ∈ P, f p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * (∑ T ∈ P.powersetCard (k + 1), ∏ p ∈ T, f p) =
        ∑ q ∈ P, f q * (∑ S ∈ (P.erase q).powersetCard k, ∏ p ∈ S, f p) := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * (∑ T ∈ P.powersetCard (k + 1), ∏ p ∈ T, f p) =
          ∑ T ∈ P.powersetCard (k + 1), ∑ q ∈ T, f q * (∏ p ∈ T.erase q, f p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
        have hterm : ∀ q ∈ T, f q * (∏ p ∈ T.erase q, f p) = ∏ p ∈ T, f p :=
          fun q hq => Finset.mul_prod_erase T f hq
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hlhs]
      let LHS := (P.powersetCard (k + 1)).sigma (fun T => T)
      let RHS := P.sigma (fun q => (P.erase q).powersetCard k)
      rw [Finset.sum_sigma']
      have hrhs_eq : ∑ q ∈ P, f q * (∑ S ∈ (P.erase q).powersetCard k, ∏ p ∈ S, f p) =
          ∑ x ∈ RHS, f x.1 * (∏ p ∈ x.2, f p) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
      rw [hrhs_eq]
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1.erase x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sigma] at hx ⊢
        obtain ⟨hT, hqT⟩ := hx
        obtain ⟨hTP, hTcard⟩ := Finset.mem_powersetCard.mp hT
        refine ⟨hTP hqT, Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase x.2 hTP, ?_⟩⟩
        rw [Finset.card_erase_of_mem hqT, hTcard]; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have hq : x₁.2 = x₂.2 := congr_arg Sigma.fst heq
        have hT : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := eq_of_heq (Sigma.ext_iff.mp heq).2
        have h1 := (Finset.mem_sigma.mp hx₁).2
        have h2 := (Finset.mem_sigma.mp hx₂).2
        have hTeq : x₁.1 = x₂.1 := by
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, hT, hq]
        exact Sigma.ext hTeq (heq_of_eq hq)
      · intro y hy
        rw [Finset.mem_sigma] at hy
        obtain ⟨hqP, hS⟩ := hy
        obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
        have hq_not_S : y.1 ∉ y.2 := fun h => (Finset.mem_erase.mp (hSP h)).1 rfl
        have hT_mem : insert y.1 y.2 ∈ P.powersetCard (k + 1) := by
          refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hqP (hSP.trans (Finset.erase_subset _ _)), ?_⟩
          rw [Finset.card_insert_of_notMem hq_not_S, hScard]
        refine ⟨⟨insert y.1 y.2, y.1⟩, Finset.mem_sigma.mpr ⟨hT_mem, Finset.mem_insert_self y.1 y.2⟩, ?_⟩
        exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hq_not_S))
      · intro _ _; rfl
    have hle : ∑ q ∈ P, f q * (∑ S ∈ (P.erase q).powersetCard k, ∏ p ∈ S, f p) ≤
        (∑ q ∈ P, f q) * (∑ S ∈ P.powersetCard k, ∏ p ∈ S, f p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun q hq => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (hf q hq)
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.erase_subset q P))
        (fun S hS _ => Finset.prod_nonneg (fun p hp => hf p ((Finset.mem_powersetCard.mp hS).1 hp)))
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), mul_assoc, hstep]
    calc ((k.factorial : ℕ) : ℝ) * (∑ q ∈ P, f q * (∑ S ∈ (P.erase q).powersetCard k, ∏ p ∈ S, f p))
        ≤ ((k.factorial : ℕ) : ℝ) * ((∑ q ∈ P, f q) * (∑ S ∈ P.powersetCard k, ∏ p ∈ S, f p)) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = (∑ q ∈ P, f q) * (((k.factorial : ℕ) : ℝ) * (∑ S ∈ P.powersetCard k, ∏ p ∈ S, f p)) := by ring
      _ ≤ (∑ q ∈ P, f q) * (∑ q ∈ P, f q) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
      _ = (∑ q ∈ P, f q) ^ (k + 1) := (pow_succ' _ k).symm

private lemma harmonic_le_one_add_log (w : ℕ) (hw : 1 ≤ w) :
    ∑ d ∈ Finset.Icc 1 w, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (w : ℝ) := by
  induction w, hw using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hr : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos hr
      rw [inv_div, Real.log_div (by positivity) (by positivity)] at h1
      have h2 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]; field_simp; ring
      linarith
    linarith

private lemma single_divisor_brun_bound
    (box : Finset (ℕ × ℕ × ℕ × ℕ)) (X z₀ R a : ℕ) (hz₀ : 1 ≤ z₀) (hR : 1 ≤ R) (ha : 1 ≤ a)
    (hbox_pos : ∀ u ∈ box, 1 ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2)
    (htot : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256) :
    let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
      (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
      (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
    let E2R := (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
      Squarefree e ∧ e.primeFactors.card = 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀)
    |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
      (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * Δ n u| ≤
      6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) +
      256 * ((X : ℝ) / (a : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) + ((z₀ ^ (2 * R) : ℕ) : ℝ)) := by
  intro q Δ E2R
  let Ep := (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
    Squarefree e ∧ e.primeFactors.card ≤ 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀)
  let Em := (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
    Squarefree e ∧ e.primeFactors.card ≤ 2 * R - 1 ∧ ∀ p ∈ e.primeFactors, p ≤ z₀)
  let f (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) : ℝ := if n ≡ 1 [MOD q u] then 1 else 0
  let g (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) : ℝ := if Nat.Coprime n (q u) then 1 / (Nat.totient (q u) : ℝ) else 0
  have hf_nn : ∀ n u, 0 ≤ f n u := fun n u => by dsimp [f]; split_ifs <;> norm_num
  have hg_nn : ∀ n u, 0 ≤ g n u := fun n u => by dsimp [g]; split_ifs <;> positivity
  let wp (m : ℕ) : ℝ := ∑ e ∈ Ep, if e ∣ m then (-1 : ℝ) ^ e.primeFactors.card else 0
  let wm (m : ℕ) : ℝ := ∑ e ∈ Em, if e ∣ m then (-1 : ℝ) ^ e.primeFactors.card else 0
  have hdiff_w : ∀ m, wp m - wm m = ∑ e ∈ E2R, if e ∣ m then (1 : ℝ) else 0 := by
    intro m
    have hsplit : Ep = Em ∪ E2R := by
      ext e; simp only [Ep, Em, E2R, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases heq : e.primeFactors.card = 2 * R
        · exact Or.inr ⟨h1, h2, heq, h4⟩
        · exact Or.inl ⟨h1, h2, by omega, h4⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact ⟨h1, h2, by omega, h4⟩
        · exact ⟨h1, h2, by omega, h4⟩
    have hdisj : Disjoint Em E2R := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Em, E2R, Finset.mem_filter] at h1 h2; omega
    dsimp only [wp, wm]
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hcard : e.primeFactors.card = 2 * R := (Finset.mem_filter.mp he).2.2.1
    rw [hcard]
    have heven : (-1 : ℝ) ^ (2 * R) = 1 := by rw [pow_mul]; norm_num
    rw [heven]
  -- Bound discrepancy sum for Ep and Em
  have hdisc_bound : ∀ (E : Finset ℕ), E ⊆ Finset.Icc 1 (z₀ ^ (2 * R)) →
      |∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
        (∑ e ∈ E, if e ∣ (n / a) then (-1 : ℝ) ^ e.primeFactors.card else 0) * Δ n u| ≤
      6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) := by
    intro E hEsub
    have hswap : ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (∑ e ∈ E, if e ∣ (n / a) then (-1 : ℝ) ^ e.primeFactors.card else 0) * Δ n u =
        ∑ u ∈ box, ∑ e ∈ E, (-1 : ℝ) ^ e.primeFactors.card *
          ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a * e ∣ n), Δ n u := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (∑ e ∈ E, if e ∣ (n / a) then (-1 : ℝ) ^ e.primeFactors.card else 0) * Δ n u =
          ∑ e ∈ E, if a * e ∣ n then (-1 : ℝ) ^ e.primeFactors.card * Δ n u else 0 := by
        intro n hn
        have han : a ∣ n := (Finset.mem_filter.mp hn).2
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hiff : (e ∣ n / a) ↔ (a * e ∣ n) := by
          constructor
          · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; have := Nat.mul_div_cancel' han; rw [hc] at this; linarith
          · rintro ⟨c, rfl⟩; rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < a)]; exact dvd_mul_right e c
        by_cases hdiv : a * e ∣ n <;> simp [hiff, hdiv]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfeq : ((Finset.Ioc 1 X).filter (fun n => a ∣ n)).filter (fun n => a * e ∣ n) =
          (Finset.Ioc 1 X).filter (fun n => a * e ∣ n) := by
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, dvd_trans (dvd_mul_right a e) h.2⟩, h.2⟩⟩
      rw [hfeq]
    rw [hswap]
    calc |∑ u ∈ box, ∑ e ∈ E, (-1 : ℝ) ^ e.primeFactors.card *
            ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a * e ∣ n), Δ n u|
        ≤ ∑ u ∈ box, ∑ e ∈ E, |(-1 : ℝ) ^ e.primeFactors.card *
            ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a * e ∣ n), Δ n u| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum (fun u _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _u ∈ box, ∑ _e ∈ E, (6 : ℝ) := by
          refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun e he => ?_))
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have he1 : 1 ≤ e := (Finset.mem_Icc.mp (hEsub he)).1
          exact elem_discrepancy_le_six X (q u) (a * e) (hbox_pos u hu) (by nlinarith)
      _ = 6 * (box.card : ℝ) * (E.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hcard : E.card ≤ z₀ ^ (2 * R) :=
            le_trans (Finset.card_le_card hEsub) (by simp [Nat.card_Icc])
          exact_mod_cast hcard
  -- Bound main-term gap sum for wp - wm
  have hgap_bound : ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
      (wp (n / a) - wm (n / a)) * g n u ≤
      256 * ((X : ℝ) / (a : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) + ((z₀ ^ (2 * R) : ℕ) : ℝ)) := by
    have hstep1 : ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
        (wp (n / a) - wm (n / a)) * g n u ≤
        (∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ)) *
          (∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (wp (n / a) - wm (n / a))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun n _ => ?_)
      have hnn : 0 ≤ wp (n / a) - wm (n / a) := by
        rw [hdiff_w]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have hg_le : g n u ≤ 1 / (Nat.totient (q u) : ℝ) := by
        dsimp [g]; split_ifs
        · exact le_rfl
        · positivity
      calc (wp (n / a) - wm (n / a)) * g n u
          ≤ (wp (n / a) - wm (n / a)) * (1 / (Nat.totient (q u) : ℝ)) := mul_le_mul_of_nonneg_left hg_le hnn
        _ = 1 / (Nat.totient (q u) : ℝ) * (wp (n / a) - wm (n / a)) := by ring
    have hinner : ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (wp (n / a) - wm (n / a)) ≤
        (X : ℝ) / (a : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) + ((z₀ ^ (2 * R) : ℕ) : ℝ) := by
      simp_rw [hdiff_w]
      have h1 : ∀ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (∑ e ∈ E2R, if e ∣ (n / a) then (1 : ℝ) else 0) =
          ∑ e ∈ E2R, if a * e ∣ n then (1 : ℝ) else 0 := by
        intro n hn
        have han : a ∣ n := (Finset.mem_filter.mp hn).2
        refine Finset.sum_congr rfl (fun e _ => ?_)
        have hiff : (e ∣ n / a) ↔ (a * e ∣ n) := by
          constructor
          · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; have := Nat.mul_div_cancel' han; rw [hc] at this; linarith
          · rintro ⟨c, rfl⟩; rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < a)]; exact dvd_mul_right e c
        simp only [hiff]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have he_card : ∀ e ∈ E2R,
          ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (if a * e ∣ n then (1 : ℝ) else 0) ≤
            (X : ℝ) / (a : ℝ) * ((1 : ℝ) / (e : ℝ)) + 1 := by
        intro e he
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : ((Finset.Ioc 1 X).filter (fun n => a ∣ n)).filter (fun n => a * e ∣ n) ⊆
            (Finset.Icc 1 (X / (a * e))).image (fun k => (a * e) * k) := by
          intro n hn
          have hn' := Finset.mem_filter.mp hn
          have hnI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn'.1).1
          obtain ⟨k, rfl⟩ := hn'.2
          exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < (a * e) * k),
            (Nat.le_div_iff_mul_le (by nlinarith : 0 < a * e)).mpr (by linarith)⟩, rfl⟩
        have hcard : (((Finset.Ioc 1 X).filter (fun n => a ∣ n)).filter (fun n => a * e ∣ n)).card ≤
            X / (a * e) := by
          calc _ ≤ ((Finset.Icc 1 (X / (a * e))).image (fun k => (a * e) * k)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (X / (a * e))).card := Finset.card_image_le
            _ = X / (a * e) := by simp [Nat.card_Icc]
        have hcast : (((((Finset.Ioc 1 X).filter (fun n => a ∣ n)).filter (fun n => a * e ∣ n)).card : ℕ) : ℝ) ≤
            (X : ℝ) / ((a * e : ℕ) : ℝ) :=
          le_trans (by exact_mod_cast hcard) Nat.cast_div_le
        have hrew : (X : ℝ) / ((a * e : ℕ) : ℝ) = (X : ℝ) / (a : ℝ) * ((1 : ℝ) / (e : ℝ)) := by
          push_cast; ring
        linarith
      calc ∑ e ∈ E2R, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (if a * e ∣ n then (1 : ℝ) else 0)
          ≤ ∑ e ∈ E2R, ((X : ℝ) / (a : ℝ) * ((1 : ℝ) / (e : ℝ)) + 1) := Finset.sum_le_sum he_card
        _ = (X : ℝ) / (a : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) + (E2R.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (X : ℝ) / (a : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) + ((z₀ ^ (2 * R) : ℕ) : ℝ) := by
            have hcard : E2R.card ≤ z₀ ^ (2 * R) :=
              le_trans (Finset.card_filter_le _ _) (by simp [Nat.card_Icc])
            have : (E2R.card : ℝ) ≤ ((z₀ ^ (2 * R) : ℕ) : ℝ) := by exact_mod_cast hcard
            linarith
    have hinner_nn : 0 ≤ ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (wp (n / a) - wm (n / a)) :=
      Finset.sum_nonneg (fun n _ => by rw [hdiff_w]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    calc ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (wp (n / a) - wm (n / a)) * g n u
        ≤ (∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ)) *
            (∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (wp (n / a) - wm (n / a))) := hstep1
      _ ≤ 256 * (∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (wp (n / a) - wm (n / a))) :=
          mul_le_mul_of_nonneg_right htot hinner_nn
      _ ≤ 256 * ((X : ℝ) / (a : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) + ((z₀ ^ (2 * R) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (by norm_num)
  -- Combine upper and lower Brun sandwich
  have hrewrite : ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
        (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * Δ n u =
      ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
        (if ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * (f n u - g n u) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases han : a ∣ n <;> simp [han, Δ, f, g]
  rw [hrewrite, abs_le]
  have hbd_p := hdisc_bound Ep (Finset.filter_subset _ _)
  have hbd_m := hdisc_bound Em (Finset.filter_subset _ _)
  constructor
  · have hlow : ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (wm (n / a) * f n u - wp (n / a) * g n u) ≤
        ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (if ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * (f n u - g n u) := by
      refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun n hn => ?_))
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
      have han : a ∣ n := (Finset.mem_filter.mp hn).2
      have hna1 : 1 ≤ n / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_dvd (by omega) han)
      have hbr := brun_pure_sieve z₀ R (n / a) hz₀ hR hna1
      have h1 := mul_le_mul_of_nonneg_right hbr.1 (hf_nn n u)
      have h2 := mul_le_mul_of_nonneg_right hbr.2 (hg_nn n u)
      linarith
    have hsplit_l : ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (wm (n / a) * f n u - wp (n / a) * g n u) =
        (∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), wm (n / a) * Δ n u) -
        (∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (wp (n / a) - wm (n / a)) * g n u) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => by dsimp [Δ, f, g]; ring)
    have hneg := neg_le_of_abs_le hbd_m
    linarith
  · have hup : ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (if ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * (f n u - g n u) ≤
        ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (wp (n / a) * f n u - wm (n / a) * g n u) := by
      refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun n hn => ?_))
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
      have han : a ∣ n := (Finset.mem_filter.mp hn).2
      have hna1 : 1 ≤ n / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using Nat.le_of_dvd (by omega) han)
      have hbr := brun_pure_sieve z₀ R (n / a) hz₀ hR hna1
      have h1 := mul_le_mul_of_nonneg_right hbr.2 (hf_nn n u)
      have h2 := mul_le_mul_of_nonneg_right hbr.1 (hg_nn n u)
      linarith
    have hsplit_u : ∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n),
          (wp (n / a) * f n u - wm (n / a) * g n u) =
        (∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), wp (n / a) * Δ n u) +
        (∑ u ∈ box, ∑ n ∈ (Finset.Ioc 1 X).filter (fun n => a ∣ n), (wp (n / a) - wm (n / a)) * g n u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => by dsimp [Δ, f, g]; ring)
    have hpos := le_of_abs_le hbd_p
    linarith

private lemma sum_E2R_inv_le (z₀ R : ℕ) (hz₀ : 3 ≤ z₀) (hR : 1 ≤ R) :
    ∑ e ∈ (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
        Squarefree e ∧ e.primeFactors.card = 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀),
      (1 : ℝ) / (e : ℝ) ≤
      ((Real.exp 1 * (2 * Real.log (Real.log (z₀ : ℝ)) + 4)) / ((2 * R : ℕ) : ℝ)) ^ (2 * R) := by
  let P := (Finset.Icc 1 z₀).filter Nat.Prime
  let E2R := (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
    Squarefree e ∧ e.primeFactors.card = 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀)
  have hsub : E2R ⊆ (P.powersetCard (2 * R)).image (fun T => ∏ p ∈ T, p) := by
    intro e he
    have he' := Finset.mem_filter.mp he
    refine Finset.mem_image.mpr ⟨e.primeFactors, Finset.mem_powersetCard.mpr ⟨?_, he'.2.2.1⟩,
      prod_primeFactors_eq_of_squarefree_h2 he'.2.1⟩
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
      he'.2.2.2 p hp⟩, Nat.prime_of_mem_primeFactors hp⟩
  have hinj : ∀ T₁ ∈ P.powersetCard (2 * R), ∀ T₂ ∈ P.powersetCard (2 * R),
      (∏ p ∈ T₁, p) = (∏ p ∈ T₂, p) → T₁ = T₂ := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 := primeFactors_prod_primes_h2 T₁ (fun p hp => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT₁).1 hp)).2)
    have h2 := primeFactors_prod_primes_h2 T₂ (fun p hp => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT₂).1 hp)).2)
    rw [← h1, ← h2, heq]
  have hsum_le : ∑ e ∈ E2R, (1 : ℝ) / (e : ℝ) ≤
      ∑ T ∈ P.powersetCard (2 * R), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
    calc ∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)
        ≤ ∑ e ∈ (P.powersetCard (2 * R)).image (fun T => ∏ p ∈ T, p), (1 : ℝ) / (e : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ T ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := Finset.sum_image hinj
      _ = ∑ T ∈ P.powersetCard (2 * R), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          simp only [Nat.cast_prod, one_div, Finset.prod_inv_distrib]
  have hfac := factorial_mul_powersetCard_sum_le P (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) (2 * R)
  have hfac_pos : (0 : ℝ) < (((2 * R).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * R)
  have h2R_pos : (0 : ℝ) < ((2 * R : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * R)
  have hstirling : ((2 * R : ℕ) : ℝ) ^ (2 * R) / (((2 * R).factorial : ℕ) : ℝ) ≤ Real.exp ((2 * R : ℕ) : ℝ) :=
    Real.pow_div_factorial_le_exp ((2 * R : ℕ) : ℝ) (Nat.cast_nonneg _) (2 * R)
  have hinv_fac : 1 / (((2 * R).factorial : ℕ) : ℝ) ≤ (Real.exp 1 / ((2 * R : ℕ) : ℝ)) ^ (2 * R) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, one_div, le_div_iff₀ (pow_pos h2R_pos _)]
    have := (div_le_iff₀ hfac_pos).mp hstirling
    rw [inv_mul_le_iff₀ hfac_pos]
    linarith
  have hmert : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (z₀ : ℝ)) + 4 :=
    mertens_upper_bound z₀ hz₀
  have hP_nn : 0 ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc ∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)
      ≤ ∑ T ∈ P.powersetCard (2 * R), ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := hsum_le
    _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (((2 * R).factorial : ℕ) : ℝ) :=
        (le_div_iff₀' hfac_pos).mpr hfac
    _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) * (1 / (((2 * R).factorial : ℕ) : ℝ)) := by ring
    _ ≤ (2 * Real.log (Real.log (z₀ : ℝ)) + 4) ^ (2 * R) * (Real.exp 1 / ((2 * R : ℕ) : ℝ)) ^ (2 * R) := by
        apply mul_le_mul (pow_le_pow_left₀ hP_nn hmert _) hinv_fac (by positivity)
        exact pow_nonneg (le_trans hP_nn hmert) _
    _ = ((Real.exp 1 * (2 * Real.log (Real.log (z₀ : ℝ)) + 4)) / ((2 * R : ℕ) : ℝ)) ^ (2 * R) := by
        rw [← mul_pow]; congr 1; ring

private lemma ev_rpow_ratio_small_h2 {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  have hdiff : 0 < b - a := by linarith
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop hdiff).eventually_ge_atTop (max C 1)] with x hx1 hpow
  have hx0 : 0 < x := by linarith
  calc C * x ^ a ≤ max C 1 * x ^ a := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ x ^ (b - a) * x ^ a := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = x ^ b := by rw [← Real.rpow_add hx0]; ring_nf

private lemma ev_log_small_rpow_h2 {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x ^ α := by
  have ht : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ α ≤ 1 / max C 1 :=
    ((tendsto_order.mp ht).2 _ (by positivity)).mono (fun _ h => le_of_lt h)
  filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hxpow_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  have hmax_pos : 0 < max C 1 := by positivity
  have h1 := (div_le_iff₀ hxpow_pos).mp hx
  have h2 : max C 1 * Real.log x ≤ x ^ α := by
    have := mul_le_mul_of_nonneg_left h1 hmax_pos.le
    have hsimp : max C 1 * (1 / max C 1 * x ^ α) = x ^ α := by field_simp
    linarith
  nlinarith [le_max_left C 1, Real.log_nonneg hx1.le]

private lemma sum_inv_totient_scaled_Ioc_le {a b y : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 9 / 8) (hy : 16 ≤ y) :
    ∑ n ∈ Finset.Ioc ⌊a * y⌋₊ ⌊b * y⌋₊, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 4 := by
  have hA1 : 1 ≤ ⌊a * y⌋₊ := Nat.le_floor (by push_cast; nlinarith only [ha, hy])
  have hA_gt : a * y - 1 ≤ (⌊a * y⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one (a * y)]
  have hB_le : (⌊b * y⌋₊ : ℝ) ≤ b * y := Nat.floor_le (by nlinarith only [ha, hab, hy])
  exact sum_inv_totient_Ioc_le hA1 (by nlinarith only [ha, hb, hy, hA_gt, hB_le])

private lemma ev_z0_ge3_aux : ∀ᶠ x : ℝ in atTop,
    3 ≤ ⌊x ^ ((1 : ℝ) / (50 * ((⌊10 * Real.log (Real.log x)⌋₊ + 1 : ℕ) : ℝ)))⌋₊ := by
  have hlog_ev : ∀ᶠ y : ℝ in atTop, 1100 * Real.log y ≤ y := by
    filter_upwards [ev_log_small_rpow_h2 (by norm_num : (0 : ℝ) < 1 / 2) 1100,
      eventually_ge_atTop (1 : ℝ)] with y hy hy1
    have h1 : y ^ (1 / 2 : ℝ) ≤ y := by
      simpa using Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith
  filter_upwards [tendsto_log_atTop.eventually hlog_ev,
    eventually_ge_atTop (Real.exp (Real.exp 4))] with x hly hxe
  have hlogx_ge : Real.exp 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxe; rwa [Real.log_exp] at this
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.exp_pos (4 : ℝ), Real.add_one_le_exp (Real.exp 4)]) hxe
  have hx0 : 0 < x := by linarith
  have hllx_ge : 4 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 4) hlogx_ge; rwa [Real.log_exp] at this
  have hR_le : (⌊10 * Real.log (Real.log x)⌋₊ : ℝ) + 1 ≤ 11 * Real.log (Real.log x) := by
    have h1 : (⌊10 * Real.log (Real.log x)⌋₊ : ℝ) ≤ 10 * Real.log (Real.log x) := Nat.floor_le (by linarith)
    linarith
  have h2le : (2 : ℝ) ≤ Real.log x * (1 / (50 * ((⌊10 * Real.log (Real.log x)⌋₊ : ℝ) + 1))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  apply Nat.le_floor
  push_cast
  rw [Real.rpow_def_of_pos hx0]
  calc (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    _ ≤ Real.exp (Real.log x * (1 / (50 * ((⌊10 * Real.log (Real.log x)⌋₊ : ℝ) + 1)))) :=
      Real.exp_le_exp.mpr h2le

private lemma ev_term1_aux {ε : ℝ} (hε0 : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    (30 : ℝ) * x ^ (999 / 1000 : ℝ) ≤ (ε / 3) * x / Real.log x := by
  filter_upwards [ev_rpow_ratio_small_h2 (by norm_num : (1999 / 2000 : ℝ) < 1) (90 / ε),
    ev_log_small_rpow_h2 (by norm_num : (0 : ℝ) < 1 / 2000) 1,
    eventually_gt_atTop (Real.exp 1)] with x hpow hlog hxe
  have hx1 : 1 < x := lt_trans (by linarith [Real.exp_one_gt_d9]) hxe
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [le_div_iff₀ hlog_pos]
  have hlog' : Real.log x ≤ x ^ (1 / 2000 : ℝ) := by linarith
  have hmul : x ^ (999 / 1000 : ℝ) * Real.log x ≤ x ^ (1999 / 2000 : ℝ) := by
    calc x ^ (999 / 1000 : ℝ) * Real.log x
        ≤ x ^ (999 / 1000 : ℝ) * x ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = x ^ (1999 / 2000 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  rw [Real.rpow_one] at hpow
  have h3 : 90 * x ^ (1999 / 2000 : ℝ) ≤ ε * x := by
    have := mul_le_mul_of_nonneg_left hpow hε0.le
    have hsimp : ε * (90 / ε * x ^ (1999 / 2000 : ℝ)) = 90 * x ^ (1999 / 2000 : ℝ) := by field_simp
    linarith
  have h3' : (30 : ℝ) * x ^ (1999 / 2000 : ℝ) ≤ (ε / 3) * x := by
    have hmul3 : (30 : ℝ) * x ^ (1999 / 2000 : ℝ) = (90 * x ^ (1999 / 2000 : ℝ)) / 3 := by ring
    have hmul3' : (ε / 3) * x = (ε * x) / 3 := by ring
    rw [hmul3, hmul3']
    exact div_le_div_of_nonneg_right h3 (by norm_num)
  have hmul' : (30 : ℝ) * x ^ (999 / 1000 : ℝ) * Real.log x =
      30 * (x ^ (999 / 1000 : ℝ) * Real.log x) := by ring
  linarith only [hmul, hmul', h3']

private lemma ev_term2_aux {ε : ℝ} (hε0 : 0 < ε) : ∀ᶠ x : ℝ in atTop,
    (256 : ℝ) * x ^ (1 / 2 : ℝ) ≤ (ε / 3) * x / Real.log x := by
  filter_upwards [ev_rpow_ratio_small_h2 (by norm_num : (3 / 4 : ℝ) < 1) (768 / ε),
    ev_log_small_rpow_h2 (by norm_num : (0 : ℝ) < 1 / 4) 1,
    eventually_gt_atTop (Real.exp 1)] with x hpow hlog hxe
  have hx1 : 1 < x := lt_trans (by linarith [Real.exp_one_gt_d9]) hxe
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [le_div_iff₀ hlog_pos]
  have hlog' : Real.log x ≤ x ^ (1 / 4 : ℝ) := by linarith
  have hmul : x ^ (1 / 2 : ℝ) * Real.log x ≤ x ^ (3 / 4 : ℝ) := by
    calc x ^ (1 / 2 : ℝ) * Real.log x
        ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hlog' (by positivity)
      _ = x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  rw [Real.rpow_one] at hpow
  have h3 : 768 * x ^ (3 / 4 : ℝ) ≤ ε * x := by
    have := mul_le_mul_of_nonneg_left hpow hε0.le
    have hsimp : ε * (768 / ε * x ^ (3 / 4 : ℝ)) = 768 * x ^ (3 / 4 : ℝ) := by field_simp
    linarith
  have h3' : (256 : ℝ) * x ^ (3 / 4 : ℝ) ≤ (ε / 3) * x := by
    have hmul3 : (256 : ℝ) * x ^ (3 / 4 : ℝ) = (768 * x ^ (3 / 4 : ℝ)) / 3 := by ring
    have hmul3' : (ε / 3) * x = (ε * x) / 3 := by ring
    rw [hmul3, hmul3']
    exact div_le_div_of_nonneg_right h3 (by norm_num)
  have hmul' : (256 : ℝ) * x ^ (1 / 2 : ℝ) * Real.log x =
      256 * (x ^ (1 / 2 : ℝ) * Real.log x) := by ring
  linarith only [hmul, hmul', h3']

private lemma sum_E2R_inv_le_inv_log_cube
    (x : ℝ) (z₀ R : ℕ) (hx1 : 1 < x) (hllx_ge4 : 4 ≤ Real.log (Real.log x))
    (hz0_3 : 3 ≤ z₀) (hR1 : 1 ≤ R)
    (hz0_le_rpow : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / (50 * (R : ℝ))))
    (hR_ge : 10 * Real.log (Real.log x) < (R : ℝ)) :
    ∑ e ∈ (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
        Squarefree e ∧ e.primeFactors.card = 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀),
      (1 : ℝ) / (e : ℝ) ≤ 1 / (Real.log x) ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hstep := sum_E2R_inv_le z₀ R hz0_3 hR1
  have hz0_le_x : (z₀ : ℝ) ≤ x := by
    calc (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / (50 * (R : ℝ))) := hz0_le_rpow
      _ ≤ x ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1.le
          have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
          have : (1 : ℝ) / (50 * (R : ℝ)) ≤ 1 / 50 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
      _ = x := Real.rpow_one x
  have hll_le : Real.log (Real.log (z₀ : ℝ)) ≤ Real.log (Real.log x) := by
    have hlogz0_pos : 0 < Real.log (z₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z₀))
    exact Real.log_le_log hlogz0_pos (Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) hz0_le_x)
  have hll_gt : -1 ≤ Real.log (Real.log (z₀ : ℝ)) := by
    have hz0_ge2 : (2 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ z₀)
    have hlog2 : (1 / 2 : ℝ) < Real.log (z₀ : ℝ) := by
      have := Real.log_le_log (by norm_num) hz0_ge2
      linarith [Real.log_two_gt_d9]
    have he : Real.exp (-1) < Real.log (z₀ : ℝ) := by
      have h1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        norm_num; linarith [Real.exp_one_gt_d9]
      linarith
    have hlt := Real.log_lt_log (Real.exp_pos (-1)) he
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hpos_m : 0 ≤ 2 * Real.log (Real.log (z₀ : ℝ)) + 4 := by linarith only [hll_gt]
  have hbase_le : (Real.exp 1 * (2 * Real.log (Real.log (z₀ : ℝ)) + 4)) / ((2 * R : ℕ) : ℝ) ≤ 1 / 2 := by
    have h2R_pos : (0 : ℝ) < ((2 * R : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h2R_pos]
    have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hnum_le : Real.exp 1 * (2 * Real.log (Real.log (z₀ : ℝ)) + 4) ≤ 9 * Real.log (Real.log x) := by
      nlinarith only [hexp3, hpos_m, hll_le, hllx_ge4]
    have h2R_ge : 20 * Real.log (Real.log x) ≤ ((2 * R : ℕ) : ℝ) := by push_cast; linarith only [hR_ge]
    linarith only [hnum_le, h2R_ge]
  have hbase_nn : 0 ≤ (Real.exp 1 * (2 * Real.log (Real.log (z₀ : ℝ)) + 4)) / ((2 * R : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (Real.exp_pos 1).le hpos_m) (by positivity)
  have hhalf_pow : (1 / 2 : ℝ) ^ (2 * R) ≤ 1 / (Real.log x) ^ 3 := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (pow_pos hlogx_pos 3)
    have h3log : ((3 : ℕ) : ℝ) * Real.log (Real.log x) ≤ ((2 * R : ℕ) : ℝ) * Real.log 2 := by
      have h2R_ge : 20 * Real.log (Real.log x) ≤ ((2 * R : ℕ) : ℝ) := by push_cast; linarith only [hR_ge]
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      push_cast at h2R_ge ⊢; nlinarith only [h2R_ge, hl2, hllx_ge4]
    calc (Real.log x) ^ 3 = Real.exp (((3 : ℕ) : ℝ) * Real.log (Real.log x)) := by
          rw [Real.exp_nat_mul, Real.exp_log hlogx_pos]
      _ ≤ Real.exp (((2 * R : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h3log
      _ = (2 : ℝ) ^ (2 * R) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc ∑ e ∈ (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
          Squarefree e ∧ e.primeFactors.card = 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀),
        (1 : ℝ) / (e : ℝ)
      ≤ ((Real.exp 1 * (2 * Real.log (Real.log (z₀ : ℝ)) + 4)) / ((2 * R : ℕ) : ℝ)) ^ (2 * R) := hstep
    _ ≤ (1 / 2 : ℝ) ^ (2 * R) := pow_le_pow_left₀ hbase_nn hbase_le _
    _ ≤ 1 / (Real.log x) ^ 3 := hhalf_pow

private lemma active_sum_unified_bound
    (box : Finset (ℕ × ℕ × ℕ × ℕ)) (X w z₀ R : ℕ) (x ε : ℝ)
    (hx1 : 1 < x) (hε0 : 0 < ε) (hlogx_ge2 : 2 ≤ Real.log x)
    (hlogx_ge_eps : 3072 / ε ≤ Real.log x)
    (hz0_3 : 3 ≤ z₀) (hR1 : 1 ≤ R) (hw1 : 1 ≤ w)
    (hbox_pos : ∀ u ∈ box, 1 ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2)
    (htot_box : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256)
    (hbox_card : (box.card : ℝ) ≤ 2 * x ^ (17 / 32 : ℝ))
    (hz0_pow : ((z₀ ^ (2 * R) : ℕ) : ℝ) ≤ x ^ (1 / 25 : ℝ))
    (hw_le : (w : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ))
    (hX_le : (X : ℝ) ≤ 2 * x)
    (hE2R_bound : ∑ e ∈ (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
        Squarefree e ∧ e.primeFactors.card = 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀),
      (1 : ℝ) / (e : ℝ) ≤ 1 / (Real.log x) ^ 3)
    (hterm1 : (30 : ℝ) * x ^ (999 / 1000 : ℝ) ≤ (ε / 3) * x / Real.log x)
    (hterm2 : (256 : ℝ) * x ^ (1 / 2 : ℝ) ≤ (ε / 3) * x / Real.log x)
    (A : Finset ℕ) (sgn : ℕ → ℝ) (hAsub : A ⊆ Finset.Icc 1 w) (hsgn : ∀ a ∈ A, |sgn a| ≤ 1) :
    let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
      (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
      (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
    |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
      (∑ a ∈ A, sgn a * (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0)) * Δ n u| ≤
      ε * x / Real.log x := by
  intro q Δ
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  let E2R := (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
    Squarefree e ∧ e.primeFactors.card = 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀)
  have hswap : ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
        (∑ a ∈ A, sgn a * (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0)) * Δ n u =
      ∑ a ∈ A, sgn a * (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
        (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * Δ n u) := by
    have h1 : ∀ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
        (∑ a ∈ A, sgn a * (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0)) * Δ n u =
        ∑ a ∈ A, sgn a * (∑ n ∈ Finset.Ioc 1 X,
          (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * Δ n u) := by
      intro u _
      have hdist : ∀ n ∈ Finset.Ioc 1 X,
          (∑ a ∈ A, sgn a * (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0)) * Δ n u =
          ∑ a ∈ A, sgn a * ((if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * Δ n u) := by
        intro n _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [Finset.sum_congr rfl hdist, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => (Finset.mul_sum _ _ _).symm)
  rw [hswap]
  have hA_card : (A.card : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ) := by
    have h1 : A.card ≤ w := le_trans (Finset.card_le_card hAsub) (by simp [Nat.card_Icc])
    exact le_trans (by exact_mod_cast h1) hw_le
  have hA_harm : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ 2 * Real.log x := by
    have hw_le_x : (w : ℝ) ≤ x := by
      calc (w : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ) := hw_le
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
        _ = x := Real.rpow_one x
    calc ∑ a ∈ A, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 w, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log (w : ℝ) := harmonic_le_one_add_log w hw1
      _ ≤ 1 + Real.log x := by linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) hw_le_x]
      _ ≤ 2 * Real.log x := by linarith
  have hT1 : 6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) * (A.card : ℝ) ≤ (ε / 3) * x / Real.log x := by
    have hprod : 6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) * (A.card : ℝ) ≤ 12 * x ^ (999 / 1000 : ℝ) := by
      calc 6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) * (A.card : ℝ)
          ≤ 6 * (2 * x ^ (17 / 32 : ℝ)) * x ^ (1 / 25 : ℝ) * x ^ (3 / 7 - 1 / 1000 : ℝ) := by gcongr
        _ = 12 * (x ^ (17 / 32 : ℝ) * x ^ (1 / 25 : ℝ) * x ^ (3 / 7 - 1 / 1000 : ℝ)) := by ring
        _ = 12 * x ^ ((17 / 32 : ℝ) + 1 / 25 + (3 / 7 - 1 / 1000)) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        _ ≤ 12 * x ^ (999 / 1000 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    have hnn : 0 ≤ x ^ (999 / 1000 : ℝ) := by positivity
    linarith only [hprod, hterm1, hnn]
  have hT2 : 256 * ((z₀ ^ (2 * R) : ℕ) : ℝ) * (A.card : ℝ) ≤ (ε / 3) * x / Real.log x := by
    have hprod : 256 * ((z₀ ^ (2 * R) : ℕ) : ℝ) * (A.card : ℝ) ≤ 256 * x ^ (1 / 2 : ℝ) := by
      calc 256 * ((z₀ ^ (2 * R) : ℕ) : ℝ) * (A.card : ℝ)
          ≤ 256 * x ^ (1 / 25 : ℝ) * x ^ (3 / 7 - 1 / 1000 : ℝ) := by gcongr
        _ = 256 * (x ^ (1 / 25 : ℝ) * x ^ (3 / 7 - 1 / 1000 : ℝ)) := by ring
        _ = 256 * x ^ ((1 / 25 : ℝ) + (3 / 7 - 1 / 1000)) := by rw [← Real.rpow_add hx0]
        _ ≤ 256 * x ^ (1 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    linarith only [hprod, hterm2]
  have hT3 : 256 * (X : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ≤
      (ε / 3) * x / Real.log x := by
    have hmul : 256 * (X : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ≤
        1024 * x / (Real.log x) ^ 2 := by
      have hE_nn : 0 ≤ ∑ e ∈ E2R, (1 : ℝ) / (e : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
      have hA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
      calc 256 * (X : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ))
          ≤ 256 * (2 * x) * (1 / (Real.log x) ^ 3) * (2 * Real.log x) := by gcongr
        _ = 1024 * x / (Real.log x) ^ 2 := by field_simp; ring
    have hle_eps : 1024 * x / (Real.log x) ^ 2 ≤ (ε / 3) * x / Real.log x := by
      rw [div_le_div_iff₀ (pow_pos hlogx_pos 2) hlogx_pos]
      have h1 : 3072 ≤ ε * Real.log x := by have := (div_le_iff₀ hε0).mp hlogx_ge_eps; linarith
      have h2 : 1024 ≤ (ε / 3) * Real.log x := by linarith only [h1]
      nlinarith only [h2, mul_pos hx0 hlogx_pos]
    linarith only [hmul, hle_eps]
  calc |∑ a ∈ A, sgn a * (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * Δ n u)|
      ≤ ∑ a ∈ A, |sgn a * (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * Δ n u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ A, |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) * Δ n u| := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        rw [abs_mul]
        calc |sgn a| * |_| ≤ 1 * |_| := mul_le_mul_of_nonneg_right (hsgn a ha) (abs_nonneg _)
          _ = |_| := one_mul _
    _ ≤ ∑ a ∈ A, (6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) +
          256 * ((X : ℝ) / (a : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) + ((z₀ ^ (2 * R) : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hAsub ha)).1
        exact single_divisor_brun_bound box X z₀ R a (by omega) hR1 ha1 hbox_pos htot_box
    _ = 6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) * (A.card : ℝ) +
          256 * ((z₀ ^ (2 * R) : ℕ) : ℝ) * (A.card : ℝ) +
          256 * (X : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) := by
        have hrew : ∀ a ∈ A,
            6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) +
              256 * ((X : ℝ) / (a : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ)) + ((z₀ ^ (2 * R) : ℕ) : ℝ)) =
            (6 * (box.card : ℝ) * ((z₀ ^ (2 * R) : ℕ) : ℝ) + 256 * ((z₀ ^ (2 * R) : ℕ) : ℝ)) +
              (256 * (X : ℝ) * (∑ e ∈ E2R, (1 : ℝ) / (e : ℝ))) * ((1 : ℝ) / (a : ℝ)) := by
          intro a _; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ (ε / 3) * x / Real.log x + (ε / 3) * x / Real.log x + (ε / 3) * x / Real.log x := by
          linarith only [hT1, hT2, hT3]
    _ = ε * x / Real.log x := by ring

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2

open Filter Real Finset
open scoped BigOperators Classical
open OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2


theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro c r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hc0 hc2
    hr1 hrr hr2 hs1 hss hs2 ht1 htt ht2 hm1 hmm hm2 rough ε hε0
  set θ : ℝ := 332 / 625
  have hθ2 : θ < 17 / 32 := by dsimp [θ]; norm_num
  set αr : ℝ := 1249 / 40000
  set αs : ℝ := 1247 / 80000
  set αm : ℝ := 293 / 625
  have hαr_pos : 0 < αr := by dsimp [αr]; norm_num
  have hαs_pos : 0 < αs := by dsimp [αs]; norm_num
  have hαm_pos : 0 < αm := by dsimp [αm]; norm_num
  have hα_sum : αr + αs + αs + αm = θ := by dsimp [αr, αs, αm, θ]; norm_num
  have ev_box_big : ∀ᶠ x : ℝ in atTop,
      (16 : ℝ) ≤ x ^ αr ∧ (16 : ℝ) ≤ x ^ αs ∧ (16 : ℝ) ≤ x ^ αm := by
    filter_upwards [(tendsto_rpow_atTop hαr_pos).eventually_ge_atTop 16,
      (tendsto_rpow_atTop hαs_pos).eventually_ge_atTop 16,
      (tendsto_rpow_atTop hαm_pos).eventually_ge_atTop 16] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [ev_box_big, ev_z0_ge3_aux, ev_term1_aux hε0, ev_term2_aux hε0,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 7 - 1 / 1000)).eventually_ge_atTop 4,
    eventually_ge_atTop (max (Real.exp (Real.exp 4)) (Real.exp (3072 / ε)))] with
    x hbox_big hz0_3 hterm1 hterm2 hw4 hxbig
  have hxe4 : Real.exp (Real.exp 4) ≤ x := le_trans (le_max_left _ _) hxbig
  have hxe_eps : Real.exp (3072 / ε) ≤ x := le_trans (le_max_right _ _) hxbig
  have hlogx_ge_e4 : Real.exp 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxe4; rwa [Real.log_exp] at this
  have hlogx_ge_eps : 3072 / ε ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxe_eps; rwa [Real.log_exp] at this
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith only [Real.exp_pos (4 : ℝ), Real.add_one_le_exp (Real.exp 4)]) hxe4
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hlogx_ge2 : 2 ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) hlogx_ge_e4
  have hllx_ge4 : 4 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 4) hlogx_ge_e4; rwa [Real.log_exp] at this
  set Ir := Finset.Ioc ⌊r₁ * x ^ αr⌋₊ ⌊r₂ * x ^ αr⌋₊
  set Is := Finset.Ioc ⌊s₁ * x ^ αs⌋₊ ⌊s₂ * x ^ αs⌋₊
  set It := Finset.Ioc ⌊t₁ * x ^ αs⌋₊ ⌊t₂ * x ^ αs⌋₊
  set Im0 := Finset.Ioc ⌊m₁ * x ^ αm⌋₊ ⌊m₂ * x ^ αm⌋₊
  set Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  set box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  set X := ⌊c * x⌋₊
  set z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
  set w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
  set R := ⌊10 * Real.log (Real.log x)⌋₊ + 1
  set z₀ := ⌊x ^ ((1 : ℝ) / (50 * (R : ℝ)))⌋₊
  let act (d₀ : ℕ) := (Finset.Icc 1 w).filter (fun d =>
    Squarefree d ∧ d₀ * d ≤ w ∧ ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z)
  let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
    (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
    (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
  have hIm_sub : Im ⊆ Im0 := by
    dsimp [Im]
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.Subset.rfl
  have hR1 : 1 ≤ R := Nat.succ_pos _
  have hw1 : 1 ≤ w := Nat.le_floor (by push_cast; linarith only [hw4])
  have htot_Im : ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) ≤ 4 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIm_sub (fun _ _ _ => by positivity))
      (sum_inv_totient_scaled_Ioc_le hm1 hmm hm2 hbox_big.2.2)
  have htot_box : ∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ) ≤ 256 := by
    refine sum_inv_totient_box_le Ir Is It Im
      (sum_inv_totient_scaled_Ioc_le hr1 hrr hr2 hbox_big.1)
      (sum_inv_totient_scaled_Ioc_le hs1 hss hs2 hbox_big.2.1)
      (sum_inv_totient_scaled_Ioc_le ht1 htt ht2 hbox_big.2.1)
      htot_Im ?_ ?_ ?_ ?_
    · intro r hr; have := (Finset.mem_Ioc.mp hr).1; omega
    · intro s hs; have := (Finset.mem_Ioc.mp hs).1; omega
    · intro t ht; have := (Finset.mem_Ioc.mp ht).1; omega
    · intro m hm; have := (Finset.mem_Ioc.mp (hIm_sub hm)).1; omega
  have hbox_pos : ∀ u ∈ box, 1 ≤ q u := by
    intro u hu
    have h1 : 1 ≤ u.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hu).1).1; omega
    have h2 : 1 ≤ u.2.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1).1; omega
    have h3 : 1 ≤ u.2.2.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1).1; omega
    have h4 : 1 ≤ u.2.2.2 := by have := (Finset.mem_Ioc.mp (hIm_sub (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2)).1; omega
    dsimp [q]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  have hbox_card : (box.card : ℝ) ≤ 2 * x ^ (17 / 32 : ℝ) := by
    have hioc_le : ∀ (a b y : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ y → b ≤ 9 / 8 →
        ((Finset.Ioc ⌊a * y⌋₊ ⌊b * y⌋₊).card : ℝ) ≤ (9 / 8 : ℝ) * y := by
      intro a b y _ _ _ hb
      have h1 : (Finset.Ioc ⌊a * y⌋₊ ⌊b * y⌋₊).card ≤ ⌊b * y⌋₊ := by
        rw [Nat.card_Ioc]; exact Nat.sub_le _ _
      calc ((Finset.Ioc ⌊a * y⌋₊ ⌊b * y⌋₊).card : ℝ)
          ≤ (⌊b * y⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ b * y := Nat.floor_le (by positivity)
        _ ≤ (9 / 8 : ℝ) * y := by nlinarith
    have hc1 : (Ir.card : ℝ) ≤ (9 / 8 : ℝ) * x ^ αr :=
      hioc_le r₁ r₂ (x ^ αr) (by linarith) (by linarith) (by positivity) hr2
    have hc2 : (Is.card : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs :=
      hioc_le s₁ s₂ (x ^ αs) (by linarith) (by linarith) (by positivity) hs2
    have hc3 : (It.card : ℝ) ≤ (9 / 8 : ℝ) * x ^ αs :=
      hioc_le t₁ t₂ (x ^ αs) (by linarith) (by linarith) (by positivity) ht2
    have hc4_0 : (Im0.card : ℝ) ≤ (9 / 8 : ℝ) * x ^ αm :=
      hioc_le m₁ m₂ (x ^ αm) (by linarith) (by linarith) (by positivity) hm2
    have hc4 : (Im.card : ℝ) ≤ (9 / 8 : ℝ) * x ^ αm :=
      le_trans (by exact_mod_cast Finset.card_le_card hIm_sub) hc4_0
    have hcard_prod : (box.card : ℝ) = (Ir.card : ℝ) * (Is.card : ℝ) * (It.card : ℝ) * (Im.card : ℝ) := by
      dsimp [box]; simp only [Finset.card_product, Nat.cast_mul]; ring
    rw [hcard_prod]
    have hpow_θ : x ^ αr * x ^ αs * x ^ αs * x ^ αm = x ^ θ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, hα_sum]
    have hθ_le : x ^ θ ≤ x ^ (17 / 32 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hθ2.le
    have hm12 : (Ir.card : ℝ) * (Is.card : ℝ) ≤ ((9 / 8 : ℝ) * x ^ αr) * ((9 / 8 : ℝ) * x ^ αs) :=
      mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
    have hm123 : (Ir.card : ℝ) * (Is.card : ℝ) * (It.card : ℝ) ≤
        ((9 / 8 : ℝ) * x ^ αr) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αs) :=
      mul_le_mul hm12 hc3 (Nat.cast_nonneg _) (by positivity)
    have hm1234 : (Ir.card : ℝ) * (Is.card : ℝ) * (It.card : ℝ) * (Im.card : ℝ) ≤
        ((9 / 8 : ℝ) * x ^ αr) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αm) :=
      mul_le_mul hm123 hc4 (Nat.cast_nonneg _) (by positivity)
    calc (Ir.card : ℝ) * (Is.card : ℝ) * (It.card : ℝ) * (Im.card : ℝ)
        ≤ ((9 / 8 : ℝ) * x ^ αr) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αs) * ((9 / 8 : ℝ) * x ^ αm) :=
          hm1234
      _ = (9 / 8 : ℝ) ^ 4 * (x ^ αr * x ^ αs * x ^ αs * x ^ αm) := by ring
      _ = (9 / 8 : ℝ) ^ 4 * x ^ θ := by rw [hpow_θ]
      _ ≤ 2 * x ^ (17 / 32 : ℝ) := by
          calc (9 / 8 : ℝ) ^ 4 * x ^ θ
              ≤ 2 * x ^ θ := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hx0.le θ)
            _ ≤ 2 * x ^ (17 / 32 : ℝ) := mul_le_mul_of_nonneg_left hθ_le (by norm_num)
  have hz0_pow : ((z₀ ^ (2 * R) : ℕ) : ℝ) ≤ x ^ (1 / 25 : ℝ) := by
    have hz0_le : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / (50 * (R : ℝ))) := Nat.floor_le (by positivity)
    calc ((z₀ ^ (2 * R) : ℕ) : ℝ) = (z₀ : ℝ) ^ (2 * R) := by push_cast; rfl
      _ ≤ (x ^ ((1 : ℝ) / (50 * (R : ℝ)))) ^ (2 * R) := pow_le_pow_left₀ (Nat.cast_nonneg _) hz0_le _
      _ = x ^ (((1 : ℝ) / (50 * (R : ℝ))) * ((2 * R : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ = x ^ (1 / 25 : ℝ) := by
          congr 1
          have hRne : (R : ℝ) ≠ 0 := by positivity
          push_cast; field_simp; ring
  -- Bound on E2R reciprocal sum ≤ 1 / (Real.log x) ^ 3
  have hE2R_bound : ∑ e ∈ (Finset.Icc 1 (z₀ ^ (2 * R))).filter (fun e =>
        Squarefree e ∧ e.primeFactors.card = 2 * R ∧ ∀ p ∈ e.primeFactors, p ≤ z₀),
      (1 : ℝ) / (e : ℝ) ≤ 1 / (Real.log x) ^ 3 :=
    sum_E2R_inv_le_inv_log_cube x z₀ R hx1 hllx_ge4 hz0_3 hR1
      (Nat.floor_le (by positivity))
      (by dsimp [R]; push_cast; exact Nat.lt_floor_add_one _)
  have hw_le : (w : ℝ) ≤ x ^ (3 / 7 - 1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hX_le : (X : ℝ) ≤ 2 * x := le_trans (Nat.floor_le (by positivity)) (mul_le_mul_of_nonneg_right hc2 hx0.le)
  have hunified : ∀ (A : Finset ℕ) (sgn : ℕ → ℝ),
      A ⊆ Finset.Icc 1 w → (∀ a ∈ A, |sgn a| ≤ 1) →
      |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
        (∑ a ∈ A, sgn a * (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0)) * Δ n u| ≤
        ε * x / Real.log x :=
    fun A sgn hAsub hsgn =>
      active_sum_unified_bound box X w z₀ R x ε hx1 hε0 hlogx_ge2 hlogx_ge_eps
        hz0_3 hR1 hw1 hbox_pos htot_box hbox_card hz0_pow hw_le hX_le hE2R_bound
        hterm1 hterm2 A sgn hAsub hsgn
  dsimp only
  constructor
  · -- Part 1 (r = 0)
    exact hunified (act 1) (fun d => (-1 : ℝ) ^ d.primeFactors.card)
      (Finset.filter_subset _ _) (fun d _ => by rw [abs_pow, abs_neg, abs_one, one_pow])
  · -- Part 2 (r = 1): reindex (p₀, d) ↦ p₀ * d
    let Pzw := (Finset.Ioc z w).filter Nat.Prime
    let pairs := Pzw.sigma (fun p₀ => act p₀)
    have hinj : ∀ x ∈ pairs, ∀ y ∈ pairs, x.1 * x.2 = y.1 * y.2 → x = y := by
      intro x hx y hy heq
      rw [Finset.mem_sigma] at hx hy
      have hx_pr : x.1.Prime := (Finset.mem_filter.mp hx.1).2
      have hx_gt : z < x.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx.1).1).1
      have hy_pr : y.1.Prime := (Finset.mem_filter.mp hy.1).2
      have hy_gt : z < y.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy.1).1).1
      have hxd : ∀ p ∈ x.2.primeFactors, p ≤ z := fun p hp => ((Finset.mem_filter.mp hx.2).2.2.2 p hp).2
      have hyd : ∀ p ∈ y.2.primeFactors, p ≤ z := fun p hp => ((Finset.mem_filter.mp hy.2).2.2.2 p hp).2
      have hx1_dvd : x.1 ∣ y.1 * y.2 := heq ▸ dvd_mul_right x.1 x.2
      have hx1_eq : x.1 = y.1 := by
        rcases hx_pr.dvd_mul.mp hx1_dvd with h1 | h2
        · exact (hy_pr.eq_one_or_self_of_dvd x.1 h1).resolve_left hx_pr.ne_one
        · exfalso
          have hy20 : y.2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy.2).1).1; omega
          have hmem : x.1 ∈ y.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hx_pr, h2, hy20⟩
          have := hyd x.1 hmem; omega
      have hx2_eq : x.2 = y.2 := mul_left_cancel₀ hx_pr.ne_zero (by rw [← hx1_eq] at heq; exact heq)
      exact Sigma.ext hx1_eq (heq_of_eq hx2_eq)
    let A2 := pairs.image (fun p => p.1 * p.2)
    have hA2_sub : A2 ⊆ Finset.Icc 1 w := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_sigma] at hp
      have hp1 : 1 ≤ p.1 := (Finset.mem_filter.mp hp.1).2.one_lt.le
      have hp2 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).1
      have hle : p.1 * p.2 ≤ w := (Finset.mem_filter.mp hp.2).2.2.1
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hp1 hp2, hle⟩
    have hrew_p2 : ∀ n : ℕ,
        (∑ p₀ ∈ Pzw, ∑ d ∈ act p₀, (-1 : ℝ) ^ d.primeFactors.card *
          (if p₀ * d ∣ n ∧ ∀ p ∈ (n / (p₀ * d)).primeFactors, z₀ < p then (1 : ℝ) else 0)) =
        ∑ a ∈ A2, (-((-1 : ℝ) ^ a.primeFactors.card)) *
          (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0) := by
      intro n
      rw [Finset.sum_sigma', Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [Finset.mem_sigma] at hp
      have hp1_pr : p.1.Prime := (Finset.mem_filter.mp hp.1).2
      have hp1_gt : z < p.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp.1).1).1
      have hp2_pos : p.2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.2).1).1; omega
      have hndvd : ¬ p.1 ∣ p.2 := by
        intro hdvd
        have hmem : p.1 ∈ p.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hp1_pr, hdvd, hp2_pos⟩
        have := ((Finset.mem_filter.mp hp.2).2.2.2 p.1 hmem).2
        omega
      have hcop : Nat.Coprime p.1 p.2 := hp1_pr.coprime_iff_not_dvd.mpr hndvd
      have hcard : (p.1 * p.2).primeFactors.card = p.2.primeFactors.card + 1 := by
        rw [hcop.primeFactors_mul, hp1_pr.primeFactors, Finset.card_union_of_disjoint]
        · simp [add_comm]
        · rw [Finset.disjoint_singleton_left]; intro hm; exact hndvd (Nat.dvd_of_mem_primeFactors hm)
      rw [hcard, pow_succ]
      ring
    have hsum_eq : ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ p₀ ∈ Pzw, ∑ d ∈ act p₀, (-1 : ℝ) ^ d.primeFactors.card *
            (if p₀ * d ∣ n ∧ ∀ p ∈ (n / (p₀ * d)).primeFactors, z₀ < p then (1 : ℝ) else 0)) * Δ n u =
        ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
          (∑ a ∈ A2, (-((-1 : ℝ) ^ a.primeFactors.card)) *
            (if a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, z₀ < p then (1 : ℝ) else 0)) * Δ n u :=
      Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun n _ => by rw [hrew_p2 n]))
    rw [hsum_eq]
    exact hunified A2 (fun a => -((-1 : ℝ) ^ a.primeFactors.card)) hA2_sub
      (fun a _ => by rw [abs_neg, abs_pow, abs_neg, abs_one, one_pow])
