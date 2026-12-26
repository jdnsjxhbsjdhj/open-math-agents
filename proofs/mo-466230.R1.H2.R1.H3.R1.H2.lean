import OMAReductions.R_mo_466230_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_466230_R1_H2_R1_H3_R1_H2

open Finset Real Complex
open scoped Classical

lemma Q_ge_one (N : ℕ) (hN : 30004 ≤ N) : 1 ≤ ⌊(Real.log (N : ℝ)) ^ 2⌋₊ := by
  have hN_real : (30004 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlog : (1 : ℝ) < Real.log (N : ℝ) :=
    (Real.lt_log_iff_exp_lt hx0).mpr (by linarith)
  have hsq : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
  exact Nat.le_floor (by simpa using hsq)

lemma Q_lt_succ (N : ℕ) (hN : 30004 ≤ N) : ⌊(Real.log (N : ℝ)) ^ 2⌋₊ < N + 1 := by
  have hN_real : (30004 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp1_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hexp1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp10_eq : Real.exp 10 = (Real.exp 1) ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp10_lt : Real.exp 10 < 30004 := by
    rw [hexp10_eq]
    have h1 : (Real.exp 1) ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
    have h2 : (2.7182818286 : ℝ) ^ 10 < 30004 := by norm_num
    linarith
  have hexp10_gt : (20000 : ℝ) < Real.exp 10 := by
    rw [hexp10_eq]
    have h1 : (2.7182818283 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ hexp1_gt (by norm_num) (by norm_num)
    have h2 : (20000 : ℝ) < (2.7182818283 : ℝ) ^ 10 := by norm_num
    linarith
  set y : ℝ := Real.log (N : ℝ)
  have hy10 : 10 < y := (Real.lt_log_iff_exp_lt hx0).mpr (lt_of_lt_of_le hexp10_lt hN_real)
  set t : ℝ := y - 10
  have ht : 0 < t := by linarith
  have hy_eq : y = 10 + t := by ring
  have hadd : 1 + t / 10 ≤ Real.exp (t / 10) := by
    linarith [Real.add_one_le_exp (t / 10)]
  have hpow : (1 + t / 10) ^ 4 ≤ Real.exp (4 * (t / 10)) := by
    calc
      (1 + t / 10) ^ 4 ≤ (Real.exp (t / 10)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hadd 4
      _ = Real.exp ((4 : ℕ) * (t / 10)) := (Real.exp_nat_mul (t / 10) 4).symm
      _ = Real.exp (4 * (t / 10)) := by norm_num
  have hexp_le : Real.exp (4 * (t / 10)) ≤ Real.exp t :=
    Real.exp_le_exp.mpr (by linarith)
  have h1t_le : (1 + t / 10) ^ 4 ≤ Real.exp t := le_trans hpow hexp_le
  have h1t_pos : (0 : ℝ) < (1 + t / 10) ^ 4 := by positivity
  have h4lt : 2 * y ^ 4 < (N : ℝ) := by
    calc
      2 * y ^ 4 = 20000 * (1 + t / 10) ^ 4 := by rw [hy_eq]; ring
      _ < Real.exp 10 * (1 + t / 10) ^ 4 := mul_lt_mul_of_pos_right hexp10_gt h1t_pos
      _ ≤ Real.exp 10 * Real.exp t := mul_le_mul_of_nonneg_left h1t_le (Real.exp_pos 10).le
      _ = Real.exp (10 + t) := (Real.exp_add 10 t).symm
      _ = Real.exp y := by rw [← hy_eq]
      _ = (N : ℝ) := Real.exp_log hx0
  have h2lt : y ^ 2 < (N : ℝ) := by nlinarith
  have hQ_le : (⌊y ^ 2⌋₊ : ℝ) ≤ y ^ 2 := Nat.floor_le (sq_nonneg _)
  have hlt : (⌊y ^ 2⌋₊ : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hlt

lemma parseval_dirichlet (N : ℕ) (θ : ℝ) :
    (∑ a ∈ range (N + 1),
      Complex.normSq (∑ n ∈ range (N + 1),
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (θ : ℂ)) * (n : ℂ)))) =
    ((N + 1 : ℕ) : ℝ) ^ 2 := by
  have hsum_c :
      (∑ a ∈ range (N + 1),
        ((Complex.normSq (∑ n ∈ range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (θ : ℂ)) * (n : ℂ))) : ℝ) : ℂ)) =
      (((N + 1 : ℕ) : ℝ) ^ 2 : ℂ) := by
    have hterm : ∀ a : ℕ,
        ((Complex.normSq (∑ n ∈ range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (θ : ℂ)) * (n : ℂ))) : ℝ) : ℂ) =
        ∑ m ∈ range (N + 1), ∑ n ∈ range (N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ)) := by
      intro a
      rw [← Complex.mul_conj]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Complex.exp_conj]
      have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (θ : ℂ)) * (n : ℂ)) =
          -(2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (θ : ℂ)) * (n : ℂ)) := by
        simp [map_mul, map_sub, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [Int.cast_sub, Int.cast_natCast]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ range (N + 1),
        (∑ a ∈ range (N + 1), ∑ n ∈ range (N + 1),
          Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ))) =
        ((N + 1 : ℕ) : ℂ) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.sum_comm]
      have hn_term : ∀ n ∈ range (N + 1),
          (∑ a ∈ range (N + 1),
            Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ))) =
          if n = m then ((N + 1 : ℕ) : ℂ) else 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [← Finset.mul_sum]
        rw [OMA.R_mo_466230_R1_H2_R1.geom_root_orthog N ((m : ℤ) - (n : ℤ)) (by omega) (by omega)]
        by_cases hnm : n = m
        · subst hnm
          simp
        · have hne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
          simp [hne, hnm]
      rw [Finset.sum_congr rfl hn_term, Finset.sum_ite_eq']
      have hm' : m ∈ range (N + 1) := Finset.mem_range.mpr hm
      simp [hm']
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.ofReal_natCast, sq]
  have hsum_c' :
      (∑ a ∈ range (N + 1),
        ((Complex.normSq (∑ n ∈ range (N + 1),
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (θ : ℂ)) * (n : ℂ))) : ℝ) : ℂ)) =
      ((((N + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow, Complex.ofReal_natCast] using hsum_c
  have hre := congrArg Complex.re hsum_c'
  simpa only [Complex.re_sum, Complex.ofReal_re] using hre

lemma dirichlet_zero_of_ne_zero (N a : ℕ) (ha_lt : a < N + 1) (ha_ne : a ≠ 0) :
    (∑ n ∈ range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ)) * (n : ℂ))) = 0 := by
  have hrew : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ)) * (n : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ)) := by
    intro n
    congr 1
    simp only [Int.cast_natCast]
    ring
  simp_rw [hrew]
  rw [OMA.R_mo_466230_R1_H2_R1.geom_root_orthog N (a : ℤ) (by omega) (by omega)]
  simp [ha_ne]

lemma dirichlet_shift_one (N a : ℕ) :
    (∑ n ∈ range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (1 : ℂ) / (1 : ℂ)) * (n : ℂ))) =
    (∑ n ∈ range (N + 1),
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ)) * (n : ℂ))) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsplit :
      2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ) - (1 : ℂ) / (1 : ℂ)) * (n : ℂ) =
      2 * Real.pi * Complex.I * ((a : ℂ) / ((N + 1 : ℕ) : ℂ)) * (n : ℂ) +
      ((- (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [div_one, Int.cast_neg, Int.cast_natCast]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma filter_Icc_eq_filter_range {q : ℕ} (hq : 2 ≤ q) :
    (Icc 0 q).filter (fun b => Nat.Coprime b q) = (range q).filter (fun b => Nat.Coprime b q) := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
  constructor
  · rintro ⟨hb, hcop⟩
    refine ⟨?_, hcop⟩
    by_contra hge
    have hbq : b = q := by omega
    subst hbq
    rw [Nat.coprime_self] at hcop
    omega
  · rintro ⟨hb, hcop⟩
    exact ⟨by omega, hcop⟩

end OMA.P_mo_466230_R1_H2_R1_H3_R1_H2

open scoped Classical in
theorem OMA.solution : OMA.R_mo_466230_R1_H2_R1_H3_R1.H2 := by
  open Finset Real Complex in
  intro N hN Q C2 phi2 c2 coef V Tmod
  have hQ1 : 1 ≤ Q := OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.Q_ge_one N hN
  have hQlt : Q < N + 1 := OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.Q_lt_succ N hN
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hIcc_split : Icc 1 Q = insert 1 (Icc 2 Q) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : (1 : ℕ) ∉ Icc 2 Q := by
    simp only [Finset.mem_Icc]
    omega
  have hq1_lhs :
      (∑ b ∈ (Icc 0 1).filter (fun b => Nat.Coprime b 1),
        ∑ a ∈ (range (N + 1)).filter (fun a : ℕ =>
          |((a : ℤ) * ((1 : ℕ) : ℤ)) - ((b : ℤ) * ((N : ℤ) + 1))| ≤ (Q : ℤ)),
          Tmod 1 b a) =
      (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) *
        ∑ b ∈ (range 1).filter (fun b => Nat.Coprime b 1), coef 1 b := by
    have hset01 : (Icc 0 1).filter (fun b => Nat.Coprime b 1) = {0, 1} := by decide
    have hset0 : (range 1).filter (fun b => Nat.Coprime b 1) = {0} := by decide
    rw [hset01, hset0, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Finset.sum_singleton]
    have hb0 :
        (∑ a ∈ (range (N + 1)).filter (fun a : ℕ =>
          |((a : ℤ) * ((1 : ℕ) : ℤ)) - (((0 : ℕ) : ℤ) * ((N : ℤ) + 1))| ≤ (Q : ℤ)),
          Tmod 1 0 a) = (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) * coef 1 0 := by
      have h0mem : 0 ∈ (range (N + 1)).filter (fun a : ℕ =>
          |((a : ℤ) * ((1 : ℕ) : ℤ)) - (((0 : ℕ) : ℤ) * ((N : ℤ) + 1))| ≤ (Q : ℤ)) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        simp
      rw [Finset.sum_eq_single 0]
      · have hV0 : V 1 0 0 = ((N + 1 : ℕ) : ℂ) := by
          simp [V]
        have hnsq : Complex.normSq (V 1 0 0) = ((N + 1 : ℕ) : ℝ) ^ 2 := by
          rw [hV0, Complex.normSq_natCast]
          ring
        simp only [Tmod, hnsq]
        field_simp [hN1_ne]
      · intro a ha ha0
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        have hV : V 1 0 a = 0 := by
          have := OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.dirichlet_zero_of_ne_zero N a ha.1 ha0
          simpa [V] using this
        simp [Tmod, hV]
      · intro hnot
        exact False.elim (hnot h0mem)
    have hb1 :
        (∑ a ∈ (range (N + 1)).filter (fun a : ℕ =>
          |((a : ℤ) * ((1 : ℕ) : ℤ)) - (((1 : ℕ) : ℤ) * ((N : ℤ) + 1))| ≤ (Q : ℤ)),
          Tmod 1 1 a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      have ha0 : a ≠ 0 := by
        intro h0
        subst h0
        have hval : |(0 * 1 : ℤ) - (1 * ((N + 1 : ℕ) : ℤ))| = ((N + 1 : ℕ) : ℤ) := by
          rw [zero_mul, one_mul, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        have hle : ((N + 1 : ℕ) : ℤ) ≤ (Q : ℤ) := by
          have h2 : |(0 * 1 : ℤ) - (1 * ((N + 1 : ℕ) : ℤ))| ≤ (Q : ℤ) := by
            simpa [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using ha.2
          linarith
        omega
      have hV : V 1 1 a = 0 := by
        have h1 := OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.dirichlet_shift_one N a
        have h2 := OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.dirichlet_zero_of_ne_zero N a ha.1 ha0
        simpa [V] using h1.trans h2
      simp [Tmod, hV]
    rw [hb0, hb1, add_zero]
  have hge2 :
      (∑ q ∈ Icc 2 Q, ∑ b ∈ (Icc 0 q).filter (fun b => Nat.Coprime b q),
        ∑ a ∈ (range (N + 1)).filter (fun a : ℕ => |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
          Tmod q b a) +
      (∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
        ∑ a ∈ (range (N + 1)).filter (fun a : ℕ => ¬ |(a * q : ℤ) - (b * (N + 1) : ℤ)| ≤ (Q : ℤ)),
          Tmod q b a) =
      (2 * C2) ^ 2 * ((N + 1 : ℕ) : ℝ) *
        ∑ q ∈ Icc 2 Q, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), coef q b := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_Icc] at hq
    rw [OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.filter_Icc_eq_filter_range hq.1]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_filter_add_sum_filter_not]
    simp only [Tmod]
    rw [← Finset.mul_sum]
    have hpar := OMA.P_mo_466230_R1_H2_R1_H3_R1_H2.parseval_dirichlet N ((b : ℝ) / (q : ℝ))
    have hpar' : (∑ a ∈ range (N + 1), Complex.normSq (V q b a)) = ((N + 1 : ℕ) : ℝ) ^ 2 := by
      simpa [V, Complex.ofReal_div, Complex.ofReal_natCast] using hpar
    rw [hpar']
    field_simp [hN1_ne]
  rw [hIcc_split, Finset.sum_insert h1_not_mem, Finset.sum_insert h1_not_mem]
  rw [mul_add, add_assoc, hge2, hq1_lhs]
