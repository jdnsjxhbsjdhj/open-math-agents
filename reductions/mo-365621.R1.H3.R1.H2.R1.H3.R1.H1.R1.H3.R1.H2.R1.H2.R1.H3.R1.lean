import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Franel-Landau Farey sequence reduction for
  mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.

We reduce square-root cancellation of the Mertens function
  |M(N)| <= C * N^(1/2 + eps)
to Franel's 1924 L^2 Farey discrepancy conjecture via three hypotheses:
  H1: Ramanujan-Moebius cosine sum identity equating M(N) to the sum of
      cos(2 * pi * r) over the Farey fractions r in (0, 1] of order N;
  H2: Landau's cosine-orthogonality and Lipschitz bound comparing
      |sum_{r in F_N} cos(2 * pi * r)| to 2 * pi times the L^1 Farey discrepancy;
  H3: Franel's L^2 Farey discrepancy conjecture
      sum_{i < Phi(N)} (r_i - (i + 1) / Phi(N))^2 <= C * N^(-1 + eps).

Inside this reduction we prove unconditionally:
  1. The Farey cardinality bound Phi(N) = (fareyList N).length <= N^2.
  2. The Cauchy-Schwarz conversion from L^1 to L^2 Farey discrepancy.
  3. Combination of H1, H2, H3 into square-root cancellation of M(N).
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1

open scoped BigOperators

/-- Hypothesis 1: Ramanujan-Moebius Farey cosine sum identity. -/
def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ)) =
      ∑ r ∈ ((Finset.Icc 1 N).biUnion fun q =>
          ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)),
        Real.cos (2 * Real.pi * (r : ℝ))

/-- Hypothesis 2: Landau's Farey cosine-to-L^1 discrepancy inequality. -/
def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    let F : Finset ℚ := (Finset.Icc 1 N).biUnion fun q =>
      ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)
    let L : List ℚ := F.sort (· ≤ ·)
    |∑ r ∈ F, Real.cos (2 * Real.pi * (r : ℝ))| ≤
      2 * Real.pi *
        ∑ i : Fin L.length,
          |((L[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ)|

/-- Hypothesis 3: Franel's 1924 L^2 Farey discrepancy conjecture. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    let F : Finset ℚ := (Finset.Icc 1 N).biUnion fun q =>
      ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)
    let L : List ℚ := F.sort (· ≤ ·)
    ∑ i : Fin L.length,
        (((L[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / (L.length : ℝ)) ^ 2 ≤
      C * (N : ℝ) ^ ((-1 : ℝ) + ε)

section Helpers

private def fareyFinset (N : ℕ) : Finset ℚ :=
  (Finset.Icc 1 N).biUnion fun q =>
    ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image fun a : ℕ => (a : ℚ) / (q : ℚ)

private def fareyList (N : ℕ) : List ℚ :=
  (fareyFinset N).sort (· ≤ ·)

private lemma fareyList_length_le_sq (N : ℕ) : (fareyList N).length ≤ N ^ 2 := by
  unfold fareyList
  rw [Finset.length_sort]
  calc (fareyFinset N).card
      ≤ ∑ q ∈ Finset.Icc 1 N,
          (((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image
            fun a : ℕ => (a : ℚ) / (q : ℚ)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.Icc 1 N, N := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqle : q ≤ N := (Finset.mem_Icc.mp hq).2
        calc (((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).image
                fun a : ℕ => (a : ℚ) / (q : ℚ)).card
            ≤ ((Finset.Icc 1 q).filter fun a => Nat.Coprime a q).card := Finset.card_image_le
          _ ≤ (Finset.Icc 1 q).card := Finset.card_filter_le _ _
          _ = q := by rw [Nat.card_Icc]; omega
          _ ≤ N := hqle
    _ = N ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have hsub : N + 1 - 1 = N := by omega
        rw [hsub, sq]

private lemma l1_le_mul_sqrt_l2 {K : ℕ} (f : Fin K → ℝ) :
    ∑ i : Fin K, |f i| ≤ Real.sqrt (K : ℝ) * Real.sqrt (∑ i : Fin K, (f i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin K => (1 : ℝ)) (fun i : Fin K => |f i|)
  have hlhs : (∑ i : Fin K, (1 : ℝ) * |f i|) = ∑ i : Fin K, |f i| := by
    refine Finset.sum_congr rfl fun i _ => one_mul _
  have h1 : (∑ _i : Fin K, (1 : ℝ) ^ 2) = (K : ℝ) := by
    simp
  have h2 : (∑ i : Fin K, |f i| ^ 2) = ∑ i : Fin K, (f i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => sq_abs (f i)
  rw [hlhs, h1, h2] at hcs
  have hsum_nn : 0 ≤ ∑ i : Fin K, |f i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg (f i)
  calc ∑ i : Fin K, |f i|
      = Real.sqrt ((∑ i : Fin K, |f i|) ^ 2) := (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ((K : ℝ) * ∑ i : Fin K, (f i) ^ 2) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (K : ℝ) * Real.sqrt (∑ i : Fin K, (f i) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg K) _

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 ε hε
  obtain ⟨C₀, hC₀⟩ := h3 (2 * ε) (by linarith)
  set C₁ : ℝ := max C₀ 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C₀ 0
  set C : ℝ := max 1 (2 * Real.pi * Real.sqrt C₁)
  refine ⟨C, fun N hN => ?_⟩
  by_cases hN1 : N = 1
  · subst hN1
    have hsum1 : (∑ k ∈ Finset.Icc 1 1, (ArithmeticFunction.moebius k : ℝ)) = 1 := by
      simp
    rw [hsum1, abs_one]
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact le_max_left 1 _
  · have hN2 : 2 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := hN_pos.le
    have hm_eq : (∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ)) =
        ∑ r ∈ fareyFinset N, Real.cos (2 * Real.pi * (r : ℝ)) := h1 N hN
    rw [hm_eq]
    have hlandau : |∑ r ∈ fareyFinset N, Real.cos (2 * Real.pi * (r : ℝ))| ≤
        2 * Real.pi *
          ∑ i : Fin (fareyList N).length,
            |(((fareyList N)[i] : ℚ) : ℝ) -
              ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)| := h2 N hN2
    have hfranel_raw :
        ∑ i : Fin (fareyList N).length,
            ((((fareyList N)[i] : ℚ) : ℝ) -
              ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)) ^ 2 ≤
          C₀ * (N : ℝ) ^ ((-1 : ℝ) + 2 * ε) := hC₀ N hN2
    have hfranel :
        ∑ i : Fin (fareyList N).length,
            ((((fareyList N)[i] : ℚ) : ℝ) -
              ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)) ^ 2 ≤
          C₁ * (N : ℝ) ^ ((-1 : ℝ) + 2 * ε) :=
      le_trans hfranel_raw
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg hN_nn _))
    have hcs := l1_le_mul_sqrt_l2 (fun i : Fin (fareyList N).length =>
      (((fareyList N)[i] : ℚ) : ℝ) - ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ))
    have hlen_r : ((fareyList N).length : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast fareyList_length_le_sq N
    have hsqrt_len : Real.sqrt ((fareyList N).length : ℝ) ≤ (N : ℝ) := by
      calc Real.sqrt ((fareyList N).length : ℝ)
          ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hlen_r
        _ = (N : ℝ) := Real.sqrt_sq hN_nn
    have hsqrt_l2 :
        Real.sqrt (∑ i : Fin (fareyList N).length,
            ((((fareyList N)[i] : ℚ) : ℝ) -
              ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)) ^ 2) ≤
          Real.sqrt C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
      have hpow_sq : (N : ℝ) ^ ((-1 : ℝ) + 2 * ε) = ((N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) ^ 2 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) 2,
          ← Real.rpow_mul hN_nn]
        congr 1
        ring
      calc Real.sqrt (∑ i : Fin (fareyList N).length,
              ((((fareyList N)[i] : ℚ) : ℝ) -
                ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)) ^ 2)
          ≤ Real.sqrt (C₁ * (N : ℝ) ^ ((-1 : ℝ) + 2 * ε)) := Real.sqrt_le_sqrt hfranel
        _ = Real.sqrt C₁ * Real.sqrt (((N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) ^ 2) := by
            rw [hpow_sq, Real.sqrt_mul hC₁_nn]
        _ = Real.sqrt C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
            rw [Real.sqrt_sq (Real.rpow_nonneg hN_nn _)]
    have hl1_le :
        ∑ i : Fin (fareyList N).length,
            |(((fareyList N)[i] : ℚ) : ℝ) -
              ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)| ≤
          Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      have hprod :
          Real.sqrt ((fareyList N).length : ℝ) *
            Real.sqrt (∑ i : Fin (fareyList N).length,
              ((((fareyList N)[i] : ℚ) : ℝ) -
                ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)) ^ 2) ≤
          (N : ℝ) * (Real.sqrt C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) :=
        mul_le_mul hsqrt_len hsqrt_l2 (Real.sqrt_nonneg _) hN_nn
      have hpow_combine :
          (N : ℝ) * (Real.sqrt C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) =
            Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        calc (N : ℝ) * (Real.sqrt C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε))
            = Real.sqrt C₁ * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) := by
              rw [Real.rpow_one]; ring
          _ = Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
              rw [← Real.rpow_add hN_pos]
              congr 2
              ring
      exact le_trans hcs (by rwa [hpow_combine] at hprod)
    have h2pi_nn : 0 ≤ 2 * Real.pi := by positivity
    calc |∑ r ∈ fareyFinset N, Real.cos (2 * Real.pi * (r : ℝ))|
        ≤ 2 * Real.pi *
            ∑ i : Fin (fareyList N).length,
              |(((fareyList N)[i] : ℚ) : ℝ) -
                ((i.val + 1 : ℕ) : ℝ) / ((fareyList N).length : ℝ)| := hlandau
      _ ≤ 2 * Real.pi * (Real.sqrt C₁ * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)) :=
          mul_le_mul_of_nonneg_left hl1_le h2pi_nn
      _ = (2 * Real.pi * Real.sqrt C₁) * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by ring
      _ ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hN_nn _)

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
