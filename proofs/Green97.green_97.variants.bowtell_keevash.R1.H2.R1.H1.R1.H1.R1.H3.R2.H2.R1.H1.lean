import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1

open Finset
open scoped BigOperators

private lemma odd_two_mul_inv (n : ℕ) (hodd : Odd n) :
    ∃ inv2 : ZMod n, (2 : ZMod n) * inv2 = 1 := by
  rcases hodd with ⟨t, rfl⟩
  refine ⟨((t + 1 : ℕ) : ZMod (2 * t + 1)), ?_⟩
  have h : (2 : ℕ) * (t + 1) = (2 * t + 1) + 1 := by omega
  have hcast : ((2 * (t + 1) : ℕ) : ZMod (2 * t + 1)) = ((2 * t + 1 + 1 : ℕ) : ZMod (2 * t + 1)) :=
    congrArg Nat.cast h
  have hzero : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self (2 * t + 1)
  push_cast at hcast hzero ⊢
  rw [hzero, zero_add] at hcast
  exact hcast

private lemma zmod_to_fin (n : ℕ) [NeZero n] (z : ZMod n) :
    ∃ x : Fin n, (x.val : ZMod n) = z := by
  refine ⟨⟨z.val, ZMod.val_lt z⟩, ?_⟩
  simp

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)

private def bR {n : ℕ} (φ : Fin n × Fin n → ℤ) (r : Fin n) : ℤ := ∑ c : Fin n, φ (r, c)
private def bC {n : ℕ} (φ : Fin n × Fin n → ℤ) (c : Fin n) : ℤ := ∑ r : Fin n, φ (r, c)
private def bM {n : ℕ} (φ : Fin n × Fin n → ℤ) (m : ZMod n) : ℤ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p
private def bP {n : ℕ} (φ : Fin n × Fin n → ℤ) (u : ZMod n) : ℤ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p
private def norm1 {n : ℕ} (φ : Fin n × Fin n → ℤ) : ℕ :=
  ∑ p : Fin n × Fin n, (φ p).natAbs

private def delta {n : ℕ} (a x : ZMod n) : ℤ := if x = a then 1 else 0
private def box {n : ℕ} (a b x : ZMod n) : ℤ :=
  delta (a + b) x - delta a x - delta b x + delta 0 x

private lemma box_comm {n : ℕ} (a b x : ZMod n) : box a b x = box b a x := by
  simp only [box, add_comm a b]; ring

private lemma box_zero_left {n : ℕ} (b x : ZMod n) : box 0 b x = 0 := by
  simp only [box, zero_add]; ring

private lemma box_zero_right {n : ℕ} (a x : ZMod n) : box a 0 x = 0 := by
  rw [box_comm, box_zero_left]

private lemma bR_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (r : Fin n) :
    bR (φ + ψ) r = bR φ r + bR ψ r := by
  simp [bR, Finset.sum_add_distrib]

private lemma bC_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (c : Fin n) :
    bC (φ + ψ) c = bC φ c + bC ψ c := by
  simp [bC, Finset.sum_add_distrib]

private lemma bM_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (m : ZMod n) :
    bM (φ + ψ) m = bM φ m + bM ψ m := by
  simp [bM, Finset.sum_add_distrib]

private lemma bP_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (u : ZMod n) :
    bP (φ + ψ) u = bP φ u + bP ψ u := by
  simp [bP, Finset.sum_add_distrib]

private lemma bR_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (r : Fin n) : bR (-φ) r = -bR φ r := by
  simp [bR, Finset.sum_neg_distrib]
private lemma bC_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (c : Fin n) : bC (-φ) c = -bC φ c := by
  simp [bC, Finset.sum_neg_distrib]
private lemma bM_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (m : ZMod n) : bM (-φ) m = -bM φ m := by
  simp [bM, Finset.sum_neg_distrib]
private lemma bP_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (u : ZMod n) : bP (-φ) u = -bP φ u := by
  simp [bP, Finset.sum_neg_distrib]

private lemma norm1_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) :
    norm1 (φ + ψ) ≤ norm1 φ + norm1 ψ := by
  simp only [norm1, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ Int.natAbs_add_le (φ p) (ψ p)

private lemma norm1_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) : norm1 (-φ) = norm1 φ := by
  simp [norm1]

private lemma norm1_zero {n : ℕ} : norm1 (0 : Fin n × Fin n → ℤ) = 0 := by
  simp [norm1]

private def edge1 {n : ℕ} (p0 : Fin n × Fin n) : Fin n × Fin n → ℤ :=
  fun p ↦ if p = p0 then 1 else 0

private lemma edge1_props {n : ℕ} (p0 : Fin n × Fin n) :
    (∀ r, bR (edge1 p0) r = if r = p0.1 then 1 else 0) ∧
    (∀ c, bC (edge1 p0) c = if c = p0.2 then 1 else 0) ∧
    (∀ m, bM (edge1 p0) m = delta (dm p0) m) ∧
    (∀ u, bP (edge1 p0) u = delta (dp p0) u) ∧
    norm1 (edge1 p0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    simp only [bR, edge1]
    by_cases hr : r = p0.1
    · subst hr
      rw [if_pos rfl]
      have : ∀ c : Fin n, (if (p0.1, c) = p0 then (1 : ℤ) else 0) = if c = p0.2 then 1 else 0 := by
        intro c; by_cases hc : c = p0.2
        · subst hc; simp
        · rw [if_neg (fun h ↦ hc (congrArg Prod.snd h)), if_neg hc]
      simp [this]
    · rw [if_neg hr]
      have : ∀ c : Fin n, (if (r, c) = p0 then (1 : ℤ) else 0) = 0 := by
        intro c; rw [if_neg]; intro h; exact hr (congrArg Prod.fst h)
      simp [this]
  · intro c
    simp only [bC, edge1]
    by_cases hc : c = p0.2
    · subst hc
      rw [if_pos rfl]
      have : ∀ r : Fin n, (if (r, p0.2) = p0 then (1 : ℤ) else 0) = if r = p0.1 then 1 else 0 := by
        intro r; by_cases hr : r = p0.1
        · subst hr; simp
        · rw [if_neg (fun h ↦ hr (congrArg Prod.fst h)), if_neg hr]
      simp [this]
    · rw [if_neg hc]
      have : ∀ r : Fin n, (if (r, c) = p0 then (1 : ℤ) else 0) = 0 := by
        intro r; rw [if_neg]; intro h; exact hc (congrArg Prod.snd h)
      simp [this]
  · intro m
    simp only [bM, edge1, delta, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : m = dm p0
    · simp [hm]
    · simp [hm, Ne.symm hm]
  · intro u
    simp only [bP, edge1, delta, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : u = dp p0
    · simp [hu]
    · simp [hu, Ne.symm hu]
  · simp only [norm1, edge1]
    have : ∀ p : Fin n × Fin n, (if p = p0 then (1 : ℤ) else 0).natAbs = if p = p0 then 1 else 0 := by
      intro p; split_ifs <;> rfl
    simp [this]

private lemma exists_rect {n : ℕ} [NeZero n] (hodd : Odd n) (m0 p0 dx dy : ZMod n) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧
      (∀ m, bM φ m = delta m0 m - delta (m0 + dx) m - delta (m0 - dy) m + delta (m0 + dx - dy) m) ∧
      (∀ u, bP φ u = delta p0 u - delta (p0 + dx) u - delta (p0 + dy) u + delta (p0 + dx + dy) u) ∧
      norm1 φ ≤ 4 := by
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  rcases zmod_to_fin n ((p0 - m0) * i2) with ⟨r0, hr0⟩
  rcases zmod_to_fin n ((p0 + m0) * i2) with ⟨c0, hc0⟩
  rcases zmod_to_fin n ((p0 - m0) * i2 + dy) with ⟨r1, hr1⟩
  rcases zmod_to_fin n ((p0 + m0) * i2 + dx) with ⟨c1, hc1⟩
  let φ : Fin n × Fin n → ℤ :=
    edge1 (r0, c0) + (-edge1 (r0, c1)) + (-edge1 (r1, c0)) + edge1 (r1, c1)
  have h1 := edge1_props (r0, c0)
  have h2 := edge1_props (r0, c1)
  have h3 := edge1_props (r1, c0)
  have h4 := edge1_props (r1, c1)
  have hdm00 : dm (r0, c0) = m0 := by
    simp only [dm, hr0, hc0]; linear_combination m0 * hi2
  have hdm01 : dm (r0, c1) = m0 + dx := by
    simp only [dm, hr0, hc1]; linear_combination m0 * hi2
  have hdm10 : dm (r1, c0) = m0 - dy := by
    simp only [dm, hr1, hc0]; linear_combination m0 * hi2
  have hdm11 : dm (r1, c1) = m0 + dx - dy := by
    simp only [dm, hr1, hc1]; linear_combination m0 * hi2
  have hdp00 : dp (r0, c0) = p0 := by
    simp only [dp, hr0, hc0]; linear_combination p0 * hi2
  have hdp01 : dp (r0, c1) = p0 + dx := by
    simp only [dp, hr0, hc1]; linear_combination p0 * hi2
  have hdp10 : dp (r1, c0) = p0 + dy := by
    simp only [dp, hr1, hc0]; linear_combination p0 * hi2
  have hdp11 : dp (r1, c1) = p0 + dx + dy := by
    simp only [dp, hr1, hc1]; linear_combination p0 * hi2
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    simp only [φ, bR_add, bR_neg, h1.1, h2.1, h3.1, h4.1]; ring
  · intro c
    simp only [φ, bC_add, bC_neg, h1.2.1, h2.2.1, h3.2.1, h4.2.1]; ring
  · intro m
    simp only [φ, bM_add, bM_neg, h1.2.2.1, h2.2.2.1, h3.2.2.1, h4.2.2.1,
      hdm00, hdm01, hdm10, hdm11]; ring
  · intro u
    simp only [φ, bP_add, bP_neg, h1.2.2.2.1, h2.2.2.2.1, h3.2.2.2.1, h4.2.2.2.1,
      hdp00, hdp01, hdp10, hdp11]; ring
  · calc norm1 φ
        ≤ norm1 (edge1 (r0, c0) + (-edge1 (r0, c1)) + (-edge1 (r1, c0))) + norm1 (edge1 (r1, c1)) :=
          norm1_add _ _
      _ ≤ norm1 (edge1 (r0, c0) + (-edge1 (r0, c1))) + norm1 (-edge1 (r1, c0)) + norm1 (edge1 (r1, c1)) :=
          Nat.add_le_add_right (norm1_add _ _) _
      _ ≤ norm1 (edge1 (r0, c0)) + norm1 (-edge1 (r0, c1)) + norm1 (-edge1 (r1, c0)) + norm1 (edge1 (r1, c1)) :=
          Nat.add_le_add_right (Nat.add_le_add_right (norm1_add _ _) _) _
      _ = 4 := by simp [norm1_neg, h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2, h4.2.2.2.2]

private lemma exists_mBox {n : ℕ} [NeZero n] (hodd : Odd n) (a b : ZMod n) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧
      (∀ m, bM φ m = box a b m) ∧ (∀ u, bP φ u = -box a b u) ∧ norm1 φ ≤ 4 := by
  rcases exists_rect hodd b 0 a b with ⟨ψ, hR, hC, hM, hP, hN⟩
  refine ⟨-ψ, fun r ↦ by simp [bR_neg, hR], fun c ↦ by simp [bC_neg, hC], ?_, ?_, by rwa [norm1_neg]⟩
  · intro m
    simp only [bM_neg, hM, box, sub_self, add_sub_cancel_right, add_comm b a]
    ring
  · intro u
    simp only [bP_neg, hP, box, zero_add]
    ring

private lemma exists_p3Diff {n : ℕ} [NeZero n] (hodd : Odd n) (a b c : ZMod n) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c', bC φ c' = 0) ∧ (∀ m, bM φ m = 0) ∧
      (∀ u, bP φ u = box (a + b) c u - box a c u - box b c u) ∧ norm1 φ ≤ 8 := by
  rcases exists_rect hodd 0 a b c with ⟨ψ1, hR1, hC1, hM1, hP1, hN1⟩
  rcases exists_rect hodd 0 0 b c with ⟨ψ2, hR2, hC2, hM2, hP2, hN2⟩
  refine ⟨ψ1 + (-ψ2),
    fun r ↦ by simp [bR_add, bR_neg, hR1, hR2],
    fun c' ↦ by simp [bC_add, bC_neg, hC1, hC2],
    fun m ↦ by simp [bM_add, bM_neg, hM1, hM2], ?_, ?_⟩
  · intro u
    simp only [bP_add, bP_neg, hP1, hP2, box, zero_add, add_assoc]
    ring
  · calc norm1 (ψ1 + (-ψ2)) ≤ norm1 ψ1 + norm1 (-ψ2) := norm1_add _ _
      _ = norm1 ψ1 + norm1 ψ2 := by rw [norm1_neg]
      _ ≤ 8 := by omega

private lemma exists_reduce_box_P {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∀ (k : ℕ) (b : ZMod n),
      ∃ φ : Fin n × Fin n → ℤ,
        (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧ (∀ m, bM φ m = 0) ∧
        (∀ u, bP φ u = box (k : ZMod n) b u - box 1 ((k : ZMod n) * b) u) ∧
        norm1 φ ≤ 32 * (Nat.log 2 k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, fun _ ↦ by simp [bR], fun _ ↦ by simp [bC], fun _ ↦ by simp [bM], ?_, by simp [norm1_zero]⟩
      intro u; simp [bP, box_zero_left, box_zero_right]
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨0, fun _ ↦ by simp [bR], fun _ ↦ by simp [bC], fun _ ↦ by simp [bM], ?_, by simp [norm1_zero]⟩
      intro u; simp [bP]
    set m := k / 2
    have hm_pos : 1 ≤ m := by omega
    have hm_lt : m < k := by omega
    have hlog_step : Nat.log 2 m + 1 ≤ Nat.log 2 k := by
      have h1 : 2 ^ (Nat.log 2 m + 1) = 2 * 2 ^ (Nat.log 2 m) := by rw [pow_succ']
      have h2 : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    rcases ih m hm_lt (2 * b) with ⟨φ_ih, hR_ih, hC_ih, hM_ih, hP_ih, hN_ih⟩
    rcases exists_p3Diff hodd (m : ZMod n) (m : ZMod n) b with ⟨ψ1, hR1, hC1, hM1, hP1, hN1⟩
    rcases exists_p3Diff hodd b b (m : ZMod n) with ⟨ψ2, hR2, hC2, hM2, hP2, hN2⟩
    by_cases heven : k % 2 = 0
    · have hk_eq : (k : ZMod n) = (m : ZMod n) + (m : ZMod n) := by
        have h : k = m + m := by omega
        have hc := congrArg (Nat.cast (R := ZMod n)) h
        push_cast at hc; exact hc
      let φ := ψ1 + (-ψ2) + φ_ih
      refine ⟨φ,
        fun r ↦ by simp [φ, bR_add, bR_neg, hR1, hR2, hR_ih],
        fun c ↦ by simp [φ, bC_add, bC_neg, hC1, hC2, hC_ih],
        fun x ↦ by simp [φ, bM_add, bM_neg, hM1, hM2, hM_ih], ?_, ?_⟩
      · intro u
        simp only [φ, bP_add, bP_neg, hP1, hP2, hP_ih, hk_eq]
        have h1 : box (b + b) (m : ZMod n) u = box (m : ZMod n) (2 * b) u := by
          rw [box_comm, two_mul]
        have h2 : box b (m : ZMod n) u = box (m : ZMod n) b u := box_comm _ _ _
        have h3 : ((m : ZMod n) + (m : ZMod n)) * b = (m : ZMod n) * (2 * b) := by ring
        rw [h1, h2, h3]
        ring
      · have : norm1 φ ≤ norm1 ψ1 + norm1 ψ2 + norm1 φ_ih := by
          calc norm1 (ψ1 + (-ψ2) + φ_ih)
              ≤ norm1 (ψ1 + (-ψ2)) + norm1 φ_ih := norm1_add _ _
            _ ≤ norm1 ψ1 + norm1 (-ψ2) + norm1 φ_ih := Nat.add_le_add_right (norm1_add _ _) _
            _ = norm1 ψ1 + norm1 ψ2 + norm1 φ_ih := by rw [norm1_neg]
        omega
    · have hk_eq : (k : ZMod n) = ((m : ZMod n) + (m : ZMod n)) + 1 := by
        have h : k = (m + m) + 1 := by omega
        have hc := congrArg (Nat.cast (R := ZMod n)) h
        push_cast at hc; exact hc
      rcases exists_p3Diff hodd ((m : ZMod n) + (m : ZMod n)) 1 b with ⟨ψ3, hR3, hC3, hM3, hP3, hN3⟩
      rcases exists_p3Diff hodd ((m : ZMod n) * (2 * b)) b 1 with ⟨ψ4, hR4, hC4, hM4, hP4, hN4⟩
      let φ := ψ3 + ψ1 + (-ψ2) + φ_ih + (-ψ4)
      refine ⟨φ,
        fun r ↦ by simp [φ, bR_add, bR_neg, hR1, hR2, hR3, hR4, hR_ih],
        fun c ↦ by simp [φ, bC_add, bC_neg, hC1, hC2, hC3, hC4, hC_ih],
        fun x ↦ by simp [φ, bM_add, bM_neg, hM1, hM2, hM3, hM4, hM_ih], ?_, ?_⟩
      · intro u
        simp only [φ, bP_add, bP_neg, hP1, hP2, hP3, hP4, hP_ih, hk_eq]
        have h1 : box (b + b) (m : ZMod n) u = box (m : ZMod n) (2 * b) u := by
          rw [box_comm, two_mul]
        have h2 : box b (m : ZMod n) u = box (m : ZMod n) b u := box_comm _ _ _
        have h3 : box ((m : ZMod n) * (2 * b) + b) 1 u = box 1 (((m : ZMod n) + (m : ZMod n) + 1) * b) u := by
          rw [box_comm]; congr 1; ring
        have h4 : box ((m : ZMod n) * (2 * b)) 1 u = box 1 ((m : ZMod n) * (2 * b)) u := box_comm _ _ _
        have h5 : box b 1 u = box 1 b u := box_comm _ _ _
        rw [h1, h2, h3, h4, h5]
        ring
      · have : norm1 φ ≤ norm1 ψ3 + norm1 ψ1 + norm1 ψ2 + norm1 φ_ih + norm1 ψ4 := by
          calc norm1 (ψ3 + ψ1 + (-ψ2) + φ_ih + (-ψ4))
              ≤ norm1 (ψ3 + ψ1 + (-ψ2) + φ_ih) + norm1 (-ψ4) := norm1_add _ _
            _ ≤ norm1 (ψ3 + ψ1 + (-ψ2)) + norm1 φ_ih + norm1 ψ4 := by
                rw [norm1_neg]; exact Nat.add_le_add_right (norm1_add _ _) _
            _ ≤ norm1 (ψ3 + ψ1) + norm1 (-ψ2) + norm1 φ_ih + norm1 ψ4 :=
                Nat.add_le_add_right (Nat.add_le_add_right (norm1_add _ _) _) _
            _ ≤ norm1 ψ3 + norm1 ψ1 + norm1 ψ2 + norm1 φ_ih + norm1 ψ4 := by
                rw [norm1_neg]
                exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (norm1_add _ _) _) _) _
        omega

private lemma exists_combine_box_P {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∀ (l : List (ZMod n × ZMod n × Bool)),
      ∃ φ : Fin n × Fin n → ℤ,
        (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧ (∀ m, bM φ m = 0) ∧
        (∀ u, bP φ u = (l.map fun t ↦ if t.2.2 then box t.1 t.2.1 u else -box t.1 t.2.1 u).sum -
          box 1 (l.map fun t ↦ if t.2.2 then t.1 * t.2.1 else -(t.1 * t.2.1)).sum u) ∧
        norm1 φ ≤ (32 * (Nat.log 2 n + 1) + 8) * l.length := by
  intro l
  induction l with
  | nil =>
    refine ⟨0, fun _ ↦ by simp [bR], fun _ ↦ by simp [bC], fun _ ↦ by simp [bM], ?_, by simp [norm1_zero]⟩
    intro u; simp [bP, box_zero_right]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, s⟩
    rcases ih with ⟨φ_tl, hR_tl, hC_tl, hM_tl, hP_tl, hN_tl⟩
    set acc : ZMod n := (tl.map fun t ↦ if t.2.2 then t.1 * t.2.1 else -(t.1 * t.2.1)).sum
    rcases exists_reduce_box_P hodd a.val b with ⟨φ_a, hRa, hCa, hMa, hPa, hNa⟩
    have ha_cast : (a.val : ZMod n) = a := ZMod.natCast_zmod_val a
    have hlog_le : Nat.log 2 a.val ≤ Nat.log 2 n := Nat.log_mono_right (ZMod.val_lt a).le
    rw [ha_cast] at hPa
    cases s with
    | true =>
      rcases exists_p3Diff hodd (a * b) acc 1 with ⟨ψ, hRψ, hCψ, hMψ, hPψ, hNψ⟩
      let φ := φ_a + φ_tl + (-ψ)
      refine ⟨φ,
        fun r ↦ by simp [φ, bR_add, bR_neg, hRa, hR_tl, hRψ],
        fun c ↦ by simp [φ, bC_add, bC_neg, hCa, hC_tl, hCψ],
        fun m ↦ by simp [φ, bM_add, bM_neg, hMa, hM_tl, hMψ], ?_, ?_⟩
      · intro u
        simp only [φ, bP_add, bP_neg, hPa, hP_tl, hPψ, List.map_cons, List.sum_cons, ite_true]
        have h1 : box (a * b + acc) 1 u = box 1 (a * b + acc) u := box_comm _ _ _
        have h2 : box (a * b) 1 u = box 1 (a * b) u := box_comm _ _ _
        have h3 : box acc 1 u = box 1 acc u := box_comm _ _ _
        rw [h1, h2, h3]
        ring
      · have hle : norm1 φ ≤ norm1 φ_a + norm1 φ_tl + norm1 ψ := by
          calc norm1 (φ_a + φ_tl + (-ψ))
              ≤ norm1 (φ_a + φ_tl) + norm1 (-ψ) := norm1_add _ _
            _ ≤ norm1 φ_a + norm1 φ_tl + norm1 ψ := by rw [norm1_neg]; exact Nat.add_le_add_right (norm1_add _ _) _
        simp only [List.length_cons]
        nlinarith
    | false =>
      rcases exists_p3Diff hodd (acc - a * b) (a * b) 1 with ⟨ψ, hRψ, hCψ, hMψ, hPψ, hNψ⟩
      let φ := (-φ_a) + φ_tl + ψ
      refine ⟨φ,
        fun r ↦ by simp [φ, bR_add, bR_neg, hRa, hR_tl, hRψ],
        fun c ↦ by simp [φ, bC_add, bC_neg, hCa, hC_tl, hCψ],
        fun m ↦ by simp [φ, bM_add, bM_neg, hMa, hM_tl, hMψ], ?_, ?_⟩
      · intro u
        simp only [φ, bP_add, bP_neg, hPa, hP_tl, hPψ, List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false]
        have h1 : box (acc - a * b + a * b) 1 u = box 1 acc u := by
          rw [sub_add_cancel, box_comm]
        have h2 : box (acc - a * b) 1 u = box 1 (-(a * b) + acc) u := by
          rw [box_comm]; congr 1; ring
        have h3 : box (a * b) 1 u = box 1 (a * b) u := box_comm _ _ _
        rw [h1, h2, h3]
        ring
      · have hle : norm1 φ ≤ norm1 φ_a + norm1 φ_tl + norm1 ψ := by
          calc norm1 ((-φ_a) + φ_tl + ψ)
              ≤ norm1 ((-φ_a) + φ_tl) + norm1 ψ := norm1_add _ _
            _ ≤ norm1 (-φ_a) + norm1 φ_tl + norm1 ψ := Nat.add_le_add_right (norm1_add _ _) _
            _ = norm1 φ_a + norm1 φ_tl + norm1 ψ := by rw [norm1_neg]
        simp only [List.length_cons]
        nlinarith

private def telescope {n : ℕ} : List (ZMod n) → List (ZMod n × ZMod n)
  | [] => []
  | x :: xs => (xs.sum, x) :: telescope xs

private lemma telescope_length {n : ℕ} (l : List (ZMod n)) :
    (telescope l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [telescope, ih]

private lemma telescope_delta_sum {n : ℕ} (l : List (ZMod n)) (u : ZMod n) :
    (l.map fun x ↦ delta x u - delta 0 u).sum =
      (delta l.sum u - delta 0 u) - ((telescope l).map fun p ↦ box p.1 p.2 u).sum := by
  induction l with
  | nil => simp [telescope]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, telescope, ih, box, add_comm xs.sum x]
    ring

private lemma telescope_quad {n : ℕ} (l : List (ZMod n)) :
    2 * ((telescope l).map fun p ↦ p.1 * p.2).sum =
      l.sum ^ 2 - (l.map fun x ↦ x ^ 2).sum := by
  induction l with
  | nil => simp [telescope]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, telescope]
    linear_combination ih

private lemma exists_mBox_list {n : ℕ} [NeZero n] (hodd : Odd n) (l : List (ZMod n × ZMod n)) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧
      (∀ m, bM φ m = (l.map fun p ↦ box p.1 p.2 m).sum) ∧
      (∀ u, bP φ u = -((l.map fun p ↦ box p.1 p.2 u).sum)) ∧
      norm1 φ ≤ 4 * l.length := by
  induction l with
  | nil =>
    exact ⟨0, fun _ ↦ by simp [bR], fun _ ↦ by simp [bC], fun _ ↦ by simp [bM],
      fun _ ↦ by simp [bP], by simp [norm1_zero]⟩
  | cons hd tl ih =>
    rcases ih with ⟨φ_tl, hR_tl, hC_tl, hM_tl, hP_tl, hN_tl⟩
    rcases exists_mBox hodd hd.1 hd.2 with ⟨φ_hd, hR_hd, hC_hd, hM_hd, hP_hd, hN_hd⟩
    refine ⟨φ_hd + φ_tl,
      fun r ↦ by simp [bR_add, hR_hd, hR_tl],
      fun c ↦ by simp [bC_add, hC_hd, hC_tl],
      fun m ↦ by simp [bM_add, hM_hd, hM_tl],
      fun u ↦ by simp [bP_add, hP_hd, hP_tl]; ring, ?_⟩
    have := norm1_add φ_hd φ_tl
    simp only [List.length_cons]
    omega

private lemma exists_zero_sum_signed_decomp {n : ℕ} [NeZero n] (hodd : Odd n)
    (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n))
    (hRC : SR.card = SC.card) (hRM : SR.card = SM.card) (hRP : SR.card = SP.card)
    (hSumM : (∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)))
    (hSumP : (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)))
    (hQuad : (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2))) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r : Fin n, bR φ r = if r ∈ SR then 1 else 0) ∧
      (∀ c : Fin n, bC φ c = if c ∈ SC then 1 else 0) ∧
      (∀ m : ZMod n, bM φ m = if m ∈ SM then 1 else 0) ∧
      (∀ u : ZMod n, bP φ u = if u ∈ SP then 1 else 0) ∧
      norm1 φ ≤ 256 * SR.card * (Nat.log 2 n + 1) := by
  classical
  set t := SR.card
  let eR : Fin t ≃ {x // x ∈ SR} := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let eC : Fin t ≃ {x // x ∈ SC} := (Fintype.equivFinOfCardEq (by simp [t, hRC])).symm
  let eM : Fin t ≃ {x // x ∈ SM} := (Fintype.equivFinOfCardEq (by simp [t, hRM])).symm
  let eP : Fin t ≃ {x // x ∈ SP} := (Fintype.equivFinOfCardEq (by simp [t, hRP])).symm
  let fR : Fin t → Fin n := fun i ↦ (eR i).1
  let fC : Fin t → Fin n := fun i ↦ (eC i).1
  let fM : Fin t → ZMod n := fun i ↦ (eM i).1
  let fP : Fin t → ZMod n := fun i ↦ (eP i).1
  have hsum_finset : ∀ {α β : Type} [DecidableEq α] [AddCommMonoid β]
      (S : Finset α) (e : Fin t ≃ {x // x ∈ S}) (g : α → β),
      ∑ x ∈ S, g x = ∑ i : Fin t, g (e i).1 := by
    intro α β _ _ S e g
    rw [← Finset.sum_coe_sort S g]
    exact (Equiv.sum_comp e (fun x : {x // x ∈ S} ↦ g x.1)).symm
  have hlist_sum : ∀ {β : Type} [AddCommMonoid β] (g : Fin t → β),
      ((List.finRange t).map g).sum = ∑ i : Fin t, g i := fun g ↦ by
    rw [← Fin.sum_univ_def]
  let lM : List (ZMod n) := (List.finRange t).map fM
  let lD : List (ZMod n) := (List.finRange t).map (fun i ↦ dm (fR i, fC i))
  let lP : List (ZMod n) := (List.finRange t).map fP
  let lE : List (ZMod n) := (List.finRange t).map (fun i ↦ dp (fR i, fC i))
  have hlM_sum : lM.sum = lD.sum := by
    dsimp only [lM, lD]
    rw [hlist_sum, hlist_sum]
    simp only [dm, Finset.sum_sub_distrib, fM, fR, fC]
    rw [← hsum_finset SM eM (fun m ↦ m), ← hsum_finset SC eC (fun c ↦ (c.val : ZMod n)),
      ← hsum_finset SR eR (fun r ↦ (r.val : ZMod n))]
    exact hSumM
  have hlP_sum : lP.sum = lE.sum := by
    dsimp only [lP, lE]
    rw [hlist_sum, hlist_sum]
    simp only [dp, Finset.sum_add_distrib, fP, fR, fC]
    rw [← hsum_finset SP eP (fun u ↦ u), ← hsum_finset SC eC (fun c ↦ (c.val : ZMod n)),
      ← hsum_finset SR eR (fun r ↦ (r.val : ZMod n))]
    exact hSumP
  -- Step 1: initial edges
  let φ0 : Fin n × Fin n → ℤ := fun p ↦ ∑ i : Fin t, edge1 (fR i, fC i) p
  have hφ0_R : ∀ r : Fin n, bR φ0 r = if r ∈ SR then 1 else 0 := by
    intro r
    have h1 : bR φ0 r = ∑ i : Fin t, bR (edge1 (fR i, fC i)) r := by
      simp only [bR, φ0]; rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∑ i : Fin t, bR (edge1 (fR i, fC i)) r = ∑ x ∈ SR, (if r = x then (1 : ℤ) else 0) := by
      rw [hsum_finset SR eR (fun x ↦ if r = x then (1 : ℤ) else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ (edge1_props (fR i, fC i)).1 r
    rw [h2, Finset.sum_ite_eq]
  have hφ0_C : ∀ c : Fin n, bC φ0 c = if c ∈ SC then 1 else 0 := by
    intro c
    have h1 : bC φ0 c = ∑ i : Fin t, bC (edge1 (fR i, fC i)) c := by
      simp only [bC, φ0]; rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∑ i : Fin t, bC (edge1 (fR i, fC i)) c = ∑ x ∈ SC, (if c = x then (1 : ℤ) else 0) := by
      rw [hsum_finset SC eC (fun x ↦ if c = x then (1 : ℤ) else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ (edge1_props (fR i, fC i)).2.1 c
    rw [h2, Finset.sum_ite_eq]
  have hφ0_M : ∀ m : ZMod n, bM φ0 m = ∑ i : Fin t, delta (dm (fR i, fC i)) m := by
    intro m
    simp only [bM, φ0]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (edge1_props (fR i, fC i)).2.2.1 m
  have hφ0_P : ∀ u : ZMod n, bP φ0 u = ∑ i : Fin t, delta (dp (fR i, fC i)) u := by
    intro u
    simp only [bP, φ0]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (edge1_props (fR i, fC i)).2.2.2.1 u
  have hφ0_N : norm1 φ0 ≤ t := by
    simp only [norm1, φ0]
    calc ∑ p : Fin n × Fin n, (∑ i : Fin t, edge1 (fR i, fC i) p).natAbs
        ≤ ∑ p : Fin n × Fin n, ∑ i : Fin t, (edge1 (fR i, fC i) p).natAbs :=
          Finset.sum_le_sum fun p _ ↦ Int.natAbs_sum_le _ _
      _ = ∑ i : Fin t, norm1 (edge1 (fR i, fC i)) := by rw [Finset.sum_comm]; rfl
      _ = t := by simp [fun i ↦ (edge1_props (fR i, fC i)).2.2.2.2]
  -- Step 2: fix M using mBox on telescope lD and telescope lM
  rcases exists_mBox_list hodd (telescope lD) with ⟨φD, hRD, hCD, hMD, hPD, hND⟩
  rcases exists_mBox_list hodd (telescope lM) with ⟨φM, hRM', hCM, hMM, hPM, hNM⟩
  -- Step 3: fix P using exists_combine_box_P
  let P_list : List (ZMod n × ZMod n × Bool) :=
    ((telescope lD).map fun p ↦ (p.1, p.2, true)) ++
    ((telescope lM).map fun p ↦ (p.1, p.2, false)) ++
    ((telescope lE).map fun p ↦ (p.1, p.2, true)) ++
    ((telescope lP).map fun p ↦ (p.1, p.2, false))
  rcases exists_combine_box_P hodd P_list with ⟨φP, hRP', hCP, hMP, hPP, hNP⟩
  have hPlist_len : P_list.length = 4 * t := by
    simp [P_list, telescope_length, lD, lM, lE, lP]; omega
  have hPlist_acc : (P_list.map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum = 0 := by
    rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
    have h2 : 2 * (P_list.map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum = 0 := by
      have hmap : ∀ (xs : List (ZMod n × ZMod n)),
          ((xs.map fun p ↦ (p.1, p.2, true)).map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum =
            (xs.map fun p ↦ p.1 * p.2).sum := by
        intro xs; induction xs with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ite_true, ih]
      have hmapF : ∀ (xs : List (ZMod n × ZMod n)),
          ((xs.map fun p ↦ (p.1, p.2, false)).map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum =
            -((xs.map fun p ↦ p.1 * p.2).sum) := by
        intro xs; induction xs with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false, ih]; ring
      simp only [P_list, List.map_append, List.sum_append, hmap, hmapF]
      have hqD := telescope_quad lD
      have hqM := telescope_quad lM
      have hqE := telescope_quad lE
      have hqP := telescope_quad lP
      have hsq_M : (lM.map fun x ↦ x ^ 2).sum = ∑ m ∈ SM, m ^ 2 := by
        dsimp only [lM]
        rw [List.map_map, hlist_sum]
        exact (hsum_finset SM eM (fun x ↦ x ^ 2)).symm
      have hsq_P : (lP.map fun x ↦ x ^ 2).sum = ∑ u ∈ SP, u ^ 2 := by
        dsimp only [lP]
        rw [List.map_map, hlist_sum]
        exact (hsum_finset SP eP (fun x ↦ x ^ 2)).symm
      have hsq_DE : (lD.map fun x ↦ x ^ 2).sum + (lE.map fun x ↦ x ^ 2).sum =
          2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2)) := by
        dsimp only [lD, lE]
        rw [List.map_map, List.map_map, hlist_sum, hlist_sum, ← Finset.sum_add_distrib]
        rw [hsum_finset SR eR (fun r ↦ (r.val : ZMod n) ^ 2),
          hsum_finset SC eC (fun c ↦ (c.val : ZMod n) ^ 2),
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Function.comp_def, dm, dp, fR, fC]; ring
      have hsq1 : lM.sum ^ 2 = lD.sum ^ 2 := congrArg (· ^ 2) hlM_sum
      have hsq2 : lP.sum ^ 2 = lE.sum ^ 2 := congrArg (· ^ 2) hlP_sum
      rw [mul_add, mul_add, mul_add, mul_neg, mul_neg, hqD, hqM, hqE, hqP,
        ← hsq1, ← hsq2, hsq_M, hsq_P]
      linear_combination hQuad - hsq_DE
    have hmul := congrArg (fun z ↦ i2 * z) h2
    simp only [mul_zero] at hmul
    linear_combination hmul - (P_list.map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum * hi2
  let φ := φ0 + φD + (-φM) + φP
  have hdelta_diff : ∀ (l1 l2 : List (ZMod n)) (x : ZMod n),
      l1.length = l2.length → l1.sum = l2.sum →
      (l1.map fun a ↦ delta a x).sum - (l2.map fun a ↦ delta a x).sum =
        ((telescope l2).map fun p ↦ box p.1 p.2 x).sum - ((telescope l1).map fun p ↦ box p.1 p.2 x).sum := by
    intro l1 l2 x hlen hsum
    have hsub : ∀ l : List (ZMod n),
        (l.map fun a ↦ delta a x - delta 0 x).sum = (l.map fun a ↦ delta a x).sum - (l.length : ℤ) * delta 0 x := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
    have h1 := telescope_delta_sum l1 x
    have h2 := telescope_delta_sum l2 x
    rw [hsub l1] at h1
    rw [hsub l2] at h2
    rw [hlen, hsum] at h1
    linarith
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; simp [φ, bR_add, bR_neg, hφ0_R, hRD, hRM', hRP']
  · intro c; simp [φ, bC_add, bC_neg, hφ0_C, hCD, hCM, hCP]
  · intro m
    simp only [φ, bM_add, bM_neg, hφ0_M, hMD, hMM, hMP, add_zero]
    have hSM_eq : (if m ∈ SM then (1 : ℤ) else 0) = (lM.map fun a ↦ delta a m).sum := by
      simp only [lM, List.map_map, hlist_sum, Function.comp_def, delta]
      rw [← hsum_finset SM eM (fun a ↦ if m = a then (1 : ℤ) else 0), Finset.sum_ite_eq]
    have hD_eq : (∑ i : Fin t, delta (dm (fR i, fC i)) m) = (lD.map fun a ↦ delta a m).sum := by
      simp only [lD, List.map_map, hlist_sum, Function.comp_def]
    have hdiff := hdelta_diff lM lD m (by simp [lM, lD]) hlM_sum
    linarith
  · intro u
    simp only [φ, bP_add, bP_neg, hφ0_P, hPD, hPM, hPP, hPlist_acc, box_zero_right, sub_zero]
    have hmapT : ∀ (xs : List (ZMod n × ZMod n)),
        ((xs.map fun p ↦ (p.1, p.2, true)).map fun q ↦ if q.2.2 then box q.1 q.2.1 u else -box q.1 q.2.1 u).sum =
          (xs.map fun p ↦ box p.1 p.2 u).sum := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ite_true, ih]
    have hmapF : ∀ (xs : List (ZMod n × ZMod n)),
        ((xs.map fun p ↦ (p.1, p.2, false)).map fun q ↦ if q.2.2 then box q.1 q.2.1 u else -box q.1 q.2.1 u).sum =
          -((xs.map fun p ↦ box p.1 p.2 u).sum) := by
      intro xs; induction xs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false, ih]; ring
    simp only [P_list, List.map_append, List.sum_append, hmapT, hmapF]
    have hSP_eq : (if u ∈ SP then (1 : ℤ) else 0) = (lP.map fun a ↦ delta a u).sum := by
      simp only [lP, List.map_map, hlist_sum, Function.comp_def, delta]
      rw [← hsum_finset SP eP (fun a ↦ if u = a then (1 : ℤ) else 0), Finset.sum_ite_eq]
    have hE_eq : (∑ i : Fin t, delta (dp (fR i, fC i)) u) = (lE.map fun a ↦ delta a u).sum := by
      simp only [lE, List.map_map, hlist_sum, Function.comp_def]
    have hdiff := hdelta_diff lP lE u (by simp [lP, lE]) hlP_sum
    linarith
  · have hlenD : (telescope lD).length = t := by simp [telescope_length, lD]
    have hlenM : (telescope lM).length = t := by simp [telescope_length, lM]
    rw [hlenD] at hND; rw [hlenM] at hNM; rw [hPlist_len] at hNP
    have hnorm : norm1 φ ≤ norm1 φ0 + norm1 φD + norm1 φM + norm1 φP := by
      calc norm1 (φ0 + φD + (-φM) + φP)
          ≤ norm1 (φ0 + φD + (-φM)) + norm1 φP := norm1_add _ _
        _ ≤ norm1 (φ0 + φD) + norm1 (-φM) + norm1 φP := Nat.add_le_add_right (norm1_add _ _) _
        _ ≤ norm1 φ0 + norm1 φD + norm1 φM + norm1 φP := by
            rw [norm1_neg]; exact Nat.add_le_add_right (Nat.add_le_add_right (norm1_add _ _) _) _
    nlinarith

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1


theorem OMA.solution :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro n SR SC SM SP dm dp hodd hRC hRM hRP hsumM hsumP hsq
  haveI : NeZero n := ⟨by rcases hodd with ⟨t, rfl⟩; omega⟩
  exact OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1.exists_zero_sum_signed_decomp
    hodd SR SC SM SP hRC hRM hRP hsumM hsumP hsq
