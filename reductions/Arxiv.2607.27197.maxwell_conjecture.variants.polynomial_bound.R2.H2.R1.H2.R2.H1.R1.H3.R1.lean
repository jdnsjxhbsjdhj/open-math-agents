import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Factor the static polynomial-bit-ratio well-conditioned transfer H3 into two components:
1. H1: Unconditional geometric confinement and charge avoidance for separated configurations
   with bounded charge magnitudes and nonzero total charge. Every equilibrium is confined
   inside radius 64 * n * Q * L + 2 * L and stays at distance at least 1 / (4 * n * Q)
   from every charge site.
2. H2: Purely integral polynomial-bit-size well-conditioned transfer, removing the spatial
   scale parameters R and r and all explicit separation bounds from the target.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1

open Arxiv.«2607.27197»
open scoped BigOperators

/-- Unconditional geometric confinement and charge avoidance for separated configurations
with bounded charge magnitudes and nonzero total charge. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (q : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)) (Q L : ℝ),
      1 ≤ Q → 1 ≤ L →
      (∀ j, 1 ≤ |q j| ∧ |q j| ≤ Q) →
      1 ≤ |∑ j, q j| →
      (∀ j, ‖a₀ j‖ ≤ L) →
      (∀ i j, i ≠ j → 1 ≤ dist (a₀ i) (a₀ j)) →
      ∀ x ∈ equilibria q a₀,
        ‖x‖ ≤ 64 * (n : ℝ) * Q * L + 2 * L ∧
        ∀ j, 1 / (4 * (n : ℝ) * Q) ≤ dist x (a₀ j)

/-- Purely integral polynomial-bit-size well-conditioned transfer: from any normalized
full-span Morse configuration and finite equilibrium sample S, obtain nonzero integer
charges with nonzero total charge, injective integer sites, both bounded in magnitude
by 2^(B * n^d), and a well-conditioned equilibrium sample capturing at least a
1 / (B * n^d) fraction of S. -/
def H2 : Prop :=
  ∃ B d : ℕ, ∀ (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3))
    (S : Finset (EuclideanSpace ℝ (Fin 3))),
    Function.Injective b → affineSpan ℝ (Set.range b) = ⊤ →
    b ⟨0, hn⟩ = 0 → (∀ j, ‖b j‖ ≤ 1) → (∃ j, ‖b j‖ = 1) →
    (∀ j, p j ≠ 0) → (∑ j, |p j|) = 1 →
    (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
    (∀ x ∈ S, x ∈ equilibria p b) →
    ∃ (q : Fin n → ℤ) (a₀ : Fin n → Fin 3 → ℤ) (S' : Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧ Function.Injective a₀ ∧
      (∀ j, (|q j| : ℝ) ≤ (2 : ℝ) ^ (B * n ^ d)) ∧
      (∀ j k, (|a₀ j k| : ℝ) ≤ (2 : ℝ) ^ (B * n ^ d)) ∧
      (let qR : Fin n → ℝ := fun j => (q j : ℝ)
       let aR : Fin n → EuclideanSpace ℝ (Fin 3) :=
         fun j => WithLp.toLp 2 (fun k => (a₀ j k : ℝ))
       (∀ x ∈ S', x ∈ equilibria qR aR) ∧
       (∀ x ∈ S',
         let F := fun y : EuclideanSpace ℝ (Fin 3) =>
           ∑ j, (qR j / ‖y - aR j‖ ^ 3) • (y - aR j)
         let A := ∑ j, |qR j| / ‖x - aR j‖ ^ 2
         ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
           A * ‖v‖ ≤ (2 : ℝ) ^ (B * n ^ d) * ‖x - aR j‖ * ‖fderiv ℝ F x v‖)) ∧
      S.card ≤ (B * n ^ d) * S'.card

section Proof

private lemma nat_le_two_pow_self (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  exact_mod_cast (Nat.lt_two_pow_self (n := m)).le

private lemma int_abs_ge_one {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
  have h2 : (1 : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

private lemma norm_toLp_int_le {v : Fin 3 → ℤ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hv : ∀ k, (|v k| : ℝ) ≤ Q) :
    ‖WithLp.toLp 2 (fun k => (v k : ℝ))‖ ≤ 2 * Q := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ k : Fin 3, ‖(v k : ℝ)‖ ^ 2 ≤ (2 * Q) ^ 2 := by
    have hterm : ∀ k : Fin 3, ‖(v k : ℝ)‖ ^ 2 ≤ Q ^ 2 := by
      intro k
      have hk : |(v k : ℝ)| ≤ Q := by simpa [Int.cast_abs] using hv k
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (v k : ℝ)]) hk
    calc ∑ k : Fin 3, ‖(v k : ℝ)‖ ^ 2
        ≤ ∑ _k : Fin 3, Q ^ 2 := Finset.sum_le_sum (fun k _ => hterm k)
      _ = 3 * Q ^ 2 := by simp
      _ ≤ (2 * Q) ^ 2 := by nlinarith
  calc Real.sqrt (∑ k : Fin 3, ‖(v k : ℝ)‖ ^ 2)
      ≤ Real.sqrt ((2 * Q) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * Q := Real.sqrt_sq (by linarith)

private lemma dist_toLp_int_ge_one {u v : Fin 3 → ℤ} (hne : u ≠ v) :
    (1 : ℝ) ≤ dist (WithLp.toLp 2 (fun k => (u k : ℝ)))
      (WithLp.toLp 2 (fun k => (v k : ℝ))) := by
  have hex : ∃ k : Fin 3, u k ≠ v k := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  obtain ⟨k, hk⟩ := hex
  have hsub : u k - v k ≠ 0 := sub_ne_zero.mpr hk
  have h1 : (1 : ℝ) ≤ |((u k - v k : ℤ) : ℝ)| := int_abs_ge_one hsub
  have h2 : |((u k - v k : ℤ) : ℝ)| =
      ‖(WithLp.toLp 2 (fun j => (u j : ℝ)) - WithLp.toLp 2 (fun j => (v j : ℝ))) k‖ := by
    simp [Real.norm_eq_abs]
  rw [dist_eq_norm]
  calc (1 : ℝ) ≤ |((u k - v k : ℤ) : ℝ)| := h1
    _ = ‖(WithLp.toLp 2 (fun j => (u j : ℝ)) - WithLp.toLp 2 (fun j => (v j : ℝ))) k‖ := h2
    _ ≤ ‖WithLp.toLp 2 (fun j => (u j : ℝ)) - WithLp.toLp 2 (fun j => (v j : ℝ))‖ :=
          PiLp.norm_apply_le _ k

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1.H3 := by
  rintro hConf ⟨B, d, hInt⟩
  let d' : ℕ := max d 1
  let B' : ℕ := 13 + 3 * B
  refine ⟨B', d', ?_⟩
  intro n hn p b S hb hspan hb0 hble hbeq hp hpl1 hmorse hS
  obtain ⟨q, a₀, S', hqne, hqsum, hainj, hqbd, habd, ⟨hS'eq, hS'cond⟩, hcard⟩ :=
    hInt n hn p b S hb hspan hb0 hble hbeq hp hpl1 hmorse hS
  let qR : Fin n → ℝ := fun j => (q j : ℝ)
  let aR : Fin n → EuclideanSpace ℝ (Fin 3) :=
    fun j => WithLp.toLp 2 (fun k => (a₀ j k : ℝ))
  let Q : ℝ := (2 : ℝ) ^ (B * n ^ d)
  let L : ℝ := 2 * Q
  have hQ_ge1 : (1 : ℝ) ≤ Q := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hQ_pos : (0 : ℝ) < Q := by linarith
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hqR_bd : ∀ j, 1 ≤ |qR j| ∧ |qR j| ≤ Q := by
    intro j
    refine ⟨int_abs_ge_one (hqne j), ?_⟩
    simpa [qR, Int.cast_abs] using hqbd j
  have hqR_sum : 1 ≤ |∑ j, qR j| := by
    have h := int_abs_ge_one hqsum
    simpa [qR, Int.cast_sum] using h
  have haR_bd : ∀ j, ‖aR j‖ ≤ L := fun j => norm_toLp_int_le hQ_pos.le (habd j)
  have haR_sep : ∀ i j, i ≠ j → 1 ≤ dist (aR i) (aR j) := by
    intro i j hij
    exact dist_toLp_int_ge_one (fun heq => hij (hainj heq))
  let r : ℝ := 1 / (4 * (n : ℝ) * Q)
  let R : ℝ := 2 * (64 * (n : ℝ) * Q * L + 2 * L + 1)
  have hr_pos : 0 < r := by positivity
  have hR_pos : 0 < R := by positivity
  have h2r_le1 : 2 * r ≤ 1 := by
    dsimp only [r]
    rw [show 2 * (1 / (4 * (n : ℝ) * Q)) = 1 / (2 * (n : ℝ) * Q) by ring]
    rw [div_le_one (by positivity)]
    nlinarith
  have hnd_le : n ^ d ≤ n ^ d' := Nat.pow_le_pow_right hn (le_max_left d 1)
  have hn1_le : n ≤ n ^ d' := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ d' := Nat.pow_le_pow_right hn (le_max_right d 1)
  have h1_le : 1 ≤ n ^ d' := Nat.one_le_pow d' n hn
  have hBnd_le : B * n ^ d ≤ B' * n ^ d' := by
    have hB : B ≤ B' := by dsimp [B']; omega
    exact Nat.mul_le_mul hB hnd_le
  have hexp : 11 + 2 * n + 3 * B * n ^ d ≤ B' * n ^ d' := by
    dsimp only [B']
    nlinarith
  have hR_le : R ≤ (2 : ℝ) ^ (B' * n ^ d') * r := by
    have hden_pos : 0 < 4 * (n : ℝ) * Q := by positivity
    have hprod : R * (4 * (n : ℝ) * Q) ≤ (2 : ℝ) ^ (B' * n ^ d') := by
      have hn2 : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
        calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg n) (nat_le_two_pow_self n) 2
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
      have hQ3 : Q ^ 3 = (2 : ℝ) ^ (3 * B * n ^ d) := by
        dsimp only [Q]
        rw [← pow_mul]
        congr 1
        ring
      have hpoly : R * (4 * (n : ℝ) * Q) ≤ 2048 * (n : ℝ) ^ 2 * Q ^ 3 := by
        dsimp only [R, L]
        have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hQ_le_sq : Q ≤ Q ^ 2 := by nlinarith
        have hQ2_le_cube : Q ^ 2 ≤ Q ^ 3 := by nlinarith
        have h1 : (n : ℝ) * Q ≤ (n : ℝ) ^ 2 * Q ^ 3 := by
          calc (n : ℝ) * Q ≤ (n : ℝ) ^ 2 * Q := mul_le_mul_of_nonneg_right hn_le_sq hQ_pos.le
            _ ≤ (n : ℝ) ^ 2 * Q ^ 3 := mul_le_mul_of_nonneg_left (hQ_le_sq.trans hQ2_le_cube) (sq_nonneg _)
        have h2 : (n : ℝ) * Q ^ 2 ≤ (n : ℝ) ^ 2 * Q ^ 3 := by
          calc (n : ℝ) * Q ^ 2 ≤ (n : ℝ) ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right hn_le_sq (sq_nonneg _)
            _ ≤ (n : ℝ) ^ 2 * Q ^ 3 := mul_le_mul_of_nonneg_left hQ2_le_cube (sq_nonneg _)
        have hexpR : R * (4 * (n : ℝ) * Q) =
            1024 * ((n : ℝ) ^ 2 * Q ^ 3) + 32 * ((n : ℝ) * Q ^ 2) + 8 * ((n : ℝ) * Q) := by
          dsimp only [R, L]; ring
        have hpos3 : 0 ≤ (n : ℝ) ^ 2 * Q ^ 3 := by positivity
        linarith
      calc R * (4 * (n : ℝ) * Q)
          ≤ 2048 * (n : ℝ) ^ 2 * Q ^ 3 := hpoly
        _ = (2 : ℝ) ^ 11 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (3 * B * n ^ d) := by
              rw [hQ3]; norm_num
        _ ≤ (2 : ℝ) ^ 11 * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (3 * B * n ^ d) := by
              gcongr
        _ = (2 : ℝ) ^ (11 + 2 * n + 3 * B * n ^ d) := by
              rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (B' * n ^ d') :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hRr : R = R * (4 * (n : ℝ) * Q) * r := by
      dsimp only [r]
      field_simp [hden_pos.ne']
    rw [hRr]
    exact mul_le_mul_of_nonneg_right hprod hr_pos.le
  have hQ_le_B' : Q ≤ (2 : ℝ) ^ (B' * n ^ d') :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hBnd_le
  refine ⟨qR, aR, R, r, Q, S', ?_, hR_pos, hr_pos, hQ_ge1, hR_le, hQ_le_B', ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact Int.cast_ne_zero.mpr (hqne j)
  · intro j
    rw [Metric.mem_ball, dist_zero_right]
    have hj := haR_bd j
    have hpos : 0 ≤ 64 * (n : ℝ) * Q * L := by positivity
    dsimp only [R]
    linarith
  · intro i j hij
    exact h2r_le1.trans (haR_sep i j hij)
  · intro x hx
    have hxeq : x ∈ equilibria qR aR := hS'eq x hx
    obtain ⟨hnorm, hdist⟩ := hConf n hn qR aR Q L hQ_ge1 hL_ge1 hqR_bd hqR_sum haR_bd haR_sep x hxeq
    refine ⟨hxeq, ?_, hdist⟩
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]
    linarith
  · intro x hx
    exact hS'cond x hx
  · exact hcard.trans (Nat.mul_le_mul_right S'.card hBnd_le)

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1
