import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Cauchy-Schwarz, step-1 bracket-linearization, Heisenberg realization, and higher-step
h-free linearization reduction of
Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1.H3.

This reduction decomposes nonzero-frequency quasipolynomial linearization into four
self-contained components:
- H1: Two-step Cauchy-Schwarz bound controlling the correlation of h(x) * h(x + a)
  against any family R(a, x) by the 4-fold additive-quadruple energy of R.
- H2: Quasipolynomial bracket-linearization for step-1 phases with large 4-fold energy
  (BSG + Sanders Bogolyubov-Ruzsa).
- H3: Realization of step-1 bracket-linear phases with O(M / N) drift as a bounded
  linear combination of 2-variable (x, a) polynomial nilsequences on U(2, b1).
- H4: Higher-step (s >= 2) h-free quasipolynomial 4-fold energy linearization into
  2-variable (x, a) polynomial nilsequences on U(s + 1, b1).
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1

open Finset Real
open scoped Classical

/-- Two-step Cauchy-Schwarz bound controlling the correlation of a bounded function h(x) * h(x + a)
against any family R a x by the 4-fold additive-quadruple energy of R on H'. -/
def H1 : Prop :=
  ∀ (N : ℕ) (h : ℕ → ℝ) (H' : Finset ℕ) (R : ℕ → ℕ → ℂ) (w : ℕ → ℂ),
    3 ≤ N →
    (∀ x, |h x| ≤ 1) →
    (∀ x ∉ Icc 1 N, h x = 0) →
    H' ⊆ Icc 1 (N - 1) →
    (∀ a ∈ H', ‖w a‖ ≤ 1) →
    ‖∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * R a x‖ ^ 4 ≤
      (N : ℝ) ^ 4 *
        ∑ a1 ∈ H', ∑ a2 ∈ H', ∑ a3 ∈ H', ∑ a4 ∈ H',
          if a1 + a4 = a2 + a3 then
            ‖∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
              R a1 (y - a1) * starRingEnd ℂ (R a2 (y - a1)) *
              starRingEnd ℂ (R a3 (y - a3)) * R a4 (y - a3)‖
          else 0

/-- Quasipolynomial bracket-linearization for step-1 phases: if a family of linear phases
x -> e(alpha_a * x) over a dense set H has large 4-fold additive-quadruple energy, then on
a quasipolynomially dense subset H' the phases agree up to O(exp(E) / N) mod 1 with a
bracket-linear function of rank <= floor(E) whose fractional parts lie in [1/4, 3/4]. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N : ℕ) (ε δ : ℝ) (H : Finset ℕ) (α : ℕ → ℝ),
      3 ≤ N → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      H ⊆ Icc 1 (N - 1) → δ * (N : ℝ) ≤ (H.card : ℝ) →
      let eC (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      ε * (H.card : ℝ) ^ 4 ≤
        (∑ a1 ∈ H, ∑ a2 ∈ H, ∑ a3 ∈ H, ∑ a4 ∈ H,
          if a1 + a4 = a2 + a3 then
            ‖∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
              eC ((α a1 - α a2 - α a3 + α a4) * (y : ℝ))‖
          else 0) →
      let E := C * (log (1 / ε) + log (1 / δ) + 1) ^ D
      exp E < (N : ℝ) →
      ∃ (H' : Finset ℕ) (r : ℕ) (θ0 : ℝ) (γ β t : Fin r → ℝ),
        H' ⊆ H ∧
        exp (-E) * (N : ℝ) ≤ (H'.card : ℝ) ∧
        r ≤ ⌊E⌋₊ ∧
        ∀ a ∈ H',
          (∀ j : Fin r, (1 / 4 : ℝ) ≤ Int.fract (β j * (a : ℝ) - t j) ∧
            Int.fract (β j * (a : ℝ) - t j) ≤ (3 / 4 : ℝ)) ∧
          ∃ z : ℤ,
            |α a - (θ0 + ∑ j : Fin r, γ j * Int.fract (β j * (a : ℝ) - t j)) - (z : ℝ)| ≤
              exp E / (N : ℝ)

/-- Realization of bracket-linear phases with O(M / N) drift as 2-variable U(2, b1) nilsequences. -/
def H3 : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (N r b1 : ℕ) (M ε : ℝ) (H' : Finset ℕ) (α : ℕ → ℝ) (θ0 : ℝ) (γ β t : Fin r → ℝ),
  3 ≤ N → r ≤ b1 → 1 ≤ b1 → 1 ≤ M → 0 < ε → ε ≤ 1 →
  (∀ a ∈ H', (∀ j : Fin r, (1 / 4 : ℝ) ≤ Int.fract (β j * a - t j) ∧
    Int.fract (β j * a - t j) ≤ 3 / 4) ∧
    ∃ z : ℤ, |α a - (θ0 + ∑ j : Fin r, γ j * Int.fract (β j * a - t j)) - z| ≤ M / N) →
  let Mat2 := Matrix (Fin 3 × Fin b1) (Fin 3 × Fin b1) ℝ
  let U2 (A : Mat2) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
    (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
  let Fp2 (L : ℝ) (f : Mat2 → ℂ) := (∀ X, U2 X → ‖f X‖ ≤ 1) ∧
    (∀ X γ', U2 X → U2 γ' → (∀ u v, ∃ z : ℤ, γ' u v = z) → f (X * γ') = f X) ∧
    (∀ X E', U2 X → U2 E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) → ‖f (E' * X) - f X‖ ≤ L * d)
  ∃ (m : ℕ) (G : Fin m → ℕ → ℕ → Mat2) (F1 : Fin m → Mat2 → ℂ) (c : ℕ → Fin m → ℂ),
  1 ≤ m ∧ (m : ℝ) ≤ C * M ^ 2 / ε ∧ (∀ k x a, U2 (G k x a)) ∧
  (∀ k, ∀ i j : Fin 3, i < j → ∀ p q : Fin b1,
    ∃ Q : Fin (j.val - i.val + 1) → Fin (j.val - i.val + 1) → ℝ,
    (∀ u v, j.val - i.val < u.val + v.val ∨ 1 < u.val → Q u v = 0) ∧
    ∀ x a, G k x a (i, p) (j, q) = ∑ u, ∑ v, Q u v * (x : ℝ) ^ u.val * (a : ℝ) ^ v.val) ∧
  (∀ k, Fp2 (C * b1) (F1 k)) ∧ (∀ a ∈ H', ∑ k : Fin m, ‖c a k‖ ≤ C * M ^ 2) ∧
  ∀ a ∈ H', ∀ x ∈ Icc 1 N,
    ‖Complex.exp (((2 * Real.pi * (α a * x) : ℝ) : ℂ) * Complex.I) -
      ∑ k : Fin m, c a k * F1 k (G k x a)‖ ≤ ε

/-- Higher-step (s >= 2) h-free quasipolynomial 4-fold energy linearization into U(s + 1, b1). -/
def H4 : Prop := ∀ s ≥ 2, ∃ C > (0 : ℝ), ∃ D : ℕ, ∀ (N b : ℕ) (M ε δ : ℝ) (H : Finset ℕ),
 let Mt t k := Matrix (Fin (t+1) × Fin k) (Fin (t+1) × Fin k) ℝ
 ∀ (Fc : Mt s b → ℂ) (ξ : Fin b → Fin b → ℤ) (g : ℕ → ℕ → Mt s b),
 3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 → H ⊆ Icc 1 (N-1) → δ*N ≤ H.card →
 let U t k (A : Mt t k) := (∀ i j p q, j < i → A (i,p) (j,q) = 0) ∧
  ∀ i p q, A (i,p) (i,q) = if p = q then 1 else 0
 let Fp t k (L : ℝ) (f : Mt t k → ℂ) := (∀ X, U t k X → ‖f X‖ ≤ 1) ∧
  (∀ X γ, U t k X → U t k γ → (∀ u v, ∃ z : ℤ, γ u v = z) → f (X*γ) = f X) ∧
  ∀ X Y, U t k X → U t k Y → ∀ d ≥ 0, (∀ u v, |(Y-1) u v| ≤ d) → ‖f (Y*X) - f X‖ ≤ L*d
 let CM (v : Fin b → Fin b → ℝ) : Mt s b :=
  fun a c => (if a = c then 1 else 0) + if a.1.1 = 0 ∧ c.1.1 = s then v a.2 c.2 else 0
 Fp s b M Fc → (∀ p q, |(ξ p q : ℝ)| ≤ M) → (∃ p q, ξ p q ≠ 0) →
 (∀ X, U s b X → ∀ v, Fc (CM v * X) =
  Complex.exp (((2*Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * v p q : ℝ) : ℂ) * Complex.I) * Fc X) →
 (∀ a ∈ H, (∀ n, U s b (g a n)) ∧ ∀ i j, i < j → ∀ p q,
  ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.1-i.1 ∧ ∀ n, g a n (i,p) (j,q) = Q.eval (n : ℝ)) →
 let E := C * (b + log M + log (1/ε) + log (1/δ) + 1) ^ D
 exp E < N → ∀ b1 ≥ ⌊E⌋₊ + 1, ∃ (H' : Finset ℕ) (m : ℕ) (G : Fin m → ℕ → ℕ → Mt (s+1) b1)
  (F1 : Fin m → Mt (s+1) b1 → ℂ) (c : ℕ → Fin m → ℂ),
 H' ⊆ H ∧ exp (-E)*N ≤ H'.card ∧ (m : ℝ) ≤ exp E ∧ (∀ k x a, U (s+1) b1 (G k x a)) ∧
 (∀ k (i j : Fin (s+2)), i < j → ∀ p q, let d := j.1-i.1
  ∃ Q : Fin (d+1) → Fin (d+1) → ℝ, (∀ u v, d < u.1+v.1 ∨ s < u.1 → Q u v = 0) ∧
  ∀ x a, G k x a (i,p) (j,q) = ∑ u, ∑ v, Q u v * (x : ℝ)^u.1 * (a : ℝ)^v.1) ∧
 (∀ k, Fp (s+1) b1 (max (exp E) (8 * ((s+2)*b1 : ℝ)^(s+3))) (F1 k)) ∧
 (∀ a ∈ H', ∑ k, ‖c a k‖ ≤ exp E) ∧
 let R a x := Fc (g a x) - ∑ k, c a k * F1 k (G k x a)
 (∑ a ∈ H', ∑ p ∈ H', ∑ q ∈ H', ∑ r ∈ H', if a+r = p+q then ‖∑ y ∈ Icc (max a q + 1) (N-(p-a)),
  R a (y-a) * star (R p (y-a)) * star (R q (y-q)) * R r (y-q)‖ else 0) ≤ ε * H'.card^4

section

private noncomputable def eC (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  dsimp [eC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  dsimp [eC]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  dsimp [eC]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem exists_unit_phase (z : ℂ) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧ w * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz; exact ⟨0, by simp, by simp⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private theorem fin_pigeonhole {m : ℕ} (hm : 1 ≤ m) (S : Finset ℕ) (f : ℕ → Fin m) :
    ∃ k : Fin m, (S.card : ℝ) / (m : ℝ) ≤ ((S.filter (fun a => f a = k)).card : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  by_contra h
  push Not at h
  have hsum_card : ∑ k : Fin m, (S.filter (fun a => f a = k)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 : f a = i := (Finset.mem_filter.mp ha1).2
      have h2 : f a = j := (Finset.mem_filter.mp ha2).2
      exact hij (h1.symm.trans h2)
  have hsum_lt : ∑ k : Fin m, ((S.filter (fun a => f a = k)).card : ℝ) <
      ∑ _k : Fin m, (S.card : ℝ) / (m : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    · intro k _; exact h k
  have hrhs : ∑ _k : Fin m, (S.card : ℝ) / (m : ℝ) = (S.card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hmpos]
  have hlhs : ∑ k : Fin m, ((S.filter (fun a => f a = k)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hsum_card
  linarith

private theorem eval_eq_of_natDegree_le_one (Q : Polynomial ℝ) (hdeg : Q.natDegree ≤ 1) (t : ℝ) :
    Q.eval t = Q.coeff 1 * t + Q.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
  simp [Finset.sum_range_succ]
  ring

private theorem linear_le_exp {C0 x : ℝ} (hC0 : 0 < C0) (hx1 : 1 ≤ x) (hxbig : 4 * C0 ≤ x) :
    C0 * ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ exp x := by
  have hx0 : 0 ≤ x := by linarith
  have hfl : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x := by
    push_cast
    linarith [Nat.floor_le hx0]
  have hexp2 : x ^ 2 / ((2 : ℕ).factorial : ℝ) ≤ exp x :=
    Real.pow_div_factorial_le_exp x hx0 2
  have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hfac] at hexp2
  nlinarith

private theorem poly_le_exp_of_large {s : ℕ} {x : ℝ} (hx1 : 1 ≤ x)
    (hxbig : 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ) ≤ x) :
    8 * (((s + 2 : ℕ) : ℝ) * ((⌊x⌋₊ + 1 : ℕ) : ℝ)) ^ (s + 3) ≤ exp x := by
  have hx0 : 0 ≤ x := by linarith
  have hfl : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * x := by
    push_cast
    linarith [Nat.floor_le hx0]
  have hbase : ((s + 2 : ℕ) : ℝ) * ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (2 * ((s + 2 : ℕ) : ℝ)) * x := by
    have hs : (0 : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  have hpow : (((s + 2 : ℕ) : ℝ) * ((⌊x⌋₊ + 1 : ℕ) : ℝ)) ^ (s + 3) ≤
      (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * x ^ (s + 3) := by
    calc (((s + 2 : ℕ) : ℝ) * ((⌊x⌋₊ + 1 : ℕ) : ℝ)) ^ (s + 3)
        ≤ ((2 * ((s + 2 : ℕ) : ℝ)) * x) ^ (s + 3) :=
          pow_le_pow_left₀ (by positivity) hbase (s + 3)
      _ = (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * x ^ (s + 3) := mul_pow _ _ _
  have hfac_pos : (0 : ℝ) < ((s + 4).factorial : ℝ) := by positivity
  have hexp : x ^ (s + 4) / ((s + 4).factorial : ℝ) ≤ exp x :=
    Real.pow_div_factorial_le_exp x hx0 (s + 4)
  have hstep : 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * x ^ (s + 3) ≤
      x ^ (s + 4) / ((s + 4).factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    have hpow_eq : x ^ (s + 4) = x * x ^ (s + 3) := by
      rw [show s + 4 = (s + 3) + 1 by omega, pow_succ']
    rw [hpow_eq]
    have hx3 : 0 ≤ x ^ (s + 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hxbig hx3
    linarith
  calc 8 * (((s + 2 : ℕ) : ℝ) * ((⌊x⌋₊ + 1 : ℕ) : ℝ)) ^ (s + 3)
      ≤ 8 * ((2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * x ^ (s + 3)) :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * x ^ (s + 3) := by ring
    _ ≤ x ^ (s + 4) / ((s + 4).factorial : ℝ) := hstep
    _ ≤ exp x := hexp

private theorem log_two_le_one : log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc log 2 ≤ log (exp 1) := Real.log_le_log (by norm_num) h2e
    _ = 1 := Real.log_exp 1

private theorem log_four_le_two : log 4 ≤ 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  linarith [log_two_le_one]

private theorem log_16_le_four : log 16 ≤ 4 := by
  have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
  rw [h16, Real.log_pow]
  push_cast
  linarith [log_two_le_one]

private theorem step1_case (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
    let Mat (t k : ℕ) := Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ
    ∀ (Fc : Mat 1 b → ℂ) (ξ : Fin b → Fin b → ℤ),
    3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → (∀ x, |h x| ≤ 1) →
    (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
    let U (t k : ℕ) (A : Mat t k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
      (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
    let Fp (t k : ℕ) (L : ℝ) (f : Mat t k → ℂ) := (∀ X, U t k X → ‖f X‖ ≤ 1) ∧
      (∀ X γ, U t k X → U t k γ → (∀ u v, ∃ z : ℤ, γ u v = z) → f (X * γ) = f X) ∧
      (∀ X E', U t k X → U t k E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
        ‖f (E' * X) - f X‖ ≤ L * d)
    let CM (v : Fin b → Fin b → ℝ) : Mat 1 b :=
      fun a c => (if a = c then 1 else 0) + (if a.1.val = 0 ∧ c.1.val = 1 then v a.2 c.2 else 0)
    Fp 1 b M Fc → (∀ p q, |(ξ p q : ℝ)| ≤ M) → (∃ p q, ξ p q ≠ 0) →
    (∀ X, U 1 b X → ∀ v, Fc (CM v * X) =
      Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * v p q : ℝ) : ℂ) * Complex.I) * Fc X) →
    (∀ a ∈ H, ∃ g : ℕ → Mat 1 b, (∀ n, U 1 b (g n)) ∧
      (∀ i j, i < j → ∀ p q, ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
        ∀ n, g n (i, p) (j, q) = Q.eval (n : ℝ)) ∧
      η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖) →
    let E := C * ((b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1) ^ D
    exp E < N → let b1 := ⌊E⌋₊ + 1
    ∃ (G : ℕ → ℕ → Mat 2 b1) (F1 : Mat 2 b1 → ℂ) (Ha : Finset ℕ),
    (∀ x a, U 2 b1 (G x a)) ∧ (∀ i j : Fin 3, i < j → ∀ p q : Fin b1,
      ∃ Q : Fin (j.val - i.val + 1) → Fin (j.val - i.val + 1) → ℝ,
      (∀ u v, j.val - i.val < u.val + v.val ∨ 1 < u.val → Q u v = 0) ∧
      ∀ x a, G x a (i, p) (j, q) = ∑ u, ∑ v, Q u v * (x : ℝ) ^ u.val * (a : ℝ) ^ v.val) ∧
    Fp 2 b1 (exp E) F1 ∧ Ha ⊆ H ∧ exp (-E) * N ≤ Ha.card ∧
    ∀ a ∈ Ha, exp (-E) * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 (G x a)‖ := by
  obtain ⟨C2, hC2, D2, hspec2⟩ := h2
  obtain ⟨C3, hC3, hspec3⟩ := h3
  let D : ℕ := max D2 1
  let C : ℝ := max (4 * C3 + 1) (3 * C2 * (4 : ℝ) ^ D2 + max (log C3) 0 + 3)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, D, ?_⟩
  intro N b M η δ h H Mat Fc ξ hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
    U Fp CM hFp _hξbd _hξne hFcent hcorr E hNbig b1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let K : ℝ := (b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1
  have hlogM0 : 0 ≤ log M := Real.log_nonneg hM
  have hlogη0 : 0 ≤ log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1)
  have hlogδ0 : 0 ≤ log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hKD1 : 1 ≤ K ^ D := one_le_pow₀ hK1
  have hE_eq : E = C * K ^ D := rfl
  have hE_ge_C : C ≤ E := by
    rw [hE_eq]
    simpa using mul_le_mul_of_nonneg_left hKD1 hC_pos.le
  have hE1 : 1 ≤ E := by
    have : 4 * C3 + 1 ≤ C := le_max_left _ _
    linarith
  have hE_ge_4C3 : 4 * C3 ≤ E := by
    have : 4 * C3 + 1 ≤ C := le_max_left _ _
    linarith
  have hU1_one : U 1 b (1 : Mat 1 b) := by
    dsimp only [U]
    refine ⟨?_, ?_⟩
    · intro i j p q hji
      have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
      change (1 : Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ) (i, p) (j, q) = 0
      simp [hne]
    · intro i p q
      change (1 : Matrix (Fin 2 × Fin b) (Fin 2 × Fin b) ℝ) (i, p) (i, q) = if p = q then 1 else 0
      simp [Matrix.one_apply]
  have hFc_factor : ∀ X : Mat 1 b, U 1 b X →
      Fc X = eC (∑ p : Fin b, ∑ q : Fin b, (ξ p q : ℝ) * X (0, p) (1, q)) * Fc 1 := by
    intro X hX
    let v : Fin b → Fin b → ℝ := fun p q => X (0, p) (1, q)
    have hXeq : X = CM v * 1 := by
      rw [mul_one]
      ext ⟨i, p⟩ ⟨j, q⟩
      dsimp [CM, v]
      fin_cases i <;> fin_cases j
      · simpa using hX.2 0 p q
      · simp
      · have hlt : (0 : Fin 2) < (1 : Fin 2) := by decide
        simpa using hX.1 1 0 p q hlt
      · simpa using hX.2 1 p q
    conv_lhs => rw [hXeq]
    exact hFcent 1 hU1_one v
  have hα_exists : ∀ a ∈ H, ∃ α : ℝ,
      η * (N : ℝ) ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α * (x : ℝ))‖ := by
    intro a ha
    obtain ⟨g, hgU, hgP, hgcorr⟩ := hcorr a ha
    have h01 : (0 : Fin 2) < (1 : Fin 2) := by decide
    choose Q hQdeg hQeval using fun p q : Fin b => hgP 0 1 h01 p q
    let α : ℝ := ∑ p : Fin b, ∑ q : Fin b, (ξ p q : ℝ) * (Q p q).coeff 1
    let β : ℝ := ∑ p : Fin b, ∑ q : Fin b, (ξ p q : ℝ) * (Q p q).coeff 0
    refine ⟨α, ?_⟩
    have hgx : ∀ x : ℕ, Fc (g x) = (Fc 1 * eC β) * eC (α * (x : ℝ)) := by
      intro x
      rw [hFc_factor (g x) (hgU x)]
      have hlin : ∑ p : Fin b, ∑ q : Fin b, (ξ p q : ℝ) * g x (0, p) (1, q) =
          β + α * (x : ℝ) := by
        dsimp [α, β]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hQeval p q x, eval_eq_of_natDegree_le_one (Q p q) (by simpa using hQdeg p q) (x : ℝ)]
        ring
      rw [hlin, eC_add]
      ring
    have hsum_eq : ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x) =
        (Fc 1 * eC β) * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α * (x : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hgx x]
      ring
    rw [hsum_eq, norm_mul, norm_mul, norm_eC, mul_one] at hgcorr
    have hFc1 : ‖Fc 1‖ ≤ 1 := hFp.1 1 hU1_one
    have hle : ‖Fc 1‖ * ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α * (x : ℝ))‖ ≤
        1 * ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α * (x : ℝ))‖ :=
      mul_le_mul_of_nonneg_right hFc1 (norm_nonneg _)
    linarith
  let α : ℕ → ℝ := fun a => if ha : a ∈ H then Classical.choose (hα_exists a ha) else 0
  have hα_corr : ∀ a ∈ H,
      η * (N : ℝ) ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ))‖ := by
    intro a ha
    dsimp [α]
    rw [dif_pos ha]
    exact Classical.choose_spec (hα_exists a ha)
  choose w hw_bd hw_eq using fun a : ℕ =>
    exists_unit_phase (∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ)))
  have hsum_lower : η * (N : ℝ) * (H.card : ℝ) ≤
      ‖∑ a ∈ H, w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ))‖ := by
    have hrew : ∑ a ∈ H, w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ)) =
        ((∑ a ∈ H, ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ))‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => hw_eq a
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc η * (N : ℝ) * (H.card : ℝ)
        = ∑ _a ∈ H, η * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ H, ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ))‖ :=
          Finset.sum_le_sum fun a ha => hα_corr a ha
  have hcs := h1 N h H (fun a x => eC (α a * (x : ℝ))) w hN hhbd hhsupp hHsub (fun a _ => hw_bd a)
  have h4fold_eq :
      (∑ a1 ∈ H, ∑ a2 ∈ H, ∑ a3 ∈ H, ∑ a4 ∈ H,
        if a1 + a4 = a2 + a3 then
          ‖∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
            eC (α a1 * ((y - a1 : ℕ) : ℝ)) *
            starRingEnd ℂ (eC (α a2 * ((y - a1 : ℕ) : ℝ))) *
            starRingEnd ℂ (eC (α a3 * ((y - a3 : ℕ) : ℝ))) *
            eC (α a4 * ((y - a3 : ℕ) : ℝ))‖
        else 0) =
      (∑ a1 ∈ H, ∑ a2 ∈ H, ∑ a3 ∈ H, ∑ a4 ∈ H,
        if a1 + a4 = a2 + a3 then
          ‖∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
            eC ((α a1 - α a2 - α a3 + α a4) * (y : ℝ))‖
        else 0) := by
    refine Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
      Finset.sum_congr rfl fun a3 _ => Finset.sum_congr rfl fun a4 _ => ?_
    split_ifs with hq
    · let c0 : ℂ := eC (-α a1 * (a1 : ℝ) + α a2 * (a1 : ℝ) + α a3 * (a3 : ℝ) - α a4 * (a3 : ℝ))
      have hinner :
          ∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
            eC (α a1 * ((y - a1 : ℕ) : ℝ)) *
            starRingEnd ℂ (eC (α a2 * ((y - a1 : ℕ) : ℝ))) *
            starRingEnd ℂ (eC (α a3 * ((y - a3 : ℕ) : ℝ))) *
            eC (α a4 * ((y - a3 : ℕ) : ℝ)) =
          c0 * ∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
            eC ((α a1 - α a2 - α a3 + α a4) * (y : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hlo : max a1 a3 + 1 ≤ y := (Finset.mem_Icc.mp hy).1
        have ha1y : a1 ≤ y := by omega
        have ha3y : a3 ≤ y := by omega
        rw [Nat.cast_sub ha1y, Nat.cast_sub ha3y, ← eC_neg, ← eC_neg,
          ← eC_add, ← eC_add, ← eC_add, ← eC_add]
        congr 1
        ring
      rw [hinner, norm_mul, norm_eC, one_mul]
    · rfl
  rw [h4fold_eq] at hcs
  have h4fold_ge : η ^ 4 * (H.card : ℝ) ^ 4 ≤
      ∑ a1 ∈ H, ∑ a2 ∈ H, ∑ a3 ∈ H, ∑ a4 ∈ H,
        if a1 + a4 = a2 + a3 then
          ‖∑ y ∈ Icc (max a1 a3 + 1) (N - (a2 - a1)),
            eC ((α a1 - α a2 - α a3 + α a4) * (y : ℝ))‖
        else 0 := by
    have hpow : (η * (N : ℝ) * (H.card : ℝ)) ^ 4 ≤
        ‖∑ a ∈ H, w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ))‖ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hsum_lower 4
    have hcomb := hpow.trans hcs
    have hN4 : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
    have hrew : (η * (N : ℝ) * (H.card : ℝ)) ^ 4 = (N : ℝ) ^ 4 * (η ^ 4 * (H.card : ℝ) ^ 4) := by
      ring
    rw [hrew] at hcomb
    exact le_of_mul_le_mul_left hcomb hN4
  have hη4_pos : 0 < η ^ 4 := by positivity
  have hη4_le1 : η ^ 4 ≤ 1 := pow_le_one₀ hη0.le hη1
  let E2 : ℝ := C2 * (log (1 / η ^ 4) + log (1 / δ) + 1) ^ D2
  have hK2_le : log (1 / η ^ 4) + log (1 / δ) + 1 ≤ 4 * K := by
    have hdiv : 1 / η ^ 4 = (1 / η) ^ 4 := by rw [one_div, one_div, inv_pow]
    rw [hdiv, Real.log_pow]
    push_cast
    dsimp [K]
    linarith
  have hK2_nn : 0 ≤ log (1 / η ^ 4) + log (1 / δ) + 1 := by
    have h1' : 0 ≤ log (1 / η ^ 4) := Real.log_nonneg ((one_le_div hη4_pos).mpr hη4_le1)
    linarith
  have hE2_le_part : E2 ≤ C2 * (4 : ℝ) ^ D2 * K ^ D := by
    have h1' : (log (1 / η ^ 4) + log (1 / δ) + 1) ^ D2 ≤ (4 * K) ^ D2 :=
      pow_le_pow_left₀ hK2_nn hK2_le D2
    have h2' : K ^ D2 ≤ K ^ D := pow_le_pow_right₀ hK1 (le_max_left _ _)
    calc E2 ≤ C2 * (4 * K) ^ D2 := mul_le_mul_of_nonneg_left h1' hC2.le
      _ = C2 * (4 : ℝ) ^ D2 * K ^ D2 := by rw [mul_pow]; ring
      _ ≤ C2 * (4 : ℝ) ^ D2 * K ^ D := mul_le_mul_of_nonneg_left h2' (by positivity)
  have hE2_nn : 0 ≤ E2 := mul_nonneg hC2.le (pow_nonneg hK2_nn D2)
  have h3E2_budget : 3 * E2 + max (log C3) 0 + log (1 / η) + 2 ≤ E := by
    have hC_ge : 3 * C2 * (4 : ℝ) ^ D2 + max (log C3) 0 + 3 ≤ C := le_max_right _ _
    have hlogη_K : log (1 / η) ≤ K := by dsimp [K]; linarith
    have hK_KD : K ≤ K ^ D := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ D := pow_le_pow_right₀ hK1 (le_max_right _ _)
    have hlogη_KD : log (1 / η) ≤ K ^ D := hlogη_K.trans hK_KD
    have h1KD : 1 ≤ K ^ D := hKD1
    have hmax0 : 0 ≤ max (log C3) 0 := le_max_right _ _
    calc 3 * E2 + max (log C3) 0 + log (1 / η) + 2
        ≤ 3 * (C2 * (4 : ℝ) ^ D2 * K ^ D) + max (log C3) 0 * K ^ D + K ^ D + 2 * K ^ D := by
          nlinarith
      _ = (3 * C2 * (4 : ℝ) ^ D2 + max (log C3) 0 + 3) * K ^ D := by ring
      _ ≤ C * K ^ D := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = E := rfl
  have hE2_le_E : E2 ≤ E := by
    have : 0 ≤ max (log C3) 0 := le_max_right _ _
    linarith
  have hNbig2 : exp E2 < (N : ℝ) := (Real.exp_le_exp.mpr hE2_le_E).trans_lt hNbig
  obtain ⟨H', r, θ0, γ, β, t, hH'sub, hH'card, hr_le, hH'prop⟩ :=
    hspec2 N (η ^ 4) δ H α hN hη4_pos hη4_le1 hδ0 hδ1 hHsub hHcard h4fold_ge hNbig2
  have hr_le_b1 : r ≤ b1 := by
    change r ≤ ⌊E2⌋₊ at hr_le
    have hfl : ⌊E2⌋₊ ≤ ⌊E⌋₊ := Nat.floor_mono hE2_le_E
    dsimp [b1]; omega
  have hb1_ge1 : 1 ≤ b1 := by dsimp [b1]; omega
  have hM2_ge1 : 1 ≤ exp E2 := Real.one_le_exp hE2_nn
  have hηhalf_pos : 0 < η / 2 := by positivity
  have hηhalf_le1 : η / 2 ≤ 1 := by linarith
  obtain ⟨m, G, F1, c, hm1, hm_le, hGU, hGP, hFFp, hc_bd, happrox⟩ :=
    hspec3 N r b1 (exp E2) (η / 2) H' α θ0 γ β t hN hr_le_b1 hb1_ge1 hM2_ge1
      hηhalf_pos hηhalf_le1 hH'prop
  have hC3b1_le : C3 * (b1 : ℝ) ≤ exp E := by
    dsimp [b1]
    exact linear_le_exp hC3 hE1 hE_ge_4C3
  have hexp_ge_C3 : C3 ≤ exp (max (log C3) 0) := by
    calc C3 = exp (log C3) := (Real.exp_log hC3).symm
      _ ≤ exp (max (log C3) 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have hgood_choice : ∀ a ∈ H', ∃ k : Fin m,
      (η / (2 * (C3 * exp E2 ^ 2))) * (N : ℝ) ≤
        ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ := by
    intro a ha
    have hcorr_a := hα_corr a (hH'sub ha)
    have hdiff : ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ)) -
        ∑ k : Fin m, c a k * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ ≤
        (η / 2) * (N : ℝ) := by
      have hswap : ∑ k : Fin m, c a k * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a) =
          ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ∑ k : Fin m, c a k * F1 k (G k x a) := by
        calc ∑ k : Fin m, c a k * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)
            = ∑ k : Fin m, ∑ x ∈ Icc 1 N,
                ((h x * h (x + a) : ℝ) : ℂ) * (c a k * F1 k (G k x a)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x ∈ Icc 1 N, ∑ k : Fin m,
                ((h x * h (x + a) : ℝ) : ℂ) * (c a k * F1 k (G k x a)) := Finset.sum_comm
          _ = ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ∑ k : Fin m, c a k * F1 k (G k x a) := by
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, ← Finset.sum_sub_distrib]
      calc ‖∑ x ∈ Icc 1 N, (((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ)) -
              ((h x * h (x + a) : ℝ) : ℂ) * ∑ k : Fin m, c a k * F1 k (G k x a))‖
          ≤ ∑ x ∈ Icc 1 N, ‖((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ)) -
              ((h x * h (x + a) : ℝ) : ℂ) * ∑ k : Fin m, c a k * F1 k (G k x a)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x ∈ Icc 1 N, (η / 2) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have h1' : |h x| * |h (x + a)| ≤ 1 := by
              calc |h x| * |h (x + a)| ≤ 1 * 1 :=
                    mul_le_mul (hhbd x) (hhbd (x + a)) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc |h x| * |h (x + a)| * ‖eC (α a * (x : ℝ)) - ∑ k : Fin m, c a k * F1 k (G k x a)‖
                ≤ 1 * (η / 2) := mul_le_mul h1' (happrox a ha x hx) (norm_nonneg _) zero_le_one
              _ = η / 2 := one_mul _
        _ = (η / 2) * (N : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    have htri := norm_sub_norm_le
      (∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * eC (α a * (x : ℝ)))
      (∑ k : Fin m, c a k * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a))
    have hlin_ge : (η / 2) * (N : ℝ) ≤
        ∑ k : Fin m, ‖c a k‖ * ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ := by
      have h1' : (η / 2) * (N : ℝ) ≤
          ‖∑ k : Fin m, c a k * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ := by
        linarith
      have h2' : ‖∑ k : Fin m, c a k * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ ≤
          ∑ k : Fin m, ‖c a k‖ * ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ := by
        calc _ ≤ ∑ k : Fin m, ‖c a k * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ :=
              norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun k _ => norm_mul _ _
      exact h1'.trans h2'
    by_contra hnone
    push Not at hnone
    have hsum_le : ∑ k : Fin m, ‖c a k‖ *
        ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ ≤
        (∑ k : Fin m, ‖c a k‖) * ((η / (2 * (C3 * exp E2 ^ 2))) * (N : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hnone k).le (norm_nonneg _)
    have hsum_strict : ∑ k : Fin m, ‖c a k‖ *
        ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ <
        (C3 * exp E2 ^ 2) * ((η / (2 * (C3 * exp E2 ^ 2))) * (N : ℝ)) := by
      by_cases hcz : ∑ k : Fin m, ‖c a k‖ = 0
      · rw [hcz, zero_mul] at hsum_le
        have hpos : (0 : ℝ) < (C3 * exp E2 ^ 2) * ((η / (2 * (C3 * exp E2 ^ 2))) * (N : ℝ)) := by
          positivity
        linarith
      · have hcz_pos : 0 < ∑ k : Fin m, ‖c a k‖ :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Ne.symm hcz)
        have hex_k : ∃ k : Fin m, 0 < ‖c a k‖ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ k : Fin m, ‖c a k‖ = 0 :=
            Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (norm_nonneg _)
          exact hcz h0
        obtain ⟨k0, hk0⟩ := hex_k
        have hlt1 : ∑ k : Fin m, ‖c a k‖ *
            ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 k (G k x a)‖ <
            (∑ k : Fin m, ‖c a k‖) * ((η / (2 * (C3 * exp E2 ^ 2))) * (N : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hnone k).le (norm_nonneg _))
            ⟨k0, Finset.mem_univ k0, mul_lt_mul_of_pos_left (hnone k0) hk0⟩
        have hle2 : (∑ k : Fin m, ‖c a k‖) * ((η / (2 * (C3 * exp E2 ^ 2))) * (N : ℝ)) ≤
            (C3 * exp E2 ^ 2) * ((η / (2 * (C3 * exp E2 ^ 2))) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (hc_bd a ha) (by positivity)
        exact lt_of_lt_of_le hlt1 hle2
    have hcancel : (C3 * exp E2 ^ 2) * ((η / (2 * (C3 * exp E2 ^ 2))) * (N : ℝ)) =
        (η / 2) * (N : ℝ) := by
      have hne : C3 * exp E2 ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  let fchoice : ℕ → Fin m := fun a =>
    if ha : a ∈ H' then Classical.choose (hgood_choice a ha) else ⟨0, by omega⟩
  obtain ⟨k, hk_pig⟩ := fin_pigeonhole hm1 H' fchoice
  let Ha : Finset ℕ := H'.filter (fun a => fchoice a = k)
  refine ⟨G k, F1 k, Ha, hGU k, hGP k, ?_, (Finset.filter_subset _ _).trans hH'sub, ?_, ?_⟩
  · refine ⟨(hFFp k).1, (hFFp k).2.1, ?_⟩
    intro X E' hX hE' d hd hEbd
    exact ((hFFp k).2.2 X E' hX hE' d hd hEbd).trans (mul_le_mul_of_nonneg_right hC3b1_le hd)
  · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hdiv_le : exp (-E) * (N : ℝ) ≤ (H'.card : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hmpos]
      have hprod_le : exp (-E) * (m : ℝ) ≤ exp (-E2) := by
        have hm_exp : (m : ℝ) ≤ exp (2 * E2 + max (log C3) 0 + log (1 / η) + 2) := by
          have h2le : (2 : ℝ) ≤ exp 2 := by
            have h1' : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            exact h1'.trans (Real.exp_le_exp.mpr (by norm_num))
          have h1' : C3 * exp E2 ^ 2 / (η / 2) = 2 * C3 * (1 / η) * exp (2 * E2) := by
            rw [← Real.exp_nat_mul]
            push_cast
            field_simp [ne_of_gt hη0]
          calc (m : ℝ) ≤ C3 * exp E2 ^ 2 / (η / 2) := hm_le
            _ = 2 * C3 * (1 / η) * exp (2 * E2) := h1'
            _ ≤ exp 2 * exp (max (log C3) 0) * exp (log (1 / η)) * exp (2 * E2) := by
                rw [Real.exp_log (one_div_pos.mpr hη0)]
                have h2c : 2 * C3 ≤ exp 2 * exp (max (log C3) 0) :=
                  mul_le_mul h2le hexp_ge_C3 hC3.le (Real.exp_pos _).le
                have h2c1 : 2 * C3 * (1 / η) ≤ exp 2 * exp (max (log C3) 0) * (1 / η) :=
                  mul_le_mul_of_nonneg_right h2c (by positivity)
                exact mul_le_mul_of_nonneg_right h2c1 (Real.exp_pos _).le
            _ = exp (2 * E2 + max (log C3) 0 + log (1 / η) + 2) := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
        calc exp (-E) * (m : ℝ)
            ≤ exp (-E) * exp (2 * E2 + max (log C3) 0 + log (1 / η) + 2) :=
              mul_le_mul_of_nonneg_left hm_exp (Real.exp_pos _).le
          _ = exp (2 * E2 + max (log C3) 0 + log (1 / η) + 2 - E) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ exp (-E2) := Real.exp_le_exp.mpr (by linarith)
      calc exp (-E) * (N : ℝ) * (m : ℝ)
          = (exp (-E) * (m : ℝ)) * (N : ℝ) := by ring
        _ ≤ exp (-E2) * (N : ℝ) := mul_le_mul_of_nonneg_right hprod_le hNpos.le
        _ ≤ (H'.card : ℝ) := hH'card
    exact hdiv_le.trans hk_pig
  · intro a ha
    have haH' : a ∈ H' := (Finset.mem_filter.mp ha).1
    have hfk : fchoice a = k := (Finset.mem_filter.mp ha).2
    have hspec := Classical.choose_spec (hgood_choice a haH')
    have hkeq : Classical.choose (hgood_choice a haH') = k := by
      dsimp [fchoice] at hfk
      rwa [dif_pos haH'] at hfk
    rw [hkeq] at hspec
    have hcoef_le : exp (-E) ≤ η / (2 * (C3 * exp E2 ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have hdenom : 2 * (C3 * exp E2 ^ 2) * (1 / η) ≤ exp E := by
        have h2le : (2 : ℝ) ≤ exp 2 := by
          have h1' : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact h1'.trans (Real.exp_le_exp.mpr (by norm_num))
        calc 2 * (C3 * exp E2 ^ 2) * (1 / η)
            = 2 * C3 * (1 / η) * exp (2 * E2) := by
              rw [← Real.exp_nat_mul]; push_cast; ring
          _ ≤ exp 2 * exp (max (log C3) 0) * exp (log (1 / η)) * exp (2 * E2) := by
              rw [Real.exp_log (one_div_pos.mpr hη0)]
              have h2c : 2 * C3 ≤ exp 2 * exp (max (log C3) 0) :=
                mul_le_mul h2le hexp_ge_C3 hC3.le (Real.exp_pos _).le
              have h2c1 : 2 * C3 * (1 / η) ≤ exp 2 * exp (max (log C3) 0) * (1 / η) :=
                mul_le_mul_of_nonneg_right h2c (by positivity)
              exact mul_le_mul_of_nonneg_right h2c1 (Real.exp_pos _).le
          _ = exp (2 * E2 + max (log C3) 0 + log (1 / η) + 2) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
          _ ≤ exp E := Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdenom (Real.exp_pos (-E)).le
      have hcancel : exp (-E) * exp E = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hcancel] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul hη0.le
      have hcancelη : (1 / η) * η = 1 := one_div_mul_cancel (ne_of_gt hη0)
      calc exp (-E) * (2 * (C3 * exp E2 ^ 2))
          = exp (-E) * (2 * (C3 * exp E2 ^ 2) * (1 / η)) * η := by
            field_simp [ne_of_gt hη0]
        _ ≤ 1 * η := hmul2
        _ = η := one_mul η
    exact (mul_le_mul_of_nonneg_right hcoef_le hNpos.le).trans hspec

private theorem extract_from_decomp (h1 : H1)
    {N m : ℕ} {η E4 : ℝ} {h : ℕ → ℝ} {H' : Finset ℕ}
    {φ : ℕ → ℕ → ℂ} {ψ : Fin m → ℕ → ℕ → ℂ} {c : ℕ → Fin m → ℂ}
    (hN : 3 ≤ N) (hη0 : 0 < η) (hH'pos : (0 : ℝ) < (H'.card : ℝ))
    (hhbd : ∀ x, |h x| ≤ 1) (hhsupp : ∀ x ∉ Icc 1 N, h x = 0)
    (hH'sub : H' ⊆ Icc 1 (N - 1))
    (hψbd : ∀ k a x, ‖ψ k a x‖ ≤ 1)
    (hc_bd : ∀ a ∈ H', ∑ k : Fin m, ‖c a k‖ ≤ exp E4)
    (hcorr : ∀ a ∈ H', η * (N : ℝ) ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * φ a x‖)
    (hR4fold :
      let R a x := φ a x - ∑ k : Fin m, c a k * ψ k a x
      (∑ a ∈ H', ∑ p ∈ H', ∑ q ∈ H', ∑ r ∈ H',
        if a + r = p + q then
          ‖∑ y ∈ Icc (max a q + 1) (N - (p - a)),
            R a (y - a) * star (R p (y - a)) * star (R q (y - q)) * R r (y - q)‖
        else 0) ≤ (η / 2) ^ 4 * (H'.card : ℝ) ^ 4) :
    ∃ (k : Fin m) (Ha : Finset ℕ),
      Ha ⊆ H' ∧
      ((η / 4) * exp (-E4) * (H'.card : ℝ)) / (m : ℝ) ≤ (Ha.card : ℝ) ∧
      ∀ a ∈ Ha, (η / 4) * exp (-E4) * (N : ℝ) ≤
        ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let R : ℕ → ℕ → ℂ := fun a x => φ a x - ∑ k : Fin m, c a k * ψ k a x
  choose w hw_bd hw_eq using fun a : ℕ =>
    exists_unit_phase (∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * φ a x)
  have hsum_Fc : η * (N : ℝ) * (H'.card : ℝ) ≤
      ‖∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * φ a x‖ := by
    have hrew : ∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * φ a x =
        ((∑ a ∈ H', ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * φ a x‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ => hw_eq a
    rw [hrew, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc η * (N : ℝ) * (H'.card : ℝ)
        = ∑ _a ∈ H', η * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ H', ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * φ a x‖ :=
          Finset.sum_le_sum fun a ha => hcorr a ha
  have hR_bound : ‖∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * R a x‖ ≤
      (η / 2) * (N : ℝ) * (H'.card : ℝ) := by
    have hcs := h1 N h H' R w hN hhbd hhsupp hH'sub (fun a _ => hw_bd a)
    have h4 : ‖∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * R a x‖ ^ 4 ≤
        ((η / 2) * (N : ℝ) * (H'.card : ℝ)) ^ 4 := by
      calc _ ≤ (N : ℝ) ^ 4 * ((η / 2) ^ 4 * (H'.card : ℝ) ^ 4) :=
            hcs.trans (mul_le_mul_of_nonneg_left hR4fold (pow_nonneg hNpos.le 4))
        _ = ((η / 2) * (N : ℝ) * (H'.card : ℝ)) ^ 4 := by ring
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ (η / 2) * (N : ℝ) * (H'.card : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) hNpos.le) hH'pos.le
    have h4lt := pow_lt_pow_left₀ hlt hnn (Nat.succ_ne_zero 3)
    linarith
  have hstruct_ge : (η / 2) * (N : ℝ) * (H'.card : ℝ) ≤
      ∑ a ∈ H', ∑ k : Fin m, ‖c a k‖ *
        ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ := by
    have hsplit : ∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * φ a x =
        (∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * R a x) +
        (∑ a ∈ H', w a * ∑ k : Fin m, c a k *
          ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add]
      congr 1
      have hswap : ∑ k : Fin m, c a k *
          ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x =
          ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) *
            ∑ k : Fin m, c a k * ψ k a x := by
        calc _ = ∑ k : Fin m, ∑ x ∈ Icc 1 N,
                ((h x * h (x + a) : ℝ) : ℂ) * (c a k * ψ k a x) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ x ∈ Icc 1 N, ∑ k : Fin m,
                ((h x * h (x + a) : ℝ) : ℂ) * (c a k * ψ k a x) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [R]; ring
    have htri := norm_add_le
      (∑ a ∈ H', w a * ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * R a x)
      (∑ a ∈ H', w a * ∑ k : Fin m, c a k *
        ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x)
    rw [← hsplit] at htri
    have hnorm_sum : ‖∑ a ∈ H', w a * ∑ k : Fin m, c a k *
          ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ ≤
        ∑ a ∈ H', ∑ k : Fin m, ‖c a k‖ *
          ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ := by
      calc _ ≤ ∑ a ∈ H', ‖w a * ∑ k : Fin m, c a k *
              ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ H', ∑ k : Fin m, ‖c a k‖ *
              ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            calc ‖w a‖ * ‖∑ k : Fin m, c a k *
                    ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖
                ≤ 1 * ‖∑ k : Fin m, c a k *
                    ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ :=
                  mul_le_mul_of_nonneg_right (hw_bd a) (norm_nonneg _)
              _ = ‖∑ k : Fin m, c a k *
                    ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ := one_mul _
              _ ≤ ∑ k : Fin m, ‖c a k *
                    ∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ := norm_sum_le _ _
              _ = _ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    linarith
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero] at hstruct_ge
    have hpos : (0 : ℝ) < (η / 2) * (N : ℝ) * (H'.card : ℝ) := by positivity
    linarith
  let corr_val : ℕ → Fin m → ℝ := fun a k =>
    ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖
  let best_val : ℕ → ℝ := fun a =>
    (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (corr_val a)
  have hbest_le_N : ∀ a, best_val a ≤ (N : ℝ) := by
    intro a
    dsimp [best_val]
    apply Finset.sup'_le
    intro k _
    calc corr_val a k
        ≤ ∑ x ∈ Icc 1 N, ‖((h x * h (x + a) : ℝ) : ℂ) * ψ k a x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1' : |h x| * |h (x + a)| ≤ 1 := by
            calc |h x| * |h (x + a)| ≤ 1 * 1 :=
                  mul_le_mul (hhbd x) (hhbd (x + a)) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |h x| * |h (x + a)| * ‖ψ k a x‖
              ≤ 1 * 1 := mul_le_mul h1' (hψbd k a x) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (N : ℝ) := by simp
  have hsum_best : (η / 2) * exp (-E4) * (N : ℝ) * (H'.card : ℝ) ≤ ∑ a ∈ H', best_val a := by
    have h1' : ∑ a ∈ H', ∑ k : Fin m, ‖c a k‖ * corr_val a k ≤
        exp E4 * ∑ a ∈ H', best_val a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      calc ∑ k : Fin m, ‖c a k‖ * corr_val a k
          ≤ ∑ k : Fin m, ‖c a k‖ * best_val a := by
            refine Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (Finset.le_sup' (corr_val a) (Finset.mem_univ k))
                (norm_nonneg _)
        _ = (∑ k : Fin m, ‖c a k‖) * best_val a := (Finset.sum_mul _ _ _).symm
        _ ≤ exp E4 * best_val a := by
            have hbv0 : 0 ≤ best_val a :=
              (norm_nonneg _).trans (Finset.le_sup' (corr_val a) (Finset.mem_univ ⟨0, by omega⟩))
            exact mul_le_mul_of_nonneg_right (hc_bd a ha) hbv0
    have h2' := hstruct_ge.trans h1'
    have hmul := mul_le_mul_of_nonneg_left h2' (Real.exp_pos (-E4)).le
    have hcancel : exp (-E4) * exp E4 = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (η / 2) * exp (-E4) * (N : ℝ) * (H'.card : ℝ)
        = exp (-E4) * ((η / 2) * (N : ℝ) * (H'.card : ℝ)) := by ring
      _ ≤ exp (-E4) * (exp E4 * ∑ a ∈ H', best_val a) := hmul
      _ = (exp (-E4) * exp E4) * ∑ a ∈ H', best_val a := by ring
      _ = ∑ a ∈ H', best_val a := by rw [hcancel, one_mul]
  let thresh : ℝ := (η / 4) * exp (-E4) * (N : ℝ)
  let H'' : Finset ℕ := H'.filter (fun a => thresh ≤ best_val a)
  have hH''_card : (η / 4) * exp (-E4) * (H'.card : ℝ) ≤ (H''.card : ℝ) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not H' (fun a => thresh ≤ best_val a) best_val).symm
    have hpart1 : ∑ a ∈ H'', best_val a ≤ (H''.card : ℝ) * (N : ℝ) := by
      calc ∑ a ∈ H'', best_val a ≤ ∑ _a ∈ H'', (N : ℝ) :=
            Finset.sum_le_sum fun a _ => hbest_le_N a
        _ = (H''.card : ℝ) * (N : ℝ) := by simp [nsmul_eq_mul]
    have hpart2 : ∑ a ∈ H'.filter (fun a => ¬(thresh ≤ best_val a)), best_val a ≤
        (H'.card : ℝ) * thresh := by
      calc ∑ a ∈ H'.filter (fun a => ¬(thresh ≤ best_val a)), best_val a
          ≤ ∑ _a ∈ H'.filter (fun a => ¬(thresh ≤ best_val a)), thresh :=
            Finset.sum_le_sum fun a ha => le_of_not_ge (Finset.mem_filter.mp ha).2
        _ = ((H'.filter (fun a => ¬(thresh ≤ best_val a))).card : ℝ) * thresh := by
            simp [nsmul_eq_mul]
        _ ≤ (H'.card : ℝ) * thresh := by
            refine mul_le_mul_of_nonneg_right ?_ (by dsimp [thresh]; positivity)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hcomb : (η / 2) * exp (-E4) * (N : ℝ) * (H'.card : ℝ) ≤
        (H''.card : ℝ) * (N : ℝ) + (H'.card : ℝ) * thresh := by linarith
    have hsub : ((η / 4) * exp (-E4) * (H'.card : ℝ)) * (N : ℝ) ≤ (H''.card : ℝ) * (N : ℝ) := by
      dsimp [thresh] at hcomb; linarith
    exact le_of_mul_le_mul_right hsub hNpos
  have hex_best : ∀ a ∈ H'', ∃ k : Fin m, thresh ≤ corr_val a k := by
    intro a ha
    have hge : thresh ≤ best_val a := (Finset.mem_filter.mp ha).2
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (corr_val a)
    exact ⟨k, by rwa [← hk]⟩
  let fchoice : ℕ → Fin m := fun a =>
    if ha : a ∈ H'' then Classical.choose (hex_best a ha) else ⟨0, by omega⟩
  obtain ⟨k, hk_pig⟩ := fin_pigeonhole hm1 H'' fchoice
  let Ha : Finset ℕ := H''.filter (fun a => fchoice a = k)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  refine ⟨k, Ha, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_⟩
  · exact (div_le_div_of_nonneg_right hH''_card hmpos.le).trans hk_pig
  · intro a ha
    have haH'' : a ∈ H'' := (Finset.mem_filter.mp ha).1
    have hfk : fchoice a = k := (Finset.mem_filter.mp ha).2
    have hspec := Classical.choose_spec (hex_best a haH'')
    have hkeq : Classical.choose (hex_best a haH'') = k := by
      dsimp [fchoice] at hfk
      rwa [dif_pos haH''] at hfk
    rwa [hkeq] at hspec

private theorem step_ge2_case (h1 : H1) (h4 : H4) (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
    ∀ (N b : ℕ) (M η δ : ℝ) (h : ℕ → ℝ) (H : Finset ℕ),
    let Mat (t k : ℕ) := Matrix (Fin (t + 1) × Fin k) (Fin (t + 1) × Fin k) ℝ
    ∀ (Fc : Mat s b → ℂ) (ξ : Fin b → Fin b → ℤ),
    3 ≤ N → 1 ≤ b → 1 ≤ M → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → (∀ x, |h x| ≤ 1) →
    (∀ x ∉ Icc 1 N, h x = 0) → H ⊆ Icc 1 (N - 1) → δ * N ≤ H.card →
    let U (t k : ℕ) (A : Mat t k) := (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
      (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)
    let Fp (t k : ℕ) (L : ℝ) (f : Mat t k → ℂ) := (∀ X, U t k X → ‖f X‖ ≤ 1) ∧
      (∀ X γ, U t k X → U t k γ → (∀ u v, ∃ z : ℤ, γ u v = z) → f (X * γ) = f X) ∧
      (∀ X E', U t k X → U t k E' → ∀ d ≥ 0, (∀ u v, |(E' - 1) u v| ≤ d) →
        ‖f (E' * X) - f X‖ ≤ L * d)
    let CM (v : Fin b → Fin b → ℝ) : Mat s b :=
      fun a c => (if a = c then 1 else 0) + (if a.1.val = 0 ∧ c.1.val = s then v a.2 c.2 else 0)
    Fp s b M Fc → (∀ p q, |(ξ p q : ℝ)| ≤ M) → (∃ p q, ξ p q ≠ 0) →
    (∀ X, U s b X → ∀ v, Fc (CM v * X) =
      Complex.exp (((2 * Real.pi * ∑ p, ∑ q, (ξ p q : ℝ) * v p q : ℝ) : ℂ) * Complex.I) * Fc X) →
    (∀ a ∈ H, ∃ g : ℕ → Mat s b, (∀ n, U s b (g n)) ∧
      (∀ i j, i < j → ∀ p q, ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
        ∀ n, g n (i, p) (j, q) = Q.eval (n : ℝ)) ∧
      η * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g x)‖) →
    let E := C * ((b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1) ^ D
    exp E < N → let b1 := ⌊E⌋₊ + 1
    ∃ (G : ℕ → ℕ → Mat (s + 1) b1) (F1 : Mat (s + 1) b1 → ℂ) (Ha : Finset ℕ),
    (∀ x a, U (s + 1) b1 (G x a)) ∧ (∀ i j : Fin (s + 2), i < j → ∀ p q : Fin b1,
      ∃ Q : Fin (j.val - i.val + 1) → Fin (j.val - i.val + 1) → ℝ,
      (∀ u v, j.val - i.val < u.val + v.val ∨ s < u.val → Q u v = 0) ∧
      ∀ x a, G x a (i, p) (j, q) = ∑ u, ∑ v, Q u v * (x : ℝ) ^ u.val * (a : ℝ) ^ v.val) ∧
    Fp (s + 1) b1 (exp E) F1 ∧ Ha ⊆ H ∧ exp (-E) * N ≤ Ha.card ∧
    ∀ a ∈ Ha, exp (-E) * N ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * F1 (G x a)‖ := by
  obtain ⟨C4, hC4, D4, hspec4⟩ := h4 s hs
  let Cpoly : ℝ := 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ) + 1
  let D : ℕ := max D4 1
  let C : ℝ := max Cpoly (4 * C4 * (5 : ℝ) ^ D4 + 3)
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [Cpoly]; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, D, ?_⟩
  intro N b M η δ h H Mat Fc ξ hN hb hM hη0 hη1 hδ0 hδ1 hhbd hhsupp hHsub hHcard
    U Fp CM hFp hξbd hξne hFcent hcorr E hNbig b1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let K : ℝ := (b : ℝ) + log M + log (1 / η) + log (1 / δ) + 1
  have hlogM0 : 0 ≤ log M := Real.log_nonneg hM
  have hlogη0 : 0 ≤ log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1)
  have hlogδ0 : 0 ≤ log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hKD1 : 1 ≤ K ^ D := one_le_pow₀ hK1
  have hE_eq : E = C * K ^ D := rfl
  have hE_ge_C : C ≤ E := by
    rw [hE_eq]
    simpa using mul_le_mul_of_nonneg_left hKD1 hC_pos.le
  have hE_ge_poly : 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ) ≤ E := by
    have : Cpoly ≤ C := le_max_left _ _
    dsimp [Cpoly] at this
    linarith
  have hE1 : 1 ≤ E := by
    have : 1 ≤ Cpoly := by dsimp [Cpoly]; linarith [show (0 : ℝ) ≤ 8 * (2 * ((s + 2 : ℕ) : ℝ)) ^ (s + 3) * ((s + 4).factorial : ℝ) by positivity]
    have : Cpoly ≤ C := le_max_left _ _
    linarith
  let g : ℕ → ℕ → Mat s b := fun a =>
    if ha : a ∈ H then Classical.choose (hcorr a ha) else fun _ => 1
  have hg_prop : ∀ a ∈ H, ((∀ n, U s b (g a n)) ∧
      (∀ i j, i < j → ∀ p q, ∃ Q : Polynomial ℝ, Q.natDegree ≤ j.val - i.val ∧
        ∀ n, g a n (i, p) (j, q) = Q.eval (n : ℝ))) ∧
      η * (N : ℝ) ≤ ‖∑ x ∈ Icc 1 N, ((h x * h (x + a) : ℝ) : ℂ) * Fc (g a x)‖ := by
    intro a ha
    dsimp [g]
    rw [dif_pos ha]
    have hsp := Classical.choose_spec (hcorr a ha)
    exact ⟨⟨hsp.1, hsp.2.1⟩, hsp.2.2⟩
  let ε : ℝ := (η / 2) ^ 4
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  let K4 : ℝ := (b : ℝ) + log M + log (1 / ε) + log (1 / δ) + 1
  have hK4_le : K4 ≤ 5 * K := by
    have hdiv : 1 / ε = 16 * (1 / η) ^ 4 := by
      dsimp [ε]
      field_simp [ne_of_gt hη0]
      ring
    have hlogε : log (1 / ε) ≤ 4 + 4 * log (1 / η) := by
      rw [hdiv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      linarith [log_16_le_four]
    dsimp [K4, K]
    linarith
  have hK4_nn : 0 ≤ K4 := by
    have hlogε0 : 0 ≤ log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
    dsimp [K4]; linarith
  let E4 : ℝ := C4 * K4 ^ D4
  have hE4_nn : 0 ≤ E4 := mul_nonneg hC4.le (pow_nonneg hK4_nn D4)
  have hE4_le_part : E4 ≤ C4 * (5 : ℝ) ^ D4 * K ^ D := by
    have h1' : K4 ^ D4 ≤ (5 * K) ^ D4 := pow_le_pow_left₀ hK4_nn hK4_le D4
    have h2' : K ^ D4 ≤ K ^ D := pow_le_pow_right₀ hK1 (le_max_left _ _)
    calc E4 ≤ C4 * (5 * K) ^ D4 := mul_le_mul_of_nonneg_left h1' hC4.le
      _ = C4 * (5 : ℝ) ^ D4 * K ^ D4 := by rw [mul_pow]; ring
      _ ≤ C4 * (5 : ℝ) ^ D4 * K ^ D := mul_le_mul_of_nonneg_left h2' (by positivity)
  have h4E4_budget : 3 * E4 + log (1 / η) + 2 ≤ E := by
    have hC_ge : 4 * C4 * (5 : ℝ) ^ D4 + 3 ≤ C := le_max_right _ _
    have hlogη_K : log (1 / η) ≤ K := by dsimp [K]; linarith
    have hK_KD : K ≤ K ^ D := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ D := pow_le_pow_right₀ hK1 (le_max_right _ _)
    have hlogη_KD : log (1 / η) ≤ K ^ D := hlogη_K.trans hK_KD
    have hC4_nn : 0 ≤ C4 * (5 : ℝ) ^ D4 * K ^ D := by positivity
    calc 3 * E4 + log (1 / η) + 2
        ≤ 3 * (C4 * (5 : ℝ) ^ D4 * K ^ D) + K ^ D + 2 * K ^ D := by nlinarith
      _ ≤ (4 * C4 * (5 : ℝ) ^ D4 + 3) * K ^ D := by nlinarith
      _ ≤ C * K ^ D := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = E := rfl
  have hE4_le_E : E4 ≤ E := by linarith
  have hNbig4 : exp E4 < (N : ℝ) := (Real.exp_le_exp.mpr hE4_le_E).trans_lt hNbig
  have hb1_ge : ⌊E4⌋₊ + 1 ≤ b1 := by
    have hfl : ⌊E4⌋₊ ≤ ⌊E⌋₊ := Nat.floor_mono hE4_le_E
    dsimp [b1]; omega
  obtain ⟨H', m, G, F1, c, hH'sub, hH'card, hm_le, hGU, hGP, hFFp, hc_bd, hR4fold⟩ :=
    hspec4 N b M ε δ H Fc ξ g hN hb hM hε0 hε1 hδ0 hδ1 hHsub hHcard hFp hξbd hξne hFcent
      (fun a ha => (hg_prop a ha).1) hNbig4 b1 hb1_ge
  clear hFp hξbd hξne hFcent hspec4
  have hH'card_pos : (0 : ℝ) < (H'.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hNpos) hH'card
  obtain ⟨k, Ha, hHa_sub, hHa_card, hHa_corr⟩ :=
    extract_from_decomp h1 hN hη0 hH'card_pos hhbd hhsupp (hH'sub.trans hHsub)
      (fun k a x => (hFFp k).1 _ (hGU k x a)) hc_bd (fun a ha => (hg_prop a (hH'sub ha)).2) hR4fold
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    exact Fin.elim0 k
  have hpoly_le : 8 * (((s + 2) * b1 : ℝ) ^ (s + 3)) ≤ exp E := by
    have heq : (((s + 2) * b1 : ℝ)) = ((s + 2 : ℕ) : ℝ) * ((⌊E⌋₊ + 1 : ℕ) : ℝ) := by
      dsimp [b1]; push_cast; ring
    rw [heq]
    exact poly_le_exp_of_large hE1 hE_ge_poly
  have hmax_le : max (exp E4) (8 * (((s + 2) * b1 : ℝ) ^ (s + 3))) ≤ exp E :=
    max_le (Real.exp_le_exp.mpr hE4_le_E) hpoly_le
  have h4le : (4 : ℝ) ≤ exp 2 := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsq : (2 : ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    exact hsq
  have hcoef_le : exp (-E) ≤ (η / 4) * exp (-3 * E4) := by
    have h1' : 4 * (1 / η) * exp (3 * E4) ≤ exp E := by
      calc 4 * (1 / η) * exp (3 * E4)
          ≤ exp 2 * exp (log (1 / η)) * exp (3 * E4) := by
            rw [Real.exp_log (one_div_pos.mpr hη0)]
            have h1'' : 4 * (1 / η) ≤ exp 2 * (1 / η) :=
              mul_le_mul_of_nonneg_right h4le (by positivity)
            exact mul_le_mul_of_nonneg_right h1'' (Real.exp_pos _).le
        _ = exp (3 * E4 + log (1 / η) + 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ exp E := Real.exp_le_exp.mpr h4E4_budget
    have hmul := mul_le_mul_of_nonneg_left h1' (Real.exp_pos (-E)).le
    have hcancel : exp (-E) * exp E = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hcancel] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (show (0 : ℝ) ≤ (η / 4) * exp (-3 * E4) by positivity)
    have hcancel2 : 4 * (1 / η) * exp (3 * E4) * ((η / 4) * exp (-3 * E4)) = 1 := by
      have he : exp (3 * E4) * exp (-3 * E4) = 1 := by
        rw [← Real.exp_add, show 3 * E4 + -3 * E4 = 0 by ring, Real.exp_zero]
      calc 4 * (1 / η) * exp (3 * E4) * ((η / 4) * exp (-3 * E4))
          = (4 * (1 / η) * (η / 4)) * (exp (3 * E4) * exp (-3 * E4)) := by ring
        _ = 1 * 1 := by rw [he]; field_simp [ne_of_gt hη0]
        _ = 1 := one_mul 1
    calc exp (-E) = exp (-E) * (4 * (1 / η) * exp (3 * E4) * ((η / 4) * exp (-3 * E4))) := by
            rw [hcancel2, mul_one]
      _ = exp (-E) * (4 * (1 / η) * exp (3 * E4)) * ((η / 4) * exp (-3 * E4)) := by ring
      _ ≤ 1 * ((η / 4) * exp (-3 * E4)) := hmul2
      _ = (η / 4) * exp (-3 * E4) := one_mul _
  refine ⟨G k, F1 k, Ha, hGU k, hGP k, ?_, hHa_sub.trans hH'sub, ?_, ?_⟩
  · refine ⟨(hFFp k).1, (hFFp k).2.1, ?_⟩
    intro X E' hX hE' d hd hEbd
    exact ((hFFp k).2.2 X E' hX hE' d hd hEbd).trans (mul_le_mul_of_nonneg_right hmax_le hd)
  · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hdiv : exp (-E) * (N : ℝ) ≤ ((η / 4) * exp (-E4) * (H'.card : ℝ)) / (m : ℝ) := by
      rw [le_div_iff₀ hmpos]
      have h1' : (η / 4) * exp (-2 * E4) * (N : ℝ) ≤ (η / 4) * exp (-E4) * (H'.card : ℝ) := by
        calc (η / 4) * exp (-2 * E4) * (N : ℝ)
            = (η / 4) * exp (-E4) * (exp (-E4) * (N : ℝ)) := by
              have h2e : exp (-E4) * exp (-E4) = exp (-2 * E4) := by rw [← Real.exp_add]; ring_nf
              rw [← h2e]; ring
          _ ≤ (η / 4) * exp (-E4) * (H'.card : ℝ) :=
              mul_le_mul_of_nonneg_left hH'card (by positivity)
      calc exp (-E) * (N : ℝ) * (m : ℝ)
          ≤ ((η / 4) * exp (-3 * E4)) * (N : ℝ) * exp E4 := by
            have ha' : exp (-E) * (N : ℝ) ≤ ((η / 4) * exp (-3 * E4)) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hcoef_le hNpos.le
            exact mul_le_mul ha' hm_le hmpos.le (by positivity)
        _ = (η / 4) * exp (-2 * E4) * (N : ℝ) := by
            have : exp (-3 * E4) * exp E4 = exp (-2 * E4) := by rw [← Real.exp_add]; ring_nf
            calc ((η / 4) * exp (-3 * E4)) * (N : ℝ) * exp E4
                = (η / 4) * (exp (-3 * E4) * exp E4) * (N : ℝ) := by ring
              _ = (η / 4) * exp (-2 * E4) * (N : ℝ) := by rw [this]
        _ ≤ (η / 4) * exp (-E4) * (H'.card : ℝ) := h1'
    exact hdiv.trans hHa_card
  · intro a ha
    have hle1 : exp (-3 * E4) ≤ exp (-E4) := Real.exp_le_exp.mpr (by linarith)
    have hle2 : exp (-E) * (N : ℝ) ≤ (η / 4) * exp (-E4) * (N : ℝ) := by
      have h' : exp (-E) ≤ (η / 4) * exp (-E4) :=
        hcoef_le.trans (mul_le_mul_of_nonneg_left hle1 (by positivity))
      exact mul_le_mul_of_nonneg_right h' hNpos.le
    exact hle2.trans (hHa_corr a ha)

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 s hs
  by_cases hs1 : s = 1
  · subst hs1
    exact step1_case h1 h2 h3
  · exact step_ge2_case h1 h4 s (by omega)

end OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
