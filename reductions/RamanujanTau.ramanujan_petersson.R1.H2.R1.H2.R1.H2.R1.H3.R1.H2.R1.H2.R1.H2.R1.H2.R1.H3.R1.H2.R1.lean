import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Nat.Log

-- Credit: @bigdegenenergy

/-!
Birch / Eichler-Selberg Weierstrass character-sum reduction for the even prime-moment growth
bounds of `RamanujanTau.τ`.

For every prime `p >= 5`, let `t(a, b) = ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)`
and let `P10(u) = u^10 - 9 p u^8 + 28 p^2 u^6 - 35 p^3 u^4 + 15 p^4 u^2 - p^5` be the degree-10
scaled Chebyshev polynomial of the second kind. Splitting the full affine sum over `(a, b)` into
the singular discriminant locus `4 a^3 + 27 b^2 = 0` and the smooth locus `4 a^3 + 27 b^2 != 0`,
and separating the `u^2` and `u^0` terms from the higher-degree part `P10_hi`, reduces
`OMA...H3_R1.H2` to four independent hypotheses:

* `H1`: exact evaluation of the singular Weierstrass locus sum (`4 a^3 + 27 b^2 = 0`).
* `H2`: Birch second-moment identity `∑_{a, b} t(a, b)^2 = p^2 * (p - 1)`.
* `H3`: weight-12 Eichler-Selberg / Birch trace formula equating `(p - 1) * (τ p + 1)` to minus
  the smooth Weierstrass Chebyshev sum.
* `H4`: even prime-moment cancellation bound for the unrestricted higher-degree affine
  Weierstrass character sum over primes `5 <= p <= N`.

Inside `main`, `H1`, `H2`, and `H3` yield `-(p - 1) * τ p = B_hi(p) + R(p)` for every prime
`p >= 5`, and dyadic block summation over `[2^k, 2^(k+1))` divides out `(p - 1)^(4m - 2)` from
`H4` to recover the prime-moment bound for `RamanujanTau.τ`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- Exact evaluation of the degree-10 Chebyshev polynomial sum of Weierstrass quadratic character
sums over the singular discriminant locus `4 * a ^ 3 + 27 * b ^ 2 = 0` in `ZMod p` (`p >= 5`). -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let t : ZMod p → ZMod p → ℤ := fun a b =>
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)
    let P10 : ℤ → ℤ := fun u =>
      u ^ 10 - 9 * (p : ℤ) * u ^ 8 + 28 * (p : ℤ) ^ 2 * u ^ 6 -
      35 * (p : ℤ) ^ 3 * u ^ 4 + 15 * (p : ℤ) ^ 4 * u ^ 2 - (p : ℤ) ^ 5
    ∑ a : ZMod p, ∑ b : ZMod p,
        (if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then P10 (t a b) else 0) =
      -((p : ℤ) ^ 5) + ((p : ℤ) - 1) *
        (1 - 9 * (p : ℤ) + 28 * (p : ℤ) ^ 2 - 35 * (p : ℤ) ^ 3 +
          15 * (p : ℤ) ^ 4 - (p : ℤ) ^ 5)

/-- Birch second-moment identity for affine Weierstrass quadratic character sums over `ZMod p`
(`p >= 5`). -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∑ a : ZMod p, ∑ b : ZMod p,
        (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)) ^ 2 =
      (p : ℤ) ^ 2 * ((p : ℤ) - 1)

/-- Weight-12 Eichler-Selberg / Birch trace formula expressing `RamanujanTau.τ p` (`p >= 5`)
via the smooth affine Weierstrass Chebyshev character sum over `ZMod p`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    let t : ZMod p → ZMod p → ℤ := fun a b =>
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)
    let P10 : ℤ → ℤ := fun u =>
      u ^ 10 - 9 * (p : ℤ) * u ^ 8 + 28 * (p : ℤ) ^ 2 * u ^ 6 -
      35 * (p : ℤ) ^ 3 * u ^ 4 + 15 * (p : ℤ) ^ 4 * u ^ 2 - (p : ℤ) ^ 5
    ((p : ℤ) - 1) * (RamanujanTau.τ p + 1) =
      -(∑ a : ZMod p, ∑ b : ZMod p,
        if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then 0 else P10 (t a b))

/-- Even prime-moment cancellation bound for the unrestricted higher-degree affine Weierstrass
Chebyshev character sum over primes `5 <= p <= N`. -/
def H4 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ A : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime,
        (if hp : Nat.Prime p then
          letI : Fact p.Prime := ⟨hp⟩
          let t : ZMod p → ZMod p → ℤ := fun a b =>
            ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)
          let P10_hi : ℤ → ℤ := fun u =>
            u ^ 10 - 9 * (p : ℤ) * u ^ 8 + 28 * (p : ℤ) ^ 2 * u ^ 6 -
            35 * (p : ℤ) ^ 3 * u ^ 4
          let R : ℤ :=
            14 * (p : ℤ) ^ 7 - 14 * (p : ℤ) ^ 6 - 15 * (p : ℤ) ^ 5 +
            50 * (p : ℤ) ^ 4 - 63 * (p : ℤ) ^ 3 + 37 * (p : ℤ) ^ 2 - 9 * (p : ℤ)
          (((∑ a : ZMod p, ∑ b : ZMod p, P10_hi (t a b)) + R : ℤ) : ℝ) ^ (4 * m - 2)
        else 0) ≤
        A * (N : ℝ) ^ (26 * (m : ℝ) - 12 + ε)

section

private lemma even_pow_nonneg (x : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ x ^ (4 * m - 2) := by
  have heq : 4 * m - 2 = 2 * (2 * m - 1) := by omega
  rw [heq, pow_mul]
  exact pow_nonneg (sq_nonneg x) _

private lemma neg_mul_even_pow (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ((-a) * b) ^ (4 * m - 2) = a ^ (4 * m - 2) * b ^ (4 * m - 2) := by
  have heq : 4 * m - 2 = 2 * (2 * m - 1) := by omega
  rw [mul_pow, heq, pow_mul, neg_sq, ← pow_mul]

private lemma affine_identity_of_hyp (h1 : H1) (h2 : H2) (h3 : H3)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    let t : ZMod p → ZMod p → ℤ := fun a b =>
      ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)
    let P10_hi : ℤ → ℤ := fun u =>
      u ^ 10 - 9 * (p : ℤ) * u ^ 8 + 28 * (p : ℤ) ^ 2 * u ^ 6 -
      35 * (p : ℤ) ^ 3 * u ^ 4
    let R : ℤ :=
      14 * (p : ℤ) ^ 7 - 14 * (p : ℤ) ^ 6 - 15 * (p : ℤ) ^ 5 +
      50 * (p : ℤ) ^ 4 - 63 * (p : ℤ) ^ 3 + 37 * (p : ℤ) ^ 2 - 9 * (p : ℤ)
    (∑ a : ZMod p, ∑ b : ZMod p, P10_hi (t a b)) + R =
      -((p : ℤ) - 1) * RamanujanTau.τ p := by
  intro t P10_hi R
  let P10 : ℤ → ℤ := fun u =>
    u ^ 10 - 9 * (p : ℤ) * u ^ 8 + 28 * (p : ℤ) ^ 2 * u ^ 6 -
    35 * (p : ℤ) ^ 3 * u ^ 4 + 15 * (p : ℤ) ^ 4 * u ^ 2 - (p : ℤ) ^ 5
  have hsing := h1 p hp5
  have hsec := h2 p hp5
  have hns := h3 p hp5
  have hsplit :
      (∑ a : ZMod p, ∑ b : ZMod p, P10 (t a b)) =
        (∑ a : ZMod p, ∑ b : ZMod p,
          if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then P10 (t a b) else 0) +
        (∑ a : ZMod p, ∑ b : ZMod p,
          if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then 0 else P10 (t a b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hdecomp :
      (∑ a : ZMod p, ∑ b : ZMod p, P10 (t a b)) =
        (∑ a : ZMod p, ∑ b : ZMod p, P10_hi (t a b)) +
        15 * (p : ℤ) ^ 4 * (∑ a : ZMod p, ∑ b : ZMod p, (t a b) ^ 2) -
        (p : ℤ) ^ 5 * ((p : ℤ) ^ 2) := by
    have hconst : ∑ _a : ZMod p, ∑ _b : ZMod p, (p : ℤ) ^ 5 = (p : ℤ) ^ 5 * ((p : ℤ) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    have hmul2 :
        ∑ a : ZMod p, ∑ b : ZMod p, 15 * (p : ℤ) ^ 4 * (t a b) ^ 2 =
          15 * (p : ℤ) ^ 4 * (∑ a : ZMod p, ∑ b : ZMod p, (t a b) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    have hpt :
        ∑ a : ZMod p, ∑ b : ZMod p, P10 (t a b) =
          (∑ a : ZMod p, ∑ b : ZMod p, P10_hi (t a b)) +
          (∑ a : ZMod p, ∑ b : ZMod p, 15 * (p : ℤ) ^ 4 * (t a b) ^ 2) -
          (∑ _a : ZMod p, ∑ _b : ZMod p, (p : ℤ) ^ 5) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp [P10, P10_hi]
    rw [hpt, hmul2, hconst]
  rw [hsing] at hsplit
  rw [hsec] at hdecomp
  have hns' :
      (∑ a : ZMod p, ∑ b : ZMod p,
        if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then 0 else P10 (t a b)) =
      -(((p : ℤ) - 1) * (RamanujanTau.τ p + 1)) := by
    linarith
  rw [hns'] at hsplit
  dsimp only [R]
  linarith

private lemma sum_pow_le_two_mul_top {r : ℝ} (hr : 2 ≤ r) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), r ^ k ≤ 2 * r ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hk : 0 ≤ r ^ k := pow_nonneg (by linarith) k
    nlinarith

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 m hm ε hε
  obtain ⟨A0, hA0⟩ := h4 m hm ε hε
  set A : ℝ := max A0 0
  have hA_nn : 0 ≤ A := le_max_right A0 0
  set d : ℕ := 4 * m - 2
  set E : ℝ := 22 * (m : ℝ) - 10 + ε
  have hE_gt1 : 1 < E := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [E]
    linarith
  have hEd_eq : E + (d : ℝ) = 26 * (m : ℝ) - 12 + ε := by
    have hdR : (d : ℝ) = 4 * (m : ℝ) - 2 := by
      dsimp [d]
      have h2 : 2 ≤ 4 * m := by omega
      rw [Nat.cast_sub h2]
      push_cast
      ring
    dsimp [E]
    linarith
  have hweighted : ∀ M : ℕ, 1 ≤ M →
      ∑ p ∈ (Finset.Icc 5 M).filter Nat.Prime,
        ((p : ℝ) - 1) ^ d * (RamanujanTau.τ p : ℝ) ^ d ≤
      A * (M : ℝ) ^ (E + (d : ℝ)) := by
    intro M hM
    have hstep := hA0 M hM
    have hcongr :
        ∑ p ∈ (Finset.Icc 5 M).filter Nat.Prime,
          ((p : ℝ) - 1) ^ d * (RamanujanTau.τ p : ℝ) ^ d =
        ∑ p ∈ (Finset.Icc 5 M).filter Nat.Prime,
          (if hp : Nat.Prime p then
            letI : Fact p.Prime := ⟨hp⟩
            let t : ZMod p → ZMod p → ℤ := fun a b =>
              ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)
            let P10_hi : ℤ → ℤ := fun u =>
              u ^ 10 - 9 * (p : ℤ) * u ^ 8 + 28 * (p : ℤ) ^ 2 * u ^ 6 -
              35 * (p : ℤ) ^ 3 * u ^ 4
            let R : ℤ :=
              14 * (p : ℤ) ^ 7 - 14 * (p : ℤ) ^ 6 - 15 * (p : ℤ) ^ 5 +
              50 * (p : ℤ) ^ 4 - 63 * (p : ℤ) ^ 3 + 37 * (p : ℤ) ^ 2 - 9 * (p : ℤ)
            (((∑ a : ZMod p, ∑ b : ZMod p, P10_hi (t a b)) + R : ℤ) : ℝ) ^ (4 * m - 2)
          else 0) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_mem := Finset.mem_filter.mp hp
      have hp5 : 5 ≤ p := (Finset.mem_Icc.mp hp_mem.1).1
      have hp_pr : Nat.Prime p := hp_mem.2
      rw [dif_pos hp_pr]
      have : Fact p.Prime := ⟨hp_pr⟩
      have hid := affine_identity_of_hyp h1 h2 h3 p hp5
      dsimp only at hid ⊢
      rw [hid]
      push_cast
      exact (neg_mul_even_pow ((p : ℝ) - 1) (RamanujanTau.τ p : ℝ) hm).symm
    rw [hcongr, hEd_eq]
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_left A0 0)
      (Real.rpow_nonneg (Nat.cast_nonneg M) _))
  set C_small : ℝ := ∑ p ∈ (Finset.Icc 1 4).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d
  have hC_small_nn : 0 ≤ C_small :=
    Finset.sum_nonneg fun p _ => even_pow_nonneg (RamanujanTau.τ p : ℝ) hm
  refine ⟨C_small + A * (2 : ℝ) ^ (E + 2 * (d : ℝ) + 1), fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_le_NE : (1 : ℝ) ≤ (N : ℝ) ^ E := by
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (1 : ℝ) = (1 : ℝ) ^ E := (Real.one_rpow E).symm
      _ ≤ (N : ℝ) ^ E := Real.rpow_le_rpow zero_le_one h1N (by linarith)
  have hsplit_N :
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d ≤
        (∑ p ∈ (Finset.Icc 1 4).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d) +
        (∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d) := by
    have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆
        (Finset.Icc 1 4).filter Nat.Prime ∪ (Finset.Icc 5 N).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      by_cases h5 : p ≤ 4
      · left; exact ⟨⟨hp.1.1, h5⟩, hp.2⟩
      · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hdisj : Disjoint ((Finset.Icc 1 4).filter Nat.Prime) ((Finset.Icc 5 N).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d
        ≤ ∑ p ∈ (Finset.Icc 1 4).filter Nat.Prime ∪ (Finset.Icc 5 N).filter Nat.Prime,
            (RamanujanTau.τ p : ℝ) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => even_pow_nonneg _ hm
      _ = (∑ p ∈ (Finset.Icc 1 4).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d) +
          (∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d) :=
          Finset.sum_union hdisj
  have hpart1 :
      ∑ p ∈ (Finset.Icc 1 4).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d ≤
        C_small * (N : ℝ) ^ E := by
    calc ∑ p ∈ (Finset.Icc 1 4).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d
        = C_small * 1 := (mul_one C_small).symm
      _ ≤ C_small * (N : ℝ) ^ E := mul_le_mul_of_nonneg_left h1_le_NE hC_small_nn
  set K : ℕ := Nat.log 2 N
  let block : ℕ → Finset ℕ := fun k =>
    (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
  have hcover : (Finset.Icc 5 N).filter Nat.Prime ⊆ (Finset.Icc 2 K).biUnion block := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp5 : 5 ≤ p := hp.1.1
    have hpN : p ≤ N := hp.1.2
    have hp0 : p ≠ 0 := by omega
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 p, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      · exact Nat.log_mono_right hpN
    · dsimp [block]
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hlo : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp0
      have hhi : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      exact ⟨⟨hlo, by omega⟩, hp5, hp.2⟩
  have hblock_bound : ∀ k ∈ Finset.Icc 2 K,
      ∑ p ∈ block k, (RamanujanTau.τ p : ℝ) ^ d ≤
        A * (2 : ℝ) ^ (E + 2 * (d : ℝ)) * ((2 : ℝ) ^ E) ^ k := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have h2km1_pos : (0 : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) := by positivity
    have hdenom_pos : (0 : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) ^ d := pow_pos h2km1_pos d
    have hpt : ∀ p ∈ block k,
        (RamanujanTau.τ p : ℝ) ^ d ≤
          (((p : ℝ) - 1) ^ d * (RamanujanTau.τ p : ℝ) ^ d) / ((2 ^ (k - 1) : ℕ) : ℝ) ^ d := by
      intro p hp
      dsimp [block] at hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      have h2k_le : 2 ^ k ≤ p := hp.1.1
      have hpow_split : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1, pow_succ']
      have hge_nat : 2 ^ (k - 1) + 1 ≤ p := by
        have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      have hge : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (p : ℝ) - 1 := by
        have : ((2 ^ (k - 1) : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hge_nat
        linarith
      have hpow_le : ((2 ^ (k - 1) : ℕ) : ℝ) ^ d ≤ ((p : ℝ) - 1) ^ d :=
        pow_le_pow_left₀ h2km1_pos.le hge d
      rw [le_div_iff₀ hdenom_pos]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hpow_le (even_pow_nonneg _ hm)
    have hsub_block : block k ⊆ (Finset.Icc 5 (2 ^ (k + 1))).filter Nat.Prime := by
      intro p hp
      dsimp [block] at hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.2.1, by omega⟩, hp.2.2⟩
    have hsum_le :
        ∑ p ∈ block k, (RamanujanTau.τ p : ℝ) ^ d ≤
          (A * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (E + (d : ℝ))) / ((2 ^ (k - 1) : ℕ) : ℝ) ^ d := by
      calc ∑ p ∈ block k, (RamanujanTau.τ p : ℝ) ^ d
          ≤ ∑ p ∈ block k,
              (((p : ℝ) - 1) ^ d * (RamanujanTau.τ p : ℝ) ^ d) / ((2 ^ (k - 1) : ℕ) : ℝ) ^ d :=
            Finset.sum_le_sum hpt
        _ = (∑ p ∈ block k, ((p : ℝ) - 1) ^ d * (RamanujanTau.τ p : ℝ) ^ d) /
              ((2 ^ (k - 1) : ℕ) : ℝ) ^ d := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        _ ≤ (∑ p ∈ (Finset.Icc 5 (2 ^ (k + 1))).filter Nat.Prime,
              ((p : ℝ) - 1) ^ d * (RamanujanTau.τ p : ℝ) ^ d) /
              ((2 ^ (k - 1) : ℕ) : ℝ) ^ d := by
            refine div_le_div_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_block fun p hp _ => ?_) hdenom_pos.le
            have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
              have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
              linarith
            exact mul_nonneg (pow_nonneg hp1 d) (even_pow_nonneg _ hm)
        _ ≤ (A * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (E + (d : ℝ))) / ((2 ^ (k - 1) : ℕ) : ℝ) ^ d :=
            div_le_div_of_nonneg_right
              (hweighted (2 ^ (k + 1)) (Nat.one_le_pow _ _ (by norm_num))) hdenom_pos.le
    have hpow_ident :
        ((2 ^ (k + 1) : ℕ) : ℝ) ^ (E + (d : ℝ)) / ((2 ^ (k - 1) : ℕ) : ℝ) ^ d =
          (2 : ℝ) ^ (E + 2 * (d : ℝ)) * ((2 : ℝ) ^ E) ^ k := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hnum : ((2 ^ (k + 1) : ℕ) : ℝ) ^ (E + (d : ℝ)) =
          (2 : ℝ) ^ (((k : ℝ) + 1) * (E + (d : ℝ))) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
        congr 1
        push_cast
        ring
      have hden : ((2 ^ (k - 1) : ℕ) : ℝ) ^ d = (2 : ℝ) ^ (((k : ℝ) - 1) * (d : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast]
        congr 1
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)]
        push_cast
        ring
      have hrhs : (2 : ℝ) ^ (E + 2 * (d : ℝ)) * ((2 : ℝ) ^ E) ^ k =
          (2 : ℝ) ^ (E + 2 * (d : ℝ) + (k : ℝ) * E) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ E) k, ← Real.rpow_mul h2pos.le,
          ← Real.rpow_add h2pos]
        congr 1
        ring
      rw [hnum, hden, ← Real.rpow_sub h2pos, hrhs]
      congr 1
      ring
    calc ∑ p ∈ block k, (RamanujanTau.τ p : ℝ) ^ d
        ≤ (A * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (E + (d : ℝ))) / ((2 ^ (k - 1) : ℕ) : ℝ) ^ d := hsum_le
      _ = A * (((2 ^ (k + 1) : ℕ) : ℝ) ^ (E + (d : ℝ)) / ((2 ^ (k - 1) : ℕ) : ℝ) ^ d) :=
          mul_div_assoc _ _ _
      _ = A * (2 : ℝ) ^ (E + 2 * (d : ℝ)) * ((2 : ℝ) ^ E) ^ k := by
          rw [hpow_ident, mul_assoc]
  have hr_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ E := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_gt1.le
  have h2K_le_N : ((2 : ℝ) ^ E) ^ K ≤ (N : ℝ) ^ E := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hnat : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hreal : ((2 ^ K : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnat
    calc ((2 : ℝ) ^ E) ^ K
        = ((2 : ℝ) ^ K) ^ E := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ E) K, ← Real.rpow_mul h2pos.le,
            ← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_mul h2pos.le, mul_comm]
      _ = ((2 ^ K : ℕ) : ℝ) ^ E := by rw [Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (N : ℝ) ^ E := Real.rpow_le_rpow (by positivity) hreal (by linarith)
  have hpart2 :
      ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d ≤
        A * (2 : ℝ) ^ (E + 2 * (d : ℝ) + 1) * (N : ℝ) ^ E := by
    have hsub_rng : Finset.Icc 2 K ⊆ Finset.range (K + 1) := by
      intro k hk
      rw [Finset.mem_range]
      have := (Finset.mem_Icc.mp hk).2
      omega
    have hdisj_blocks : Set.PairwiseDisjoint (Finset.Icc 2 K : Set ℕ) block := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      dsimp [block] at hp1 hp2
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpos : 1 ≤ 2 ^ (k₁ + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
      · have hpow : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpos : 1 ≤ 2 ^ (k₂ + 1) := Nat.one_le_pow _ _ (by norm_num)
        omega
    have h2exp : (2 : ℝ) ^ (E + 2 * (d : ℝ)) * 2 = (2 : ℝ) ^ (E + 2 * (d : ℝ) + 1) := by
      conv_rhs => rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    calc ∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d
        ≤ ∑ p ∈ (Finset.Icc 2 K).biUnion block, (RamanujanTau.τ p : ℝ) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun p _ _ => even_pow_nonneg _ hm
      _ = ∑ k ∈ Finset.Icc 2 K, ∑ p ∈ block k, (RamanujanTau.τ p : ℝ) ^ d :=
          Finset.sum_biUnion hdisj_blocks
      _ ≤ ∑ k ∈ Finset.Icc 2 K, A * (2 : ℝ) ^ (E + 2 * (d : ℝ)) * ((2 : ℝ) ^ E) ^ k :=
          Finset.sum_le_sum hblock_bound
      _ = A * (2 : ℝ) ^ (E + 2 * (d : ℝ)) * ∑ k ∈ Finset.Icc 2 K, ((2 : ℝ) ^ E) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ A * (2 : ℝ) ^ (E + 2 * (d : ℝ)) * ∑ k ∈ Finset.range (K + 1), ((2 : ℝ) ^ E) ^ k :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun k _ _ => by positivity)
            (by positivity)
      _ ≤ A * (2 : ℝ) ^ (E + 2 * (d : ℝ)) * (2 * ((2 : ℝ) ^ E) ^ K) :=
          mul_le_mul_of_nonneg_left (sum_pow_le_two_mul_top hr_ge2 K) (by positivity)
      _ ≤ A * (2 : ℝ) ^ (E + 2 * (d : ℝ)) * (2 * (N : ℝ) ^ E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2K_le_N (by norm_num))
            (by positivity)
      _ = A * ((2 : ℝ) ^ (E + 2 * (d : ℝ)) * 2) * (N : ℝ) ^ E := by ring
      _ = A * (2 : ℝ) ^ (E + 2 * (d : ℝ) + 1) * (N : ℝ) ^ E := by rw [h2exp]
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d
      ≤ (∑ p ∈ (Finset.Icc 1 4).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d) +
        (∑ p ∈ (Finset.Icc 5 N).filter Nat.Prime, (RamanujanTau.τ p : ℝ) ^ d) := hsplit_N
    _ ≤ C_small * (N : ℝ) ^ E + A * (2 : ℝ) ^ (E + 2 * (d : ℝ) + 1) * (N : ℝ) ^ E :=
        add_le_add hpart1 hpart2
    _ = (C_small + A * (2 : ℝ) ^ (E + 2 * (d : ℝ) + 1)) * (N : ℝ) ^ E := by ring

end

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
