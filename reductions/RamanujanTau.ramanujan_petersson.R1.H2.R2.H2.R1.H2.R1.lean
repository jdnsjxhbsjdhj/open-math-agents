import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1
import Mathlib.NumberTheory.Divisors

-- Credit: @bigdegenenergy

/-!
Deuring / Eichler-Selberg reduction of the smooth Weierstrass 10th Chebyshev sum formula
`OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1.H2`.

We reduce the smooth Weierstrass trace formula over finite fields `K` of cardinality
`q = p ^ (m + 1)` (`p >= 5`) to four standard hypotheses:
1. `H1`: Hasse bound `a(A, B)^2 <= 4 * q` for every smooth short Weierstrass curve over `K`.
2. `H2`: Deuring ordinary trace-count formula (`p` does not divide `t`) expressing the number of
   smooth Weierstrass pairs `(A, B)` of trace `t` in terms of the Hurwitz class number
   `H(4 * q - t^2)`.
3. `H3`: Deuring-Waterhouse supersingular trace-count formula (`p` divides `t`).
4. `H4`: Modularity of the weight-12 Eichler-Selberg Hurwitz-Chebyshev generating series as a
   level-1 cusp form in `CuspForm 𝒮ℒ 12`.

Inside `main`, we identify the cusp form from `H4` with `CuspForm.discriminant` via
`CuspForm.discriminantEquiv`, `ModularFormClass.levelOne_weight_zero_const`, and the explicit
computation of the first coefficient; cancel the prime-power divisor sums; use weighted
homogeneity of `U_10`; and assemble the trace partition from `H1`, `H2`, and `H3`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1

open UpperHalfPlane ModularForm MatrixGroups

section Helpers

private def weierstrassTrace (K : Type) [Field K] [Fintype K] [DecidableEq K] (A B : K) : ℤ :=
  (Fintype.card K : ℤ) -
    (((Finset.univ : Finset (K × K)).filter
      (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card : ℤ)

private def smoothTraceCard (K : Type) [Field K] [Fintype K] [DecidableEq K] (t : ℤ) : ℕ :=
  ((Finset.univ : Finset (K × K)).filter
    (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
      weierstrassTrace K AB.1 AB.2 = t)).card

private def chebU10 (a q : ℤ) : ℤ :=
  a ^ 10 - 9 * q * a ^ 8 + 28 * q ^ 2 * a ^ 6 - 35 * q ^ 3 * a ^ 4 +
    15 * q ^ 4 * a ^ 2 - q ^ 5

private noncomputable def hurwitzH (D : ℕ) : ℚ :=
  if D = 0 then -(1 : ℚ) / 12
  else
    ∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
      ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
        if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
          let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
          if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
            if (a : ℤ) = c ∧ b = 0 then (1 : ℚ) / 2
            else if (a : ℤ) = b ∧ b = c then (1 : ℚ) / 3
            else 1
          else 0
        else 0

private noncomputable def esCoeff (n : ℕ) : ℚ :=
  let s : ℤ := (Nat.sqrt (4 * n) : ℤ)
  (-(1 : ℚ) / 2 *
    (∑ t ∈ Finset.Icc (-s) s,
      hurwitzH (4 * (n : ℤ) - t ^ 2).toNat * (chebU10 t (n : ℤ) : ℚ)) -
    (1 : ℚ) / 2 * (∑ d ∈ Nat.divisors n, ((min d (n / d) : ℕ) : ℚ) ^ 11))

private lemma hurwitzH_zero : hurwitzH 0 = -(1 : ℚ) / 12 := by
  simp [hurwitzH]

private lemma hurwitzH_three : hurwitzH 3 = (1 : ℚ) / 3 := by
  unfold hurwitzH
  have hsq : Nat.sqrt (3 / 3) = 1 := by
    change Nat.sqrt (1 * 1) = 1
    exact Nat.sqrt_eq 1
  rw [if_neg (by decide), hsq]
  have hIcc1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hIcc2 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hIcc1, Finset.sum_singleton]
  simp only [Nat.cast_one]
  rw [hIcc2]
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
  norm_num

private lemma hurwitzH_four : hurwitzH 4 = (1 : ℚ) / 2 := by
  unfold hurwitzH
  have hsq : Nat.sqrt (4 / 3) = 1 := by
    change Nat.sqrt (1 * 1) = 1
    exact Nat.sqrt_eq 1
  rw [if_neg (by decide), hsq]
  have hIcc1 : Finset.Icc (1 : ℕ) 1 = {1} := by decide
  have hIcc2 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  rw [hIcc1, Finset.sum_singleton]
  simp only [Nat.cast_one]
  rw [hIcc2]
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
  norm_num

private lemma esCoeff_one : esCoeff 1 = 1 := by
  unfold esCoeff
  have hsq : Nat.sqrt (4 * 1) = 2 := by
    change Nat.sqrt (2 * 2) = 2
    exact Nat.sqrt_eq 2
  have hIcc : Finset.Icc (-2 : ℤ) 2 = {-2, -1, 0, 1, 2} := by decide
  have hdiv : Nat.divisors 1 = {1} := by decide
  simp only [hsq, hdiv, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  rw [hIcc]
  simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)),
    Finset.sum_singleton]
  have h3 : (3 : ℤ).toNat = 3 := rfl
  have h4 : (4 : ℤ).toNat = 4 := rfl
  norm_num [h3, h4, hurwitzH_zero, hurwitzH_three, hurwitzH_four, chebU10]

private lemma chebU10_scale (p a q : ℤ) :
    chebU10 (p * a) (p ^ 2 * q) = p ^ 10 * chebU10 a q := by
  unfold chebU10
  ring

private lemma mem_Icc_sqrt_iff (n : ℕ) (t : ℤ) :
    t ∈ Finset.Icc (-(Nat.sqrt (4 * n) : ℤ)) (Nat.sqrt (4 * n) : ℤ) ↔ t ^ 2 ≤ 4 * (n : ℤ) := by
  rw [Finset.mem_Icc]
  have h1 : -(Nat.sqrt (4 * n) : ℤ) ≤ t ∧ t ≤ (Nat.sqrt (4 * n) : ℤ) ↔
      t.natAbs ≤ Nat.sqrt (4 * n) := by
    omega
  rw [h1, Nat.le_sqrt]
  have hsq : (t.natAbs * t.natAbs : ℕ) ≤ 4 * n ↔ ((t.natAbs * t.natAbs : ℕ) : ℤ) ≤ (4 * n : ℕ) :=
    Int.ofNat_le.symm
  rw [hsq]
  have hcast : ((t.natAbs * t.natAbs : ℕ) : ℤ) = t ^ 2 := by
    push_cast
    rw [← sq, sq_abs]
  rw [hcast]
  push_cast
  rfl

private lemma cuspForm_twelve_eq_discriminant (F : CuspForm 𝒮ℒ 12)
    (h1 : (UpperHalfPlane.qExpansion 1 F).coeff 1 = 1) :
    F = CuspForm.discriminant := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const (CuspForm.discriminantEquiv F)
  have hF : F = c • CuspForm.discriminant := by
    ext z
    have hmul := ModularForm.discriminant_mul_discriminantEquiv_apply F z
    have hz : (CuspForm.discriminantEquiv F) z = c := congrFun hc z
    rw [hz] at hmul
    change F z = c * ModularForm.discriminant z
    rw [← hmul, mul_comm]
  have hq : UpperHalfPlane.qExpansion 1 F = c • UpperHalfPlane.qExpansion 1 CuspForm.discriminant := by
    rw [hF]
    exact ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant
  have hc1 : (UpperHalfPlane.qExpansion 1 F).coeff 1 = c := by
    rw [hq, map_smul, smul_eq_mul, CuspForm.coe_discriminant,
      ModularForm.discriminant_qExpansion_coeff_one, mul_one]
  have hc_eq : c = 1 := hc1.symm.trans h1
  rw [hF, hc_eq, one_smul]

private lemma min_div_sum_prime (p : ℕ) (hp : Nat.Prime p) :
    (∑ d ∈ Nat.divisors p, ((min d (p / d) : ℕ) : ℚ) ^ 11) = 2 := by
  rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
  have h1 : min 1 (p / 1) = 1 := by
    rw [Nat.div_one]
    exact min_eq_left hp.one_lt.le
  have h2 : min p (p / p) = 1 := by
    rw [Nat.div_self hp.pos]
    exact min_eq_right hp.one_lt.le
  rw [h1, h2]
  norm_num

private lemma min_div_sum_prime_pow_succ_succ (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    (∑ d ∈ Nat.divisors (p ^ (k + 2)), ((min d (p ^ (k + 2) / d) : ℕ) : ℚ) ^ 11) =
      2 + (p : ℚ) ^ 11 * (∑ d ∈ Nat.divisors (p ^ k), ((min d (p ^ k / d) : ℕ) : ℚ) ^ 11) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : min (p ^ 0) (p ^ (k + 2) / p ^ 0) = 1 := by
    simp only [pow_zero, Nat.div_one]
    exact min_eq_left (Nat.one_le_pow _ _ hp.pos)
  have hlast : min (p ^ (k + 2)) (p ^ (k + 2) / p ^ (k + 2)) = 1 := by
    rw [Nat.div_self (pow_pos hp.pos _)]
    exact min_eq_right (Nat.one_le_pow _ _ hp.pos)
  rw [h0, hlast]
  have hmid :
      (∑ x ∈ Finset.range (k + 1), ((min (p ^ (x + 1)) (p ^ (k + 2) / p ^ (x + 1)) : ℕ) : ℚ) ^ 11) =
        (p : ℚ) ^ 11 * ∑ x ∈ Finset.range (k + 1), ((min (p ^ x) (p ^ k / p ^ x) : ℕ) : ℚ) ^ 11 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    have hdiv1 : p ^ (k + 2) / p ^ (x + 1) = p * (p ^ k / p ^ x) := by
      rw [Nat.pow_div (by omega) hp.pos, Nat.pow_div hxk hp.pos]
      have hexp : k + 2 - (x + 1) = (k - x) + 1 := by omega
      rw [hexp, pow_succ']
    have hmin : min (p ^ (x + 1)) (p ^ (k + 2) / p ^ (x + 1)) = p * min (p ^ x) (p ^ k / p ^ x) := by
      rw [hdiv1, pow_succ', mul_min_of_nonneg _ _ (Nat.zero_le p)]
    rw [hmin]
    push_cast
    rw [mul_pow]
  rw [hmid]
  ring

private lemma esCoeff_prime_pow_diff (p : ℕ) (hp : Nat.Prime p) (m : ℕ) :
    esCoeff (p ^ (m + 1)) -
        (if m = 0 then 0 else (p : ℚ) ^ 11 * esCoeff (p ^ (m - 1))) + 1 =
      -(1 : ℚ) / 2 *
        ((∑ t ∈ Finset.Icc (-(Nat.sqrt (4 * p ^ (m + 1)) : ℤ)) (Nat.sqrt (4 * p ^ (m + 1)) : ℤ),
            hurwitzH (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat * (chebU10 t (p ^ (m + 1) : ℤ) : ℚ)) -
          if m = 0 then 0
          else (p : ℚ) ^ 11 *
            ∑ s ∈ Finset.Icc (-(Nat.sqrt (4 * p ^ (m - 1)) : ℤ)) (Nat.sqrt (4 * p ^ (m - 1)) : ℤ),
              hurwitzH (4 * (p ^ (m - 1) : ℤ) - s ^ 2).toNat * (chebU10 s (p ^ (m - 1) : ℤ) : ℚ)) := by
  cases m with
  | zero =>
    simp only [Nat.zero_add, pow_one, ite_true, sub_zero, esCoeff]
    rw [min_div_sum_prime p hp]
    ring
  | succ k =>
    have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    simp only [hne, ite_false, Nat.add_sub_cancel, esCoeff]
    rw [min_div_sum_prime_pow_succ_succ p hp k]
    push_cast
    ring

private lemma sum_dvd_shift (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    (∑ t ∈ (Finset.Icc (-(Nat.sqrt (4 * p ^ (k + 2)) : ℤ)) (Nat.sqrt (4 * p ^ (k + 2)) : ℤ)).filter
        (fun t : ℤ => (p : ℤ) ∣ t),
      (p : ℚ) * hurwitzH (4 * (p ^ k : ℤ) - (t / (p : ℤ)) ^ 2).toNat *
        (chebU10 t (p ^ (k + 2) : ℤ) : ℚ)) =
      (p : ℚ) ^ 11 *
        ∑ s ∈ Finset.Icc (-(Nat.sqrt (4 * p ^ k) : ℤ)) (Nat.sqrt (4 * p ^ k) : ℤ),
          hurwitzH (4 * (p ^ k : ℤ) - s ^ 2).toNat * (chebU10 s (p ^ k : ℤ) : ℚ) := by
  rw [Finset.mul_sum]
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℤ) ≠ 0 := hp_pos.ne'
  refine Finset.sum_nbij' (fun t : ℤ => t / (p : ℤ)) (fun s : ℤ => (p : ℤ) * s) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht
    rw [mem_Icc_sqrt_iff]
    have hsq : t ^ 2 ≤ 4 * (p ^ (k + 2) : ℤ) := by
      simpa using (mem_Icc_sqrt_iff (p ^ (k + 2)) t).mp ht.1
    obtain ⟨s, rfl⟩ := ht.2
    rw [Int.mul_ediv_cancel_left s hp_ne]
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos hp_pos 2
    have hmul : (p : ℤ) ^ 2 * s ^ 2 ≤ (p : ℤ) ^ 2 * (4 * (p ^ k : ℤ)) := by
      calc (p : ℤ) ^ 2 * s ^ 2 = ((p : ℤ) * s) ^ 2 := by ring
        _ ≤ 4 * (p ^ (k + 2) : ℤ) := hsq
        _ = (p : ℤ) ^ 2 * (4 * (p ^ k : ℤ)) := by ring
    have hle := le_of_mul_le_mul_left hmul hp2_pos
    simpa using hle
  · intro s hs
    rw [mem_Icc_sqrt_iff] at hs
    rw [Finset.mem_filter, mem_Icc_sqrt_iff]
    refine ⟨?_, dvd_mul_right (p : ℤ) s⟩
    have hp2_nonneg : (0 : ℤ) ≤ (p : ℤ) ^ 2 := pow_nonneg hp_pos.le 2
    have hle : ((p : ℤ) * s) ^ 2 ≤ 4 * (p ^ (k + 2) : ℤ) := by
      calc ((p : ℤ) * s) ^ 2 = (p : ℤ) ^ 2 * s ^ 2 := by ring
        _ ≤ (p : ℤ) ^ 2 * (4 * (p ^ k : ℤ)) := by
            have hs' : s ^ 2 ≤ 4 * (p ^ k : ℤ) := by simpa using hs
            exact mul_le_mul_of_nonneg_left hs' hp2_nonneg
        _ = 4 * (p ^ (k + 2) : ℤ) := by ring
    simpa using hle
  · intro t ht
    rw [Finset.mem_filter] at ht
    exact Int.mul_ediv_cancel' ht.2
  · intro s _
    exact Int.mul_ediv_cancel_left s hp_ne
  · intro t ht
    rw [Finset.mem_filter] at ht
    set s : ℤ := t / (p : ℤ)
    have hts : t = (p : ℤ) * s := (Int.mul_ediv_cancel' ht.2).symm
    have hpow : (p ^ (k + 2) : ℤ) = (p : ℤ) ^ 2 * (p ^ k : ℤ) := by ring
    have hcheb : chebU10 t (p ^ (k + 2) : ℤ) = (p : ℤ) ^ 10 * chebU10 s (p ^ k : ℤ) := by
      rw [hts, hpow, chebU10_scale]
    rw [hcheb]
    push_cast
    ring

end Helpers

/-- Hasse bound for smooth short Weierstrass cubics over finite fields of prime-power cardinality
with `p >= 5`. -/
def H1 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    ∀ A B : K, (4 : K) * A ^ 3 + (27 : K) * B ^ 2 ≠ 0 →
      ((p ^ (m + 1) : ℤ) -
        (((Finset.univ : Finset (K × K)).filter
          (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B)).card : ℤ)) ^ 2 ≤
        4 * (p ^ (m + 1) : ℤ)

/-- Deuring trace-count formula for ordinary smooth short Weierstrass cubics (`p` does not divide
the trace `t`). -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    let H : ℕ → ℚ := fun D =>
      if D = 0 then -(1 : ℚ) / 12
      else ∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
            let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
            if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
              if (a : ℤ) = c ∧ b = 0 then (1 : ℚ) / 2
              else if (a : ℤ) = b ∧ b = c then (1 : ℚ) / 3 else 1
            else 0
          else 0
    ∀ t : ℤ, t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) → ¬ ((p : ℤ) ∣ t) →
      ((((Finset.univ : Finset (K × K)).filter
        (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
          (p ^ (m + 1) : ℤ) -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ) = t)).card : ℚ)) =
        (((p ^ (m + 1) : ℚ) - 1) / 2) * H (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat

/-- Deuring-Waterhouse trace-count formula for supersingular smooth short Weierstrass cubics
(`p` divides the trace `t`). -/
def H3 : Prop :=
  ∀ p : ℕ, Prime p → 5 ≤ p → ∀ m : ℕ, ∀ (K : Type) [Field K] [Fintype K],
    Fintype.card K = p ^ (m + 1) →
    letI := Classical.decEq K
    let H : ℕ → ℚ := fun D =>
      if D = 0 then -(1 : ℚ) / 12
      else ∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
            let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
            if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
              if (a : ℤ) = c ∧ b = 0 then (1 : ℚ) / 2
              else if (a : ℤ) = b ∧ b = c then (1 : ℚ) / 3 else 1
            else 0
          else 0
    ∀ t : ℤ, t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) → (p : ℤ) ∣ t →
      ((((Finset.univ : Finset (K × K)).filter
        (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
          (p ^ (m + 1) : ℤ) -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ) = t)).card : ℚ)) =
        (((p ^ (m + 1) : ℚ) - 1) / 2) *
          (H (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat -
            if m = 0 then 0
            else (p : ℚ) * H (4 * (p ^ (m - 1) : ℤ) - (t / (p : ℤ)) ^ 2).toNat)

/-- Modularity of the weight-12 Eichler-Selberg Hurwitz-Chebyshev series as a level-1 cusp form. -/
def H4 : Prop :=
  let H : ℕ → ℚ := fun D =>
    if D = 0 then -(1 : ℚ) / 12
    else ∑ a ∈ Finset.Icc 1 (Nat.sqrt (D / 3)),
      ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
        if (4 * (a : ℤ)) ∣ ((D : ℤ) + b ^ 2) then
          let c : ℤ := ((D : ℤ) + b ^ 2) / (4 * (a : ℤ))
          if (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
            if (a : ℤ) = c ∧ b = 0 then (1 : ℚ) / 2
            else if (a : ℤ) = b ∧ b = c then (1 : ℚ) / 3 else 1
          else 0
        else 0
  ∃ F : CuspForm 𝒮ℒ 12, ∀ n : ℕ, 1 ≤ n →
    let s : ℤ := (Nat.sqrt (4 * n) : ℤ)
    (UpperHalfPlane.qExpansion 1 F).coeff n =
      ((-(1 : ℚ) / 2 *
        (∑ t ∈ Finset.Icc (-s) s,
          H (4 * (n : ℤ) - t ^ 2).toNat *
            ((t ^ 10 - 9 * (n : ℤ) * t ^ 8 + 28 * (n : ℤ) ^ 2 * t ^ 6 -
              35 * (n : ℤ) ^ 3 * t ^ 4 + 15 * (n : ℤ) ^ 4 * t ^ 2 - (n : ℤ) ^ 5 : ℤ) : ℚ)) -
        (1 : ℚ) / 2 * (∑ d ∈ Nat.divisors n, ((min d (n / d) : ℕ) : ℚ) ^ 11) : ℚ) : ℂ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1.H2 := by
  intro hHasse hOrd hSS hMod
  obtain ⟨F, hF_coeff⟩ := hMod
  have hF_es : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 F).coeff n = (esCoeff n : ℂ) := by
    intro n hn
    dsimp only [esCoeff, hurwitzH, chebU10]
    exact hF_coeff n hn
  have hF1 : (UpperHalfPlane.qExpansion 1 F).coeff 1 = 1 := by
    rw [hF_es 1 le_rfl, esCoeff_one]
    norm_num
  have hF_eq : F = CuspForm.discriminant := cuspForm_twelve_eq_discriminant F hF1
  have hDisc_coeff : ∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n = (esCoeff n : ℂ) := by
    intro n hn
    have h := hF_es n hn
    rw [hF_eq, CuspForm.coe_discriminant] at h
    exact h
  intro p hp hp5 m K _ _ hcard
  letI := Classical.decEq K
  have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
  set qN : ℕ := p ^ (m + 1)
  set q : ℤ := (qN : ℤ)
  set S : Finset (K × K) :=
    (Finset.univ : Finset (K × K)).filter (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0)
  set T : Finset ℤ := Finset.Icc (-(Nat.sqrt (4 * qN) : ℤ)) (Nat.sqrt (4 * qN) : ℤ)
  have htrace_eq : ∀ AB : K × K,
      (p ^ (m + 1) : ℤ) - (((Finset.univ : Finset (K × K)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ) =
      weierstrassTrace K AB.1 AB.2 := by
    intro AB
    simp only [weierstrassTrace, hcard]
    push_cast
    rfl
  have hcard_eq : ∀ t : ℤ,
      (((Finset.univ : Finset (K × K)).filter
        (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
          (p ^ (m + 1) : ℤ) -
            (((Finset.univ : Finset (K × K)).filter
              (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + AB.1 * xy.1 + AB.2)).card : ℤ) = t)).card) =
      smoothTraceCard K t := by
    intro t
    dsimp only [smoothTraceCard]
    congr 1
    ext AB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrace_eq AB]
  have hWsmooth_part :
      (∑ AB ∈ S, chebU10 (weierstrassTrace K AB.1 AB.2) q) =
        ∑ t ∈ T, (smoothTraceCard K t : ℤ) * chebU10 t q := by
    have hmaps : ∀ AB ∈ S, weierstrassTrace K AB.1 AB.2 ∈ T := by
      intro AB hAB
      rw [mem_Icc_sqrt_iff, ← htrace_eq AB]
      simpa [qN] using hHasse p hp hp5 m K hcard AB.1 AB.2 (Finset.mem_filter.mp hAB).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfilt : S.filter (fun AB => weierstrassTrace K AB.1 AB.2 = t) =
        (Finset.univ : Finset (K × K)).filter
          (fun AB => (4 : K) * AB.1 ^ 3 + (27 : K) * AB.2 ^ 2 ≠ 0 ∧
            weierstrassTrace K AB.1 AB.2 = t) := by
      ext AB
      simp [S, Finset.mem_filter]
    have hsum :
        (∑ AB ∈ S.filter (fun AB => weierstrassTrace K AB.1 AB.2 = t),
          chebU10 (weierstrassTrace K AB.1 AB.2) q) =
        ∑ _AB ∈ S.filter (fun AB => weierstrassTrace K AB.1 AB.2 = t), chebU10 t q := by
      refine Finset.sum_congr rfl fun AB hAB => ?_
      rw [(Finset.mem_filter.mp hAB).2]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hfilt]
    rfl
  have hWsmooth_Q :
      ((∑ AB ∈ S, chebU10 (weierstrassTrace K AB.1 AB.2) q : ℤ) : ℚ) =
        -(((p ^ (m + 1) : ℚ) - 1) *
          (esCoeff (p ^ (m + 1)) -
            (if m = 0 then 0 else (p : ℚ) ^ 11 * esCoeff (p ^ (m - 1))) + 1)) := by
    rw [hWsmooth_part]
    push_cast
    rw [← Finset.sum_filter_add_sum_filter_not T (fun t : ℤ => (p : ℤ) ∣ t)]
    have hSS_sum :
        (∑ t ∈ T.filter (fun t : ℤ => (p : ℤ) ∣ t),
          (smoothTraceCard K t : ℚ) * (chebU10 t q : ℚ)) =
        (((p ^ (m + 1) : ℚ) - 1) / 2) *
          ((∑ t ∈ T.filter (fun t : ℤ => (p : ℤ) ∣ t),
              hurwitzH (4 * q - t ^ 2).toNat * (chebU10 t q : ℚ)) -
            if m = 0 then 0
            else (p : ℚ) ^ 11 *
              ∑ s ∈ Finset.Icc (-(Nat.sqrt (4 * p ^ (m - 1)) : ℤ))
                  (Nat.sqrt (4 * p ^ (m - 1)) : ℤ),
                hurwitzH (4 * (p ^ (m - 1) : ℤ) - s ^ 2).toNat *
                  (chebU10 s (p ^ (m - 1) : ℤ) : ℚ)) := by
      have hterm :
          (∑ t ∈ T.filter (fun t : ℤ => (p : ℤ) ∣ t),
            (smoothTraceCard K t : ℚ) * (chebU10 t q : ℚ)) =
          ∑ t ∈ T.filter (fun t : ℤ => (p : ℤ) ∣ t),
            (((p ^ (m + 1) : ℚ) - 1) / 2) *
              (hurwitzH (4 * q - t ^ 2).toNat * (chebU10 t q : ℚ) -
                (if m = 0 then 0
                 else (p : ℚ) * hurwitzH (4 * (p ^ (m - 1) : ℤ) - (t / (p : ℤ)) ^ 2).toNat *
                   (chebU10 t q : ℚ))) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htT := (Finset.mem_filter.mp ht).1
        have htdvd := (Finset.mem_filter.mp ht).2
        have htsq : t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) := by
          simpa [qN] using (mem_Icc_sqrt_iff qN t).mp htT
        have hcard_t : (smoothTraceCard K t : ℚ) =
            (((p ^ (m + 1) : ℚ) - 1) / 2) *
              (hurwitzH (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat -
                if m = 0 then 0
                else (p : ℚ) * hurwitzH (4 * (p ^ (m - 1) : ℤ) - (t / (p : ℤ)) ^ 2).toNat) := by
          rw [← hcard_eq t]
          exact hSS p hp hp5 m K hcard t htsq htdvd
        rw [hcard_t]
        have hq_eq : q = (p ^ (m + 1) : ℤ) := by dsimp [q, qN]
        rw [hq_eq]
        split_ifs <;> ring
      rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      congr 1
      congr 1
      cases m with
      | zero => simp
      | succ k =>
        have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
        exact sum_dvd_shift p hp_nat k
    have hOrd_sum :
        (∑ t ∈ T.filter (fun t : ℤ => ¬ (p : ℤ) ∣ t),
          (smoothTraceCard K t : ℚ) * (chebU10 t q : ℚ)) =
        (((p ^ (m + 1) : ℚ) - 1) / 2) *
          (∑ t ∈ T.filter (fun t : ℤ => ¬ (p : ℤ) ∣ t),
            hurwitzH (4 * q - t ^ 2).toNat * (chebU10 t q : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htT := (Finset.mem_filter.mp ht).1
      have htndvd := (Finset.mem_filter.mp ht).2
      have htsq : t ^ 2 ≤ 4 * (p ^ (m + 1) : ℤ) := by
        simpa [qN] using (mem_Icc_sqrt_iff qN t).mp htT
      have hcard_t : (smoothTraceCard K t : ℚ) =
          (((p ^ (m + 1) : ℚ) - 1) / 2) * hurwitzH (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat := by
        rw [← hcard_eq t]
        exact hOrd p hp hp5 m K hcard t htsq htndvd
      rw [hcard_t]
      have hq_eq : q = (p ^ (m + 1) : ℤ) := by dsimp [q, qN]
      rw [hq_eq]
      ring
    rw [hSS_sum, hOrd_sum]
    have hrecombine :
        (∑ t ∈ T.filter (fun t : ℤ => (p : ℤ) ∣ t),
            hurwitzH (4 * q - t ^ 2).toNat * (chebU10 t q : ℚ)) +
          (∑ t ∈ T.filter (fun t : ℤ => ¬ (p : ℤ) ∣ t),
            hurwitzH (4 * q - t ^ 2).toNat * (chebU10 t q : ℚ)) =
        ∑ t ∈ T, hurwitzH (4 * q - t ^ 2).toNat * (chebU10 t q : ℚ) :=
      Finset.sum_filter_add_sum_filter_not T (fun t : ℤ => (p : ℤ) ∣ t) _
    rw [esCoeff_prime_pow_diff p hp_nat m]
    have hq_eq : q = (p ^ (m + 1) : ℤ) := by dsimp [q, qN]
    have hsum_eq :
        (∑ t ∈ T, hurwitzH (4 * q - t ^ 2).toNat * (chebU10 t q : ℚ)) =
          ∑ t ∈ Finset.Icc (-(Nat.sqrt (4 * p ^ (m + 1)) : ℤ)) (Nat.sqrt (4 * p ^ (m + 1)) : ℤ),
            hurwitzH (4 * (p ^ (m + 1) : ℤ) - t ^ 2).toNat *
              (chebU10 t (p ^ (m + 1) : ℤ) : ℚ) := by
      simp only [T, qN, hq_eq]
    rw [← hsum_eq, ← hrecombine]
    ring
  have hWsmooth_C :
      ((∑ AB ∈ S, chebU10 (weierstrassTrace K AB.1 AB.2) q : ℤ) : ℂ) =
        -(((p ^ (m + 1) : ℂ) - 1) *
          ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p ^ (m + 1)) -
            (if m = 0 then 0 else (p : ℂ) ^ 11 *
              (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff (p ^ (m - 1))) + 1)) := by
    have hcast := congrArg (fun x : ℚ => (x : ℂ)) hWsmooth_Q
    simp only [Rat.cast_intCast] at hcast
    rw [hcast]
    have hq1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow _ _ hp_nat.pos
    rw [hDisc_coeff (p ^ (m + 1)) hq1]
    cases m with
    | zero =>
      simp
    | succ k =>
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have hk1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp_nat.pos
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      rw [hDisc_coeff (p ^ k) hk1]
      push_cast
      rfl
  convert hWsmooth_C using 2
  refine Finset.sum_congr rfl fun AB _ => ?_
  dsimp only [chebU10]
  rw [← htrace_eq AB]
  simp only [q, qN]
  push_cast
  rfl

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2_H2_R1_H2_R1
