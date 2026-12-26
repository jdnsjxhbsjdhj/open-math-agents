import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Inductive Rankin-Selberg / Clebsch-Gordan reduction for the higher even symmetric-power
L-series `L(s, Sym^(2m) Delta)` (`m >= 2`).

At every prime `p` and every `m >= 1`, the local Satake roots satisfy `alpha_p * beta_p = p ^ 11`
unconditionally. The Clebsch-Gordan decomposition
`Sym^1 (x) Sym^(2m - 1) = Sym^(2m) (+) (Sym^(2m - 2) (x) det)`
gives the exact local Euler-factor identity and global Dirichlet convolution factorization
`L(s, Delta x Sym^(2m - 1) Delta) = L(s, Sym^(2m) Delta) * L(s - 11, Sym^(2m - 2) Delta)`
in a right half-plane of absolute convergence (established unconditionally from Hecke's cusp form
bound). By induction on `m >= 1`, this reduces holomorphic continuation of `L(s, Sym^(2m) Delta)`
to `Re(s) > 11 * m + 1` for all `m >= 2` to three hypotheses:
* `H1`: holomorphic and non-vanishing continuation of `L(s, Sym^2 Delta)` to `Re(s) > 12`.
* `H2`: holomorphic continuation of `L(s, Delta x Sym^(2m - 1) Delta)` to `Re(s) > 11 * m + 1`
  for all `m >= 2`.
* `H3`: non-vanishing of any holomorphic continuation of `L(s, Delta x Sym^(2m - 1) Delta)`
  on `Re(s) > 11 * m + 1` for all `m >= 2`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Complex Filter Asymptotics UpperHalfPlane ModularForm ArithmeticFunction
open scoped ModularForm MatrixGroups

private noncomputable def satakeAlpha (p : ℕ) : ℂ :=
  let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩

private noncomputable def satakeBeta (p : ℕ) : ℂ :=
  let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩

private noncomputable def geomSeries (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => z ^ k

private noncomputable def symPowEvenLocalSeries (m p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range (2 * m + 1),
    geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i))

private noncomputable def shifted1EvenLocalSeries (m p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range (2 * m + 1),
    geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i) * (p : ℂ) ^ 11)

private noncomputable def rs1OddLocalSeries (m p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
    geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (1 - i) *
      satakeAlpha p ^ j * satakeBeta p ^ (2 * m - 1 - j))

private noncomputable def symPowEvenCoeff (m n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (symPowEvenLocalSeries m p).coeff (n.factorization p)

private noncomputable def rs1OddCoeff (m n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (rs1OddLocalSeries m p).coeff (n.factorization p)

private noncomputable def localSeriesArith (F : ℕ → PowerSeries ℂ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, (F p).coeff (n.factorization p)
  map_zero' := by simp

/-- Holomorphic and non-vanishing continuation of `L(s, Sym^2 Delta)` to `Re(s) > 12`. -/
def H1 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let a : ℕ → ℂ := fun n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 3,
        PowerSeries.mk fun k => (α p ^ i * β p ^ (2 - i)) ^ k).coeff (n.factorization p)
  ∃ F : ℂ → ℂ,
    DifferentiableOn ℂ F {s : ℂ | (12 : ℝ) < s.re} ∧
    (∀ s : ℂ, (12 : ℝ) < s.re → F s ≠ 0) ∧
    ∃ σ₀ : ℝ, {s : ℂ | σ₀ < s.re}.EqOn F (LSeries a)

/-- Holomorphic continuation of the Rankin-Selberg L-series
`L(s, Delta x Sym^(2m - 1) Delta)` (`m >= 2`) to `Re(s) > 11 * m + 1`. -/
def H2 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  ∀ m : ℕ, 2 ≤ m →
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {s : ℂ | (11 * (m : ℝ) + 1 : ℝ) < s.re} ∧
      ∃ σ₀ : ℝ, {s : ℂ | σ₀ < s.re}.EqOn G (LSeries (b m))

/-- Non-vanishing of any holomorphic continuation of `L(s, Delta x Sym^(2m - 1) Delta)`
(`m >= 2`) on `Re(s) > 11 * m + 1`. -/
def H3 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range 2, ∏ j ∈ Finset.range (2 * m),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (1 - i) * α p ^ j * β p ^ (2 * m - 1 - j)) ^ k).coeff
        (n.factorization p)
  ∀ m : ℕ, 2 ≤ m →
    ∀ G : ℂ → ℂ,
      DifferentiableOn ℂ G {s : ℂ | (11 * (m : ℝ) + 1 : ℝ) < s.re} →
      (∃ σ₀ : ℝ, {s : ℂ | σ₀ < s.re}.EqOn G (LSeries (b m))) →
      ∀ s : ℂ, (11 * (m : ℝ) + 1 : ℝ) < s.re → G s ≠ 0

lemma satake_mul (p : ℕ) : satakeAlpha p * satakeBeta p = (p : ℂ) ^ 11 := by
  set t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  have hPC : ((P : ℝ) : ℂ) = (p : ℂ) ^ 11 := by
    dsimp [P]
    push_cast
    rfl
  by_cases h : 4 * P ≤ t ^ 2
  · dsimp [satakeAlpha, satakeBeta]
    rw [if_pos h, if_pos h, ← Complex.ofReal_mul, ← hPC]
    congr 1
    have hsq : Real.sqrt (t ^ 2 - 4 * P) ^ 2 = t ^ 2 - 4 * P := Real.sq_sqrt (by linarith)
    nlinarith
  · dsimp [satakeAlpha, satakeBeta]
    rw [if_neg h, if_neg h, ← hPC]
    have hlt : t ^ 2 < 4 * P := not_le.mp h
    have hsq : Real.sqrt (4 * P - t ^ 2) ^ 2 = 4 * P - t ^ 2 := Real.sq_sqrt (by linarith)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.ofReal_im]
      ring

private lemma geomSeries_coeff_zero (z : ℂ) : (geomSeries z).coeff 0 = 1 := by
  simp [geomSeries]

private lemma powerSeries_prod_coeff_zero {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf0 : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (∏ i ∈ s, f i).coeff 0 = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      hf0 a (Finset.mem_insert_self a s), ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)),
      one_mul]

private lemma symPowEvenLocalSeries_coeff_zero (m p : ℕ) :
    (symPowEvenLocalSeries m p).coeff 0 = 1 :=
  powerSeries_prod_coeff_zero _ _ fun _ _ => geomSeries_coeff_zero _

private lemma shifted1EvenLocalSeries_coeff_zero (m p : ℕ) :
    (shifted1EvenLocalSeries m p).coeff 0 = 1 :=
  powerSeries_prod_coeff_zero _ _ fun _ _ => geomSeries_coeff_zero _

/- Section 1: Local Clebsch-Gordan identity `Sym^1 x Sym^(2k+1) = Sym^(2k+2) + Sym^(2k) (x) det`. -/

private lemma clebsch_gordan_step (k p : ℕ) :
    rs1OddLocalSeries (k + 1) p =
      symPowEvenLocalSeries (k + 1) p * shifted1EvenLocalSeries k p := by
  set α : ℂ := satakeAlpha p
  set β : ℂ := satakeBeta p
  have hαβ : α * β = (p : ℂ) ^ 11 := satake_mul p
  unfold rs1OddLocalSeries symPowEvenLocalSeries shifted1EvenLocalSeries
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  have h0 :
      ∏ j ∈ Finset.range (2 * (k + 1)),
        geomSeries (α ^ 0 * β ^ (1 - 0) * α ^ j * β ^ (2 * (k + 1) - 1 - j)) =
      ∏ j ∈ Finset.range (2 * (k + 1)),
        geomSeries (α ^ j * β ^ (2 * (k + 1) - j)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_lt : j < 2 * (k + 1) := Finset.mem_range.mp hj
    have hexp : 2 * (k + 1) - j = (2 * (k + 1) - 1 - j) + 1 := by omega
    congr 1
    rw [hexp, pow_succ]
    ring
  have h1 :
      ∏ j ∈ Finset.range (2 * (k + 1)),
        geomSeries (α ^ 1 * β ^ (1 - 1) * α ^ j * β ^ (2 * (k + 1) - 1 - j)) =
      (∏ j ∈ Finset.range (2 * k + 1),
        geomSeries (α ^ j * β ^ (2 * k - j) * (p : ℂ) ^ 11)) *
      geomSeries (α ^ (2 * (k + 1)) * β ^ (2 * (k + 1) - 2 * (k + 1))) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hj_lt : j < 2 * k + 1 := Finset.mem_range.mp hj
      have hexp : 2 * k + 1 + 1 - 1 - j = (2 * k - j) + 1 := by omega
      congr 1
      rw [hexp, pow_succ, ← hαβ]
      ring
    · congr 1
      have hsub : 2 * k + 1 + 1 - 1 - (2 * k + 1) = 0 := by omega
      have hsub2 : 2 * k + 1 + 1 - (2 * k + 1 + 1) = 0 := Nat.sub_self _
      rw [hsub, hsub2, pow_succ]
      ring
  change (∏ j ∈ Finset.range (2 * (k + 1)),
      geomSeries (α ^ 0 * β ^ (1 - 0) * α ^ j * β ^ (2 * (k + 1) - 1 - j))) *
    (∏ j ∈ Finset.range (2 * (k + 1)),
      geomSeries (α ^ 1 * β ^ (1 - 1) * α ^ j * β ^ (2 * (k + 1) - 1 - j))) = _
  rw [h0, h1, Finset.prod_range_succ (n := 2 * (k + 1))]
  ring

/- Section 2: Multiplicative arithmetic functions from local Euler factors. -/

private lemma localSeriesArith_apply_ne_zero (F : ℕ → PowerSeries ℂ) {n : ℕ} (hn : n ≠ 0) :
    localSeriesArith F n = ∏ p ∈ n.primeFactors, (F p).coeff (n.factorization p) := by
  simp [localSeriesArith, hn]

private lemma localSeriesArith_apply_prime_pow (F : ℕ → PowerSeries ℂ)
    (hF0 : ∀ p, (F p).coeff 0 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    localSeriesArith F (p ^ k) = (F p).coeff k := by
  rw [localSeriesArith_apply_ne_zero F (pow_ne_zero k hp.ne_zero)]
  rcases k with _ | k
  · simp [hF0 p]
  · rw [Nat.primeFactors_pow p (Nat.succ_ne_zero k), hp.primeFactors, Finset.prod_singleton,
      Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]

private lemma localSeriesArith_isMultiplicative (F : ℕ → PowerSeries ℂ) :
    (localSeriesArith F).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [localSeriesArith], fun {m n} hm hn hcop => ?_⟩
  rw [localSeriesArith_apply_ne_zero F (mul_ne_zero hm hn),
    localSeriesArith_apply_ne_zero F hm, localSeriesArith_apply_ne_zero F hn,
    Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have h0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, h0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have h0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, h0, zero_add]

private lemma localSeriesArith_mul (A B : ℕ → PowerSeries ℂ)
    (hA0 : ∀ p, (A p).coeff 0 = 1) (hB0 : ∀ p, (B p).coeff 0 = 1) :
    localSeriesArith A * localSeriesArith B = localSeriesArith (fun p => A p * B p) := by
  have hmul : (localSeriesArith A * localSeriesArith B).IsMultiplicative :=
    (localSeriesArith_isMultiplicative A).mul (localSeriesArith_isMultiplicative B)
  have hrhs : (localSeriesArith (fun p => A p * B p)).IsMultiplicative :=
    localSeriesArith_isMultiplicative _
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmul _ hrhs]
  intro p k hp
  have hAB0 : ∀ q, (A q * B q).coeff 0 = 1 := fun q => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hA0 q, hB0 q, mul_one]
  rw [localSeriesArith_apply_prime_pow _ hAB0 hp k, ArithmeticFunction.mul_apply,
    PowerSeries.coeff_mul]
  symm
  refine Finset.sum_bij (fun ij _ => (p ^ ij.1, p ^ ij.2)) ?_ ?_ ?_ ?_
  · intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by rw [← pow_add, hij], pow_ne_zero k hp.ne_zero⟩
  · intro ab _ cd _ heq
    have h1 : ab.1 = cd.1 := Nat.pow_right_injective hp.two_le (congrArg Prod.fst heq)
    have h2 : ab.2 = cd.2 := Nat.pow_right_injective hp.two_le (congrArg Prod.snd heq)
    exact Prod.ext h1 h2
  · intro de hde
    rw [Nat.mem_divisorsAntidiagonal] at hde
    have hd_dvd : de.1 ∣ p ^ k := ⟨de.2, hde.1.symm⟩
    obtain ⟨i, hi_le, hde1⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd
    have he_eq : de.2 = p ^ (k - i) := by
      have hmul' : p ^ i * de.2 = p ^ i * p ^ (k - i) := by
        calc p ^ i * de.2 = de.1 * de.2 := by rw [hde1]
          _ = p ^ k := hde.1
          _ = p ^ (i + (k - i)) := by rw [Nat.add_sub_of_le hi_le]
          _ = p ^ i * p ^ (k - i) := pow_add p i (k - i)
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) hmul'
    refine ⟨(i, k - i), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · exact Prod.ext hde1.symm he_eq.symm
  · intro ij _
    rw [localSeriesArith_apply_prime_pow A hA0 hp ij.1,
      localSeriesArith_apply_prime_pow B hB0 hp ij.2]

/- Section 3: Scaling of Euler roots and shifting of L-series. -/

private lemma prod_geomSeries_scale_coeff {ι : Type*} (s : Finset ι) (w : ι → ℂ) (c : ℂ) (k : ℕ) :
    (∏ i ∈ s, geomSeries (w i * c)).coeff k = c ^ k * (∏ i ∈ s, geomSeries (w i)).coeff k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [ih ij.2]
    dsimp [geomSeries]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_pow, ← hij, pow_add]
    ring

private lemma shifted1EvenArith_apply (m n : ℕ) :
    localSeriesArith (shifted1EvenLocalSeries m) n =
      ((n : ℂ) ^ 11) * symPowEvenCoeff m n := by
  by_cases hn : n = 0
  · subst hn; simp [localSeriesArith, symPowEvenCoeff]
  · rw [localSeriesArith_apply_ne_zero _ hn]
    dsimp [symPowEvenCoeff]
    rw [if_neg hn]
    have hfac : ∀ p ∈ n.primeFactors,
        (shifted1EvenLocalSeries m p).coeff (n.factorization p) =
          ((p : ℂ) ^ 11) ^ (n.factorization p) *
            (symPowEvenLocalSeries m p).coeff (n.factorization p) := by
      intro p _
      exact prod_geomSeries_scale_coeff (Finset.range (2 * m + 1))
        (fun i => satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i))
        ((p : ℂ) ^ 11) (n.factorization p)
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    congr 1
    have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn
    calc ∏ p ∈ n.primeFactors, ((p : ℂ) ^ 11) ^ (n.factorization p)
        = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℂ) ^ 11 := by
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm]
      _ = (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℂ)) ^ 11 :=
            Finset.prod_pow _ _ _
      _ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℂ) ^ 11 := by
            rw [Nat.cast_prod]
      _ = (n : ℂ) ^ 11 := by rw [hprod]

private lemma LSeries_term_shift (k : ℕ) (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun m => (m : ℂ) ^ k * f m) s n = LSeries.term f (s - (k : ℂ)) n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpow : (n : ℂ) ^ s = (n : ℂ) ^ k * (n : ℂ) ^ (s - (k : ℂ)) := by
      rw [← Complex.cpow_natCast (n : ℂ) k, ← Complex.cpow_add _ _ hnC, add_sub_cancel]
    have hne : (n : ℂ) ^ k ≠ 0 := pow_ne_zero k hnC
    rw [hpow, mul_div_mul_left _ _ hne]

private lemma LSeriesSummable_shift_iff (k : ℕ) (f : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (fun m => (m : ℂ) ^ k * f m) s ↔ LSeriesSummable f (s - (k : ℂ)) := by
  change Summable (LSeries.term (fun m => (m : ℂ) ^ k * f m) s) ↔
    Summable (LSeries.term f (s - (k : ℂ)))
  have hfun : LSeries.term (fun m => (m : ℂ) ^ k * f m) s = LSeries.term f (s - (k : ℂ)) :=
    funext (LSeries_term_shift k f s)
  rw [hfun]

private lemma LSeries_shift_eq (k : ℕ) (f : ℕ → ℂ) (s : ℂ) :
    LSeries (fun m => (m : ℂ) ^ k * f m) s = LSeries f (s - (k : ℂ)) := by
  unfold LSeries
  have hfun : LSeries.term (fun m => (m : ℂ) ^ k * f m) s = LSeries.term f (s - (k : ℂ)) :=
    funext (LSeries_term_shift k f s)
  rw [hfun]

/- Section 4: Unconditional right half-plane convergence of `L(s, Sym^(2m) Delta)`. -/

private lemma hecke_bound_discriminant :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ≤ M * (n : ℝ) ^ 6 := by
  have hbig : (fun n : ℕ => (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (6 : ℝ) := by
    have h0 := CuspFormClass.qExpansion_isBigO CuspForm.discriminant
    rw [Subgroup.strictWidthInfty_SL2Z] at h0
    have h12 : ((12 : ℝ) / 2) = 6 := by norm_num
    simpa [CuspForm.coe_discriminant, h12] using h0
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  let finMax : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ fun n =>
    ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖
  refine ⟨max 1 (max C finMax), le_max_left _ _, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hn)
  by_cases hge : N ≤ n
  · have h1 := hN n hge
    have hrpow : ‖(n : ℝ) ^ (6 : ℝ)‖ = (n : ℝ) ^ 6 := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow] at h1
    have hC_le : C ≤ max 1 (max C finMax) := (le_max_left C finMax).trans (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  · have hlt : n < N + 1 := by omega
    have hle_fin : ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ≤ finMax :=
      Finset.le_sup' (f := fun k => ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff k‖)
        (Finset.mem_range.mpr hlt)
    have hf_le : finMax ≤ max 1 (max C finMax) := (le_max_right C finMax).trans (le_max_right _ _)
    have hM_nn : 0 ≤ max 1 (max C finMax) := le_trans zero_le_one (le_max_left _ _)
    calc ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖
        ≤ finMax := hle_fin
      _ ≤ max 1 (max C finMax) := hf_le
      _ = max 1 (max C finMax) * 1 := (mul_one _).symm
      _ ≤ max 1 (max C finMax) * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hpow_ge1 hM_nn

private lemma satake_norm_bound {M : ℝ} (hM : 1 ≤ M)
    (hhecke : ∀ n : ℕ, 1 ≤ n →
      ‖(UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n‖ ≤ M * (n : ℝ) ^ 6)
    {p : ℕ} (hp : 1 ≤ p) :
    ‖satakeAlpha p‖ ≤ M * (p : ℝ) ^ 6 ∧ ‖satakeBeta p‖ ≤ M * (p : ℝ) ^ 6 := by
  set t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hP_nn : 0 ≤ P := pow_nonneg (by linarith) 11
  have ht_le : |t| ≤ M * (p : ℝ) ^ 6 :=
    (Complex.abs_re_le_norm _).trans (hhecke p hp)
  have hP_le : P ≤ (M * (p : ℝ) ^ 6) ^ 2 := by
    have hp11 : (p : ℝ) ^ 11 ≤ (p : ℝ) ^ 12 := pow_le_pow_right₀ hp1 (by norm_num)
    have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
    have h12 : (p : ℝ) ^ 12 = ((p : ℝ) ^ 6) ^ 2 := by ring
    dsimp [P]
    rw [mul_pow]
    nlinarith [sq_nonneg ((p : ℝ) ^ 6)]
  by_cases h : 4 * P ≤ t ^ 2
  · have hsq_le : Real.sqrt (t ^ 2 - 4 * P) ≤ |t| := by
      have h1 : t ^ 2 - 4 * P ≤ t ^ 2 := by linarith
      calc Real.sqrt (t ^ 2 - 4 * P)
          ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt h1
        _ = |t| := Real.sqrt_sq_eq_abs t
    have hsq_nn : 0 ≤ Real.sqrt (t ^ 2 - 4 * P) := Real.sqrt_nonneg _
    constructor
    · dsimp [satakeAlpha]
      rw [if_pos h, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(t + Real.sqrt (t ^ 2 - 4 * P)) / 2| ≤ (|t| + Real.sqrt (t ^ 2 - 4 * P)) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_add_le t (Real.sqrt (t ^ 2 - 4 * P))
        rw [abs_of_nonneg hsq_nn] at this
        linarith
      linarith
    · dsimp [satakeBeta]
      rw [if_pos h, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |(t - Real.sqrt (t ^ 2 - 4 * P)) / 2| ≤ (|t| + Real.sqrt (t ^ 2 - 4 * P)) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_sub t (Real.sqrt (t ^ 2 - 4 * P))
        rw [abs_of_nonneg hsq_nn] at this
        linarith
      linarith
  · have hlt : t ^ 2 < 4 * P := not_le.mp h
    have hsq_eq : (Real.sqrt (4 * P - t ^ 2)) ^ 2 = 4 * P - t ^ 2 := Real.sq_sqrt (by linarith)
    have hM_pos : 0 ≤ M * (p : ℝ) ^ 6 := by positivity
    constructor
    · dsimp [satakeAlpha]
      rw [if_neg h]
      have hnorm_sq : ‖(⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 = P := by
        have h1 := Complex.sq_norm (⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)
        change ‖(⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 =
          (t / 2) * (t / 2) + (Real.sqrt (4 * P - t ^ 2) / 2) * (Real.sqrt (4 * P - t ^ 2) / 2) at h1
        nlinarith [hsq_eq]
      nlinarith [norm_nonneg (⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ), hnorm_sq, hP_le]
    · dsimp [satakeBeta]
      rw [if_neg h]
      have hnorm_sq : ‖(⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 = P := by
        have h1 := Complex.sq_norm (⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)
        change ‖(⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 =
          (t / 2) * (t / 2) + (-Real.sqrt (4 * P - t ^ 2) / 2) * (-Real.sqrt (4 * P - t ^ 2) / 2) at h1
        nlinarith [hsq_eq]
      nlinarith [norm_nonneg (⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ), hnorm_sq, hP_le]

private lemma prod_geomSeries_norm_le {ι : Type*} (s : Finset ι) (w : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ a ∈ s, ‖w a‖ ≤ B) (k : ℕ) :
    ‖(∏ a ∈ s, geomSeries (w a)).coeff k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ s.card * B ^ k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk, pow_nonneg hB]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, PowerSeries.coeff_mul]
    calc ‖∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            (geomSeries (w a)).coeff ab.1 * (∏ x ∈ s, geomSeries (w x)).coeff ab.2‖
        ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            ‖(geomSeries (w a)).coeff ab.1 * (∏ x ∈ s, geomSeries (w x)).coeff ab.2‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k, ((k + 1 : ℕ) : ℝ) ^ s.card * B ^ k := by
          refine Finset.sum_le_sum fun ab hab => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          rw [norm_mul]
          have h1 : ‖(geomSeries (w a)).coeff ab.1‖ ≤ B ^ ab.1 := by
            dsimp [geomSeries]
            rw [PowerSeries.coeff_mk, norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hw a (Finset.mem_insert_self a s)) ab.1
          have h2 : ‖(∏ x ∈ s, geomSeries (w x)).coeff ab.2‖ ≤
              ((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ ab.2 :=
            ih (fun x hx => hw x (Finset.mem_insert_of_mem hx)) ab.2
          have h3 : ((ab.2 + 1 : ℕ) : ℝ) ^ s.card ≤ ((k + 1 : ℕ) : ℝ) ^ s.card := by
            apply pow_le_pow_left₀ (Nat.cast_nonneg _)
            exact_mod_cast (by omega : ab.2 + 1 ≤ k + 1)
          have h4 : B ^ ab.1 * (((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ ab.2) =
              ((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ k := by
            rw [← hab, pow_add]; ring
          calc ‖(geomSeries (w a)).coeff ab.1‖ * ‖(∏ x ∈ s, geomSeries (w x)).coeff ab.2‖
              ≤ B ^ ab.1 * (((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ ab.2) :=
                mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hB _)
            _ = ((ab.2 + 1 : ℕ) : ℝ) ^ s.card * B ^ k := h4
            _ ≤ ((k + 1 : ℕ) : ℝ) ^ s.card * B ^ k :=
                mul_le_mul_of_nonneg_right h3 (pow_nonneg hB _)
      _ = ((k + 1 : ℕ) : ℝ) ^ (s.card + 1) * B ^ k := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ']
          ring

private lemma nat_succ_le_two_pow {k : ℕ} (hk : 1 ≤ k) : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m' =>
      have h1 := ih (Nat.succ_pos m')
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (m' + 1) := one_le_pow₀ (by norm_num)
      push_cast at h1 ⊢
      rw [pow_succ]
      linarith

private lemma real_le_two_pow_nat (x : ℝ) : ∃ E : ℕ, x ≤ (2 : ℝ) ^ E := by
  refine ⟨Nat.ceil (max x 1), ?_⟩
  have h1 : x ≤ (Nat.ceil (max x 1) : ℝ) := (le_max_left x 1).trans (Nat.le_ceil _)
  have h2 : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ m ih =>
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith
  exact h1.trans (h2 _)

private lemma symPowEven_abscissa_exists (m : ℕ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → LSeriesSummable (symPowEvenCoeff m) s := by
  obtain ⟨M, hM, hhecke⟩ := hecke_bound_discriminant
  set D : ℕ := 2 * m + 1
  set A : ℝ := (2 : ℝ) ^ D * M ^ (2 * m)
  obtain ⟨E, hE⟩ := real_le_two_pow_nat A
  set expNat : ℕ := E + 12 * m
  refine ⟨(expNat : ℝ) + 1, fun s hs => ?_⟩
  have hbound : ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 →
      ‖symPowEvenCoeff m n‖ ≤ C * (n : ℝ) ^ (expNat : ℝ) := by
    refine ⟨1, fun n hn => ?_⟩
    dsimp [symPowEvenCoeff]
    rw [if_neg hn, one_mul, Real.rpow_natCast, norm_prod]
    have hfactor : ∀ p ∈ n.primeFactors,
        ‖(symPowEvenLocalSeries m p).coeff (n.factorization p)‖ ≤
          ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hk_pos : 1 ≤ n.factorization p :=
        Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hp_prime hn
          (Nat.dvd_of_mem_primeFactors hp))
      have hsat := satake_norm_bound hM hhecke hp_prime.one_le
      set B : ℝ := M ^ (2 * m) * (p : ℝ) ^ (12 * m)
      have hB_nn : 0 ≤ B := by positivity
      have hw : ∀ i ∈ Finset.range (2 * m + 1),
          ‖satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i)‖ ≤ B := by
        intro i hi
        have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖satakeAlpha p‖ ^ i * ‖satakeBeta p‖ ^ (2 * m - i)
            ≤ (M * (p : ℝ) ^ 6) ^ i * (M * (p : ℝ) ^ 6) ^ (2 * m - i) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsat.1 _)
                (pow_le_pow_left₀ (norm_nonneg _) hsat.2 _) (by positivity) (by positivity)
          _ = (M * (p : ℝ) ^ 6) ^ (2 * m) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
          _ = B := by dsimp [B]; rw [mul_pow, ← pow_mul]; ring
      have hgeom := prod_geomSeries_norm_le (Finset.range (2 * m + 1))
        (fun i => satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i)) hB_nn hw (n.factorization p)
      rw [Finset.card_range] at hgeom
      have h2k : ((n.factorization p + 1 : ℕ) : ℝ) ^ D ≤ ((2 : ℝ) ^ D) ^ (n.factorization p) := by
        rw [← pow_mul, mul_comm D, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_succ_le_two_pow hk_pos) D
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hA_le : A ≤ (p : ℝ) ^ E := hE.trans (pow_le_pow_left₀ (by norm_num) hp2 E)
      have hprod_le : (2 : ℝ) ^ D * B ≤ (p : ℝ) ^ expNat := by
        have hAB : (2 : ℝ) ^ D * B = A * (p : ℝ) ^ (12 * m) := by dsimp [A, B]; ring
        rw [hAB, show expNat = E + 12 * m by rfl, pow_add]
        exact mul_le_mul_of_nonneg_right hA_le (by positivity)
      refine hgeom.trans ?_
      calc ((n.factorization p + 1 : ℕ) : ℝ) ^ D * B ^ (n.factorization p)
          ≤ ((2 : ℝ) ^ D) ^ (n.factorization p) * B ^ (n.factorization p) :=
            mul_le_mul_of_nonneg_right h2k (pow_nonneg hB_nn _)
        _ = ((2 : ℝ) ^ D * B) ^ (n.factorization p) := (mul_pow _ _ _).symm
        _ ≤ ((p : ℝ) ^ expNat) ^ (n.factorization p) :=
            pow_le_pow_left₀ (by positivity) hprod_le _
        _ = ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by
            rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfactor).trans_eq ?_
    calc ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat
        = (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ)) ^ expNat :=
          Finset.prod_pow _ _ _
      _ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by
          rw [Nat.cast_prod]
      _ = (n : ℝ) ^ expNat := by
          have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
            rw [← Nat.support_factorization]
            exact Nat.prod_factorization_pow_eq_self hn
          rw [hprod]
  have habsc : LSeries.abscissaOfAbsConv (symPowEvenCoeff m) ≤ ((expNat : ℝ) + 1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hbound
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

/- Section 5: Inductive construction of holomorphic, non-vanishing continuations. -/

theorem main : H1 → H2 → H3 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3
  have hind : ∀ k : ℕ,
      ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F {s : ℂ | (11 * ((k + 1 : ℕ) : ℝ) + 1 : ℝ) < s.re} ∧
        (∀ s : ℂ, (11 * ((k + 1 : ℕ) : ℝ) + 1 : ℝ) < s.re → F s ≠ 0) ∧
        ∃ σ₀ : ℝ, {s : ℂ | σ₀ < s.re}.EqOn F (LSeries (symPowEvenCoeff (k + 1))) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨F, hF_diff, hF_ne, σ₀, hσ₀⟩ := h1
      have hset : {s : ℂ | (11 * ((0 + 1 : ℕ) : ℝ) + 1 : ℝ) < s.re} = {s : ℂ | (12 : ℝ) < s.re} := by
        ext s; simp; norm_num
      refine ⟨F, by rw [hset]; exact hF_diff, fun s hs => hF_ne s (by
        have : (11 * ((0 + 1 : ℕ) : ℝ) + 1 : ℝ) = 12 := by norm_num
        linarith), σ₀, hσ₀⟩
    | succ k ih =>
      obtain ⟨Fprev, hFp_diff, hFp_ne, σ_prev, hσ_prev⟩ := ih
      have hm_ge : 2 ≤ k + 2 := by omega
      obtain ⟨G, hG_diff, σ_G, hσ_G⟩ := h2 (k + 2) hm_ge
      have hG_ne : ∀ s : ℂ, (11 * ((k + 2 : ℕ) : ℝ) + 1 : ℝ) < s.re → G s ≠ 0 :=
        h3 (k + 2) hm_ge G hG_diff ⟨σ_G, hσ_G⟩
      obtain ⟨σ_curr, hσ_curr⟩ := symPowEven_abscissa_exists (k + 2)
      obtain ⟨σ_pconv, hσ_pconv⟩ := symPowEven_abscissa_exists (k + 1)
      let F : ℂ → ℂ := fun s => G s / Fprev (s - (11 : ℂ))
      have hshift_re : ∀ s : ℂ,
          (11 * ((k + 2 : ℕ) : ℝ) + 1 : ℝ) < s.re →
          (11 * ((k + 1 : ℕ) : ℝ) + 1 : ℝ) < (s - (11 : ℂ)).re := by
        intro s hs
        rw [Complex.sub_re]
        have h11 : ((11 : ℂ)).re = 11 := by norm_num
        rw [h11]
        push_cast at hs ⊢
        linarith
      refine ⟨F, ?_, ?_, ?_⟩
      · intro s hs
        have hopen_G : IsOpen {u : ℂ | (11 * ((k + 2 : ℕ) : ℝ) + 1 : ℝ) < u.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hopen_P : IsOpen {u : ℂ | (11 * ((k + 1 : ℕ) : ℝ) + 1 : ℝ) < u.re} :=
          isOpen_lt continuous_const Complex.continuous_re
        have hG_at : DifferentiableAt ℂ G s := hG_diff.differentiableAt (hopen_G.mem_nhds hs)
        have hs_sh : (11 * ((k + 1 : ℕ) : ℝ) + 1 : ℝ) < (s - (11 : ℂ)).re := hshift_re s hs
        have hFp_at : DifferentiableAt ℂ Fprev (s - (11 : ℂ)) :=
          hFp_diff.differentiableAt (hopen_P.mem_nhds hs_sh)
        have hcomp : DifferentiableAt ℂ (fun u => Fprev (u - (11 : ℂ))) s :=
          hFp_at.comp s (differentiableAt_id.sub (differentiableAt_const _))
        exact (hG_at.div hcomp (hFp_ne _ hs_sh)).differentiableWithinAt
      · intro s hs
        dsimp [F]
        exact div_ne_zero (hG_ne s hs) (hFp_ne _ (hshift_re s hs))
      · let σ₀ : ℝ := max (11 * ((k + 2 : ℕ) : ℝ) + 1)
          (max σ_G (max (σ_prev + 11) (max σ_curr (σ_pconv + 11))))
        refine ⟨σ₀, fun s hs => ?_⟩
        have hs_dom : (11 * ((k + 2 : ℕ) : ℝ) + 1 : ℝ) < s.re :=
          lt_of_le_of_lt (le_max_left _ _) hs
        have hs_G : σ_G < s.re :=
          lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hs
        have hs_prev_add : σ_prev + 11 < s.re :=
          lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hs
        have hs_curr : σ_curr < s.re :=
          lt_of_le_of_lt ((((le_max_left _ _).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)) hs
        have hs_pconv_add : σ_pconv + 11 < s.re :=
          lt_of_le_of_lt ((((le_max_right _ _).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _)) hs
        have hs_prev : σ_prev < (s - (11 : ℂ)).re := by
          rw [Complex.sub_re]; norm_num; linarith
        have hs_pconv : σ_pconv < (s - (11 : ℂ)).re := by
          rw [Complex.sub_re]; norm_num; linarith
        have harith :
            localSeriesArith (rs1OddLocalSeries (k + 2)) =
              localSeriesArith (symPowEvenLocalSeries (k + 2)) *
                localSeriesArith (shifted1EvenLocalSeries (k + 1)) := by
          rw [localSeriesArith_mul _ _ (symPowEvenLocalSeries_coeff_zero (k + 2))
            (shifted1EvenLocalSeries_coeff_zero (k + 1))]
          congr 1
          funext p
          exact clebsch_gordan_step (k + 1) p
        have hsum1 : LSeriesSummable (fun n => localSeriesArith (symPowEvenLocalSeries (k + 2)) n) s :=
          hσ_curr s hs_curr
        have hfun2 : (fun n : ℕ => localSeriesArith (shifted1EvenLocalSeries (k + 1)) n) =
            fun n : ℕ => ((n : ℂ) ^ 11) * symPowEvenCoeff (k + 1) n :=
          funext (shifted1EvenArith_apply (k + 1))
        have hsum2 : LSeriesSummable (fun n => localSeriesArith (shifted1EvenLocalSeries (k + 1)) n) s := by
          rw [hfun2, LSeriesSummable_shift_iff]
          exact hσ_pconv (s - (11 : ℂ)) hs_pconv
        have hLmul : LSeries (rs1OddCoeff (k + 2)) s =
            LSeries (symPowEvenCoeff (k + 2)) s *
              LSeries (symPowEvenCoeff (k + 1)) (s - (11 : ℂ)) := by
          change LSeries (fun n => localSeriesArith (rs1OddLocalSeries (k + 2)) n) s = _
          rw [harith, ArithmeticFunction.LSeries_mul' hsum1 hsum2, hfun2, LSeries_shift_eq]
          rfl
        have hGs : G s = LSeries (rs1OddCoeff (k + 2)) s := hσ_G hs_G
        have hFps : Fprev (s - (11 : ℂ)) = LSeries (symPowEvenCoeff (k + 1)) (s - (11 : ℂ)) :=
          hσ_prev hs_prev
        have hne : Fprev (s - (11 : ℂ)) ≠ 0 := hFp_ne _ (hshift_re s hs_dom)
        dsimp [F]
        rw [div_eq_iff hne, hGs, hFps, hLmul]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨F, hF_diff, -, σ₀, hσ₀⟩ := hind k
  exact ⟨F, hF_diff, σ₀, hσ₀⟩

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
