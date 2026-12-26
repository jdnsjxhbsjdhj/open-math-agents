import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Clebsch-Gordan factorization of the symmetric-power Rankin-Selberg L-series for Delta.

For every prime `p` and every `r >= 1`, the local Satake roots satisfy `alpha_p * beta_p = p ^ 11`
unconditionally. The Clebsch-Gordan decomposition `Sym^r x Sym^r = sum_{m=0}^r Sym^(2m) (x) det^(r-m)`
gives an exact local Euler-factor identity and global Dirichlet convolution factorization
`L(s, Sym^r Delta x Sym^r Delta) = zeta(s - 11 * r) * prod_{m=1}^r L(s - 11 * (r - m), Sym^(2m) Delta)`
in a right half-plane of absolute convergence (established unconditionally from Hecke's cusp form bound).
The `m = 0` factor `zeta(s - 11 * r)` is holomorphic on `Re(s) > 11 * r + 1` by Mathlib's
`differentiableAt_riemannZeta`, reducing `H3` to:
* `H1`: holomorphic continuation of `L(s, Sym^2 Delta)` to `Re(s) > 12`.
* `H2`: holomorphic continuation of `L(s, Sym^(2m) Delta)` to `Re(s) > 11 * m + 1` for all `m >= 2`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1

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

private noncomputable def symPowRSLocalSeries (r p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
    geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (r - i) *
      satakeAlpha p ^ j * satakeBeta p ^ (r - j))

private noncomputable def symPowEvenLocalSeries (m p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range (2 * m + 1),
    geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i))

private noncomputable def shiftedEvenLocalSeries (r m p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range (2 * m + 1),
    geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i) * ((p : ℂ) ^ 11) ^ (r - m))

private noncomputable def symPowEvenCoeff (m n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (symPowEvenLocalSeries m p).coeff (n.factorization p)

private noncomputable def localSeriesArith (F : ℕ → PowerSeries ℂ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, (F p).coeff (n.factorization p)
  map_zero' := by simp

/-- Holomorphic continuation of the symmetric-square L-series `L(s, Sym^2 Delta)`
to `Re(s) > 12`. -/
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
    ∃ σ₀ : ℝ, {s : ℂ | σ₀ < s.re}.EqOn F (LSeries a)

/-- Holomorphic continuation of the higher even symmetric-power L-series
`L(s, Sym^(2m) Delta)` (`m >= 2`) to `Re(s) > 11 * m + 1`. -/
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
  let a : ℕ → ℕ → ℂ := fun m n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range (2 * m + 1),
        PowerSeries.mk fun k => (α p ^ i * β p ^ (2 * m - i)) ^ k).coeff (n.factorization p)
  ∀ m : ℕ, 2 ≤ m →
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {s : ℂ | (11 * (m : ℝ) + 1 : ℝ) < s.re} ∧
      ∃ σ₀ : ℝ, {s : ℂ | σ₀ < s.re}.EqOn F (LSeries (a m))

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

private lemma shiftedEvenLocalSeries_coeff_zero (r m p : ℕ) :
    (shiftedEvenLocalSeries r m p).coeff 0 = 1 :=
  powerSeries_prod_coeff_zero _ _ fun _ _ => geomSeries_coeff_zero _

/- Section 1: Local Clebsch-Gordan identity via an explicit Finset bijection. -/

private lemma clebsch_gordan_local (r p : ℕ) :
    symPowRSLocalSeries r p =
      ∏ m ∈ Finset.range (r + 1), shiftedEvenLocalSeries r m p := by
  set α : ℂ := satakeAlpha p
  set β : ℂ := satakeBeta p
  have hαβ : α * β = (p : ℂ) ^ 11 := satake_mul p
  unfold symPowRSLocalSeries shiftedEvenLocalSeries
  rw [← Finset.prod_product']
  have hsigma :
      ∏ m ∈ Finset.range (r + 1), ∏ i ∈ Finset.range (2 * m + 1),
        geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i) * ((p : ℂ) ^ 11) ^ (r - m)) =
      ∏ ma ∈ (Finset.range (r + 1)).sigma (fun m => Finset.range (2 * m + 1)),
        geomSeries (satakeAlpha p ^ ma.2 * satakeBeta p ^ (2 * ma.1 - ma.2) * ((p : ℂ) ^ 11) ^ (r - ma.1)) :=
    (Finset.prod_sigma (Finset.range (r + 1)) (fun m => Finset.range (2 * m + 1))
      (fun ma => geomSeries (satakeAlpha p ^ ma.2 * satakeBeta p ^ (2 * ma.1 - ma.2) *
        ((p : ℂ) ^ 11) ^ (r - ma.1)))).symm
  rw [hsigma]
  refine Finset.prod_bij
    (fun ij _ => (⟨r - min ij.1 (r - ij.2), ij.1 + ij.2 - min ij.1 (r - ij.2)⟩ : Sigma fun _ : ℕ => ℕ))
    ?_ ?_ ?_ ?_
  · intro ij hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    dsimp only
    omega
  · intro ab hab cd hcd heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab hcd
    have hm : r - min ab.1 (r - ab.2) = r - min cd.1 (r - cd.2) := congrArg Sigma.fst heq
    have ha : ab.1 + ab.2 - min ab.1 (r - ab.2) = cd.1 + cd.2 - min cd.1 (r - cd.2) := by
      simpa using (heq_iff_eq.mp (Sigma.mk.inj_iff.mp heq).2)
    ext <;> omega
  · intro ma hma
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hma
    by_cases hle : ma.2 ≤ ma.1
    · refine ⟨(r - ma.1, ma.2), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      · exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))
    · refine ⟨(r + ma.2 - 2 * ma.1, ma.1), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      · exact Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))
  · intro ij hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    congr 1
    set d : ℕ := min ij.1 (r - ij.2)
    have hd1 : d ≤ ij.1 := min_le_left _ _
    have hd2 : d ≤ r - ij.2 := min_le_right _ _
    have hm_sub : r - (r - d) = d := by omega
    have hpow_a : ij.1 + ij.2 - d + d = ij.1 + ij.2 := by omega
    have hpow_b : 2 * (r - d) - (ij.1 + ij.2 - d) + d = (r - ij.1) + (r - ij.2) := by omega
    change α ^ ij.1 * β ^ (r - ij.1) * α ^ ij.2 * β ^ (r - ij.2) =
      α ^ (ij.1 + ij.2 - d) * β ^ (2 * (r - d) - (ij.1 + ij.2 - d)) * ((p : ℂ) ^ 11) ^ (r - (r - d))
    rw [hm_sub, ← hαβ, mul_pow]
    calc α ^ ij.1 * β ^ (r - ij.1) * α ^ ij.2 * β ^ (r - ij.2)
        = (α ^ ij.1 * α ^ ij.2) * (β ^ (r - ij.1) * β ^ (r - ij.2)) := by ring
      _ = α ^ (ij.1 + ij.2) * β ^ ((r - ij.1) + (r - ij.2)) := by rw [← pow_add, ← pow_add]
      _ = α ^ (ij.1 + ij.2 - d + d) * β ^ (2 * (r - d) - (ij.1 + ij.2 - d) + d) := by
            rw [hpow_a, hpow_b]
      _ = (α ^ (ij.1 + ij.2 - d) * α ^ d) * (β ^ (2 * (r - d) - (ij.1 + ij.2 - d)) * β ^ d) := by
            rw [pow_add, pow_add]
      _ = α ^ (ij.1 + ij.2 - d) * β ^ (2 * (r - d) - (ij.1 + ij.2 - d)) * (α ^ d * β ^ d) := by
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
    have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, h0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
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

private lemma localSeriesArith_finsetProd {ι : Type*} (s : Finset ι)
    (F : ι → ℕ → PowerSeries ℂ) (hF0 : ∀ i ∈ s, ∀ p, (F i p).coeff 0 = 1) :
    ∏ i ∈ s, localSeriesArith (F i) = localSeriesArith (fun p => ∏ i ∈ s, F i p) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [localSeriesArith]
    · simp only [Finset.prod_empty, localSeriesArith_apply_ne_zero _ hn]
      by_cases hn1 : n = 1
      · subst hn1; simp
      · have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
        obtain ⟨p, hp⟩ := hne
        have hk : n.factorization p ≠ 0 :=
          Nat.ne_of_gt (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn
            (Nat.dvd_of_mem_primeFactors hp))
        rw [ArithmeticFunction.one_apply_ne hn1]
        symm
        exact Finset.prod_eq_zero hp (by simp [PowerSeries.coeff_one, hk])
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih (fun i hi => hF0 i (Finset.mem_insert_of_mem hi)),
      localSeriesArith_mul _ _ (hF0 a (Finset.mem_insert_self a s))
        (fun p => powerSeries_prod_coeff_zero s (fun i => F i p)
          (fun i hi => hF0 i (Finset.mem_insert_of_mem hi) p))]
    congr 1
    funext p
    rw [Finset.prod_insert ha]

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

private lemma shiftedEvenArith_apply (r m n : ℕ) :
    localSeriesArith (shiftedEvenLocalSeries r m) n =
      ((n : ℂ) ^ (11 * (r - m))) * symPowEvenCoeff m n := by
  by_cases hn : n = 0
  · subst hn; simp [localSeriesArith, symPowEvenCoeff]
  · rw [localSeriesArith_apply_ne_zero _ hn]
    dsimp [symPowEvenCoeff]
    rw [if_neg hn]
    have hfac : ∀ p ∈ n.primeFactors,
        (shiftedEvenLocalSeries r m p).coeff (n.factorization p) =
          (((p : ℂ) ^ 11) ^ (r - m)) ^ (n.factorization p) *
            (symPowEvenLocalSeries m p).coeff (n.factorization p) := by
      intro p _
      exact prod_geomSeries_scale_coeff (Finset.range (2 * m + 1))
        (fun i => satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i))
        (((p : ℂ) ^ 11) ^ (r - m)) (n.factorization p)
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
    congr 1
    have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn
    calc ∏ p ∈ n.primeFactors, (((p : ℂ) ^ 11) ^ (r - m)) ^ (n.factorization p)
        = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℂ) ^ (11 * (r - m)) := by
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            congr 1
            ring
      _ = (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℂ)) ^ (11 * (r - m)) :=
            Finset.prod_pow _ _ _
      _ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℂ) ^ (11 * (r - m)) := by
            rw [Nat.cast_prod]
      _ = (n : ℂ) ^ (11 * (r - m)) := by rw [hprod]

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

private lemma symPowEvenCoeff_zero (n : ℕ) (hn : n ≠ 0) : symPowEvenCoeff 0 n = 1 := by
  dsimp [symPowEvenCoeff, symPowEvenLocalSeries, geomSeries]
  rw [if_neg hn]
  refine Finset.prod_eq_one fun p _ => ?_
  simp

private lemma LSeries_finsetProd_arith {ι : Type*} (s : Finset ι)
    (f : ι → ArithmeticFunction ℂ) (z : ℂ)
    (hsum : ∀ i ∈ s, LSeriesSummable (fun n => f i n) z) :
    LSeriesSummable (fun n => (∏ i ∈ s, f i) n) z ∧
      LSeries (fun n => (∏ i ∈ s, f i) n) z = ∏ i ∈ s, LSeries (fun n => f i n) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    constructor
    · refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
      have hn1 : n ≠ 1 := by simpa using hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp [LSeries.term_of_ne_zero hn0, ArithmeticFunction.one_apply_ne hn1]
    · unfold LSeries
      rw [tsum_eq_single 1]
      · simp
      · intro n hn1
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp [LSeries.term_of_ne_zero hn0, ArithmeticFunction.one_apply_ne hn1]
  | @insert a s ha ih =>
    have ha_sum : LSeriesSummable (fun n => f a n) z := hsum a (Finset.mem_insert_self a s)
    have hs_ih := ih (fun i hi => hsum i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hmul_sum : LSeriesSummable (fun n => (f a * ∏ i ∈ s, f i) n) z :=
      ArithmeticFunction.LSeriesSummable_mul ha_sum hs_ih.1
    have hmul_eq : LSeries (fun n => (f a * ∏ i ∈ s, f i) n) z =
        LSeries (fun n => f a n) z * LSeries (fun n => (∏ i ∈ s, f i) n) z :=
      ArithmeticFunction.LSeries_mul' ha_sum hs_ih.1
    exact ⟨hmul_sum, by rw [hmul_eq, hs_ih.2]⟩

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
          _ = B := by
              dsimp [B]
              rw [mul_pow, ← pow_mul, show 6 * (2 * m) = 12 * m by omega]
      have hgeom := prod_geomSeries_norm_le (Finset.range (2 * m + 1))
        (fun i => satakeAlpha p ^ i * satakeBeta p ^ (2 * m - i)) hB_nn hw (n.factorization p)
      rw [Finset.card_range] at hgeom
      have h2k : ((n.factorization p + 1 : ℕ) : ℝ) ^ D ≤ ((2 : ℝ) ^ D) ^ (n.factorization p) := by
        have hstep := nat_succ_le_two_pow hk_pos
        calc ((n.factorization p + 1 : ℕ) : ℝ) ^ D
            ≤ ((2 : ℝ) ^ (n.factorization p)) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hstep D
          _ = ((2 : ℝ) ^ D) ^ (n.factorization p) := by rw [← pow_mul, mul_comm, pow_mul]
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

/- Section 5: Main reduction theorem. -/

theorem main : H1 → H2 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 r hr
  have hfactor_holo : ∀ m : ℕ, m ≤ r →
      ∃ G : ℂ → ℂ,
        DifferentiableOn ℂ G {u : ℂ | (11 * (m : ℝ) + 1 : ℝ) < u.re} ∧
        ∃ σ : ℝ,
          {u : ℂ | σ < u.re}.EqOn G (LSeries (symPowEvenCoeff m)) ∧
          ∀ u : ℂ, σ < u.re → LSeriesSummable (symPowEvenCoeff m) u := by
    intro m _
    obtain ⟨σ_conv, hσ_conv⟩ := symPowEven_abscissa_exists m
    rcases m with _ | m'
    · refine ⟨riemannZeta, ?_, max 1 σ_conv, ?_, fun u hu =>
        hσ_conv u (lt_of_le_of_lt (le_max_right _ _) hu)⟩
      · intro u hu
        have hu1 : (1 : ℝ) < u.re := by simpa using hu
        have hne : u ≠ 1 := by
          intro heq
          subst heq
          simp at hu1
        exact (differentiableAt_riemannZeta hne).differentiableWithinAt
      · intro u hu
        have hu1 : (1 : ℝ) < u.re := lt_of_le_of_lt (le_max_left _ _) hu
        have heq_one : LSeries (symPowEvenCoeff 0) u = LSeries 1 u := by
          unfold LSeries
          congr 1
          funext n
          by_cases hn : n = 0
          · simp [hn]
          · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, symPowEvenCoeff_zero n hn]
            simp
        rw [heq_one, LSeries_one_eq_riemannZeta hu1]
    · rcases m' with _ | m''
      · obtain ⟨G, hG_diff, σ_eq, hσ_eq⟩ := h1
        have hset : {u : ℂ | (11 * ((1 : ℕ) : ℝ) + 1 : ℝ) < u.re} = {s : ℂ | (12 : ℝ) < s.re} := by
          ext u; simp; norm_num
        refine ⟨G, by rw [hset]; exact hG_diff, max σ_eq σ_conv,
          fun u hu => hσ_eq (lt_of_le_of_lt (le_max_left σ_eq σ_conv) hu),
          fun u hu => hσ_conv u (lt_of_le_of_lt (le_max_right σ_eq σ_conv) hu)⟩
      · obtain ⟨G, hG_diff, σ_eq, hσ_eq⟩ := h2 (m'' + 2) (by omega)
        refine ⟨G, hG_diff, max σ_eq σ_conv,
          fun u hu => hσ_eq (lt_of_le_of_lt (le_max_left σ_eq σ_conv) hu),
          fun u hu => hσ_conv u (lt_of_le_of_lt (le_max_right σ_eq σ_conv) hu)⟩
  let G : ℕ → ℂ → ℂ := fun m =>
    if hm : m ≤ r then (hfactor_holo m hm).choose else fun _ => 0
  let σ : ℕ → ℝ := fun m =>
    if hm : m ≤ r then (hfactor_holo m hm).choose_spec.2.choose else 0
  have hG_diff : ∀ m, m ≤ r →
      DifferentiableOn ℂ (G m) {u : ℂ | (11 * (m : ℝ) + 1 : ℝ) < u.re} := by
    intro m hm
    dsimp [G]
    rw [dif_pos hm]
    exact (hfactor_holo m hm).choose_spec.1
  have hσ_eq : ∀ m, m ≤ r →
      {u : ℂ | σ m < u.re}.EqOn (G m) (LSeries (symPowEvenCoeff m)) := by
    intro m hm
    dsimp [G, σ]
    rw [dif_pos hm, dif_pos hm]
    exact (hfactor_holo m hm).choose_spec.2.choose_spec.1
  have hσ_conv : ∀ m, m ≤ r →
      ∀ u : ℂ, σ m < u.re → LSeriesSummable (symPowEvenCoeff m) u := by
    intro m hm
    dsimp [σ]
    rw [dif_pos hm]
    exact (hfactor_holo m hm).choose_spec.2.choose_spec.2
  let F : ℂ → ℂ := fun s =>
    ∏ m ∈ Finset.range (r + 1), G m (s - ((11 * (r - m) : ℕ) : ℂ))
  refine ⟨F, ?_, ?_⟩
  · intro s hs
    have hs_re : (11 * (r : ℝ) + 1 : ℝ) < s.re := hs
    have hprod_diff : DifferentiableAt ℂ F s := by
      dsimp [F]
      refine DifferentiableAt.fun_finsetProd fun m hm => ?_
      have hm_le : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hopen : IsOpen {u : ℂ | (11 * (m : ℝ) + 1 : ℝ) < u.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hmem : s - ((11 * (r - m) : ℕ) : ℂ) ∈ {u : ℂ | (11 * (m : ℝ) + 1 : ℝ) < u.re} := by
        change (11 * (m : ℝ) + 1 : ℝ) < (s - ((11 * (r - m) : ℕ) : ℂ)).re
        rw [Complex.sub_re, Complex.natCast_re, Nat.cast_mul, Nat.cast_sub hm_le]
        push_cast
        linarith
      have hGm_at : DifferentiableAt ℂ (G m) (s - ((11 * (r - m) : ℕ) : ℂ)) :=
        (hG_diff m hm_le).differentiableAt (hopen.mem_nhds hmem)
      exact hGm_at.comp s (differentiableAt_id.sub (differentiableAt_const _))
    exact hprod_diff.differentiableWithinAt
  · let σ₀ : ℝ := (Finset.range (r + 1)).sup' ⟨0, by simp⟩ fun m => σ m + (11 * (r - m) : ℕ)
    refine ⟨σ₀, fun s hs => ?_⟩
    have hs_m : ∀ m ∈ Finset.range (r + 1),
        σ m < (s - ((11 * (r - m) : ℕ) : ℂ)).re := by
      intro m hm
      have hle : σ m + (11 * (r - m) : ℕ) ≤ σ₀ :=
        Finset.le_sup' (f := fun k => σ k + (11 * (r - k) : ℕ)) hm
      have hs_gt : σ₀ < s.re := hs
      rw [Complex.sub_re, Complex.natCast_re]
      linarith
    have harith_eq :
        localSeriesArith (symPowRSLocalSeries r) =
          ∏ m ∈ Finset.range (r + 1), localSeriesArith (shiftedEvenLocalSeries r m) := by
      rw [localSeriesArith_finsetProd (Finset.range (r + 1)) (shiftedEvenLocalSeries r)
        (fun m _ p => shiftedEvenLocalSeries_coeff_zero r m p)]
      congr 1
      funext p
      exact clebsch_gordan_local r p
    have hsum_each : ∀ m ∈ Finset.range (r + 1),
        LSeriesSummable (fun n => localSeriesArith (shiftedEvenLocalSeries r m) n) s := by
      intro m hm
      have hm_le : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hfun : (fun n : ℕ => localSeriesArith (shiftedEvenLocalSeries r m) n) =
          fun n : ℕ => ((n : ℂ) ^ (11 * (r - m))) * symPowEvenCoeff m n :=
        funext (shiftedEvenArith_apply r m)
      rw [hfun, LSeriesSummable_shift_iff]
      exact hσ_conv m hm_le _ (hs_m m hm)
    have hLprod := (LSeries_finsetProd_arith (Finset.range (r + 1))
      (fun m => localSeriesArith (shiftedEvenLocalSeries r m)) s hsum_each).2
    have hL_rs :
        LSeries (fun n => localSeriesArith (symPowRSLocalSeries r) n) s =
          ∏ m ∈ Finset.range (r + 1), LSeries (symPowEvenCoeff m) (s - ((11 * (r - m) : ℕ) : ℂ)) := by
      rw [harith_eq, hLprod]
      refine Finset.prod_congr rfl fun m _ => ?_
      have hfun : (fun n : ℕ => localSeriesArith (shiftedEvenLocalSeries r m) n) =
          fun n : ℕ => ((n : ℂ) ^ (11 * (r - m))) * symPowEvenCoeff m n :=
        funext (shiftedEvenArith_apply r m)
      rw [hfun, LSeries_shift_eq]
    dsimp [F]
    calc ∏ m ∈ Finset.range (r + 1), G m (s - ((11 * (r - m) : ℕ) : ℂ))
        = ∏ m ∈ Finset.range (r + 1), LSeries (symPowEvenCoeff m) (s - ((11 * (r - m) : ℕ) : ℂ)) :=
          Finset.prod_congr rfl fun m hm =>
            hσ_eq m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (hs_m m hm)
      _ = LSeries (fun n => localSeriesArith (symPowRSLocalSeries r) n) s := hL_rs.symm
      _ = _ := rfl

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1
