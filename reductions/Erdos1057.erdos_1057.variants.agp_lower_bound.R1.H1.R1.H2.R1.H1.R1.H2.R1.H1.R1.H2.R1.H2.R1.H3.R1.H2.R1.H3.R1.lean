import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The progression is reindexed by its quotient after subtracting one.
For fixed columns q and k, the remaining condition on a is an interval.
A given column product has at most three representations since q is prime
and q to the fourth power exceeds x.

The modulus is written as the conductor times a coprime cofactor. Filtering
the row and column sets by coprimality with the cofactor recovers the
primitive character. The cofactor weight is bounded by an eightfold harmonic
convolution. The Selberg weight estimate is from the earlier AGP reduction.

For the primitive mean, split the rows into dyadic ranges with lower endpoint M.
The column product is at most x divided by M on every contributing interval.
Split an interval into the difference of two prefixes. At each binary digit
a prefix difference is a union of rectangles with disjoint row and column
sets. Apply the bilinear multiplicative large sieve to each rectangle and use
Cauchy–Schwarz across the rectangles. The resulting mean-square bounds use
support lengths M and K with M * K at most x. In a conductor range starting
at R, the primitive weight is the large-sieve weight times the squared
divisor count divided by the conductor. The squared divisor count is
bounded by a constant times the conductor to the power 1/1000. The
resulting estimate is bounded by a constant times
R to the power 1/1000 times the sum of x/R, the square root of x times
the sum of the square roots of M and K, and R times the square root of x.
The lower cutoff supplies logarithmic saving. The upper cutoff supplies
power saving.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius
noncomputable section


private def cutoff (x : ℕ) : ℕ := ⌊(x : ℝ) ^ (499 / 1000 : ℝ)⌋₊
private def primesR (u : ℕ) : Finset ℕ :=
  let x := u ^ 13
  (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
private def pairProducts (R : Finset ℕ) : Finset ℕ :=
  ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
private def primesQ (u : ℕ) : Finset ℕ :=
  let x := u ^ 13
  (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
private def mass (A Q : Finset ℕ) : ℝ :=
  ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)
private def moduli (x : ℕ) : Finset ℕ :=
  (Finset.Ioc (Nat.log 2 x ^ 3) (cutoff x)).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)

private def characterError (x : ℕ) (A Q : Finset ℕ) (D : ℕ) : ℝ :=
  if hD : D = 0 then 0 else
    letI : NeZero D := ⟨hD⟩
    (1 / (Nat.totient D : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
        (fun χ => χ ≠ 1 ∧ Nat.log 2 x ^ 40 < χ.conductor),
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / (Nat.log 2 x) ^ 6),
          (if Nat.Coprime D (a * q) then
            ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
              (χ (-((n - 1 : ℕ) : ZMod D))).re
          else 0)

private def quotientBand (x a q : ℕ) : Finset ℕ :=
  Finset.Ioc ((x / 2 - 1) / (2 * (a * q))) ((x - 1) / (2 * (a * q)))

private def bilinearError (x : ℕ) (A Q : Finset ℕ) (D : ℕ) : ℝ :=
  if hD : D = 0 then 0 else
    letI : NeZero D := ⟨hD⟩
    (1 / (Nat.totient D : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
        (fun χ => χ ≠ 1 ∧ Nat.log 2 x ^ 40 < χ.conductor),
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / (Nat.log 2 x) ^ 6),
          ∑ k ∈ quotientBand x a q,
            (χ (-(2 : ZMod D)) * χ (a : ZMod D) * χ ((q * k : ℕ) : ZMod D)).re

private lemma progression_sum {x m : ℕ} (hx : 2 ≤ x) (hm : 0 < m) (f : ℕ → ℝ) :
    ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD m]), f (n - 1) =
      ∑ k ∈ Finset.Ioc ((x / 2 - 1) / m) ((x - 1) / m), f (m * k) := by
  symm
  refine Finset.sum_nbij (fun k => m * k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hk
    have hlo' := (Nat.div_lt_iff_lt_mul hm).mp hlo
    have hhi' := (Nat.le_div_iff_mul_le hm).mp hhi
    rw [mul_comm k m] at hlo' hhi'
    have hmod : 1 ≡ m * k + 1 [MOD m] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel]; exact dvd_mul_right _ _)
    change m * k + 1 ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD m])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hmod.symm⟩
  · intro k _ l _ he
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)
  · intro n hn
    obtain ⟨⟨hlo, hhi⟩, hmod⟩ := (Finset.mem_filter.mp hn).imp Finset.mem_Ioc.mp id
    have h1 : 1 ≤ n := by omega
    obtain ⟨k, he⟩ := (Nat.modEq_iff_dvd' h1).mp hmod.symm
    refine ⟨k, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, by change m * k + 1 = n; omega⟩
    · apply (Nat.div_lt_iff_lt_mul hm).mpr
      rw [Nat.mul_comm k m]
      omega
    · apply (Nat.le_div_iff_mul_le hm).mpr
      rw [Nat.mul_comm k m]
      omega
  · intro k _
    rw [Nat.add_sub_cancel]

private lemma characterError_eq_bilinear {x D : ℕ} (hx : 2 ≤ x) {A Q : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hQ : ∀ q ∈ Q, 0 < q) :
    characterError x A Q D = bilinearError x A Q D := by
  unfold characterError bilinearError
  split_ifs with hD
  · rfl
  congr 1
  refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun q hq => ?_
  have hm : 0 < 2 * (a * q) := Nat.mul_pos (by decide)
    (Nat.mul_pos (hA a ha) (hQ q (Finset.mem_filter.mp hq).1))
  have hfactor (k : ℕ) :
      χ (-((2 * (a * q) * k : ℕ) : ZMod D)) =
        χ (-(2 : ZMod D)) * χ (a : ZMod D) * χ ((q * k : ℕ) : ZMod D) := by
    push_cast
    simp only [← map_mul]
    congr 1
    ring
  by_cases hcop : Nat.Coprime D (a * q)
  · rw [if_pos hcop, progression_sum hx hm (fun n => (χ (-(n : ZMod D))).re)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfactor]
  · rw [if_neg hcop]
    apply Eq.symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← hfactor]
    have hnot : ¬ IsUnit (((a * q : ℕ) : ZMod D)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h => hcop h.symm
    have hzero := MulChar.map_nonunit χ hnot
    have he :
        -((2 * (a * q) * k : ℕ) : ZMod D) =
          (((a * q : ℕ) : ZMod D)) * (-(2 : ZMod D) * (k : ZMod D)) := by
      push_cast
      ring
    rw [he, map_mul, hzero, zero_mul, Complex.zero_re]
-- The columns record a prime q and a positive quotient k.
private def columns (x : ℕ) (Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Q ×ˢ Finset.Icc 1 x).filter (fun b => b.1 * b.2 ≤ x)

private def lowerCut (x : ℕ) (b : ℕ × ℕ) : ℕ :=
  (x / 2 - 1) / (2 * (b.1 * b.2))

private def upperCut (x : ℕ) (b : ℕ × ℕ) : ℕ :=
  min ((x - 1) / (2 * (b.1 * b.2))) ((x / (Nat.log 2 x) ^ 6) / b.1)

private lemma column_fibers {x : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ x < q ^ 4) (j : ℕ) :
    ((columns x Q).filter (fun b => b.1 * b.2 = j)).card ≤ 3 := by
  let F := (columns x Q).filter (fun b => b.1 * b.2 = j)
  let T := F.image Prod.fst
  have hF {b : ℕ × ℕ} (hb : b ∈ F) :
      b.1 ∈ Q ∧ 1 ≤ b.2 ∧ b.1 * b.2 = j ∧ j ≤ x := by
    obtain ⟨hc, hj⟩ := Finset.mem_filter.mp hb
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp hc
    obtain ⟨hq, hk⟩ := Finset.mem_product.mp hm
    exact ⟨hq, (Finset.mem_Icc.mp hk).1, hj, hj ▸ hle⟩
  have hcard : T.card = F.card := by
    refine Finset.card_image_of_injOn ?_
    intro b hb c hc he
    have hb' := hF hb
    have hc' := hF hc
    have bpos := (hQ _ hb'.1).1.pos
    refine Prod.ext he (Nat.eq_of_mul_eq_mul_left bpos ?_)
    rw [hb'.2.2.1, he, hc'.2.2.1]
  change F.card ≤ 3
  by_contra! h
  have hTcard : 4 ≤ T.card := by omega
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  let p := T.min' hT
  have hp : p ∈ T := Finset.min'_mem _ _
  have hmem {q : ℕ} (hq : q ∈ T) : q ∈ Q ∧ q ∣ j := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(hF hb).1, ⟨b.2, (hF hb).2.2.1.symm⟩⟩
  have hjpos : 0 < j := by
    obtain ⟨b, hb, _⟩ := Finset.mem_image.mp hp
    rw [← (hF hb).2.2.1]
    exact Nat.mul_pos (hQ _ (hF hb).1).1.pos (hF hb).2.1
  have hjx : j ≤ x := by
    obtain ⟨b, hb, _⟩ := Finset.mem_image.mp hp
    exact (hF hb).2.2.2
  have hprod : (∏ q ∈ T, q) ∣ j :=
    Finset.prod_primes_dvd _ (fun q hq => (hQ _ (hmem hq).1).1.prime) (fun q hq => (hmem hq).2)
  have hmin : p ^ T.card ≤ ∏ q ∈ T, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun q hq => Finset.min'_le T q hq
  have hp' := hQ _ (hmem hp).1
  exact (not_lt_of_ge hjx) <| hp'.2.trans_le <|
    (Nat.pow_le_pow_right hp'.1.pos hTcard).trans (hmin.trans (Nat.le_of_dvd hjpos hprod))

private lemma primitiveCharacter_mask {D : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) {s n : ℕ} (h : χ.conductor * s = D) :
    χ (n : ZMod D) =
      if Nat.Coprime n s then χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
  by_cases hs : Nat.Coprime n s
  · rw [if_pos hs]
    by_cases hr : Nat.Coprime n χ.conductor
    · have hD : Nat.Coprime n D := h ▸ hr.mul_right hs
      simpa using (χ.primitiveCharacter_apply_of_isCoprime
        (Nat.isCoprime_iff_coprime.mpr hD)).symm
    · have hnu : ¬ IsUnit (n : ZMod χ.conductor) := by
        letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        exact fun hu => hr ((ZMod.isUnit_iff_coprime _ _).mp hu)
      have hnuD : ¬ IsUnit (n : ZMod D) := by
        intro hu
        exact hr (((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right χ.conductor_dvd_level)
      rw [MulChar.map_nonunit _ hnuD, MulChar.map_nonunit _ hnu]
  · rw [if_neg hs]
    refine MulChar.map_nonunit χ ?_
    intro hu
    apply hs
    have hsdvd : s ∣ D := h ▸ dvd_mul_left s _
    exact ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right hsdvd
private def largeChars (x D : ℕ) : Finset (DirichletCharacter ℂ D) :=
  Finset.univ.filter (fun χ => χ ≠ 1 ∧ Nat.log 2 x ^ 40 < χ.conductor)

private def intervalError (x : ℕ) (A : Finset ℕ) (B : Finset (ℕ × ℕ))
    (lo hi : ℕ × ℕ → ℕ) (D : ℕ) : ℝ :=
  if hD : D = 0 then 0 else
    letI : NeZero D := ⟨hD⟩
    (1 / (Nat.totient D : ℝ)) *
      ∑ χ ∈ largeChars x D,
        ∑ b ∈ B, ∑ a ∈ A.filter (fun a => lo b < a ∧ a ≤ hi b),
          (χ (-(2 : ZMod D)) * χ (a : ZMod D) * χ ((b.1 * b.2 : ℕ) : ZMod D)).re

private lemma quotientBand_iff {x a q k : ℕ} (ha : 0 < a) (hq : 0 < q) :
    a * q ≤ x / (Nat.log 2 x) ^ 6 ∧ k ∈ quotientBand x a q ↔
      1 ≤ k ∧ k ≤ x ∧ q * k ≤ x ∧
        lowerCut x (q, k) < a ∧ a ≤ upperCut x (q, k) := by
  have hM : 0 < 2 * (a * q) := by positivity
  constructor
  · rintro ⟨haq, hk⟩
    obtain ⟨hl, hh⟩ := Finset.mem_Ioc.mp hk
    have hk0 : 0 < k := Nat.zero_lt_of_lt hl
    have hN : 0 < 2 * (q * k) := by positivity
    have hb := (Nat.le_div_iff_mul_le hM).mp hh
    have hlow := (Nat.div_lt_iff_lt_mul hM).mp hl
    have hb₁ : k * (2 * (a * q)) = a * (2 * (q * k)) := by ac_rfl
    rw [hb₁] at hb hlow
    have ha1 : 1 ≤ a := ha
    have hbound : q * k ≤ x := calc
      q * k ≤ 2 * (q * k) := by omega
      _ ≤ a * (2 * (q * k)) := by simpa using Nat.mul_le_mul_right (2 * (q * k)) ha1
      _ ≤ x - 1 := hb
      _ ≤ x := Nat.sub_le _ _
    have hkx : k ≤ x := by
      have hh : k ≤ q * k := by simpa using Nat.mul_le_mul_right k hq
      exact hh.trans hbound
    exact ⟨hk0, hkx, hbound, (Nat.div_lt_iff_lt_mul hN).mpr hlow,
      le_min ((Nat.le_div_iff_mul_le hN).mpr hb) ((Nat.le_div_iff_mul_le hq).mpr haq)⟩
  · rintro ⟨hk0, _, _, hlo, hhi⟩
    have hN : 0 < 2 * (q * k) := by positivity
    have hb₁ : k * (2 * (a * q)) = a * (2 * (q * k)) := by ac_rfl
    refine ⟨(Nat.le_div_iff_mul_le hq).mp (le_trans hhi (min_le_right _ _)), Finset.mem_Ioc.mpr ?_⟩
    refine ⟨(Nat.div_lt_iff_lt_mul hM).mpr ?_, (Nat.le_div_iff_mul_le hM).mpr ?_⟩
    · rw [hb₁]
      exact (Nat.div_lt_iff_lt_mul hN).mp hlo
    · rw [hb₁]
      exact (Nat.le_div_iff_mul_le hN).mp (le_trans hhi (min_le_left _ _))

private lemma bilinear_eq_interval {x D : ℕ} {A Q : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hQ : ∀ q ∈ Q, 0 < q) :
    bilinearError x A Q D = intervalError x A (columns x Q) (lowerCut x) (upperCut x) D := by
  unfold bilinearError intervalError
  split_ifs with hD
  · rfl
  congr 1
  refine Finset.sum_congr ?_ fun χ _ => ?_
  · ext χ
    simp [largeChars]
  -- Both sums now use the same character.
  let f := fun a (q k : ℕ) => (χ (-(2 : ZMod D)) * χ (a : ZMod D) *
    χ ((q * k : ℕ) : ZMod D)).re
  have he (a : ℕ) (ha : a ∈ A) :
      (∑ q ∈ Q.filter (fun q => a * q ≤ x / (Nat.log 2 x) ^ 6),
        ∑ k ∈ quotientBand x a q, f a q k) =
      ∑ b ∈ (columns x Q).filter (fun b => lowerCut x b < a ∧ a ≤ upperCut x b),
        f a b.1 b.2 := by
    rw [Finset.sum_sigma' _ _ (f a)]
    refine Finset.sum_nbij (fun b : Σ _q : ℕ, ℕ => (b.1, b.2)) ?_ ?_ ?_ ?_
    · intro b hb
      have ⟨⟨hq, haq⟩, hk⟩ := (Finset.mem_sigma.mp hb).imp Finset.mem_filter.mp id
      obtain ⟨h1, hx, hprod, hlo, hhi⟩ := (quotientBand_iff (hA a ha) (hQ _ hq)).mp ⟨haq, hk⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, Finset.mem_Icc.mpr ⟨h1, hx⟩⟩, hprod⟩,
          hlo, hhi⟩
    · rintro ⟨q, k⟩ _ ⟨r, l⟩ _ he
      cases he
      rfl
    · intro b hb
      obtain ⟨⟨⟨hq, hk⟩, hprod⟩, hlo, hhi⟩ :=
        (Finset.mem_filter.mp hb).imp
          (fun h => (Finset.mem_filter.mp h).imp Finset.mem_product.mp id) id
      have ⟨haq, hb'⟩ := (quotientBand_iff (hA a ha) (hQ _ hq)).mpr
        ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hprod, hlo, hhi⟩
      exact ⟨⟨b.1, b.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hq, haq⟩, hb'⟩, rfl⟩
    · intro b _
      rfl
  change (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / (Nat.log 2 x) ^ 6),
      ∑ k ∈ quotientBand x a q, f a q k) =
    ∑ b ∈ columns x Q, ∑ a ∈ A.filter (fun a => lowerCut x b < a ∧ a ≤ upperCut x b), f a b.1 b.2
  rw [Finset.sum_congr rfl he]
  simp_rw [Finset.sum_filter]
  exact Finset.sum_comm

private lemma column_product {x a : ℕ} {Q : Finset ℕ} {b : ℕ × ℕ}
    (hb : b ∈ columns x Q) (ha : a ≤ upperCut x b) :
    a * (b.1 * b.2) ≤ x := by
  have h := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).2
  by_cases hq : b.1 = 0
  · simp [hq]
  have hp : 0 < 2 * (b.1 * b.2) := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.pos_of_ne_zero hq) (Finset.mem_Icc.mp h).1)
  have hle := (Nat.le_div_iff_mul_le hp).mp (ha.trans (min_le_left _ _))
  calc
    a * (b.1 * b.2) ≤ a * (2 * (b.1 * b.2)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ ≤ x := hle.trans (Nat.sub_le _ _)
private def sieveWeight (d : ℕ) : ℝ := (d.divisors.card : ℝ)^2 / (Nat.totient d : ℝ)

private lemma sieveWeight_mul {r s : ℕ} (h : Nat.Coprime r s) :
    sieveWeight (r * s) = sieveWeight r * sieveWeight s := by
  simp only [sieveWeight, h.card_divisors_mul, Nat.totient_mul h, Nat.cast_mul]
  ring

private def unitA (s : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun a => Nat.Coprime a s)

private def unitB (s : ℕ) (B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B.filter (fun b => Nat.Coprime (b.1 * b.2) s)

private def intervalNorm {r : ℕ} (χ : DirichletCharacter ℂ r)
    (A : Finset ℕ) (B : Finset (ℕ × ℕ)) (lo hi : ℕ × ℕ → ℕ) : ℝ :=
  ‖∑ b ∈ B, ∑ a ∈ A.filter (fun a => lo b < a ∧ a ≤ hi b),
    χ (a : ZMod r) * χ ((b.1 * b.2 : ℕ) : ZMod r)‖

private lemma intervalNorm_primitive {D : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) {s : ℕ} (hs : χ.conductor * s = D)
    (A : Finset ℕ) (B : Finset (ℕ × ℕ)) (lo hi : ℕ × ℕ → ℕ) :
    intervalNorm χ A B lo hi = intervalNorm χ.primitiveCharacter (unitA s A) (unitB s B) lo hi := by
  unfold intervalNorm unitA unitB
  simp_rw [primitiveCharacter_mask χ hs, Finset.filter_filter, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : Nat.Coprime (b.1 * b.2) s
  · simp_rw [if_pos h]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hw : lo b < a ∧ a ≤ hi b
    · rw [if_pos hw]
      by_cases ha : Nat.Coprime a s
      · rw [if_pos ha, if_pos (And.intro ha hw)]
      · rw [if_neg ha, zero_mul, if_neg (fun h => ha h.1)]
    · rw [if_neg hw, if_neg (fun h => hw h.2)]
  · simp_rw [if_neg h, mul_zero, ite_self, Finset.sum_const_zero]

private def primitiveSum (x : ℕ) (A : Finset ℕ) (B : Finset (ℕ × ℕ))
    (lo hi : ℕ × ℕ → ℕ) : ℝ :=
  ∑ r ∈ Finset.Ioc (Nat.log 2 x ^ 40) (cutoff x),
    sieveWeight r * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ r => χ.IsPrimitive),
      intervalNorm χ A B lo hi

private lemma intervalError_bound (x D : ℕ) (hD : D ≠ 0) (A : Finset ℕ)
    (B : Finset (ℕ × ℕ)) (lo hi : ℕ × ℕ → ℕ) :
    (D.divisors.card : ℝ)^2 * |intervalError x A B lo hi D| ≤
      sieveWeight D * ∑ χ ∈ largeChars x D, intervalNorm χ A B lo hi := by
  unfold intervalError sieveWeight
  rw [dif_neg hD, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (Nat.totient D : ℝ))]
  rw [← mul_assoc, ← div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change |∑ χ ∈ largeChars x D, ∑ b ∈ B, ∑ a ∈ A.filter (fun a => lo b < a ∧ a ≤ hi b),
    (χ (-(2 : ZMod D)) * χ (a : ZMod D) * χ ((b.1 * b.2 : ℕ) : ZMod D)).re| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  let f : (ℕ × ℕ) → ℕ → ℂ := fun b a =>
    χ (a : ZMod D) * χ ((b.1 * b.2 : ℕ) : ZMod D)
  simp_rw [mul_assoc]
  change |∑ b ∈ B, ∑ a ∈ A.filter (fun a => lo b < a ∧ a ≤ hi b),
    (χ (-(2 : ZMod D)) * f b a).re| ≤ _
  simp only [← Complex.re_sum, ← Finset.mul_sum, intervalNorm]
  exact (Complex.abs_re_le_norm _).trans (by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))

private abbrev CharIndex := Σ d : ℕ, DirichletCharacter ℂ d
private abbrev PrimitiveIndex := Σ _s : ℕ, CharIndex

private def splitIndex (p : CharIndex) : PrimitiveIndex :=
  ⟨p.1 / p.2.conductor, ⟨p.2.conductor, p.2.primitiveCharacter⟩⟩

private lemma index_product (p : CharIndex) :
    (splitIndex p).2.1 * (splitIndex p).1 = p.1 :=
  Nat.mul_div_cancel' p.2.conductor_dvd_level

private lemma splitIndex_inj {p q : CharIndex} (hp : p.1 ≠ 0)
    (he : splitIndex p = splitIndex q) : p = q := by
  have hD : p.1 = q.1 := (index_product p).symm.trans (congrArg (fun t : PrimitiveIndex =>
    t.2.1 * t.1) he |>.trans (index_product q))
  obtain ⟨D, χ⟩ := p
  obtain ⟨E, ψ⟩ := q
  change D = E at hD
  subst E
  haveI : NeZero D := ⟨hp⟩
  congr 1
  apply MulChar.ext'
  intro a
  have hval : (a.val : ZMod D) = a := ZMod.natCast_zmod_val _
  rw [← hval]
  by_cases hcop : Nat.Coprime a.val D
  · have eqEval := congrArg (fun t : PrimitiveIndex => t.2.2 (a.val : ℤ)) he
    have hcopy := Nat.isCoprime_iff_coprime.mpr hcop
    have hχ := χ.primitiveCharacter_apply_of_isCoprime hcopy
    have hψ := ψ.primitiveCharacter_apply_of_isCoprime hcopy
    change χ.primitiveCharacter (a.val : ℤ) = ψ.primitiveCharacter (a.val : ℤ) at eqEval
    rw [hχ, hψ] at eqEval
    exact_mod_cast eqEval
  · have hnu : ¬ IsUnit (a.val : ZMod D) :=
      fun h => hcop ((ZMod.isUnit_iff_coprime _ _).mp h)
    rw [MulChar.map_nonunit χ hnu, MulChar.map_nonunit ψ hnu]

private lemma reduce_to_primitive (x : ℕ) (A : Finset ℕ) (B : Finset (ℕ × ℕ))
    (lo hi : ℕ × ℕ → ℕ) :
    (∑ D ∈ moduli x, (D.divisors.card : ℝ)^2 * |intervalError x A B lo hi D|) ≤
      ∑ s ∈ (Finset.Icc 1 (cutoff x)).filter Squarefree,
        sieveWeight s * primitiveSum x (unitA s A) (unitB s B) lo hi := by
  let S := (Finset.Icc 1 (cutoff x)).filter Squarefree
  let R := Finset.Ioc (Nat.log 2 x ^ 40) (cutoff x)
  let F := (moduli x).sigma (largeChars x)
  let P := R.sigma fun r => Finset.univ.filter (fun ψ : DirichletCharacter ℂ r => ψ.IsPrimitive)
  let T := S.sigma (fun _ => P)
  let f := fun t : PrimitiveIndex => sieveWeight t.1 * sieveWeight t.2.1 *
    intervalNorm t.2.2 (unitA t.1 A) (unitB t.1 B) lo hi
  have hD {p : CharIndex} (hp : p ∈ F) : Squarefree p.1 ∧ 0 < p.1 ∧ p.1 ≤ cutoff x := by
    have hh := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1
    exact ⟨hh.2.1, Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hh.1).1, (Finset.mem_Ioc.mp hh.1).2⟩
  have hsub : F.image splitIndex ⊆ T := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    have hχ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2
    have hsD : (splitIndex p).1 ∣ p.1 := ⟨(splitIndex p).2.1, by rw [mul_comm, index_product]⟩
    have hpos := Nat.pos_of_dvd_of_pos hsD (hD hp).2.1
    have hDle := (hD hp).2.2
    have hs : (splitIndex p).1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd (hD hp).2.1 hsD).trans hDle⟩,
        (hD hp).1.squarefree_of_dvd hsD⟩
    have hr : p.2.conductor ∈ R :=
      Finset.mem_Ioc.mpr ⟨hχ, (Nat.le_of_dvd (hD hp).2.1 p.2.conductor_dvd_level).trans hDle⟩
    exact Finset.mem_sigma.mpr ⟨hs, Finset.mem_sigma.mpr
      ⟨hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.primitiveCharacter_isPrimitive⟩⟩⟩
  calc
    _ ≤ ∑ D ∈ moduli x, sieveWeight D * ∑ χ ∈ largeChars x D, intervalNorm χ A B lo hi := by
      refine Finset.sum_le_sum fun D hd => intervalError_bound _ _ ?_ _ _ _ _
      exact (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1).ne'
    _ = ∑ p ∈ F, sieveWeight p.1 * intervalNorm p.2 A B lo hi := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma']
    _ = ∑ p ∈ F, f (splitIndex p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have he := index_product p
      have hcop : Nat.Coprime (splitIndex p).2.1 (splitIndex p).1 :=
        Nat.coprime_of_squarefree_mul (he.symm ▸ (hD hp).1)
      have hw := sieveWeight_mul hcop
      rw [he] at hw
      haveI : NeZero p.1 := ⟨(hD hp).2.1.ne'⟩
      have hn := intervalNorm_primitive p.2 he A B lo hi
      change _ = sieveWeight (splitIndex p).1 * sieveWeight (splitIndex p).2.1 * _
      rw [mul_comm (sieveWeight (splitIndex p).1), ← hw, hn]
      rfl
    _ = ∑ t ∈ F.image splitIndex, f t := by
      symm
      exact Finset.sum_image (fun p hp q _ he => splitIndex_inj (hD hp).2.1.ne' he)
    _ ≤ ∑ t ∈ T, f t := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => ?_
      unfold f sieveWeight intervalNorm
      positivity
    _ = _ := by
      simp only [T, P, f, Finset.sum_sigma, primitiveSum, S, R, Finset.mul_sum, mul_assoc]
lemma sub_div_le_log_div {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    ((m : ℝ) - (n : ℝ)) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm0 hn0)
  have h2 : 1 - ((m : ℝ) / (n : ℝ))⁻¹ = ((m : ℝ) - (n : ℝ)) / (m : ℝ) := by
    field_simp [hn0.ne', hm0.ne']
  linarith

lemma sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (1 + (r + 1)) = insert (1 + (r + 1)) (Finset.Icc 1 (1 + r)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep := sub_div_le_log_div (n := 1 + r) (m := 1 + (r + 1)) (by omega) (by omega)
    have hdiff : ((1 + (r + 1) : ℕ) : ℝ) - ((1 + r : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff, Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (by omega)).ne'] at hstep
    linarith [ih (by omega)]

open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

private lemma zeta_pow_prime (k : ℕ) {p : ℕ} (hp : p.Prime) : (ζ ^ k) p = k := by
  induction k with
  | zero => simp [hp.ne_one]
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, hp.divisors]
    rw [Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton, ih,
      (isMultiplicative_zeta.pow (k := k)).map_one]
    omega

private lemma zeta_sqfree (k : ℕ) {s : ℕ} (hs : Squarefree s) :
    (ζ ^ k) s = k ^ s.primeFactors.card := by
  rw [← (isMultiplicative_zeta.pow (k := k)).prod_primeFactors hs]
  have he : (∏ p ∈ s.primeFactors, (ζ ^ k) p) = ∏ _p ∈ s.primeFactors, k :=
    Finset.prod_congr rfl fun p hp => zeta_pow_prime k (Nat.prime_of_mem_primeFactors hp)
  rw [he, Finset.prod_const]

private lemma squarefree_weight {s : ℕ} (hs : Squarefree s) :
    sieveWeight s ≤ ((ζ ^ 8) s : ℝ) / (s : ℝ) := by
  have hs0 := hs.ne_zero
  have htot : Nat.totient s = ∏ p ∈ s.primeFactors, (p - 1) := by
    have h := Nat.totient_mul_prod_primeFactors s
    rw [Nat.prod_primeFactors_of_squarefree hs, mul_comm (Nat.totient s)] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs0) h
  have hcd : s.divisors.card = 2 ^ s.primeFactors.card := by
    rw [Nat.card_divisors hs0]
    have he : (∏ p ∈ s.primeFactors, (s.factorization p + 1)) =
        ∏ _p ∈ s.primeFactors, 2 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have h := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hs h.1 h.2.1]
    rw [he, Finset.prod_const]
  have hprod : s ≤ Nat.totient s * s.divisors.card := by
    rw [htot, hcd, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
    refine Finset.prod_le_prod' fun p hp => ?_
    have h := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hφ : (0 : ℝ) < (Nat.totient s : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs0)
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs0
  have hcd3 : ((ζ ^ 8) s : ℝ) = (s.divisors.card : ℝ) ^ 3 := by
    norm_cast
    rw [zeta_sqfree 8 hs, hcd, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [sieveWeight, hcd3, div_le_div_iff₀ hφ hs']
  have hr : (s : ℝ) ≤ (Nat.totient s : ℝ) * (s.divisors.card : ℝ) := by exact_mod_cast hprod
  calc
    (s.divisors.card : ℝ) ^ 2 * (s : ℝ) ≤
        (s.divisors.card : ℝ) ^ 2 * ((Nat.totient s : ℝ) * (s.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

private lemma harmonic_zeta_pow (k N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, ((ζ ^ k) n : ℝ) / (n : ℝ) ≤
      (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ^ k := by
  let I := Finset.Icc 1 N
  let H := ∑ n ∈ I, (1 : ℝ) / (n : ℝ)
  induction k with
  | zero =>
    rw [pow_zero]
    change ∑ n ∈ I, (((1 : ArithmeticFunction ℕ) n : ℕ) : ℝ) / (n : ℝ) ≤ 1
    rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn
      simp [hn]
    · exact fun h => False.elim (h (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  | succ k ih =>
    let S := I.sigma (fun n => n.divisorsAntidiagonal)
    let f := fun p : ℕ × ℕ => (((ζ ^ k) p.1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))
    let F := fun p : Σ _n : ℕ, ℕ × ℕ => p.2
    have hinj : Set.InjOn F S := by
      rintro ⟨n,p⟩ hn ⟨m,q⟩ hm (h : p = q)
      subst q
      have hn' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hn).2).1
      have hm' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hm).2).1
      obtain rfl : n = m := hn'.symm.trans hm'
      rfl
    have hsub : S.image F ⊆ I ×ˢ I := by
      intro p hp
      obtain ⟨⟨n,q⟩, h, rfl⟩ := Finset.mem_image.mp hp
      have ⟨hn, hq⟩ := Finset.mem_sigma.mp h
      have ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hq
      change q.1 * q.2 = n at he
      have hN' := (Finset.mem_Icc.mp hn).2
      have hq₁ := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hq)
      have hq₂ := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hq)
      have hb₁ : q.1 ≤ n := he ▸ (by simpa using Nat.mul_le_mul_left q.1 hq₂)
      have hb₂ : q.2 ≤ n := he ▸ (by simpa using Nat.mul_le_mul_right q.2 hq₁)
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁, hb₁.trans hN'⟩,
        Finset.mem_Icc.mpr ⟨hq₂, hb₂.trans hN'⟩⟩
    calc
      _ = ∑ p ∈ S, f (F p) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [pow_succ, ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun p hp => ?_
        have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
        rw [ArithmeticFunction.zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp), mul_one, ← he]
        dsimp [F, f]
        push_cast
        ring
      _ = ∑ p ∈ S.image F, f p := (Finset.sum_image hinj).symm
      _ ≤ ∑ p ∈ I ×ˢ I, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold f; positivity)
      _ = (∑ n ∈ I, ((ζ ^ k) n : ℝ) / (n : ℝ)) * H := by
        rw [Finset.sum_product, Finset.sum_mul]
        simp only [f, H, Finset.mul_sum]
      _ ≤ H ^ k * H := mul_le_mul_of_nonneg_right ih (by unfold H; positivity)
      _ = _ := (pow_succ H k).symm

private lemma cofactor_bound {z : ℕ} (hz : 1 ≤ z) :
    ∑ s ∈ (Finset.Icc 1 z).filter Squarefree, sieveWeight s ≤
      (1 + Real.log (z : ℝ)) ^ 8 := by
  calc
    _ ≤ ∑ s ∈ (Finset.Icc 1 z).filter Squarefree, ((ζ ^ 8) s : ℝ) / (s : ℝ) :=
      Finset.sum_le_sum fun s hs => squarefree_weight (Finset.mem_filter.mp hs).2
    _ ≤ ∑ s ∈ Finset.Icc 1 z, ((ζ ^ 8) s : ℝ) / (s : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ (∑ s ∈ Finset.Icc 1 z, (1 : ℝ) / (s : ℝ)) ^ 8 := harmonic_zeta_pow 8 z hz
    _ ≤ _ := by gcongr; exact sum_inv_le_one_add_log hz
private lemma pair_bounds {u a : ℕ} (ha : a ∈ pairProducts (primesR u)) :
    (u ^ 13) ^ 249 < a ^ 500 ∧ a ^ 1000 ≤ (u ^ 13) ^ 499 := by
  obtain ⟨⟨r, s⟩, hp, rfl⟩ := Finset.mem_image.mp ha
  have hr := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
  have hs := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
  change Nat.Prime r ∧ (u ^ 13) ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ (u ^ 13) ^ 499 at hr
  change Nat.Prime s ∧ (u ^ 13) ^ 249 < s ^ 1000 ∧ s ^ 2000 ≤ (u ^ 13) ^ 499 at hs
  dsimp only
  constructor
  · have hlt := Nat.mul_lt_mul_of_lt_of_le hr.2.1 hs.2.1.le
      (pow_pos hs.1.pos 1000)
    have he : (r * s) ^ 500 * (r * s) ^ 500 = r ^ 1000 * s ^ 1000 := by
      rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add]
    rw [← he] at hlt
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h h)) hlt
  · have hle := Nat.mul_le_mul hr.2.2 hs.2.2
    have he : (r * s) ^ 1000 * (r * s) ^ 1000 = r ^ 2000 * s ^ 2000 := by
      rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add]
    rw [← he] at hle
    by_contra! h
    exact (not_lt_of_ge hle)
      (Nat.mul_lt_mul_of_lt_of_le h h.le (pow_pos (Nat.mul_pos hr.1.pos hs.1.pos) 1000))

private lemma q_bounds {u q : ℕ} (hu : 2 ≤ u) (hq : q ∈ primesQ u) :
    q.Prime ∧ u ^ 13 < q ^ 4 := by
  have h := Finset.mem_filter.mp hq
  have hlo : u ^ 4 < q := (Finset.mem_Ioc.mp h.1).1
  refine ⟨h.2.1, ?_⟩
  calc u ^ 13 ≤ u ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (u ^ 4) ^ 4 := by rw [← pow_mul]
    _ < q ^ 4 := Nat.pow_lt_pow_left hlo (by decide)

private lemma lcm_coeff_bound {S : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ d ∈ S, |f d| ≤ 1) {D : ℕ} (hD : D ≠ 0) :
    |∑ d₁ ∈ S, ∑ d₂ ∈ S, if Nat.lcm d₁ d₂ = D then f d₁ * f d₂ else 0| ≤
      (D.divisors.card : ℝ) ^ 2 := by
  let weight := fun d₁ d₂ : ℕ => if Nat.lcm d₁ d₂ = D then f d₁ * f d₂ else 0
  let T := S ∩ D.divisors
  have hdvd₁ {a b : ℕ} (h : Nat.lcm a b = D) : a ∈ D.divisors :=
    Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_left a b, hD⟩
  have hdvd₂ {a b : ℕ} (h : Nat.lcm a b = D) : b ∈ D.divisors :=
    Nat.mem_divisors.mpr ⟨h ▸ Nat.dvd_lcm_right a b, hD⟩
  have hreindex : (∑ a ∈ T, ∑ b ∈ T, weight a b) = ∑ a ∈ S, ∑ b ∈ S, weight a b := by
    have hsub : T ⊆ S := Finset.inter_subset_left
    calc
      (∑ a ∈ T, ∑ b ∈ T, weight a b) = ∑ a ∈ T, ∑ b ∈ S, weight a b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_subset hsub fun b hb hbt => ?_
        exact if_neg fun h => hbt (Finset.mem_inter.mpr ⟨hb, hdvd₂ h⟩)
      _ = ∑ a ∈ S, ∑ b ∈ S, weight a b := by
        refine Finset.sum_subset hsub fun a ha hat => ?_
        refine Finset.sum_eq_zero fun b _ => ?_
        exact if_neg fun h => hat (Finset.mem_inter.mpr ⟨ha, hdvd₁ h⟩)
  change |∑ a ∈ S, ∑ b ∈ S, weight a b| ≤ _
  rw [← hreindex]
  calc
    _ ≤ ∑ a ∈ T, ∑ b ∈ T, |weight a b| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a ∈ T, ∑ _b ∈ T, (1 : ℝ) := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
      dsimp only [weight]
      split_ifs
      · rw [abs_mul]
        exact mul_le_one₀ (hf a (Finset.mem_inter.mp ha).1) (abs_nonneg _)
          (hf b (Finset.mem_inter.mp hb).1)
      · simp
    _ = (T.card : ℝ) ^ 2 := by simp [pow_two]
    _ ≤ _ := by
      gcongr
      exact Finset.inter_subset_right
private lemma moebius_sq_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : (μ k) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma abs_moebius_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : |μ k| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, abs_pow, abs_neg, abs_one, one_pow]

set_option maxHeartbeats 600000 in
/-- Universal Selberg sieve weights satisfy `|lam m| ≤ 1` for all squarefree `m ≤ z`. -/
private lemma selberg_lam_abs_le_one {z : ℕ} (hz : 1 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∀ m ∈ S, |lam m| ≤ 1 := by
  intro S G lam m hm
  have hS_pos : ∀ k ∈ S, 0 < k := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hS_le : ∀ k ∈ S, k ≤ z := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hS_sq : ∀ k ∈ S, Squarefree k := fun k hk => (Finset.mem_filter.mp hk).2
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos : 0 < G := by
    have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
        (fun _ _ => by positivity) h1S
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  have hm_pos : 0 < m := hS_pos m hm
  have hm_sq : Squarefree m := hS_sq m hm
  let Sm := S.filter (fun k => k ≤ z / m ∧ Nat.Coprime k m)
  have hlam_alt : lam m = ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
      ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) := by
    have hbij : ∑ r ∈ S.filter (fun r => m ∣ r),
        ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) =
        ∑ k ∈ Sm, ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
      refine Finset.sum_nbij (fun r => r / m) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
        have hr_sq := hS_sq r hrS
        have hr_le := hS_le r hrS
        have hk_pos : 0 < r / m := Nat.div_pos (Nat.le_of_dvd (hS_pos r hrS) hmr) hm_pos
        have hk_le_z : r / m ≤ z := (Nat.div_le_self r m).trans hr_le
        have hk_le_zm : r / m ≤ z / m := Nat.div_le_div_right hr_le
        have hk_sq : Squarefree (r / m) := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hk_cop_m : Nat.Coprime (r / m) m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd (r / m) m * Nat.gcd (r / m) m ∣ r := by
            have h1 := mul_dvd_mul (Nat.gcd_dvd_left (r / m) m) (Nat.gcd_dvd_right (r / m) m)
            rwa [Nat.div_mul_cancel hmr] at h1
          exact Nat.isUnit_iff.mp (hr_sq _ hg)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le_z⟩, hk_sq⟩,
          hk_le_zm, hk_cop_m⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
        rw [heq] at h1
        exact h1.symm.trans h2
      · intro k hk
        obtain ⟨hkS, hkle, hkcopm⟩ := Finset.mem_filter.mp hk
        have hmk_pos : 0 < m * k := Nat.mul_pos hm_pos (hS_pos k hkS)
        have hmk_le : m * k ≤ z := by
          have := (Nat.le_div_iff_mul_le hm_pos).mp hkle
          linarith
        have hmk_sq : Squarefree (m * k) :=
          (Nat.squarefree_mul hkcopm.symm).mpr ⟨hm_sq, hS_sq k hkS⟩
        refine ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hmk_pos, hmk_le⟩, hmk_sq⟩, dvd_mul_right m k⟩,
          Nat.mul_div_cancel_left k hm_pos⟩
      · intro r hr
        obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
        set k := r / m
        have hmk : m * k = r := Nat.mul_div_cancel' hmr
        have hr_sq := hS_sq r hrS
        have hk_sq : Squarefree k := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hcop_mk : Nat.Coprime m k := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd m k * Nat.gcd m k ∣ r := by
            have h1 := mul_dvd_mul (Nat.gcd_dvd_left m k) (Nat.gcd_dvd_right m k)
            rwa [hmk] at h1
          exact Nat.isUnit_iff.mp (hr_sq _ hg)
        have hmu_mul : μ r = μ m * μ k := by
          rw [← hmk]
          exact isMultiplicative_moebius.map_mul_of_coprime hcop_mk
        have hmu_k_sq : ((μ k : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) = 1 := by
          have : (μ k) ^ 2 = 1 := moebius_sq_eq_one_of_sqf hk_sq
          have h1 : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
          linarith [sq ((μ k : ℤ) : ℝ)]
        have hphi_mul : (Nat.totient r : ℝ) = (Nat.totient m : ℝ) * (Nat.totient k : ℝ) := by
          rw [← hmk, Nat.totient_mul hcop_mk, Nat.cast_mul]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        calc ((μ k : ℤ) : ℝ) * (((μ m : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) /
              (G * ((Nat.totient m : ℝ) * (Nat.totient k : ℝ))))
            = (((μ k : ℤ) : ℝ) * ((μ k : ℤ) : ℝ)) * ((μ m : ℤ) : ℝ) /
              (G * (Nat.totient m : ℝ) * (Nat.totient k : ℝ)) := by ring
          _ = ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
              rw [hmu_k_sq]; ring
    dsimp only [lam]
    rw [hbij, ← Finset.mul_sum]
    ring
  rw [hlam_alt]
  have hsum_div : ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (m : ℝ) / (Nat.totient m : ℝ) := by
    have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
    have htot_eq : ∑ a ∈ m.divisors, (Nat.totient (m / a) : ℝ) = (m : ℝ) := by
      have hbij2 : ∑ a ∈ m.divisors, Nat.totient (m / a) = ∑ b ∈ m.divisors, Nat.totient b := by
        refine Finset.sum_nbij (fun a => m / a) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), hm_pos.ne'⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          dsimp only at heq
          have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₁) hm_pos.ne'
          have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₂) hm_pos.ne'
          rw [← h1, ← h2, heq]
        · intro b hb
          refine ⟨m / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hm_pos.ne'⟩,
            Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hm_pos.ne'⟩
      have hnat : ∑ a ∈ m.divisors, Nat.totient (m / a) = m := hbij2.trans (Nat.sum_totient m)
      exact_mod_cast hnat
    have hmul : (Nat.totient m : ℝ) * ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (m : ℝ) := by
      rw [Finset.mul_sum, ← htot_eq]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
      have hcop : Nat.Coprime a (m / a) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg : Nat.gcd a (m / a) * Nat.gcd a (m / a) ∣ m := by
          have h1 := mul_dvd_mul (Nat.gcd_dvd_left a (m / a)) (Nat.gcd_dvd_right a (m / a))
          rwa [Nat.mul_div_cancel' ham] at h1
        exact Nat.isUnit_iff.mp (hm_sq _ hg)
      have hphi_split : (Nat.totient m : ℝ) = (Nat.totient a : ℝ) * (Nat.totient (m / a) : ℝ) := by
        have h1 : m = a * (m / a) := (Nat.mul_div_cancel' ham).symm
        conv_lhs => rw [h1]
        rw [Nat.totient_mul hcop, Nat.cast_mul]
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham hm_pos
      have hpa_ne : (Nat.totient a : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr ha_pos).ne'
      rw [hphi_split]
      field_simp
    exact (eq_div_iff hphi_pos.ne').mpr (by linarith)
  have hprod_le : (m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) ≤ G := by
    rw [← hsum_div, Finset.sum_mul]
    have hpair : ∑ a ∈ m.divisors, ((1 : ℝ) / (Nat.totient a : ℝ)) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
        ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
      have hkcop : Nat.Coprime k m := (Finset.mem_filter.mp hk).2.2
      have hacop : Nat.Coprime a k := (hkcop.coprime_dvd_right ham).symm
      rw [Nat.totient_mul hacop, Nat.cast_mul]
      ring
    rw [hpair]
    have himg_sub : (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2) ⊆ S := by
      intro r hr
      obtain ⟨⟨a, k⟩, hp, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨ha, hk⟩ := Finset.mem_product.mp hp
      have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
      obtain ⟨hkS, hkle, hkcop⟩ := Finset.mem_filter.mp hk
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham hm_pos
      have ha_le : a ≤ m := Nat.le_of_dvd hm_pos ham
      have hk_pos : 0 < k := hS_pos k hkS
      have hak_le : a * k ≤ z := by
        have hmk_le : m * k ≤ z := by
          have := (Nat.le_div_iff_mul_le hm_pos).mp hkle
          linarith
        exact (Nat.mul_le_mul_right k ha_le).trans hmk_le
      have hacop : Nat.Coprime a k := (hkcop.coprime_dvd_right ham).symm
      have hak_sq : Squarefree (a * k) :=
        (Nat.squarefree_mul hacop).mpr ⟨hm_sq.squarefree_of_dvd ham, hS_sq k hkS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos hk_pos, hak_le⟩, hak_sq⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(m.divisors ×ˢ Sm) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, k₁⟩ h1 ⟨a₂, k₂⟩ h2 heq
      dsimp only at heq
      obtain ⟨ha₁, hk₁⟩ := Finset.mem_product.mp h1
      obtain ⟨ha₂, hk₂⟩ := Finset.mem_product.mp h2
      have hcop1 : Nat.Coprime k₁ m := (Finset.mem_filter.mp hk₁).2.2
      have hcop2 : Nat.Coprime k₂ m := (Finset.mem_filter.mp hk₂).2.2
      have hgcd1 : Nat.gcd (a₁ * k₁) m = a₁ := by
        rw [mul_comm, hcop1.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₁)]
      have hgcd2 : Nat.gcd (a₂ * k₂) m = a₂ := by
        rw [mul_comm, hcop2.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₂)]
      have ha_eq : a₁ = a₂ := by rw [← hgcd1, heq, hgcd2]
      have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha₁) hm_pos
      have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [ha_eq] at heq ⊢)
      exact Prod.ext ha_eq hk_eq
    have hsum_img : ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) =
        ∑ r ∈ (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2), (1 : ℝ) / (Nat.totient r : ℝ) :=
      (Finset.sum_image (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ)) hinj).symm
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hrew : ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
      ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
      ((μ m : ℤ) : ℝ) * (((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G) := by
    ring
  rw [hrew, abs_mul]
  have hmu_abs : |((μ m : ℤ) : ℝ)| = 1 := by
    have : |μ m| = 1 := abs_moebius_eq_one_of_sqf hm_sq
    exact_mod_cast this
  rw [hmu_abs, one_mul]
  have hnn : 0 ≤ ((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G := by
    refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) hG_pos.le
  rw [abs_of_nonneg hnn, div_le_one hG_pos]
  exact hprod_le
/-- A primitive character mean over a bilinear sum with interval restrictions.
The column product has at most three representations. -/
def H1 : Prop :=
  ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x → ∀ (A : Finset ℕ)
    (B : Finset (ℕ × ℕ)) (lo hi : ℕ × ℕ → ℕ),
    (∀ a ∈ A, x ^ 249 < a ^ 500 ∧ a ^ 1000 ≤ x ^ 499) →
    (∀ b ∈ B, 0 < b.1 * b.2 ∧ b.1 * b.2 ≤ x) →
    (∀ j : ℕ, (B.filter (fun b => b.1 * b.2 = j)).card ≤ 3) →
    (∀ a ∈ A, ∀ b ∈ B, lo b < a → a ≤ hi b → a * (b.1 * b.2) ≤ x) →
    primitiveSum x A B lo hi ≤ (x : ℝ) / Real.log (x : ℝ) ^ 15

/-- A lower bound for the totient-weighted prime mass. -/
def H2 : Prop :=
  ∃ (c : ℝ) (U₀ : ℕ), 0 < c ∧ ∀ u : ℕ, U₀ ≤ u →
    c / Real.log ((u ^ 13 : ℕ) : ℝ) ^ 3 ≤ mass (pairProducts (primesR u)) (primesQ u)
theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  rintro ⟨X₀, hX₀⟩ ⟨C, U₀, hC, hU₀⟩
  obtain ⟨v, hv⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max (96000 / C) 16))
  refine ⟨max (max X₀ U₀) (max 2 ⌈v⌉₊), fun u hu => ?_⟩
  have huX : X₀ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have huU : U₀ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu2 : 2 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huv : v ≤ (u : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 2 ⌈v⌉₊).trans ((le_max_right _ _).trans hu))
  let x : ℕ := u ^ 13
  let z := cutoff x
  let A := pairProducts (primesR u)
  let Q := primesQ u
  let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
  let Sodd := S.filter (fun d => ¬ 2 ∣ d)
  let G := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
  let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
    ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
  let c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
    if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
  have hux : u ≤ x := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ x := Nat.pow_le_pow_right (by omega) (by omega)
  have hx : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos hx
  have hvx : v ≤ (x : ℝ) := huv.trans (by exact_mod_cast hux)
  have hlarge : 96000 ≤ C * Real.log (x : ℝ) := by
    have h := (div_le_iff₀ hC).mp ((le_max_left _ _).trans (hv _ hvx))
    rwa [mul_comm] at h
  have hz : 1 ≤ z := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx.le (by norm_num))
  have hlam : ∀ d ∈ Sodd, |lam d| ≤ 1 := fun d hd =>
    selberg_lam_abs_le_one hz d (Finset.mem_filter.mp hd).1
  have hcoef : ∀ D ∈ moduli x, |c D| ≤ (D.divisors.card : ℝ) ^ 2 := by
    intro D hD
    have hpos := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hD).1).1
    exact lcm_coeff_bound hlam (by omega)
  have hxNat : 2 ≤ x := hu2.trans hux
  have hAbounds : ∀ a ∈ A, x ^ 249 < a ^ 500 ∧ a ^ 1000 ≤ x ^ 499 :=
    fun _ ha => pair_bounds ha
  have hQbounds : ∀ q ∈ Q, q.Prime ∧ x < q ^ 4 := fun _ hq => q_bounds hu2 hq
  have hApos : ∀ a ∈ A, 0 < a := by
    intro a ha
    by_contra! hn
    have hz : a = 0 := by omega
    have h := (hAbounds a ha).1
    rw [hz, zero_pow (by decide : 500 ≠ 0)] at h
    exact (Nat.not_lt_zero _) h
  let B := columns x Q
  let lo := lowerCut x
  let hi := upperCut x
  have hBpos : ∀ b ∈ B, 0 < b.1 * b.2 ∧ b.1 * b.2 ≤ x := by
    intro b hb
    have ⟨hm, hprod⟩ := Finset.mem_filter.mp hb
    have ⟨hq, hk⟩ := Finset.mem_product.mp hm
    exact ⟨Nat.mul_pos (hQbounds _ hq).1.pos (Finset.mem_Icc.mp hk).1, hprod⟩
  have hprim (s : ℕ) :
      primitiveSum x (unitA s A) (unitB s B) lo hi ≤ (x : ℝ) / Real.log (x : ℝ) ^ 15 := by
    refine hX₀ x (huX.trans hux) _ _ _ _
      (fun a ha => hAbounds a (Finset.mem_filter.mp ha).1)
      (fun b hb => hBpos b (Finset.mem_filter.mp hb).1) ?_ ?_
    · intro j
      refine le_trans (Finset.card_le_card ?_) (column_fibers hQbounds j)
      intro b hb
      have h := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1, h.2⟩
    · intro a _ b hb _ hh
      exact column_product (Finset.mem_filter.mp hb).1 hh
  have hz_le : (z : ℝ) ≤ (x : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hx.le (by norm_num))
  have hlog_big : 16 ≤ Real.log (x : ℝ) := (le_max_right _ _).trans (hv _ hvx)
  have hcofactor : ∑ s ∈ S, sieveWeight s ≤ Real.log (x : ℝ) ^ 10 := by
    have hlog_le := Real.log_le_log (show (0 : ℝ) < (z : ℝ) by exact_mod_cast (show 0 < z by omega)) hz_le
    have hlog_nonneg : 0 ≤ Real.log (z : ℝ) :=
      Real.log_nonneg (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz)
    calc
      _ ≤ (1 + Real.log (z : ℝ)) ^ 8 := cofactor_bound hz
      _ ≤ (2 * Real.log (x : ℝ)) ^ 8 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      _ = 256 * Real.log (x : ℝ) ^ 8 := by ring
      _ ≤ Real.log (x : ℝ) ^ 2 * Real.log (x : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right
          (calc (256 : ℝ) = (16 : ℝ) ^ 2 := by norm_num
                _ ≤ _ := pow_le_pow_left₀ (by norm_num) hlog_big _) (by positivity)
      _ = _ := by ring
  have hsum :
      (∑ D ∈ moduli x, c D * characterError x A Q D) ≤ (x : ℝ) / Real.log (x : ℝ) ^ 5 := by
    calc
      _ ≤ ∑ D ∈ moduli x, (D.divisors.card : ℝ) ^ 2 * |intervalError x A B lo hi D| := by
        refine Finset.sum_le_sum fun D hD => ?_
        rw [← bilinear_eq_interval hApos (fun q hq => (hQbounds q hq).1.pos),
          ← characterError_eq_bilinear (D := D) hxNat hApos (fun q hq => (hQbounds q hq).1.pos)]
        calc c D * characterError x A Q D ≤ |c D * characterError x A Q D| := le_abs_self _
          _ = |c D| * |characterError x A Q D| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef D hD) (abs_nonneg _)
      _ ≤ ∑ s ∈ S, sieveWeight s * primitiveSum x (unitA s A) (unitB s B) lo hi :=
        reduce_to_primitive x A B lo hi
      _ ≤ ∑ s ∈ S, sieveWeight s * ((x : ℝ) / Real.log (x : ℝ) ^ 15) := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hprim s) ?_
        unfold sieveWeight
        positivity
      _ = (∑ s ∈ S, sieveWeight s) * ((x : ℝ) / Real.log (x : ℝ) ^ 15) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ Real.log (x : ℝ) ^ 10 * ((x : ℝ) / Real.log (x : ℝ) ^ 15) :=
        mul_le_mul_of_nonneg_right hcofactor (by positivity)
      _ = _ := by field_simp [ne_of_gt hlog]
  have hscale : (x : ℝ) / Real.log (x : ℝ) ^ 5 ≤
      (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * mass A Q := by
    have hmass : C / Real.log (x : ℝ) ^ 3 ≤ mass A Q := hU₀ u huU
    calc
      (x : ℝ) / Real.log (x : ℝ) ^ 5
          ≤ (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
            (C / Real.log (x : ℝ) ^ 3) := by
        have hp : (0 : ℝ) < 96000 * Real.log (x : ℝ) ^ 5 := by positivity
        calc
          (x : ℝ) / Real.log (x : ℝ) ^ 5 =
              (96000 * (x : ℝ)) / (96000 * Real.log (x : ℝ) ^ 5) := by ring
          _ ≤ ((C * Real.log (x : ℝ)) * (x : ℝ)) /
              (96000 * Real.log (x : ℝ) ^ 5) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlarge (by positivity)) hp.le
          _ = _ := by field_simp [ne_of_gt hlog] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have hf (D : ℕ) :
      (if hD : D = 0 then 0 else
        letI : NeZero D := ⟨hD⟩
        (c D / (Nat.totient D : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ D)).filter
            (fun χ => χ ≠ 1 ∧ Nat.log 2 x ^ 40 < χ.conductor),
            ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / (Nat.log 2 x) ^ 6),
              (if Nat.Coprime D (a * q) then
                ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
                  (χ (-((n - 1 : ℕ) : ZMod D))).re
              else 0)) = c D * characterError x A Q D := by
    unfold characterError
    split_ifs <;> ring
  exact (Finset.sum_congr (s₁ := moduli x) rfl (fun D _ => hf D)).le.trans
    (hsum.trans hscale)

end
end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
