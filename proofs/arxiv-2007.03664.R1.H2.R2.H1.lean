import OMAReductions.R_arxiv_2007_03664_R1_H2_R2

-- Step arxiv-2007.03664.R1.H2.R2.H1: hypothesis H1 of reduction arxiv-2007.03664.R1.H2.R2
-- Credit: @Cameron-Lyons

namespace Arxiv200703664H1

open Finset Filter PowerSeries OMA.R_arxiv_2007_03664_R1_H2_R2
open scoped Classical Topology

abbrev PS := PowerSeries (ZMod 2)

/-! ### Section 1: Characteristic-2 power series and truncated Jacobi triple product -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h x

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  have h : ∀ a : ZMod 2, a * a = a := by decide
  exact h x

private lemma zmod2_neg (x : ZMod 2) : -x = x := by
  have h : ∀ a : ZMod 2, -a = a := by decide
  exact h x

private lemma ps_add_self (f : PS) : f + f = 0 := by
  ext n
  rw [map_add, map_zero]
  exact zmod2_add_self _

private lemma ps_neg (f : PS) : -f = f := by
  ext n
  rw [map_neg]
  exact zmod2_neg _

private lemma ps_sub_eq_add (f g : PS) : f - g = f + g := by
  rw [sub_eq_add_neg, ps_neg]

private lemma ps_add_sq (f g : PS) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  calc
    (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
    _ = f ^ 2 + g ^ 2 := by rw [ps_add_self, add_zero]

private lemma ps_sum_sq {ι : Type*} (s : Finset ι) (f : ι → PS) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ps_add_sq, ih]

private lemma ps_coeff_sq (f : PS) (k : ℕ) :
    coeff k (f ^ 2) = if Even k then coeff (k / 2) f else 0 := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j f)]
  let g : ℕ → ZMod 2 := fun i => coeff i f * coeff (k - i) f
  change ∑ i ∈ range (k + 1), g i = _
  let A := (range (k + 1)).filter (fun i => i < k - i)
  let B := (range (k + 1)).filter (fun i => k - i < i)
  let C := (range (k + 1)).filter (fun i => i = k - i)
  have hpart : range (k + 1) = A ∪ B ∪ C := by
    ext i
    simp only [A, B, C, mem_union, mem_filter, mem_range]
    constructor
    · intro hi
      rcases lt_trichotomy i (k - i) with h | h | h
      · exact Or.inl (Or.inl ⟨hi, h⟩)
      · exact Or.inr ⟨hi, h⟩
      · exact Or.inl (Or.inr ⟨hi, h⟩)
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := (mem_filter.mp hiA).2
    have h2 := (mem_filter.mp hiB).2
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro i hiAB hiC
    have hC := (mem_filter.mp hiC).2
    rcases mem_union.mp hiAB with hiA | hiB
    · have hA := (mem_filter.mp hiA).2; omega
    · have hB := (mem_filter.mp hiB).2; omega
  have hsumAB : ∑ i ∈ A, g i = ∑ i ∈ B, g i := by
    refine Finset.sum_nbij (fun i => k - i) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hr, hlt⟩ := mem_filter.mp hi
      rw [mem_range] at hr
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      omega
    · intro i hi j hj hij
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hj' := mem_range.mp (mem_filter.mp hj).1
      dsimp only at hij
      omega
    · intro j hj
      obtain ⟨hr, hlt⟩ := mem_filter.mp hj
      rw [mem_range] at hr
      refine ⟨k - j, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by dsimp only; omega⟩
    · intro i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      dsimp only [g]
      rw [Nat.sub_sub_self (by omega), mul_comm]
  rw [hpart, sum_union hABC, sum_union hAB, hsumAB, zmod2_add_self, zero_add]
  split_ifs with hev
  · obtain ⟨m, rfl⟩ := hev
    have hC : C = {m} := by
      ext i
      simp only [C, mem_filter, mem_range, mem_singleton]
      omega
    rw [hC, sum_singleton]
    dsimp only [g]
    rw [show m + m - m = m by omega, show (m + m) / 2 = m by omega]
    exact zmod2_mul_self _
  · have hC : C = ∅ := by
      ext i
      simp only [C, mem_filter, mem_range, notMem_empty, iff_false]
      rintro ⟨hi, heq⟩
      exact hev ⟨i, by omega⟩
    rw [hC, sum_empty]

private abbrev QMod (M : ℕ) := PS ⧸ Ideal.span ({(X : PS) ^ (M + 1)} : Set PS)

private noncomputable def π (M : ℕ) : PS →+* QMod M :=
  Ideal.Quotient.mk (Ideal.span ({(X : PS) ^ (M + 1)} : Set PS))

private lemma mk_eq_iff (M : ℕ) (f g : PS) :
    π M f = π M g ↔ ∀ n ≤ M, coeff n f = coeff n g := by
  rw [π, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  constructor
  · intro h n hn
    have h0 := h n (Nat.lt_succ_of_le hn)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  · intro h n hn
    rw [map_sub, sub_eq_zero]
    exact h n (Nat.le_of_lt_succ hn)

private lemma mk_X_pow_eq_zero (M d : ℕ) (hd : M + 1 ≤ d) :
    π M ((X : PS) ^ d) = 0 := by
  rw [← map_zero (π M), mk_eq_iff]
  intro n hn
  rw [coeff_X_pow, map_zero, if_neg (by omega)]

private lemma mk_isUnit_of_constantCoeff_one (M : ℕ) (f : PS) (hf : constantCoeff f = 1) :
    IsUnit (π M f) :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hf]; exact isUnit_one)).map (π M)

/-- Polynomial q-binomial coefficients. -/
private def qbin {R : Type*} [CommRing R] (t : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => qbin t m (r + 1) + t ^ (m - r) * qbin t m r

private lemma qbin_eq_zero_of_lt {R : Type*} [CommRing R] (t : R) :
    ∀ {m r : ℕ}, m < r → qbin t m r = 0
  | 0, r + 1, _ => rfl
  | m + 1, r + 1, h => by
    simp only [qbin, qbin_eq_zero_of_lt t (by omega : m < r + 1),
      qbin_eq_zero_of_lt t (by omega : m < r), mul_zero, add_zero]

private lemma qbin_self {R : Type*} [CommRing R] (t : R) : ∀ m : ℕ, qbin t m m = 1
  | 0 => rfl
  | m + 1 => by
    simp only [qbin, qbin_eq_zero_of_lt t (Nat.lt_succ_self m), Nat.sub_self, pow_zero, one_mul,
      zero_add, qbin_self t m]

private def qfac {R : Type*} [CommRing R] (t : R) (m : ℕ) : R :=
  ∏ j ∈ range m, (1 - t ^ (j + 1))

private lemma qfac_mul_qbin {R : Type*} [CommRing R] (t : R) :
    ∀ m r : ℕ, r ≤ m → qfac t r * qfac t (m - r) * qbin t m r = qfac t m
  | 0, r, hr => by
    have : r = 0 := by omega
    subst this
    simp [qfac, qbin]
  | m + 1, 0, _ => by simp [qfac, qbin]
  | m + 1, r + 1, hr => by
    by_cases hrm : r = m
    · subst hrm
      simp [qfac, qbin_self]
    · have hlt : r < m := by omega
      have ih1 := qfac_mul_qbin t m (r + 1) (by omega : r + 1 ≤ m)
      have ih2 := qfac_mul_qbin t m r (by omega : r ≤ m)
      have hsub1 : m + 1 - (r + 1) = m - r := by omega
      have hsub2 : m - r = (m - (r + 1)) + 1 := by omega
      have hfac_m : qfac t (m + 1) = qfac t m * (1 - t ^ (m + 1)) := prod_range_succ _ m
      have hfac_r : qfac t (r + 1) = qfac t r * (1 - t ^ (r + 1)) := prod_range_succ _ r
      have hfac_mr : qfac t (m - r) = qfac t (m - (r + 1)) * (1 - t ^ (m - r)) := by
        rw [hsub2, qfac, prod_range_succ]
        rfl
      have hpow : t ^ (m - r) * t ^ (r + 1) = t ^ (m + 1) := by
        rw [← pow_add, show m - r + (r + 1) = m + 1 by omega]
      rw [hsub1, qbin, mul_add]
      have term1 : qfac t (r + 1) * qfac t (m - r) * qbin t m (r + 1) =
          (1 - t ^ (m - r)) * qfac t m := by
        calc
          qfac t (r + 1) * qfac t (m - r) * qbin t m (r + 1)
              = (1 - t ^ (m - r)) * (qfac t (r + 1) * qfac t (m - (r + 1)) * qbin t m (r + 1)) := by
                rw [hfac_mr]; ring
          _ = (1 - t ^ (m - r)) * qfac t m := by rw [ih1]
      have term2 : qfac t (r + 1) * qfac t (m - r) * (t ^ (m - r) * qbin t m r) =
          t ^ (m - r) * (1 - t ^ (r + 1)) * qfac t m := by
        calc
          qfac t (r + 1) * qfac t (m - r) * (t ^ (m - r) * qbin t m r)
              = t ^ (m - r) * (1 - t ^ (r + 1)) * (qfac t r * qfac t (m - r) * qbin t m r) := by
                rw [hfac_r]; ring
          _ = t ^ (m - r) * (1 - t ^ (r + 1)) * qfac t m := by rw [ih2]
      rw [term1, term2, hfac_m]
      calc
        (1 - t ^ (m - r)) * qfac t m + t ^ (m - r) * (1 - t ^ (r + 1)) * qfac t m
            = (1 - t ^ (m - r) * t ^ (r + 1)) * qfac t m := by ring
        _ = qfac t m * (1 - t ^ (m + 1)) := by rw [hpow]; ring

private lemma prod_add_mul_pow {R : Type*} [CommRing R] (t u v : R) (m : ℕ) :
    ∏ k ∈ range m, (u + v * t ^ k) =
      ∑ r ∈ range (m + 1), t ^ (r.choose 2) * qbin t m r * u ^ (m - r) * v ^ r := by
  induction m with
  | zero => simp [qbin]
  | succ m ih =>
    rw [prod_range_succ, ih, mul_add, sum_mul, sum_mul]
    have h1 :
        (∑ r ∈ range (m + 1), t ^ (r.choose 2) * qbin t m r * u ^ (m - r) * v ^ r * u) =
          u ^ (m + 1) +
            ∑ r ∈ range (m + 1),
              t ^ ((r + 1).choose 2) * qbin t m (r + 1) * u ^ (m - r) * v ^ (r + 1) := by
      have hExt :
          (∑ r ∈ range (m + 1), t ^ (r.choose 2) * qbin t m r * u ^ (m - r) * v ^ r * u) =
            ∑ r ∈ range (m + 2), t ^ (r.choose 2) * qbin t m r * u ^ (m + 1 - r) * v ^ r := by
        symm
        rw [sum_range_succ, qbin_eq_zero_of_lt t (Nat.lt_succ_self m)]
        simp only [mul_zero, zero_mul, add_zero]
        refine sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := Nat.le_of_lt_succ (mem_range.mp hr)
        have hexp : m + 1 - r = (m - r) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hExt, sum_range_succ']
      simp only [Nat.choose_zero_succ, pow_zero, qbin, one_mul, Nat.sub_zero, mul_one,
        Nat.succ_sub_succ_eq_sub, add_comm]
    have h2 :
        (∑ r ∈ range (m + 1), t ^ (r.choose 2) * qbin t m r * u ^ (m - r) * v ^ r * (v * t ^ m)) =
          ∑ r ∈ range (m + 1),
            t ^ ((r + 1).choose 2) * (t ^ (m - r) * qbin t m r) * u ^ (m - r) * v ^ (r + 1) := by
      refine sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.le_of_lt_succ (mem_range.mp hr)
      have hch : (r + 1).choose 2 = r.choose 2 + r := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hpow : t ^ (r.choose 2) * t ^ m = t ^ ((r + 1).choose 2) * t ^ (m - r) := by
        rw [← pow_add, ← pow_add, hch, show r.choose 2 + r + (m - r) = r.choose 2 + m by omega]
      calc
        t ^ (r.choose 2) * qbin t m r * u ^ (m - r) * v ^ r * (v * t ^ m)
            = (t ^ (r.choose 2) * t ^ m) * qbin t m r * u ^ (m - r) * (v ^ r * v) := by ring
        _ = t ^ ((r + 1).choose 2) * t ^ (m - r) * qbin t m r * u ^ (m - r) * v ^ (r + 1) := by
              rw [hpow, pow_succ]
        _ = t ^ ((r + 1).choose 2) * (t ^ (m - r) * qbin t m r) * u ^ (m - r) * v ^ (r + 1) := by
              ring
    rw [h1, h2, add_assoc, ← sum_add_distrib]
    rw [sum_range_succ' (f := fun r => t ^ (r.choose 2) * qbin t (m + 1) r * u ^ (m + 1 - r) * v ^ r)]
    simp only [Nat.choose_zero_succ, pow_zero, qbin, one_mul, Nat.sub_zero, mul_one,
      Nat.succ_sub_succ_eq_sub, add_comm]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    ring

private lemma sum_range_id_eq_choose_two (n : ℕ) : ∑ k ∈ range n, k = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_add_sub (n s : ℕ) (hs : s ≤ n) :
    (n + s).choose 2 + n * (n - s) = n * n + n.choose 2 + s.choose 2 := by
  have h1 := twice (n + s)
  have h2 := twice n
  have h3 := twice s
  have h4 : n * (n - s) + n * s = n * n := by
    rw [← mul_add, Nat.sub_add_cancel hs]
  nlinarith

private lemma choose_two_sub_add (n s : ℕ) (hs : s ≤ n) :
    (n - s).choose 2 + (n * (n + s) - s) = n * n + n.choose 2 + s.choose 2 := by
  have h1 := twice (n - s)
  have h2 := twice n
  have h3 := twice s
  have hle : s ≤ n * (n + s) := by nlinarith
  have hz : 2 * ((n - s).choose 2 : ℤ) + ((n - s : ℕ) : ℤ) = ((n - s : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast h1
  have hz2 : 2 * (n.choose 2 : ℤ) + (n : ℤ) = (n : ℤ) ^ 2 := by exact_mod_cast h2
  have hz3 : 2 * (s.choose 2 : ℤ) + (s : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast h3
  have hsub : ((n - s : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) := Nat.cast_sub hs
  have hsub2 : ((n * (n + s) - s : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + (s : ℤ)) - (s : ℤ) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have hgoal : ((n - s).choose 2 : ℤ) + ((n * (n + s) - s : ℕ) : ℤ) =
      (n : ℤ) * (n : ℤ) + (n.choose 2 : ℤ) + (s.choose 2 : ℤ) := by
    rw [hsub] at hz
    rw [hsub2]
    nlinarith
  exact_mod_cast hgoal

private lemma finite_jacobi_ring {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    let t := a * b
    let fac := a ^ n * t ^ (n * n + n.choose 2)
    fac * ((∏ j ∈ range n, (1 + a * t ^ j)) * (∏ j ∈ range n, (1 + b * t ^ j))) =
      fac * (qbin t (2 * n) n +
        ∑ s ∈ Icc 1 n, qbin t (2 * n) (n + s) * (t ^ (s.choose 2) * a ^ s) +
        ∑ s ∈ Icc 1 n, qbin t (2 * n) (n - s) * (t ^ (s.choose 2) * b ^ s)) := by
  intro t fac
  have hab : a * b = t := rfl
  have hbase := prod_add_mul_pow t (t ^ n) a (2 * n)
  have hLHS :
      fac * ((∏ j ∈ range n, (1 + a * t ^ j)) * (∏ j ∈ range n, (1 + b * t ^ j))) =
        ∏ k ∈ range (2 * n), (t ^ n + a * t ^ k) := by
    rw [show 2 * n = n + n by omega, Finset.prod_range_add]
    have hfirst :
        ∏ k ∈ range n, (t ^ n + a * t ^ k) =
          a ^ n * t ^ (n.choose 2) * ∏ j ∈ range n, (1 + b * t ^ j) := by
      have hterm : ∀ k ∈ range n,
          t ^ n + a * t ^ k = (a * t ^ k) * (1 + b * t ^ (n - 1 - k)) := by
        intro k hk
        have hkn : k < n := mem_range.mp hk
        calc
          t ^ n + a * t ^ k = a * t ^ k + (a * b) * t ^ (k + (n - 1 - k)) := by
            rw [hab, ← pow_succ', show k + (n - 1 - k) + 1 = n by omega, add_comm]
          _ = (a * t ^ k) * (1 + b * t ^ (n - 1 - k)) := by
            rw [pow_add]; ring
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
        prod_pow_eq_pow_sum, sum_range_id_eq_choose_two,
        Finset.prod_range_reflect (fun j => 1 + b * t ^ j) n]
    have hsecond :
        ∏ j ∈ range n, (t ^ n + a * t ^ (n + j)) =
          t ^ (n * n) * ∏ j ∈ range n, (1 + a * t ^ j) := by
      have hterm : ∀ j ∈ range n,
          t ^ n + a * t ^ (n + j) = t ^ n * (1 + a * t ^ j) := by
        intro j _
        rw [pow_add]; ring
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range, ← pow_mul]
    rw [hfirst, hsecond]
    dsimp only [fac]
    rw [pow_add]
    ring
  rw [hLHS, hbase]
  have hsplit :
      (∑ r ∈ range (2 * n + 1),
        t ^ (r.choose 2) * qbin t (2 * n) r * (t ^ n) ^ (2 * n - r) * a ^ r) =
      (t ^ (n.choose 2) * qbin t (2 * n) n * (t ^ n) ^ (2 * n - n) * a ^ n) +
      (∑ s ∈ Icc 1 n,
        t ^ ((n + s).choose 2) * qbin t (2 * n) (n + s) * (t ^ n) ^ (2 * n - (n + s)) * a ^ (n + s)) +
      (∑ s ∈ Icc 1 n,
        t ^ ((n - s).choose 2) * qbin t (2 * n) (n - s) * (t ^ n) ^ (2 * n - (n - s)) * a ^ (n - s)) := by
    let F : ℕ → R := fun r => t ^ (r.choose 2) * qbin t (2 * n) r * (t ^ n) ^ (2 * n - r) * a ^ r
    change ∑ r ∈ range (2 * n + 1), F r =
      F n + (∑ s ∈ Icc 1 n, F (n + s)) + (∑ s ∈ Icc 1 n, F (n - s))
    have hU : range (2 * n + 1) = ({n} ∪ (Icc 1 n).image (fun s => n + s)) ∪ (Icc 1 n).image (fun s => n - s) := by
      ext r
      simp only [mem_range, mem_union, mem_singleton, mem_image, mem_Icc]
      constructor
      · intro hr
        rcases lt_trichotomy r n with hlt | rfl | hgt
        · exact Or.inr ⟨n - r, ⟨by omega, by omega⟩, by omega⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨r - n, ⟨by omega, by omega⟩, by omega⟩)
      · rintro ((rfl | ⟨s, ⟨h1, h2⟩, rfl⟩) | ⟨s, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hD1 : Disjoint ({n} : Finset ℕ) ((Icc 1 n).image (fun s => n + s)) := by
      rw [Finset.disjoint_singleton_left, mem_image]
      rintro ⟨s, hs, heq⟩
      have := (mem_Icc.mp hs).1
      omega
    have hD2 : Disjoint ({n} ∪ (Icc 1 n).image (fun s => n + s)) ((Icc 1 n).image (fun s => n - s)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨s2, hs2, rfl⟩ := mem_image.mp hr2
      have h12 := (mem_Icc.mp hs2).1
      have h22 := (mem_Icc.mp hs2).2
      rcases mem_union.mp hr1 with hr | hr
      · rw [mem_singleton] at hr; omega
      · obtain ⟨s1, hs1, heq⟩ := mem_image.mp hr
        have h11 := (mem_Icc.mp hs1).1
        omega
    rw [hU, sum_union hD2, sum_union hD1, sum_singleton]
    congr 1
    · congr 1
      refine Finset.sum_image fun s1 _ s2 _ h => by omega
    · refine Finset.sum_image fun s1 hs1 s2 hs2 h => ?_
      have := (mem_Icc.mp hs1).2
      have := (mem_Icc.mp hs2).2
      omega
  rw [hsplit, mul_add, mul_add, mul_sum, mul_sum]
  congr 1
  · congr 1
    · dsimp only [fac]
      rw [show 2 * n - n = n by omega, ← pow_mul, pow_add]
      ring
    · refine sum_congr rfl fun s hs => ?_
      have hsn : s ≤ n := (mem_Icc.mp hs).2
      have hexp := choose_two_add_sub n s hsn
      dsimp only [fac]
      rw [show 2 * n - (n + s) = n - s by omega, ← pow_mul, pow_add a n s]
      calc
        t ^ ((n + s).choose 2) * qbin t (2 * n) (n + s) * t ^ (n * (n - s)) * (a ^ n * a ^ s)
            = (t ^ ((n + s).choose 2) * t ^ (n * (n - s))) * qbin t (2 * n) (n + s) * a ^ n * a ^ s := by ring
        _ = t ^ (n * n + n.choose 2 + s.choose 2) * qbin t (2 * n) (n + s) * a ^ n * a ^ s := by
              rw [← pow_add, hexp]
        _ = a ^ n * t ^ (n * n + n.choose 2) * (qbin t (2 * n) (n + s) * (t ^ (s.choose 2) * a ^ s)) := by
              rw [pow_add]; ring
  · refine sum_congr rfl fun s hs => ?_
    have hsn : s ≤ n := (mem_Icc.mp hs).2
    have hexp := choose_two_sub_add n s hsn
    have hle : s ≤ n * (n + s) := by nlinarith
    dsimp only [fac]
    rw [show 2 * n - (n - s) = n + s by omega, ← pow_mul]
    have ht_split : t ^ (n * (n + s)) = t ^ (n * (n + s) - s) * (a ^ s * b ^ s) := by
      rw [← mul_pow, hab, ← pow_add, Nat.sub_add_cancel hle]
    have ha_merge : a ^ s * a ^ (n - s) = a ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hsn]
    calc
      t ^ ((n - s).choose 2) * qbin t (2 * n) (n - s) * t ^ (n * (n + s)) * a ^ (n - s)
          = (t ^ ((n - s).choose 2) * t ^ (n * (n + s) - s)) * (a ^ s * a ^ (n - s)) *
              qbin t (2 * n) (n - s) * b ^ s := by
            rw [ht_split]; ring
      _ = t ^ (n * n + n.choose 2 + s.choose 2) * a ^ n * qbin t (2 * n) (n - s) * b ^ s := by
            rw [← pow_add, hexp, ha_merge]
      _ = a ^ n * t ^ (n * n + n.choose 2) * (qbin t (2 * n) (n - s) * (t ^ (s.choose 2) * b ^ s)) := by
            rw [pow_add]; ring

private lemma finite_jacobi_ps (c d n : ℕ) :
    let t : PS := X ^ (c + d)
    (∏ j ∈ range n, (1 + (X : PS) ^ ((c + d) * j + c))) *
      (∏ j ∈ range n, (1 + (X : PS) ^ ((c + d) * j + d))) =
      qbin t (2 * n) n +
        ∑ s ∈ Icc 1 n, qbin t (2 * n) (n + s) * (X : PS) ^ ((c + d) * s.choose 2 + c * s) +
        ∑ s ∈ Icc 1 n, qbin t (2 * n) (n - s) * (X : PS) ^ ((c + d) * s.choose 2 + d * s) := by
  intro t
  have hring := finite_jacobi_ring ((X : PS) ^ c) ((X : PS) ^ d) n
  have hmul : (X : PS) ^ c * (X : PS) ^ d = t := by dsimp only [t]; rw [← pow_add]
  have hfac_ne : ((X : PS) ^ c) ^ n * ((X : PS) ^ c * (X : PS) ^ d) ^ (n * n + n.choose 2) ≠ 0 := by
    rw [hmul]
    dsimp only [t]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact pow_ne_zero _ PowerSeries.X_ne_zero
  have hcancel := mul_left_cancel₀ hfac_ne hring
  rw [hmul] at hcancel
  have hL1 : (∏ j ∈ range n, (1 + (X : PS) ^ ((c + d) * j + c))) =
      ∏ j ∈ range n, (1 + (X : PS) ^ c * t ^ j) := by
    refine prod_congr rfl fun j _ => ?_
    dsimp only [t]
    rw [← pow_mul, ← pow_add, add_comm ((c + d) * j) c]
  have hL2 : (∏ j ∈ range n, (1 + (X : PS) ^ ((c + d) * j + d))) =
      ∏ j ∈ range n, (1 + (X : PS) ^ d * t ^ j) := by
    refine prod_congr rfl fun j _ => ?_
    dsimp only [t]
    rw [← pow_mul, ← pow_add, add_comm ((c + d) * j) d]
  have hR1 : (∑ s ∈ Icc 1 n, qbin t (2 * n) (n + s) * (X : PS) ^ ((c + d) * s.choose 2 + c * s)) =
      ∑ s ∈ Icc 1 n, qbin t (2 * n) (n + s) * (t ^ s.choose 2 * ((X : PS) ^ c) ^ s) := by
    refine sum_congr rfl fun s _ => ?_
    dsimp only [t]
    rw [← pow_mul, ← pow_mul, ← pow_add]
  have hR2 : (∑ s ∈ Icc 1 n, qbin t (2 * n) (n - s) * (X : PS) ^ ((c + d) * s.choose 2 + d * s)) =
      ∑ s ∈ Icc 1 n, qbin t (2 * n) (n - s) * (t ^ s.choose 2 * ((X : PS) ^ d) ^ s) := by
    refine sum_congr rfl fun s _ => ?_
    dsimp only [t]
    rw [← pow_mul, ← pow_mul, ← pow_add]
  rw [hL1, hL2, hR1, hR2]
  exact hcancel

/-- Truncated q-Pochhammer product in PowerSeries (ZMod 2). -/
private noncomputable def P_M (M c a : ℕ) : PS :=
  ∏ j ∈ range (M + 1), (1 + (X : PS) ^ (a * j + c))

/-- Truncated theta sum in PowerSeries (ZMod 2). -/
private noncomputable def J_M (M c d : ℕ) : PS :=
  1 + (∑ s ∈ Icc 1 M, (X : PS) ^ ((c + d) * s.choose 2 + c * s)) +
    (∑ s ∈ Icc 1 M, (X : PS) ^ ((c + d) * s.choose 2 + d * s))

private lemma constantCoeff_P_M (M c a : ℕ) (hc : 0 < c) : constantCoeff (P_M M c a) = 1 := by
  dsimp only [P_M]
  rw [map_prod]
  refine prod_eq_one fun j _ => ?_
  have hne : a * j + c ≠ 0 := by omega
  simp only [map_add, map_one, map_pow, constantCoeff_X, zero_pow hne, add_zero]

private lemma isUnit_mk_P_M (M c a : ℕ) (hc : 0 < c) : IsUnit (π M (P_M M c a)) :=
  mk_isUnit_of_constantCoeff_one M (P_M M c a) (constantCoeff_P_M M c a hc)

private lemma mk_prod_trunc (M c a k : ℕ) (ha : 0 < a) (hc : 0 < c) (hk : M + 1 ≤ k) :
    π M (∏ j ∈ range k, (1 + (X : PS) ^ (a * j + c))) = π M (P_M M c a) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [prod_range_succ, map_mul, ih, map_add, map_one,
      mk_X_pow_eq_zero M (a * k + c) (by nlinarith), add_zero, mul_one]

private lemma qfac_eq_prod_add (a k : ℕ) :
    qfac ((X : PS) ^ a) k = ∏ j ∈ range k, (1 + (X : PS) ^ (a * j + a)) := by
  dsimp only [qfac]
  refine prod_congr rfl fun j _ => ?_
  rw [ps_sub_eq_add, ← pow_mul, mul_add, mul_one]

private lemma jacobi_triple_mod (M c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    π M (P_M M c (c + d) * P_M M d (c + d) * P_M M (c + d) (c + d)) = π M (J_M M c d) := by
  let n := 2 * M + 2
  let t : PS := X ^ (c + d)
  let Pcd := P_M M (c + d) (c + d)
  have hunit : IsUnit (π M Pcd) := isUnit_mk_P_M M (c + d) (c + d) (by omega)
  have hqfac_eq : ∀ k, M + 1 ≤ k → π M (qfac t k) = π M Pcd := by
    intro k hk
    dsimp only [t, Pcd]
    rw [qfac_eq_prod_add]
    exact mk_prod_trunc M (c + d) (c + d) k (by omega) (by omega) hk
  have hqbin_mul : ∀ r, M + 1 ≤ r → r + (M + 1) ≤ 2 * n →
      π M Pcd * π M (qbin t (2 * n) r) = 1 := by
    intro r hr1 hr2
    have hmul := congrArg (π M) (qfac_mul_qbin t (2 * n) r (by omega))
    simp only [map_mul] at hmul
    rw [hqfac_eq r hr1, hqfac_eq (2 * n - r) (by omega), hqfac_eq (2 * n) (by omega)] at hmul
    apply hunit.mul_left_cancel
    rw [mul_one, ← mul_assoc]
    exact hmul
  have hfin := congrArg (π M) (finite_jacobi_ps c d n)
  have hL1 : π M (∏ j ∈ range n, (1 + (X : PS) ^ ((c + d) * j + c))) = π M (P_M M c (c + d)) :=
    mk_prod_trunc M c (c + d) n (by omega) hc (by omega)
  have hL2 : π M (∏ j ∈ range n, (1 + (X : PS) ^ ((c + d) * j + d))) = π M (P_M M d (c + d)) :=
    mk_prod_trunc M d (c + d) n (by omega) hd (by omega)
  rw [map_mul, hL1, hL2] at hfin
  calc
    π M (P_M M c (c + d) * P_M M d (c + d) * P_M M (c + d) (c + d))
        = π M Pcd * (π M (P_M M c (c + d)) * π M (P_M M d (c + d))) := by
          simp only [map_mul, Pcd]; ring
    _ = π M Pcd * π M (qbin t (2 * n) n +
          (∑ s ∈ Icc 1 n, qbin t (2 * n) (n + s) * (X : PS) ^ ((c + d) * s.choose 2 + c * s)) +
          (∑ s ∈ Icc 1 n, qbin t (2 * n) (n - s) * (X : PS) ^ ((c + d) * s.choose 2 + d * s))) := by
          rw [hfin]
    _ = π M Pcd * π M (qbin t (2 * n) n) +
        (∑ s ∈ Icc 1 n,
          (π M Pcd * π M (qbin t (2 * n) (n + s))) * π M ((X : PS) ^ ((c + d) * s.choose 2 + c * s))) +
        (∑ s ∈ Icc 1 n,
          (π M Pcd * π M (qbin t (2 * n) (n - s))) * π M ((X : PS) ^ ((c + d) * s.choose 2 + d * s))) := by
          simp only [map_add, map_sum, map_mul, mul_add, mul_sum, mul_assoc]
    _ = 1 +
        (∑ s ∈ Icc 1 M, π M ((X : PS) ^ ((c + d) * s.choose 2 + c * s))) +
        (∑ s ∈ Icc 1 M, π M ((X : PS) ^ ((c + d) * s.choose 2 + d * s))) := by
          rw [hqbin_mul n (by omega) (by omega)]
          congr 1
          · congr 1
            rw [← sum_subset (Finset.Icc_subset_Icc_right (by omega : M ≤ n))]
            · refine sum_congr rfl fun s hs => ?_
              have hsM : s ≤ M := (mem_Icc.mp hs).2
              rw [hqbin_mul (n + s) (by omega) (by omega), one_mul]
            · intro s hs hnot
              have h1 := (mem_Icc.mp hs).1
              have hgt : M + 1 ≤ s := by
                simp only [mem_Icc] at hnot
                omega
              rw [mk_X_pow_eq_zero M _ (by nlinarith), mul_zero]
          · rw [← sum_subset (Finset.Icc_subset_Icc_right (by omega : M ≤ n))]
            · refine sum_congr rfl fun s hs => ?_
              have hsM : s ≤ M := (mem_Icc.mp hs).2
              rw [hqbin_mul (n - s) (by omega) (by omega), one_mul]
            · intro s hs hnot
              have h1 := (mem_Icc.mp hs).1
              have hgt : M + 1 ≤ s := by
                simp only [mem_Icc] at hnot
                omega
              rw [mk_X_pow_eq_zero M _ (by nlinarith), mul_zero]
    _ = π M (J_M M c d) := by
          dsimp only [J_M]
          simp only [map_add, map_one, map_sum]

/-! ### Section 2: Gordon-Hirschhorn even-part identity in PowerSeries (ZMod 2) -/

private lemma prod_split_mod (M d a c : ℕ) (hd : 0 < d) (ha : 0 < a) (hc : 0 < c) :
    π M (P_M M c a) = π M (∏ r ∈ range d, P_M M (c + r * a) (d * a)) := by
  have h1 : π M (P_M M c a) = π M (∏ j ∈ range (d * (M + 1)), (1 + (X : PS) ^ (a * j + c))) :=
    (mk_prod_trunc M c a (d * (M + 1)) ha hc (Nat.le_mul_of_pos_left (M + 1) hd)).symm
  rw [h1]
  congr 1
  have hbij :
      (∏ j ∈ range (d * (M + 1)), (1 + (X : PS) ^ (a * j + c))) =
        ∏ p ∈ range d ×ˢ range (M + 1), (1 + (X : PS) ^ (a * (d * p.2 + p.1) + c)) := by
    symm
    refine Finset.prod_nbij (fun p => d * p.2 + p.1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hr, hk⟩ := mem_product.mp hp
      rw [mem_range] at hr hk ⊢
      nlinarith
    · intro p1 hp1 p2 hp2 heq
      obtain ⟨hr1, _⟩ := mem_product.mp hp1
      obtain ⟨hr2, _⟩ := mem_product.mp hp2
      rw [mem_range] at hr1 hr2
      have hdiv : p1.2 = p2.2 := by
        have h1 := congrArg (· / d) heq
        simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, add_zero] at h1
        exact h1
      have hmod : p1.1 = p2.1 := by
        have h1 := congrArg (· % d) heq
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1
        exact h1
      exact Prod.ext hmod hdiv
    · intro j hj
      rw [Finset.mem_coe, mem_range] at hj
      refine ⟨(j % d, j / d), Finset.mem_coe.mpr (mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt j hd),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hj))⟩), ?_⟩
      exact Nat.div_add_mod j d
    · intro p _
      rfl
  rw [hbij, Finset.prod_product]
  refine prod_congr rfl fun r _ => ?_
  dsimp only [P_M]
  refine prod_congr rfl fun k _ => ?_
  congr 2
  ring

private lemma P_M_sq (M c a : ℕ) : (P_M M c a) ^ 2 = P_M M (2 * c) (2 * a) := by
  dsimp only [P_M]
  rw [← Finset.prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [ps_add_sq, one_pow, ← pow_mul]
  congr 2
  ring

private noncomputable def evenPart (f : PS) : PS :=
  PowerSeries.mk fun k => if Even k then coeff k f else 0

private def isEvenSeries (f : PS) : Prop :=
  ∀ k, ¬ Even k → coeff k f = 0

private lemma coeff_evenPart (f : PS) (k : ℕ) :
    coeff k (evenPart f) = if Even k then coeff k f else 0 := by
  simp [evenPart]

private lemma isEvenSeries_one : isEvenSeries (1 : PS) := by
  intro k hk
  rw [coeff_one, if_neg]
  rintro rfl
  exact hk ⟨0, rfl⟩

private lemma isEvenSeries_one_add_X_pow (e : ℕ) (he : Even e) :
    isEvenSeries (1 + (X : PS) ^ e) := by
  intro k hk
  rw [map_add, isEvenSeries_one k hk, zero_add, coeff_X_pow, if_neg]
  rintro rfl
  exact hk he

private lemma isEvenSeries_mul {f g : PS} (hf : isEvenSeries f) (hg : isEvenSeries g) :
    isEvenSeries (f * g) := by
  intro k hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  refine sum_eq_zero fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases hiE : Even i
  · have hki : ¬ Even (k - i) := by
      intro hkiE
      obtain ⟨a, rfl⟩ := hiE
      obtain ⟨b, hb⟩ := hkiE
      exact hk ⟨a + b, by omega⟩
    rw [hg (k - i) hki, mul_zero]
  · rw [hf i hiE, zero_mul]

private lemma isEvenSeries_P_M (M c a : ℕ) (hc : Even c) (ha : Even a) :
    isEvenSeries (P_M M c a) := by
  dsimp only [P_M]
  have hgen : ∀ s : Finset ℕ, isEvenSeries (∏ j ∈ s, (1 + (X : PS) ^ (a * j + c))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isEvenSeries_one
    | insert j s hj ih =>
      rw [prod_insert hj]
      refine isEvenSeries_mul (isEvenSeries_one_add_X_pow _ ?_) ih
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨c', rfl⟩ := hc
      exact ⟨a' * j + c', by ring⟩
  exact hgen (range (M + 1))

private lemma evenPart_mul_of_isEvenSeries (f g : PS) (hg : isEvenSeries g) :
    evenPart (f * g) = evenPart f * g := by
  ext k
  rw [coeff_evenPart, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  split_ifs with hk
  · rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (evenPart f) * coeff j g)]
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [coeff_evenPart]
    split_ifs with hiE
    · rfl
    · have hki : ¬ Even (k - i) := by
        intro hkiE
        obtain ⟨a, rfl⟩ := hk
        obtain ⟨b, hb⟩ := hkiE
        exact hiE ⟨a - b, by omega⟩
      rw [hg (k - i) hki, mul_zero, zero_mul]
  · symm
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (evenPart f) * coeff j g)]
    refine sum_eq_zero fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [coeff_evenPart]
    split_ifs with hiE
    · have hki : ¬ Even (k - i) := by
        intro hkiE
        obtain ⟨a, rfl⟩ := hiE
        obtain ⟨b, hb⟩ := hkiE
        exact hk ⟨a + b, by omega⟩
      rw [hg (k - i) hki, mul_zero]
    · rw [zero_mul]

private lemma mk_evenPart_congr (M : ℕ) {f g : PS} (h : π M f = π M g) :
    π M (evenPart f) = π M (evenPart g) := by
  rw [mk_eq_iff] at h ⊢
  intro n hn
  rw [coeff_evenPart, coeff_evenPart]
  split_ifs
  · exact h n hn
  · rfl

private lemma even_ten_choose_add_three (s : ℕ) : Even (10 * s.choose 2 + 3 * s) ↔ Even s := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - 5 * s.choose 2 - s, ?_⟩
    have h2 : 3 * s % 2 = 0 := by omega
    omega
  · rintro ⟨m, rfl⟩
    exact ⟨5 * (m + m).choose 2 + 3 * m, by ring⟩

private lemma even_ten_choose_add_seven (s : ℕ) : Even (10 * s.choose 2 + 7 * s) ↔ Even s := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - 5 * s.choose 2 - 3 * s, ?_⟩
    omega
  · rintro ⟨m, rfl⟩
    exact ⟨5 * (m + m).choose 2 + 7 * m, by ring⟩

private lemma ten_choose_two_mul_two (m : ℕ) :
    10 * (2 * m).choose 2 + 3 * (2 * m) = 2 * (20 * m.choose 2 + 8 * m) ∧
    10 * (2 * m).choose 2 + 7 * (2 * m) = 2 * (20 * m.choose 2 + 12 * m) := by
  have h1 := twice (2 * m)
  have h2 := twice m
  constructor <;> nlinarith

private lemma mk_evenPart_J37 (M : ℕ) :
    π M (evenPart (J_M M 3 7)) = π M ((J_M M 8 12) ^ 2) := by
  rw [mk_eq_iff]
  intro k hk
  rw [coeff_evenPart]
  dsimp only [J_M]
  rw [ps_add_sq, ps_add_sq, one_pow, ps_sum_sq, ps_sum_sq]
  simp only [map_add, coeff_one, map_sum, ← pow_mul, coeff_X_pow]
  have hterm : ∀ (c1 c2 : ℕ),
      (∀ s, Even (10 * s.choose 2 + c1 * s) ↔ Even s) →
      (∀ m, 10 * (2 * m).choose 2 + c1 * (2 * m) = 2 * (20 * m.choose 2 + c2 * m)) →
      1 ≤ c2 →
      (if Even k then ∑ s ∈ Icc 1 M, if k = 10 * s.choose 2 + c1 * s then (1 : ZMod 2) else 0 else 0) =
      ∑ m ∈ Icc 1 M, if k = (20 * m.choose 2 + c2 * m) * 2 then (1 : ZMod 2) else 0 := by
    intro c1 c2 hev hform hc2
    split_ifs with hkE
    · let E := (Icc 1 M).filter (fun s => Even s)
      have hsub :
          (∑ s ∈ Icc 1 M, if k = 10 * s.choose 2 + c1 * s then (1 : ZMod 2) else 0) =
            ∑ s ∈ E, if k = 10 * s.choose 2 + c1 * s then (1 : ZMod 2) else 0 := by
        symm
        refine sum_subset (filter_subset _ _) fun s hs hnot => ?_
        rw [if_neg]
        intro heq
        apply hnot
        refine mem_filter.mpr ⟨hs, (hev s).mp ?_⟩
        rwa [← heq]
      rw [hsub]
      let T := (Icc 1 M).filter (fun m => 2 * m ≤ M)
      have hsub2 :
          (∑ m ∈ Icc 1 M, if k = (20 * m.choose 2 + c2 * m) * 2 then (1 : ZMod 2) else 0) =
            ∑ m ∈ T, if k = (20 * m.choose 2 + c2 * m) * 2 then (1 : ZMod 2) else 0 := by
        symm
        refine sum_subset (filter_subset _ _) fun m hm hnot => ?_
        rw [if_neg]
        have hgt : M < 2 * m := by
          simp only [T, mem_filter, hm, true_and, not_le] at hnot
          exact hnot
        have : M < (20 * m.choose 2 + c2 * m) * 2 := by nlinarith
        omega
      rw [hsub2]
      refine Finset.sum_nbij (fun s => s / 2) ?_ ?_ ?_ ?_
      · intro s hs
        obtain ⟨hsI, hsE⟩ := mem_filter.mp hs
        obtain ⟨h1, h2⟩ := mem_Icc.mp hsI
        obtain ⟨m, rfl⟩ := hsE
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s1 hs1 s2 hs2 hdiv
        obtain ⟨m1, rfl⟩ := (mem_filter.mp hs1).2
        obtain ⟨m2, rfl⟩ := (mem_filter.mp hs2).2
        dsimp only at hdiv
        omega
      · intro m hm
        obtain ⟨hmI, hm2⟩ := mem_filter.mp hm
        obtain ⟨h1, _⟩ := mem_Icc.mp hmI
        refine ⟨2 * m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hm2⟩, ⟨m, by omega⟩⟩, ?_⟩
        dsimp only
        omega
      · intro s hs
        obtain ⟨m, rfl⟩ := (mem_filter.mp hs).2
        have hdiv : (m + m) / 2 = m := by omega
        rw [hdiv, show m + m = 2 * m by omega, hform m, mul_comm 2]
    · symm
      refine sum_eq_zero fun m _ => ?_
      rw [if_neg]
      intro heq
      exact hkE ⟨20 * m.choose 2 + c2 * m, by omega⟩
  have h1 := hterm 3 8 even_ten_choose_add_three (fun m => (ten_choose_two_mul_two m).1) (by omega)
  have h2 := hterm 7 12 even_ten_choose_add_seven (fun m => (ten_choose_two_mul_two m).2) (by omega)
  have h0 : (if Even k then if k = 0 then (1 : ZMod 2) else 0 else 0) =
      if k = 0 then (1 : ZMod 2) else 0 := by
    by_cases hkE : Even k
    · simp [hkE]
    · have hk0 : k ≠ 0 := fun h => hkE (h ▸ ⟨0, rfl⟩)
      simp [hkE, hk0]
  have h37 : 3 + 7 = 10 := rfl
  have h812 : 8 + 12 = 20 := rfl
  rw [h37, h812]
  by_cases hkE : Even k
  · simp only [hkE, ↓reduceIte] at h1 h2 ⊢
    rw [h1, h2]
  · simp only [hkE, ↓reduceIte] at h0 h1 h2 ⊢
    rw [← h0, ← h1, ← h2, add_zero, add_zero]

private lemma Q_eq_coeff_J14 (M N : ℕ) (hNM : N ≤ M) :
    (∑ i ∈ range (N + 1),
      ((if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) -
       (if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then (1 : ZMod 2) else 0))) =
    coeff N (J_M M 1 4) := by
  dsimp only [J_M]
  simp only [map_add, coeff_one, map_sum, coeff_X_pow]
  have hsub_to_add :
      (∑ i ∈ range (N + 1),
        ((if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) -
         (if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then (1 : ZMod 2) else 0))) =
      (∑ i ∈ range (N + 1), if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) +
      (∑ i ∈ range (N + 1), if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then (1 : ZMod 2) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, zmod2_neg]
  rw [hsub_to_add]
  have hpart4 :
      (∑ i ∈ range (N + 1), if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) =
        (if N = 0 then 1 else 0) +
          ∑ s ∈ Icc 1 M, if N = 5 * s.choose 2 + 4 * s then (1 : ZMod 2) else 0 := by
    have hExt :
        (∑ i ∈ range (N + 1), if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) =
          ∑ i ∈ range (M + 1), if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0 := by
      refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
      rw [mem_range] at hi
      rw [if_neg (by omega)]
    rw [hExt, sum_range_succ']
    simp only [Nat.choose_zero_succ, mul_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; dsimp only at h; omega
    · intro s hs; obtain ⟨h1, h2⟩ := mem_Icc.mp hs; exact ⟨s - 1, mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro i _; rfl
  have hpart1 :
      (∑ i ∈ range (N + 1), if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then (1 : ZMod 2) else 0) =
        ∑ s ∈ Icc 1 M, if N = 5 * s.choose 2 + 1 * s then (1 : ZMod 2) else 0 := by
    have hM1 :
        (∑ i ∈ range (N + 1), if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then (1 : ZMod 2) else 0) =
          ∑ i ∈ range M, if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then (1 : ZMod 2) else 0 := by
      by_cases hlt : N < M
      · refine sum_subset (range_mono (by omega)) fun i _ hi => ?_
        rw [mem_range] at hi
        rw [if_neg (by omega)]
      · have hEq : N = M := by omega
        subst hEq
        rw [sum_range_succ, if_neg (by omega), add_zero]
    rw [hM1]
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; dsimp only at h; omega
    · intro s hs; obtain ⟨h1, h2⟩ := mem_Icc.mp hs; exact ⟨s - 1, mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro i _
      have hch : (i + 1).choose 2 = i.choose 2 + i := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hch, show 5 * i.choose 2 + 4 * i + (2 * i + 1) = 5 * (i.choose 2 + i) + 1 * (i + 1) by omega]
  have h14 : 1 + 4 = 5 := rfl
  rw [h14, hpart4, hpart1]
  ring

private lemma mk_P11_eq_pentagonal (M : ℕ) :
    π M (P_M M 1 1) = π M (pentagonalSeries (ZMod 2)) := by
  have heul := eulerCut (ZMod 2) M
  have h1 : π M (pentagonalSeries (ZMod 2)) =
      π M (∏ i ∈ range M, (1 - (X : PS) ^ (i + 1))) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr heul)
  rw [h1]
  have h2 : (∏ i ∈ range M, (1 - (X : PS) ^ (i + 1))) =
      ∏ i ∈ range M, (1 + (X : PS) ^ (1 * i + 1)) := by
    refine prod_congr rfl fun i _ => ?_
    rw [ps_sub_eq_add, one_mul]
  rw [h2]
  dsimp only [P_M]
  rw [prod_range_succ, map_mul, map_add, map_one,
    mk_X_pow_eq_zero M (1 * M + 1) (by omega), add_zero, mul_one]

private lemma mk_B_mul_P11 (b : ℕ → ZMod 2)
    (hb : ∀ N : ℕ,
      (∑ k ∈ range (N + 1), if k ∈ Set.range pentagonal then b (N - k) else 0) =
        ∑ i ∈ range (N + 1),
          ((if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) -
           (if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then 1 else 0)))
    (M : ℕ) :
    π M (PowerSeries.mk b * P_M M 1 1) = π M (J_M M 1 4) := by
  rw [map_mul, mk_P11_eq_pentagonal, ← map_mul, mk_eq_iff]
  intro N hNM
  rw [← Q_eq_coeff_J14 M N hNM, ← hb N, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (pentagonalSeries (ZMod 2)) * coeff j (PowerSeries.mk b))]
  refine sum_congr rfl fun k _ => ?_
  rw [pentCoeff, coeff_mk]
  split_ifs <;> simp

private lemma mk_evenPart_B (b : ℕ → ZMod 2)
    (hb : ∀ N : ℕ,
      (∑ k ∈ range (N + 1), if k ∈ Set.range pentagonal then b (N - k) else 0) =
        ∑ i ∈ range (N + 1),
          ((if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) -
           (if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then 1 else 0)))
    (M : ℕ) :
    π M (evenPart (PowerSeries.mk b)) = π M (P_M M 2 2 * J_M M 8 12) := by
  let B : PS := PowerSeries.mk b
  have hBP : π M B * π M (P_M M 1 1) = π M (J_M M 1 4) := by
    rw [← map_mul]; exact mk_B_mul_P11 b hb M
  -- Step 1: B * P(2,5) * P(3,5) = 1
  have hsplit5 : π M (P_M M 1 1) =
      π M (P_M M 1 5) * π M (P_M M 2 5) * π M (P_M M 3 5) * π M (P_M M 4 5) * π M (P_M M 5 5) := by
    have h := prod_split_mod M 5 1 1 (by omega) (by omega) (by omega)
    rw [h]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_mul]
  have hj14 : π M (P_M M 1 5) * π M (P_M M 4 5) * π M (P_M M 5 5) = π M (J_M M 1 4) := by
    simpa only [map_mul] using jacobi_triple_mod M 1 4 (by omega) (by omega)
  have hu145 : IsUnit (π M (P_M M 1 5) * π M (P_M M 4 5) * π M (P_M M 5 5)) :=
    ((isUnit_mk_P_M M 1 5 (by omega)).mul (isUnit_mk_P_M M 4 5 (by omega))).mul
      (isUnit_mk_P_M M 5 5 (by omega))
  have hB23 : π M B * (π M (P_M M 2 5) * π M (P_M M 3 5)) = 1 := by
    apply hu145.mul_left_cancel
    calc
      (π M (P_M M 1 5) * π M (P_M M 4 5) * π M (P_M M 5 5)) *
          (π M B * (π M (P_M M 2 5) * π M (P_M M 3 5)))
          = π M B * π M (P_M M 1 1) := by rw [hsplit5]; ring
      _ = π M (J_M M 1 4) := hBP
      _ = (π M (P_M M 1 5) * π M (P_M M 4 5) * π M (P_M M 5 5)) * 1 := by rw [mul_one, hj14]
  -- Step 2: split P(2,5) and P(3,5) mod 10, multiply by P(3,10)*P(7,10)*P(10,10)*P(4,20)*P(16,20)
  have hs2 : π M (P_M M 2 5) = π M (P_M M 2 10) * π M (P_M M 7 10) := by
    have h := prod_split_mod M 2 5 2 (by omega) (by omega) (by omega)
    rw [h]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_mul]
  have hs3 : π M (P_M M 3 5) = π M (P_M M 3 10) * π M (P_M M 8 10) := by
    have h := prod_split_mod M 2 5 3 (by omega) (by omega) (by omega)
    rw [h]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_mul]
  have hs2_20 : π M (P_M M 2 10) = π M (P_M M 2 20) * π M (P_M M 12 20) := by
    have h := prod_split_mod M 2 10 2 (by omega) (by omega) (by omega)
    rw [h]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_mul]
  have hs8_20 : π M (P_M M 8 10) = π M (P_M M 8 20) * π M (P_M M 18 20) := by
    have h := prod_split_mod M 2 10 8 (by omega) (by omega) (by omega)
    rw [h]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_mul]
  have hs10_20 : π M (P_M M 10 10) = π M (P_M M 10 20) * π M (P_M M 20 20) := by
    have h := prod_split_mod M 2 10 10 (by omega) (by omega) (by omega)
    rw [h]; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_mul]
  have hsq3 : π M (P_M M 3 10) * π M (P_M M 3 10) = π M (P_M M 6 20) := by
    rw [← sq, ← map_pow, P_M_sq]
  have hsq7 : π M (P_M M 7 10) * π M (P_M M 7 10) = π M (P_M M 14 20) := by
    rw [← sq, ← map_pow, P_M_sq]
  have hP22 : π M (P_M M 2 2) =
      π M (P_M M 2 20) * π M (P_M M 4 20) * π M (P_M M 6 20) * π M (P_M M 8 20) *
      π M (P_M M 10 20) * π M (P_M M 12 20) * π M (P_M M 14 20) * π M (P_M M 16 20) *
      π M (P_M M 18 20) * π M (P_M M 20 20) := by
    have h := prod_split_mod M 10 2 2 (by omega) (by omega) (by omega)
    rw [h]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_mul]
  have hj37 : π M (P_M M 3 10) * π M (P_M M 7 10) * π M (P_M M 10 10) = π M (J_M M 3 7) := by
    simpa only [map_mul] using jacobi_triple_mod M 3 7 (by omega) (by omega)
  have hB_P22 : π M (B * P_M M 2 2) = π M (J_M M 3 7 * (P_M M 4 20 * P_M M 16 20)) := by
    simp only [map_mul]
    calc
      π M B * π M (P_M M 2 2)
          = (π M B * (π M (P_M M 2 5) * π M (P_M M 3 5))) *
              (π M (P_M M 3 10) * π M (P_M M 7 10) * π M (P_M M 10 10)) *
              (π M (P_M M 4 20) * π M (P_M M 16 20)) := by
            rw [hs2, hs3, hP22]
            have h1 :
                π M (P_M M 2 10) * π M (P_M M 7 10) * (π M (P_M M 3 10) * π M (P_M M 8 10)) *
                  (π M (P_M M 3 10) * π M (P_M M 7 10) * π M (P_M M 10 10)) *
                  (π M (P_M M 4 20) * π M (P_M M 16 20)) =
                π M (P_M M 2 10) * π M (P_M M 8 10) * π M (P_M M 10 10) *
                  (π M (P_M M 3 10) * π M (P_M M 3 10)) *
                  (π M (P_M M 7 10) * π M (P_M M 7 10)) *
                  (π M (P_M M 4 20) * π M (P_M M 16 20)) := by ring
            rw [mul_assoc (π M B), mul_assoc (π M B), h1, hs2_20, hs8_20, hs10_20, hsq3, hsq7]
            ring
      _ = π M (J_M M 3 7) * (π M (P_M M 4 20) * π M (P_M M 16 20)) := by
            rw [hB23, one_mul, hj37]
  -- Step 3: Take evenPart of both sides!
  have hev_eq := mk_evenPart_congr M hB_P22
  have hE22 : isEvenSeries (P_M M 2 2) := isEvenSeries_P_M M 2 2 ⟨1, rfl⟩ ⟨1, rfl⟩
  have hE416 : isEvenSeries (P_M M 4 20 * P_M M 16 20) :=
    isEvenSeries_mul (isEvenSeries_P_M M 4 20 ⟨2, rfl⟩ ⟨10, rfl⟩)
      (isEvenSeries_P_M M 16 20 ⟨8, rfl⟩ ⟨10, rfl⟩)
  rw [evenPart_mul_of_isEvenSeries B _ hE22,
    evenPart_mul_of_isEvenSeries (J_M M 3 7) _ hE416,
    map_mul, map_mul, mk_evenPart_J37] at hev_eq
  -- Step 4: (J_M 8 12)^2 * P(4,20) * P(16,20) = P(2,2)^2 * J_M 8 12
  have hj812 : π M (P_M M 8 20) * π M (P_M M 12 20) * π M (P_M M 20 20) = π M (J_M M 8 12) := by
    simpa only [map_mul] using jacobi_triple_mod M 8 12 (by omega) (by omega)
  have hP44 : π M (P_M M 4 4) =
      π M (P_M M 4 20) * π M (P_M M 8 20) * π M (P_M M 12 20) *
      π M (P_M M 16 20) * π M (P_M M 20 20) := by
    have h := prod_split_mod M 5 4 4 (by omega) (by omega) (by omega)
    rw [h]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, map_mul]
  have hP22_sq : π M (P_M M 2 2) * π M (P_M M 2 2) = π M (P_M M 4 4) := by
    rw [← sq, ← map_pow, P_M_sq]
  have hRHS :
      π M ((J_M M 8 12) ^ 2) * π M (P_M M 4 20 * P_M M 16 20) =
        π M (P_M M 2 2) * (π M (P_M M 2 2) * π M (J_M M 8 12)) := by
    rw [sq, map_mul, map_mul]
    calc
      π M (J_M M 8 12) * π M (J_M M 8 12) * (π M (P_M M 4 20) * π M (P_M M 16 20))
          = (π M (P_M M 4 20) * π M (P_M M 8 20) * π M (P_M M 12 20) *
              π M (P_M M 16 20) * π M (P_M M 20 20)) * π M (J_M M 8 12) := by
            rw [← hj812]; ring
      _ = π M (P_M M 4 4) * π M (J_M M 8 12) := by rw [← hP44]
      _ = π M (P_M M 2 2) * (π M (P_M M 2 2) * π M (J_M M 8 12)) := by rw [← hP22_sq, mul_assoc]
  rw [hRHS] at hev_eq
  rw [map_mul]
  exact (isUnit_mk_P_M M 2 2 (by omega)).mul_left_cancel (by rw [mul_comm (π M (P_M M 2 2))]; exact hev_eq)

private lemma even_nonzero_repr (b : ℕ → ZMod 2)
    (hb : ∀ N : ℕ,
      (∑ k ∈ range (N + 1), if k ∈ Set.range pentagonal then b (N - k) else 0) =
        ∑ i ∈ range (N + 1),
          ((if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) -
           (if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then 1 else 0)))
    (n : ℕ) (hbn : b (2 * n) ≠ 0) :
    ∃ x y : ℤ, 5 * x ^ 2 + 6 * y ^ 2 = 120 * (n : ℤ) + 11 := by
  let M := 2 * n
  have heq := (mk_eq_iff M _ _).mp (mk_evenPart_B b hb M) (2 * n) le_rfl
  rw [coeff_evenPart, if_pos ⟨n, by omega⟩, coeff_mk] at heq
  rw [heq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (P_M M 2 2) * coeff j (J_M M 8 12))] at hbn
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hbn
  obtain ⟨hi1, hi2⟩ := mul_ne_zero_iff.mp hne
  have hi_le : i ≤ M := Nat.le_of_lt_succ (mem_range.mp hi)
  -- i is in the support of P_M M 2 2 = (P_M M 1 1)^2 ≡ (pentagonalSeries)^2
  have hP22_pent : π M (P_M M 2 2) = π M ((pentagonalSeries (ZMod 2)) ^ 2) := by
    have hsq : P_M M 2 2 = (P_M M 1 1) ^ 2 := (P_M_sq M 1 1).symm
    rw [hsq, map_pow, mk_P11_eq_pentagonal, ← map_pow]
  have hi_eq := (mk_eq_iff M _ _).mp hP22_pent i hi_le
  rw [hi_eq, ps_coeff_sq] at hi1
  have hi_even : Even i := by
    by_contra h
    exact hi1 (if_neg h)
  rw [if_pos hi_even] at hi1
  have hp_mem : i / 2 ∈ Set.range pentagonal := by
    by_contra hnot
    exact hi1 (coeff_pentagonalSeries_eq_zero _ hnot)
  obtain ⟨r, hr⟩ := hp_mem
  -- j := 2*n - i is in the support of J_M M 8 12
  let j := 2 * n - i
  have hj_repr : ∃ s : ℤ, (j : ℤ) = 10 * s ^ 2 + 2 * s := by
    dsimp only [J_M] at hi2
    simp only [map_add, coeff_one, map_sum, coeff_X_pow] at hi2
    change (if j = 0 then (1 : ZMod 2) else 0) +
      (∑ s ∈ Icc 1 M, if j = 20 * s.choose 2 + 8 * s then (1 : ZMod 2) else 0) +
      (∑ s ∈ Icc 1 M, if j = 20 * s.choose 2 + 12 * s then (1 : ZMod 2) else 0) ≠ 0 at hi2
    by_cases h0 : j = 0
    · exact ⟨0, by simp [h0]⟩
    · rw [if_neg h0, zero_add] at hi2
      by_cases hs1 : (∑ s ∈ Icc 1 M, if j = 20 * s.choose 2 + 8 * s then (1 : ZMod 2) else 0) ≠ 0
      · obtain ⟨s, _, hsne⟩ := exists_ne_zero_of_sum_ne_zero hs1
        have hjs : j = 20 * s.choose 2 + 8 * s := by
          by_contra hne'
          exact hsne (if_neg hne')
        refine ⟨-(s : ℤ), ?_⟩
        have ht : 2 * (s.choose 2 : ℤ) + (s : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast twice s
        have hjz : (j : ℤ) = 20 * (s.choose 2 : ℤ) + 8 * (s : ℤ) := by exact_mod_cast hjs
        nlinarith
      · push Not at hs1
        rw [hs1, zero_add] at hi2
        obtain ⟨s, _, hsne⟩ := exists_ne_zero_of_sum_ne_zero hi2
        have hjs : j = 20 * s.choose 2 + 12 * s := by
          by_contra hne'
          exact hsne (if_neg hne')
        refine ⟨(s : ℤ), ?_⟩
        have ht : 2 * (s.choose 2 : ℤ) + (s : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast twice s
        have hjz : (j : ℤ) = 20 * (s.choose 2 : ℤ) + 12 * (s : ℤ) := by exact_mod_cast hjs
        nlinarith
  obtain ⟨s, hs⟩ := hj_repr
  have hi_pent : (i : ℤ) = 2 * (pentagonal r : ℤ) := by
    obtain ⟨m, rfl⟩ := hi_even
    have hm : m + m = 2 * pentagonal r := by omega
    exact_mod_cast hm
  have hp_r := two_mul_natCast_pentagonal r
  have hij : (i : ℤ) + (j : ℤ) = 2 * (n : ℤ) := by
    dsimp only [j]
    have : i + (2 * n - i) = 2 * n := by omega
    exact_mod_cast this
  refine ⟨6 * r - 1, 10 * s + 1, ?_⟩
  nlinarith

/-! ### Section 3: Quadratic nonresidue obstruction for primes p ≡ 7 (mod 120) -/

private lemma legendreSym_neg30 (p : ℕ) [Fact p.Prime] (hmod : p % 120 = 7) :
    legendreSym p (-30) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : p % 2 = 1 := by omega
  have h4 : p % 4 = 3 := by omega
  have h8 : p % 8 = 7 := by omega
  have h3 : p % 3 = 1 := by omega
  have h5 : p % 5 = 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four h4]
  have htwo : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, h2, h8]
    norm_num
  have hthree : legendreSym p 3 = -1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hqr := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) h4 (by decide)
    have h3p : legendreSym 3 (p : ℤ) = 1 := by
      rw [legendreSym.mod 3 (p : ℤ), show (p : ℤ) % (3 : ℕ) = (1 : ℤ) by omega, legendreSym.at_one]
    push_cast at hqr
    linarith
  have hfive : legendreSym p 5 = -1 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2
    have h5p : legendreSym 5 (p : ℤ) = -1 := by
      rw [legendreSym.mod 5 (p : ℤ), show (p : ℤ) % (5 : ℕ) = (2 : ℤ) by omega,
        legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    push_cast at hqr
    linarith
  calc
    legendreSym p (-30) = legendreSym p ((-1) * 2 * 3 * 5) := by norm_num
    _ = legendreSym p (-1) * legendreSym p 2 * legendreSym p 3 * legendreSym p 5 := by
      rw [legendreSym.mul, legendreSym.mul, legendreSym.mul]
    _ = -1 := by rw [hneg1, htwo, hthree, hfive]; norm_num

private lemma dvd_sq_of_repr {p : ℕ} (hp : p.Prime) (hmod : p % 120 = 7)
    {x y : ℤ} {M : ℕ} (hM : 5 * x ^ 2 + 6 * y ^ 2 = M) (hdvd : p ∣ M) : p ^ 2 ∣ M := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg : legendreSym p (-30) = -1 := legendreSym_neg30 p hmod
  have hM' : (p : ℤ) ∣ (5 * x) ^ 2 - (-30) * y ^ 2 := by
    have h1 : (p : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
    have h2 : (5 * x) ^ 2 - (-30) * y ^ 2 = 5 * (M : ℤ) := by linarith
    rw [h2]
    exact dvd_mul_of_dvd_right h1 5
  obtain ⟨h5x, hy⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg hM'
  have hp_not_5 : ¬ (p : ℤ) ∣ 5 := by
    intro h
    have h' : p ∣ 5 := Int.natCast_dvd_natCast.mp h
    have hle : p ≤ 5 := Nat.le_of_dvd (by decide) h'
    omega
  have hx : (p : ℤ) ∣ x :=
    ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h5x).resolve_left hp_not_5
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  have hMsq : ((p ^ 2 : ℕ) : ℤ) ∣ (M : ℤ) := by
    refine ⟨5 * u ^ 2 + 6 * v ^ 2, ?_⟩
    push_cast
    rw [← hM, hu, hv]
    ring
  exact Int.natCast_dvd_natCast.mp hMsq

/-! ### Section 4: Divergence of ∑_{p ≡ 7 (mod 120)} 1 / p -/

private lemma geom_half_sum_le (K : ℕ) : ∑ j ∈ range K, ((2 : ℝ)⁻¹) ^ j ≤ 2 := by
  have h := geom_sum_eq (show (2 : ℝ)⁻¹ ≠ 1 by norm_num) K
  rw [h, show (2 : ℝ)⁻¹ - 1 = -(2 : ℝ)⁻¹ by norm_num, div_neg, div_inv_eq_mul]
  have hpow : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ K := by positivity
  linarith

private lemma u_mul_exp_neg_le_four_div {u : ℝ} (hu : 0 < u) :
    u * Real.exp (-u) ≤ 4 / u := by
  have h1 : u / 2 + 1 ≤ Real.exp (u / 2) := Real.add_one_le_exp (u / 2)
  have h2 : u / 2 ≤ Real.exp (u / 2) := by linarith
  have h3 : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h4] at h3
  rw [Real.exp_neg, le_div_iff₀ hu]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  rw [mul_assoc, mul_comm (Real.exp u)⁻¹, ← mul_assoc, mul_inv_le_iff₀ hexp_pos]
  nlinarith

private lemma sum_dyadic_exp_le (L : ℝ) (hL : 0 < L) (K : ℕ) :
    ∑ k ∈ range K, ((2 : ℝ)⁻¹ ^ k * L) * Real.exp (-((2 : ℝ)⁻¹ ^ k * L)) ≤ 10 := by
  let u : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k * L
  let f : ℕ → ℝ := fun k => u k * Real.exp (-(u k))
  let A := (range K).filter (fun k => u k ≤ 1)
  let B := (range K).filter (fun k => 1 < u k)
  have hpart : ∑ k ∈ range K, f k = (∑ k ∈ A, f k) + (∑ k ∈ B, f k) := by
    have := Finset.sum_filter_add_sum_filter_not (range K) (fun k => u k ≤ 1) f
    rw [← this]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [B, mem_filter, not_le]
  rw [hpart]
  have hA : ∑ k ∈ A, f k ≤ 2 := by
    by_cases hAe : A.Nonempty
    · let k0 := A.min' hAe
      have hk0_mem : k0 ∈ A := Finset.min'_mem A hAe
      have hk0_le : u k0 ≤ 1 := (mem_filter.mp hk0_mem).2
      have hterm : ∀ k ∈ A, f k ≤ ((2 : ℝ)⁻¹) ^ (k - k0) := by
        intro k hk
        have hge : k0 ≤ k := Finset.min'_le A k hk
        have hexp1 : Real.exp (-(u k)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp only [u]; positivity))
        have hu_pos : 0 ≤ u k := by dsimp only [u]; positivity
        calc
          f k = u k * Real.exp (-(u k)) := rfl
          _ ≤ u k * 1 := mul_le_mul_of_nonneg_left hexp1 hu_pos
          _ = ((2 : ℝ)⁻¹) ^ (k - k0) * u k0 := by
            dsimp only [u]
            rw [mul_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hge]
          _ ≤ ((2 : ℝ)⁻¹) ^ (k - k0) * 1 :=
            mul_le_mul_of_nonneg_left hk0_le (by positivity)
          _ = ((2 : ℝ)⁻¹) ^ (k - k0) := mul_one _
      calc
        ∑ k ∈ A, f k ≤ ∑ k ∈ A, ((2 : ℝ)⁻¹) ^ (k - k0) := sum_le_sum hterm
        _ = ∑ j ∈ A.image (fun k => k - k0), ((2 : ℝ)⁻¹) ^ j := by
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          have h1 : k0 ≤ a := Finset.min'_le A a ha
          have h2 : k0 ≤ b := Finset.min'_le A b hb
          omega
        _ ≤ ∑ j ∈ range K, ((2 : ℝ)⁻¹) ^ j := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
          have hkK : k < K := mem_range.mp (mem_filter.mp hk).1
          exact mem_range.mpr (by omega)
        _ ≤ 2 := geom_half_sum_le K
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAe, sum_empty]
      norm_num
  have hB : ∑ k ∈ B, f k ≤ 8 := by
    by_cases hBe : B.Nonempty
    · let k1 := B.max' hBe
      have hk1_mem : k1 ∈ B := Finset.max'_mem B hBe
      have hk1_gt : 1 < u k1 := (mem_filter.mp hk1_mem).2
      have hterm : ∀ k ∈ B, f k ≤ 4 * ((2 : ℝ)⁻¹) ^ (k1 - k) := by
        intro k hk
        have hle : k ≤ k1 := Finset.le_max' B k hk
        have hu_pos : 0 < u k := by dsimp only [u]; positivity
        have hrel : u k * ((2 : ℝ)⁻¹) ^ (k1 - k) = u k1 := by
          dsimp only [u]
          rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hle]
        have h1 : f k ≤ 4 / u k := u_mul_exp_neg_le_four_div hu_pos
        have h2 : 4 / u k ≤ 4 * ((2 : ℝ)⁻¹) ^ (k1 - k) := by
          rw [div_le_iff₀ hu_pos, mul_assoc, mul_comm (((2 : ℝ)⁻¹) ^ (k1 - k)), hrel]
          linarith
        exact h1.trans h2
      calc
        ∑ k ∈ B, f k ≤ ∑ k ∈ B, 4 * ((2 : ℝ)⁻¹) ^ (k1 - k) := sum_le_sum hterm
        _ = 4 * ∑ k ∈ B, ((2 : ℝ)⁻¹) ^ (k1 - k) := by rw [← mul_sum]
        _ = 4 * ∑ j ∈ B.image (fun k => k1 - k), ((2 : ℝ)⁻¹) ^ j := by
          congr 1
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          have h1 : a ≤ k1 := Finset.le_max' B a ha
          have h2 : b ≤ k1 := Finset.le_max' B b hb
          omega
        _ ≤ 4 * ∑ j ∈ range K, ((2 : ℝ)⁻¹) ^ j := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro j hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
          have hk1K : k1 < K := mem_range.mp (mem_filter.mp hk1_mem).1
          exact mem_range.mpr (by omega)
        _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le K) (by norm_num)
        _ = 8 := by norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBe, sum_empty]
      norm_num
  linarith

private lemma not_summable_inv_prime_modEq_7 :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ n % 120 = 7 then (n : ℝ)⁻¹ else 0) := by
  intro hS
  let a : ZMod 120 := (7 : ℕ)
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime 7 120).mpr (by decide)
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound (q := 120) ha
  have hnonp := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 120) a
  let D : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  let B : ℝ := ∑' n : ℕ, if n.Prime ∧ n % 120 = 7 then (n : ℝ)⁻¹ else 0
  have hmod_iff : ∀ n : ℕ, (n : ZMod 120) = a ↔ n % 120 = 7 := by
    intro n
    dsimp only [a]
    rw [ZMod.natCast_eq_natCast_iff']
  -- Prime term for any x > 1
  let g : ℝ → ℕ → ℝ := fun x n =>
    if n.Prime ∧ n % 120 = 7 then Real.log n / (n : ℝ) ^ x else 0
  have hg_eq : ∀ (x : ℝ) (n : ℕ),
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x = g x n := by
    intro x n
    dsimp only [g, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator]
    by_cases hp : n.Prime
    · by_cases hm : (n : ZMod 120) = a
      · have hm' : n % 120 = 7 := (hmod_iff n).mp hm
        simp [hp, hm, hm', ArithmeticFunction.vonMangoldt_apply_prime hp]
      · have hm' : ¬ n % 120 = 7 := fun h => hm ((hmod_iff n).mpr h)
        simp [hp, hm, hm']
    · simp [hp]
  have hlow : ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 →
      (((120 : ℕ).totient : ℝ)⁻¹) / (x - 1) - (C + D) ≤ ∑' n, g x n := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hsum_all : Summable (fun n : ℕ =>
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt <|
          by exact_mod_cast hx1
    have hsum_np : Summable (fun n : ℕ =>
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum_all
      · split_ifs
        · simp
        · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity)
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        split_ifs
        · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
        · exact le_rfl
    have hsum_p : Summable (g x) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum_all
      · rw [← hg_eq x n]
        split_ifs
        · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity)
        · simp
      · rw [← hg_eq x n]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
    have hsplit : (∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) =
        (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x) +
        (∑' n : ℕ, g x n) := by
      rw [← hsum_np.tsum_add hsum_p]
      refine tsum_congr fun n => ?_
      rw [← hg_eq x n, ← add_div]
      split_ifs <;> simp
    have hnp_le :
        (∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x) ≤ D := by
      refine hsum_np.tsum_le_tsum (fun n => ?_) hnonp
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · refine div_le_div_of_nonneg_left ?_ (by positivity) ?_
        · split_ifs
          · exact le_rfl
          · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
        · conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx1.le
    have hCx := hC hx
    linarith
  have hsum_g : ∀ k : ℕ, Summable (fun n : ℕ => ((2 : ℝ)⁻¹) ^ k * g (1 + ((2 : ℝ)⁻¹) ^ k) n) := by
    intro k
    have hx1 : (1 : ℝ) < 1 + ((2 : ℝ)⁻¹) ^ k := by
      linarith [show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k by positivity]
    have hsum_all : Summable (fun n : ℕ =>
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + ((2 : ℝ)⁻¹) ^ k)) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt <|
          by exact_mod_cast hx1
    have hsum_p : Summable (g (1 + ((2 : ℝ)⁻¹) ^ k)) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum_all
      · rw [← hg_eq]
        split_ifs
        · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity)
        · simp
      · rw [← hg_eq]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        split_ifs
        · exact le_rfl
        · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
    exact hsum_p.mul_left _
  have hbound : ∀ K : ℕ,
      (K : ℝ) * (((120 : ℕ).totient : ℝ)⁻¹) - 2 * |C + D| ≤ 10 * B := by
    intro K
    have hstep : ∀ k ∈ range K,
        (((120 : ℕ).totient : ℝ)⁻¹) - |C + D| * ((2 : ℝ)⁻¹) ^ k ≤
          ∑' n, ((2 : ℝ)⁻¹) ^ k * g (1 + ((2 : ℝ)⁻¹) ^ k) n := by
      intro k _
      have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k := by positivity
      have hle1 : ((2 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hx : 1 + ((2 : ℝ)⁻¹) ^ k ∈ Set.Ioc 1 2 := ⟨by linarith, by linarith⟩
      have hl := hlow hx
      rw [add_sub_cancel_left] at hl
      have hmul := mul_le_mul_of_nonneg_left hl hpos.le
      rw [mul_sub, mul_div_cancel₀ _ hpos.ne', ← tsum_mul_left] at hmul
      have habs : (C + D) ≤ |C + D| := le_abs_self _
      have hmul_abs : ((2 : ℝ)⁻¹) ^ k * (C + D) ≤ |C + D| * ((2 : ℝ)⁻¹) ^ k := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right habs hpos.le
      linarith
    have hLHS :
        (K : ℝ) * (((120 : ℕ).totient : ℝ)⁻¹) - 2 * |C + D| ≤
          ∑ k ∈ range K, ∑' n, ((2 : ℝ)⁻¹) ^ k * g (1 + ((2 : ℝ)⁻¹) ^ k) n := by
      have h1 := sum_le_sum hstep
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h1
      have h2 := geom_half_sum_le K
      have h3 : |C + D| * ∑ k ∈ range K, ((2 : ℝ)⁻¹) ^ k ≤ 2 * |C + D| := by
        nlinarith [abs_nonneg (C + D)]
      linarith
    have hRHS :
        (∑ k ∈ range K, ∑' n, ((2 : ℝ)⁻¹) ^ k * g (1 + ((2 : ℝ)⁻¹) ^ k) n) ≤ 10 * B := by
      rw [← Summable.tsum_finsetSum (fun k _ => hsum_g k)]
      have hsum_comb : Summable (fun n : ℕ =>
          ∑ k ∈ range K, ((2 : ℝ)⁻¹) ^ k * g (1 + ((2 : ℝ)⁻¹) ^ k) n) :=
        summable_sum fun k _ => hsum_g k
      have h10B : 10 * B = ∑' n : ℕ, 10 * (if n.Prime ∧ n % 120 = 7 then (n : ℝ)⁻¹ else 0) := by
        rw [tsum_mul_left]
      rw [h10B]
      refine hsum_comb.tsum_le_tsum (fun n => ?_) (hS.mul_left 10)
      by_cases hn : n.Prime ∧ n % 120 = 7
      · rw [if_pos hn]
        have hn2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.one_lt
        have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn2
        have hrewrite :
            (∑ k ∈ range K, ((2 : ℝ)⁻¹) ^ k * g (1 + ((2 : ℝ)⁻¹) ^ k) n) =
              (n : ℝ)⁻¹ * ∑ k ∈ range K,
                (((2 : ℝ)⁻¹) ^ k * Real.log n) * Real.exp (-(((2 : ℝ)⁻¹) ^ k * Real.log n)) := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          dsimp only [g]
          rw [if_pos hn, Real.rpow_add hn0, Real.rpow_one, Real.rpow_def_of_pos hn0,
            Real.exp_neg, div_eq_mul_inv, mul_inv, mul_comm (Real.log (n : ℝ)) (((2 : ℝ)⁻¹) ^ k)]
          ring
        rw [hrewrite, mul_comm (10 : ℝ)]
        exact mul_le_mul_of_nonneg_left (sum_dyadic_exp_le (Real.log n) hlog_pos K) (by positivity)
      · rw [if_neg hn, mul_zero]
        have hzero : ∀ k ∈ range K, ((2 : ℝ)⁻¹) ^ k * g (1 + ((2 : ℝ)⁻¹) ^ k) n = 0 := by
          intro k _
          dsimp only [g]
          rw [if_neg hn, mul_zero]
        rw [sum_eq_zero hzero]
    exact hLHS.trans hRHS
  have htot : 0 < (((120 : ℕ).totient : ℝ)⁻¹) := by
    have : 0 < (120 : ℕ).totient := Nat.totient_pos.mpr (by decide)
    positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((10 * B + 2 * |C + D|) / (((120 : ℕ).totient : ℝ)⁻¹))
  have hK' : 10 * B + 2 * |C + D| < (K : ℝ) * (((120 : ℕ).totient : ℝ)⁻¹) :=
    (div_lt_iff₀ htot).mp hK
  linarith [hbound K]

/-! ### Section 5: CRT sieve and density zero -/

private def bad (p n : ℕ) : Prop :=
  p ∣ 120 * n + 11 ∧ ¬ p ^ 2 ∣ 120 * n + 11

private lemma bad_iff_mod (p n : ℕ) : bad p n ↔ bad p (n % p ^ 2) := by
  have hdvd : p ^ 2 ∣ 120 * n + 11 ↔ p ^ 2 ∣ 120 * (n % p ^ 2) + 11 := by
    have hmod : (120 * n + 11) % p ^ 2 = (120 * (n % p ^ 2) + 11) % p ^ 2 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]
  have hdvd1 : p ∣ 120 * n + 11 ↔ p ∣ 120 * (n % p ^ 2) + 11 := by
    have hp : p ∣ p ^ 2 := dvd_pow_self p (by decide : 2 ≠ 0)
    have hmod : (120 * n + 11) % p = (120 * (n % p ^ 2) + 11) % p := by
      have h1 : (n % p ^ 2) % p = n % p := Nat.mod_mod_of_dvd n hp
      simp [Nat.add_mod, Nat.mul_mod, h1]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]
  dsimp only [bad]
  rw [hdvd, hdvd1]

private lemma card_good_single (p : ℕ) (hp : p.Prime) (hmod : p % 120 = 7) :
    ((range (p ^ 2)).filter (fun n => ¬ bad p n)).card = p ^ 2 - (p - 1) := by
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  have hcop : Nat.Coprime 120 (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h1 : p ∣ p % 120 := (Nat.dvd_mod_iff hd).mpr dvd_rfl
    rw [hmod] at h1
    have hle : p ≤ 7 := Nat.le_of_dvd (by decide) h1
    have hp7 : p = 7 := by omega
    subst hp7
    exact absurd hd (by decide)
  have hu : IsUnit (120 : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime 120 (p ^ 2)).mpr hcop
  let f : ZMod (p ^ 2) → ZMod (p ^ 2) := fun x => 120 * x + 11
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      dsimp only [f] at hxy
      have hsub : (120 : ZMod (p ^ 2)) * x = (120 : ZMod (p ^ 2)) * y := by
        exact add_right_cancel hxy
      exact hu.mul_left_cancel hsub
    · intro y
      obtain ⟨u, hu'⟩ := hu
      refine ⟨↑u⁻¹ * (y - 11), ?_⟩
      dsimp only [f]
      rw [← hu', ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  have hbad_cnt : ((range (p ^ 2)).filter (fun n => bad p n)).card = p - 1 := by
    let Bz := (Finset.univ : Finset (ZMod (p ^ 2))).filter (fun z => p ∣ z.val ∧ z.val ≠ 0)
    have hbij1 : ((range (p ^ 2)).filter (fun n => bad p n)).card = Bz.card := by
      refine Finset.card_bij (fun n _ => f (n : ZMod (p ^ 2))) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hr, hb⟩ := mem_filter.mp hn
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hval : (f (n : ZMod (p ^ 2))).val = (120 * n + 11) % p ^ 2 := by
          dsimp only [f]
          have : (120 : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) + 11 = ((120 * n + 11 : ℕ) : ZMod (p ^ 2)) := by
            push_cast; rfl
          rw [this, ZMod.val_natCast]
        rw [hval]
        constructor
        · have hp_dvd : p ∣ p ^ 2 := dvd_pow_self p (by decide : 2 ≠ 0)
          exact (Nat.dvd_mod_iff hp_dvd).mpr hb.1
        · exact fun h0 => hb.2 (Nat.dvd_of_mod_eq_zero h0)
      · intro n1 hn1 n2 hn2 heq
        have hinj := hf_bij.1 heq
        have h1 : n1 < p ^ 2 := mem_range.mp (mem_filter.mp hn1).1
        have h2 : n2 < p ^ 2 := mem_range.mp (mem_filter.mp hn2).1
        have hval := congrArg ZMod.val hinj
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
        exact hval
      · intro z hz
        obtain ⟨n0, hn0⟩ := hf_bij.2 z
        refine ⟨n0.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt n0), ?_⟩, ?_⟩
        · have hcast : f (n0.val : ZMod (p ^ 2)) = z := by
            rw [ZMod.natCast_zmod_val]; exact hn0
          have hval : z.val = (120 * n0.val + 11) % p ^ 2 := by
            rw [← hcast]
            dsimp only [f]
            have : (120 : ZMod (p ^ 2)) * (n0.val : ZMod (p ^ 2)) + 11 =
                ((120 * n0.val + 11 : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
            rw [this, ZMod.val_natCast]
          obtain ⟨hd1, hd2⟩ := (mem_filter.mp hz).2
          rw [hval] at hd1 hd2
          constructor
          · have hp_dvd : p ∣ p ^ 2 := dvd_pow_self p (by decide : 2 ≠ 0)
            exact (Nat.dvd_mod_iff hp_dvd).mp hd1
          · intro hdiv
            exact hd2 (Nat.mod_eq_zero_of_dvd hdiv)
        · rw [ZMod.natCast_zmod_val]; exact hn0
    have hBz : Bz.card = p - 1 := by
      have hbij2 : Bz.card = (Icc 1 (p - 1)).card := by
        refine Finset.card_bij (fun z _ => z.val / p) ?_ ?_ ?_
        · intro z hz
          obtain ⟨hd1, hd2⟩ := (mem_filter.mp hz).2
          have hlt : z.val < p ^ 2 := ZMod.val_lt z
          refine mem_Icc.mpr ⟨?_, ?_⟩
          · obtain ⟨k, hk⟩ := hd1
            have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact hd2 hk
            rw [hk, Nat.mul_div_right k hp_pos]
            omega
          · have : z.val / p < p := (Nat.div_lt_iff_lt_mul hp_pos).mpr (by rw [← sq]; exact hlt)
            omega
        · intro z1 hz1 z2 hz2 heq
          obtain ⟨hd1, _⟩ := (mem_filter.mp hz1).2
          obtain ⟨hd2, _⟩ := (mem_filter.mp hz2).2
          have hv : z1.val = z2.val := by
            rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, heq]
          exact ZMod.val_injective (p ^ 2) hv
        · intro k hk
          obtain ⟨h1, h2⟩ := mem_Icc.mp hk
          have hk_lt : k < p := by omega
          have hlt : k * p < p ^ 2 := by nlinarith
          refine ⟨(k * p : ℕ), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [ZMod.val_natCast_of_lt hlt]
            exact dvd_mul_left p k
          · rw [ZMod.val_natCast_of_lt hlt]
            nlinarith
          · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel k hp_pos]
      rw [hbij2, Nat.card_Icc]
      omega
    rw [hbij1, hBz]
  have htot := Finset.card_filter_add_card_filter_not (s := range (p ^ 2)) (p := fun n => bad p n)
  rw [card_range, hbad_cnt] at htot
  omega

private lemma card_good_mod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p % 120 = 7) :
    ((range (∏ p ∈ S, p ^ 2)).filter (fun n => ∀ p ∈ S, ¬ bad p n)).card =
      ∏ p ∈ S, (p ^ 2 - (p - 1)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := (hS p (mem_insert_self p S)).1
    have hpmod := (hS p (mem_insert_self p S)).2
    have hS' : ∀ q ∈ S, q.Prime ∧ q % 120 = 7 := fun q hq => hS q (mem_insert_of_mem hq)
    rw [prod_insert hpS, prod_insert hpS]
    let m := p ^ 2
    let M := ∏ q ∈ S, q ^ 2
    have hm_pos : 0 < m := pow_pos hp.pos 2
    have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (hS' q hq).1.pos 2
    have hcop : m.Coprime M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqP := (hS' q hq).1
      have hne : p ≠ q := fun h => hpS (h ▸ hq)
      exact ((hp.coprime_iff_not_dvd.mpr fun h =>
        hne ((hqP.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)).pow_left 2).pow_right 2
    have : NeZero m := ⟨hm_pos.ne'⟩
    have : NeZero M := ⟨hM_pos.ne'⟩
    have : NeZero (m * M) := ⟨(Nat.mul_pos hm_pos hM_pos).ne'⟩
    let e : ZMod (m * M) ≃+* ZMod m × ZMod M := ZMod.chineseRemainder hcop
    let Gm := (range m).filter (fun n => ¬ bad p n)
    let GM := (range M).filter (fun n => ∀ q ∈ S, ¬ bad q n)
    have hcard_bij :
        ((range (m * M)).filter (fun n => ∀ q ∈ insert p S, ¬ bad q n)).card =
          (Gm ×ˢ GM).card := by
      refine Finset.card_bij (fun n _ => (n % m, n % M)) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hr, hgood⟩ := mem_filter.mp hn
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hm_pos), ?_⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hM_pos), ?_⟩⟩
        · exact fun hb => hgood p (mem_insert_self p S) ((bad_iff_mod p n).mpr hb)
        · intro q hq hb
          have hqM : q ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun r => r ^ 2) hq
          have hmod_q : (n % M) % q ^ 2 = n % q ^ 2 := Nat.mod_mod_of_dvd n hqM
          have hb' : bad q n := by
            rw [bad_iff_mod q n, ← hmod_q, ← bad_iff_mod q (n % M)]
            exact hb
          exact hgood q (mem_insert_of_mem hq) hb'
      · intro n1 hn1 n2 hn2 hpair
        have h1 : n1 < m * M := mem_range.mp (mem_filter.mp hn1).1
        have h2 : n2 < m * M := mem_range.mp (mem_filter.mp hn2).1
        simp only [Prod.mk.injEq] at hpair
        have he1 : e (n1 : ZMod (m * M)) = ((n1 : ZMod m), (n1 : ZMod M)) := by
          ext <;> simp [e, ZMod.chineseRemainder]
        have he2 : e (n2 : ZMod (m * M)) = ((n2 : ZMod m), (n2 : ZMod M)) := by
          ext <;> simp [e, ZMod.chineseRemainder]
        have hzm : (n1 : ZMod m) = (n2 : ZMod m) := (ZMod.natCast_eq_natCast_iff' n1 n2 m).mpr hpair.1
        have hzM : (n1 : ZMod M) = (n2 : ZMod M) := (ZMod.natCast_eq_natCast_iff' n1 n2 M).mpr hpair.2
        have hzeq : (n1 : ZMod (m * M)) = (n2 : ZMod (m * M)) :=
          e.injective (by rw [he1, he2, hzm, hzM])
        have hval := congrArg ZMod.val hzeq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
        exact hval
      · intro ab hab
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        obtain ⟨haR, haG⟩ := mem_filter.mp ha
        obtain ⟨hbR, hbG⟩ := mem_filter.mp hb
        have ha_lt : ab.1 < m := mem_range.mp haR
        have hb_lt : ab.2 < M := mem_range.mp hbR
        let z : ZMod (m * M) := e.symm ((ab.1 : ZMod m), (ab.2 : ZMod M))
        have hz_lt : z.val < m * M := ZMod.val_lt z
        have hez : e (z.val : ZMod (m * M)) = ((ab.1 : ZMod m), (ab.2 : ZMod M)) := by
          rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
        have hzm : z.val % m = ab.1 := by
          have h1 : (z.val : ZMod m) = (ab.1 : ZMod m) := by
            have := congrArg Prod.fst hez
            simpa [e, ZMod.chineseRemainder] using this
          have := (ZMod.natCast_eq_natCast_iff' z.val ab.1 m).mp h1
          rwa [Nat.mod_eq_of_lt ha_lt] at this
        have hzM : z.val % M = ab.2 := by
          have h1 : (z.val : ZMod M) = (ab.2 : ZMod M) := by
            have := congrArg Prod.snd hez
            simpa [e, ZMod.chineseRemainder] using this
          have := (ZMod.natCast_eq_natCast_iff' z.val ab.2 M).mp h1
          rwa [Nat.mod_eq_of_lt hb_lt] at this
        refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr hz_lt, ?_⟩, Prod.ext hzm hzM⟩
        intro q hq hbad
        rcases mem_insert.mp hq with rfl | hqS
        · rw [bad_iff_mod q z.val, hzm] at hbad
          exact haG hbad
        · have hqM : q ^ 2 ∣ M := Finset.dvd_prod_of_mem (fun r => r ^ 2) hqS
          have hmod_q : z.val % q ^ 2 = ab.2 % q ^ 2 := by
            rw [← hzM, Nat.mod_mod_of_dvd z.val hqM]
          have hbad' : bad q ab.2 := by
            rw [bad_iff_mod q ab.2, ← hmod_q, ← bad_iff_mod q z.val]
            exact hbad
          exact hbG q hqS hbad'
    rw [hcard_bij, card_product, card_good_single p hp hpmod, ih hS']

private lemma card_periodic_mul (L k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, P (n + L) ↔ P n) :
    ((range (k * L)).filter P).card = k * ((range L).filter P).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul]
    have hsplit :
        ((range (k * L + L)).filter P).card =
          ((range (k * L)).filter P).card +
            ((Ico (k * L) (k * L + L)).filter P).card := by
      have hu : range (k * L + L) = range (k * L) ∪ Ico (k * L) (k * L + L) := by
        ext x
        simp only [mem_range, mem_union, mem_Ico]
        omega
      have hd : Disjoint (range (k * L)) (Ico (k * L) (k * L + L)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [mem_range] at hx1
        rw [mem_Ico] at hx2
        omega
      rw [hu, filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
    have hshift : ∀ r, P (k * L + r) ↔ P r := by
      intro r
      clear hsplit ih
      induction k with
      | zero => simp
      | succ j ihj =>
        rw [Nat.succ_mul, add_right_comm, hP, ihj]
    have hblock : ((Ico (k * L) (k * L + L)).filter P).card = ((range L).filter P).card := by
      refine Finset.card_bij (fun x _ => x - k * L) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxI, hxP⟩ := mem_filter.mp hx
        obtain ⟨h1, h2⟩ := mem_Ico.mp hxI
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        rwa [← hshift (x - k * L), Nat.add_sub_cancel' h1]
      · intro x1 hx1 x2 hx2 heq
        have h1 := (mem_Ico.mp (mem_filter.mp hx1).1).1
        have h2 := (mem_Ico.mp (mem_filter.mp hx2).1).1
        omega
      · intro r hr
        obtain ⟨hrR, hrP⟩ := mem_filter.mp hr
        rw [mem_range] at hrR
        refine ⟨k * L + r, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
          (hshift r).mpr hrP⟩, by omega⟩
    rw [hsplit, ih, hblock, add_mul, one_mul]

private lemma tendsto_even_density_zero (b : ℕ → ZMod 2)
    (hb : ∀ N : ℕ,
      (∑ k ∈ range (N + 1), if k ∈ Set.range pentagonal then b (N - k) else 0) =
        ∑ i ∈ range (N + 1),
          ((if N = 5 * i.choose 2 + 4 * i then (1 : ZMod 2) else 0) -
           (if N = 5 * i.choose 2 + 4 * i + (2 * i + 1) then 1 else 0))) :
    Tendsto (fun M : ℕ =>
      (((range M).filter (fun n => b (2 * n) ≠ 0)).card : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Use divergence of ∑_{p ≡ 7 mod 120} 1/p to choose finite S with exp(-∑ (p-1)/p^2) < ε/2
  let f : ℕ → ℝ := fun n => if n.Prime ∧ n % 120 = 7 then (n : ℝ)⁻¹ else 0
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by
    dsimp only [f]
    split_ifs
    · positivity
    · exact le_rfl
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nn).mp not_summable_inv_prime_modEq_7
  let B : ℝ := 2 * max 0 (-Real.log (ε / 2)) + 2
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp htend B).exists
  let S := (range K).filter (fun p => p.Prime ∧ p % 120 = 7)
  have hS : ∀ p ∈ S, p.Prime ∧ p % 120 = 7 := fun p hp => (mem_filter.mp hp).2
  have hS_sum : B / 2 ≤ ∑ p ∈ S, ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) := by
    have h1 : B ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
      have hfilt : ∑ n ∈ range K, f n = ∑ p ∈ S, (p : ℝ)⁻¹ := by
        dsimp only [S, f]
        rw [← Finset.sum_filter]
      rw [← hfilt]
      exact hK
    have h2 : ∀ p ∈ S, (p : ℝ)⁻¹ / 2 ≤ ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) := by
      intro p hp
      have hp2 : 2 ≤ p := (hS p hp).1.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).1.pos
      have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hsub, Nat.cast_pow, sq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      nlinarith [inv_mul_cancel₀ hp_pos.ne']
    have h3 : (∑ p ∈ S, (p : ℝ)⁻¹) / 2 ≤ ∑ p ∈ S, ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      exact sum_le_sum h2
    linarith
  -- Step 2: Density bound for goodS
  let L : ℕ := ∏ p ∈ S, p ^ 2
  let C : ℕ := ∏ p ∈ S, (p ^ 2 - (p - 1))
  have hL_pos : 0 < L := Finset.prod_pos fun p hp => pow_pos (hS p hp).1.pos 2
  have hratio_lt : (C : ℝ) / (L : ℝ) < ε / 2 := by
    have hCL : (C : ℝ) / (L : ℝ) =
        ∏ p ∈ S, (1 - ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) := by
      dsimp only [C, L]
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hp2 : 2 ≤ p := (hS p hp).1.two_le
      have hle : p - 1 ≤ p ^ 2 := le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by decide : 2 ≠ 0) p)
      have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos (hS p hp).1.pos 2
      rw [Nat.cast_sub hle, sub_div, div_self hp2_pos.ne']
    rw [hCL]
    have hprod_le :
        (∏ p ∈ S, (1 - ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ))) ≤
          ∏ p ∈ S, Real.exp (-(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ))) := by
      refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
      · have hp2 : 2 ≤ p := (hS p hp).1.two_le
        have hle : p - 1 ≤ p ^ 2 := le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by decide : 2 ≠ 0) p)
        have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos (hS p hp).1.pos 2
        rw [sub_nonneg, div_le_one hp2_pos]
        exact_mod_cast hle
      · have := Real.add_one_le_exp (-(((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)))
        linarith
    rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod_le
    have hneg : -(∑ p ∈ S, ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)) < Real.log (ε / 2) := by
      have : max 0 (-Real.log (ε / 2)) < B / 2 := by dsimp only [B]; linarith
      have : -Real.log (ε / 2) < B / 2 := (le_max_right _ _).trans_lt this
      linarith
    calc
      (∏ p ∈ S, (1 - ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ)))
          ≤ Real.exp (-(∑ p ∈ S, ((p - 1 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ))) := hprod_le
      _ < Real.exp (Real.log (ε / 2)) := Real.exp_lt_exp.mpr hneg
      _ = ε / 2 := Real.exp_log (by linarith)
  -- Step 3: Choose N0 so C / N0 < ε / 2
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  refine ⟨max 1 N0, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hMN0 : N0 ≤ M := (le_max_right _ _).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hgood_sub :
      ((range M).filter (fun n => b (2 * n) ≠ 0)) ⊆
        (range ((M / L + 1) * L)).filter (fun n => ∀ p ∈ S, ¬ bad p n) := by
    intro n hn
    obtain ⟨hnR, hbn⟩ := mem_filter.mp hn
    rw [mem_range] at hnR
    have hlt : n < (M / L + 1) * L := by
      have := Nat.lt_div_mul_add (a := M) hL_pos
      nlinarith
    refine mem_filter.mpr ⟨mem_range.mpr hlt, fun p hp hbad => ?_⟩
    obtain ⟨x, y, hxy⟩ := even_nonzero_repr b hb n hbn
    have hsq := dvd_sq_of_repr (hS p hp).1 (hS p hp).2 hxy hbad.1
    exact hbad.2 hsq
  have hper : ∀ n, (∀ p ∈ S, ¬ bad p (n + L)) ↔ (∀ p ∈ S, ¬ bad p n) := by
    intro n
    refine forall₂_congr fun p hp => not_congr ?_
    have hpL : p ^ 2 ∣ L := Finset.dvd_prod_of_mem (fun q => q ^ 2) hp
    rw [bad_iff_mod p (n + L), bad_iff_mod p n, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hpL, add_zero, Nat.mod_mod]
  have hcard_le :
      (((range M).filter (fun n => b (2 * n) ≠ 0)).card : ℝ) ≤
        ((M / L : ℕ) : ℝ) * (C : ℝ) + (C : ℝ) := by
    have h1 := Finset.card_le_card hgood_sub
    have hper_eq := card_periodic_mul L (M / L + 1) (fun n => ∀ p ∈ S, ¬ bad p n) hper
    have hgood_eq := card_good_mod S hS
    have h1_nat : ((range M).filter (fun n => b (2 * n) ≠ 0)).card ≤ (M / L + 1) * C := by
      calc
        ((range M).filter (fun n => b (2 * n) ≠ 0)).card
            ≤ ((range ((M / L + 1) * L)).filter (fun n => ∀ p ∈ S, ¬ bad p n)).card := h1
        _ = (M / L + 1) * ((range L).filter (fun n => ∀ p ∈ S, ¬ bad p n)).card := hper_eq
        _ = (M / L + 1) * C := congrArg ((M / L + 1) * ·) hgood_eq
    have h1' : (((range M).filter (fun n => b (2 * n) ≠ 0)).card : ℝ) ≤
        (((M / L + 1) * C : ℕ) : ℝ) := by exact_mod_cast h1_nat
    push_cast at h1'
    linarith
  have hdiv_le : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hL_pos)]
    exact_mod_cast Nat.div_mul_le_self M L
  have hC_div : (C : ℝ) / (M : ℝ) < ε / 2 := by
    have h1 : (C : ℝ) / (ε / 2) < (M : ℝ) := hN0.trans_le (by exact_mod_cast hMN0)
    rw [div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp h1
    linarith
  have hmain_le :
      (((range M).filter (fun n => b (2 * n) ≠ 0)).card : ℝ) / (M : ℝ) ≤
        (C : ℝ) / (L : ℝ) + (C : ℝ) / (M : ℝ) := by
    rw [div_le_iff₀ hM_pos]
    have hmul1 : ((M / L : ℕ) : ℝ) * (C : ℝ) ≤ ((M : ℝ) / (L : ℝ)) * (C : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg C)
    have hLne : (L : ℝ) ≠ 0 := by exact_mod_cast hL_pos.ne'
    have hMne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hsimp : ((C : ℝ) / (L : ℝ) + (C : ℝ) / (M : ℝ)) * (M : ℝ) =
        ((M : ℝ) / (L : ℝ)) * (C : ℝ) + (C : ℝ) := by
      field_simp [hLne, hMne]
    rw [hsimp]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

end Arxiv200703664H1

theorem OMA.solution : OMA.R_arxiv_2007_03664_R1_H2_R2.H1 := by
  dsimp only [OMA.R_arxiv_2007_03664_R1_H2_R2.H1]
  intro b hb
  have hev := Arxiv200703664H1.tendsto_even_density_zero b hb
  have hshift : Filter.Tendsto (fun N : ℕ =>
      (2 : ℝ) * ((((Finset.range (N + 1)).filter (fun n => b (2 * n) ≠ 0)).card : ℝ) /
        ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h1 := hev.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul (2 : ℝ)
    simpa [mul_zero, Nat.cast_add, Nat.cast_one] using h2
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) hshift
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcard :
      ((Finset.range N).filter (fun i => b i ≠ 0 ∧ b (i + 1) ≠ 0)).card ≤
        2 * ((Finset.range (N + 1)).filter (fun n => b (2 * n) ≠ 0)).card := by
    let S := (Finset.range N).filter (fun i => b i ≠ 0 ∧ b (i + 1) ≠ 0)
    let T := (Finset.range (N + 1)).filter (fun n => b (2 * n) ≠ 0)
    let Se := S.filter (fun i => i % 2 = 0)
    let So := S.filter (fun i => i % 2 ≠ 0)
    have hSe : Se.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun i => i / 2) ?_ ?_
      · intro i hi
        obtain ⟨hiS, hiE⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiR, hbi, _⟩ := Finset.mem_filter.mp hiS
        rw [Finset.mem_range] at hiR
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
        dsimp only
        rwa [show 2 * (i / 2) = i by omega]
      · intro i hi j hj hij
        have hiE := (Finset.mem_filter.mp hi).2
        have hjE := (Finset.mem_filter.mp hj).2
        dsimp only at hij
        omega
    have hSo : So.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun i => (i + 1) / 2) ?_ ?_
      · intro i hi
        obtain ⟨hiS, hiO⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiR, _, hbi1⟩ := Finset.mem_filter.mp hiS
        rw [Finset.mem_range] at hiR
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
        dsimp only
        rwa [show 2 * ((i + 1) / 2) = i + 1 by omega]
      · intro i hi j hj hij
        have hiO := (Finset.mem_filter.mp hi).2
        have hjO := (Finset.mem_filter.mp hj).2
        dsimp only at hij
        omega
    have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => i % 2 = 0)
    change Se.card + So.card = S.card at hsum
    change S.card ≤ 2 * T.card
    omega
  exact_mod_cast hcard
