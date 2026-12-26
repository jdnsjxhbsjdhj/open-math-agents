import OMAStatements.S_generalized_tuza_conjecture_m_set_transversals

/-!
# A strict gap for m-set transversals

For k = 20000 r and m = 10000 r the complete k-uniform hypergraph on
40100 r vertices beats every pairwise m-intersecting family when
r ≥ 10^24. This refutes Conjecture 1.4 of Aharoni and Zerbib. The
example does not address the separate conjecture for triangles.

The cost exponent for intersecting families is controlled by the
tangent to the entropy rate at 1/2. We compare an edge-dependent
product measure to one with squared marginal probabilities. A second
branching construction gives a small family of cores before the greedy
covering argument, so the overhead is independent of the ground set.

For the complete hypergraph we use a positive sum of sign-vector
moments to bound the matching number, and a binomial double count
to lower-bound the cover number. The estimates are uniform in r.
-/

open OMA.S_generalized_tuza_conjecture_m_set_transversals
open Finset

namespace OMATuza

noncomputable def rate : ℝ := 3 * Real.log 2 - 3 / 2 * Real.log 3

def full (n k : ℕ) : Finset (Finset (Fin n)) := Finset.univ.powersetCard k

noncomputable def atomKL (p q : ℝ) : ℝ :=
  p * (Real.log p - Real.log q) + (1-p) * (Real.log (1-p) - Real.log (1-q))

noncomputable def slopeHalf : ℝ := Real.log 3 + 4 * Real.log (3/4)

theorem rate_bounds : 0 ≤ rate ∧ rate ≤ 1 ∧ slopeHalf ≤ 0 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hr : rate = 3 / 2 * Real.log (4 / 3) := by
    unfold rate
    rw [Real.log_div (by norm_num) (by norm_num), h4]
    ring
  have hs : slopeHalf = Real.log (3 * (3/4)^4) := by
    unfold slopeHalf
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [hr, hs]
  refine ⟨mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)), ?_,
    Real.log_nonpos (by norm_num) (by norm_num)⟩
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num)]

/-- Information cost per expected vertex at marginal frequency x. -/
noncomputable def tzRateFun (x : ℝ) : ℝ :=
  Real.binEntropy (x*x) / x - Real.binEntropy x

noncomputable def tzRateSlope (x : ℝ) : ℝ :=
  Real.log ((1+x)/x) + Real.log (1-x*x)/(x*x)

theorem tzRateDeriv {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt tzRateFun (tzRateSlope x) x := by
  have hu : x*x < 1 := by nlinarith
  have hpos : 0 < x*x := mul_pos h0 h0
  have dx := hasDerivAt_id' x
  have dh := Real.hasDerivAt_binEntropy hpos.ne' hu.ne
  have dg := Real.hasDerivAt_binEntropy h0.ne' h1.ne
  have hf := ((dh.comp (h := fun y : ℝ => y*y) x (dx.mul dx)).div dx h0.ne').sub dg
  have he : tzRateSlope x =
      (((Real.log (1-x*x)-Real.log (x*x))*(1*x+x*1))*x -
        Real.binEntropy (x*x)*1)/x^2 - (Real.log (1-x)-Real.log x) := by
    unfold tzRateSlope Real.binEntropy
    rw [Real.log_div (by positivity) h0.ne', Real.log_inv, Real.log_inv,
      Real.log_mul h0.ne' h0.ne',
      show 1-x*x = (1-x)*(1+x) by ring,
      Real.log_mul (sub_pos.mpr h1).ne' (by positivity)]
    field_simp
    ring
  rw [he]
  exact hf

/-- In the derivative, log ((1+x)/x) decreases directly. The other term
is minus the secant slope of log between 1 and 1-x². -/
theorem tzRateSlope_anti {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    tzRateSlope y ≤ tzRateSlope x := by
  have hy0 := hx.trans hxy
  have hx2 : 0 < x*x := mul_pos hx hx
  have hxy2 : x*x < y*y := by nlinarith
  have hy2 : y*y < 1 := by nlinarith
  apply add_le_add
  · apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hy0 hx]
    linarith
  · have h := strictConcaveOn_log_Ioi.secant_strict_mono
      (a := (1:ℝ)) (x := 1 - y*y) (y := 1 - x*x)
      (show (0:ℝ) < 1 by norm_num) (by exact sub_pos.mpr hy2)
      (by exact sub_pos.mpr (hxy2.trans hy2))
      (by linarith) (by linarith) (by linarith)
    rw [Real.log_one, sub_zero, sub_zero, show 1-x*x-1 = -(x*x) by ring,
      show 1-y*y-1 = -(y*y) by ring, div_neg, div_neg, neg_lt_neg_iff] at h
    exact h.le

theorem tzRate_half : tzRateFun (1/2) = rate ∧ tzRateSlope (1/2) = slopeHalf := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  constructor
  · unfold tzRateFun Real.binEntropy rate
    rw [show 1/2*(1/2:ℝ) = 1/4 by norm_num,
      show 1-(1/4:ℝ) = 3/4 by norm_num, show 1-(1/2:ℝ) = 1/2 by norm_num]
    simp only [Real.log_inv, Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
      Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
      Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0), Real.log_one, h4]
    ring
  · unfold tzRateSlope slopeHalf
    rw [show (1+1/2)/(1/2:ℝ) = 3 by norm_num,
      show 1/2*(1/2:ℝ) = 1/4 by norm_num, show 1-(1/4:ℝ) = 3/4 by norm_num]
    ring

theorem tzRate_secant {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Set.Ioo a b, tzRateSlope c = (tzRateFun b - tzRateFun a) / (b - a) := by
  apply exists_hasDerivAt_eq_slope tzRateFun tzRateSlope hab
  · intro x hx
    have hx0 := ha.trans_le hx.1
    unfold tzRateFun
    apply ContinuousAt.continuousWithinAt
    exact ((Real.binEntropy_continuous.continuousAt.comp
      (continuousAt_id.mul continuousAt_id)).div continuousAt_id hx0.ne').sub
        Real.binEntropy_continuous.continuousAt
  · exact fun x hx => tzRateDeriv (ha.trans hx.1) (hx.2.trans_le hb)

theorem tzRate_tangent {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    tzRateFun p ≤ rate + slopeHalf * (p - 1/2) := by
  have hp' : (0:ℝ) < 1/2 := by norm_num
  have h1' : (1:ℝ)/2 < 1 := by norm_num
  rw [← tzRate_half.1, ← tzRate_half.2]
  rcases lt_trichotomy p (1/2) with h|h|h
  · obtain ⟨c,hc,hcd⟩ := tzRate_secant hp h h1'.le
    have he := tzRateSlope_anti (hp.trans hc.1) hc.2 h1'
    rw [hcd, le_div_iff₀ (sub_pos.mpr h)] at he
    linarith
  · simp [h]
  · obtain ⟨c,hc,hcd⟩ := tzRate_secant hp' h h1
    have he := tzRateSlope_anti hp' hc.1 (hc.2.trans_le h1)
    rw [hcd, div_le_iff₀ (sub_pos.mpr h)] at he
    linarith

/-- Tangency at 1/2 gives a bound whose total correction has the correct
sign whenever the sum of squared frequencies is at least half their sum. -/
theorem info_le (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    p * atomKL p (p*p) + (1-p) * atomKL 0 (p*p) ≤
      p * rate + slopeHalf * (p*p - p/2) := by
  rcases hp.1.eq_or_lt with h|h
  · rw [← h]
    simp [atomKL]
  have he : p * atomKL p (p*p) + (1-p) * atomKL 0 (p*p) = p * tzRateFun p := by
    unfold atomKL tzRateFun Real.binEntropy
    simp only [Real.log_inv, Real.log_zero, sub_zero, Real.log_one]
    rw [mul_sub p ( _ / p), mul_div_cancel₀ _ h.ne']
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (tzRate_tangent h hp.2) h.le).trans_eq (by ring)


abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def Bias {n : ℕ} (p : Fin n → ℝ) : Prop := ∀ i, p i ∈ Set.Icc (0 : ℝ) 1

noncomputable def freq {n : ℕ} (H : Family n) (i : Fin n) : ℝ :=
  ((H.filter (fun e => i ∈ e)).card : ℝ) / H.card

noncomputable def localP {n : ℕ} (p : Fin n → ℝ) (e : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ e then p i else 0

noncomputable def squareP {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : ℝ := p i * p i

noncomputable def mass {n : ℕ} (p : Fin n → ℝ) (a : Finset (Fin n)) : ℝ :=
  ∏ i : Fin n, if i ∈ a then p i else 1 - p i

def largePart {n : ℕ} (r : ℕ) (e a : Finset (Fin n)) : Prop :=
  a ⊆ e ∧ 10000*r ≤ a.card + r / 100

instance lpDec {n : ℕ} (r : ℕ) (e a : Finset (Fin n)) : Decidable (largePart r e a) := by
  unfold largePart
  infer_instance

noncomputable def probPart {n : ℕ} (r : ℕ) (e : Finset (Fin n)) (p : Fin n → ℝ) : ℝ :=
  ∑ a : Finset (Fin n), if largePart r e a then mass p a else 0

noncomputable def relTerm (p q : ℝ) : ℝ := p * (Real.log p - Real.log q)

noncomputable def relSum {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ a : Finset (Fin n), relTerm (mass p a) (mass q a)

theorem mass_factor {n : ℕ} (x y : Fin n → ℝ) :
    (∑ a : Finset (Fin n), ∏ i : Fin n, if i ∈ a then x i else y i) =
      ∏ i : Fin n, (x i + y i) := by
  rw [Finset.prod_add x y, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_ite x y, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sdiff_eq_filter]

theorem coreA_mass_subset {n : ℕ} (p : Fin n → ℝ) (s : Finset (Fin n)) :
    (∑ a : Finset (Fin n), if s ⊆ a then mass p a else 0) = ∏ i ∈ s, p i := by
  -- A missing element of s makes the corresponding product vanish.
  let y := fun i => if i ∈ s then 0 else 1 - p i
  calc
    _ = ∑ a : Finset (Fin n), ∏ i : Fin n, if i ∈ a then p i else y i := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : s ⊆ a
      · rw [if_pos h, mass]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ s
        · rw [if_pos (h hi), if_pos (h hi)]
        · simp only [y, if_neg hi]
      · rw [if_neg h]
        obtain ⟨i, hi, ha⟩ := Finset.not_subset.mp h
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [if_neg ha, y, if_pos hi]
    _ = ∏ i : Fin n, (p i + y i) := mass_factor p y
    _ = ∏ i : Fin n, if i ∈ s then p i else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ s
      · simp only [y, if_pos hi, add_zero]
      · simp only [y, if_neg hi, add_comm (p i), sub_add_cancel]
    _ = ∏ i ∈ s, p i := by rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem mass_one {n : ℕ} (p : Fin n → ℝ) :
    ∑ a : Finset (Fin n), mass p a = 1 := by
  simpa using coreA_mass_subset p ∅

theorem mass_one_hit {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    (∑ a : Finset (Fin n), if i ∈ a then mass p a else 0) = p i := by
  simpa using coreA_mass_subset p {i}

theorem mass_two_hit {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (∑ a : Finset (Fin n), if i ∈ a ∧ j ∈ a then mass p a else 0) = p i * p j := by
  simpa [Finset.insert_subset_iff, hij] using coreA_mass_subset p {i, j}

noncomputable def coreBCentered {n : ℕ} (p : Fin n → ℝ) (a : Finset (Fin n))
    (i : Fin n) : ℝ :=
  (if i ∈ a then 1 else 0) - p i

theorem coreB_sum_centered {n : ℕ} (p : Fin n → ℝ) (a : Finset (Fin n)) :
    (a.card : ℝ) - ∑ i, p i = ∑ i, coreBCentered p a i := by
  unfold coreBCentered
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_one]

theorem coreB_cov {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    (∑ a : Finset (Fin n), mass p a * (coreBCentered p a i * coreBCentered p a j)) =
      if i = j then p i - p i * p i else 0 := by
  calc
    _ = ∑ a : Finset (Fin n),
          ((if i ∈ a ∧ j ∈ a then mass p a else 0) -
           (if i ∈ a then mass p a else 0) * p j -
           (if j ∈ a then mass p a else 0) * p i +
           mass p a * (p i * p j)) := by
        apply sum_congr rfl
        intro a _
        by_cases hi : i ∈ a <;> by_cases hj : j ∈ a <;>
          simp [coreBCentered, hi, hj] <;> ring
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
          ← sum_mul, ← sum_mul, ← sum_mul, mass_one_hit, mass_one_hit, mass_one]
        by_cases hij : i = j
        · subst j
          simp only [and_self, if_true, mass_one_hit]
          ring
        · rw [if_neg hij, mass_two_hit p i j hij]
          ring

theorem mass_var {n : ℕ} {p : Fin n → ℝ} (hp : Bias p) :
    (∑ a : Finset (Fin n), mass p a * ((a.card : ℝ) - ∑ i, p i)^2) ≤ ∑ i, p i := by
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Finset (Fin n),
          mass p a * (coreBCentered p a i * coreBCentered p a j) := by
        simp only [coreB_sum_centered p, sq, sum_mul_sum]
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ ≤ _ := by
        apply sum_le_sum
        intro i _
        simp only [coreB_cov, sum_ite_eq, mem_univ, if_true]
        exact sub_le_self _ (mul_nonneg (hp i).1 (hp i).1)

lemma coreC_factor_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : Bias p)
    (a : Finset (Fin n)) (i : Fin n) :
    0 ≤ if i ∈ a then p i else 1 - p i := by
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

theorem mass_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : Bias p) (a : Finset (Fin n)) :
    0 ≤ mass p a := by
  unfold mass
  exact Finset.prod_nonneg fun i _ => coreC_factor_nonneg hp a i

theorem local_bias {n : ℕ} {p : Fin n → ℝ} (hp : Bias p) (e : Finset (Fin n)) :
    Bias (localP p e) := by
  intro i
  unfold localP
  split
  · exact hp i
  · exact ⟨le_rfl, zero_le_one⟩

theorem square_bias {n : ℕ} {p : Fin n → ℝ} (hp : Bias p) : Bias (squareP p) := by
  intro i
  obtain ⟨hi, hi'⟩ := hp i
  exact ⟨mul_nonneg hi hi, (mul_le_of_le_one_right hi hi').trans hi'⟩

lemma coreC_factor_pos {n : ℕ} {p : Fin n → ℝ} {a : Finset (Fin n)}
    (hp : Bias p) (ha : 0 < mass p a) (i : Fin n) :
    0 < if i ∈ a then p i else 1 - p i := by
  refine lt_of_le_of_ne (coreC_factor_nonneg hp a i) ?_
  intro h
  unfold mass at ha
  exact ha.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h.symm)

theorem local_support {n : ℕ} {p : Fin n → ℝ} (hp : Bias p) (e a : Finset (Fin n))
    (ha : 0 < mass (localP p e) a) : a ⊆ e := by
  intro i hi
  by_contra hie
  have h := coreC_factor_pos (local_bias hp e) ha i
  rw [if_pos hi, localP, if_neg hie] at h
  exact lt_irrefl _ h

lemma coreC_mem_of_freq_eq_one {n : ℕ} {H : Family n} {e : Finset (Fin n)}
    (he : e ∈ H) {i : Fin n} (hi : freq H i = 1) : i ∈ e := by
  have hH : (H.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨e, he⟩)
  unfold freq at hi
  have hcard : (H.filter (fun f => i ∈ f)).card = H.card :=
    Nat.cast_injective (R := ℝ) ((div_eq_one_iff_eq hH).mp hi)
  exact Finset.card_filter_eq_iff.mp hcard e he

theorem local_abscont {n : ℕ} {H : Family n} (e : Finset (Fin n)) (he : e ∈ H)
    (hp : Bias (freq H)) (a : Finset (Fin n))
    (ha : 0 < mass (localP (freq H) e) a) :
    0 < mass (squareP (freq H)) a := by
  have hsub := local_support hp e a ha
  unfold mass
  apply Finset.prod_pos
  intro i _
  have h := coreC_factor_pos (local_bias hp e) ha i
  by_cases hi : i ∈ a
  · rw [if_pos hi, localP, if_pos (hsub hi)] at h
    rw [if_pos hi, squareP]
    exact mul_pos h h
  · rw [if_neg hi, squareP]
    have hlt : freq H i < 1 := by
      refine lt_of_le_of_ne (hp i).2 ?_
      intro hone
      have hie := coreC_mem_of_freq_eq_one he hone
      rw [if_neg hi, localP, if_pos hie, hone, sub_self] at h
      exact lt_irrefl _ h
    exact sub_pos.mpr ((mul_le_of_le_one_right (hp i).1 (hp i).2).trans_lt hlt)

lemma coreD_log_mass {n : ℕ} {p : Fin n → ℝ} {a : Finset (Fin n)}
    (ha : 0 < mass p a) :
    Real.log (mass p a) = ∑ i : Fin n, Real.log (if i ∈ a then p i else 1 - p i) := by
  unfold mass at ha ⊢
  exact Real.log_prod (Finset.prod_ne_zero_iff.mp ha.ne')

lemma coreD_expect {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (x y : ℝ) :
    (∑ a : Finset (Fin n), mass p a * (if i ∈ a then x else y)) =
      p i * x + (1 - p i) * y := by
  calc
    _ = ∑ a : Finset (Fin n), ((if i ∈ a then mass p a else 0) * x +
        (mass p a - (if i ∈ a then mass p a else 0)) * y) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      by_cases hi : i ∈ a <;> simp [hi]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, mass_one_hit, mass_one]

theorem rel_product {n : ℕ} {p q : Fin n → ℝ} (hp : Bias p) (_hq : Bias q)
    (h : ∀ a, 0 < mass p a → 0 < mass q a) :
    relSum p q = ∑ i : Fin n, atomKL (p i) (q i) := by
  unfold relSum
  calc
    _ = ∑ a : Finset (Fin n), ∑ i : Fin n, mass p a *
        (if i ∈ a then Real.log (p i) - Real.log (q i)
         else Real.log (1 - p i) - Real.log (1 - q i)) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [relTerm, ← Finset.mul_sum]
      rcases (mass_nonneg hp a).eq_or_lt with ha | ha
      · rw [← ha, zero_mul, zero_mul]
      rw [coreD_log_mass ha, coreD_log_mass (h a ha), ← Finset.sum_sub_distrib]
      apply congrArg (mass p a * ·)
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : i ∈ a <;> simp [hi]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => coreD_expect p i _ _

theorem freq_bias {n : ℕ} (H : Family n) : Bias (freq H) := by
  intro i
  unfold freq
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)⟩

-- Count the incidences on s, weighting each incidence by its vertex weight.
lemma coreE_sum_freq {n : ℕ} (H : Family n) (s : Finset (Fin n)) (w : Fin n → ℝ) :
    (∑ i ∈ s, w i * freq H i) = (∑ e ∈ H, ∑ i ∈ s ∩ e, w i) / (H.card : ℝ) := by
  have h (i : Fin n) :
      w i * freq H i = (∑ e ∈ H, if i ∈ e then w i else 0) / (H.card : ℝ) := by
    rw [freq, ← mul_div_assoc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

lemma coreE_sum_freq_one {n : ℕ} (H : Family n) (s : Finset (Fin n)) :
    (∑ i ∈ s, freq H i) = (∑ e ∈ H, ((s ∩ e).card : ℝ)) / (H.card : ℝ) := by
  simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using
    coreE_sum_freq H s (fun _ => 1)

lemma coreE_le_average {n : ℕ} {H : Family n} (hne : H.Nonempty)
    {c : ℝ} {g : Finset (Fin n) → ℝ} (h : ∀ e ∈ H, c ≤ g e) :
    c ≤ (∑ e ∈ H, g e) / (H.card : ℝ) := by
  have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  rw [le_div_iff₀ hpos, mul_comm]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem freq_total {n r : ℕ} {H : Family n}
    (hs : ∀ e ∈ H, e.card ≤ 20000*r) : (∑ i, freq H i) ≤ 20000 * (r : ℝ) := by
  rcases H.eq_empty_or_nonempty with h | hne
  · subst H
    simp only [freq, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div,
      Finset.sum_const_zero]
    positivity
  have hpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  rw [coreE_sum_freq_one, div_le_iff₀ hpos, mul_comm]
  have h : ∀ e ∈ H, (e.card : ℝ) ≤ 20000 * (r : ℝ) := by
    intro e he
    exact_mod_cast hs e he
  simpa only [Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem hit_sum {n r : ℕ} {H : Family n} (hne : H.Nonempty)
    (hp : ∀ e ∈ H, ∀ f ∈ H, 10000*r ≤ (e ∩ f).card)
    {e : Finset (Fin n)} (he : e ∈ H) :
    10000 * (r : ℝ) ≤ ∑ i, localP (freq H) e i := by
  simp only [localP, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [coreE_sum_freq_one]
  apply coreE_le_average hne
  intro f hf
  exact_mod_cast hp e he f hf

theorem freq_square {n r : ℕ} {H : Family n} (hne : H.Nonempty)
    (hp : ∀ e ∈ H, ∀ f ∈ H, 10000*r ≤ (e ∩ f).card) :
    10000 * (r : ℝ) ≤ ∑ i, freq H i * freq H i := by
  rw [coreE_sum_freq]
  apply coreE_le_average hne
  intro e he
  simpa only [localP, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    using hit_sum hne hp he

lemma coreF_sum_local {n : ℕ} {H : Family n} (hne : H.Nonempty)
    (i : Fin n) (f : ℝ → ℝ) :
    (∑ e ∈ H, f (localP (freq H) e i)) =
      (H.card : ℝ) * (freq H i * f (freq H i) + (1 - freq H i) * f 0) := by
  have hc : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hne).ne'
  have hcount : (H.card : ℝ) * freq H i =
      ((H.filter (fun e => i ∈ e)).card : ℝ) := by
    unfold freq
    exact mul_div_cancel₀ _ hc
  calc
    _ = ∑ e ∈ H, ((if i ∈ e then f (freq H i) - f 0 else 0) + f 0) := by
      refine sum_congr rfl fun e _ => ?_
      by_cases hi : i ∈ e <;> simp [localP, hi]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, ← hcount]
      ring

theorem info_total {n r : ℕ} {H : Family n} (hne : H.Nonempty)
    (hs : ∀ e ∈ H, e.card ≤ 20000*r)
    (hp : ∀ e ∈ H, ∀ f ∈ H, 10000*r ≤ (e ∩ f).card) :
    (∑ e ∈ H, relSum (localP (freq H) e) (squareP (freq H))) ≤
      (H.card : ℝ) * (20000 * rate * (r : ℝ)) := by
  have hb := freq_bias H
  have hdiff : 0 ≤ ∑ i, (freq H i * freq H i - freq H i / 2) := by
    rw [sum_sub_distrib, ← sum_div]
    linarith only [freq_total hs, freq_square hne hp]
  calc
    _ = ∑ e ∈ H, ∑ i, atomKL (localP (freq H) e i) (squareP (freq H) i) := by
      exact sum_congr rfl fun e he =>
        rel_product (local_bias hb e) (square_bias hb) (local_abscont e he hb)
    _ = ∑ i, ∑ e ∈ H, atomKL (localP (freq H) e i) (squareP (freq H) i) :=
      sum_comm
    _ ≤ (H.card : ℝ) * ∑ i, (freq H i * rate +
        slopeHalf * (freq H i * freq H i - freq H i / 2)) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      refine (coreF_sum_local hne i (fun p => atomKL p (squareP (freq H) i))).trans_le ?_
      exact mul_le_mul_of_nonneg_left (info_le _ (hb i)) (Nat.cast_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      calc
        _ ≤ 20000 * (r : ℝ) * rate + 0 :=
          add_le_add (mul_le_mul_of_nonneg_right (freq_total hs) rate_bounds.1)
            (mul_nonpos_of_nonpos_of_nonneg rate_bounds.2.2 hdiff)
        _ = _ := by ring

lemma coreG_deviation {r k : ℕ} {μ : ℝ} (hμ : 10000 * (r : ℝ) ≤ μ)
    (hk : k + r / 100 < 10000 * r) :
    ((r : ℝ) / 100)^2 ≤ ((k : ℝ) - μ)^2 := by
  -- The strict inequality absorbs the remainder of natural division.
  have hnat : 100 * k + r ≤ 100 * (10000 * r) := by omega
  have hreal : 100 * (k : ℝ) + r ≤ 100 * (10000 * (r : ℝ)) := by
    exact_mod_cast hnat
  have hgap : (r : ℝ) / 100 ≤ μ - k := by linarith only [hreal, hμ]
  rw [sub_sq_comm (k : ℝ) μ]
  exact pow_le_pow_left₀ (by positivity) hgap 2

lemma coreG_tail_bound {n r : ℕ} {p : Fin n → ℝ} (hp : Bias p) (e : Finset (Fin n))
    (hμ : 10000 * (r : ℝ) ≤ ∑ i, localP p e i) :
    (1 - probPart r e (localP p e)) * ((r : ℝ) / 100)^2 ≤ ∑ i, localP p e i := by
  have hb := local_bias hp e
  refine le_trans ?_ (mass_var hb)
  unfold probPart
  rw [← mass_one (localP p e), ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro a _
  have hmass := mass_nonneg hb a
  by_cases ha : largePart r e a
  · rw [if_pos ha, sub_self, zero_mul]
    exact mul_nonneg hmass (sq_nonneg _)
  rw [if_neg ha, sub_zero]
  rcases hmass.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul, zero_mul]
  have hsmall : a.card + r / 100 < 10000 * r :=
    lt_of_not_ge fun h => ha ⟨local_support hp e a hpos, h⟩
  exact mul_le_mul_of_nonneg_left (coreG_deviation hμ hsmall) hpos.le

theorem prob_high {n r : ℕ} (hr : 10^24 ≤ r) {H : Family n} (hne : H.Nonempty)
    (hs : ∀ e ∈ H, e.card ≤ 20000*r)
    (hp : ∀ e ∈ H, ∀ f ∈ H, 10000*r ≤ (e ∩ f).card)
    {e : Finset (Fin n)} (he : e ∈ H) :
    9999 / 10000 ≤ probPart r e (localP (freq H) e) := by
  have hupper : (∑ i, localP (freq H) e i) ≤ 20000 * (r : ℝ) := by
    refine le_trans (Finset.sum_le_sum ?_) (freq_total hs)
    intro i _
    unfold localP
    split
    · exact le_rfl
    · exact (freq_bias H i).1
  have hr' : (10 : ℝ)^24 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le (by norm_num) hr'
  have hsize : 20000 * (r : ℝ) ≤ 1 / 10000 * ((r : ℝ) / 100)^2 := by
    linarith only [mul_le_mul_of_nonneg_right hr' hr0.le, hr0]
  have htail := coreG_tail_bound (freq_bias H) e (hit_sum hne hp he)
  have hfail := le_of_mul_le_mul_right (htail.trans (hupper.trans hsize)) (by positivity)
  linarith only [hfail]

/-- The supporting-line inequality for a single atom with arbitrary real tilt. -/
theorem tzChange_atom (T : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    p + (T*p - Real.exp T*q) ≤ relTerm p q := by
  unfold relTerm
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    simpa using mul_nonneg (Real.exp_pos T).le hq
  have hq' := hs h
  have hy : 0 < Real.exp T * q := mul_pos (Real.exp_pos T) hq'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy h)
  rw [Real.log_div hy.ne' h.ne', Real.log_mul (Real.exp_pos T).ne' hq'.ne',
    Real.log_exp] at hlog
  have hmul := (le_div_iff₀ h).mp (show T + Real.log q - Real.log p + 1 ≤
    Real.exp T * q / p by linarith)
  linarith

/-- Tilt only on the selected event and leave its complement unchanged.
The sum of the two mass differences vanishes. -/
theorem change_measure {n : ℕ} (r : ℕ) (e : Finset (Fin n)) (T : ℝ)
    {p q : Fin n → ℝ} (hp : Bias p) (hq : Bias q)
    (h : ∀ a, 0 < mass p a → 0 < mass q a) :
    T * probPart r e p - Real.exp T * probPart r e q ≤ relSum p q := by
  have hs : (∑ a : Finset (Fin n), ((mass p a - mass q a) +
      (T * (if largePart r e a then mass p a else 0) -
       Real.exp T * (if largePart r e a then mass q a else 0)))) ≤ relSum p q := by
    apply Finset.sum_le_sum
    intro a _
    have ha := mass_nonneg hp a
    have hb := mass_nonneg hq a
    by_cases hgood : largePart r e a
    · rw [if_pos hgood, if_pos hgood]
      exact (add_le_add (sub_le_self _ hb) le_rfl).trans (tzChange_atom T ha hb (h a))
    · rw [if_neg hgood, if_neg hgood]
      simpa [sub_eq_add_neg] using tzChange_atom 0 ha hb (h a)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mass_one,
    sub_self, zero_add, ← Finset.mul_sum] at hs
  exact hs

/-- At least one subset hits as many edges as the mean under the common law. -/
theorem part_extract {n : ℕ} (r : ℕ) (H : Family n) (T : ℝ)
    {q : Fin n → ℝ} (hq : Bias q)
    (h : (H.card : ℝ) ≤ Real.exp T * ∑ e ∈ H, probPart r e q) :
    ∃ a : Finset (Fin n), (H.card : ℝ) ≤ Real.exp T *
      (H.filter (fun e => largePart r e a)).card := by
  let count (a : Finset (Fin n)) := (H.filter (fun e => largePart r e a)).card
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ count Finset.univ_nonempty
  refine ⟨a, h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)⟩
  unfold probPart
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ b : Finset (Fin n), (count a : ℝ) * mass q b := by
      refine sum_le_sum fun b hb => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ha b hb)) (mass_nonneg hq b)
    _ = (count a : ℝ) := by rw [← mul_sum, mass_one, mul_one]

/-- The term of index t in the expansion of (x + 1)^n for x = 1/20000. -/
private theorem tauExtendTerm (n t : ℕ) :
    (1 / 20000 : ℝ) ^ t * (n.choose t : ℝ) ≤ Real.exp ((n : ℝ) * (1 / 20000)) := by
  by_cases ht : t ≤ n
  · calc
      _ ≤ (1 / 20000 + 1 : ℝ) ^ n := by
        rw [add_pow]
        have h := Finset.single_le_sum
          (s := range (n + 1))
          (f := fun i => (1 / 20000 : ℝ) ^ i * 1 ^ (n - i) * (n.choose i : ℝ))
          (fun i _ => by positivity) (a := t) (mem_range.mpr (Nat.lt_succ_of_le ht))
        simpa only [one_pow, mul_one] using h
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    exact (Real.exp_pos _).le

private theorem tauExtendChoices {n r : ℕ} (hn : n ≤ 20000*r) :
    (n.choose (r / 100) : ℝ) ≤ Real.exp (2 * (r : ℝ)) := by
  have he : (20000 : ℝ) ≤ Real.exp 100 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      (20000 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
      _ ≤ (Real.exp 1) ^ 15 := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((15 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 15).symm
      _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
  have ha : ((20000 : ℝ) ^ (r / 100)) ≤ Real.exp (r : ℝ) := by
    refine (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20000) he (r / 100)).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact_mod_cast Nat.div_mul_le_self r 100
  have hb : Real.exp ((n : ℝ) * (1 / 20000)) ≤ Real.exp (r : ℝ) := by
    apply Real.exp_le_exp.mpr
    have h : (n : ℝ) ≤ 20000 * (r : ℝ) := by exact_mod_cast hn
    linarith
  have hc := (tauExtendTerm n (r / 100)).trans hb
  have h := mul_le_mul ha hc (by positivity) (Real.exp_pos _).le
  rw [← mul_assoc, ← mul_pow, show (20000 : ℝ) * (1/20000) = 1 by norm_num,
    one_pow, one_mul, ← Real.exp_add, ← two_mul] at h
  exact h

/-- Trim to a fixed core, and take all possible completions inside the fixed edge. -/

theorem extend_hit {n r : ℕ} (_hr : 10^24 ≤ r) (A E : Finset (Fin n))
    (hs : E.card ≤ 20000*r) :
    ∃ C : Finset (Finset (Fin n)),
      (∀ c ∈ C, c.card = 10000*r) ∧
      (C.card : ℝ) ≤ Real.exp (2 * (r : ℝ)) ∧
      ∀ e : Finset (Fin n), 10000*r ≤ (e ∩ E).card →
        A ⊆ e → 10000*r ≤ A.card + r / 100 → ∃ c ∈ C, c ⊆ e := by
  by_cases hA : 10000*r ≤ A.card + r / 100
  · obtain ⟨B, hB⟩ := powersetCard_nonempty.mpr
      (by omega : 10000*r - r / 100 ≤ A.card)
    obtain ⟨hBA, hBcard⟩ := mem_powersetCard.mp hB
    let D := (E \ B).powersetCard (r / 100)
    let C := D.image (fun S => B ∪ S)
    refine ⟨C, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hc
      obtain ⟨hSB, hScard⟩ := mem_powersetCard.mp hS
      have hd : Disjoint B S :=
        Finset.disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp (hSB h₂)).2 h₁)
      rw [card_union_of_disjoint hd, hScard, hBcard]
      omega
    · have hC : C.card ≤ (E \ B).card.choose (r / 100) :=
        card_image_le.trans (card_powersetCard _ _).le
      have hs' : (E \ B).card ≤ 20000 * r := (card_le_card sdiff_subset).trans hs
      exact (Nat.cast_le.mpr hC).trans (tauExtendChoices hs')
    · intro e he hAe _
      have hsize : r / 100 ≤ ((e ∩ E) \ B).card :=
        le_trans (by omega : r / 100 ≤ (e ∩ E).card - B.card) (le_card_sdiff _ _)
      obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr hsize
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
      have hD : S ∈ D := by
        refine mem_powersetCard.mpr ⟨?_, hcard⟩
        intro i hi
        obtain ⟨h₁, h₂⟩ := mem_sdiff.mp (hsub hi)
        exact mem_sdiff.mpr ⟨(mem_inter.mp h₁).2, h₂⟩
      refine ⟨B ∪ S, mem_image.mpr ⟨S, hD, rfl⟩, union_subset (hBA.trans hAe) ?_⟩
      exact hsub.trans (sdiff_subset.trans inter_subset_left)
  · refine ⟨∅, by simp, by simpa using (Real.exp_pos (2 * (r : ℝ))).le, ?_⟩
    intro _ _ _ h
    exact (hA h).elim

/-- Product averaging finds a small collection of transversals covering
an explicit fraction of the edges. No bound on the ground set is used. -/
theorem oracle_bound {n r : ℕ} (hr : 10^24 ≤ r) (H : Finset (Finset (Fin n)))
    (hne : H.Nonempty) (hs : ∀ e ∈ H, e.card ≤ 20000*r)
    (hp : ∀ e ∈ H, ∀ f ∈ H, 10000*r ≤ (e ∩ f).card) :
    ∃ C : Finset (Finset (Fin n)),
      (∀ c ∈ C, c.card = 10000*r) ∧
      (C.card : ℝ) ≤ Real.exp (2 * (r : ℝ)) ∧
      (H.card : ℝ) ≤ Real.exp ((20000 * rate + 4) * (r : ℝ)) *
        (H.filter (fun e => ∃ c ∈ C, c ⊆ e)).card := by
  let T := (20000 * rate + 4) * (r : ℝ)
  let q := squareP (freq H)
  let f := localP (freq H)
  have hb := freq_bias H
  have hq : Bias q := square_bias hb
  obtain ⟨hr0, hr1, _⟩ := rate_bounds
  have ht : 0 ≤ T := by unfold T; positivity
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hl : 1 + 20000 * rate * (r : ℝ) ≤ T * (9999 / 10000) := by
    unfold T
    nlinarith [mul_le_mul_of_nonneg_right hr1 (show 0 ≤ (r : ℝ) by positivity)]
  have hpw (e) (he : e ∈ H) :
      1 + 20000 * rate * (r : ℝ) ≤
      relSum (f e) q + Real.exp T * probPart r e q := by
    have hchange := change_measure r e T (local_bias hb e) hq (local_abscont e he hb)
    apply le_trans (hl.trans (mul_le_mul_of_nonneg_left (prob_high hr hne hs hp he) ht))
    exact sub_le_iff_le_add.mp hchange
  have htotal : (H.card : ℝ) ≤ Real.exp T * ∑ e ∈ H, probPart r e q := by
    have hsum := Finset.sum_le_sum hpw
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hi : (∑ e ∈ H, relSum (f e) q) ≤
        (H.card : ℝ) * (20000 * rate * (r : ℝ)) := info_total hne hs hp
    linarith only [hi, hsum]
  obtain ⟨a, ha⟩ := part_extract r H T hq htotal
  obtain ⟨E, hE⟩ := hne
  obtain ⟨C, hc, hsize, hh⟩ := extend_hit hr a E (hs E hE)
  refine ⟨C, hc, hsize, ha.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos T).le)⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro e he
  obtain ⟨he, hsub, hcard⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨he, hh e (hp e he E hE) hsub hcard⟩

theorem trace_tree {n m k : ℕ} (hk : 1 ≤ k)
    (F : Finset (Finset (Fin n))) (hF : ∀ f ∈ F, f.card ≤ k)
    (t : ℕ) (S : Finset (Fin n)) (hS : S.card + t = k) :
    ∃ A : Finset (Finset (Fin n)), A.card ≤ k^t ∧
      (∀ a ∈ A, S ⊆ a ∧ a.card ≤ k ∧ ∀ f ∈ F, m ≤ (a ∩ f).card) ∧
      ∀ e : Finset (Fin n), e.card = k → S ⊆ e →
        (∀ f ∈ F, m ≤ (e ∩ f).card) → ∃ a ∈ A, a ⊆ e := by
  induction t generalizing S
  all_goals
    by_cases hhit : ∀ f ∈ F, m ≤ (S ∩ f).card
    · refine ⟨{S}, ?_, ?_, fun _ _ hSe _ => ⟨S, mem_singleton_self _, hSe⟩⟩
      · rw [card_singleton]
        exact one_le_pow₀ hk
      · intro a ha
        obtain rfl := mem_singleton.mp ha
        exact ⟨Subset.rfl, (Nat.le_add_right _ _).trans_eq hS, hhit⟩
  · refine ⟨∅, Nat.zero_le _, by simp, ?_⟩
    intro e he hSe hehit
    have hEq : S = e := eq_of_subset_of_card_le hSe (he.trans hS.symm).le
    exact (hhit (hEq.symm ▸ hehit)).elim
  · rename_i t ih
    push Not at hhit
    obtain ⟨f, hf, hmiss⟩ := hhit
    have hnext (v : Fin n) (hv : v ∈ f \ S) : (insert v S).card + t = k := by
      rw [card_insert_of_notMem (mem_sdiff.mp hv).2, Nat.add_right_comm]
      exact hS
    choose! A hsize hvalid hcover using fun v hv => ih (insert v S) (hnext v hv)
    refine ⟨(f \ S).biUnion A, ?_, ?_, ?_⟩
    · rw [pow_succ']
      exact (card_biUnion_le_card_mul (f \ S) A (k ^ t) hsize).trans
        (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (hF f hf)))
    · intro a ha
      obtain ⟨v, hv, hav⟩ := mem_biUnion.mp ha
      obtain ⟨hsub, hcard, hmeet⟩ := hvalid v hv a hav
      exact ⟨(subset_insert v S).trans hsub, hcard, hmeet⟩
    · intro e he hSe hehit
      obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card (hmiss.trans_le (hehit f hf))
      obtain ⟨hve, hvf⟩ := mem_inter.mp hv
      have hvdiff : v ∈ f \ S :=
        mem_sdiff.mpr ⟨hvf, fun hvs => hv' (mem_inter.mpr ⟨hvs, hvf⟩)⟩
      obtain ⟨a, ha, hae⟩ := hcover v hvdiff e he (insert_subset hve hSe) hehit
      exact ⟨a, mem_biUnion.mpr ⟨v, hvdiff, ha⟩, hae⟩

theorem trace_sparse {n m k : ℕ} (hk : 1 ≤ k)
    (H : Finset (Finset (Fin n))) (hs : ∀ e ∈ H, e.card = k)
    (hp : ∀ e ∈ H, ∀ f ∈ H, m ≤ (e ∩ f).card) :
    ∃ A : Finset (Finset (Fin n)), A.card ≤ k^(2*k) ∧
      (∀ a ∈ A, a.card ≤ k) ∧
      (∀ a ∈ A, ∀ b ∈ A, m ≤ (a ∩ b).card) ∧
      ∀ e ∈ H, ∃ a ∈ A, a ⊆ e := by
  obtain ⟨L, hLcard, hLmem, hLcover⟩ :=
    trace_tree (m := m) hk H (fun e he => (hs e he).le) k ∅ (by simp)
  have hLsize : ∀ a ∈ L, a.card ≤ k := fun a ha => (hLmem a ha).2.1
  have hhit : ∀ e ∈ H, ∀ a ∈ L, m ≤ (e ∩ a).card := by
    intro e he a ha
    rw [Finset.inter_comm]
    exact (hLmem a ha).2.2 e he
  -- Extend each first core to cores meeting every member of L.
  choose! B hBcard hBmem hBcover using
    fun (a : Finset (Fin n)) (ha : a ∈ L) =>
      trace_tree (m := m) hk L hLsize (k - a.card) a (Nat.add_sub_of_le (hLsize a ha))
  refine ⟨L.biUnion B, ?_, ?_, ?_, ?_⟩
  · calc
      (L.biUnion B).card ≤ L.card * k^k := by
        apply Finset.card_biUnion_le_card_mul
        intro a ha
        exact (hBcard a ha).trans (pow_le_pow_right₀ hk (Nat.sub_le k a.card))
      _ ≤ k^k * k^k := Nat.mul_le_mul_right _ hLcard
      _ = k^(2*k) := by rw [two_mul, pow_add]
  · intro b hb
    obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hb
    exact (hBmem a ha b hab).2.1
  · intro b hb c hc
    obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨d, hd, hdc⟩ := Finset.mem_biUnion.mp hc
    -- The first core d inside c already meets b in at least m points.
    exact ((hBmem a ha b hab).2.2 d hd).trans
      (Finset.card_le_card (Finset.inter_subset_inter_left (hBmem d hd c hdc).1))
  · intro e he
    obtain ⟨a, ha, hae⟩ := hLcover e (hs e he) (Finset.empty_subset e) (hp e he)
    obtain ⟨b, hb, hbe⟩ := hBcover a ha e (hs e he) hae (hhit e he)
    exact ⟨b, Finset.mem_biUnion.mpr ⟨a, ha, hb⟩, hbe⟩

lemma traceGreedy_step {α : Type*} (H : Finset α) (p : α → Prop) [DecidablePred p]
    {K : ℝ} (hK : 0 < K) (hhit : (H.card : ℝ) ≤ K * (H.filter p).card) :
    ((H.filter (fun e => ¬ p e)).card : ℝ) ≤ (H.card : ℝ) * Real.exp (-1 / K) := by
  have hpart : ((H.filter p).card : ℝ) + ((H.filter (fun e => ¬ p e)).card : ℝ) =
      (H.card : ℝ) := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not]
  have hfrac : (H.card : ℝ) / K ≤ (H.filter p).card :=
    (div_le_iff₀ hK).2 (by rw [mul_comm]; exact hhit)
  calc
    _ = (H.card : ℝ) - (H.filter p).card := (eq_sub_iff_add_eq').2 hpart
    _ ≤ (H.card : ℝ) - H.card / K := sub_le_sub_left hfrac _
    _ = (H.card : ℝ) * (-1 / K + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

theorem trace_greedy {n r : ℕ} (hr : 10^24 ≤ r)
    (H : Finset (Finset (Fin n))) (hs : ∀ e ∈ H, e.card ≤ 20000*r)
    (hp : ∀ e ∈ H, ∀ f ∈ H, 10000*r ≤ (e ∩ f).card) (N : ℕ) :
    ∃ C : Finset (Finset (Fin n)),
      (∀ c ∈ C, c.card = 10000*r) ∧
      (C.card : ℝ) ≤ (N : ℝ) * Real.exp (2 * (r : ℝ)) ∧
      ((H.filter (fun e => ¬ ∃ c ∈ C, c ⊆ e)).card : ℝ) ≤
        (H.card : ℝ) * Real.exp (-(N : ℝ) / Real.exp ((20000 * rate + 4) * (r : ℝ))) := by
  induction N generalizing H with
  | zero =>
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ N ih =>
    rcases H.eq_empty_or_nonempty with h | hne
    · subst H
      refine ⟨∅, by simp, ?_, by simp⟩
      rw [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    obtain ⟨C, hC, hcost, hhit⟩ := oracle_bound hr H hne hs hp
    let K := Real.exp ((20000 * rate + 4) * (r : ℝ))
    let R := H.filter (fun e => ¬ ∃ c ∈ C, c ⊆ e)
    have hR : (R.card : ℝ) ≤ (H.card : ℝ) * Real.exp (-1 / K) :=
      traceGreedy_step H (fun e => ∃ c ∈ C, c ⊆ e) (Real.exp_pos _) hhit
    have hsub : R ⊆ H := filter_subset _ _
    obtain ⟨D, hD, hcostD, hrest⟩ := ih R
      (fun e he => hs e (hsub he))
      (fun e he f hf => hp e (hsub he) f (hsub hf))
    refine ⟨C ∪ D, ?_, ?_, ?_⟩
    · intro c hc
      exact (mem_union.mp hc).elim (hC c) (hD c)
    · calc
        ((C ∪ D).card : ℝ) ≤ (C.card : ℝ) + D.card := by
          rw [← Nat.cast_add]
          exact Nat.cast_le.mpr (card_union_le C D)
        _ ≤ Real.exp (2 * (r : ℝ)) + (N : ℝ) * Real.exp (2 * (r : ℝ)) :=
          add_le_add hcost hcostD
        _ = _ := by rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    · have hleft : H.filter (fun e => ¬ ∃ c ∈ C ∪ D, c ⊆ e) ⊆
          R.filter (fun e => ¬ ∃ c ∈ D, c ⊆ e) := by
        intro e he
        obtain ⟨heH, hmiss⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨heH, ?_⟩, ?_⟩
        · rintro ⟨c, hc, hce⟩
          exact hmiss ⟨c, mem_union.mpr (.inl hc), hce⟩
        · rintro ⟨c, hc, hce⟩
          exact hmiss ⟨c, mem_union.mpr (.inr hc), hce⟩
      have hsum : -1 / K + -(N : ℝ) / K = -(N.succ : ℝ) / K := by
        rw [Nat.cast_succ]
        ring
      calc
        _ ≤ ((R.filter (fun e => ¬ ∃ c ∈ D, c ⊆ e)).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hleft)
        _ ≤ (R.card : ℝ) * Real.exp (-(N : ℝ) / K) := hrest
        _ ≤ (H.card : ℝ) * Real.exp (-1 / K) * Real.exp (-(N : ℝ) / K) :=
          mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add, hsum]

lemma traceBudgetRate : 0 ≤ rate := by
  have h := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 * 2 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  unfold rate
  linarith only [h]

lemma traceBudgetPolynomial (x : ℝ) (hx : 10^24 ≤ x) :
    2 * (20000 * x)^2 + 2 ≤ Real.exp (4 * x) := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hx2 : 800000002 ≤ x^2 := by
    nlinarith only [hx, sq_nonneg (x - 1)]
  calc
    2 * (20000 * x)^2 + 2 ≤ 800000002 * x^2 := by nlinarith only [hx2]
    _ ≤ x^2 * x^2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
    _ = x^4 := by ring
    _ ≤ (Real.exp x)^4 := pow_le_pow_left₀ hx0
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)) _
    _ = Real.exp (4 * x) := by rw [← Real.exp_nat_mul]; norm_num

lemma traceBudgetStrict (k N : ℕ) (K : ℝ) (hK : 0 < K)
    (hN : K * (2 * (k : ℝ)^2 + 1) ≤ (N : ℝ)) :
    ((k^(2*k) : ℕ) : ℝ) * Real.exp (-(N : ℝ) / K) < 1 := by
  have hd : 2 * (k : ℝ)^2 + 1 ≤ (N : ℝ) / K :=
    (le_div_iff₀ hK).2 (by rwa [mul_comm])
  have hk : (k : ℝ) ≤ Real.exp k :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [Nat.cast_pow, neg_div]
  calc
    _ ≤ (Real.exp k)^(2*k) * Real.exp (-((N : ℝ) / K)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hk _)
        (Real.exp_pos _).le
    _ = Real.exp (2 * (k : ℝ)^2 - (N : ℝ) / K) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      congr 1
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hd])

theorem trace_budget (r : ℕ) (hr : 10^24 ≤ r) :
    ∃ N : ℕ,
      (N : ℝ) * Real.exp (2 * (r : ℝ)) ≤ Real.exp ((20000 * rate + 10) * (r : ℝ)) ∧
      (((20000*r)^(2*(20000*r)) : ℕ) : ℝ) *
        Real.exp (-(N : ℝ) / Real.exp ((20000 * rate + 4) * (r : ℝ))) < 1 := by
  let k := 20000 * r
  let K := Real.exp ((20000 * rate + 4) * (r : ℝ))
  let N := ⌈K * (2 * (k : ℝ)^2 + 1)⌉₊
  have hK : 1 ≤ K := by
    have := traceBudgetRate
    exact Real.one_le_exp (by positivity)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨N, ?_, traceBudgetStrict k N K hK0 (Nat.le_ceil _)⟩
  have hpoly : 2 * (k : ℝ)^2 + 2 ≤ Real.exp (4 * (r : ℝ)) := by
    unfold k
    push_cast
    exact traceBudgetPolynomial r (by exact_mod_cast hr)
  have hN : (N : ℝ) ≤ K * Real.exp (4 * (r : ℝ)) := by
    calc
      (N : ℝ) ≤ K * (2 * (k : ℝ)^2 + 1) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ K * (2 * (k : ℝ)^2 + 2) := by linarith only [hK]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoly hK0.le
  calc
    _ ≤ K * Real.exp (4 * (r : ℝ)) * Real.exp (2 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
    _ = _ := by
      unfold K
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem trace_close {n r : ℕ} (hr : 10^24 ≤ r)
    (H : Finset (Finset (Fin n))) (hs : ∀ e ∈ H, e.card = 20000*r)
    (hp : ∀ e ∈ H, ∀ f ∈ H, 10000*r ≤ (e ∩ f).card) :
    (tau (10000*r) H : ℝ) ≤ Real.exp ((20000 * rate + 10) * (r : ℝ)) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by decide : 0 < 10^24) hr
  have hk : 1 ≤ 20000*r := Nat.mul_pos (by decide) hrpos
  obtain ⟨A, hAcard, hAs, hAp, hsub⟩ := trace_sparse hk H hs hp
  obtain ⟨N, hcost, hsmall⟩ := trace_budget r hr
  obtain ⟨C, hCs, hCcard, hmiss⟩ := trace_greedy hr A hAs hAp N
  -- The uncovered traces form a finite family of cardinality strictly below one.
  have hlt := lt_of_le_of_lt (hmiss.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hAcard) (Real.exp_pos _).le)) hsmall
  rw [Nat.cast_lt_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hlt
  have hcover : IsMCover (10000*r) H C := by
    unfold IsMCover Set.Sized
    refine ⟨fun c hc => hCs c hc, ?_⟩
    intro e he
    obtain ⟨a, ha, hae⟩ := hsub e he
    obtain ⟨c, hc, hca⟩ := Classical.byContradiction (hlt ha)
    exact ⟨c, hc, hca.trans hae⟩
  have htau : tau (10000*r) H ≤ C.card := by
    unfold tau
    apply Nat.sInf_le
    exact ⟨C, hcover, rfl⟩
  exact (Nat.cast_le.mpr htau).trans (hCcard.trans hcost)

theorem traceBound_inter {n k m : ℕ} {H : Finset (Finset (Fin n))}
    (hm : m ≤ k) (hs : (H : Set (Finset (Fin n))).Sized k) (hnu : nu m H = 1)
    (e : Finset (Fin n)) (he : e ∈ H) (f : Finset (Fin n)) (hf : f ∈ H) :
    m ≤ (e ∩ f).card := by
  by_cases hef : e = f
  · subst f
    rw [Finset.inter_self, hs he]
    exact hm
  by_contra! hlt
  have htwo : 2 ≤ nu m H := by
    unfold nu
    apply le_csSup
    · refine ⟨H.card, ?_⟩
      rintro _ ⟨F, hF, _, rfl⟩
      exact Finset.card_le_card hF
    · refine ⟨{e, f}, Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf),
        ?_, Finset.card_pair hef⟩
      rw [IsMMatching, Finset.coe_pair, Set.pairwise_pair]
      exact fun _ => ⟨hlt, by rwa [Finset.inter_comm]⟩
  rw [hnu] at htwo
  exact (by decide : ¬ (2 : ℕ) ≤ 1) htwo

theorem trace_bound (r : ℕ) (hr : 10^24 ≤ r) :
    (g (20000*r) (10000*r) : ℝ) ≤ Real.exp ((20000 * rate + 10) * (r : ℝ)) := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mp
  unfold g
  apply csSup_le'
  rintro _ ⟨n, H, _, hs, hnu, rfl⟩
  apply Nat.le_floor
  exact trace_close hr H (fun _ he => hs he)
    (traceBound_inter (Nat.mul_le_mul_right r (by decide : 10000 ≤ 20000)) hs hnu)

/- Packing bound for the complete family.
   Encode each edge by a sign vector. The normalized dot product z is at most 1/401
   for distinct edges of a matching. The kernel (1+401 z) z^(2r) is small off the
   diagonal and has a large sum on all pairs by positivity of the signed moments. -/
noncomputable def tzPsign {n : ℕ} (e : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ e then 1 else -1

noncomputable def tzPdot {n : ℕ} (e f : Finset (Fin n)) : ℝ :=
  (∑ i : Fin n, tzPsign e i * tzPsign f i) / n

noncomputable def tzPw {n r : ℕ} (e : Finset (Fin n)) (a : Fin r → Fin n) : ℝ :=
  ∏ i : Fin r, tzPsign e (a i)

noncomputable def tzPk (r : ℕ) (z : ℝ) : ℝ :=
  z ^ (2 * r) + 401 * z ^ (2 * r + 1)

lemma packgeom_dot {n : ℕ} (e f : Finset (Fin n)) :
    tzPdot e f = ((n : ℝ) - 2 * e.card - 2 * f.card + 4 * (e ∩ f).card) / n := by
  have hprod (i : Fin n) :
      tzPsign e i * tzPsign f i =
        1 - 2 * (if i ∈ e then 1 else 0) - 2 * (if i ∈ f then 1 else 0) +
          4 * (if i ∈ e ∩ f then 1 else 0) := by
    by_cases he : i ∈ e <;> by_cases hf : i ∈ f <;> norm_num [tzPsign, he, hf]
  simp only [tzPdot, hprod, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum,
    sum_boole, filter_univ_mem, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem tzP_diag {n : ℕ} (hn : 0 < n) (e : Finset (Fin n)) :
    tzPdot e e = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [packgeom_dot, inter_self, div_eq_iff hn']
  ring

theorem tzP_off {n r : ℕ} (hn : n = 40100 * r) (hr : 0 < r)
    (e f : Finset (Fin n)) (he : e.card = 20000 * r) (hf : f.card = 20000 * r)
    (h : (e ∩ f).card < 10000 * r) :
    tzPdot e f ≤ 1 / 401 := by
  have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
  have hn' : (n : ℝ) = 40100 * (r : ℝ) := by exact_mod_cast hn
  have h' : ((e ∩ f).card : ℝ) < 10000 * (r : ℝ) := by exact_mod_cast h
  rw [packgeom_dot, he, hf, div_le_iff₀ hnpos]
  push_cast
  linarith only [hn', h']

lemma packexpand_power {n : ℕ} (e f : Finset (Fin n)) (q : ℕ) :
    (∑ i : Fin n, tzPsign e i * tzPsign f i) ^ q =
      ∑ a : Fin q → Fin n, tzPw e a * tzPw f a := by
  rw [Fintype.sum_pow]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

lemma packexpand_even_power {n : ℕ} (e f : Finset (Fin n)) (r : ℕ) :
    (∑ i : Fin n, tzPsign e i * tzPsign f i) ^ (2 * r) =
      ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        (tzPw e a * tzPw e b) * (tzPw f a * tzPw f b) := by
  rw [Nat.mul_comm 2 r, pow_mul, packexpand_power, sq, Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

lemma packexpand_swap {E A : Type} [Fintype A] (F : Finset E) (u : E → E → A → ℝ) :
    (∑ e ∈ F, ∑ f ∈ F, ∑ a, u e f a) = ∑ a, ∑ e ∈ F, ∑ f ∈ F, u e f a := by
  calc
    _ = ∑ e ∈ F, ∑ a, ∑ f ∈ F, u e f a :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma packexpand_gram {E A : Type} [Fintype A] (F : Finset E) (w : E → A → ℝ) :
    (∑ e ∈ F, ∑ f ∈ F, ∑ a, w e a * w f a) = ∑ a, (∑ e ∈ F, w e a) ^ 2 := by
  rw [packexpand_swap]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sq, Finset.sum_mul_sum]

theorem tzP_moment_pos {n : ℕ} (F : Finset (Finset (Fin n))) (q : ℕ) :
    0 ≤ ∑ e ∈ F, ∑ f ∈ F, (tzPdot e f) ^ q := by
  simp only [tzPdot, div_pow, packexpand_power, ← Finset.sum_div]
  rw [packexpand_gram]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (pow_nonneg (Nat.cast_nonneg _) _)

/- Split the 2r coordinates into two r-tuples and sum the signed products as squares. -/
theorem tzP_moment_even {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) :
    (∑ e ∈ F, ∑ f ∈ F, (tzPdot e f) ^ (2 * r)) =
      (∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        (∑ e ∈ F, tzPw e a * tzPw e b) ^ 2) / (n : ℝ) ^ (2 * r) := by
  simp only [tzPdot, div_pow, packexpand_even_power, ← Finset.sum_div]
  apply congrArg (· / (n : ℝ) ^ (2 * r))
  rw [packexpand_swap]
  exact Finset.sum_congr rfl fun a _ =>
    packexpand_gram F (fun e b => tzPw e a * tzPw e b)

theorem packtuples_weight {n r : ℕ} (e : Finset (Fin n)) (a : Fin r → Fin n)
    (σ : Equiv.Perm (Fin r)) : tzPw e a * tzPw e (fun j => a (σ j)) = 1 := by
  have hperm : tzPw e (fun j => a (σ j)) = tzPw e a :=
    Equiv.prod_comp σ (fun j => tzPsign e (a j))
  rw [hperm, tzPw, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  unfold tzPsign
  split <;> simp

/- Keep the pairs where the first tuple is injective and the second is its permutation. Each square is the squared size of the matching. -/
theorem tzP_pairs {n : ℕ} (F : Finset (Finset (Fin n))) (r : ℕ) :
    (n.descFactorial r : ℝ) * (r.factorial : ℝ) * (F.card : ℝ)^2 ≤
      ∑ a : Fin r → Fin n, ∑ b : Fin r → Fin n,
        (∑ e ∈ F, tzPw e a * tzPw e b) ^ 2 := by
  let pairs : ((Fin r ↪ Fin n) × Equiv.Perm (Fin r)) ↪
      ((Fin r → Fin n) × (Fin r → Fin n)) :=
    ⟨fun x => (x.1, fun j => x.1 (x.2 j)), by
      rintro ⟨i, σ⟩ ⟨k, τ⟩ h
      have hik : i = k := Function.Embedding.ext fun j => congrFun (congrArg Prod.fst h) j
      subst k
      exact Prod.ext rfl (Equiv.ext fun j => i.injective (congrFun (congrArg Prod.snd h) j))⟩
  let w (x : (Fin r → Fin n) × (Fin r → Fin n)) :=
    (∑ e ∈ F, tzPw e x.1 * tzPw e x.2) ^ 2
  have hw : ∀ x, w (pairs x) = (F.card : ℝ) ^ 2 := by
    rintro ⟨i, σ⟩
    change (∑ e ∈ F, tzPw e i * tzPw e (fun j => i (σ j))) ^ 2 = _
    simp [packtuples_weight]
  calc
    _ = ∑ x ∈ univ.map pairs, w x := by
      rw [Finset.sum_map]
      simp [hw, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm]
    _ ≤ ∑ x, w x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := Fintype.sum_prod_type w

theorem tzP_factorial {n r : ℕ} (hn : n = 40100 * r) :
    (n : ℝ) ^ (2 * r) ≤ (150000 : ℝ) ^ r * (n.descFactorial r : ℝ) * (r.factorial : ℝ) := by
  have hfact : ((r : ℝ) / 3) ^ r ≤ (r.factorial : ℝ) := by
    have hpos : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
    apply (div_le_iff₀ hpos).mp
    calc
      (r : ℝ) ^ r / r.factorial ≤ Real.exp r :=
        Real.pow_div_factorial_le_exp (r : ℝ) (Nat.cast_nonneg r) r
      _ = Real.exp 1 ^ r := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ r := pow_le_pow_left₀ (Real.exp_pos 1).le
        (Real.exp_one_lt_d9.le.trans (by norm_num)) r
  have hdesc : (40099 * (r : ℝ)) ^ r ≤ (n.descFactorial r : ℝ) := by
    have hsub : 40099 * r ≤ n + 1 - r := by omega
    exact_mod_cast (Nat.pow_le_pow_left hsub r).trans (Nat.pow_sub_le_descFactorial n r)
  have hbase : (n : ℝ) ^ 2 ≤ 150000 * (40099 * (r : ℝ)) * ((r : ℝ) / 3) := by
    rw [hn, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [sq_nonneg (r : ℝ)]
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hbase r).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdesc (by positivity)) hfact
    (by positivity) (by positivity)

theorem tzP_ratio (r : ℕ) (hr : 30 ≤ r) :
    4 * (150000 : ℝ) ^ r ≤ (401 : ℝ) ^ (2 * r) := by
  rw [pow_mul]
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r _ ih =>
    rw [pow_succ (150000 : ℝ) r, pow_succ ((401 : ℝ) ^ 2) r, ← mul_assoc]
    exact mul_le_mul ih (by norm_num) (by norm_num) (by positivity)

theorem tzP_small (r : ℕ) (hr : 30 ≤ r) (z : ℝ) (hz : z ≤ 1 / 401) :
    2 * (150000 : ℝ) ^ r * tzPk r z ≤ 1 := by
  rw [tzPk, pow_succ z (2 * r), mul_left_comm (401 : ℝ), ← mul_one_add]
  have hn : 0 ≤ z ^ (2 * r) := (even_two_mul r).pow_nonneg z
  rcases le_total z (-(1 / 401)) with h | h
  · have hl : 1 + 401 * z ≤ 0 := by linarith only [h]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hn hl)).trans zero_le_one
  · have hp : z ^ (2 * r) ≤ (1 / 401 : ℝ) ^ (2 * r) := by
      rw [← (even_two_mul r).pow_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr ⟨h, hz⟩) _
    have hl : 1 + 401 * z ≤ 2 := by linarith only [hz]
    calc
      _ ≤ 2 * (150000 : ℝ) ^ r * ((1 / 401 : ℝ) ^ (2 * r) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg hp hl hn zero_le_two) (by positivity)
      _ = (4 * (150000 : ℝ) ^ r) / 401 ^ (2 * r) := by
        rw [div_pow, one_pow]
        ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (tzP_ratio r hr)

/- Only the even moment is needed for this lower bound, since the odd moment is nonnegative. -/
theorem tzP_lower {n r : ℕ} (hn : n = 40100 * r) (hr : 0 < r)
    (F : Finset (Finset (Fin n))) :
    (F.card : ℝ)^2 ≤ (150000 : ℝ)^r * ∑ e ∈ F, ∑ f ∈ F, tzPk r (tzPdot e f) := by
  have hnpos : 0 < n := by rw [hn]; positivity
  have hden : 0 < (n : ℝ) ^ (2 * r) := by positivity
  have hscale : 0 ≤ (150000 : ℝ) ^ r := by positivity
  have hodd := mul_nonneg (by norm_num : (0 : ℝ) ≤ 401) (tzP_moment_pos F (2 * r + 1))
  simp only [tzPk, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hodd) hscale)
  rw [tzP_moment_even, ← mul_div_assoc, le_div_iff₀ hden, mul_comm ((F.card : ℝ)^2)]
  refine (mul_le_mul_of_nonneg_right (tzP_factorial hn) (sq_nonneg _)).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (tzP_pairs F r) hscale

/- Separate the diagonal contribution from all other pairs. -/
theorem tzP_upper {n r : ℕ} (hn : n = 40100 * r) (hr : 30 ≤ r)
    (F : Finset (Finset (Fin n))) (hsize : ∀ e ∈ F, e.card = 20000 * r)
    (hmatch : IsMMatching (10000 * r) F) :
    2 * (150000 : ℝ)^r * (∑ e ∈ F, ∑ f ∈ F, tzPk r (tzPdot e f)) ≤
      (F.card : ℝ)^2 + 804 * (150000 : ℝ)^r * (F.card : ℝ) := by
  have hrpos : 0 < r := lt_of_lt_of_le (by decide : 0 < 30) hr
  have hnpos : 0 < n := by
    rw [hn]
    exact Nat.mul_pos (by decide) hrpos
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _e ∈ F, ((F.card : ℝ) + 804 * (150000 : ℝ)^r) := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ f ∈ F, (1 + if e = f then 804 * (150000 : ℝ)^r else 0) := by
          refine Finset.sum_le_sum fun f hf => ?_
          by_cases hef : e = f
          · subst f
            rw [if_pos rfl, tzP_diag hnpos, tzPk, one_pow, one_pow, mul_one,
              mul_right_comm, show (2 : ℝ) * (1 + 401) = 804 by norm_num]
            exact le_add_of_nonneg_left zero_le_one
          · rw [if_neg hef, add_zero]
            exact tzP_small r hr _ (tzP_off hn hrpos e f (hsize e he) (hsize f hf)
              (hmatch he hf hef))
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            Finset.sum_ite_eq, if_pos he]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_add, sq, mul_comm (F.card : ℝ) (804 * _)]

theorem tzP_attain {n : ℕ} (m : ℕ) (H : Finset (Finset (Fin n))) :
    ∃ F ⊆ H, IsMMatching m F ∧ F.card = nu m H := by
  let S : Set ℕ := {a | ∃ F ⊆ H, IsMMatching m F ∧ F.card = a}
  have hn : S.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    intro e he
    simp at he
  have hb : BddAbove S := by
    refine ⟨H.card, ?_⟩
    rintro a ⟨F, hF, _, rfl⟩
    exact Finset.card_le_card hF
  exact Nat.sSup_mem hn hb

theorem tzP_matching_bound {n r : ℕ} (hn : n = 40100 * r) (hr : 30 ≤ r)
    (F : Finset (Finset (Fin n))) (hs : F ⊆ full n (20000*r))
    (hm : IsMMatching (10000*r) F) :
    (F.card : ℝ) ≤ 804 * (150000 : ℝ)^r := by
  have hsize : ∀ e ∈ F, e.card = 20000 * r :=
    fun e he => (Finset.mem_powersetCard.mp (hs he)).2
  have hl := tzP_lower hn (by omega) F
  have hu := tzP_upper hn hr F hsize hm
  have hc : (0 : ℝ) ≤ F.card := by positivity
  rcases hc.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hp
  linarith only [hl, hu]

/- Apply the two estimates to a matching of maximum cardinality. -/
theorem pack_bound (r : ℕ) (hr : 10^24 ≤ r) :
    (nu (10000*r) (full (40100*r) (20000*r)) : ℝ) ≤
      1604 * (150000 : ℝ)^r := by
  have h30 : 30 ≤ r := le_trans (by norm_num : (30 : ℕ) ≤ 10^24) hr
  obtain ⟨F, hs, hm, he⟩ := tzP_attain (10000*r) (full (40100*r) (20000*r))
  rw [← he]
  exact (tzP_matching_bound rfl h30 F hs hm).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

lemma tauRatioMatchingBdd {n : ℕ} (m : ℕ) (H : Finset (Finset (Fin n))) :
    BddAbove {r : ℕ | ∃ F ⊆ H, IsMMatching m F ∧ F.card = r} := by
  refine ⟨H.card, ?_⟩
  rintro r ⟨F, hF, _, rfl⟩
  exact card_le_card hF

lemma tauRatioOneMem {n : ℕ} (m : ℕ) (H : Finset (Finset (Fin n))) (hH : H.Nonempty) :
    1 ∈ {r : ℕ | ∃ F ⊆ H, IsMMatching m F ∧ F.card = r} := by
  obtain ⟨e, he⟩ := hH
  refine ⟨{e}, singleton_subset_iff.mpr he, ?_, card_singleton e⟩
  rw [IsMMatching, coe_singleton]
  exact Set.pairwise_singleton _ _

theorem tuzaNuPositive {n : ℕ} (m : ℕ) (H : Finset (Finset (Fin n))) (hH : H.Nonempty) :
    0 < nu m H := by
  exact le_csSup (tauRatioMatchingBdd m H) (tauRatioOneMem m H hH)

lemma tauRatioHits {m n : ℕ} {H F : Finset (Finset (Fin n))}
    (hF : F ⊆ H) (hmatch : IsMMatching m F) (hmax : F.card = nu m H)
    {e : Finset (Fin n)} (he : e ∈ H) (hsize : m ≤ e.card) :
    ∃ f ∈ F, m ≤ (e ∩ f).card := by
  by_contra h
  have hout : e ∉ F := fun heF => h ⟨e, heF, by rwa [inter_self]⟩
  have hinsert : IsMMatching m (insert e F) := by
    rw [IsMMatching, coe_insert, Set.pairwise_insert]
    refine ⟨hmatch, ?_⟩
    intro f hf _
    have hlt : (e ∩ f).card < m := lt_of_not_ge fun hge => h ⟨f, hf, hge⟩
    exact ⟨hlt, by rwa [inter_comm]⟩
  have hle : (insert e F).card ≤ nu m H :=
    le_csSup (tauRatioMatchingBdd m H) ⟨insert e F, insert_subset he hF, hinsert, rfl⟩
  rw [card_insert_of_notMem hout, hmax] at hle
  exact Nat.not_succ_le_self _ hle

lemma tauRatioBound {k m n : ℕ} (hmk : m ≤ k) (H : Finset (Finset (Fin n)))
    (hH : H.Nonempty) (hu : (H : Set (Finset (Fin n))).Sized k) :
    tau m H ≤ nu m H * k.choose m := by
  obtain ⟨F, hF, hmatch, hmax⟩ : ∃ F ⊆ H, IsMMatching m F ∧ F.card = nu m H :=
    Nat.sSup_mem ⟨1, tauRatioOneMem m H hH⟩ (tauRatioMatchingBdd m H)
  let C := F.biUnion (fun f => f.powersetCard m)
  have hcover : IsMCover m H C := by
    constructor
    · intro c hc
      obtain ⟨f, _, hcf⟩ := mem_biUnion.mp (show c ∈ C from hc)
      exact (mem_powersetCard.mp hcf).2
    · intro e he
      obtain ⟨f, hf, hef⟩ := tauRatioHits hF hmatch hmax he (hmk.trans_eq (hu he).symm)
      obtain ⟨c, hc, hcard⟩ := exists_subset_card_eq hef
      obtain ⟨hce, hcf⟩ := subset_inter_iff.mp hc
      exact ⟨c, mem_biUnion.mpr ⟨f, hf, mem_powersetCard.mpr ⟨hcf, hcard⟩⟩, hce⟩
  calc
    tau m H ≤ C.card := Nat.sInf_le ⟨C, hcover, rfl⟩
    _ ≤ ∑ f ∈ F, (f.powersetCard m).card := card_biUnion_le
    _ = F.card * k.choose m := by
      apply sum_const_nat
      intro f hf
      rw [card_powersetCard, hu (hF hf)]
    _ = nu m H * k.choose m := by rw [hmax]

theorem tuzaRatioLeH {k m n : ℕ} (hmk : m ≤ k) (H : Finset (Finset (Fin n)))
    (hH : H.Nonempty) (hu : (H : Set (Finset (Fin n))).Sized k) :
    (tau m H : ℝ) / (nu m H : ℝ) ≤ h k m := by
  unfold h
  refine le_csSup ?_ ⟨n, H, hH, hu, rfl⟩
  refine ⟨(k.choose m : ℝ), ?_⟩
  rintro x ⟨N, G, hG, hGu, rfl⟩
  have hpos : 0 < (nu m G : ℝ) := by exact_mod_cast tuzaNuPositive m G hG
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast tauRatioBound hmk G hG hGu

lemma tauCountMinimum {n k m : ℕ} (hmk : m ≤ k) :
    ∃ C, IsMCover m (full n k) C ∧ C.card = tau m (full n k) := by
  have hcover : IsMCover m (full n k) (full n m) := by
    refine ⟨Set.sized_powersetCard _ _, ?_⟩
    intro e he
    have hsize : e.card = k := (mem_powersetCard.mp he).2
    obtain ⟨c, hce, hc⟩ := exists_subset_card_eq (hmk.trans_eq hsize.symm)
    exact ⟨c, mem_powersetCard.mpr ⟨subset_univ c, hc⟩, hce⟩
  have hne : {r : ℕ | ∃ C, IsMCover m (full n k) C ∧ C.card = r}.Nonempty :=
    ⟨_, full n m, hcover, rfl⟩
  exact Nat.sInf_mem hne

theorem tuzaCompleteCoverBound {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    n.choose m ≤ tau m ((Finset.univ : Finset (Fin n)).powersetCard k) * k.choose m := by
  obtain ⟨C, hC, hmin⟩ := tauCountMinimum (n := n) hmk
  let extensions := fun c : Finset (Fin n) => (full n k).filter (c ⊆ ·)
  have hsub : full n k ⊆ C.biUnion extensions := by
    intro e he
    obtain ⟨c, hc, hce⟩ := hC.2 e he
    exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨he, hce⟩⟩
  have hcount : n.choose k ≤ tau m (full n k) * (n - m).choose (k - m) := by
    calc
      n.choose k = (full n k).card := by rw [full, card_powersetCard, card_univ, Fintype.card_fin]
      _ ≤ (C.biUnion extensions).card := card_le_card hsub
      _ ≤ C.card * (n - m).choose (k - m) := by
        apply card_biUnion_le_card_mul
        intro c hc
        have hsize : c.card = m := hC.1 hc
        dsimp only [extensions, full]
        rw [card_filter_powersetCard_subset c univ k (subset_univ c)
          (hsize.le.trans hmk), hsize, card_univ, Fintype.card_fin]
      _ = _ := by rw [hmin]
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (Nat.sub_le_sub_right hkn m))
  rw [← Nat.choose_mul hmk, mul_right_comm (tau m _)]
  exact Nat.mul_le_mul_right _ hcount

def tauBaseTerm (m i : ℕ) : ℕ :=
  (4 * m).choose i * 3 ^ (4 * m - i)

lemma tauBaseStep (m i : ℕ) (hi : i < 4 * m) :
    3 * (i + 1) * tauBaseTerm m (i + 1) = (4 * m - i) * tauBaseTerm m i := by
  have hp : (3 : ℕ) ^ (4 * m - i) = 3 ^ (4 * m - (i + 1)) * 3 := by
    rw [← pow_succ, show 4 * m - (i + 1) + 1 = 4 * m - i by omega]
  unfold tauBaseTerm
  calc
    _ = ((4 * m).choose (i + 1) * (i + 1)) * (3 ^ (4 * m - (i + 1)) * 3) := by
      ac_rfl
    _ = _ := by rw [Nat.choose_succ_right_eq, ← hp]; ac_rfl

lemma tauBaseTerm_le (m i : ℕ) (hi : i ≤ 4 * m) :
    tauBaseTerm m i ≤ tauBaseTerm m m := by
  rcases le_total i m with h | h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      refine le_trans ?_ ih
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 * (j + 1) by omega)
      rw [tauBaseStep m j (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 * (j + 1) by omega)
      rw [tauBaseStep m j (by omega)]
      exact Nat.mul_le_mul_right _ (by omega)

theorem tuzaWeightedMode (m : ℕ) :
    (4 : ℝ) ^ (4 * m) ≤ (4 * (m : ℝ) + 1) * ((4 * m).choose m : ℝ) * 3 ^ (3 * m) := by
  have bound : (4 : ℕ) ^ (4 * m) ≤ (4 * m + 1) * (4 * m).choose m * 3 ^ (3 * m) := by
    calc
      (4 : ℕ) ^ (4 * m) = ∑ i ∈ range (4 * m + 1), tauBaseTerm m i := by
        simpa only [one_pow, one_mul, Nat.cast_id, tauBaseTerm, mul_comm] using
          (add_pow (1 : ℕ) 3 (4 * m))
      _ ≤ ∑ _i ∈ range (4 * m + 1), tauBaseTerm m m :=
        sum_le_sum fun i hi => tauBaseTerm_le m i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = _ := by
        rw [sum_const, card_range, smul_eq_mul, tauBaseTerm,
          show 4 * m - m = 3 * m by omega, mul_assoc]
  exact_mod_cast bound

lemma tauGrowStep (n m : ℕ) (h : (n + 1 - m) * 400 ≤ 301 * (n + 1)) :
    (400 : ℝ) / 301 * (n.choose m : ℝ) ≤ ((n + 1).choose m : ℝ) := by
  have hchoose : n.choose m * 400 ≤ (n + 1).choose m * 301 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    rw [Nat.mul_right_comm (n.choose m), Nat.choose_mul_succ_eq, Nat.mul_assoc,
      Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h
  rw [mul_comm, ← mul_div_assoc, div_le_iff₀ (by norm_num : (0 : ℝ) < 301)]
  exact_mod_cast hchoose

theorem tuzaChooseGrowth (r : ℕ) :
    ((400 : ℝ) / 301) ^ (100 * r) * ((40000 * r).choose (10000 * r) : ℝ) ≤
       ((40100 * r).choose (10000 * r) : ℝ) := by
  have grow (i : ℕ) (hi : i ≤ 100 * r) :
      ((400 : ℝ) / 301) ^ i * ((40000 * r).choose (10000 * r) : ℝ) ≤
        ((40000 * r + i).choose (10000 * r) : ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, Nat.add_succ]
      refine (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) (by norm_num)).trans ?_
      exact tauGrowStep (40000 * r + i) (10000 * r) (by omega)
  rw [show 40100 * r = 40000 * r + 100 * r by omega]
  exact grow (100 * r) le_rfl

theorem tuzaCentralUpper (m : ℕ) :
    ((2 * m).choose m : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
  exact_mod_cast Nat.choose_le_two_pow (2 * m) m

lemma tauExpPow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Real.exp (n * Real.log a) = a ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log ha]

lemma tauExpMode (m : ℕ) :
    Real.exp (((2 * m : ℕ) : ℝ) * rate) * ((2 * m).choose m : ℝ) ≤
      (((4 * m : ℕ) : ℝ) + 1) * ((4 * m).choose m : ℝ) := by
  have hrate : Real.exp (((2 * m : ℕ) : ℝ) * rate) * (2 : ℝ) ^ (2 * m) *
      3 ^ (3 * m) = 4 ^ (4 * m) := by
    rw [← tauExpPow (by norm_num : (0 : ℝ) < 2),
        ← tauExpPow (by norm_num : (0 : ℝ) < 3),
        ← tauExpPow (by norm_num : (0 : ℝ) < 4),
        ← Real.exp_add, ← Real.exp_add, rate, Real.log_four_eq]
    congr 1
    push_cast
    ring
  refine (mul_le_mul_of_nonneg_left (tuzaCentralUpper m) (Real.exp_pos _).le).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < (3 : ℝ) ^ (3 * m) by positivity)
  rw [hrate]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using tuzaWeightedMode m

lemma tauExpGrowth (r : ℕ) (hr : 10^24 ≤ r) :
    Real.exp (24 * (r : ℝ)) * (((40000 * r : ℕ) : ℝ) + 1) ≤
      ((400 : ℝ) / 301) ^ (100 * r) := by
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr' : (10 : ℝ)^24 ≤ r := by exact_mod_cast hr
  have hlin : ((40000 * r : ℕ) : ℝ) + 1 ≤ Real.exp (3 * r / 4) := by
    calc
      _ ≤ (3 * (r : ℝ) / 8 + 1)^2 := by
        push_cast
        linarith only [hr0, mul_le_mul_of_nonneg_right hr' hr0]
      _ ≤ Real.exp (3 * r / 8) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
      _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 400 / 301)
  calc
    _ ≤ Real.exp (24 * r) * Real.exp (3 * r / 4) :=
      mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
    _ = Real.exp (((100 * r : ℕ) : ℝ) * (1 - ((400 : ℝ) / 301)⁻¹)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ Real.exp (((100 * r : ℕ) : ℝ) * Real.log (400 / 301)) :=
      Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    _ = _ := tauExpPow (by norm_num) _

theorem tuzaBigChoose (r : ℕ) (hr : 10^24 ≤ r) :
    Real.exp ((20000 * rate + 24) * (r : ℝ)) * ((20000*r).choose (10000*r) : ℝ) ≤
      ((40100*r).choose (10000*r) : ℝ) := by
  have hmode := tauExpMode (10000 * r)
  rw [show 2 * (10000 * r) = 20000 * r by ring,
      show 4 * (10000 * r) = 40000 * r by ring] at hmode
  have hsplit : (20000 * rate + 24) * (r : ℝ) =
      24 * r + ((20000 * r : ℕ) : ℝ) * rate := by
    push_cast
    ring
  rw [hsplit, Real.exp_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hmode (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (tauExpGrowth r hr) (Nat.cast_nonneg _)).trans
    (tuzaChooseGrowth r)

theorem tuzaPowersGap (r : ℕ) (hr : 10^24 ≤ r) :
    Real.exp ((20000 * rate + 10) * (r : ℝ)) * (1604 * (150000 : ℝ)^r) <
    Real.exp ((20000 * rate + 24) * (r : ℝ)) := by
  have he : 2.6 ≤ Real.exp 1 :=
    le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hbase : 150000 ≤ Real.exp 13 := by
    calc
      (150000 : ℝ) ≤ 2.6 ^ 13 := by norm_num
      _ ≤ Real.exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) he 13
      _ = Real.exp 13 := by rw [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat]
  have hfactor : 1604 < Real.exp (r : ℝ) := by
    have hr' : 1604 ≤ r := le_trans (by norm_num) hr
    calc
      (1604 : ℝ) ≤ r := by exact_mod_cast hr'
      _ < (r : ℝ) + 1 := lt_add_of_pos_right _ zero_lt_one
      _ ≤ Real.exp (r : ℝ) := Real.add_one_le_exp _
  calc
    _ < Real.exp ((20000 * rate + 10) * (r : ℝ)) *
        (Real.exp (r : ℝ) * Real.exp 13 ^ r) := by
      apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
      exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hfactor
        (pow_le_pow_left₀ (by norm_num) hbase r) (by positivity) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem large_gap (r : ℕ) (hr : 10^24 ≤ r) :
    (g (20000*r) (10000*r) : ℝ) < h (20000*r) (10000*r) := by
  have hmk : 10000 * r ≤ 20000 * r := by omega
  have hkn : 20000 * r ≤ 40100 * r := by omega
  let H := full (40100 * r) (20000 * r)
  have hne : H.Nonempty := by
    unfold H full
    rw [powersetCard_nonempty]
    simpa using hkn
  have hu : (H : Set (Finset (Fin (40100 * r)))).Sized (20000 * r) := by
    intro e he
    exact (mem_powersetCard.mp he).2
  have hchoose : (0 : ℝ) < ((20000 * r).choose (10000 * r) : ℝ) := by
    exact_mod_cast Nat.choose_pos hmk
  have hcover : ((40100 * r).choose (10000 * r) : ℝ) ≤
      (tau (10000 * r) H : ℝ) * ((20000 * r).choose (10000 * r) : ℝ) := by
    exact_mod_cast tuzaCompleteCoverBound hmk hkn
  have hlow : Real.exp ((20000 * rate + 24) * (r : ℝ)) ≤ (tau (10000 * r) H : ℝ) :=
    le_of_mul_le_mul_right ((tuzaBigChoose r hr).trans hcover) hchoose
  refine lt_of_lt_of_le ?_ (tuzaRatioLeH hmk H hne hu)
  have hnupos : (0 : ℝ) < (nu (10000 * r) H : ℝ) := by
    exact_mod_cast tuzaNuPositive (10000 * r) H hne
  rw [lt_div_iff₀ hnupos]
  exact lt_of_le_of_lt
    (mul_le_mul (trace_bound r hr) (pack_bound r hr) hnupos.le (Real.exp_pos _).le)
    ((tuzaPowersGap r hr).trans_le hlow)

end OMATuza

theorem OMA.disproof : ¬ (type_of% @OMA.S_generalized_tuza_conjecture_m_set_transversals.main) := by
  intro hall
  have hgap := OMATuza.large_gap (10^24) le_rfl
  exact hgap.ne (hall _ _ (by norm_num) (by norm_num)).symm
