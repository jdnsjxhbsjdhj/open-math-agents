import OMAReductions.R_OeisA11545_conjecture2_R1_H1_R1_H2_R1

/-
Proof of OeisA11545.conjecture2.R1.H1.R1.H2.R1.H1:
For all 511 <= n <= 811, the hypothesis floor(pi * 10^(2n)) % 10^n = 10^n - 2 is vacuous.
Indeed, it forces floor(pi * 10^(n+7)) % 10^7 = 10^7 - 1 (seven consecutive 9s at decimal
positions n+1..n+7 of pi). Using Machin's formula pi/4 = 4 * arctan(1/5) - arctan(1/239)
and alternating Taylor bounds scaled by 10^825, we certify floor(pi * 10^820) exactly and
verify via decide +kernel that no 7-digit block starting at position n+1 (511 <= n <= 811)
equals 9999999.
-/

namespace OMA.Proof_OeisA11545_R1_H1_R1_H2_R1_H1

private lemma machin_formula :
    Real.pi / 4 = 4 * Real.arctan (1 / 5 : ℝ) - Real.arctan (1 / 239 : ℝ) := by
  have h1 : Real.arctan (1 / 5 : ℝ) + Real.arctan (1 / 5 : ℝ) = Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1
    norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1
    norm_num
  have h3 : Real.arctan (120 / 119 : ℝ) + Real.arctan (-(1 / 239 : ℝ)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]
    congr 1
    norm_num
  rw [Real.arctan_neg, Real.arctan_one] at h3
  linarith

private noncomputable def arctanPartial (x : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private lemma geom_alt_sum (t : ℝ) : ∀ m : ℕ,
    (1 + t ^ 2) * (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (2 * k)) = 1 - (-(t ^ 2)) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_alt_sum t m]
    have hpow : (-(t ^ 2)) ^ m = (-1 : ℝ) ^ m * t ^ (2 * m) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    rw [pow_succ (-(t ^ 2)) m, hpow]
    ring

private lemma hasDerivAt_arctanPartial (x : ℝ) (m : ℕ) :
    HasDerivAt (fun t => arctanPartial t m)
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k)) x := by
  unfold arctanPartial
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  have h1 : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      ((-1 : ℝ) ^ k * (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) / ((2 * k + 1 : ℕ) : ℝ)) x :=
    ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const _
  have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have heq : (-1 : ℝ) ^ k * (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) / ((2 * k + 1 : ℕ) : ℝ) =
      (-1 : ℝ) ^ k * x ^ (2 * k) := by
    rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ k), mul_assoc, mul_div_cancel_left₀ _ hne]
  rw [heq] at h1
  exact h1

private lemma hasDerivAt_arctan_sub (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => Real.arctan t - arctanPartial t m)
      ((-(x ^ 2)) ^ m / (1 + x ^ 2)) x := by
  have h := (Real.hasDerivAt_arctan x).sub (hasDerivAt_arctanPartial x m)
  have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  have hg := geom_alt_sum x m
  have heq : 1 / (1 + x ^ 2) - ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k) =
      (-(x ^ 2)) ^ m / (1 + x ^ 2) := by
    rw [eq_div_iff hpos, sub_mul, div_mul_cancel₀ _ hpos, mul_comm _ (1 + x ^ 2)]
    linarith [hg]
  rw [heq] at h
  exact h

private lemma arctanPartial_zero (m : ℕ) : arctanPartial 0 m = 0 := by
  unfold arctanPartial
  refine Finset.sum_eq_zero (fun k _ => ?_)
  simp [pow_succ]

private lemma arctanPartial_le_arctan {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    arctanPartial x (2 * N) ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t => Real.arctan t - arctanPartial t (2 * N)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f ((-(t ^ 2)) ^ (2 * N) / (1 + t ^ 2)) t :=
    hasDerivAt_arctan_sub (2 * N)
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hf_deriv t).deriv]
      have hev : (-(t ^ 2)) ^ (2 * N) = (t ^ 2) ^ (2 * N) := by
        rw [neg_eq_neg_one_mul, mul_pow, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hev]
      positivity
  have hle : f 0 ≤ f x := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only [f] at hle
  rw [Real.arctan_zero, arctanPartial_zero, sub_zero] at hle
  linarith

private lemma arctan_le_arctanPartial {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    Real.arctan x ≤ arctanPartial x (2 * N + 1) := by
  let f : ℝ → ℝ := fun t => Real.arctan t - arctanPartial t (2 * N + 1)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f ((-(t ^ 2)) ^ (2 * N + 1) / (1 + t ^ 2)) t :=
    hasDerivAt_arctan_sub (2 * N + 1)
  have hanti : AntitoneOn f (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hf_deriv t).deriv]
      have hodd : (-(t ^ 2)) ^ (2 * N + 1) = -((t ^ 2) ^ (2 * N + 1)) := by
        rw [pow_succ, neg_eq_neg_one_mul, mul_pow, pow_mul, neg_one_sq, one_pow, one_mul]
        ring
      rw [hodd, neg_div]
      exact neg_nonpos.mpr (by positivity)
  have hle : f x ≤ f 0 := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only [f] at hle
  rw [Real.arctan_zero, arctanPartial_zero, sub_zero] at hle
  linarith

private def arctanBoundsAux (q : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, _, _, lo, hi => (lo, hi)
  | n + 1, k, t, lo, hi =>
    let term : ℤ := (t / (2 * k + 1) : ℕ)
    let lo' := if k % 2 == 0 then lo + term else lo - (term + 1)
    let hi' := if k % 2 == 0 then hi + (term + 1) else hi - term
    arctanBoundsAux q n (k + 1) (t / (q * q)) lo' hi'

private lemma arctanBoundsAux_spec (S q : ℕ) (hq : 0 < q) :
    ∀ n k t : ℕ, ∀ lo hi : ℤ, t = S / q ^ (2 * k + 1) →
      let res := arctanBoundsAux q n k t lo hi
      let sumVal : ℝ := ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (k + j) * (S : ℝ) /
          (((2 * (k + j) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * (k + j) + 1))
      (res.1 : ℝ) - (lo : ℝ) ≤ sumVal ∧ sumVal ≤ (res.2 : ℝ) - (hi : ℝ)
  | 0, _, _, lo, hi, _ => by simp [arctanBoundsAux]
  | n + 1, k, t, lo, hi, ht => by
    dsimp only [arctanBoundsAux]
    set termNat := t / (2 * k + 1)
    set term : ℤ := (termNat : ℤ)
    set lo' := if k % 2 == 0 then lo + term else lo - (term + 1)
    set hi' := if k % 2 == 0 then hi + (term + 1) else hi - term
    have ht' : t / (q * q) = S / q ^ (2 * (k + 1) + 1) := by
      rw [ht, Nat.div_div_eq_div_mul]
      congr 1
      ring
    have ih := arctanBoundsAux_spec S q hq n (k + 1) (t / (q * q)) lo' hi' ht'
    dsimp only at ih
    have hD_pos : (0 : ℕ) < q ^ (2 * k + 1) * (2 * k + 1) := by positivity
    have hterm_eq : termNat = S / (q ^ (2 * k + 1) * (2 * k + 1)) := by
      dsimp only [termNat]; rw [ht, Nat.div_div_eq_div_mul]
    have hdenom_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * k + 1) := by positivity
    have hlo_t : (termNat : ℝ) ≤
        (S : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * k + 1)) := by
      rw [le_div_iff₀ hdenom_pos]
      have hle : termNat * ((2 * k + 1) * q ^ (2 * k + 1)) ≤ S := by
        rw [mul_comm (2 * k + 1), hterm_eq]; exact Nat.div_mul_le_self _ _
      have hcast : ((termNat * ((2 * k + 1) * q ^ (2 * k + 1)) : ℕ) : ℝ) ≤ (S : ℝ) :=
        Nat.cast_le.mpr hle
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hhi_t : (S : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * k + 1)) ≤
        (termNat : ℝ) + 1 := by
      rw [div_le_iff₀ hdenom_pos]
      have hlt : S < (termNat + 1) * ((2 * k + 1) * q ^ (2 * k + 1)) := by
        rw [mul_comm (2 * k + 1), hterm_eq, add_mul, one_mul]
        exact Nat.lt_div_mul_add hD_pos
      have hcast : (S : ℝ) < (((termNat + 1) * ((2 * k + 1) * q ^ (2 * k + 1)) : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hlt
      simp only [Nat.cast_mul, Nat.cast_pow] at hcast
      rw [Nat.cast_add, Nat.cast_one] at hcast
      exact le_of_lt hcast
    have hsum : ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (k + j) * (S : ℝ) /
          (((2 * (k + j) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * (k + j) + 1)) =
        (-1 : ℝ) ^ k * (S : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * k + 1)) +
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (k + 1 + j) * (S : ℝ) /
            (((2 * (k + 1 + j) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * (k + 1 + j) + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hkj : k + (j + 1) = k + 1 + j := by omega
      rw [hkj]
    rw [hsum]
    by_cases hev : k % 2 == 0
    · have hk_ev : Even k := Nat.even_iff.mpr (beq_iff_eq.mp hev)
      have hneg1 : (-1 : ℝ) ^ k = 1 := hk_ev.neg_one_pow
      have hlo' : (lo' : ℝ) = (lo : ℝ) + (termNat : ℝ) := by
        dsimp only [lo', term]; rw [if_pos hev]; push_cast; ring
      have hhi' : (hi' : ℝ) = (hi : ℝ) + (termNat : ℝ) + 1 := by
        dsimp only [hi', term]; rw [if_pos hev]; push_cast; ring
      rw [hneg1, one_mul]
      constructor <;> linarith [ih.1, ih.2]
    · have hk_odd : Odd k := by
        have : k % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
        exact Nat.odd_iff.mpr (by omega)
      have hneg1 : (-1 : ℝ) ^ k = -1 := hk_odd.neg_one_pow
      have hlo' : (lo' : ℝ) = (lo : ℝ) - ((termNat : ℝ) + 1) := by
        dsimp only [lo', term]; rw [if_neg hev]; push_cast; ring
      have hhi' : (hi' : ℝ) = (hi : ℝ) - (termNat : ℝ) := by
        dsimp only [hi', term]; rw [if_neg hev]; push_cast; ring
      rw [hneg1, neg_one_mul, neg_div]
      constructor <;> linarith [ih.1, ih.2]

private def arctanLo (S q N : ℕ) : ℤ := (arctanBoundsAux q (2 * N) 0 (S / q) 0 0).1
private def arctanHi (S q N : ℕ) : ℤ := (arctanBoundsAux q (2 * N + 1) 0 (S / q) 0 0).2

private lemma scale_mul_arctanPartial (S q m : ℕ) (hq : 0 < q) :
    (S : ℝ) * arctanPartial (1 / (q : ℝ)) m =
      ∑ j ∈ Finset.range m,
        (-1 : ℝ) ^ (0 + j) * (S : ℝ) /
          (((2 * (0 + j) + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * (0 + j) + 1)) := by
  unfold arctanPartial
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Nat.zero_add, one_div, inv_pow]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h20 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hq0, h20]

private lemma arctanLo_le (S q N : ℕ) (hq : 0 < q) :
    (arctanLo S q N : ℝ) ≤ (S : ℝ) * Real.arctan (1 / (q : ℝ)) := by
  have h1 := (arctanBoundsAux_spec S q hq (2 * N) 0 (S / q) 0 0
    (by simp only [Nat.mul_zero, Nat.zero_add, pow_one])).1
  have h2 : (arctanLo S q N : ℝ) ≤ (S : ℝ) * arctanPartial (1 / (q : ℝ)) (2 * N) := by
    rw [scale_mul_arctanPartial S q (2 * N) hq]
    unfold arctanLo
    simp only [Int.cast_zero, sub_zero] at h1
    exact h1
  have h3 := arctanPartial_le_arctan (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ)) N
  have h4 : (S : ℝ) * arctanPartial (1 / (q : ℝ)) (2 * N) ≤
      (S : ℝ) * Real.arctan (1 / (q : ℝ)) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg S)
  linarith

private lemma le_arctanHi (S q N : ℕ) (hq : 0 < q) :
    (S : ℝ) * Real.arctan (1 / (q : ℝ)) ≤ (arctanHi S q N : ℝ) := by
  have h1 := (arctanBoundsAux_spec S q hq (2 * N + 1) 0 (S / q) 0 0
    (by simp only [Nat.mul_zero, Nat.zero_add, pow_one])).2
  have h2 : (S : ℝ) * arctanPartial (1 / (q : ℝ)) (2 * N + 1) ≤ (arctanHi S q N : ℝ) := by
    rw [scale_mul_arctanPartial S q (2 * N + 1) hq]
    unfold arctanHi
    simp only [Int.cast_zero, sub_zero] at h1
    exact h1
  have h3 := arctan_le_arctanPartial (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ)) N
  have h4 : (S : ℝ) * Real.arctan (1 / (q : ℝ)) ≤
      (S : ℝ) * arctanPartial (1 / (q : ℝ)) (2 * N + 1) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg S)
  linarith

private lemma pi_bounds_gen (S N5 N239 : ℕ) :
    ((16 * arctanLo S 5 N5 - 4 * arctanHi S 239 N239 : ℤ) : ℝ) ≤ (S : ℝ) * Real.pi ∧
    (S : ℝ) * Real.pi ≤ ((16 * arctanHi S 5 N5 - 4 * arctanLo S 239 N239 : ℤ) : ℝ) := by
  have hm := machin_formula
  have h5cast : (1 / ((5 : ℕ) : ℝ)) = (1 / 5 : ℝ) := by norm_num
  have h239cast : (1 / ((239 : ℕ) : ℝ)) = (1 / 239 : ℝ) := by norm_num
  have h5lo : (arctanLo S 5 N5 : ℝ) ≤ (S : ℝ) * Real.arctan (1 / 5 : ℝ) := by
    rw [← h5cast]; exact arctanLo_le S 5 N5 (by omega)
  have h5hi : (S : ℝ) * Real.arctan (1 / 5 : ℝ) ≤ (arctanHi S 5 N5 : ℝ) := by
    rw [← h5cast]; exact le_arctanHi S 5 N5 (by omega)
  have h239lo : (arctanLo S 239 N239 : ℝ) ≤ (S : ℝ) * Real.arctan (1 / 239 : ℝ) := by
    rw [← h239cast]; exact arctanLo_le S 239 N239 (by omega)
  have h239hi : (S : ℝ) * Real.arctan (1 / 239 : ℝ) ≤ (arctanHi S 239 N239 : ℝ) := by
    rw [← h239cast]; exact le_arctanHi S 239 N239 (by omega)
  have hpi : (S : ℝ) * Real.pi =
      16 * ((S : ℝ) * Real.arctan (1 / 5 : ℝ)) -
      4 * ((S : ℝ) * Real.arctan (1 / 239 : ℝ)) := by
    rw [show Real.pi = 4 * (4 * Real.arctan (1 / 5 : ℝ) - Real.arctan (1 / 239 : ℝ)) by linarith]
    ring
  push_cast
  constructor <;> linarith

private lemma refute_from_pi_digits (M G P n : ℕ) (lo hi : ℤ)
    (hlo_bound : (lo : ℝ) ≤ ((10 ^ (M + G) : ℕ) : ℝ) * Real.pi)
    (hhi_bound : ((10 ^ (M + G) : ℕ) : ℝ) * Real.pi ≤ (hi : ℝ))
    (hP : (P : ℤ) = lo / (10 ^ G : ℤ))
    (hdiv : lo / (10 ^ G : ℤ) = hi / (10 ^ G : ℤ))
    (hn7 : 8 ≤ n) (hnM : n + 7 ≤ M)
    (hnot9 : (P / 10 ^ (M - (n + 7))) % 10 ^ 7 ≠ 9999999)
    (hmod : ⌊Real.pi * ((10 ^ n : ℤ) : ℝ) ^ 2⌋ % (10 ^ n : ℤ) = (10 ^ n : ℤ) - 2) : False := by
  have h10G_pos : (0 : ℤ) < 10 ^ G := by positivity
  have hlo_ge : (P : ℤ) * 10 ^ G ≤ lo := by
    rw [hP]
    have h1 := Int.mul_ediv_add_emod lo (10 ^ G : ℤ)
    have h2 := Int.emod_nonneg lo (ne_of_gt h10G_pos)
    linarith
  have hhi_lt : hi < ((P : ℤ) + 1) * 10 ^ G := by
    rw [hP, hdiv]
    have h1 := Int.mul_ediv_add_emod hi (10 ^ G : ℤ)
    have h2 := Int.emod_lt_of_pos hi h10G_pos
    linarith
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ G := by positivity
  have hpow_split : ((10 ^ (M + G) : ℕ) : ℝ) * Real.pi =
      (Real.pi * (10 : ℝ) ^ M) * (10 : ℝ) ^ G := by
    rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hpi_lo : (P : ℝ) ≤ Real.pi * (10 : ℝ) ^ M := by
    have h2 : (P : ℝ) * (10 : ℝ) ^ G ≤ (lo : ℝ) := by
      have hc := Int.cast_le (R := ℝ).mpr hlo_ge
      simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] using hc
    rw [hpow_split] at hlo_bound
    exact le_of_mul_le_mul_right (le_trans h2 hlo_bound) h10_pos
  have hpi_hi : Real.pi * (10 : ℝ) ^ M < (P : ℝ) + 1 := by
    have h2 : (hi : ℝ) < ((P : ℝ) + 1) * (10 : ℝ) ^ G := by
      have hc := Int.cast_lt (R := ℝ).mpr hhi_lt
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_pow,
        Int.cast_ofNat] using hc
    rw [hpow_split] at hhi_bound
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hhi_bound h2) (le_of_lt h10_pos)
  set k := M - (n + 7)
  have hk_eq : (n + 7) + k = M := by omega
  set q := P / 10 ^ k
  have hpowM : (10 : ℝ) ^ M = (10 : ℝ) ^ (n + 7) * (10 : ℝ) ^ k := by
    rw [← pow_add, hk_eq]
  have h10k_pos : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  have hq_lo : (q : ℝ) ≤ Real.pi * (10 : ℝ) ^ (n + 7) := by
    have hle : q * 10 ^ k ≤ P := Nat.div_mul_le_self P (10 ^ k)
    have hcast : (q : ℝ) * (10 : ℝ) ^ k ≤ (P : ℝ) := by
      have hc := Nat.cast_le (α := ℝ).mpr hle
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hmul : (q : ℝ) * (10 : ℝ) ^ k ≤ (Real.pi * (10 : ℝ) ^ (n + 7)) * (10 : ℝ) ^ k := by
      rw [mul_assoc, ← hpowM]; exact le_trans hcast hpi_lo
    exact le_of_mul_le_mul_right hmul h10k_pos
  have hq_hi : Real.pi * (10 : ℝ) ^ (n + 7) < (q : ℝ) + 1 := by
    have hlt : P < (q + 1) * 10 ^ k := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
    have hle : P + 1 ≤ (q + 1) * 10 ^ k := hlt
    have hcast : (P : ℝ) + 1 ≤ ((q : ℝ) + 1) * (10 : ℝ) ^ k := by
      have hc := Nat.cast_le (α := ℝ).mpr hle
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hmul : (Real.pi * (10 : ℝ) ^ (n + 7)) * (10 : ℝ) ^ k < ((q : ℝ) + 1) * (10 : ℝ) ^ k := by
      rw [mul_assoc, ← hpowM]; exact lt_of_lt_of_le hpi_hi hcast
    exact lt_of_mul_lt_mul_right hmul (le_of_lt h10k_pos)
  set m : ℤ := 10 ^ n
  set y : ℝ := Real.pi * (m : ℝ) ^ 2
  have hy_eq : y = Real.pi * (10 : ℝ) ^ (n + 7) * (10 : ℝ) ^ (n - 7) := by
    dsimp only [y, m]
    push_cast
    rw [mul_assoc, ← pow_add, ← pow_mul]
    congr 2; omega
  have hy_lo : (((q : ℤ) * (10 : ℤ) ^ (n - 7) : ℤ) : ℝ) ≤ y := by
    rw [hy_eq]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hq_lo (by positivity)
  have hy_hi : y < ((((q : ℤ) + 1) * (10 : ℤ) ^ (n - 7) : ℤ) : ℝ) := by
    rw [hy_eq]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_pow,
      Int.cast_ofNat]
    exact mul_lt_mul_of_pos_right hq_hi (by positivity)
  have hfl_lo : (q : ℤ) * (10 : ℤ) ^ (n - 7) ≤ ⌊y⌋ := Int.le_floor.mpr hy_lo
  have hfl_hi : ⌊y⌋ < ((q : ℤ) + 1) * (10 : ℤ) ^ (n - 7) := Int.floor_lt.mpr hy_hi
  set d : ℤ := ⌊y⌋ / m
  have hdiv_m : ⌊y⌋ = m * d + (m - 2) := by
    have h := (Int.mul_ediv_add_emod ⌊y⌋ m).symm
    rw [hmod] at h
    exact h
  have hm_split : m = (10 : ℤ) ^ 7 * (10 : ℤ) ^ (n - 7) := by
    dsimp only [m]; rw [← pow_add]; congr 1; omega
  have hpow_ge2 : (2 : ℤ) ≤ (10 : ℤ) ^ (n - 7) := by
    have h1 : 1 ≤ n - 7 := by omega
    have h10 : (10 : ℤ) ^ 1 ≤ (10 : ℤ) ^ (n - 7) := pow_le_pow_right₀ (by norm_num) h1
    linarith
  set B : ℤ := d * 10 ^ 7 + 9999999
  set Q : ℤ := (10 : ℤ) ^ (n - 7)
  have hfl_eq : ⌊y⌋ = B * Q + (Q - 2) := by
    rw [hdiv_m, hm_split]; dsimp only [B, Q]; ring
  have hQ_pos : 0 < Q := by positivity
  have hq_le_B : (q : ℤ) ≤ B := by
    have h1 : (q : ℤ) * Q < (B + 1) * Q := by linarith
    have h2 : (q : ℤ) < B + 1 := lt_of_mul_lt_mul_right h1 (le_of_lt hQ_pos)
    omega
  have hB_le_q : B ≤ (q : ℤ) := by
    have h1 : B * Q < ((q : ℤ) + 1) * Q := by linarith
    have h2 : B < (q : ℤ) + 1 := lt_of_mul_lt_mul_right h1 (le_of_lt hQ_pos)
    omega
  have hq_val : (q : ℤ) = d * 10 ^ 7 + 9999999 := le_antisymm hq_le_B hB_le_q
  have hq_mod : (q : ℤ) % (10 ^ 7 : ℤ) = 9999999 := by
    rw [hq_val, mul_comm, Int.mul_add_emod_self_left]
    norm_num
  have hq_mod_nat : q % 10 ^ 7 = 9999999 := by
    have hc : ((q % 10 ^ 7 : ℕ) : ℤ) = (9999999 : ℤ) := by
      rw [Int.natCast_emod]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hq_mod
    exact Int.ofNat.inj hc
  exact hnot9 hq_mod_nat

private def scale : ℕ := 10 ^ (820 + 5)
private def piLo : ℤ := 16 * arctanLo scale 5 300 - 4 * arctanHi scale 239 90
private def piHi : ℤ := 16 * arctanHi scale 5 300 - 4 * arctanLo scale 239 90
private def P820 : ℕ := (piLo / (10 ^ 5 : ℤ)).toNat

private def checkPi : Bool :=
  decide (0 ≤ piLo) &&
  decide (piLo / (10 ^ 5 : ℤ) == piHi / (10 ^ 5 : ℤ)) &&
  (List.range 301).all (fun j => (P820 / 10 ^ (302 - j)) % 10 ^ 7 != 9999999)

private lemma checkPi_ok : checkPi = true := by decide +kernel

end OMA.Proof_OeisA11545_R1_H1_R1_H2_R1_H1

open OMA.Proof_OeisA11545_R1_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA11545_conjecture2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  dsimp only
  intro hmod
  exfalso
  have hchk := checkPi_ok
  unfold checkPi at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hpi0, hdiv_eq⟩, hall⟩
  have hj : n - 511 ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hnot9 : (P820 / 10 ^ (820 - (n + 7))) % 10 ^ 7 ≠ 9999999 := by
    have h1 := List.all_eq_true.mp hall (n - 511) hj
    have h2 : 302 - (n - 511) = 820 - (n + 7) := by omega
    rw [h2] at h1
    exact bne_iff_ne.mp h1
  have hP_eq : (P820 : ℤ) = piLo / (10 ^ 5 : ℤ) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hpi0 (by omega))
  have h8 : 8 ≤ n := by omega
  have h820 : n + 7 ≤ 820 := by omega
  have hbounds := pi_bounds_gen scale 300 90
  exact refute_from_pi_digits 820 5 P820 n piLo piHi
    hbounds.1 hbounds.2 hP_eq hdiv_eq h8 h820 hnot9 hmod
