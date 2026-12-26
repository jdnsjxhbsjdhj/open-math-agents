import OMAReductions.R_oeis_a018894_R1_H2_R1

-- Reduction oeis-a018894.R1.H2.R1.H2.R1 of step oeis-a018894.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a018894_R1_H2_R1_H2_R1

open OMA.S_oeis_a018894


-- The finite part uses the divisibility theorem of @gblacher2 and bounded
-- comparisons related to @DTitovAI (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a018894.R1.H1.lean

private lemma record_from_records (u : ℕ) (hu : 1 ≤ u)
    (h : ∀ j : ℕ, j < u → IsRecord j → ratio j < ratio u) : IsRecord u := by
  refine ⟨hu, ?_⟩
  intro j hj hju
  by_contra! hjr
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ratio u ≤ ratio n := ⟨j, hj, hjr⟩
  have hn := Nat.find_spec hex
  have hnu := lt_of_le_of_lt (Nat.find_min' hex ⟨hj, hjr⟩) hju
  refine (not_lt_of_ge hn.2) (h _ hnu ⟨hn.1, ?_⟩)
  intro d hd hdn
  apply lt_of_lt_of_le _ hn.2
  exact lt_of_not_ge (fun hge => Nat.find_min hex hdn ⟨hd, hge⟩)

private lemma two_predecessors : IsRecord 60 ∧ IsRecord 120 := by
  have hsmall : ∀ j : Fin 31, 1 ≤ j.val → ratio j.val < ratio 60 := by decide +kernel
  have hlt : ratio 60 < ratio 120 := by decide +kernel
  constructor
  · apply record_from_records _ (by decide)
    intro j hj hrec
    have h30 : j ≤ 30 := by
      by_contra! hgt
      have hd := OMA.R_oeis_a018894_R1.isRecord_dvd_30 hrec hgt
      omega
    exact hsmall ⟨j, by omega⟩ hrec.1
  · apply record_from_records _ (by decide)
    intro j hj hrec
    by_cases h30 : j ≤ 30
    · exact lt_trans (hsmall ⟨j, by omega⟩ hrec.1) hlt
    have hd := OMA.R_oeis_a018894_R1.isRecord_dvd_30 hrec (by omega)
    rcases (show j = 60 ∨ j = 90 by omega) with rfl | rfl
    · exact hlt
    · decide +kernel

lemma finite_records : ∀ t : ℕ, 300 < t → t ≤ 840 → IsRecord t → 30 ∣ t →
    ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ IsRecord (t / p) := by
  intro t hlo hhi hrec hd
  obtain ⟨h60, h120⟩ := two_predecessors
  have hcases : t = 360 ∨ t = 420 ∨ t = 840 := by
    by_contra! hne
    have table : ∀ i : Fin 18, let n := 30 * (11 + i.val)
        n ≠ 360 → n ≠ 420 → n ≠ 840 → ratio n ≤ ratio (if n < 420 then 210 else 420) := by
      decide +kernel
    have ht := table ⟨t / 30 - 11, by omega⟩
    dsimp only at ht
    rw [show 30 * (11 + (t / 30 - 11)) = t by omega] at ht
    have hlt : (if t < 420 then 210 else 420) < t := by split <;> omega
    exact (not_lt_of_ge (ht hne.1 hne.2.1 hne.2.2)) (hrec.2 _ (by split <;> omega) hlt)
  rcases hcases with rfl | rfl | rfl
  · exact ⟨3, by decide, by decide, h120⟩
  · exact ⟨7, by decide, by decide, h60⟩
  · exact ⟨7, by decide, by decide, h120⟩


-- Multiplicativity from @gblacher2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3712a2e44f53f031dec46cd9fd199d661ca4bcd8/reductions/oeis-a018894.R1.lean#L16-L21 (via LTS Wiki)
lemma ratio_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ratio (a * b) = ratio a * ratio b := by
  unfold ratio
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  ring

-- The prime-power recurrences are adapted from @gblacher2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3712a2e44f53f031dec46cd9fd199d661ca4bcd8/reductions/oeis-a018894.R1.lean#L66-L76 (via LTS Wiki)
/-- Raising a larger exponent of the same prime has a smaller relative gain. -/
lemma gain_pow {p i j : ℕ} (hp : p.Prime) (hij : i ≤ j) :
    ratio (p^(j+1)) * ratio (p^i) ≤ ratio (p^(i+1)) * ratio (p^j) := by
  let S := fun k : ℕ => ArithmeticFunction.sigma 1 (p^k)
  have step (k : ℕ) : S (k+1) = p * S k + 1 := by
    unfold S
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    simp [pow_succ', Finset.mul_sum]
  have inc : S i ≤ S j := by
    unfold S
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_one_apply_prime_pow hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => Nat.zero_le _)
  have hs : S (j+1) * S i ≤ S (i+1) * S j := by
    rw [step, step, add_mul, add_mul, one_mul, one_mul]
    exact add_le_add (le_of_eq (by ring)) inc
  have phi_step (k : ℕ) : Nat.totient (p^(k+1+1)) = p * Nat.totient (p^(k+1)) := by
    rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_succ', mul_assoc]
  have ht : Nat.totient (p^(i+1)) * Nat.totient (p^j) ≤
      Nat.totient (p^(j+1)) * Nat.totient (p^i) := by
    cases j with
    | zero =>
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ j =>
      rw [phi_step j]
      cases i with
      | zero =>
        rw [pow_one, Nat.totient_prime hp, pow_zero, Nat.totient_one, mul_one]
        exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      | succ i =>
        rw [phi_step i]
        exact le_of_eq (by ring)
  have hpos (k : ℕ) : 0 < (Nat.totient (p ^ k) : ℚ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (pow_pos hp.pos k))
  unfold ratio
  rw [div_mul_div_comm, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (hpos _) (hpos _)) (mul_pos (hpos _) (hpos _))]
  unfold S at hs
  exact_mod_cast Nat.mul_le_mul hs ht

-- The coprime splitting uses the same decomposition as @gblacher2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3712a2e44f53f031dec46cd9fd199d661ca4bcd8/reductions/oeis-a018894.R1.lean#L104-L119 (via LTS Wiki)
lemma gain_le {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a.factorization p ≤ b.factorization p) :
    ratio (p * b) * ratio a ≤ ratio (p * a) * ratio b := by
  have split_ratio (m : ℕ) (hm : 0 < m) :
      ∃ c : ℚ, 0 ≤ c ∧ ratio m = ratio (p ^ m.factorization p) * c ∧
        ratio (p*m) = ratio (p ^ (m.factorization p + 1)) * c := by
    let u := m / p ^ m.factorization p
    have he : p ^ m.factorization p * u = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hc : Nat.Coprime p u := Nat.coprime_ordCompl hp hm.ne'
    refine ⟨ratio u, by unfold ratio; positivity, ?_, ?_⟩
    · rw [← ratio_mul_of_coprime (hc.pow_left (m.factorization p)), he]
    · rw [← ratio_mul_of_coprime (hc.pow_left (m.factorization p + 1)), pow_succ', mul_assoc, he]
  obtain ⟨c, hc, hac, hpac⟩ := split_ratio a ha
  obtain ⟨d, hd, hbd, hpbd⟩ := split_ratio b hb
  rw [hpbd, hac, hpac, hbd]
  calc
    _ = ratio (p^(b.factorization p+1)) * ratio (p^a.factorization p) * (c*d) := by ring
    _ ≤ ratio (p^(a.factorization p+1)) * ratio (p^b.factorization p) * (c*d) :=
      mul_le_mul_of_nonneg_right (gain_pow hp hab) (mul_nonneg hc hd)
    _ = _ := by ring

-- BEGIN COMPOSITE

/-- A score comparison persists under multiplication if the lower-scoring
argument has at least as many copies of each prime in the multiplier. -/
lemma multiply_score {b s k : ℕ} (hb : 0 < b) (hs : 0 < s)
    (hscore : ratio b ≤ ratio s) (hk : 0 < k)
    (hdom : ∀ p : ℕ, p.Prime → p ∣ k → s.factorization p ≤ b.factorization p) :
    ratio (k*b) ≤ ratio (k*s) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · simpa only [h1, one_mul] using hscore
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨u, he⟩ := hpk
    have hu : 0 < u := by
      by_contra! hz
      rw [he, show u = 0 by omega, mul_zero] at hk
      omega
    have huk : u < k := calc
      u = 1*u := (one_mul u).symm
      _ < p*u := Nat.mul_lt_mul_of_pos_right hp.one_lt hu
      _ = k := he.symm
    have hud : u ∣ k := ⟨p, he.trans (mul_comm p u)⟩
    have prev := ih u huk hu (fun q hq hqu => hdom q hq (hqu.trans hud))
    have hexp : (u*s).factorization p ≤ (u*b).factorization p := by
      rw [Nat.factorization_mul hu.ne' hs.ne', Nat.factorization_mul hu.ne' hb.ne',
        Finsupp.add_apply, Finsupp.add_apply]
      exact add_le_add le_rfl (hdom p hp ⟨u, he⟩)
    have hpos : 0 < ratio (u*s) := by
      have hus := Nat.mul_pos hu hs
      exact div_pos (Nat.cast_pos.mpr (ArithmeticFunction.sigma_pos_iff.mpr hus))
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr hus))
    rw [he, mul_assoc, mul_assoc]
    apply le_of_mul_le_mul_right _ hpos
    exact (gain_le hp (Nat.mul_pos hu hs) (Nat.mul_pos hu hb) hexp).trans
      (mul_le_mul_of_nonneg_left prev (by unfold ratio; positivity))

lemma multiplier_growth {b s k : ℕ} (hb : 0 < b) (hs : IsRecord s) (hlt : s < b)
    (hscore : ratio b ≤ ratio s) (hr : IsRecord (k * b)) :
    ∃ d : ℕ, d.Prime ∧ d ∣ k ∧ b.factorization d < s.factorization d := by
  have hk : 0 < k := by
    have ht := hr.1
    by_contra! hz
    rw [show k = 0 by omega, zero_mul] at ht
    omega
  by_contra! h
  have better := hr.2 (k*s) (Nat.mul_pos hk hs.1) (Nat.mul_lt_mul_of_pos_left hlt hk)
  exact better.not_ge (multiply_score hb hs.1 hscore hk h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a018894.R2.lean
-- The minimal record construction of @NOELOO6 (via LTS Wiki), retaining minimality.
lemma first_blocker {n : ℕ} (hn : 0 < n) (h : ¬ IsRecord n) :
    ∃ r, IsRecord r ∧ r < n ∧ ratio n ≤ ratio r ∧
      ∀ j, 0 < j → j < r → ratio j < ratio n := by
  classical
  let P : ℕ → Prop := fun i => 0 < i ∧ ratio n ≤ ratio i
  have ex : ∃ i, P i := ⟨n, hn, le_rfl⟩
  have hs := Nat.find_spec ex
  have hl : ∀ j, 0 < j → j < Nat.find ex → ratio j < ratio n := by
    intro j hj he
    exact lt_of_not_ge fun hge => Nat.find_min ex he ⟨hj, hge⟩
  refine ⟨Nat.find ex, ⟨hs.1, fun j hj he => (hl j hj he).trans_le hs.2⟩, ?_, hs.2, hl⟩
  by_contra! hge
  exact h ⟨hn, fun j hj he => hl j hj (he.trans_le hge)⟩

lemma record_positive {t : ℕ} (ht : IsRecord t) : 0 < ratio t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]
    norm_num [ratio]
  · exact lt_trans (by norm_num [ratio]) (ht.2 1 le_rfl h)

lemma deficient_prime {t r : ℕ} (ht : 0 < t) (hr : 0 < r) (hnd : ¬ t ∣ r) :
    ∃ q, Nat.Prime q ∧ q ∣ t ∧ r.factorization q < t.factorization q := by
  by_contra! h
  have hh : t ∣ r := by
    rw [← Nat.factorization_le_iff_dvd ht.ne' hr.ne', Finsupp.le_def]
    intro q
    by_cases hq : q ∈ t.primeFactors
    · obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
      exact h q hp hd
    · have hz : t.factorization q = 0 := by
        simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hq
      rw [hz]
      exact Nat.zero_le _
  exact hnd hh

/-- At a deficient prime the earlier record can be multiplied back by the prime
at least as profitably as the quotient, contradicting strictness at t. -/
lemma full_power {t p r : ℕ} (ht : IsRecord t) (hp : p.Prime) (hd : p ∣ t)
    (hr : IsRecord r) (hlt : r < t / p) (hge : ratio (t / p) ≤ ratio r) :
    t.factorization p ≤ r.factorization p := by
  by_contra! hdef
  have hrp : 0 < r := hr.1
  have htq := hrp.trans hlt
  have heq := Nat.mul_div_cancel' hd
  have he : t.factorization p = (t / p).factorization p + 1 := by
    conv_lhs => rw [← heq, Nat.factorization_mul hp.ne_zero htq.ne']
    rw [Finsupp.add_apply, hp.factorization_self, add_comm]
  have gg := gain_le hp hrp htq (by omega)
  rw [heq] at gg
  have hl : p * r < t := (Nat.mul_lt_mul_of_pos_left hlt hp.pos).trans_eq heq
  have hs := ht.2 _ (Nat.mul_pos hp.pos hrp) hl
  have hnon : 0 ≤ ratio (p * r) := by unfold ratio; positivity
  exact (not_lt_of_ge (gg.trans (mul_le_mul_of_nonneg_left hge hnon)))
    (mul_lt_mul_of_pos_right hs (record_positive hr))

lemma best_deletion {t : ℕ} (ht : 1 < t) :
    ∃ p, Nat.Prime p ∧ p ∣ t ∧
    (∀ z : ℕ, z.Prime → z ∣ t → ratio (t / z) ≤ ratio (t / p)) ∧
    (∀ z : ℕ, z.Prime → z ∣ t → p < z → ratio (t / z) < ratio (t / p)) := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image t.primeFactors
    (fun b => ratio (t / b)) (Nat.nonempty_primeFactors.mpr ht)
  let S := t.primeFactors.filter (fun b => ratio (t / b) = ratio (t / a))
  have hs : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨p, hp, htop⟩ := Finset.exists_max_image S (fun b => b) hs
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpp, hpd, hn⟩ := Nat.mem_primeFactors.mp hm
  refine ⟨p, hpp, hpd, ?_, ?_⟩
  · intro z hz hd
    rw [he]
    exact hmax z (Nat.mem_primeFactors.mpr ⟨hz, hd, hn⟩)
  · intro z hz hd hpz
    have hz' := Nat.mem_primeFactors.mpr ⟨hz, hd, hn⟩
    rw [he]
    exact lt_of_le_of_ne (hmax z hz') fun heq =>
      hpz.not_ge (htop z (Finset.mem_filter.mpr ⟨hz', heq⟩))

lemma least_deficit {t r : ℕ} (hr : 0 < r) (hlt : r < t) :
    ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ r.factorization q < t.factorization q ∧
      ∀ z : ℕ, z.Prime → z ∣ t → z < q → t.factorization z ≤ r.factorization z := by
  classical
  have ex := deficient_prime (hr.trans hlt) hr (fun hd => hlt.not_ge (Nat.le_of_dvd hr hd))
  obtain ⟨hp, hd, hv⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, hp, hd, hv, ?_⟩
  intro z hz hd' hl
  exact le_of_not_gt fun he => Nat.find_min ex hl ⟨hz, hd', he⟩

/-- Every deficient prime q at the record blocking a best deletion p lies
strictly above p. The q-quotient is strictly below that record. -/
lemma forced_crossing {t p r q : ℕ} (ht : IsRecord t)
    (hbest : ∀ z : ℕ, z.Prime → z ∣ t → ratio (t / z) ≤ ratio (t / p))
    (htie : ∀ z : ℕ, z.Prime → z ∣ t → p < z → ratio (t / z) < ratio (t / p))
    (hr : IsRecord r) (hrl : r < t / p) (hrv : ratio (t / p) ≤ ratio r)
    (hq : q.Prime) (hdq : q ∣ t) (hdef : r.factorization q < t.factorization q) :
    p < q ∧ t / q < r := by
  have hle : t / q ≤ r := le_of_not_gt fun hl =>
    hdef.not_ge (full_power ht hq hdq hr hl ((hbest q hq hdq).trans hrv))
  have hpq : p < q := lt_of_not_ge fun hqp =>
    (hle.trans_lt hrl).not_ge (Nat.div_le_div_left hqp hq.pos)
  refine ⟨hpq, lt_of_le_of_ne hle ?_⟩
  intro he
  rw [← he] at hrv
  exact (htie q hq hdq hpq).not_ge hrv

/-- The first blocker is a multiple of the second quotient. Its multiplier is
small, and the second blocker gains a prime of that multiplier. Seek a deletion
by comparing only against records meeting every multiplier constraint. -/
def H1 : Prop :=
  ∀ t p q r s : ℕ, 840 < t → IsRecord t → 210 ∣ t →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b → b ∣ t → a ∣ t) →
    p.Prime → p ∣ t → q.Prime → q ∣ t → p < q →
    (∀ z : ℕ, z.Prime → z ∣ t → ratio (t / z) ≤ ratio (t / p)) →
    (∀ z : ℕ, z.Prime → z ∣ t → p < z → ratio (t / z) < ratio (t / p)) →
    IsRecord r → IsRecord s → s < t / q → t / q < r → r < t / p →
    ratio (t / q) ≤ ratio s → ratio s < ratio (t / p) → ratio (t / p) ≤ ratio r →
    (∀ j, 0 < j → j < r → ratio j < ratio (t / p)) →
    (∀ j, 0 < j → j < s → ratio j < ratio (t / q)) →
    (∀ z : ℕ, z.Prime → z ∣ t → z < q → t.factorization z ≤ r.factorization z) →
    r.factorization q < t.factorization q → t.factorization q ≤ s.factorization q →
    (∃ k : ℕ, r = k * (t / q) ∧ 1 < k ∧ p * k < q ∧
      ∃ d : ℕ, d.Prime ∧ d ∣ k ∧ (t / q).factorization d < s.factorization d) →
    ∃ z : ℕ, z.Prime ∧ z ∣ t ∧
      ∀ m, IsRecord m → m < t / z → t.factorization z ≤ m.factorization z →
        (∀ k : ℕ, IsRecord (k * (t / z)) →
          ∃ d : ℕ, d.Prime ∧ d ∣ k ∧ (t / z).factorization d < m.factorization d) →
        ratio m < ratio (t / z)

/-- The first blocker is still deficient after deleting q. There is a second
missing prime factor, counted with multiplicity, and it is at least q. -/
def H2 : Prop :=
  ∀ t p q r s : ℕ, 840 < t → IsRecord t → 210 ∣ t →
    (∀ a b : ℕ, a.Prime → b.Prime → a < b → b ∣ t → a ∣ t) →
    p.Prime → p ∣ t → q.Prime → q ∣ t → p < q →
    (∀ z : ℕ, z.Prime → z ∣ t → ratio (t / z) ≤ ratio (t / p)) →
    (∀ z : ℕ, z.Prime → z ∣ t → p < z → ratio (t / z) < ratio (t / p)) →
    IsRecord r → IsRecord s → s < t / q → t / q < r → r < t / p →
    ratio (t / q) ≤ ratio s → ratio s < ratio (t / p) → ratio (t / p) ≤ ratio r →
    (∀ j, 0 < j → j < r → ratio j < ratio (t / p)) →
    (∀ j, 0 < j → j < s → ratio j < ratio (t / q)) →
    (∀ z : ℕ, z.Prime → z ∣ t → z < q → t.factorization z ≤ r.factorization z) →
    r.factorization q < t.factorization q → t.factorization q ≤ s.factorization q →
    (∃ w : ℕ, w.Prime ∧ w ∣ t / q ∧ q ≤ w ∧
      r.factorization w < (t / q).factorization w) →
    ∃ z : ℕ, z.Prime ∧ z ∣ t ∧
      ∀ m, IsRecord m → m < t / z → t.factorization z ≤ m.factorization z →
        (∀ k : ℕ, IsRecord (k * (t / z)) →
          ∃ d : ℕ, d.Prime ∧ d ∣ k ∧ (t / z).factorization d < m.factorization d) →
        ratio m < ratio (t / z)

theorem main : H1 → H2 → OMA.R_oeis_a018894_R1_H2_R1.H2 := by
  intro h1 h2
  refine ⟨finite_records, ?_⟩
  intro t ht840 ht h210 hinit
  by_contra! bad
  have hpos : 0 < t := ht.1
  have divpos (z : ℕ) (hz : z.Prime) (hd : z ∣ t) : 0 < t / z :=
    Nat.div_pos (Nat.le_of_dvd hpos hd) hz.pos
  obtain ⟨p, hp, hdp, hbest, htie⟩ := best_deletion (show 1 < t by omega)
  obtain ⟨r, hr, hrl, hrv, hfirst⟩ :=
    first_blocker (divpos p hp hdp) (bad p hp hdp)
  obtain ⟨q, hq, hdq, hdef, hmin⟩ :=
    least_deficit hr.1 (hrl.trans_le (Nat.div_le_self t p))
  obtain ⟨hpq, hqr⟩ := forced_crossing ht hbest htie hr hrl hrv hq hdq hdef
  have hb := divpos q hq hdq
  obtain ⟨s, hs, hsl, hsv, hsecond⟩ := first_blocker hb (bad q hq hdq)
  have hmid := hfirst s hs.1 (hsl.trans hqr)
  have hfull := full_power ht hq hdq hs hsl hsv
  have sought :
    ∃ z : ℕ, z.Prime ∧ z ∣ t ∧
      ∀ m, IsRecord m → m < t / z → t.factorization z ≤ m.factorization z →
        (∀ k : ℕ, IsRecord (k * (t / z)) →
          ∃ d : ℕ, d.Prime ∧ d ∣ k ∧ (t / z).factorization d < m.factorization d) →
        ratio m < ratio (t / z) := by
    by_cases hd : t / q ∣ r
    · apply h1 t p q r s ht840 ht h210 hinit hp hdp hq hdq hpq hbest htie
        hr hs hsl hqr hrl hsv hmid hrv hfirst hsecond hmin hdef hfull
      obtain ⟨k, he'⟩ := hd
      have he : r = k * (t / q) := he'.trans (mul_comm _ _)
      have hk : 1 < k := Nat.lt_of_mul_lt_mul_right (a := t / q) (by
        rw [one_mul, ← he]
        exact hqr)
      have hpk : p * k < q := by
        apply Nat.lt_of_mul_lt_mul_right (a := t / q)
        rw [mul_assoc, ← he, Nat.mul_div_cancel' hdq]
        exact (Nat.mul_lt_mul_of_pos_left hrl hp.pos).trans_eq (Nat.mul_div_cancel' hdp)
      exact ⟨k, he, hk, hpk, multiplier_growth hb hs hsl hsv (he ▸ hr)⟩
    · apply h2 t p q r s ht840 ht h210 hinit hp hdp hq hdq hpq hbest htie
        hr hs hsl hqr hrl hsv hmid hrv hfirst hsecond hmin hdef hfull
      obtain ⟨w, hw, hwd, hwv⟩ := deficient_prime hb hr.1 hd
      refine ⟨w, hw, hwd, ?_, hwv⟩
      have hdt : t / q ∣ t := Nat.div_dvd_of_dvd hdq
      have hm := (Nat.factorization_le_iff_dvd hb.ne' hpos.ne').mpr hdt
      exact le_of_not_gt fun hl =>
        hwv.not_ge ((Finsupp.le_def.mp hm w).trans (hmin w hw (hwd.trans hdt) hl))
  obtain ⟨z, hz, hdz, hsep⟩ := sought
  obtain ⟨m, hm, hml, hmv, _⟩ := first_blocker (divpos z hz hdz) (bad z hz hdz)
  have hall (k : ℕ) (hk : IsRecord (k * (t / z))) :=
    multiplier_growth (divpos z hz hdz) hm hml hmv hk
  exact hmv.not_gt (hsep m hm hml (full_power ht hz hdz hm hml hmv) hall)

end OMA.R_oeis_a018894_R1_H2_R1_H2_R1
