import OMAReductions.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1

-- Step the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027.R1.H2: hypothesis H2 of reduction the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027.R1
-- Credit: @lania980
-- Assisted by OpenAI Codex (GPT-6)
-- H2 := ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, k + 2 ≤ n → n < k + Sk k + 1 - delta k → ¬ Good k n

/-
The witness and valuation trap are adapted from Theorem A, sections 2-3, in
test27818's finite-averaging-research (composite critical scale, 2026-09-12).
https://github.com/test27818/finite-averaging-research/blob/bf76ecd117445334faae641ae38e73619ea114a6/archive/2026-09-07/3-3-triple-average-research-note/outputs/general_arity/composite_critical_scale_and_conjecture.md
The initial vector verification follows the method of @PaulClark4AWC's
not_good_succ in R1. For the remaining boundary, an affine variant of
the valuation argument and a real interval estimate rule out zero blocks
even when D + 1 is a power of p and p divides the arity exactly once.
-/

namespace OMA

open OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

/-- A block of k negative units, one exterior entry k and at least one zero.
The difference of a zero and a negative unit makes the radical test automatic. -/
lemma av_init {n k p b : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (hd : p^b ∣ k) (hg : Good k n) :
    ∃ (x : Fin n → ℚ) (B : Finset (Fin n)) (z : Fin n → ℤ),
      B.card = k ∧ (∑ i, x i) = 0 ∧ Mixable k x ∧ (∀ i, x i = (z i : ℚ)) ∧
      (∀ i ∈ B, z i = -1) ∧ (∀ i ∉ B, (↑(p^b) : ℤ) ∣ z i) := by
  obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := k)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have hBc : 2 ≤ Bᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hB]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < Bᶜ.card by omega)
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (show 0 < (Bᶜ.erase j).card by
    rw [Finset.card_erase_of_mem hj]
    omega)
  obtain ⟨hmj, hmB⟩ := Finset.mem_erase.mp hm
  let z := fun a : Fin n => if a ∈ B then (-1 : ℤ) else if a = j then (k : ℤ) else 0
  let x := fun a => (z a : ℚ)
  have hzi : z i = -1 := if_pos hi
  have hzm : z m = 0 := by simp [z, Finset.mem_compl.mp hmB, hmj]
  have hs : ∑ a, x a = 0 := by
    rw [← Finset.sum_add_sum_compl B]
    have ha : ∑ a ∈ B, x a = -(k : ℚ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℚ))
        (fun a ha => by simp [x, z, ha]), Finset.sum_const, hB, nsmul_eq_mul]
      ring
    have hb : ∑ a ∈ Bᶜ, x a = (k : ℚ) := by
      rw [Finset.sum_eq_single_of_mem j hj]
      · simp [x, z, Finset.mem_compl.mp hj]
      · intro a ha haj
        simp [x, z, Finset.mem_compl.mp ha, haj]
    rw [ha, hb, neg_add_cancel]
  have hv : IsPrimitiveVector x z := by
    refine ⟨⟨1, one_ne_zero, fun a => by simp [mean, hs, x]⟩, ?_⟩
    have hu : Finset.univ.gcd z ∣ z i := Finset.gcd_dvd (Finset.mem_univ i)
    rw [hzi, dvd_neg] at hu
    exact Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self
      (Finset.normalize_gcd (s := Finset.univ) (f := z))) hu
  have hG : G z = 1 := by
    have hu : G z ∣ (z m - z i).natAbs :=
      Finset.gcd_dvd (f := fun q : Fin n × Fin n => (z q.1 - z q.2).natAbs)
        (Finset.mem_univ (m, i))
    exact Nat.dvd_one.mp (by simpa [hzi, hzm] using hu)
  have hne : x i ≠ x m := by simp [x, hzi, hzm]
  have hmix : Mixable k x :=
    (hg x ⟨i, m, hne⟩ z hv).2 (by simp [hG, rad])
  refine ⟨x, B, z, hB, hs, hmix, fun _ => rfl, fun a ha => if_pos ha, ?_⟩
  intro a ha
  unfold z
  rw [if_neg ha]
  split
  · exact_mod_cast hd
  · exact dvd_zero _

/-- During the first `r` steps after the reset, the new state admits a common
rescaling with every entry in one of two intervals disjoint from zero. -/
lemma av_real {n k p D r t : ℕ} (hp : p.Prime) (hD : D + 1 = p^r)
    (hr : 2 ≤ r) (hk : k = p * D) (hn : n = k + p) (ht : t < r)
    (S : Finset (Fin n)) (hS : S.card = k) (x : Fin n → ℚ) (h0 : ∑ i, x i = 0)
    (hx : ∃ c : ℚ, c ≠ 0 ∧ ∀ i,
      (-1 ≤ c * x i ∧ c * x i < 0 ∧ (D:ℚ)*(c * x i) ≤ -(↑(p^(r-t)-1 : ℕ) : ℚ)) ∨
      ((↑(p^(r-t)-1 : ℕ) : ℚ) ≤ c * x i ∧ c * x i ≤ D ∧
        (0 < t → (↑(p^(r-t)-1 : ℕ) : ℚ) < c * x i))) :
    let y := fun i => if i ∈ S then (∑ j ∈ S, x j) / k else x i
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i,
      (-1 ≤ c * y i ∧ c * y i < 0 ∧ (D:ℚ)*(c * y i) ≤ -(↑(p^(r-(t+1))-1 : ℕ) : ℚ)) ∨
      ((↑(p^(r-(t+1))-1 : ℕ) : ℚ) ≤ c * y i ∧ c * y i ≤ D ∧
        (0 < t+1 → (↑(p^(r-(t+1))-1 : ℕ) : ℚ) < c * y i)) := by
  let A : ℚ := ↑(p^(r-t)-1 : ℕ)
  let B : ℚ := ↑(p^(r-(t+1))-1 : ℕ)
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hD0 : (0 : ℚ) < D := by
    have := Nat.le_self_pow (show r ≠ 0 by omega) p
    have := hp.two_le
    exact_mod_cast (show 0 < D by omega)
  have hB : 0 ≤ B := by unfold B; positivity
  have hAB : A + 1 = p * (B + 1) := by
    have h : p^(r-t) - 1 + 1 = p * (p^(r-(t+1))-1 + 1) := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos),
        Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos),
        show r - t = r - (t + 1) + 1 by omega, pow_succ']
    unfold A B
    exact_mod_cast h
  have hlt : B < A := by nlinarith
  have hpos : ∀ v : ℚ, A ≤ v → (0 < t → A < v) → (p : ℚ) - 1 < v := by
    intro v hv hstrict
    by_cases h : 0 < t
    · nlinarith [hstrict h]
    · have hB1 : 1 ≤ B := by
        have := Nat.le_self_pow (show r - (t + 1) ≠ 0 by omega) p
        have := hp.two_le
        unfold B
        exact_mod_cast (show 1 ≤ p^(r-(t+1))-1 by omega)
      nlinarith
  -- The omitted sum determines the new block because the whole sum is zero.
  obtain ⟨c, hc, H⟩ := hx
  let v := fun i => c * x i
  let L := ∑ i ∈ Sᶜ, v i
  have hcard : Sᶜ.card = p := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
    omega
  have hblock : c * ((∑ j ∈ S, x j) / k) = -L / ((p : ℚ) * D) := by
    have hs : (∑ j ∈ S, x j) = -∑ j ∈ Sᶜ, x j := by
      apply eq_neg_of_add_eq_zero_left
      rw [Finset.sum_add_sum_compl, h0]
    unfold L v
    rw [← mul_div_assoc, hs, ← Finset.mul_sum, mul_neg, hk, Nat.cast_mul]
  have hbounds (i : Fin n) : -1 ≤ v i ∧ v i ≤ D := by
    change -1 ≤ c * x i ∧ c * x i ≤ D
    rcases H i with h | h
    · exact ⟨h.1, h.2.1.le.trans hD0.le⟩
    · exact ⟨by linarith only [h.1, hlt, hB], h.2.1⟩
  dsimp only
  by_cases h : ∃ i ∈ Sᶜ, A ≤ v i
  · -- A positive omitted entry outweighs all possible negative terms.
    obtain ⟨j, hj, hAj⟩ := h
    have hj' : (p : ℚ) - 1 < v j := by
      apply hpos _ hAj
      rcases H j with h | h
      · exact False.elim (not_lt_of_ge (hB.trans (hlt.le.trans hAj)) h.2.1)
      · exact h.2.2
    have hone : v j + 1 ≤ L + p := by
      have hs := Finset.single_le_sum (f := fun i => v i + 1)
        (fun i _ => by linarith only [(hbounds i).1]) hj
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at hs
      exact hs
    have hL : 0 < L := by linarith only [hj', hone]
    have hL' : (p : ℚ) * B ≤ L := by linarith only [hAB, hAj, hone]
    have hmax : L ≤ (p : ℚ) * D := by
      have hs := Finset.sum_le_card_nsmul Sᶜ v (D : ℚ) (fun i _ => (hbounds i).2)
      rw [hcard, nsmul_eq_mul] at hs
      exact hs
    refine ⟨c, hc, fun i => ?_⟩
    by_cases hi : i ∈ S
    · rw [if_pos hi, hblock]
      have hden := mul_pos hp0 hD0
      left
      refine ⟨(le_div_iff₀ hden).mpr ?_, div_neg_of_neg_of_pos (neg_lt_zero.mpr hL) hden, ?_⟩
      · linarith only [hmax]
      · rw [← mul_div_assoc, mul_comm (p : ℚ), mul_div_mul_left _ _ hD0.ne']
        apply (div_le_iff₀ hp0).mpr
        change -L ≤ -B * p
        linarith only [hL']
    · rw [if_neg hi]
      rcases H i with h | h
      · exact Or.inl ⟨h.1, h.2.1, h.2.2.trans (neg_le_neg hlt.le)⟩
      · exact Or.inr ⟨hlt.le.trans h.1, h.2.1, fun _ => hlt.trans_le h.1⟩
  · -- If all omitted entries are negative, rescale by -D.
    have hneg (i : Fin n) (hi : i ∈ Sᶜ) :
        -1 ≤ v i ∧ v i < 0 ∧ D * v i ≤ -A :=
      (H i).resolve_right (fun h' => h ⟨i, hi, h'.1⟩)
    have hL : L < 0 := Finset.sum_neg (fun i hi => (hneg i hi).2.1)
      (Finset.card_pos.mp (by rw [hcard]; exact hp.pos))
    have hmin : (p : ℚ) * (-1) ≤ L := by
      have hs : (∑ _i ∈ Sᶜ, (-1 : ℚ)) ≤ L :=
        Finset.sum_le_sum (fun i hi => (hneg i hi).1)
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs
      exact hs
    have hmax : (D : ℚ) * L ≤ p * (-A) := by
      have hs := Finset.sum_le_card_nsmul Sᶜ (fun i => (D : ℚ) * v i) (-A)
        (fun i hi => (hneg i hi).2.2)
      rw [← Finset.mul_sum, hcard, nsmul_eq_mul] at hs
      exact hs
    refine ⟨-(D : ℚ) * c, mul_ne_zero (neg_ne_zero.mpr hD0.ne') hc, fun i => ?_⟩
    rw [mul_assoc]
    by_cases hi : i ∈ S
    · rw [if_pos hi, hblock, ← mul_div_assoc, neg_mul_neg, mul_comm (p : ℚ),
        mul_div_mul_left _ _ hD0.ne']
      left
      refine ⟨(le_div_iff₀ hp0).mpr ?_, div_neg_of_neg_of_pos hL hp0, ?_⟩
      · linarith only [hmin]
      · rw [← mul_div_assoc]
        apply (div_le_iff₀ hp0).mpr
        change (D : ℚ) * L ≤ -B * p
        nlinarith only [hmax, hp0, hlt]
    · rw [if_neg hi]
      obtain ⟨hl, _, hu⟩ := hneg i (Finset.mem_compl.mpr hi)
      have hi' : B < -(D : ℚ) * v i := by linarith only [hlt, hu]
      have hi'' : -(D : ℚ) * v i ≤ D := by nlinarith only [hD0, hl]
      exact Or.inr ⟨hi'.le, hi'', fun _ => hi'⟩

/-- Removing the exact power of p in the number of newly chosen coordinates. -/
lemma av_reduce {p k b j : ℕ} (hp : p.Prime)
    (hkb : p^(2*b-1) ∣ k) (hj : 0 < j) (hjs : j < p^b)
    {u w : ℤ} (hw : ¬ (p : ℤ) ∣ w) (hs : (↑(p^b) : ℤ) ∣ u + j*w) :
    ∃ e m : ℕ, k = e*m ∧ p^b ∣ m ∧ ∃ v : ℤ, u = e*v ∧ ¬ (p : ℤ) ∣ v := by
  let a := j.factorization p
  have hja : p^a ∣ j := (hp.pow_dvd_iff_le_factorization hj.ne').mpr le_rfl
  have hab : a < b := by
    by_contra! h
    exact Nat.not_dvd_of_pos_of_lt hj hjs ((pow_dvd_pow p h).trans hja)
  have hkm : p^a * p^b ∣ k := by
    rw [← pow_add]
    exact (pow_dvd_pow p (show a + b ≤ 2*b-1 by omega)).trans hkb
  obtain ⟨m,hm⟩ := hkm
  refine ⟨p^a, p^b*m, by rw [hm, mul_assoc], dvd_mul_right _ _, ?_⟩
  have hd : (↑(p^a) : ℤ) ∣ u + j*w :=
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hab.le)).trans hs
  have hjw : (↑(p^a) : ℤ) ∣ (j:ℤ)*w := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hja) _
  obtain ⟨v,hv⟩ := (dvd_add_left hjw).mp hd
  refine ⟨v, hv, ?_⟩
  intro h
  have huu : (↑(p^(a+1)) : ℤ) ∣ u := by
    rw [hv, pow_succ, Nat.cast_mul]
    exact mul_dvd_mul_left _ h
  have huw : (↑(p^(a+1)) : ℤ) ∣ (j:ℤ)*w :=
    (dvd_add_right huu).mp ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hab)).trans hs)
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at huw
  have hwa : ¬ p ∣ w.natAbs := fun hh => hw (Int.natCast_dvd.mpr hh)
  have hco : p.Coprime w.natAbs := hp.coprime_iff_not_dvd.mpr hwa
  have hjj := (hp.pow_dvd_iff_le_factorization hj.ne').mp
    ((hco.pow_left (a+1)).dvd_of_dvd_mul_right huw)
  exact Nat.not_succ_le_self a hjj

/-- A zero block after a reset forces the exceptional parameter family and limits its age. -/
lemma av_zero {p b D k t N : ℕ} (hp : p.Prime) (hb : 0 < b) (hD : 0 < D)
    (hk : k = p^b * D) (hkb : p^(2*b-1) ∣ k)
    (hdel : k ≠ p*(p-1)) (hN : p^t ∣ N) (hNk : N ∣ k^t)
    {w : ℤ} (hw : ¬ (p : ℤ) ∣ w)
    (hz : (N:ℚ) * (0 - D / ((D:ℚ)+1)) = w) :
    b = 1 ∧ ∃ r : ℕ, D+1 = p^r ∧ 2 ≤ r ∧ t ≤ r := by
  have he : (((D:ℚ)+1) * (-(w:ℚ))) = N*(D:ℚ) := by
    rw [← hz]
    field_simp
    ring
  have he' : ((↑(D+1) : ℤ) * (-w)) = ↑(N*D) := by exact_mod_cast he
  have hd : D + 1 ∣ N * D :=
    Int.natCast_dvd_natCast.mp ⟨-w, he'.symm⟩
  have hcop : Nat.Coprime (D+1) D := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hd' := (hcop.dvd_of_dvd_mul_right hd).trans hNk
  rw [hk, mul_pow, ← pow_mul] at hd'
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp).mp ((hcop.pow_right t).dvd_of_dvd_mul_right hd')
  have hrp : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega, pow_zero] at hr
    omega
  have hpd : p ∣ D + 1 := by rw [hr]; exact dvd_pow_self _ hrp.ne'
  have hpD : ¬ p ∣ D := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hpd)
  have hb1 : b = 1 := by
    by_contra h
    have h' := (pow_dvd_pow p (show b+1 ≤ 2*b-1 by omega)).trans hkb
    rw [hk, pow_succ] at h'
    exact hpD (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h')
  have hr2 : 2 ≤ r := by
    by_contra! h
    rw [show r = 1 by omega, pow_one] at hr
    exact hdel (by rw [hk, hb1, pow_one, show D = p-1 by omega])
  refine ⟨hb1, r, hr, hr2, ?_⟩
  have hwa : ¬ p ∣ w.natAbs := fun hh => hw (Int.natCast_dvd.mpr hh)
  have hco : p.Coprime w.natAbs := hp.coprime_iff_not_dvd.mpr hwa
  have he'' := congrArg Int.natAbs he'
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast] at he''
  have hdiv : p^t ∣ (D+1)*w.natAbs := by rw [he'']; exact dvd_mul_of_dvd_left hN _
  rw [hr] at hdiv
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp ((hco.pow_left t).dvd_of_dvd_mul_right hdiv)

/-- A nonempty proper exchange preserves the affine integral representation.
The denominator multiplier divides k and is divisible by p^b. -/
lemma av_step {n k p b N t : ℕ} (hp : p.Prime) (hb : 0 < b) (hk : k ≠ 0)
    (hkb : p^(2*b-1) ∣ k) {B S : Finset (Fin n)} (hS : S.card = k)
    (hj : 0 < (S \ B).card) (hjs : (S \ B).card < p^b)
    {x : Fin n → ℚ} {Q c : ℚ} {z : Fin n → ℤ} {w : ℤ}
    (hN : p^t ∣ N) (hNk : N ∣ k^t)
    (hz : ∀ i, (N:ℚ) * (Q * x i - c) = z i)
    (hw : ¬ (p : ℤ) ∣ w) (hB : ∀ i ∈ B, z i = w)
    (hout : ∀ i ∉ B, (↑(p^b):ℤ) ∣ z i) :
    let y := fun i => if i ∈ S then (∑ j ∈ S, x j) / k else x i
    ∃ (M : ℕ) (v : ℤ) (u : Fin n → ℤ), p^(t+1) ∣ M ∧ M ∣ k^(t+1) ∧
      (∀ i, (M:ℚ) * (Q * y i - c) = u i) ∧ ¬ (p:ℤ) ∣ v ∧
      (∀ i ∈ S, u i = v) ∧ (∀ i ∉ S, (↑(p^b):ℤ) ∣ u i) := by
  have hmod : (↑(p^b):ℤ) ∣ (∑ i ∈ S, z i) + (S \ B).card * w := by
    have hsum : (↑(p^b):ℤ) ∣ ∑ i ∈ S \ B, z i :=
      Finset.dvd_sum (fun i hi => hout i (Finset.mem_sdiff.mp hi).2)
    have hdiv : (↑(p^b):ℤ) ∣ (k:ℤ)*w := by
      apply dvd_mul_of_dvd_left
      exact Int.natCast_dvd_natCast.mpr
        ((pow_dvd_pow p (show b ≤ 2*b-1 by omega)).trans hkb)
    have hcard := Finset.card_sdiff_add_card_inter S B
    rw [hS] at hcard
    have heq : (∑ i ∈ S, z i) + (S \ B).card * w = (k:ℤ)*w + ∑ i ∈ S \ B, z i := by
      rw [← Finset.sum_inter_add_sum_sdiff S B z,
          Finset.sum_congr rfl (g := fun _ => w) (fun i hi => hB i (Finset.mem_inter.mp hi).2),
          Finset.sum_const, nsmul_eq_mul, ← hcard, Nat.cast_add]
      ring
    rw [heq]
    exact dvd_add hdiv hsum
  obtain ⟨e,m,hem,hm,v,hv,hvp⟩ := av_reduce hp hkb hj hjs hw hmod
  refine ⟨N*m, v, (fun i => if i ∈ S then v else m*z i), ?_, ?_, ?_, hvp, ?_, ?_⟩
  · rw [pow_succ]
    exact mul_dvd_mul hN ((dvd_pow_self _ hb.ne').trans hm)
  · rw [pow_succ]
    exact mul_dvd_mul hNk (show m ∣ k from ⟨e, by rw [hem, mul_comm]⟩)
  · intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hsum : (N:ℚ) * (Q*(∑ i ∈ S, x i) - k*c) = (e:ℚ)*v := by
        have hvs : ((∑ i ∈ S, z i : ℤ) : ℚ) = (e:ℚ)*v := by exact_mod_cast hv
        rw [← hvs, Int.cast_sum]
        simp_rw [← hz]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          hS, nsmul_eq_mul]
      have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast hk
      have hem' : (k:ℚ) = (e:ℚ)*m := by exact_mod_cast hem
      push_cast
      apply mul_left_cancel₀ hk'
      calc
        _ = (m:ℚ) * ((N:ℚ) * (Q*(∑ i ∈ S, x i) - k*c)) := by field_simp
        _ = _ := by rw [hsum, hem']; ring
    · simp only [hi, ↓reduceIte, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← hz]
      ring
  · intro i hi
    simp [hi]
  · intro i hi
    simp only [hi, ↓reduceIte]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hm) _

/-- The valuation invariant with a second, affine normalization after a full exchange. -/
lemma av_invariant {n k p b D : ℕ} (hp : p.Prime) (hb : 0 < b) (hD : 0 < D)
    (hk : 2 ≤ k) (he : k = p^b * D) (hkb : p^(2*b-1) ∣ k)
    (hn : k + 2 ≤ n) (hn' : n ≤ k + p^b)
    (hdel : n = k + p^b → k ≠ p*(p-1))
    {x : Fin n → ℚ} {B : Finset (Fin n)} {z : Fin n → ℤ} (hB : B.card = k)
    (h0 : (∑ i, x i) = 0) (hx : ∀ i, x i = (z i:ℚ))
    (hzb : ∀ i ∈ B, z i = -1) (hzo : ∀ i ∉ B, (↑(p^b):ℤ) ∣ z i) :
    ¬ Mixable k x := by
  have hkm : k ≠ 0 := by omega
  have hkq : (k:ℚ) ≠ 0 := by exact_mod_cast hkm
  have hdq : (D:ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hpm : ¬ (p:ℤ) ∣ -1 := fun h => hp.not_dvd_one (by simpa using Int.natCast_dvd.mp h)
  let Age := fun (y : Fin n → ℚ) (t : ℕ) =>
    ∀ r : ℕ, b = 1 → D + 1 = p^r → 2 ≤ r → t ≤ r →
    ∃ c : ℚ, c ≠ 0 ∧ ∀ i,
      (-1 ≤ c * y i ∧ c * y i < 0 ∧ (D:ℚ)*(c * y i) ≤ -(↑(p^(r-t)-1 : ℕ) : ℚ)) ∨
      ((↑(p^(r-t)-1 : ℕ) : ℚ) ≤ c * y i ∧ c * y i ≤ D ∧
        (0 < t → (↑(p^(r-t)-1 : ℕ) : ℚ) < c * y i))
  let Valid := fun (y : Fin n → ℚ) =>
    ∃ (A : Finset (Fin n)) (u : ℚ) (t N : ℕ) (w : ℤ) (Z : Fin n → ℤ) (Q c : ℚ),
      A.card = k ∧ (∀ i ∈ A, y i = u) ∧ p^t ∣ N ∧ N ∣ k^t ∧
      (∀ i, (N:ℚ)*(Q * y i - c) = Z i) ∧ ¬ (p:ℤ) ∣ w ∧
      (∀ i ∈ A, Z i = w) ∧ (∀ i ∉ A, (↑(p^b):ℤ) ∣ Z i) ∧
      (c = 0 ∨ (c = D/((D:ℚ)+1) ∧ n = k+p^b ∧ Age y t))
  have nonzero : ∀ (y : Fin n → ℚ) (A : Finset (Fin n)) (u : ℚ) (t N : ℕ)
      (w : ℤ) (Z : Fin n → ℤ) (Q c : ℚ),
      A.card = k → (∀ i ∈ A, y i = u) → p^t ∣ N → N ∣ k^t →
      (∀ i, (N:ℚ)*(Q * y i - c) = Z i) → ¬ (p:ℤ) ∣ w →
      (∀ i ∈ A, Z i = w) →
      (c = 0 ∨ (c = D/((D:ℚ)+1) ∧ n = k+p^b ∧ Age y t)) → u ≠ 0 := by
    intro y A u t N w Z Q c hA hu hN hNk hZ hw hbZ hc
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    intro h'
    have h := (hu i hi).trans h'
    have hm := hZ i
    rw [hbZ i hi, h, mul_zero] at hm
    rcases hc with rfl | ⟨rfl,hen,ha⟩
    · have hw0 : w = 0 := by
        have : (w:ℚ) = 0 := by simpa using hm.symm
        exact_mod_cast this
      exact hw (hw0 ▸ dvd_zero _)
    obtain ⟨hb1,r,hr,hr2,htr⟩ := av_zero hp hb hD he hkb (hdel hen) hN hNk hw hm
    obtain ⟨d,_,hd⟩ := ha r hb1 hr hr2 htr
    have hh := hd i
    rw [h, mul_zero] at hh
    rcases hh with hneg | ⟨hlo,_,hpos⟩
    · exact lt_irrefl _ hneg.2.1
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [Nat.sub_zero, ← hr, Nat.add_sub_cancel] at hlo
      exact hdq (le_antisymm hlo (by positivity))
    · exact (not_lt_of_ge (show (0:ℚ) ≤ ↑(p^(r-t)-1 : ℕ) by positivity)) (hpos ht)
  have keep : ∀ y, Relation.ReflTransGen (Move k) x y → Valid y := by
    intro y h
    induction h with
    | refl =>
      refine ⟨B,-1,0,1,-1,z,1,0,hB,?_,by simp,by simp,?_,hpm,hzb,hzo,Or.inl rfl⟩
      · intro i hi; simp [hx i, hzb i hi]
      · intro i; simp [hx i]
    | tail hr hm ih =>
      rename_i y y'
      have hsum : ∑ i, y i = 0 := (sum_reach hkm hr).trans h0
      have hi0 := ih
      obtain ⟨A,u,t,N,w,Z,Q,c,hA,hu,hN,hNk,hZ,hw,hbZ,hoZ,hc⟩ := ih
      obtain ⟨S,hS,rfl⟩ := hm
      have hsub : S \ A ⊆ Aᶜ :=
        fun _ hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_compl, Fintype.card_fin, hA] at hle
      rcases Nat.eq_zero_or_pos (S \ A).card with hj | hj
      · have hsa : S = A := Finset.eq_of_subset_of_card_le
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hj)) (by omega)
        subst S
        have heq : (fun i => if i ∈ A then (∑ j ∈ A, y j) / k else y i) = y := by
          funext i
          split_ifs with hi
          · rw [Finset.sum_congr rfl hu, Finset.sum_const, hA, nsmul_eq_mul, hu i hi]
            field_simp
          · rfl
        rw [heq]
        exact hi0
      by_cases hjp : (S \ A).card < p^b
      · obtain ⟨M,v,U,hM,hMk,hU,hv,hbU,hoU⟩ :=
          av_step hp hb hkm hkb hS hj hjp hN hNk hZ hw hbZ hoZ
        refine ⟨S,(∑ j ∈ S, y j) / k,t+1,M,v,U,Q,c,hS,?_,hM,hMk,hU,hv,hbU,hoU,?_⟩
        · intro i hi; simp [hi]
        rcases hc with hc | ⟨hc,hen,ha⟩
        · exact Or.inl hc
        refine Or.inr ⟨hc,hen,?_⟩
        intro r hb1 hr0 hr2 htr
        have hpk : k = p * D := by rw [he, hb1, pow_one]
        have hpn : n = k + p := by rw [hen, hb1, pow_one]
        exact av_real hp hr0 hr2 hpk hpn htr S hS y hsum (ha r hb1 hr0 hr2 (by omega))
      have hen : n = k + p^b := by omega
      have haeq : S \ A = Aᶜ := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_compl, Fintype.card_fin, hA]; omega)
      have hout : ∀ i ∈ Sᶜ, i ∈ A := by
        intro i hi
        by_contra h
        have : i ∈ Aᶜ := Finset.mem_compl.mpr h
        rw [← haeq] at this
        exact Finset.mem_compl.mp hi (Finset.mem_sdiff.mp this).1
      have heq : (∑ j ∈ S, y j) / k = -u / D := by
        have hh := Finset.sum_add_sum_compl S y
        have hs : Sᶜ.card = p^b := by
          rw [Finset.card_compl, Fintype.card_fin, hS]; omega
        rw [Finset.sum_congr (s₁ := Sᶜ) rfl (g := fun _ => u)
          (fun i hi => hu i (hout i hi)), Finset.sum_const, hs, nsmul_eq_mul, hsum] at hh
        have he' : (k:ℚ) = (↑(p^b) : ℚ)*D := by exact_mod_cast he
        rw [eq_div_iff hdq, div_mul_eq_mul_div, div_eq_iff hkq, he']
        linear_combination (D:ℚ)*hh
      have hun : u ≠ 0 := nonzero y A u t N w Z Q c hA hu hN hNk hZ hw hbZ hc
      refine ⟨S,-u/D,0,1,-1,(fun i => if i ∈ S then -1 else 0),
        D/(u*((D:ℚ)+1)),D/((D:ℚ)+1),hS,?_,by simp,by simp,?_,hpm,?_,?_,?_⟩
      · intro i hi; simp only [hi, ↓reduceIte, heq]
      · intro i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, heq, Nat.cast_one, one_mul, Int.cast_neg, Int.cast_one]
          field_simp
          ring
        · simp only [hi, ↓reduceIte, Nat.cast_one, one_mul, Int.cast_zero,
            hu i (hout i (Finset.mem_compl.mpr hi))]
          field_simp
          ring
      · intro i hi; simp [hi]
      · intro i hi; simp [hi]
      · refine Or.inr ⟨rfl,hen,?_⟩
        intro r hb1 hr0 hr2 htr
        refine ⟨D/u,div_ne_zero hdq hun,?_⟩
        intro i
        rw [Nat.sub_zero, ← hr0, Nat.add_sub_cancel]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, heq]
          have hv : (D:ℚ)/u * (-u/D) = -1 := by field_simp
          rw [hv]
          left; constructor
          · exact le_rfl
          constructor
          · norm_num
          · simp
        · simp only [hi, ↓reduceIte, hu i (hout i (Finset.mem_compl.mpr hi)), div_mul_cancel₀ _ hun]
          exact Or.inr ⟨le_rfl,le_rfl,by omega⟩
  rintro ⟨y,hy,hc⟩
  obtain ⟨A,u,t,N,w,Z,Q,c,hA,hu,hN,hNk,hZ,hw,hbZ,_,hc'⟩ := keep y hy
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  apply nonzero y A u t N w Z Q c hA hu hN hNk hZ hw hbZ hc'
  rw [← hu i hi, end_eq_mean hkm (by omega) hy hc, mean, h0, zero_div]

lemma av_lower : H2 := by
  intro k hk n hn hm hg
  have hkm : k ≠ 0 := by omega
  obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hnemp : k.primeFactors.Nonempty :=
    ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqk,hkm⟩⟩
  obtain ⟨p,hpm,hpS⟩ := Finset.exists_mem_eq_sup k.primeFactors hnemp
    (fun p => p ^ ((k.factorization p+1)/2))
  obtain ⟨hp,hpk,_⟩ := Nat.mem_primeFactors.mp hpm
  let b := (k.factorization p+1)/2
  have hS : Sk k = p^b := hpS
  have hfac := hp.factorization_pos_of_dvd hkm hpk
  have hb : 0 < b := by unfold b; omega
  have hkb : p^(2*b-1) ∣ k := (hp.pow_dvd_iff_le_factorization hkm).mpr (by unfold b; omega)
  have hd : p^b ∣ k := (hp.pow_dvd_iff_le_factorization hkm).mpr (by unfold b; omega)
  obtain ⟨D,hD⟩ := hd
  have hDp : 0 < D := Nat.pos_of_ne_zero (fun h => hkm (by rw [hD,h,mul_zero]))
  have hn' : n ≤ k + p^b := by omega
  have hdel : n = k + p^b → k ≠ p*(p-1) := by
    intro h he
    have hδ : delta k = 1 := by
      unfold delta
      exact if_pos ⟨p,hp,he⟩
    omega
  obtain ⟨x,B,z,hB,h0,hmix,hx,hzb,hzo⟩ := av_init hk hn (show p^b ∣ k from ⟨D,hD⟩) hg
  exact av_invariant hp hb hDp hk hD hkb hn hn' hdel hB h0 hx hzb hzo hmix

end OMA

theorem OMA.solution : OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1.H2 := by
  exact OMA.av_lower
