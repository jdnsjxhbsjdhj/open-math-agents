import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H3_R1

/-!
# A simultaneous middle-third multiplier for two jumps of prime order

We search for a multiplier in the middle third whose product with the
second jump also belongs to that interval modulo the prime.
-/
-- Step Erdos128.erdos_128.R2.H3.R5.H3.R1.H1
-- Credit: @MonMothma1ABY
-- The simultaneous middle-third criterion is due to @damred (reduction #363589).
namespace OMA.Thirds

/-- A progression with steps shorter than the middle third cannot cross it
without landing inside. A span exceeding two thirds covers the worst start. -/
lemma cross (p s a b : ℤ) (hs : 0 < 3*s) (hp : 3*s < p)
    (hspan : 2*p < 3*s*(b-a)) :
    ∃ j : ℤ, a ≤ j ∧ j ≤ b ∧ ∃ q : ℤ, p < 3*(j*s-p*q) ∧ 3*(j*s-p*q) < 2*p := by
  let q := (3*s*a+p)/(3*p)
  have hq : 3*p*q ≤ 3*s*a+p ∧ 3*s*a+p < 3*p*q+3*p := by
    have he := Int.emod_add_mul_ediv (3*s*a+p) (3*p)
    have hl := Int.emod_nonneg (3*s*a+p) (by omega : 3*p ≠ 0)
    have hu := Int.emod_lt_of_pos (3*s*a+p) (by omega : 0 < 3*p)
    unfold q
    omega
  by_cases ha : 3*p*q+p < 3*s*a
  · have hab : a ≤ b := by
      by_contra! h
      have := mul_neg_of_pos_of_neg hs (sub_neg.mpr h)
      omega
    exact ⟨a, le_rfl, hab, q, by linarith, by linarith⟩
  let j := (3*p*q+p)/(3*s)+1
  have hj : 3*p*q+p < 3*s*j ∧ 3*s*j ≤ 3*p*q+p+3*s := by
    have he := Int.emod_add_mul_ediv (3*p*q+p) (3*s)
    have hl := Int.emod_nonneg (3*p*q+p) hs.ne'
    have hu := Int.emod_lt_of_pos (3*p*q+p) hs
    unfold j
    rw [mul_add, mul_one]
    omega
  refine ⟨j, ?_, ?_, q, by linarith, by linarith⟩
  · exact (le_of_mul_le_mul_left (by linarith : 3*s*a ≤ 3*s*j) hs)
  · by_contra! h
    have := mul_le_mul_of_nonneg_left (show b+1 ≤ j by omega) hs.le
    linarith

/-- Reflect the second jump into the first half. In its upper portion we
test even multipliers, so the step becomes the negative of p − 2r. -/
lemma half (p r : ℤ) (hp : 60 < p) (ho : p % 2 = 1) (hr : 0 < r)
    (hr' : 2*r ≤ p) (h2 : r ≠ 2) (ht : 3*r ≠ p) (he : 2*r+1 ≠ p) :
    ∃ k : ℤ, p < 3*k ∧ 3*k < 2*p ∧
      ∃ q : ℤ, p < 3*(k*r-p*q) ∧ 3*(k*r-p*q) < 2*p := by
  by_cases h1 : r = 1
  · subst r
    refine ⟨p/3+1, by omega, by omega, 0, ?_⟩
    simp only [mul_one, mul_zero, sub_zero]
    omega
  rcases lt_or_gt_of_ne ht with lo|hi
  · let a := p/3+1
    let b := (2*p-1)/3
    have hab : p-6 ≤ 3*(b-a) := by unfold a b; omega
    have hspan : 2*p < 3*r*(b-a) := by
      nlinarith only [hp, hab, mul_nonneg (show 0 ≤ r-3 by omega) (show 0 ≤ b-a by omega)]
    obtain ⟨j,hj,hj',hq⟩ := cross p r a b (by omega) lo hspan
    unfold a b at *
    exact ⟨j, by omega, by omega, hq⟩
  · let s := p-2*r
    let a := p/6+1
    let b := (p-1)/3
    have hs : s = 3 ∨ 5 ≤ s := by unfold s; omega
    have ht' : 3*s < p := by unfold s; omega
    have hh : ∃ j : ℤ, a ≤ j ∧ j ≤ b ∧
        ∃ q : ℤ, p < 3*(j*s-p*q) ∧ 3*(j*s-p*q) < 2*p := by
      rcases hs with h|h
      · refine ⟨a, le_rfl, by unfold a b; omega, 0, ?_⟩
        rw [h, mul_zero, sub_zero]
        unfold a
        omega
      · have hab : p-12 ≤ 6*(b-a) := by unfold a b; omega
        apply cross p s a b (by omega) ht'
        nlinarith only [hp, hab, mul_nonneg (show 0 ≤ s-5 by omega) (show 0 ≤ b-a by omega)]
    obtain ⟨j,hj,hj',q,hq,hq'⟩ := hh
    unfold a b s at *
    exact ⟨2*j, by omega, by omega, j-q-1, by linarith, by linarith⟩

-- Work with natural representatives so the finite check only needs
-- comparisons and remainders. The Ramsey-13 exceptions are 5 and 8.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma middle_small_table : ∀ p : Fin 61, p.val.Prime → ∀ r : Fin p.val,
    r.val ≠ 0 → r.val ≠ 2 → r.val+2 ≠ p.val →
    2*r.val ≠ p.val+1 → 2*r.val+1 ≠ p.val →
    (p.val ≠ 13 ∨ (r.val ≠ 5 ∧ r.val ≠ 8)) →
    ∃ k : Fin p.val, p.val < 3*k.val ∧ 3*k.val < 2*p.val ∧
      p.val < 3*((k.val*r.val)%p.val) ∧ 3*((k.val*r.val)%p.val) < 2*p.val := by
  decide +kernel

end OMA.Thirds

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R1.H1 := by
  intro p h r h0 h2 hn2 hd1 hd2 h13
  have hz : r.val ≠ 0 := by intro he; apply h0; simp [he]
  have hr := r.isLt
  have hr2 : r.val ≠ 2 := by intro he; apply h2; simp [he]
  have hrn : r.val+2 ≠ p := by
    intro he
    have e : (r.val:ZMod p)+2 = 0 := by
      simpa using (show (↑(r.val+2 : ℕ) : ZMod p) = 0 by rw [he, ZMod.natCast_self])
    exact hn2 (eq_neg_of_add_eq_zero_left e)
  have hn : 2*r.val+1 ≠ p := by
    intro he
    have e : 2*(r.val:ZMod p)+1 = 0 := by
      simpa using (show (↑(2*r.val+1 : ℕ) : ZMod p) = 0 by rw [he, ZMod.natCast_self])
    exact hd2 (eq_neg_of_add_eq_zero_left e)
  have hy : 2*r.val ≠ p+1 := by
    intro he
    apply hd1
    have e := congrArg (fun z : ℕ => (z : ZMod p)) he
    simpa [ZMod.natCast_self] using e
  by_cases hp : p ≤ 60
  · obtain ⟨k,ka,kb,kc,kd⟩ := OMA.Thirds.middle_small_table ⟨p, by omega⟩ h.out
      r hz hr2 hrn hy hn h13
    refine ⟨k.val, ⟨0, ?_⟩, ⟨(k.val : ℤ)*r.val / p, ?_⟩⟩
    · simp only [mul_zero, sub_zero]
      exact_mod_cast And.intro ka kb
    · rw [← eq_sub_iff_add_eq.mpr (Int.emod_add_mul_ediv ((k.val : ℤ)*r.val) p)]
      exact_mod_cast And.intro kc kd
  have ho := h.out.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have ht : p % 3 ≠ 0 := by
    intro he
    have := h.out.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
    omega
  let x : ℤ := min (r.val : ℤ) ((p:ℤ)-r.val)
  have he : x = (r.val : ℤ) ∨ x = (p:ℤ)-r.val := min_choice _ _
  obtain ⟨k, hk, hk', q, hq, hq'⟩ := OMA.Thirds.half p x (by omega) (by omega)
    (by unfold x; omega) (by unfold x; omega) (by omega) (by omega) (by omega)
  refine ⟨k, ⟨0, by simpa using hk, by simpa using hk'⟩, ?_⟩
  rcases he with he|he
  · rw [he] at hq hq'
    exact ⟨q, hq, hq'⟩
  · rw [he] at hq hq'
    exact ⟨k-q-1, by linarith, by linarith⟩
