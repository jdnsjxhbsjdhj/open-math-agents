import OMAReductions.R_oeis_a248568_R2_H2_R1

/-!
Proof of `oeis-a248568.R2.H2.R1.H1`.
The hypothesis is vacuous on `1 < m ≤ 301`: every odd non-squarefree `m ≤ 301` outside
`3^a * 5^b * 7^c` and prime powers `p^(a+1)` lies in `{99, 117, 153, 171, 207, 261, 275, 279, 297}`,
each of which is of the form `(p + q - 1) * p^k` with `k ∈ {0, 1, 2}`.
-/

namespace OMA.P_oeis_a248568_R2_H2_R1_H1

private def noDivBin (n : ℕ) : ℕ → ℕ → Bool
  | 0, k => decide (n < k * k) || decide (n % k ≠ 0)
  | d + 1, lo => if n < lo * lo then true else noDivBin n d lo && noDivBin n d (lo + 2 ^ d)

private lemma noDivBin_sound (n : ℕ) : ∀ d lo, noDivBin n d lo = true →
    ∀ x, lo ≤ x → x < lo + 2 ^ d → n < x * x ∨ n % x ≠ 0
  | 0, lo, h, x, h1, h2 => by
    have hx : x = lo := by omega
    subst hx
    simp only [noDivBin, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h
  | d + 1, lo, h, x, h1, h2 => by
    simp only [noDivBin] at h
    by_cases hlt : n < lo * lo
    · left
      have hmul : lo * lo ≤ x * x := Nat.mul_le_mul h1 h1
      omega
    · rw [if_neg hlt, Bool.and_eq_true] at h
      by_cases hmid : x < lo + 2 ^ d
      · exact noDivBin_sound n d lo h.1 x h1 hmid
      · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
        exact noDivBin_sound n d (lo + 2 ^ d) h.2 x (by omega) (by omega)

private lemma noDivBin_false (n : ℕ) : ∀ d lo, noDivBin n d lo = false →
    ∃ x, lo ≤ x ∧ x * x ≤ n ∧ n % x = 0
  | 0, lo, h => by
    simp only [noDivBin, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_not] at h
    exact ⟨lo, le_refl lo, h.1, h.2⟩
  | d + 1, lo, h => by
    simp only [noDivBin] at h
    by_cases hlt : n < lo * lo
    · rw [if_pos hlt] at h; cases h
    · rw [if_neg hlt, Bool.and_eq_false_iff] at h
      rcases h with h1 | h2
      · exact noDivBin_false n d lo h1
      · obtain ⟨x, hx1, hx2, hx3⟩ := noDivBin_false n d (lo + 2 ^ d) h2
        exact ⟨x, le_trans (Nat.le_add_right lo (2 ^ d)) hx1, hx2, hx3⟩

private def isPrimeBin (d n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < (2 ^ d + 2) ^ 2) && noDivBin n d 2

private lemma isPrimeBin_sound (d n : ℕ) (h : isPrimeBin d n = true) : n.Prime := by
  simp only [isPrimeBin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hbound⟩, hnd⟩ := h
  by_contra hnp
  have hm := Nat.minFac_prime (by omega : n ≠ 1)
  have hsq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmlt : n.minFac < 2 + 2 ^ d := by
    by_contra hge
    have hmul : (2 ^ d + 2) * (2 ^ d + 2) ≤ n.minFac * n.minFac :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [sq] at hbound
    omega
  have hmdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases noDivBin_sound n d 2 hnd n.minFac hm.two_le hmlt with hlt | hne
  · omega
  · exact hne hmdvd

private lemma isPrimeBin_iff (d n : ℕ) (hn : n < (2 ^ d + 2) ^ 2) :
    isPrimeBin d n = true ↔ n.Prime := by
  refine ⟨isPrimeBin_sound d n, fun hp => ?_⟩
  simp only [isPrimeBin, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hp.two_le, hn⟩, ?_⟩
  cases hnd : noDivBin n d 2 with
  | true => rfl
  | false =>
    obtain ⟨x, hx2, hxsq, hxmod⟩ := noDivBin_false n d 2 hnd
    have hdvd : x ∣ n := Nat.dvd_of_mod_eq_zero hxmod
    have hxlt : x < n := by
      have : 2 * x ≤ x * x := Nat.mul_le_mul_right x hx2
      omega
    rcases hp.eq_one_or_self_of_dvd x hdvd with rfl | rfl <;> omega


private def stripFac (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | f + 1, m =>
    if m % d = 0 then
      let r := stripFac d f (m / d)
      (r.1 + 1, r.2)
    else (0, m)

private lemma stripFac_eq (d : ℕ) : ∀ f m, d ^ (stripFac d f m).1 * (stripFac d f m).2 = m
  | 0, m => by simp [stripFac]
  | f + 1, m => by
    simp only [stripFac]
    by_cases h : m % d = 0
    · rw [if_pos h]
      have ih := stripFac_eq d f (m / d)
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
      rw [pow_succ', mul_assoc, ih, hmul]
    · rw [if_neg h]; simp

private def isSqFree18 (m : ℕ) : Bool :=
  (List.range 16).all (fun i => decide (m % ((i + 2) * (i + 2)) ≠ 0))

private lemma isSqFree18_sound (m : ℕ) (h1 : 1 < m) (hhi : m ≤ 301) (h : isSqFree18 m = true) :
    Squarefree m := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; simp at hx; omega
  · by_cases hx1 : x = 1
    · subst hx1; exact isUnit_one
    · have hx2 : 2 ≤ x := by omega
      have hsq : x * x ≤ m := Nat.le_of_dvd (by omega) hx
      have hx18 : x < 18 := by
        by_contra hge
        have : 18 * 18 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hall := List.all_eq_true.mp h (x - 2) (List.mem_range.mpr (by omega))
      rw [decide_eq_true_eq] at hall
      have hsub : x - 2 + 2 = x := by omega
      rw [hsub] at hall
      exact absurd (Nat.mod_eq_zero_of_dvd hx) hall

private def isSmooth357 (m : ℕ) : Bool :=
  let r1 := stripFac 3 6 m
  let r2 := stripFac 5 4 r1.2
  let r3 := stripFac 7 3 r2.2
  decide (r3.2 = 1)

private lemma isSmooth357_sound (m : ℕ) (h : isSmooth357 m = true) :
    ∃ a b c : ℕ, m = 3 ^ a * 5 ^ b * 7 ^ c := by
  unfold isSmooth357 at h
  rw [decide_eq_true_eq] at h
  set r1 := stripFac 3 6 m
  set r2 := stripFac 5 4 r1.2
  set r3 := stripFac 7 3 r2.2
  have h1 : 3 ^ r1.1 * r1.2 = m := stripFac_eq 3 6 m
  have h2 : 5 ^ r2.1 * r2.2 = r1.2 := stripFac_eq 5 4 r1.2
  have h3 : 7 ^ r3.1 * r3.2 = r2.2 := stripFac_eq 7 3 r2.2
  refine ⟨r1.1, r2.1, r3.1, ?_⟩
  rw [h, mul_one] at h3
  rw [← h1, ← h2, ← h3, mul_assoc]

private def isPPowSmall (m : ℕ) : Bool :=
  ([3, 5, 7, 11, 13, 17] : List ℕ).any (fun p =>
    let r := stripFac p 9 m
    decide (1 ≤ r.1) && decide (r.2 = 1))

private lemma isPPowSmall_sound (m : ℕ) (h : isPPowSmall m = true) :
    ∃ p a : ℕ, p.Prime ∧ m = p ^ (a + 1) := by
  unfold isPPowSmall at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hpmem, hr⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hp : p.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpmem
    rcases hpmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact isPrimeBin_sound 5 _ (by decide)
  have heq : p ^ (stripFac p 9 m).1 * (stripFac p 9 m).2 = m := stripFac_eq p 9 m
  rw [hr.2, mul_one] at heq
  refine ⟨p, (stripFac p 9 m).1 - 1, hp, ?_⟩
  rw [Nat.sub_add_cancel hr.1, heq]

private lemma killPQS (m p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (heq : m = (p + q - 1) * p ^ k) :
    ∃ p' q' s : ℕ, p'.Prime ∧ q'.Prime ∧ p' ≠ q' ∧
      m = (p' + q' - 1) * s ∧ s.primeFactors ⊆ {p', q'} := by
  refine ⟨p, q, p ^ k, hp, hq, hne, heq, ?_⟩
  intro r hr
  rw [Nat.mem_primeFactors] at hr
  have hdp : r ∣ p := hr.1.dvd_of_dvd_pow hr.2.1
  rcases hp.eq_one_or_self_of_dvd r hdp with h1 | rfl
  · exact absurd h1 hr.1.ne_one
  · simp

private def survList : List ℕ := [99, 117, 153, 171, 207, 261, 275, 279, 297]

private def chk (m : ℕ) : Bool :=
  decide (m % 2 = 0) || isSqFree18 m || isSmooth357 m || isPPowSmall m || decide (m ∈ survList)

private def chkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => chk lo && chkRange (lo + 1) c

private lemma chkRange_sound (lo c : ℕ) (h : chkRange lo c = true) :
    ∀ m, lo ≤ m → m < lo + c → chk m = true := by
  induction c generalizing lo with
  | zero => intro m h1 h2; omega
  | succ c ih =>
    simp only [chkRange, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases heq : m = lo
    · subst heq; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

private lemma chk_0 : chkRange 2 25 = true := by decide
private lemma chk_1 : chkRange 27 25 = true := by decide
private lemma chk_2 : chkRange 52 25 = true := by decide
private lemma chk_3 : chkRange 77 25 = true := by decide
private lemma chk_4 : chkRange 102 25 = true := by decide
private lemma chk_5 : chkRange 127 25 = true := by decide
private lemma chk_6 : chkRange 152 25 = true := by decide
private lemma chk_7 : chkRange 177 25 = true := by decide
private lemma chk_8 : chkRange 202 25 = true := by decide
private lemma chk_9 : chkRange 227 25 = true := by decide
private lemma chk_10 : chkRange 252 25 = true := by decide
private lemma chk_11 : chkRange 277 25 = true := by decide

private lemma chk_all (m : ℕ) (h1 : 2 ≤ m) (h2 : m < 302) : chk m = true := by
  by_cases h_0_6 : m < 152
  ·
    by_cases h_0_3 : m < 77
    ·
      by_cases h_0_1 : m < 27
      ·
        exact chkRange_sound 2 25 chk_0 m (by omega) (by omega)
      ·
        by_cases h_1_2 : m < 52
        ·
          exact chkRange_sound 27 25 chk_1 m (by omega) (by omega)
        ·
          exact chkRange_sound 52 25 chk_2 m (by omega) (by omega)
    ·
      by_cases h_3_4 : m < 102
      ·
        exact chkRange_sound 77 25 chk_3 m (by omega) (by omega)
      ·
        by_cases h_4_5 : m < 127
        ·
          exact chkRange_sound 102 25 chk_4 m (by omega) (by omega)
        ·
          exact chkRange_sound 127 25 chk_5 m (by omega) (by omega)
  ·
    by_cases h_6_9 : m < 227
    ·
      by_cases h_6_7 : m < 177
      ·
        exact chkRange_sound 152 25 chk_6 m (by omega) (by omega)
      ·
        by_cases h_7_8 : m < 202
        ·
          exact chkRange_sound 177 25 chk_7 m (by omega) (by omega)
        ·
          exact chkRange_sound 202 25 chk_8 m (by omega) (by omega)
    ·
      by_cases h_9_10 : m < 252
      ·
        exact chkRange_sound 227 25 chk_9 m (by omega) (by omega)
      ·
        by_cases h_10_11 : m < 277
        ·
          exact chkRange_sound 252 25 chk_10 m (by omega) (by omega)
        ·
          exact chkRange_sound 277 25 chk_11 m (by omega) (by omega)

theorem solve : OMA.R_oeis_a248568_R2_H2_R1.H1 := by
  intro m hlo hhi hodd hnsq h357 hppow hpqs
  exfalso
  have hc := chk_all m (by omega) (by omega)
  unfold chk at hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with (((heven | hsqf) | hs357) | hpp) | hsurv
  · have := Nat.odd_iff.mp hodd; omega
  · exact hnsq (isSqFree18_sound m hlo hhi hsqf)
  · exact h357 (isSmooth357_sound m hs357)
  · exact hppow (isPPowSmall_sound m hpp)
  · have hdisj : m = 99 ∨ m = 117 ∨ m = 153 ∨ m = 171 ∨ m = 207 ∨ m = 261 ∨ m = 275 ∨ m = 279 ∨ m = 297 := by
      simpa [survList] using hsurv
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpqs (killPQS 99 3 31 1 (isPrimeBin_sound 5 3 (by decide)) (isPrimeBin_sound 5 31 (by decide)) (by decide) (by decide))
    · exact hpqs (killPQS 117 3 11 2 (isPrimeBin_sound 5 3 (by decide)) (isPrimeBin_sound 5 11 (by decide)) (by decide) (by decide))
    · exact hpqs (killPQS 153 3 151 0 (isPrimeBin_sound 5 3 (by decide)) (isPrimeBin_sound 5 151 (by decide)) (by decide) (by decide))
    · exact hpqs (killPQS 171 3 17 2 (isPrimeBin_sound 5 3 (by decide)) (isPrimeBin_sound 5 17 (by decide)) (by decide) (by decide))
    · exact hpqs (killPQS 207 3 67 1 (isPrimeBin_sound 5 3 (by decide)) (isPrimeBin_sound 5 67 (by decide)) (by decide) (by decide))
    · exact hpqs (killPQS 261 5 257 0 (isPrimeBin_sound 5 5 (by decide)) (isPrimeBin_sound 5 257 (by decide)) (by decide) (by decide))
    · exact hpqs (killPQS 275 5 7 2 (isPrimeBin_sound 5 5 (by decide)) (isPrimeBin_sound 5 7 (by decide)) (by decide) (by decide))
    · exact hpqs (killPQS 279 3 29 2 (isPrimeBin_sound 5 3 (by decide)) (isPrimeBin_sound 5 29 (by decide)) (by decide) (by decide))
    · exact hpqs (killPQS 297 3 31 2 (isPrimeBin_sound 5 3 (by decide)) (isPrimeBin_sound 5 31 (by decide)) (by decide) (by decide))

end OMA.P_oeis_a248568_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a248568_R2_H2_R1.H1 :=
  OMA.P_oeis_a248568_R2_H2_R1_H1.solve
