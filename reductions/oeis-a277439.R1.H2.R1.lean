import OMAReductions.R_oeis_a277439_R1

-- Reduction oeis-a277439.R1.H2.R1
-- Credit: @bing2572770813-cell
-- Source: https://oeis.org/A277439
-- Adapted from @cheniverse (valuation recurrence, basic support, divisor sums and descent):
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/196625
-- Revision 85c5ea5828a1795d520df0fb064bf8e070068b21. All arguments are checked here.
-- New ingredient: an odd multiplier can only descend by odd quotients, so the
-- radius of its support interval is halved. This permits k + 2 < 2p rather than
-- a cutoff at p squared, except for a specific divisibility obstruction.

namespace OMA.R_oeis_a277439_R1_H2_R1

open Finset OMA.S_oeis_a277439

private theorem c_one : c 1 = 1 := by rw [c]; norm_num

private theorem product_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) (hle : m ≤ n+1) :
    ∏ i ∈ Icc 1 (n-1), (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) = ∏ d ∈ m.properDivisors, c d := by
  have active {i : ℕ} (h : (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) ≠ 1) : m / (i+1) < n ∧ i+1 ∣ m := by
    by_contra! h'
    split at h <;> simp_all
  have val {i : ℕ} (h : (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) ≠ 1) : (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) = c (m / (i+1)) := by
    simp [(active h).1, (active h).2]
  have factor {i : ℕ} (h : (if m / (i+1) < n then if i+1 ∣ m then c (m / (i+1)) else 1 else 1) ≠ 1) : m / (i+1) * (i+1) = m :=
    Nat.div_mul_cancel (active h).2
  apply prod_bij_ne_one (fun i _ _ => m / (i+1))
  · intro i hi h
    have hi' := (mem_Icc.mp hi).1
    exact (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).2
      ⟨i+1, by omega, (factor h).symm⟩
  · intro i hi h j hj h' heq
    have hpos : 0 < m / (i+1) := by
      apply Nat.pos_of_ne_zero
      intro h0
      have e := factor h
      rw [h0, zero_mul] at e
      omega
    have same : m / (i+1) * (i+1) = m / (i+1) * (j+1) := by
      calc
        _ = m := factor h
        _ = m / (j+1) * (j+1) := (factor h').symm
        _ = _ := by rw [heq]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hpos same)
  · intro d hd hv
    obtain ⟨q, hq, hmul⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
    have hdpos := Nat.pos_of_mem_properDivisors hd
    have hd2 : 2 ≤ d := by
      by_contra! h
      exact hv (by simpa [show d = 1 by omega] using c_one)
    have hdn : d < n := by have := Nat.mul_le_mul_left d (show 2 ≤ q by omega); omega
    have hqn : q ≤ n := by have := Nat.mul_le_mul_right q hd2; omega
    have hq' : q-1+1=q := by omega
    have hdiv : m / q = d := by rw [hmul, Nat.mul_div_cancel _ (by omega)]
    have hterm : (if m / ((q-1)+1) < n then if (q-1)+1 ∣ m then c (m / ((q-1)+1)) else 1 else 1) = c d := by
      have hqm : q ∣ m := ⟨d, by simpa [Nat.mul_comm] using hmul⟩
      simp [hq', hdiv, hdn, hqm]
    exact ⟨q-1, mem_Icc.mpr ⟨by omega, by omega⟩, hterm ▸ hv, by simpa [hq'] using hdiv⟩
  · intro i _ h
    exact val h

private theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    c n = (n : ℚ) / (∏ d ∈ (n+1).properDivisors, c d) /
      (∏ d ∈ (n-1).properDivisors, c d) := by
  conv_lhs => rw [c]
  change (n : ℚ) / (∏ i ∈ Icc 1 (n-1), (if (n+1) / (i+1) < n then if i+1 ∣ (n+1) then c ((n+1) / (i+1)) else 1 else 1)) /
    (∏ i ∈ Icc 1 (n-1), (if (n-1) / (i+1) < n then if i+1 ∣ (n-1) then c ((n-1) / (i+1)) else 1 else 1)) = _
  rw [product_eq n (n+1) hn (by omega) (by omega), product_eq n (n-1) hn (by omega) (by omega)]

private theorem child_lt {n m d : ℕ} (hn : 2 ≤ n) (hm : m ≤ n+1)
    (hd : d ∈ m.properDivisors) : d < n := by
  have hpos := Nat.one_lt_of_mem_properDivisors hd
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
  have := Nat.mul_le_mul_left d (show 2 ≤ q by omega)
  omega

private theorem c_pos (n : ℕ) (hn : 0 < n) : 0 < c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1, c_one]
    · have hn2 : 2 ≤ n := by omega
      have each (m : ℕ) (hm : m ≤ n+1) : 0 < ∏ d ∈ m.properDivisors, c d :=
        Finset.prod_pos (fun d hd => ih d (child_lt hn2 hm hd) (Nat.pos_of_mem_properDivisors hd))
      rw [recurrence hn2]
      exact div_pos (div_pos (by positivity) (each _ (by omega))) (each _ (by omega))

private theorem val_prod (p : ℕ) [Fact p.Prime] (s : Finset ℕ)
    (hs : ∀ d ∈ s, 0 < d) : padicValRat p (∏ d ∈ s, c d) = ∑ d ∈ s, padicValRat p (c d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.one]
  | insert d s hd ih =>
    have hs' : ∀ j ∈ s, 0 < j := fun j hj => hs j (mem_insert_of_mem hj)
    rw [prod_insert hd, sum_insert hd, padicValRat.mul (c_pos d (hs d (mem_insert_self _ _))).ne']
    · rw [ih hs']
    · exact (Finset.prod_pos (fun j hj => c_pos j (hs' j hj))).ne'

private theorem val_recurrence (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    padicValRat p (c n) = (padicValNat p n : ℤ) - (∑ d ∈ (n+1).properDivisors, padicValRat p (c d)) - (∑ d ∈ (n-1).properDivisors, padicValRat p (c d)) := by
  have pos (m : ℕ) : 0 < ∏ d ∈ m.properDivisors, c d :=
    Finset.prod_pos (fun d hd => c_pos d (Nat.pos_of_mem_properDivisors hd))
  rw [recurrence hn, padicValRat.div (div_pos (by positivity) (pos _)).ne' (pos _).ne',
    padicValRat.div (by positivity) (pos _).ne', padicValRat.of_nat,
    val_prod p _ (fun _ hd => Nat.pos_of_mem_properDivisors hd),
    val_prod p _ (fun _ hd => Nat.pos_of_mem_properDivisors hd)]

/-- The support radius at an odd multiplier is at most half the ordinary one. -/
private theorem support (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (h : padicValRat p (c n) ≠ 0) :
    ∃ s : ℕ, (0 < s ∧ s*p < n+s ∧ n < s*p+s) ∧
      (Odd s → 2*(s*p) < 2*n+s ∧ 2*n < 2*(s*p)+s) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : p ∣ n
    · obtain ⟨s,rfl⟩ := hp
      have hs : 0 < s := Nat.pos_of_mul_pos_left hn
      refine ⟨s, ⟨hs, ?_, ?_⟩, ?_⟩ <;> rw [Nat.mul_comm p s] <;> omega
    have hn2 : 2 ≤ n := by
      by_contra! h1
      have hn1 : n = 1 := by omega
      simp [hn1, c_one, padicValRat.one] at h
    have nonzero : (∑ d ∈ (n+1).properDivisors, padicValRat p (c d)) ≠ 0 ∨ (∑ d ∈ (n-1).properDivisors, padicValRat p (c d)) ≠ 0 := by
      by_contra! z
      exact h (by rw [val_recurrence p hn2, padicValNat.eq_zero_of_not_dvd hp, z.1, z.2]; simp)
    have descend (m : ℕ) (hl : n ≤ m+1) (hr : m ≤ n+1) (hz : (∑ d ∈ m.properDivisors, padicValRat p (c d)) ≠ 0) :
        ∃ s : ℕ, (0 < s ∧ s*p < n+s ∧ n < s*p+s) ∧
          (Odd s → 2*(s*p) < 2*n+s ∧ 2*n < 2*(s*p)+s) := by
      obtain ⟨d,hd,hdv⟩ : ∃ d ∈ m.properDivisors, padicValRat p (c d) ≠ 0 := by
        by_contra! hall
        exact hz (Finset.sum_eq_zero hall)
      obtain ⟨s,⟨hs,lo,hi⟩,half⟩ := ih d (child_lt hn2 hr hd) (Nat.pos_of_mem_properDivisors hd) hdv
      obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists
        (Nat.ne_of_gt (lt_trans (by decide) (Nat.one_lt_of_mem_properDivisors hd)))).1 hd
      refine ⟨s*q, ⟨Nat.mul_pos hs (by omega), ?_, ?_⟩, ?_⟩
      · have hz₁ := Nat.mul_le_mul_right q (show s*p+1 ≤ d+s by omega)
        nlinarith only [hz₁, hr, hq, e]
      · have hz₂ := Nat.mul_le_mul_right q (show d+1 ≤ s*p+s by omega)
        nlinarith only [hz₂, hl, hq, e]
      · intro odd
        obtain ⟨os,oq⟩ := Nat.odd_mul.mp odd
        have hq3 : 3 ≤ q := by have := Nat.odd_iff.mp oq; omega
        obtain ⟨l,r⟩ := half os
        constructor
        · have a := Nat.mul_le_mul_right q (show 2*(s*p)+1 ≤ 2*d+s by omega)
          nlinarith only [a,hr,hq3,e]
        · have b := Nat.mul_le_mul_right q (show 2*d+1 ≤ 2*(s*p)+s by omega)
          nlinarith only [b,hl,hq3,e]
    exact nonzero.elim (descend _ (by omega) (by omega)) (descend _ (by omega) (by omega))

/-- A contributing divisor near kp must have its quotient dividing k. The
cutoff m ≤ p² forces sq ≤ p, and oddness rules out the borderline q = 2, sq = p. -/
private theorem isolate {p k m d q : ℕ} [Fact p.Prime] (hp : 2 < p)
    (htop : m ≤ p^2) (hl : m ≤ k*p+2) (hr : k*p ≤ m+2)
    (hq : 2 ≤ q) (hm : d*q=m) (hd : 0 < d) (hv : padicValRat p (c d) ≠ 0) :
    ∃ s, k = s*q ∧ (0 < s ∧ s*p < d+s ∧ d < s*p+s) := by
  obtain ⟨s,hs,_⟩ := support p hd hv
  obtain ⟨_hspos,lo,hi⟩ := hs
  have lower : (s*q)*p+q ≤ m+s*q := by
    have h := Nat.mul_le_mul_right q (show s*p+1 ≤ d+s by omega)
    nlinarith only [h,hm]
  have upper : m+q ≤ (s*q)*p+s*q := by
    have h := Nat.mul_le_mul_right q (show d+1 ≤ s*p+s by omega)
    nlinarith only [h,hm]
  have bound : s*q ≤ p := by
    by_contra! hb
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ s*q by omega)
    have hzp := Nat.mul_le_mul_left z (show 1 ≤ p by omega)
    rw [hz] at lower
    nlinarith only [lower, htop, hzp, hq]
  have gap : s*q+2 < p+q := by
    by_cases h2 : q = 2
    · have hne : s*q ≠ p := by
        intro heq
        have hdiv : 2 ∣ p := ⟨s, by simpa [h2, Nat.mul_comm] using heq.symm⟩
        have hprime : p.Prime := Fact.out
        rcases (Nat.dvd_prime hprime).mp hdiv with h | h <;> omega
      omega
    · omega
  refine ⟨s, ?_, _hspos, lo, hi⟩
  rcases lt_trichotomy k (s*q) with h | h | h
  · have hmul := Nat.mul_le_mul_right p (show k+1 ≤ s*q by omega)
    nlinarith only [lower, hl, hmul, gap]
  · exact h
  · have hmul := Nat.mul_le_mul_right p (show s*q+1 ≤ k by omega)
    nlinarith only [upper, hr, hmul, gap]

private theorem contributing {p k m d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (htop : m ≤ p^2) (hl : m ≤ k*p+2) (hr : k*p ≤ m+2)
    (hd : d ∈ m.properDivisors) (hv : padicValRat p (c d) ≠ 0) :
    ∃ q s, 2 ≤ q ∧ m = d*q ∧ k = s*q ∧ 0 < s := by
  have hpos := Nat.one_lt_of_mem_properDivisors hd
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).1 hd
  obtain ⟨s,hs,hb⟩ := isolate hp htop hl hr hq e.symm (Nat.pos_of_mem_properDivisors hd) hv
  exact ⟨q,s,hq,e,hs,hb.1⟩

private theorem divides_gap {q a b t : ℕ} (ha : q ∣ a) (hb : q ∣ b)
    (hgap : a = b+t ∨ a+t = b) : q ∣ t := by
  rcases hgap with h | h
  · exact (by simpa [h] using Nat.dvd_sub ha hb : q ∣ t)
  · exact (by simpa [← h] using Nat.dvd_sub hb ha : q ∣ t)

private theorem adjacent_sum {p k m : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hm : m ≤ p^2) (hnear : m = k*p+1 ∨ m+1 = k*p) : (∑ d ∈ m.properDivisors, padicValRat p (c d)) = 0 := by
  apply Finset.sum_eq_zero
  intro d hd
  by_contra hv
  obtain ⟨q,s,hq,e,ek,_⟩ := contributing (k := k) hp hm (by rcases hnear with h | h <;> omega)
    (by rcases hnear with h | h <;> omega) hd hv
  have hqm : q ∣ m := Dvd.intro_left d e.symm
  have hqk : q ∣ k := Dvd.intro_left s ek.symm
  have hbad := Nat.le_of_dvd (by decide : 0 < 1) (divides_gap hqm (dvd_mul_of_dvd_left hqk p) hnear)
  omega

private theorem val_multiple {p j : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hj : 0 < j) (hlt : j < p) : padicValRat p (c (j*p)) = 1 := by
  have hmin := Nat.mul_le_mul_right p (show 1 ≤ j by omega)
  have hmax := Nat.mul_le_mul_right p (show j+1 ≤ p by omega)
  have h₁ : j*p+1 ≤ p^2 := by nlinarith
  have h₂ : j*p-1 ≤ p^2 := by omega
  rw [val_recurrence p (by nlinarith : 2 ≤ j*p),
    adjacent_sum (k := j) hp h₁ (Or.inl rfl),
    adjacent_sum (k := j) hp h₂ (Or.inr (by omega)),
    padicValNat.mul (by omega : j ≠ 0) (by omega : p ≠ 0),
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hj hlt),
    padicValNat.self (by omega : 1 < p)]
  norm_num

/-- A shift of size at most two can only import an adjacent even multiplier.
The last inequality also controls the possible quotient of the contributing divisor. -/
private theorem locate {p k m d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (budget : k + 2 < 2*p) (hl : m ≤ k*p+2) (hr : k*p ≤ m+2)
    (hd : d ∈ m.properDivisors) (hv : padicValRat p (c d) ≠ 0) :
    ∃ q s : ℕ, 2 ≤ q ∧ m = d*q ∧ 0 < s ∧
      (k = s*q ∨ (Odd k ∧ (s*q+1 = k ∨ k+1 = s*q) ∧ p+q ≤ s*q+2)) := by
  obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists
    (Nat.ne_of_gt (lt_trans (by decide) (Nat.one_lt_of_mem_properDivisors hd)))).1 hd
  obtain ⟨s,⟨hs,lo,hi⟩,half⟩ := support p (Nat.pos_of_mem_properDivisors hd) hv
  refine ⟨q,s,hq,e,hs,?_⟩
  have lower : (s*q)*p+q ≤ m+s*q := by
    have h := Nat.mul_le_mul_right q (show s*p+1 ≤ d+s by omega)
    nlinarith only [h,e]
  have upper : m+q ≤ (s*q)*p+s*q := by
    have h := Nat.mul_le_mul_right q (show d+1 ≤ s*p+s by omega)
    nlinarith only [h,e]
  have right : s*q < k+2 := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (p-1) bad
    have he (x : ℕ) : x*(p-1) + x = x*p := by
      simpa only [Nat.mul_one, Nat.sub_add_cancel (by omega : 1 ≤ p)] using (Nat.mul_add x (p-1) 1).symm
    nlinarith only [h,he (s*q),he (k+2),lower,hl,budget,hq]
  have left : k < s*q+2 := by
    by_contra! bad
    have h := Nat.mul_le_mul_right p bad
    nlinarith only [h,upper,hr,budget,hq,bad]
  by_cases heq : k = s*q
  · exact Or.inl heq
  have near : s*q+1 = k ∨ k+1 = s*q := by omega
  have narrow : ¬ Odd (s*q) := by
    intro odd
    obtain ⟨os,oq⟩ := Nat.odd_mul.mp odd
    have hq3 : 3 ≤ q := by have := Nat.odd_iff.mp oq; omega
    obtain ⟨l,r⟩ := half os
    rcases near with h | h
    · have b := Nat.mul_le_mul_right q (show 2*d+1 ≤ 2*(s*p)+s by omega)
      have eh := congrArg (fun x : ℕ => x*p) h
      nlinarith only [b,hr,hq3,e,eh,budget,h]
    · have b := Nat.mul_le_mul_right q (show 2*(s*p)+1 ≤ 2*d+s by omega)
      have eh := congrArg (fun x : ℕ => x*p) h
      nlinarith only [b,hl,hq3,e,eh,budget,h]
  have ok : Odd k := by rw [Nat.odd_iff] at narrow ⊢; omega
  refine Or.inr ⟨ok, near, ?_⟩
  rcases near with h | h
  · have eh := congrArg (fun x : ℕ => x*p) h
    nlinarith only [upper,hr,eh]
  · have eh := congrArg (fun x : ℕ => x*p) h
    nlinarith only [lower,hl,eh]

private theorem center_locate {p k d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (budget : k + 2 < 2*p) (hd : d ∈ (k*p).properDivisors) (hv : padicValRat p (c d) ≠ 0) :
    ∃ q s : ℕ, 2 ≤ q ∧ k*p = d*q ∧ k = s*q ∧ 0 < s := by
  obtain ⟨q,s,hq,e,hs,h⟩ := locate (k := k) hp budget (by omega) (by omega) hd hv
  refine ⟨q,s,hq,e,?_,hs⟩
  rcases h with he | ⟨ok,near,sz⟩
  · exact he
  have hd₁ : q ∣ k*p := Dvd.intro_left d e.symm
  have hd₂ : q ∣ s*q*p := dvd_mul_of_dvd_left (dvd_mul_left q s) p
  have hdq : q ∣ p := by
    apply divides_gap hd₁ hd₂
    rcases near with h | h
    · left; rw [← h, Nat.add_mul, Nat.one_mul]
    · right; rw [← h, Nat.add_mul, Nat.one_mul]
  have eq : q = p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp hdq).resolve_left (by omega)
  have sm : s = 1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right q (show 2 ≤ s by omega)
    omega
  rw [sm,one_mul,eq] at near
  have op := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_iff.mpr (by omega))
  have ok' := Nat.odd_iff.mp ok
  omega

private theorem central_sum {p k : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hk : 0 < k) (budget : k + 2 < 2*p) : (∑ d ∈ (k*p).properDivisors, padicValRat p (c d)) = (k.properDivisors.card : ℤ) := by
  classical
  symm
  calc
    _ = ∑ _ ∈ k.properDivisors, (1 : ℤ) := by simp
    _ = (∑ d ∈ (k*p).properDivisors, padicValRat p (c d)) := by
      apply sum_bij_ne_zero (fun j _ _ => j*p)
      · intro j hj _
        obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hj
        exact Nat.mem_properDivisors.mpr
          ⟨mul_dvd_mul_right hd p, Nat.mul_lt_mul_of_pos_right hl (by omega)⟩
      · intro i _ _ j _ _ e
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) e
      · intro d hd hv
        obtain ⟨q,s,hq,e,ek,hs⟩ := center_locate hp budget hd hv
        have ed : d = s*p := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q)
          (by calc d*q = k*p := e.symm
                   _ = (s*p)*q := by rw [ek]; ring)
        have hs' : s ∈ k.properDivisors :=
          (Nat.mem_properDivisors_iff_exists (by omega : k ≠ 0)).2 ⟨q,hq,ek⟩
        exact ⟨s, hs', by norm_num, ed.symm⟩
      · intro j hj _
        exact (val_multiple hp (Nat.pos_of_mem_properDivisors hj)
          (by
            obtain ⟨q,hq,e⟩ := (Nat.mem_properDivisors_iff_exists (by omega : k ≠ 0)).1 hj
            have := Nat.mul_le_mul_left j (show 2 ≤ q by omega)
            omega)).symm

private theorem translated_sum {p k m : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hm : 0 < m) (budget : k + 2 < 2*p) (hnear : m = k*p+2 ∨ m+2 = k*p) 
    (clean : ∀ K q : ℕ, Odd k → (K+1 = k ∨ k+1 = K) → 3 ≤ q →
      q ∣ K → q ∣ m → p+q ≤ K+2 → False) :
    (∑ d ∈ m.properDivisors, padicValRat p (c d)) = if 2 ∣ k then padicValRat p (c (m/2)) else 0 := by
  have single {d : ℕ} (hd : d ∈ m.properDivisors) (hv : padicValRat p (c d) ≠ 0) :
      d = m/2 ∧ 2 ∣ k := by
    obtain ⟨q,s,hq,e,_,alt⟩ := locate (k := k) hp budget (by rcases hnear with h | h <;> omega)
      (by rcases hnear with h | h <;> omega) hd hv
    have ek : k = s*q := by
      rcases alt with he | ⟨ok,near,sz⟩
      · exact he
      have op := (Fact.out : p.Prime).odd_iff.mpr (by omega)
      have odd := Nat.odd_iff.mp (ok.mul op)
      have oq : 3 ≤ q := by
        by_contra! bad
        rw [show q = 2 by omega] at e
        rcases hnear with h | h <;> omega
      exact (clean (s*q) q ok near oq (dvd_mul_left q s) (Dvd.intro_left d e.symm) sz).elim
    have hqk : q ∣ k := Dvd.intro_left s ek.symm
    have hq2 := divides_gap (Dvd.intro_left d e.symm : q ∣ m) (dvd_mul_of_dvd_left hqk p) hnear
    have eq : q = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) hq2; omega
    subst q
    exact ⟨by omega, hqk⟩
  split
  next h =>
    have hkp := dvd_mul_of_dvd_left h p
    have h2m : 2 ∣ m := by
      rcases hnear with hm | hm
      · rw [hm]; exact dvd_add hkp (dvd_refl 2)
      · have hs := Nat.dvd_sub hkp (dvd_refl 2)
        simpa [← hm] using hs
    have hc : m/2 ∈ m.properDivisors :=
      (Nat.mem_properDivisors_iff_exists (by omega : m ≠ 0)).2
        ⟨2, by decide, (Nat.div_mul_cancel h2m).symm⟩
    exact Finset.sum_eq_single_of_mem (m/2) hc (fun d hd hne =>
      by_contra fun hv => hne (single hd hv).1)
  next h =>
    exact Finset.sum_eq_zero (fun d hd => by_contra fun hv => h (single hd hv).2)

private theorem divisor_count_grows {j : ℕ} (hj : 0 < j) :
    j.properDivisors.card < (2*j).properDivisors.card := by
  have hjlt : j < 2*j := by omega
  have hdvd : j ∣ 2*j := dvd_mul_left j 2
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro d hd
    have h := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨h.1.trans hdvd, h.2.trans hjlt⟩
  · intro e
    have h : j ∈ (2*j).properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd,hjlt⟩
    rw [← e] at h
    exact (Nat.lt_irrefl j) (Nat.mem_properDivisors.mp h).2

private theorem unit_at_center {p k n : ℕ} (hp : 2 ≤ p)
    (hnear : n = k*p+1 ∨ n+1 = k*p) : padicValNat p n = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have h1 := divides_gap h (dvd_mul_left p k) hnear
  have := Nat.le_of_dvd (by decide : 0 < 1) h1
  omega

/-- The translated contribution can cancel at most the previous divisor count. -/
private theorem bounds (p : ℕ) [Fact p.Prime] (hp : 2 < p) (k : ℕ) :
    ∀ n : ℕ, 0 < k → 2 ≤ n → k + 2 < 2*p → (n = k*p+1 ∨ n+1 = k*p) →
      (∀ m K q : ℕ, m + k*p = 2*n → Odd k → (K+1 = k ∨ k+1 = K) →
        3 ≤ q → q ∣ K → q ∣ m → p+q ≤ K+2 → False) →
      -(k.properDivisors.card : ℤ) ≤ padicValRat p (c n) ∧ padicValRat p (c n) ≤ 0 ∧ (1 < k → padicValRat p (c n) < 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk hn budget hnear clean
    obtain ⟨m,hm,hshift,hpair,heq⟩ :
        ∃ m : ℕ, 0 < m ∧ (m=k*p+2 ∨ m+2=k*p) ∧
          ((n+1=k*p ∧ n-1=m) ∨ (n-1=k*p ∧ n+1=m)) ∧ m+k*p = 2*n := by
      rcases hnear with h | h
      · exact ⟨n+1, by omega, Or.inl (by omega), Or.inr ⟨by omega,rfl⟩, by omega⟩
      · exact ⟨n-1, by omega, Or.inr (by omega), Or.inl ⟨h,rfl⟩, by omega⟩
    have hval : padicValRat p (c n) = -(k.properDivisors.card : ℤ) -
        (if 2 ∣ k then padicValRat p (c (m/2)) else 0) := by
      rw [val_recurrence p hn, unit_at_center (by omega : 2 ≤ p) hnear]
      rcases hpair with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
        rw [ha,hb,central_sum hp hk budget,translated_sum hp hm budget hshift (fun K q => clean m K q heq)] <;> omega
    by_cases heven : 2 ∣ k
    · rw [if_pos heven] at hval
      obtain ⟨j,hj⟩ := heven
      have hjpos : 0 < j := by omega
      have h2 : k*p = 2*(j*p) := by rw [hj]; ring
      have hjp : p ≤ j*p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ j by omega)
      have near' : m/2 = j*p+1 ∨ m/2+1 = j*p := by
        rcases hshift with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have next := ih j (by omega) (m/2) hjpos
        (by rcases near' with h | h <;> omega) (by omega) near' (by
          intro t K q _ _ hK hq _ _ hsize
          omega)
      have hcard := divisor_count_grows hjpos
      rw [← hj] at hcard
      omega
    · rw [if_neg heven] at hval
      refine ⟨by omega, by omega, ?_⟩
      intro hk2
      have hcard : 0 < k.properDivisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hk2⟩
      omega


/-- Every factor in the new range must give a divisor of the opposite neighbor
which also divides an adjacent multiplier. This is unconditional. -/
theorem necessary_collision {n k p : ℕ} (hn : 2 < n) (hk : 1 < k)
    (hp : p.Prime) (near : n = k*p+1 ∨ n+1 = k*p) (budget : k+2 < 2*p)
    (heq : c n = (n : ℚ)) :
    ∃ m K q : ℕ, m + k*p = 2*n ∧ Odd k ∧ (K+1 = k ∨ k+1 = K) ∧
      3 ≤ q ∧ q ∣ K ∧ q ∣ m ∧ p+q ≤ K+2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra clean
  have neg := (bounds p (by omega) k n (by omega) (by omega) budget near
    (by
      intro m K q hm ok hK hq hqK hqm size
      exact clean ⟨m,K,q,hm,ok,hK,hq,hqK,hqm,size⟩)).2.2 hk
  rw [heq, padicValRat.of_nat, unit_at_center hp.two_le near] at neg
  omega

/-- All prime factors of composite neighbors are below the new cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → (¬ (n-1).Prime ∨ ¬ (n+1).Prime) →
    (∀ m p : ℕ, (m = n-1 ∨ m = n+1) → ¬ m.Prime →
      p.Prime → p ∣ m → p^2 < n+1) →
    (∀ k p : ℕ, 1 < k → p.Prime → (n = k*p+1 ∨ n+1 = k*p) → 2*p ≤ k+2) →
    c n ≠ (n : ℚ)

/-- There is a factor in the new range, and every such factor has a collision.
In particular, n is even and the quotient q is at most k + 3 - p. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    (∀ m p : ℕ, (m = n-1 ∨ m = n+1) → ¬ m.Prime →
      p.Prime → p ∣ m → p^2 < n+1) →
    (∃ k p : ℕ, 1 < k ∧ p.Prime ∧ (n = k*p+1 ∨ n+1 = k*p) ∧ k+2 < 2*p) →
    (∀ k p : ℕ, 1 < k → p.Prime → (n = k*p+1 ∨ n+1 = k*p) → k+2 < 2*p →
      ∃ m K q : ℕ, m + k*p = 2*n ∧ Odd k ∧ (K+1 = k ∨ k+1 = K) ∧
        3 ≤ q ∧ q ∣ K ∧ q ∣ m ∧ p+q ≤ K+2) →
    c n ≠ (n : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a277439_R1.H2 := by
  intro far collision n hn composite small heq
  by_cases h : ∃ k p : ℕ, 1 < k ∧ p.Prime ∧ (n = k*p+1 ∨ n+1 = k*p) ∧ k+2 < 2*p
  · exact collision n hn small h (fun _ _ hk hp near budget =>
      necessary_collision hn hk hp near budget heq) heq
  · exact far n hn composite small (fun k p hk hp near =>
      le_of_not_gt fun budget => h ⟨k,p,hk,hp,near,budget⟩) heq

end OMA.R_oeis_a277439_R1_H2_R1

