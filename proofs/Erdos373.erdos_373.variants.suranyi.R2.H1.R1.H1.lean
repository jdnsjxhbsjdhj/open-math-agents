import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R2_H1_R1
/-! Finite verification by a carry bound and checked integer Newton approximations. -/
open scoped Nat

private noncomputable def fact (b : ℕ) : ℕ :=
  Nat.rec 1 (fun i r => Nat.mul (i+1) r) b
private noncomputable def bits (x : ℕ) : ℕ :=
  Nat.rec 0 (fun i r => let a := r + 2^(13-i); if 2^a ≤ x then a else r) 14
private noncomputable def root (x k : ℕ) : ℕ :=
  Nat.rec (2^(bits x / k + 1)) (fun _ a =>
    Nat.div (Nat.add (Nat.mul (k-1) a) (Nat.div x (Nat.pow a (k-1)))) k) 40
private noncomputable def prod (m k : ℕ) : ℕ :=
  Nat.rec 1 (fun i r => Nat.mul (Nat.sub m i) r) k

private noncomputable def every (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i r => r && f i) n

private noncomputable def candidate (b x k : ℕ) : ℕ :=
  if b < 300 ∧ x < prod (b+k) k then b+k-1 else
  if bits x / k < 14 then
    Nat.rec 0 (fun i r => let a := r + 2^(14-i); if prod a k < x then a else r) 15
  else
    let a := root x k + k/2
    if prod a k < x then a else a-1

private noncomputable def test (b k : ℕ) : Bool :=
  let x := fact b
  let m := candidate b x k
  ((m < b+k) || (prod m k < x)) && (x < prod (m+1) k)

private noncomputable def row (b : ℕ) : Bool :=
  every (fun j =>
    let k := j+2
    (20*b < (b-k-3)*k) || (10*(b-k) < k) || test b k)
    (if b < 300 then b-2 else 26)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block9 : every (fun i => row (9+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block59 : every (fun i => row (59+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block109 : every (fun i => row (109+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block159 : every (fun i => row (159+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block209 : every (fun i => row (209+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block259 : every (fun i => row (259+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block309 : every (fun i => row (309+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block359 : every (fun i => row (359+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block409 : every (fun i => row (409+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block459 : every (fun i => row (459+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block509 : every (fun i => row (509+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block559 : every (fun i => row (559+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block609 : every (fun i => row (609+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block659 : every (fun i => row (659+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block709 : every (fun i => row (709+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block759 : every (fun i => row (759+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block809 : every (fun i => row (809+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block859 : every (fun i => row (859+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block909 : every (fun i => row (909+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block959 : every (fun i => row (959+i)) 50 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
private theorem block1009 : every (fun i => row (1009+i)) 15 = true := by decide +kernel

private theorem every_spec {f : ℕ → Bool} {n : ℕ} (h : every f n = true)
    {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every f n && f n) = true at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i = n
    · exact e.symm ▸ h₂
    exact ih h₁ (by omega)

private theorem rowSegment {a n : ℕ} (h : every (fun i => row (a+i)) n = true)
    {b : ℕ} (lo : a ≤ b) (hi : b < a+n) : row b = true := by
  simpa only [Nat.add_sub_of_le lo] using every_spec h (i := b-a) (by omega)

private theorem fact_eq (b : ℕ) : fact b = b.factorial := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (b+1) * fact b = _
    rw [ih, Nat.factorial_succ]

private theorem prod_eq (m k : ℕ) : prod m k = m.descFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (m-k) * prod m k = _
    rw [ih, Nat.descFactorial_succ]

private theorem lower {n k : ℕ} (h : 2 * k ≤ n) :
    2 ^ k * k ! ≤ n.descFactorial k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.succ_descFactorial_succ, Nat.factorial_succ, pow_succ,
      show 2 ^ k * 2 * ((k + 1) * k !) = (2 * (k + 1)) * (2 ^ k * k !) by ring]
    exact Nat.mul_le_mul (by omega) (ih (n := m) (by omega))

private theorem carries {n k b d : ℕ} (hk : k ≤ n) (hd : d ≤ b)
    (he : n.choose k = b.descFactorial d) :
    d / 2 ≤ Nat.log 2 n := by
  have hval : d / 2 ≤ padicValNat 2 (d !) := by
    have e := padicValNat_factorial_mul_add (d / 2) (Nat.mod_lt d (by decide : 0 < 2))
    rw [Nat.div_add_mod, padicValNat_factorial_mul] at e
    omega
  have hu := padicValNat_choose (p := 2) hk (Nat.lt_succ_self (Nat.log 2 n))
  have hu' : padicValNat 2 (n.choose k) ≤ Nat.log 2 n := by
    rw [hu]
    exact (Finset.card_filter_le _ _).trans (by simp)
  rw [he, Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero d) (Nat.choose_ne_zero hd)] at hu'
  omega

private theorem exclude {b k n : ℕ} (hb : 9 ≤ b) (hs : b < 1024)
    (hk : 2 ≤ k) (hkb : k < b) (hn : b+k ≤ n) (hr : row b = true)
    (he : n.descFactorial k = b !) : False := by
  let d := b-k
  have hsum : b = d+k := by unfold d; omega
  have hd : d ≤ b := by omega
  have hc : n.choose k = b.descFactorial d := by
    apply Nat.mul_left_cancel k.factorial_pos
    rw [← Nat.descFactorial_eq_factorial_mul_choose, he]
    simpa only [show b - d = k by omega] using (Nat.factorial_mul_descFactorial hd).symm
  have hp : 2 ^ (d / 2) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (carries (by omega) hd hc)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hL : b ≤ 2^10 := by norm_num; omega
  have hkd : k ≤ 10*d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    have hl := lower (n := n) (k := k) (by omega)
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (2 ^ k), hc] at hl
    exact (Nat.le_of_mul_le_mul_left hl k.factorial_pos).trans
      ((b.descFactorial_le_pow d).trans (Nat.pow_le_pow_left hL d))
  have hpow : 2 ^ (d / 2 * k) ≤ 2 ^ (k + 10*b) := by
    calc
      _ = (2 ^ (d / 2)) ^ k := pow_mul _ _ _
      _ ≤ (2 * (n + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ k * (n + 1 - k) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * b ! := Nat.mul_le_mul_left _ ((Nat.pow_sub_le_descFactorial n k).trans_eq he)
      _ ≤ 2 ^ k * (2 ^ 10) ^ b :=
        Nat.mul_le_mul_left _ (b.factorial_le_pow.trans (Nat.pow_le_pow_left hL b))
      _ = _ := by rw [pow_add 2 k (10*b), pow_mul 2 10 b]
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have bound : (d-3)*k ≤ 20*b := by
    by_cases h : d ≤ 3
    · simp [Nat.sub_eq_zero_of_le h]
    nlinarith [Nat.mul_le_mul_right k (show d-3+2 ≤ 2*(d/2) by omega)]
  have idx : k-2 < (if b < 300 then b-2 else 26) := by
    split
    · omega
    by_contra! h
    have h₁ := Nat.mul_le_mul_left (d-3) (show 28 ≤ k by omega)
    have h₂ := Nat.mul_le_mul_right k (show 25 ≤ d-3 by omega)
    have hk' : k ≤ 4*d := by omega
    have h₃ := Nat.mul_le_mul_left (d-23) (show 60 ≤ k by omega)
    have h₄ : (d-23)*k ≤ 20*d := by
      rw [show d-3 = d-23+20 by omega, add_mul] at bound
      omega
    omega
  unfold row at hr
  have ht := every_spec hr idx
  dsimp only at ht
  rw [Nat.sub_add_cancel hk] at ht
  change (decide (20*b < (d-3)*k) || decide (10*d < k) || test b k) = true at ht
  simp only [not_lt.mpr bound, not_lt.mpr hkd, decide_false, Bool.false_or] at ht
  unfold test at ht
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, prod_eq, fact_eq] at ht
  obtain ⟨hm,hu⟩ := ht
  let m := candidate b (b !) k
  have hnm : n ≤ m := by
    by_contra! h
    exact hu.not_ge ((Nat.descFactorial_le k h).trans_eq he)
  rcases hm with h | h
  · change m < b+k at h
    omega
  · exact h.not_ge (he.symm.le.trans (Nat.descFactorial_le k hnm))

private theorem finish {b k : ℕ} (hb : 9 ≤ b) (hs : b < 1024)
    (hk : 2 ≤ k) (hkb : k < b) (hr : row b = true) :
    ∃ m : ℕ, (m < b + k ∨ m.descFactorial k < b !) ∧ b ! < (m + 1).descFactorial k := by
  let P := fun n : ℕ => n.descFactorial k ≤ b.factorial
  let m := Nat.findGreatest P (b ! + k)
  have hm : P m := Nat.findGreatest_spec (m := k) (by omega)
    (by simpa [P, Nat.descFactorial_eq_factorial_mul_choose] using Nat.factorial_le (show k ≤ b by omega))
  refine ⟨m, ?_, ?_⟩
  · exact or_iff_not_imp_left.mpr fun h =>
      lt_of_le_of_ne hm (exclude hb hs hk hkb (by omega) hr)
  · by_cases h : m+1 ≤ b ! + k
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self m) h)
    · exact lt_of_lt_of_le (show b ! < (m+1+1-k)^k from
        lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) _))
        (Nat.pow_sub_le_descFactorial _ _)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R2_H1_R1.H1 := by
  intro b k hb hs hk hkb
  apply finish hb hs hk hkb
  by_cases h9 : b < 59
  · exact rowSegment block9 (by omega) (by omega)
  by_cases h59 : b < 109
  · exact rowSegment block59 (by omega) (by omega)
  by_cases h109 : b < 159
  · exact rowSegment block109 (by omega) (by omega)
  by_cases h159 : b < 209
  · exact rowSegment block159 (by omega) (by omega)
  by_cases h209 : b < 259
  · exact rowSegment block209 (by omega) (by omega)
  by_cases h259 : b < 309
  · exact rowSegment block259 (by omega) (by omega)
  by_cases h309 : b < 359
  · exact rowSegment block309 (by omega) (by omega)
  by_cases h359 : b < 409
  · exact rowSegment block359 (by omega) (by omega)
  by_cases h409 : b < 459
  · exact rowSegment block409 (by omega) (by omega)
  by_cases h459 : b < 509
  · exact rowSegment block459 (by omega) (by omega)
  by_cases h509 : b < 559
  · exact rowSegment block509 (by omega) (by omega)
  by_cases h559 : b < 609
  · exact rowSegment block559 (by omega) (by omega)
  by_cases h609 : b < 659
  · exact rowSegment block609 (by omega) (by omega)
  by_cases h659 : b < 709
  · exact rowSegment block659 (by omega) (by omega)
  by_cases h709 : b < 759
  · exact rowSegment block709 (by omega) (by omega)
  by_cases h759 : b < 809
  · exact rowSegment block759 (by omega) (by omega)
  by_cases h809 : b < 859
  · exact rowSegment block809 (by omega) (by omega)
  by_cases h859 : b < 909
  · exact rowSegment block859 (by omega) (by omega)
  by_cases h909 : b < 959
  · exact rowSegment block909 (by omega) (by omega)
  by_cases h959 : b < 1009
  · exact rowSegment block959 (by omega) (by omega)
  exact rowSegment block1009 (by omega) (by omega)
