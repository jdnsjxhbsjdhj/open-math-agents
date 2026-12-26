import OMAReductions.R_oeis_a239451_R1_H2_R1

-- Credit: @Cameron-Lyons
-- Thanks to @chrisneeley and @mattdax for notes 3107428 and 3127173.
-- The latter supplies two large divisors used in the certificate for index 1233.

/-!
We check exactly the finite step, using one-based prime indices.
A block of consecutive integers can be checked by computing a short list of
primes. Above 142 and up to 20000 the only test needed is coprimality with
142 factorial. The block proofs give both the prime count and all the
witnesses between two consecutive ranks. For the larger primes appearing
as sums we give recursive Lucas certificates.
-/

namespace PascalWitness
open OMA.S_oeis_a239451

def test (p : ℕ) : Bool :=
  if p ≤ 142 then decide p.Prime else p.gcd (Nat.factorial 142) == 1

lemma test_spec {p : ℕ} (hp : p ≤ 20000) : test p = true ↔ p.Prime := by
  unfold test
  split
  · simp
  · rename_i hl
    rw [beq_iff_eq]
    constructor
    · intro h
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro m hm hb hd
      have hs : p.sqrt < 143 := Nat.sqrt_lt.mpr (by omega)
      have ht := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) (by omega : m ≤ 142))
      rw [h, Nat.dvd_one] at ht
      omega
    · intro h
      exact h.coprime_iff_not_dvd.mpr fun d => hl (h.dvd_factorial.mp d)

lemma small {p : ℕ} (h : p ≤ 20000) (e : test p = true) : p.Prime :=
  (test_spec h).mp e

def scan (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if test (a+n) then (a+n) :: scan a n else scan a n

lemma scan_length (a n : ℕ) (hb : a+n ≤ 20000) :
    Nat.count Nat.Prime (a+n) = Nat.count Nat.Prime a + (scan a n).length := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), scan]
    by_cases h : (a+n).Prime <;> simp [test_spec (show a+n ≤ 20000 by omega), h, Nat.add_assoc]

lemma scan_mem {a n p : ℕ} (hb : a+n ≤ 20000) (ha : a ≤ p) (hp : p < a+n)
    (h : p.Prime) : p ∈ scan a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan]
    by_cases e : p = a+n
    · subst p
      simp [(test_spec (show a+n ≤ 20000 by omega)).mpr h]
    · specialize ih (by omega) (by omega)
      split <;> simp [ih]

lemma more {a i : ℕ} (n k : ℕ) (h : Nat.count Nat.Prime a = i)
    (hb : a+n ≤ 20000) (hc : (scan a n).length = k) : Nat.count Nat.Prime (a+n) = i+k := by
  rw [scan_length _ _ hb, h, hc]

lemma index {k p : ℕ} (hp : p ≤ 20000) (ht : test p = true)
    (hc : (scan 0 p).length = k-1) : pr k = p := by
  have he := scan_length 0 p (by omega)
  rw [Nat.zero_add, Nat.count_zero, Nat.zero_add, hc] at he
  unfold pr
  rw [← he]
  exact Nat.nth_count ((test_spec hp).mp ht)

def Good (p : ℕ) : Prop :=
  ∃ k : ℕ, 1 < k ∧ k ≤ 44 ∧ (p + Nat.choose (pr k - 1) ((pr k - 1) / 2)).Prime

def Through (b j : ℕ) : Prop :=
  Nat.count Nat.Prime b = j ∧ ∀ n : ℕ, 1000 < n → n ≤ j → Good (pr n)

lemma extend {a i : ℕ} (m : ℕ) (L : List ℕ) (h : Through a i) (hb : a+m ≤ 20000)
    (ht : scan a m = L) (hg : ∀ p ∈ L, Good p) : Through (a+m) (i+L.length) := by
  have hc := more m _ h.1 hb (congrArg List.length ht)
  refine ⟨hc, fun n hn hi => ?_⟩
  by_cases he : n ≤ i
  · exact h.2 n hn he
  have hr : Nat.count Nat.Prime (pr n) = n-1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime _
  have ha : a ≤ pr n := by
    by_contra! hlt
    have hlt' := Nat.count_strict_mono (Nat.prime_nth_prime (n-1)) (show pr n < a from hlt)
    change Nat.count Nat.Prime (pr n) < _ at hlt'
    rw [hr, h.1] at hlt'
    omega
  have hend : pr n < a+m := Nat.nth_lt_of_lt_count (by omega)
  exact hg _ (ht ▸ scan_mem hb ha hend (Nat.prime_nth_prime _))

lemma done (h : Through 10658 1300) : OMA.R_oeis_a239451_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨k, hk, h44, hp⟩ := h.2 n hl hu
  refine ⟨k, hk, ?_, hp⟩
  have hn : (1000 : ℝ) < n := by exact_mod_cast hl
  have hs : (30 : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog : (2 : ℝ) ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hk' : (k : ℝ) ≤ 44 := by exact_mod_cast h44
  nlinarith

/-! The fuel counts binary digits. Only residues occur in the arithmetic checks. -/
def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, e =>
    ((residue p a t (e / 2)) ^ 2 * (if e % 2 = 1 then a else 1)) % p

lemma residue_eq (p a t e : ℕ) (he : e < 2^t) :
    (residue p a t e : ZMod p) = (a : ZMod p)^e := by
  induction t generalizing e with
  | zero =>
    rw [pow_zero] at he
    rw [show e = 0 by omega, pow_zero, residue, Nat.cast_one]
  | succ t ih =>
    rw [pow_succ] at he
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ (by omega), ← pow_mul]
    split
    · rw [← pow_succ, show e/2*2+1 = e by omega]
    · rw [Nat.cast_one, mul_one, show e/2*2 = e by omega]

def Verified (ps : List ℕ) : Prop := ∀ q ∈ ps, Nat.Prime q

lemma empty : Verified [] := by simp [Verified]

lemma push {p : ℕ} {ps : List ℕ} (h : Nat.Prime p) (hs : Verified ps) :
    Verified (p :: ps) := List.forall_mem_cons.mpr ⟨h,hs⟩

lemma prime_mem {q : ℕ} (hq : q.Prime) {ps : List ℕ} (hs : Verified ps)
    (hd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons p ps ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases List.forall_mem_cons.mp hs with ⟨hp,hs⟩
    rcases hd with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih hs h))

def check (p a t : ℕ) (ps : List ℕ) : Bool :=
  decide (1 < p) && (ps.prod == p-1) && decide (p-1 < 2^t) &&
    (residue p a t (p-1) == 1) &&
    ps.all (fun q => residue p a t ((p-1)/q) % p != 1)

lemma proves (p a t : ℕ) (ps : List ℕ) (h : Verified ps) (hc : check p a t ps = true) :
    p.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at hc
  rcases hc with ⟨⟨⟨⟨hp, he⟩, hb⟩, hr⟩, ho⟩
  let _ : Fact (1 < p) := ⟨hp⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_eq p a t _ hb, hr, Nat.cast_one]
  · intro q hq hd hpow
    have hmem := prime_mem hq h (he.symm ▸ hd)
    apply ho q hmem
    rw [← ZMod.val_natCast, residue_eq p a t _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb),
      hpow, ZMod.val_one]

/-- Evaluate each central coefficient just once, by the factorial formula. -/
def Center (k c : ℕ) : Prop :=
  1 < k ∧ k ≤ 44 ∧ (pr k - 1).choose ((pr k - 1) / 2) = c

lemma center (k p c : ℕ) (hk : 1 < k) (hl : k ≤ 44) (he : pr k = p)
    (hc : (p-1).factorial / (((p-1)/2).factorial * (p-1-(p-1)/2).factorial) = c) :
    Center k c := by
  refine ⟨hk, hl, ?_⟩
  rw [he, Nat.choose_eq_factorial_div_factorial (by omega)]
  exact hc

lemma cover (p : ℕ) {k c : ℕ} (h : Center k c) (hp : (p+c).Prime) : Good p := by
  exact ⟨k, h.1, h.2.1, by rw [h.2.2]; exact hp⟩

lemma allNil : ∀ p ∈ ([] : List ℕ), Good p := by simp

lemma allCons {p : ℕ} {ps : List ℕ} (h : Good p) (hs : ∀ q ∈ ps, Good q) :
    ∀ q ∈ p :: ps, Good q := List.forall_mem_cons.mpr ⟨h,hs⟩

/-- Small factors shared across the certificates. -/
lemma p2 : Nat.Prime 2 := small (p := 2) (by decide) (by decide +kernel)
lemma p3 : Nat.Prime 3 := small (p := 3) (by decide) (by decide +kernel)
lemma p5 : Nat.Prime 5 := small (p := 5) (by decide) (by decide +kernel)
lemma p7 : Nat.Prime 7 := small (p := 7) (by decide) (by decide +kernel)
lemma p11 : Nat.Prime 11 := small (p := 11) (by decide) (by decide +kernel)
lemma p13 : Nat.Prime 13 := small (p := 13) (by decide) (by decide +kernel)
lemma p17 : Nat.Prime 17 := small (p := 17) (by decide) (by decide +kernel)
lemma p19 : Nat.Prime 19 := small (p := 19) (by decide) (by decide +kernel)
lemma p23 : Nat.Prime 23 := small (p := 23) (by decide) (by decide +kernel)
lemma p29 : Nat.Prime 29 := small (p := 29) (by decide) (by decide +kernel)
lemma p31 : Nat.Prime 31 := small (p := 31) (by decide) (by decide +kernel)
lemma p37 : Nat.Prime 37 := small (p := 37) (by decide) (by decide +kernel)
lemma p41 : Nat.Prime 41 := small (p := 41) (by decide) (by decide +kernel)
lemma p43 : Nat.Prime 43 := small (p := 43) (by decide) (by decide +kernel)
lemma p47 : Nat.Prime 47 := small (p := 47) (by decide) (by decide +kernel)
lemma p53 : Nat.Prime 53 := small (p := 53) (by decide) (by decide +kernel)
lemma p59 : Nat.Prime 59 := small (p := 59) (by decide) (by decide +kernel)
lemma p61 : Nat.Prime 61 := small (p := 61) (by decide) (by decide +kernel)
lemma p67 : Nat.Prime 67 := small (p := 67) (by decide) (by decide +kernel)
lemma p71 : Nat.Prime 71 := small (p := 71) (by decide) (by decide +kernel)
lemma p73 : Nat.Prime 73 := small (p := 73) (by decide) (by decide +kernel)
lemma p79 : Nat.Prime 79 := small (p := 79) (by decide) (by decide +kernel)
lemma p83 : Nat.Prime 83 := small (p := 83) (by decide) (by decide +kernel)
lemma p151 : Nat.Prime 151 := small (p := 151) (by decide) (by decide +kernel)
lemma p163 : Nat.Prime 163 := small (p := 163) (by decide) (by decide +kernel)
lemma p313 : Nat.Prime 313 := small (p := 313) (by decide) (by decide +kernel)
lemma p317 : Nat.Prime 317 := small (p := 317) (by decide) (by decide +kernel)
lemma p709 : Nat.Prime 709 := small (p := 709) (by decide) (by decide +kernel)
lemma p8059 : Nat.Prime 8059 := small (p := 8059) (by decide) (by decide +kernel)
lemma p8089 : Nat.Prime 8089 := small (p := 8089) (by decide) (by decide +kernel)
lemma p8167 : Nat.Prime 8167 := small (p := 8167) (by decide) (by decide +kernel)
lemma p8269 : Nat.Prime 8269 := small (p := 8269) (by decide) (by decide +kernel)
lemma p8293 : Nat.Prime 8293 := small (p := 8293) (by decide) (by decide +kernel)
lemma p8317 : Nat.Prime 8317 := small (p := 8317) (by decide) (by decide +kernel)
lemma p8389 : Nat.Prime 8389 := small (p := 8389) (by decide) (by decide +kernel)
lemma p8431 : Nat.Prime 8431 := small (p := 8431) (by decide) (by decide +kernel)
lemma p8467 : Nat.Prime 8467 := small (p := 8467) (by decide) (by decide +kernel)
lemma p8521 : Nat.Prime 8521 := small (p := 8521) (by decide) (by decide +kernel)
lemma p8629 : Nat.Prime 8629 := small (p := 8629) (by decide) (by decide +kernel)
lemma p8647 : Nat.Prime 8647 := small (p := 8647) (by decide) (by decide +kernel)
lemma p8719 : Nat.Prime 8719 := small (p := 8719) (by decide) (by decide +kernel)
lemma p8887 : Nat.Prime 8887 := small (p := 8887) (by decide) (by decide +kernel)
lemma p8929 : Nat.Prime 8929 := small (p := 8929) (by decide) (by decide +kernel)
lemma p8971 : Nat.Prime 8971 := small (p := 8971) (by decide) (by decide +kernel)
lemma p9013 : Nat.Prime 9013 := small (p := 9013) (by decide) (by decide +kernel)
lemma p9049 : Nat.Prime 9049 := small (p := 9049) (by decide) (by decide +kernel)
lemma p9157 : Nat.Prime 9157 := small (p := 9157) (by decide) (by decide +kernel)
lemma p9181 : Nat.Prime 9181 := small (p := 9181) (by decide) (by decide +kernel)
lemma p9241 : Nat.Prime 9241 := small (p := 9241) (by decide) (by decide +kernel)
lemma p9277 : Nat.Prime 9277 := small (p := 9277) (by decide) (by decide +kernel)
lemma p9283 : Nat.Prime 9283 := small (p := 9283) (by decide) (by decide +kernel)
lemma p9343 : Nat.Prime 9343 := small (p := 9343) (by decide) (by decide +kernel)
lemma p9397 : Nat.Prime 9397 := small (p := 9397) (by decide) (by decide +kernel)
lemma p9439 : Nat.Prime 9439 := small (p := 9439) (by decide) (by decide +kernel)
lemma p9463 : Nat.Prime 9463 := small (p := 9463) (by decide) (by decide +kernel)
lemma p9479 : Nat.Prime 9479 := small (p := 9479) (by decide) (by decide +kernel)
lemma p9497 : Nat.Prime 9497 := small (p := 9497) (by decide) (by decide +kernel)
lemma p9749 : Nat.Prime 9749 := small (p := 9749) (by decide) (by decide +kernel)
lemma p9769 : Nat.Prime 9769 := small (p := 9769) (by decide) (by decide +kernel)
lemma p9787 : Nat.Prime 9787 := small (p := 9787) (by decide) (by decide +kernel)
lemma p9817 : Nat.Prime 9817 := small (p := 9817) (by decide) (by decide +kernel)
lemma p9839 : Nat.Prime 9839 := small (p := 9839) (by decide) (by decide +kernel)
lemma p9857 : Nat.Prime 9857 := small (p := 9857) (by decide) (by decide +kernel)
lemma p9859 : Nat.Prime 9859 := small (p := 9859) (by decide) (by decide +kernel)
lemma p9907 : Nat.Prime 9907 := small (p := 9907) (by decide) (by decide +kernel)
lemma p9931 : Nat.Prime 9931 := small (p := 9931) (by decide) (by decide +kernel)
lemma p9941 : Nat.Prime 9941 := small (p := 9941) (by decide) (by decide +kernel)
lemma p9973 : Nat.Prime 9973 := small (p := 9973) (by decide) (by decide +kernel)
lemma p10039 : Nat.Prime 10039 := small (p := 10039) (by decide) (by decide +kernel)
lemma p10069 : Nat.Prime 10069 := small (p := 10069) (by decide) (by decide +kernel)
lemma p10099 : Nat.Prime 10099 := small (p := 10099) (by decide) (by decide +kernel)
lemma p10243 : Nat.Prime 10243 := small (p := 10243) (by decide) (by decide +kernel)
lemma p10273 : Nat.Prime 10273 := small (p := 10273) (by decide) (by decide +kernel)
lemma p10333 : Nat.Prime 10333 := small (p := 10333) (by decide) (by decide +kernel)
lemma p10429 : Nat.Prime 10429 := small (p := 10429) (by decide) (by decide +kernel)
lemma p10459 : Nat.Prime 10459 := small (p := 10459) (by decide) (by decide +kernel)
lemma p10651 : Nat.Prime 10651 := small (p := 10651) (by decide) (by decide +kernel)
lemma p10663 : Nat.Prime 10663 := small (p := 10663) (by decide) (by decide +kernel)
lemma p10753 : Nat.Prime 10753 := small (p := 10753) (by decide) (by decide +kernel)

-- Lucas tests in increasing order. Each list multiplies to one less than the tested number.
lemma p20117 : Nat.Prime 20117 :=
  proves 20117 2 15 [2, 2, 47, 107]
    (push p2 (push p2 (push p47 (push (small (p := 107) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p20963 : Nat.Prime 20963 :=
  proves 20963 2 15 [2, 47, 223]
    (push p2 (push p47 (push (small (p := 223) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p20981 : Nat.Prime 20981 :=
  proves 20981 2 15 [2, 2, 5, 1049]
    (push p2 (push p2 (push p5 (push (small (p := 1049) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p21163 : Nat.Prime 21163 :=
  proves 21163 2 15 [2, 3, 3527]
    (push p2 (push p3 (push (small (p := 3527) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p21313 : Nat.Prime 21313 :=
  proves 21313 5 15 [2, 2, 2, 2, 2, 2, 3, 3, 37]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p2 (push p3 (push p3 (push p37 empty))))))))) (by decide +kernel)

lemma p21433 : Nat.Prime 21433 :=
  proves 21433 5 15 [2, 2, 2, 3, 19, 47]
    (push p2 (push p2 (push p2 (push p3 (push p19 (push p47 empty)))))) (by decide +kernel)

lemma p21499 : Nat.Prime 21499 :=
  proves 21499 3 15 [2, 3, 3583]
    (push p2 (push p3 (push (small (p := 3583) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p21517 : Nat.Prime 21517 :=
  proves 21517 5 15 [2, 2, 3, 11, 163]
    (push p2 (push p2 (push p3 (push p11 (push p163 empty))))) (by decide +kernel)

lemma p21649 : Nat.Prime 21649 :=
  proves 21649 14 15 [2, 2, 2, 2, 3, 11, 41]
    (push p2 (push p2 (push p2 (push p2 (push p3 (push p11 (push p41 empty))))))) (by decide +kernel)

lemma p21673 : Nat.Prime 21673 :=
  proves 21673 10 15 [2, 2, 2, 3, 3, 7, 43]
    (push p2 (push p2 (push p2 (push p3 (push p3 (push p7 (push p43 empty))))))) (by decide +kernel)

lemma p21841 : Nat.Prime 21841 :=
  proves 21841 11 15 [2, 2, 2, 2, 3, 5, 7, 13]
    (push p2 (push p2 (push p2 (push p2 (push p3 (push p5 (push p7 (push p13 empty)))))))) (by decide +kernel)

lemma p22003 : Nat.Prime 22003 :=
  proves 22003 2 15 [2, 3, 19, 193]
    (push p2 (push p3 (push p19 (push (small (p := 193) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p22027 : Nat.Prime 22027 :=
  proves 22027 3 15 [2, 3, 3671]
    (push p2 (push p3 (push (small (p := 3671) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p22111 : Nat.Prime 22111 :=
  proves 22111 6 15 [2, 3, 5, 11, 67]
    (push p2 (push p3 (push p5 (push p11 (push p67 empty))))) (by decide +kernel)

lemma p22153 : Nat.Prime 22153 :=
  proves 22153 5 15 [2, 2, 2, 3, 13, 71]
    (push p2 (push p2 (push p2 (push p3 (push p13 (push p71 empty)))))) (by decide +kernel)

lemma p22273 : Nat.Prime 22273 :=
  proves 22273 5 15 [2, 2, 2, 2, 2, 2, 2, 2, 3, 29]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p2 (push p2 (push p2 (push p3 (push p29 empty)))))))))) (by decide +kernel)

lemma p22291 : Nat.Prime 22291 :=
  proves 22291 3 15 [2, 3, 5, 743]
    (push p2 (push p3 (push p5 (push (small (p := 743) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p22349 : Nat.Prime 22349 :=
  proves 22349 2 15 [2, 2, 37, 151]
    (push p2 (push p2 (push p37 (push p151 empty)))) (by decide +kernel)

lemma p22381 : Nat.Prime 22381 :=
  proves 22381 10 15 [2, 2, 3, 5, 373]
    (push p2 (push p2 (push p3 (push p5 (push (small (p := 373) (by decide) (by decide +kernel)) empty))))) (by decide +kernel)

lemma p22391 : Nat.Prime 22391 :=
  proves 22391 13 15 [2, 5, 2239]
    (push p2 (push p5 (push (small (p := 2239) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p22433 : Nat.Prime 22433 :=
  proves 22433 3 15 [2, 2, 2, 2, 2, 701]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push (small (p := 701) (by decide) (by decide +kernel)) empty)))))) (by decide +kernel)

lemma p22531 : Nat.Prime 22531 :=
  proves 22531 2 15 [2, 3, 5, 751]
    (push p2 (push p3 (push p5 (push (small (p := 751) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p22639 : Nat.Prime 22639 :=
  proves 22639 6 15 [2, 3, 7, 7, 7, 11]
    (push p2 (push p3 (push p7 (push p7 (push p7 (push p11 empty)))))) (by decide +kernel)

lemma p22741 : Nat.Prime 22741 :=
  proves 22741 7 15 [2, 2, 3, 5, 379]
    (push p2 (push p2 (push p3 (push p5 (push (small (p := 379) (by decide) (by decide +kernel)) empty))))) (by decide +kernel)

lemma p23011 : Nat.Prime 23011 :=
  proves 23011 7 15 [2, 3, 5, 13, 59]
    (push p2 (push p3 (push p5 (push p13 (push p59 empty))))) (by decide +kernel)

lemma p23021 : Nat.Prime 23021 :=
  proves 23021 2 15 [2, 2, 5, 1151]
    (push p2 (push p2 (push p5 (push (small (p := 1151) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p23173 : Nat.Prime 23173 :=
  proves 23173 5 15 [2, 2, 3, 1931]
    (push p2 (push p2 (push p3 (push (small (p := 1931) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p23227 : Nat.Prime 23227 :=
  proves 23227 3 15 [2, 3, 7, 7, 79]
    (push p2 (push p3 (push p7 (push p7 (push p79 empty))))) (by decide +kernel)

lemma p23251 : Nat.Prime 23251 :=
  proves 23251 2 15 [2, 3, 5, 5, 5, 31]
    (push p2 (push p3 (push p5 (push p5 (push p5 (push p31 empty)))))) (by decide +kernel)

lemma p23333 : Nat.Prime 23333 :=
  proves 23333 2 15 [2, 2, 19, 307]
    (push p2 (push p2 (push p19 (push (small (p := 307) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p23459 : Nat.Prime 23459 :=
  proves 23459 2 15 [2, 37, 317]
    (push p2 (push p37 (push p317 empty))) (by decide +kernel)

lemma p28403 : Nat.Prime 28403 :=
  proves 28403 5 15 [2, 11, 1291]
    (push p2 (push p11 (push (small (p := 1291) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p30529 : Nat.Prime 30529 :=
  proves 30529 13 15 [2, 2, 2, 2, 2, 2, 3, 3, 53]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p2 (push p3 (push p3 (push p53 empty))))))))) (by decide +kernel)

lemma p39659 : Nat.Prime 39659 :=
  proves 39659 2 16 [2, 79, 251]
    (push p2 (push p79 (push (small (p := 251) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p39727 : Nat.Prime 39727 :=
  proves 39727 3 16 [2, 3, 3, 2207]
    (push p2 (push p3 (push p3 (push (small (p := 2207) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p46183 : Nat.Prime 46183 :=
  proves 46183 3 16 [2, 3, 43, 179]
    (push p2 (push p3 (push p43 (push (small (p := 179) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p57271 : Nat.Prime 57271 :=
  proves 57271 3 16 [2, 3, 5, 23, 83]
    (push p2 (push p3 (push p5 (push p23 (push p83 empty))))) (by decide +kernel)

lemma p57793 : Nat.Prime 57793 :=
  proves 57793 5 16 [2, 2, 2, 2, 2, 2, 3, 7, 43]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p2 (push p3 (push p7 (push p43 empty))))))))) (by decide +kernel)

lemma p58963 : Nat.Prime 58963 :=
  proves 58963 3 16 [2, 3, 31, 317]
    (push p2 (push p3 (push p31 (push p317 empty)))) (by decide +kernel)

lemma p59011 : Nat.Prime 59011 :=
  proves 59011 2 16 [2, 3, 5, 7, 281]
    (push p2 (push p3 (push p5 (push p7 (push (small (p := 281) (by decide) (by decide +kernel)) empty))))) (by decide +kernel)

lemma p59233 : Nat.Prime 59233 :=
  proves 59233 5 16 [2, 2, 2, 2, 2, 3, 617]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p3 (push (small (p := 617) (by decide) (by decide +kernel)) empty))))))) (by decide +kernel)

lemma p59471 : Nat.Prime 59471 :=
  proves 59471 11 16 [2, 5, 19, 313]
    (push p2 (push p5 (push p19 (push p313 empty)))) (by decide +kernel)

lemma p63277 : Nat.Prime 63277 :=
  proves 63277 2 16 [2, 2, 3, 5273]
    (push p2 (push p2 (push p3 (push (small (p := 5273) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p66877 : Nat.Prime 66877 :=
  proves 66877 5 17 [2, 2, 3, 5573]
    (push p2 (push p2 (push p3 (push (small (p := 5573) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p87917 : Nat.Prime 87917 :=
  proves 87917 2 17 [2, 2, 31, 709]
    (push p2 (push p2 (push p31 (push p709 empty)))) (by decide +kernel)

lemma p90401 : Nat.Prime 90401 :=
  proves 90401 6 17 [2, 2, 2, 2, 2, 5, 5, 113]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p5 (push p5 (push (small (p := 113) (by decide) (by decide +kernel)) empty)))))))) (by decide +kernel)

lemma p105971 : Nat.Prime 105971 :=
  proves 105971 2 17 [2, 5, 10597]
    (push p2 (push p5 (push (small (p := 10597) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p121309 : Nat.Prime 121309 :=
  proves 121309 6 17 [2, 2, 3, 11, 919]
    (push p2 (push p2 (push p3 (push p11 (push (small (p := 919) (by decide) (by decide +kernel)) empty))))) (by decide +kernel)

lemma p122117 : Nat.Prime 122117 :=
  proves 122117 2 17 [2, 2, 30529]
    (push p2 (push p2 (push p30529 empty))) (by decide +kernel)

lemma p125887 : Nat.Prime 125887 :=
  proves 125887 3 17 [2, 3, 20981]
    (push p2 (push p3 (push p20981 empty))) (by decide +kernel)

lemma p129719 : Nat.Prime 129719 :=
  proves 129719 7 17 [2, 79, 821]
    (push p2 (push p79 (push (small (p := 821) (by decide) (by decide +kernel)) empty))) (by decide +kernel)

lemma p178351 : Nat.Prime 178351 :=
  proves 178351 6 18 [2, 3, 5, 5, 29, 41]
    (push p2 (push p3 (push p5 (push p5 (push p29 (push p41 empty)))))) (by decide +kernel)

lemma p184733 : Nat.Prime 184733 :=
  proves 184733 2 18 [2, 2, 46183]
    (push p2 (push p2 (push p46183 empty))) (by decide +kernel)

lemma p259411 : Nat.Prime 259411 :=
  proves 259411 2 18 [2, 3, 5, 8647]
    (push p2 (push p3 (push p5 (push p8647 empty)))) (by decide +kernel)

lemma p314063 : Nat.Prime 314063 :=
  proves 314063 5 19 [2, 7, 22433]
    (push p2 (push p7 (push p22433 empty))) (by decide +kernel)

lemma p343627 : Nat.Prime 343627 :=
  proves 343627 2 19 [2, 3, 57271]
    (push p2 (push p3 (push p57271 empty))) (by decide +kernel)

lemma p402341 : Nat.Prime 402341 :=
  proves 402341 2 19 [2, 2, 5, 20117]
    (push p2 (push p2 (push p5 (push p20117 empty)))) (by decide +kernel)

lemma p503549 : Nat.Prime 503549 :=
  proves 503549 2 19 [2, 2, 125887]
    (push p2 (push p2 (push p125887 empty))) (by decide +kernel)

lemma p628127 : Nat.Prime 628127 :=
  proves 628127 5 20 [2, 314063]
    (push p2 (push p314063 empty)) (by decide +kernel)

lemma p713653 : Nat.Prime 713653 :=
  proves 713653 2 20 [2, 2, 3, 59471]
    (push p2 (push p2 (push p3 (push p59471 empty)))) (by decide +kernel)

lemma p713863 : Nat.Prime 713863 :=
  proves 713863 5 20 [2, 3, 3, 39659]
    (push p2 (push p3 (push p3 (push p39659 empty)))) (by decide +kernel)

lemma p715441 : Nat.Prime 715441 :=
  proves 715441 7 20 [2, 2, 2, 2, 3, 5, 11, 271]
    (push p2 (push p2 (push p2 (push p2 (push p3 (push p5 (push p11 (push (small (p := 271) (by decide) (by decide +kernel)) empty)))))))) (by decide +kernel)

lemma p715753 : Nat.Prime 715753 :=
  proves 715753 7 20 [2, 2, 2, 3, 3, 9941]
    (push p2 (push p2 (push p2 (push p3 (push p3 (push p9941 empty)))))) (by decide +kernel)

lemma p715801 : Nat.Prime 715801 :=
  proves 715801 13 20 [2, 2, 2, 3, 5, 5, 1193]
    (push p2 (push p2 (push p2 (push p3 (push p5 (push p5 (push (small (p := 1193) (by decide) (by decide +kernel)) empty))))))) (by decide +kernel)

lemma p715963 : Nat.Prime 715963 :=
  proves 715963 2 20 [2, 3, 13, 67, 137]
    (push p2 (push p3 (push p13 (push p67 (push (small (p := 137) (by decide) (by decide +kernel)) empty))))) (by decide +kernel)

lemma p988109 : Nat.Prime 988109 :=
  proves 988109 3 20 [2, 2, 11, 17, 1321]
    (push p2 (push p2 (push p11 (push p17 (push (small (p := 1321) (by decide) (by decide +kernel)) empty))))) (by decide +kernel)

lemma p2423917 : Nat.Prime 2423917 :=
  proves 2423917 2 22 [2, 2, 3, 3, 11, 6121]
    (push p2 (push p2 (push p3 (push p3 (push p11 (push (small (p := 6121) (by decide) (by decide +kernel)) empty)))))) (by decide +kernel)

lemma p2491381 : Nat.Prime 2491381 :=
  proves 2491381 10 22 [2, 2, 3, 3, 5, 13841]
    (push p2 (push p2 (push p3 (push p3 (push p5 (push (small (p := 13841) (by decide) (by decide +kernel)) empty)))))) (by decide +kernel)

lemma p2594381 : Nat.Prime 2594381 :=
  proves 2594381 2 22 [2, 2, 5, 129719]
    (push p2 (push p2 (push p5 (push p129719 empty)))) (by decide +kernel)

lemma p4847699 : Nat.Prime 4847699 :=
  proves 4847699 2 23 [2, 19, 29, 53, 83]
    (push p2 (push p19 (push p29 (push p53 (push p83 empty))))) (by decide +kernel)

lemma p5618441 : Nat.Prime 5618441 :=
  proves 5618441 3 23 [2, 2, 2, 5, 23, 31, 197]
    (push p2 (push p2 (push p2 (push p5 (push p23 (push p31 (push (small (p := 197) (by decide) (by decide +kernel)) empty))))))) (by decide +kernel)

lemma p6687533 : Nat.Prime 6687533 :=
  proves 6687533 2 23 [2, 2, 43, 59, 659]
    (push p2 (push p2 (push p43 (push p59 (push (small (p := 659) (by decide) (by decide +kernel)) empty))))) (by decide +kernel)

lemma p10803743 : Nat.Prime 10803743 :=
  proves 10803743 5 24 [2, 19, 401, 709]
    (push p2 (push p19 (push (small (p := 401) (by decide) (by decide +kernel)) (push p709 empty)))) (by decide +kernel)

lemma p12883601 : Nat.Prime 12883601 :=
  proves 12883601 12 24 [2, 2, 2, 2, 5, 5, 31, 1039]
    (push p2 (push p2 (push p2 (push p2 (push p5 (push p5 (push p31 (push (small (p := 1039) (by decide) (by decide +kernel)) empty)))))))) (by decide +kernel)

lemma p20063201 : Nat.Prime 20063201 :=
  proves 20063201 3 25 [2, 2, 2, 2, 2, 5, 5, 31, 809]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p5 (push p5 (push p31 (push (small (p := 809) (by decide) (by decide +kernel)) empty))))))))) (by decide +kernel)

lemma p40124723 : Nat.Prime 40124723 :=
  proves 40124723 2 26 [2, 11, 313, 5827]
    (push p2 (push p11 (push p313 (push (small (p := 5827) (by decide) (by decide +kernel)) empty)))) (by decide +kernel)

lemma p40125199 : Nat.Prime 40125199 :=
  proves 40125199 3 26 [2, 3, 6687533]
    (push p2 (push p3 (push p6687533 empty))) (by decide +kernel)

lemma p40125541 : Nat.Prime 40125541 :=
  proves 40125541 2 26 [2, 2, 3, 5, 7, 13, 7349]
    (push p2 (push p2 (push p3 (push p5 (push p7 (push p13 (push (small (p := 7349) (by decide) (by decide +kernel)) empty))))))) (by decide +kernel)

lemma p40126201 : Nat.Prime 40126201 :=
  proves 40126201 14 26 [2, 2, 2, 3, 5, 5, 66877]
    (push p2 (push p2 (push p2 (push p3 (push p5 (push p5 (push p66877 empty))))))) (by decide +kernel)

lemma p40126403 : Nat.Prime 40126403 :=
  proves 40126403 2 26 [2, 20063201]
    (push p2 (push p20063201 empty)) (by decide +kernel)

lemma p40126483 : Nat.Prime 40126483 :=
  proves 40126483 3 26 [2, 3, 3, 3, 11, 43, 1571]
    (push p2 (push p3 (push p3 (push p3 (push p11 (push p43 (push (small (p := 1571) (by decide) (by decide +kernel)) empty))))))) (by decide +kernel)

lemma p40126711 : Nat.Prime 40126711 :=
  proves 40126711 3 26 [2, 3, 5, 13, 31, 3319]
    (push p2 (push p3 (push p5 (push p13 (push p31 (push (small (p := 3319) (by decide) (by decide +kernel)) empty)))))) (by decide +kernel)

lemma p72307351 : Nat.Prime 72307351 :=
  proves 72307351 7 27 [2, 3, 3, 3, 5, 5, 19, 2819]
    (push p2 (push p3 (push p3 (push p3 (push p5 (push p5 (push p19 (push (small (p := 2819) (by decide) (by decide +kernel)) empty)))))))) (by decide +kernel)

lemma p75719663 : Nat.Prime 75719663 :=
  proves 75719663 5 27 [2, 953, 39727]
    (push p2 (push (small (p := 953) (by decide) (by decide +kernel)) (push p39727 empty))) (by decide +kernel)

lemma p155126369 : Nat.Prime 155126369 :=
  proves 155126369 3 28 [2, 2, 2, 2, 2, 4847699]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p4847699 empty)))))) (by decide +kernel)

lemma p155126831 : Nat.Prime 155126831 :=
  proves 155126831 13 28 [2, 5, 19, 151, 5407]
    (push p2 (push p5 (push p19 (push p151 (push (small (p := 5407) (by decide) (by decide +kernel)) empty))))) (by decide +kernel)

lemma p155127493 : Nat.Prime 155127493 :=
  proves 155127493 2 28 [2, 2, 3, 3, 13, 109, 3041]
    (push p2 (push p2 (push p3 (push p3 (push p13 (push (small (p := 109) (by decide) (by decide +kernel)) (push (small (p := 3041) (by decide) (by decide +kernel)) empty))))))) (by decide +kernel)

lemma p155127779 : Nat.Prime 155127779 :=
  proves 155127779 2 28 [2, 13, 23, 259411]
    (push p2 (push p13 (push p23 (push p259411 empty)))) (by decide +kernel)

lemma p155128117 : Nat.Prime 155128117 :=
  proves 155128117 5 28 [2, 2, 3, 11, 13, 90401]
    (push p2 (push p2 (push p3 (push p11 (push p13 (push p90401 empty)))))) (by decide +kernel)

lemma p365950649 : Nat.Prime 365950649 :=
  proves 365950649 3 29 [2, 2, 2, 7, 47, 163, 853]
    (push p2 (push p2 (push p2 (push p7 (push p47 (push p163 (push (small (p := 853) (by decide) (by decide +kernel)) empty))))))) (by decide +kernel)

lemma p620930353 : Nat.Prime 620930353 :=
  proves 620930353 10 30 [2, 2, 2, 2, 3, 7, 7, 227, 1163]
    (push p2 (push p2 (push p2 (push p2 (push p3 (push p7 (push p7 (push (small (p := 227) (by decide) (by decide +kernel)) (push (small (p := 1163) (by decide) (by decide +kernel)) empty))))))))) (by decide +kernel)

lemma p797000131 : Nat.Prime 797000131 :=
  proves 797000131 7 30 [2, 3, 3, 5, 73, 121309]
    (push p2 (push p3 (push p3 (push p5 (push p73 (push p121309 empty)))))) (by decide +kernel)

lemma p2043238933 : Nat.Prime 2043238933 :=
  proves 2043238933 6 31 [2, 2, 3, 3, 3, 3, 7, 601, 1499]
    (push p2 (push p2 (push p3 (push p3 (push p3 (push p3 (push p7 (push (small (p := 601) (by decide) (by decide +kernel)) (push (small (p := 1499) (by decide) (by decide +kernel)) empty))))))))) (by decide +kernel)

lemma p6407831933 : Nat.Prime 6407831933 :=
  proves 6407831933 2 33 [2, 2, 643, 2491381]
    (push p2 (push p2 (push (small (p := 643) (by decide) (by decide +kernel)) (push p2491381 empty)))) (by decide +kernel)

lemma p9075144121 : Nat.Prime 9075144121 :=
  proves 9075144121 31 34 [2, 2, 2, 3, 5, 7, 10803743]
    (push p2 (push p2 (push p2 (push p3 (push p5 (push p7 (push p10803743 empty))))))) (by decide +kernel)

lemma p9075144313 : Nat.Prime 9075144313 :=
  proves 9075144313 10 34 [2, 2, 2, 3, 3, 3, 13, 139, 23251]
    (push p2 (push p2 (push p2 (push p3 (push p3 (push p3 (push p13 (push (small (p := 139) (by decide) (by decide +kernel)) (push p23251 empty))))))))) (by decide +kernel)

lemma p9075144409 : Nat.Prime 9075144409 :=
  proves 9075144409 31 34 [2, 2, 2, 3, 11, 17, 23, 87917]
    (push p2 (push p2 (push p2 (push p3 (push p11 (push p17 (push p23 (push p87917 empty)))))))) (by decide +kernel)

lemma p9075144499 : Nat.Prime 9075144499 :=
  proves 9075144499 2 34 [2, 3, 7, 2039, 105971]
    (push p2 (push p3 (push p7 (push (small (p := 2039) (by decide) (by decide +kernel)) (push p105971 empty))))) (by decide +kernel)

lemma p9075144739 : Nat.Prime 9075144739 :=
  proves 9075144739 2 34 [2, 3, 11, 53, 2594381]
    (push p2 (push p3 (push p11 (push p53 (push p2594381 empty))))) (by decide +kernel)

lemma p9075145249 : Nat.Prime 9075145249 :=
  proves 9075145249 19 34 [2, 2, 2, 2, 2, 3, 3, 13, 2423917]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p3 (push p3 (push p13 (push p2423917 empty))))))))) (by decide +kernel)

lemma p45461107543 : Nat.Prime 45461107543 :=
  proves 45461107543 3 36 [2, 3, 29, 4129, 63277]
    (push p2 (push p3 (push p29 (push (small (p := 4129) (by decide) (by decide +kernel)) (push p63277 empty))))) (by decide +kernel)

lemma p50823646529 : Nat.Prime 50823646529 :=
  proves 50823646529 3 36 [2, 2, 2, 2, 2, 2, 73, 383, 28403]
    (push p2 (push p2 (push p2 (push p2 (push p2 (push p2 (push p73 (push (small (p := 383) (by decide) (by decide +kernel)) (push p28403 empty))))))))) (by decide +kernel)

lemma p83436747973 : Nat.Prime 83436747973 :=
  proves 83436747973 6 37 [2, 2, 3, 19, 365950649]
    (push p2 (push p2 (push p3 (push p19 (push p365950649 empty))))) (by decide +kernel)

lemma p137846536813 : Nat.Prime 137846536813 :=
  proves 137846536813 5 38 [2, 2, 3, 3, 37, 61, 419, 4049]
    (push p2 (push p2 (push p3 (push p3 (push p37 (push p61 (push (small (p := 419) (by decide) (by decide +kernel)) (push (small (p := 4049) (by decide) (by decide +kernel)) empty)))))))) (by decide +kernel)

lemma p137846538367 : Nat.Prime 137846538367 :=
  proves 137846538367 3 38 [2, 3, 37, 620930353]
    (push p2 (push p3 (push p37 (push p620930353 empty)))) (by decide +kernel)

lemma p137846538751 : Nat.Prime 137846538751 :=
  proves 137846538751 6 38 [2, 3, 5, 5, 5, 5, 73, 503549]
    (push p2 (push p3 (push p5 (push p5 (push p5 (push p5 (push p73 (push p503549 empty)))))))) (by decide +kernel)

lemma p538257882373 : Nat.Prime 538257882373 :=
  proves 538257882373 2 39 [2, 2, 3, 7, 6407831933]
    (push p2 (push p2 (push p3 (push p7 (push p6407831933 empty))))) (by decide +kernel)

lemma p538257884683 : Nat.Prime 538257884683 :=
  proves 538257884683 2 39 [2, 3, 7, 2281, 5618441]
    (push p2 (push p3 (push p7 (push (small (p := 2281) (by decide) (by decide +kernel)) (push p5618441 empty))))) (by decide +kernel)

lemma p1091600218603 : Nat.Prime 1091600218603 :=
  proves 1091600218603 2 40 [2, 3, 3, 3, 47, 1069, 402341]
    (push p2 (push p3 (push p3 (push p3 (push p47 (push (small (p := 1069) (by decide) (by decide +kernel)) (push p402341 empty))))))) (by decide +kernel)

lemma p6351600845801 : Nat.Prime 6351600845801 :=
  proves 6351600845801 3 43 [2, 2, 2, 5, 5, 7, 41, 599, 184733]
    (push p2 (push p2 (push p2 (push p5 (push p5 (push p7 (push p41 (push (small (p := 599) (by decide) (by decide +kernel)) (push p184733 empty))))))))) (by decide +kernel)

lemma p8233430737699 : Nat.Prime 8233430737699 :=
  proves 8233430737699 2 43 [2, 3, 3, 3, 3, 50823646529]
    (push p2 (push p3 (push p3 (push p3 (push p3 (push p50823646529 empty)))))) (by decide +kernel)

lemma p50921608402037 : Nat.Prime 50921608402037 :=
  proves 50921608402037 2 46 [2, 2, 988109, 12883601]
    (push p2 (push p2 (push p988109 (push p12883601 empty)))) (by decide +kernel)

lemma p578216663452891 : Nat.Prime 578216663452891 :=
  proves 578216663452891 3 50 [2, 3, 3, 5, 7, 11, 83436747973]
    (push p2 (push p3 (push p3 (push p5 (push p7 (push p11 (push p83436747973 empty))))))) (by decide +kernel)

lemma p1292922332084561 : Nat.Prime 1292922332084561 :=
  proves 1292922332084561 3 51 [2, 2, 2, 2, 5, 61, 3499, 75719663]
    (push p2 (push p2 (push p2 (push p2 (push p5 (push p61 (push (small (p := 3499) (by decide) (by decide +kernel)) (push p75719663 empty)))))))) (by decide +kernel)

lemma p30067266499550333 : Nat.Prime 30067266499550333 :=
  proves 30067266499550333 2 55 [2, 2, 13, 578216663452891]
    (push p2 (push p2 (push p13 (push p578216663452891 empty)))) (by decide +kernel)

lemma p30067266499550503 : Nat.Prime 30067266499550503 :=
  proves 30067266499550503 5 55 [2, 3, 19, 163, 1759, 2677, 343627]
    (push p2 (push p3 (push p19 (push p163 (push (small (p := 1759) (by decide) (by decide +kernel)) (push (small (p := 2677) (by decide) (by decide +kernel)) (push p343627 empty))))))) (by decide +kernel)

lemma p111127608398134297 : Nat.Prime 111127608398134297 :=
  proves 111127608398134297 13 57 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 6351600845801]
    (push p2 (push p2 (push p2 (push p3 (push p3 (push p3 (push p3 (push p3 (push p3 (push p3 (push p6351600845801 empty))))))))))) (by decide +kernel)

lemma p3274444013609451911 : Nat.Prime 3274444013609451911 :=
  proves 3274444013609451911 7 62 [2, 5, 71, 229, 443, 45461107543]
    (push p2 (push p5 (push p71 (push (small (p := 229) (by decide) (by decide +kernel)) (push (small (p := 443) (by decide) (by decide +kernel)) (push p45461107543 empty)))))) (by decide +kernel)

lemma p26055387156244803569 : Nat.Prime 26055387156244803569 :=
  proves 26055387156244803569 3 65 [2, 2, 2, 2, 797000131, 2043238933]
    (push p2 (push p2 (push p2 (push p2 (push p797000131 (push p2043238933 empty)))))) (by decide +kernel)

set_option maxRecDepth 3000 in
lemma p525156622484293764201848909003 : Nat.Prime 525156622484293764201848909003 :=
  proves 525156622484293764201848909003 2 99 [2, 23, 122117, 72307351, 1292922332084561]
    (push p2 (push p23 (push p122117 (push p72307351 (push p1292922332084561 empty))))) (by decide +kernel)

set_option maxRecDepth 3000 in
lemma p121549535463472441217076830545183 : Nat.Prime 121549535463472441217076830545183 :=
  proves 121549535463472441217076830545183 3 107 [2, 3, 167, 1091600218603, 111127608398134297]
    (push p2 (push p3 (push (small (p := 167) (by decide) (by decide +kernel)) (push p1091600218603 (push p111127608398134297 empty))))) (by decide +kernel)

set_option maxRecDepth 3000 in
lemma p6034934435761406706427864636568335951 : Nat.Prime 6034934435761406706427864636568335951 :=
  proves 6034934435761406706427864636568335951 3 123 [2, 3, 5, 5, 331, 121549535463472441217076830545183]
    (push p2 (push p3 (push p5 (push p5 (push (small (p := 331) (by decide) (by decide +kernel)) (push p121549535463472441217076830545183 empty)))))) (by decide +kernel)

set_option maxRecDepth 3000 in
lemma p178429427136408174801996700745926416943 : Nat.Prime 178429427136408174801996700745926416943 :=
  proves 178429427136408174801996700745926416943 6 128 [2, 3, 178351, 50921608402037, 3274444013609451911]
    (push p2 (push p3 (push p178351 (push p50921608402037 (push p3274444013609451911 empty))))) (by decide +kernel)

set_option maxRecDepth 3000 in
lemma p5825874245311064218315521996517139009907520981 : Nat.Prime 5825874245311064218315521996517139009907520981 :=
  proves 5825874245311064218315521996517139009907520981 2 153 [2, 2, 3, 5, 11, 61, 811, 178429427136408174801996700745926416943]
    (push p2 (push p2 (push p3 (push p5 (push p11 (push p61 (push (small (p := 811) (by decide) (by decide +kernel)) (push p178429427136408174801996700745926416943 empty)))))))) (by decide +kernel)

set_option maxRecDepth 3000 in
lemma p360979990827377575399695442513786925991822149645733357139 : Nat.Prime 360979990827377575399695442513786925991822149645733357139 :=
  proves 360979990827377575399695442513786925991822149645733357139 3 188 [2, 3, 7, 628127, 26055387156244803569, 525156622484293764201848909003]
    (push p2 (push p3 (push p7 (push p628127 (push p26055387156244803569 (push p525156622484293764201848909003 empty)))))) (by decide +kernel)

-- Witness indices and the corresponding central coefficients.
lemma b2 : Center 2 2 :=
  center 2 3 2 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b3 : Center 3 6 :=
  center 3 5 6 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b4 : Center 4 20 :=
  center 4 7 20 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b5 : Center 5 252 :=
  center 5 11 252 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b6 : Center 6 924 :=
  center 6 13 924 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b7 : Center 7 12870 :=
  center 7 17 12870 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b8 : Center 8 48620 :=
  center 8 19 48620 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b9 : Center 9 705432 :=
  center 9 23 705432 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b10 : Center 10 40116600 :=
  center 10 29 40116600 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b11 : Center 11 155117520 :=
  center 11 31 155117520 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b12 : Center 12 9075135300 :=
  center 12 37 9075135300 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b13 : Center 13 137846528820 :=
  center 13 41 137846528820 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b14 : Center 14 538257874440 :=
  center 14 43 538257874440 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b15 : Center 15 8233430727600 :=
  center 15 47 8233430727600 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b17 : Center 17 30067266499541040 :=
  center 17 59 30067266499541040 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b31 : Center 31 6034934435761406706427864636568328000 :=
  center 31 127 6034934435761406706427864636568328000 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b37 : Center 37 5825874245311064218315521996517139009907512400 :=
  center 37 157 5825874245311064218315521996517139009907512400 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

lemma b44 : Center 44 360979990827377575399695442513786925991822149645733347100 :=
  center 44 193 360979990827377575399695442513786925991822149645733347100 (by decide) (by decide)
    (index (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

-- Count the first thousand primes, in separate blocks.
lemma start0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
set_option maxRecDepth 2500 in
lemma start330 : Nat.count Nat.Prime 330 = 66 :=
  more 330 66 start0 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start660 : Nat.count Nat.Prime 660 = 120 :=
  more 330 54 start330 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start990 : Nat.count Nat.Prime 990 = 166 :=
  more 330 46 start660 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start1320 : Nat.count Nat.Prime 1320 = 215 :=
  more 330 49 start990 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start1650 : Nat.count Nat.Prime 1650 = 259 :=
  more 330 44 start1320 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start1980 : Nat.count Nat.Prime 1980 = 299 :=
  more 330 40 start1650 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start2310 : Nat.count Nat.Prime 2310 = 343 :=
  more 330 44 start1980 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start2640 : Nat.count Nat.Prime 2640 = 382 :=
  more 330 39 start2310 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start2970 : Nat.count Nat.Prime 2970 = 428 :=
  more 330 46 start2640 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start3300 : Nat.count Nat.Prime 3300 = 463 :=
  more 330 35 start2970 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start3630 : Nat.count Nat.Prime 3630 = 507 :=
  more 330 44 start3300 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start3960 : Nat.count Nat.Prime 3960 = 548 :=
  more 330 41 start3630 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start4290 : Nat.count Nat.Prime 4290 = 589 :=
  more 330 41 start3960 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start4620 : Nat.count Nat.Prime 4620 = 623 :=
  more 330 34 start4290 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start4950 : Nat.count Nat.Prime 4950 = 661 :=
  more 330 38 start4620 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start5280 : Nat.count Nat.Prime 5280 = 700 :=
  more 330 39 start4950 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start5610 : Nat.count Nat.Prime 5610 = 738 :=
  more 330 38 start5280 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start5940 : Nat.count Nat.Prime 5940 = 780 :=
  more 330 42 start5610 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start6270 : Nat.count Nat.Prime 6270 = 815 :=
  more 330 35 start5940 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start6600 : Nat.count Nat.Prime 6600 = 853 :=
  more 330 38 start6270 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start6930 : Nat.count Nat.Prime 6930 = 890 :=
  more 330 37 start6600 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start7260 : Nat.count Nat.Prime 7260 = 928 :=
  more 330 38 start6930 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start7590 : Nat.count Nat.Prime 7590 = 964 :=
  more 330 36 start7260 (by decide) (by decide +kernel)
set_option maxRecDepth 2500 in
lemma start7920 : Nat.count Nat.Prime 7920 = 1000 :=
  more 330 36 start7590 (by decide) (by decide +kernel)

lemma block7920 : Through 7920 1000 := ⟨start7920, by intro n h g; omega⟩

-- The complete prime lists between consecutive endpoints are checked in the kernel.
lemma block8020 : Through 8020 1010 :=
  extend 100 [8017, 8011, 8009, 7993, 7963, 7951, 7949, 7937, 7933, 7927]
    block7920 (by decide) (by decide +kernel)
    (allCons (cover 8017 b5 p8269)
    (allCons (cover 8011 b3 (small (p := 8017) (by decide) (by decide +kernel)))
    (allCons (cover 8009 b2 (small (p := 8011) (by decide) (by decide +kernel)))
    (allCons (cover 7993 b13 p137846536813)
    (allCons (cover 7963 b6 p8887)
    (allCons (cover 7951 b31 p6034934435761406706427864636568335951)
    (allCons (cover 7949 b2 (small (p := 7951) (by decide) (by decide +kernel)))
    (allCons (cover 7937 b6 (small (p := 8861) (by decide) (by decide +kernel)))
    (allCons (cover 7933 b14 p538257882373)
    (allCons (cover 7927 b3 (small (p := 7933) (by decide) (by decide +kernel)))
    (allNil)))))))))))

lemma block8120 : Through 8120 1021 :=
  extend 100 [8117, 8111, 8101, 8093, 8089, 8087, 8081, 8069, 8059, 8053, 8039]
    block8020 (by decide) (by decide +kernel)
    (allCons (cover 8117 b3 (small (p := 8123) (by decide) (by decide +kernel)))
    (allCons (cover 8111 b3 (small (p := 8117) (by decide) (by decide +kernel)))
    (allCons (cover 8101 b5 (small (p := 8353) (by decide) (by decide +kernel)))
    (allCons (cover 8093 b7 p20963)
    (allCons (cover 8089 b6 p9013)
    (allCons (cover 8087 b2 p8089)
    (allCons (cover 8081 b3 (small (p := 8087) (by decide) (by decide +kernel)))
    (allCons (cover 8069 b4 p8089)
    (allCons (cover 8059 b5 (small (p := 8311) (by decide) (by decide +kernel)))
    (allCons (cover 8053 b3 p8059)
    (allCons (cover 8039 b4 p8059)
    (allNil))))))))))))

lemma block8220 : Through 8220 1030 :=
  extend 100 [8219, 8209, 8191, 8179, 8171, 8167, 8161, 8147, 8123]
    block8120 (by decide) (by decide +kernel)
    (allCons (cover 8219 b2 (small (p := 8221) (by decide) (by decide +kernel)))
    (allCons (cover 8209 b5 (small (p := 8461) (by decide) (by decide +kernel)))
    (allCons (cover 8191 b5 (small (p := 8443) (by decide) (by decide +kernel)))
    (allCons (cover 8179 b5 p8431)
    (allCons (cover 8171 b4 (small (p := 8191) (by decide) (by decide +kernel)))
    (allCons (cover 8167 b5 (small (p := 8419) (by decide) (by decide +kernel)))
    (allCons (cover 8161 b3 p8167)
    (allCons (cover 8147 b4 p8167)
    (allCons (cover 8123 b10 p40124723)
    (allNil))))))))))

lemma block8320 : Through 8320 1044 :=
  extend 100 [8317, 8311, 8297, 8293, 8291, 8287, 8273, 8269, 8263, 8243, 8237, 8233, 8231, 8221]
    block8220 (by decide) (by decide +kernel)
    (allCons (cover 8317 b6 p9241)
    (allCons (cover 8311 b3 p8317)
    (allCons (cover 8297 b4 p8317)
    (allCons (cover 8293 b7 p21163)
    (allCons (cover 8291 b2 p8293)
    (allCons (cover 8287 b3 p8293)
    (allCons (cover 8273 b4 p8293)
    (allCons (cover 8269 b5 p8521)
    (allCons (cover 8263 b3 p8269)
    (allCons (cover 8243 b4 (small (p := 8263) (by decide) (by decide +kernel)))
    (allCons (cover 8237 b3 (small (p := 8243) (by decide) (by decide +kernel)))
    (allCons (cover 8233 b6 p9157)
    (allCons (cover 8231 b2 (small (p := 8233) (by decide) (by decide +kernel)))
    (allCons (cover 8221 b9 p713653)
    (allNil)))))))))))))))

lemma block8420 : Through 8420 1052 :=
  extend 100 [8419, 8389, 8387, 8377, 8369, 8363, 8353, 8329]
    block8320 (by decide) (by decide +kernel)
    (allCons (cover 8419 b6 p9343)
    (allCons (cover 8389 b5 (small (p := 8641) (by decide) (by decide +kernel)))
    (allCons (cover 8387 b2 p8389)
    (allCons (cover 8377 b5 p8629)
    (allCons (cover 8369 b4 p8389)
    (allCons (cover 8363 b3 (small (p := 8369) (by decide) (by decide +kernel)))
    (allCons (cover 8353 b6 p9277)
    (allCons (cover 8329 b5 (small (p := 8581) (by decide) (by decide +kernel)))
    (allNil)))))))))

lemma block8520 : Through 8520 1061 :=
  extend 100 [8513, 8501, 8467, 8461, 8447, 8443, 8431, 8429, 8423]
    block8420 (by decide) (by decide +kernel)
    (allCons (cover 8513 b6 (small (p := 9437) (by decide) (by decide +kernel)))
    (allCons (cover 8501 b4 p8521)
    (allCons (cover 8467 b5 p8719)
    (allCons (cover 8461 b3 p8467)
    (allCons (cover 8447 b4 p8467)
    (allCons (cover 8443 b7 p21313)
    (allCons (cover 8431 b9 p713863)
    (allCons (cover 8429 b2 p8431)
    (allCons (cover 8423 b3 (small (p := 8429) (by decide) (by decide +kernel)))
    (allNil))))))))))

lemma block8620 : Through 8620 1072 :=
  extend 100 [8609, 8599, 8597, 8581, 8573, 8563, 8543, 8539, 8537, 8527, 8521]
    block8520 (by decide) (by decide +kernel)
    (allCons (cover 8609 b4 p8629)
    (allCons (cover 8599 b10 p40125199)
    (allCons (cover 8597 b2 (small (p := 8599) (by decide) (by decide +kernel)))
    (allCons (cover 8581 b37 p5825874245311064218315521996517139009907520981)
    (allCons (cover 8573 b6 p9497)
    (allCons (cover 8563 b7 p21433)
    (allCons (cover 8543 b4 (small (p := 8563) (by decide) (by decide +kernel)))
    (allCons (cover 8539 b6 p9463)
    (allCons (cover 8537 b2 (small (p := 8539) (by decide) (by decide +kernel)))
    (allCons (cover 8527 b5 (small (p := 8779) (by decide) (by decide +kernel)))
    (allCons (cover 8521 b3 (small (p := 8527) (by decide) (by decide +kernel)))
    (allNil))))))))))))

lemma block8720 : Through 8720 1087 :=
  extend 100 [8719, 8713, 8707, 8699, 8693, 8689, 8681, 8677, 8669, 8663, 8647, 8641, 8629, 8627, 8623]
    block8620 (by decide) (by decide +kernel)
    (allCons (cover 8719 b5 p8971)
    (allCons (cover 8713 b3 p8719)
    (allCons (cover 8707 b3 (small (p := 8713) (by decide) (by decide +kernel)))
    (allCons (cover 8699 b4 p8719)
    (allCons (cover 8693 b3 (small (p := 8699) (by decide) (by decide +kernel)))
    (allCons (cover 8689 b5 (small (p := 8941) (by decide) (by decide +kernel)))
    (allCons (cover 8681 b5 (small (p := 8933) (by decide) (by decide +kernel)))
    (allCons (cover 8677 b5 p8929)
    (allCons (cover 8669 b4 (small (p := 8689) (by decide) (by decide +kernel)))
    (allCons (cover 8663 b3 (small (p := 8669) (by decide) (by decide +kernel)))
    (allCons (cover 8647 b7 p21517)
    (allCons (cover 8641 b3 p8647)
    (allCons (cover 8629 b7 p21499)
    (allCons (cover 8627 b2 p8629)
    (allCons (cover 8623 b3 p8629)
    (allNil))))))))))))))))

lemma block8820 : Through 8820 1098 :=
  extend 100 [8819, 8807, 8803, 8783, 8779, 8761, 8753, 8747, 8741, 8737, 8731]
    block8720 (by decide) (by decide +kernel)
    (allCons (cover 8819 b2 (small (p := 8821) (by decide) (by decide +kernel)))
    (allCons (cover 8807 b5 (small (p := 9059) (by decide) (by decide +kernel)))
    (allCons (cover 8803 b7 p21673)
    (allCons (cover 8783 b4 (small (p := 8803) (by decide) (by decide +kernel)))
    (allCons (cover 8779 b7 p21649)
    (allCons (cover 8761 b5 p9013)
    (allCons (cover 8753 b6 (small (p := 9677) (by decide) (by decide +kernel)))
    (allCons (cover 8747 b3 (small (p := 8753) (by decide) (by decide +kernel)))
    (allCons (cover 8741 b3 (small (p := 8747) (by decide) (by decide +kernel)))
    (allCons (cover 8737 b6 (small (p := 9661) (by decide) (by decide +kernel)))
    (allCons (cover 8731 b3 (small (p := 8737) (by decide) (by decide +kernel)))
    (allNil))))))))))))

lemma block8920 : Through 8920 1108 :=
  extend 100 [8893, 8887, 8867, 8863, 8861, 8849, 8839, 8837, 8831, 8821]
    block8820 (by decide) (by decide +kernel)
    (allCons (cover 8893 b6 p9817)
    (allCons (cover 8887 b3 (small (p := 8893) (by decide) (by decide +kernel)))
    (allCons (cover 8867 b4 p8887)
    (allCons (cover 8863 b6 p9787)
    (allCons (cover 8861 b2 (small (p := 8863) (by decide) (by decide +kernel)))
    (allCons (cover 8849 b11 p155126369)
    (allCons (cover 8839 b5 (small (p := 9091) (by decide) (by decide +kernel)))
    (allCons (cover 8837 b2 (small (p := 8839) (by decide) (by decide +kernel)))
    (allCons (cover 8831 b3 (small (p := 8837) (by decide) (by decide +kernel)))
    (allCons (cover 8821 b12 p9075144121)
    (allNil)))))))))))

lemma block9020 : Through 9020 1121 :=
  extend 100 [9013, 9011, 9007, 9001, 8999, 8971, 8969, 8963, 8951, 8941, 8933, 8929, 8923]
    block8920 (by decide) (by decide +kernel)
    (allCons (cover 9013 b12 p9075144313)
    (allCons (cover 9011 b2 p9013)
    (allCons (cover 9007 b3 p9013)
    (allCons (cover 9001 b3 (small (p := 9007) (by decide) (by decide +kernel)))
    (allCons (cover 8999 b2 (small (p := 9001) (by decide) (by decide +kernel)))
    (allCons (cover 8971 b7 p21841)
    (allCons (cover 8969 b2 p8971)
    (allCons (cover 8963 b3 (small (p := 8969) (by decide) (by decide +kernel)))
    (allCons (cover 8951 b4 p8971)
    (allCons (cover 8941 b10 p40125541)
    (allCons (cover 8933 b6 p9857)
    (allCons (cover 8929 b5 p9181)
    (allCons (cover 8923 b3 p8929)
    (allNil))))))))))))))

lemma block9120 : Through 9120 1130 :=
  extend 100 [9109, 9103, 9091, 9067, 9059, 9049, 9043, 9041, 9029]
    block9020 (by decide) (by decide +kernel)
    (allCons (cover 9109 b12 p9075144409)
    (allCons (cover 9103 b3 (small (p := 9109) (by decide) (by decide +kernel)))
    (allCons (cover 9091 b5 p9343)
    (allCons (cover 9067 b5 (small (p := 9319) (by decide) (by decide +kernel)))
    (allCons (cover 9059 b5 (small (p := 9311) (by decide) (by decide +kernel)))
    (allCons (cover 9049 b6 p9973)
    (allCons (cover 9043 b3 p9049)
    (allCons (cover 9041 b2 (small (p := 9043) (by decide) (by decide +kernel)))
    (allCons (cover 9029 b4 p9049)
    (allNil))))))))))

lemma block9220 : Through 9220 1142 :=
  extend 100 [9209, 9203, 9199, 9187, 9181, 9173, 9161, 9157, 9151, 9137, 9133, 9127]
    block9120 (by decide) (by decide +kernel)
    (allCons (cover 9209 b5 (small (p := 9461) (by decide) (by decide +kernel)))
    (allCons (cover 9203 b3 (small (p := 9209) (by decide) (by decide +kernel)))
    (allCons (cover 9199 b12 p9075144499)
    (allCons (cover 9187 b5 p9439)
    (allCons (cover 9181 b3 (small (p := 9187) (by decide) (by decide +kernel)))
    (allCons (cover 9173 b8 p57793)
    (allCons (cover 9161 b4 p9181)
    (allCons (cover 9157 b7 p22027)
    (allCons (cover 9151 b3 p9157)
    (allCons (cover 9137 b4 p9157)
    (allCons (cover 9133 b7 p22003)
    (allCons (cover 9127 b3 (small (p := 9133) (by decide) (by decide +kernel)))
    (allNil)))))))))))))

lemma block9320 : Through 9320 1153 :=
  extend 100 [9319, 9311, 9293, 9283, 9281, 9277, 9257, 9241, 9239, 9227, 9221]
    block9220 (by decide) (by decide +kernel)
    (allCons (cover 9319 b6 p10243)
    (allCons (cover 9311 b11 p155126831)
    (allCons (cover 9293 b17 p30067266499550333)
    (allCons (cover 9283 b7 p22153)
    (allCons (cover 9281 b2 p9283)
    (allCons (cover 9277 b3 p9283)
    (allCons (cover 9257 b4 p9277)
    (allCons (cover 9241 b7 p22111)
    (allCons (cover 9239 b2 p9241)
    (allCons (cover 9227 b5 p9479)
    (allCons (cover 9221 b3 (small (p := 9227) (by decide) (by decide +kernel)))
    (allNil))))))))))))

lemma block9420 : Through 9420 1165 :=
  extend 100 [9419, 9413, 9403, 9397, 9391, 9377, 9371, 9349, 9343, 9341, 9337, 9323]
    block9320 (by decide) (by decide +kernel)
    (allCons (cover 9419 b2 (small (p := 9421) (by decide) (by decide +kernel)))
    (allCons (cover 9413 b3 (small (p := 9419) (by decide) (by decide +kernel)))
    (allCons (cover 9403 b7 p22273)
    (allCons (cover 9397 b3 (small (p := 9403) (by decide) (by decide +kernel)))
    (allCons (cover 9391 b3 p9397)
    (allCons (cover 9377 b4 p9397)
    (allCons (cover 9371 b3 (small (p := 9377) (by decide) (by decide +kernel)))
    (allCons (cover 9349 b5 (small (p := 9601) (by decide) (by decide +kernel)))
    (allCons (cover 9343 b3 (small (p := 9349) (by decide) (by decide +kernel)))
    (allCons (cover 9341 b2 p9343)
    (allCons (cover 9337 b3 p9343)
    (allCons (cover 9323 b4 p9343)
    (allNil)))))))))))))

lemma block9520 : Through 9520 1178 :=
  extend 100 [9511, 9497, 9491, 9479, 9473, 9467, 9463, 9461, 9439, 9437, 9433, 9431, 9421]
    block9420 (by decide) (by decide +kernel)
    (allCons (cover 9511 b7 p22381)
    (allCons (cover 9497 b5 p9749)
    (allCons (cover 9491 b3 p9497)
    (allCons (cover 9479 b7 p22349)
    (allCons (cover 9473 b3 p9479)
    (allCons (cover 9467 b3 (small (p := 9473) (by decide) (by decide +kernel)))
    (allCons (cover 9463 b17 p30067266499550503)
    (allCons (cover 9461 b2 p9463)
    (allCons (cover 9439 b12 p9075144739)
    (allCons (cover 9437 b2 p9439)
    (allCons (cover 9433 b3 p9439)
    (allCons (cover 9431 b2 (small (p := 9433) (by decide) (by decide +kernel)))
    (allCons (cover 9421 b7 p22291)
    (allNil))))))))))))))

lemma block9620 : Through 9620 1187 :=
  extend 100 [9619, 9613, 9601, 9587, 9551, 9547, 9539, 9533, 9521]
    block9520 (by decide) (by decide +kernel)
    (allCons (cover 9619 b5 (small (p := 9871) (by decide) (by decide +kernel)))
    (allCons (cover 9613 b3 (small (p := 9619) (by decide) (by decide +kernel)))
    (allCons (cover 9601 b10 p40126201)
    (allCons (cover 9587 b5 p9839)
    (allCons (cover 9551 b5 (small (p := 9803) (by decide) (by decide +kernel)))
    (allCons (cover 9547 b13 p137846538367)
    (allCons (cover 9539 b5 (small (p := 9791) (by decide) (by decide +kernel)))
    (allCons (cover 9533 b3 (small (p := 9539) (by decide) (by decide +kernel)))
    (allCons (cover 9521 b7 p22391)
    (allNil))))))))))

lemma block9720 : Through 9720 1198 :=
  extend 100 [9719, 9697, 9689, 9679, 9677, 9661, 9649, 9643, 9631, 9629, 9623]
    block9620 (by decide) (by decide +kernel)
    (allCons (cover 9719 b2 (small (p := 9721) (by decide) (by decide +kernel)))
    (allCons (cover 9697 b5 (small (p := 9949) (by decide) (by decide +kernel)))
    (allCons (cover 9689 b5 p9941)
    (allCons (cover 9679 b5 p9931)
    (allCons (cover 9677 b2 (small (p := 9679) (by decide) (by decide +kernel)))
    (allCons (cover 9661 b7 p22531)
    (allCons (cover 9649 b5 (small (p := 9901) (by decide) (by decide +kernel)))
    (allCons (cover 9643 b3 (small (p := 9649) (by decide) (by decide +kernel)))
    (allCons (cover 9631 b5 (small (p := 9883) (by decide) (by decide +kernel)))
    (allCons (cover 9629 b2 (small (p := 9631) (by decide) (by decide +kernel)))
    (allCons (cover 9623 b3 (small (p := 9629) (by decide) (by decide +kernel)))
    (allNil))))))))))))

lemma block9820 : Through 9820 1211 :=
  extend 100 [9817, 9811, 9803, 9791, 9787, 9781, 9769, 9767, 9749, 9743, 9739, 9733, 9721]
    block9720 (by decide) (by decide +kernel)
    (allCons (cover 9817 b5 p10069)
    (allCons (cover 9811 b3 p9817)
    (allCons (cover 9803 b10 p40126403)
    (allCons (cover 9791 b4 (small (p := 9811) (by decide) (by decide +kernel)))
    (allCons (cover 9787 b5 p10039)
    (allCons (cover 9781 b3 p9787)
    (allCons (cover 9769 b7 p22639)
    (allCons (cover 9767 b2 p9769)
    (allCons (cover 9749 b4 p9769)
    (allCons (cover 9743 b3 p9749)
    (allCons (cover 9739 b6 p10663)
    (allCons (cover 9733 b3 (small (p := 9739) (by decide) (by decide +kernel)))
    (allCons (cover 9721 b5 p9973)
    (allNil))))))))))))))

lemma block9920 : Through 9920 1222 :=
  extend 100 [9907, 9901, 9887, 9883, 9871, 9859, 9857, 9851, 9839, 9833, 9829]
    block9820 (by decide) (by decide +kernel)
    (allCons (cover 9907 b5 (small (p := 10159) (by decide) (by decide +kernel)))
    (allCons (cover 9901 b3 p9907)
    (allCons (cover 9887 b4 p9907)
    (allCons (cover 9883 b10 p40126483)
    (allCons (cover 9871 b7 p22741)
    (allCons (cover 9859 b5 (small (p := 10111) (by decide) (by decide +kernel)))
    (allCons (cover 9857 b2 p9859)
    (allCons (cover 9851 b3 p9857)
    (allCons (cover 9839 b4 p9859)
    (allCons (cover 9833 b3 p9839)
    (allCons (cover 9829 b6 p10753)
    (allNil))))))))))))

lemma block10020 : Through 10020 1231 :=
  extend 100 [10009, 10007, 9973, 9967, 9949, 9941, 9931, 9929, 9923]
    block9920 (by decide) (by decide +kernel)
    (allCons (cover 10009 b9 p715441)
    (allCons (cover 10007 b2 (small (p := 10009) (by decide) (by decide +kernel)))
    (allCons (cover 9973 b11 p155127493)
    (allCons (cover 9967 b3 p9973)
    (allCons (cover 9949 b12 p9075145249)
    (allCons (cover 9941 b5 (small (p := 10193) (by decide) (by decide +kernel)))
    (allCons (cover 9931 b13 p137846538751)
    (allCons (cover 9929 b2 p9931)
    (allCons (cover 9923 b3 (small (p := 9929) (by decide) (by decide +kernel)))
    (allNil))))))))))

lemma block10120 : Through 10120 1242 :=
  extend 100 [10111, 10103, 10099, 10093, 10091, 10079, 10069, 10067, 10061, 10039, 10037]
    block10020 (by decide) (by decide +kernel)
    (allCons (cover 10111 b10 p40126711)
    (allCons (cover 10103 b6 (small (p := 11027) (by decide) (by decide +kernel)))
    (allCons (cover 10099 b15 p8233430737699)
    (allCons (cover 10093 b3 p10099)
    (allCons (cover 10091 b2 (small (p := 10093) (by decide) (by decide +kernel)))
    (allCons (cover 10079 b4 p10099)
    (allCons (cover 10069 b5 (small (p := 10321) (by decide) (by decide +kernel)))
    (allCons (cover 10067 b2 p10069)
    (allCons (cover 10061 b3 (small (p := 10067) (by decide) (by decide +kernel)))
    (allCons (cover 10039 b44 p360979990827377575399695442513786925991822149645733357139)
    (allCons (cover 10037 b2 p10039)
    (allNil))))))))))))

lemma block10220 : Through 10220 1253 :=
  extend 100 [10211, 10193, 10181, 10177, 10169, 10163, 10159, 10151, 10141, 10139, 10133]
    block10120 (by decide) (by decide +kernel)
    (allCons (cover 10211 b5 (small (p := 10463) (by decide) (by decide +kernel)))
    (allCons (cover 10193 b6 (small (p := 11117) (by decide) (by decide +kernel)))
    (allCons (cover 10181 b5 (small (p := 10433) (by decide) (by decide +kernel)))
    (allCons (cover 10177 b5 p10429)
    (allCons (cover 10169 b6 (small (p := 11093) (by decide) (by decide +kernel)))
    (allCons (cover 10163 b3 (small (p := 10169) (by decide) (by decide +kernel)))
    (allCons (cover 10159 b6 (small (p := 11083) (by decide) (by decide +kernel)))
    (allCons (cover 10151 b7 p23021)
    (allCons (cover 10141 b7 p23011)
    (allCons (cover 10139 b2 (small (p := 10141) (by decide) (by decide +kernel)))
    (allCons (cover 10133 b3 (small (p := 10139) (by decide) (by decide +kernel)))
    (allNil))))))))))))

lemma block10320 : Through 10320 1265 :=
  extend 100 [10313, 10303, 10301, 10289, 10273, 10271, 10267, 10259, 10253, 10247, 10243, 10223]
    block10220 (by decide) (by decide +kernel)
    (allCons (cover 10313 b4 p10333)
    (allCons (cover 10303 b7 p23173)
    (allCons (cover 10301 b2 (small (p := 10303) (by decide) (by decide +kernel)))
    (allCons (cover 10289 b6 (small (p := 11213) (by decide) (by decide +kernel)))
    (allCons (cover 10273 b6 (small (p := 11197) (by decide) (by decide +kernel)))
    (allCons (cover 10271 b2 p10273)
    (allCons (cover 10267 b3 p10273)
    (allCons (cover 10259 b11 p155127779)
    (allCons (cover 10253 b3 (small (p := 10259) (by decide) (by decide +kernel)))
    (allCons (cover 10247 b3 (small (p := 10253) (by decide) (by decide +kernel)))
    (allCons (cover 10243 b14 p538257884683)
    (allCons (cover 10223 b4 p10243)
    (allNil)))))))))))))

lemma block10420 : Through 10420 1274 :=
  extend 100 [10399, 10391, 10369, 10357, 10343, 10337, 10333, 10331, 10321]
    block10320 (by decide) (by decide +kernel)
    (allCons (cover 10399 b5 p10651)
    (allCons (cover 10391 b8 p59011)
    (allCons (cover 10369 b9 p715801)
    (allCons (cover 10357 b7 p23227)
    (allCons (cover 10343 b8 p58963)
    (allCons (cover 10337 b3 (small (p := 10343) (by decide) (by decide +kernel)))
    (allCons (cover 10333 b6 (small (p := 11257) (by decide) (by decide +kernel)))
    (allCons (cover 10331 b2 p10333)
    (allCons (cover 10321 b9 p715753)
    (allNil))))))))))

lemma block10520 : Through 10520 1286 :=
  extend 100 [10513, 10501, 10499, 10487, 10477, 10463, 10459, 10457, 10453, 10433, 10429, 10427]
    block10420 (by decide) (by decide +kernel)
    (allCons (cover 10513 b6 (small (p := 11437) (by decide) (by decide +kernel)))
    (allCons (cover 10501 b5 p10753)
    (allCons (cover 10499 b2 (small (p := 10501) (by decide) (by decide +kernel)))
    (allCons (cover 10487 b5 (small (p := 10739) (by decide) (by decide +kernel)))
    (allCons (cover 10477 b5 (small (p := 10729) (by decide) (by decide +kernel)))
    (allCons (cover 10463 b7 p23333)
    (allCons (cover 10459 b5 (small (p := 10711) (by decide) (by decide +kernel)))
    (allCons (cover 10457 b2 p10459)
    (allCons (cover 10453 b3 p10459)
    (allCons (cover 10433 b4 (small (p := 10453) (by decide) (by decide +kernel)))
    (allCons (cover 10429 b6 (small (p := 11353) (by decide) (by decide +kernel)))
    (allCons (cover 10427 b2 p10429)
    (allNil)))))))))))))

lemma block10620 : Through 10620 1295 :=
  extend 100 [10613, 10607, 10601, 10597, 10589, 10567, 10559, 10531, 10529]
    block10520 (by decide) (by decide +kernel)
    (allCons (cover 10613 b8 p59233)
    (allCons (cover 10607 b3 (small (p := 10613) (by decide) (by decide +kernel)))
    (allCons (cover 10601 b3 (small (p := 10607) (by decide) (by decide +kernel)))
    (allCons (cover 10597 b11 p155128117)
    (allCons (cover 10589 b7 p23459)
    (allCons (cover 10567 b6 (small (p := 11491) (by decide) (by decide +kernel)))
    (allCons (cover 10559 b6 (small (p := 11483) (by decide) (by decide +kernel)))
    (allCons (cover 10531 b9 p715963)
    (allCons (cover 10529 b2 (small (p := 10531) (by decide) (by decide +kernel)))
    (allNil))))))))))

lemma block10658 : Through 10658 1300 :=
  extend 38 [10657, 10651, 10639, 10631, 10627]
    block10620 (by decide) (by decide +kernel)
    (allCons (cover 10657 b3 p10663)
    (allCons (cover 10651 b3 (small (p := 10657) (by decide) (by decide +kernel)))
    (allCons (cover 10639 b5 (small (p := 10891) (by decide) (by decide +kernel)))
    (allCons (cover 10631 b4 p10651)
    (allCons (cover 10627 b6 (small (p := 11551) (by decide) (by decide +kernel)))
    (allNil))))))

theorem certificate : Through 10658 1300 := block10658

end PascalWitness

theorem OMA.solution : OMA.R_oeis_a239451_R1_H2_R1.H1 :=
  PascalWitness.done PascalWitness.certificate
