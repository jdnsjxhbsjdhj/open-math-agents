import OMAReductions.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1

/-!
# Finite endpoint tests for Harshad sequences from one

The problem appears in Section 2 and Conjecture 7.1 of https://arxiv.org/abs/2612.12178.

Write m = b - 1. The greatest common divisor of a term and m divides
that of the next term and m.
Once its maximum d is attained at time t, every later multiplier is divisible
by d. Thus d^(k+1) divides the endpoint at time t+k. Cancellation also gives
a congruence modulo m/d at every index, even before t. The two factors of m
are coprime. This strengthens the eventual residue condition in Corollary 5.4.

The reverse map sends illegal steps to zero. The quadratic bound on digit
length makes the search finite at each depth. H1 treats the full divisor m.
H2 treats proper factors d, when the complementary modulus is nontrivial.

The base-24 case is verified here independently. The bound of 27 edges is
also established at https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Arith/Digits/HarshadBaseTwentyFour.html.
The width test follows the base-32 certificate in the parent reduction
(https://github.com/lefttosolve2/open-math-agents/pull/370114). The digit bound and congruence use Lemmas 3.4 and 3.7 of the paper.
The four examples in long_paths use a common upper bound of 271 digits.
They give lower bounds on path length only. All depths count edges.
-/

-- Credit: @maymeridian

namespace OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H2_R1

open OMA.S_harshad_quotient_sequences_from_one_terminate
open OMA.R_harshad_quotient_sequences_from_one_terminate_R1

/-- No valid endpoint survives at some depth in each full-divisor search. -/
def H1 : Prop :=
  ∀ b : ℕ, 19 ≤ b → b ≠ 32 → b ≠ 24 →
    let prev := fun x : ℕ =>
      if 2 ≤ digitSum b x ∧ digitSum b x ∣ x then x / digitSum b x else 0
    ∀ t : ℕ, ∃ k : ℕ, ∀ x : ℕ, x < b ^ ((t + k + 1)^2) →
      (b - 1)^(k + 1) ∣ x → prev^[t + k] x ≠ 1

/-- For a proper divisor, search only endpoints equal to one modulo the other factor. -/
def H2 : Prop :=
  ∀ b d q : ℕ, 19 ≤ b → b ≠ 32 → d * q = b - 1 → 1 < d → 1 < q → d.Coprime q →
    let prev := fun x : ℕ =>
      if 2 ≤ digitSum b x ∧ digitSum b x ∣ x then x / digitSum b x else 0
    ∀ t : ℕ, ∃ k : ℕ, ∀ x : ℕ, x < b ^ ((t + k + 1)^2) →
      d^(k + 1) ∣ x → x ≡ 1 [MOD q] → prev^[t + k] x ≠ 1

/-- A zero term would force a repeated zero. -/
lemma positive {b : ℕ} {a : ℕ → ℕ} (ha : IsInfiniteHarshadSeq b a) (i : ℕ) :
    0 < a i := by
  apply Nat.pos_of_ne_zero
  intro h
  apply (ha i).1
  rw [(ha i).2, h, zero_mul]

/-- The multiplier cannot be zero or one. -/
lemma multiplier {b : ℕ} {a : ℕ → ℕ} (ha : IsInfiniteHarshadSeq b a) (i : ℕ) :
    2 ≤ digitSum b (a (i + 1)) := by
  have h := (ha i).2
  have pos := positive ha (i + 1)
  have ne := (ha i).1
  by_contra! hlt
  interval_cases hval : digitSum b (a (i + 1)) <;> simp at h <;> omega

/-- From one, the first successor is a single digit at least two. -/
lemma first_digit {b : ℕ} (hb : 2 ≤ b) {a : ℕ → ℕ} (h0 : a 0 = 1)
    (ha : IsInfiniteHarshadSeq b a) : 2 ≤ a 1 ∧ a 1 < b := by
  have he : a 1 = digitSum b (a 1) := by simpa [h0] using (ha 0).2
  have hm : 2 ≤ digitSum b (a 1) := multiplier ha 0
  refine ⟨by omega, ?_⟩
  by_contra! hn
  exact (digitSum_lt b (a 1) hb hn).ne he.symm

/-- In base b the digit sum is congruent to the number modulo b-1. -/
lemma digit_congruent {b : ℕ} (hb : 3 ≤ b) (x : ℕ) : x ≡ digitSum b x [MOD b-1] := by
  refine Nat.modEq_digits_sum (b-1) b ?_ x
  rw [Nat.mod_eq_sub_mod (by omega), show b - (b-1) = 1 by omega]
  exact Nat.mod_eq_of_lt (by omega)

/-- Exact division reverses the whole prefix. -/
lemma reverse_path {b : ℕ} {a : ℕ → ℕ} (ha : IsInfiniteHarshadSeq b a) (n : ℕ) :
    (fun x : ℕ => if 2 ≤ digitSum b x ∧ digitSum b x ∣ x then x / digitSum b x else 0)^[n]
      (a n) = a 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd : digitSum b (a (n+1)) ∣ a (n+1) := ⟨a n, (ha n).2.trans (mul_comm _ _)⟩
    have he : a (n+1) / digitSum b (a (n+1)) = a n := by
      conv => lhs; lhs; rw [(ha n).2]
      exact Nat.mul_div_cancel _ (by have := multiplier ha n; omega)
    rw [Function.iterate_succ_apply]
    simp only [if_pos (And.intro (multiplier ha n) hd), he, ih]

/-- For j at least one, j squared is dominated by the preceding base power. -/
lemma square_bound (b : ℕ) (hb : 4 ≤ b) (j : ℕ) (hj : 1 ≤ j) :
    j^2 ≤ b^(j-1) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show j + 1 - 1 = j - 1 + 1 by omega, pow_succ]
    calc
      (j+1)^2 ≤ j^2 * 4 := by nlinarith
      _ ≤ b^(j-1) * b := Nat.mul_le_mul ih (by omega)

/-- At depth n the term has at most (n+1)^2 digits. -/
lemma width {b : ℕ} (hb : 4 ≤ b) {a : ℕ → ℕ} (h0 : a 0 = 1)
    (ha : IsInfiniteHarshadSeq b a) (n : ℕ) : a n < b ^ ((n+1)^2) := by
  induction n with
  | zero => simpa [h0] using (show 1 < b by omega)
  | succ n ih =>
    let k := digitSum b (a (n+1))
    let j := Nat.log b k
    have hmul : a (n+1) = a n * k := (ha n).2
    have hk : 2 ≤ k := multiplier ha n
    have hhi : k < b^(j+1) := Nat.lt_pow_succ_log_self (by omega) _
    have hprod : a (n+1) < b^((n+1)^2 + (j+1)) := by
      rw [hmul, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt ih hhi
    have hj : j < 2*n+3 := by
      by_contra! hj
      have hlen := (Nat.digits_length_le_iff (by omega : 1 < b) (a (n+1))).2 hprod
      have hsum : k ≤ (Nat.digits b (a (n+1))).length * (b-1) :=
        List.sum_le_card_nsmul _ _ fun i hi =>
          Nat.le_sub_one_of_lt (Nat.digits_lt_base (by omega : 1 < b) hi)
      have hsq : (n+1)^2 + (j+1) ≤ j^2 := by nlinarith
      have low : b^j ≤ k := Nat.pow_log_le_self b (by omega : k ≠ 0)
      have high : k < b^j := calc
        k ≤ b^(j-1) * (b-1) :=
          hsum.trans (Nat.mul_le_mul_right _ (hlen.trans (hsq.trans (square_bound b hb j (by omega)))))
        _ < b^(j-1) * b := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = b^j := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
      exact high.not_ge low
    exact hprod.trans_le (Nat.pow_le_pow_right (by omega) (by nlinarith))

/-- Every later term is a multiple of every earlier one. -/
lemma chain {b : ℕ} {a : ℕ → ℕ} (ha : IsInfiniteHarshadSeq b a)
    {i j : ℕ} (hij : i ≤ j) : a i ∣ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact ih.trans ⟨_, (ha j).2⟩

/-- The largest common divisor attained on the path persists. -/
lemma stable (b : ℕ) (hb : 3 ≤ b) (a : ℕ → ℕ) (ha : IsInfiniteHarshadSeq b a) :
    ∃ t, ∀ n ≥ t, Nat.gcd (a n) (b-1) = Nat.gcd (a t) (b-1) := by
  let f := fun i => Nat.gcd (a i) (b-1)
  have bounded : BddAbove (Set.range f) := by
    refine ⟨b-1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  obtain ⟨t, ht⟩ := Nat.sSup_mem (Set.range_nonempty f) bounded
  refine ⟨t, fun n hn => le_antisymm ?_ ?_⟩
  · exact (le_csSup bounded (Set.mem_range_self n)).trans_eq ht.symm
  · exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (chain ha hn)) (Nat.gcd_dvd_right _ _))

/-- A divisor shared with b-1 divides each subsequent digit sum. -/
lemma powers (b : ℕ) (hb : 3 ≤ b) (a : ℕ → ℕ) (ha : IsInfiniteHarshadSeq b a)
    (t k : ℕ) : Nat.gcd (a t) (b-1) ^ (k+1) ∣ a (t+k) := by
  induction k with
  | zero => simpa using Nat.gcd_dvd_left (a t) (b-1)
  | succ k ih =>
    have hm := digit_congruent hb (a (t+k+1))
    have hd := (hm.dvd_iff (Nat.gcd_dvd_right (a t) (b-1))).mp
      ((Nat.gcd_dvd_left _ _).trans (chain ha (show t ≤ t+k+1 by omega)))
    rw [pow_succ, show t + k.succ = t + k + 1 by omega, (ha (t+k)).2]
    exact Nat.mul_dvd_mul ih hd

/-- Cancellation at a late term propagates the complementary congruence backwards. -/
lemma complement {b : ℕ} (hb : 3 ≤ b) {a : ℕ → ℕ} (ha : IsInfiniteHarshadSeq b a)
    {t : ℕ} (hs : ∀ n ≥ t, Nat.gcd (a n) (b-1) = Nat.gcd (a t) (b-1)) (i : ℕ) :
    a i ≡ 1 [MOD (b-1) / Nat.gcd (a t) (b-1)] := by
  have hm := digit_congruent hb (a (i+1))
  have hh : a i * a (i+1) ≡ 1 * a (i+1) [MOD b-1] := by
    simpa only [one_mul, ← (ha i).2] using hm.mul_left (a i)
  obtain ⟨v, hv⟩ := chain ha (show i+1 ≤ t+i+1 by omega)
  have late : a i * a (t+i+1) ≡ 1 * a (t+i+1) [MOD b-1] := by
    simpa only [hv, mul_assoc] using hh.mul_right v
  have hc := Nat.ModEq.cancel_right_div_gcd (by omega : 0 < b-1) late
  rw [Nat.gcd_comm, hs _ (by omega)] at hc
  exact hc

/-- In base 24 a parent with at most 42 digits needs at most 45 multiplier tests
once the digit-sum congruence has been applied. -/
lemma cap24 {x m : ℕ} (hx : x < 24^42) (hm : 2 ≤ m) (he : digitSum 24 (x*m) = m) :
    m ≤ 23 * 45 := by
  let j := Nat.log 24 m
  have hprod : x*m < 24^(42+(j+1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx (Nat.lt_pow_succ_log_self (by decide) _)
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 24) (x*m)).2 hprod
  have hu : digitSum 24 (x*m) ≤ (Nat.digits 24 (x*m)).length * 23 :=
    List.sum_le_card_nsmul _ _ fun i hi =>
      Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 24) hi)
  have bound (r : ℕ) (hr : 3 ≤ r) : 23 * (43 + r) < 24^r := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r _ ih => rw [pow_succ]; omega
  have low : 24^j ≤ m := Nat.pow_log_le_self 24 (by omega)
  by_cases hj : 3 ≤ j
  · have := bound j hj
    omega
  · omega

/-- Only the first move from one can have a multiplier not divisible by 23. -/
lemma stride24 {a : ℕ → ℕ} (ha : IsInfiniteHarshadSeq 24 a)
    (hl : 2 ≤ a 1) (hu : a 1 < 24) (i : ℕ) (hi : 1 ≤ i) :
    23 ∣ digitSum 24 (a (i+1)) := by
  have step (n : ℕ) : a (n+1) ≡ digitSum 24 (a (n+1)) [MOD 23] :=
    Nat.modEq_digits_sum 23 24 (by decide) _
  have hn : ¬ a i ≡ 1 [MOD 23] := by
    induction i, hi using Nat.le_induction with
    | base => unfold Nat.ModEq; omega
    | succ j _ ih =>
      intro h
      have hh := ((step j).symm.trans h).mul_left (a j)
      rw [← (ha j).2, mul_one] at hh
      exact ih (hh.symm.trans h)
  by_contra h
  have hc := (by decide : Nat.Prime 23).coprime_iff_not_dvd.mpr h
  have he : a i * digitSum 24 (a (i+1)) ≡ 1 * digitSum 24 (a (i+1)) [MOD 23] := by
    rw [← (ha i).2, one_mul]
    exact step i
  exact hn (Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one he)

/-- Bounded recursion suffices whenever the input has at most f digits. -/
lemma eval_ok {b : ℕ} (hb : 2 ≤ b) (f x : ℕ) (hx : x < b^f) :
  let eval := fun fuel : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ recSum x => if x = 0 then 0 else x % b + recSum (x / b)) fuel
  eval f x = digitSum b x := by
  intro eval
  induction f generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst x
    simp [digitSum, eval]
  | succ f ih =>
    change (if x = 0 then 0 else x % b + eval f (x / b)) = digitSum b x
    by_cases hz : x = 0
    · subst x
      simp [digitSum]
    · rw [if_neg hz, ih (x / b) (by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2
        simpa only [pow_succ] using hx)]
      unfold digitSum
      rw [Nat.digits_def' hb (Nat.pos_of_ne_zero hz), List.sum_cons]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
/-- Exhaust the base-24 tree. The first level consists of the integers 2 through 23.
Each step either verifies the width bound on the entire level or returns none.
The terminal check therefore certifies both the bounds and the empty level. -/
theorem base24 : ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq 24 a := by
  rintro ⟨a, h0, ha⟩
  obtain ⟨hl, hu⟩ := first_digit (by decide : 2 ≤ 24) h0 ha
  let b : ℕ := 24
  let D : ℕ := 42
  let eval := fun fuel : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ recSum x => if x = 0 then 0 else x % b + recSum (x / b)) fuel
  let children := fun (x : ℕ) =>
    (List.range (D+4)).filterMap fun j =>
      let m := (b-1) * j
      if 1 ≤ j ∧ eval (D+3) (x*m) = m then some (x*m) else none
  let advance := fun (xs : List ℕ) =>
    if xs.all (fun x => decide (x < b^D)) then some (xs.flatMap children) else none
  let run := fun n : ℕ =>
    Nat.rec (motive := fun _ => List ℕ → Option (List ℕ)) (fun xs => some xs)
      (fun _ recRun xs => (advance xs).bind recRun) n
  have child (i : ℕ) (hi : 1 ≤ i) (hw : a i < 24^42) : a (i+1) ∈ children (a i) := by
    obtain ⟨j, hj⟩ := stride24 ha hl hu i hi
    have hu' : a (i+1) = a i * (23*j) := (ha i).2.trans (congrArg (a i * ·) hj)
    have hjpos : 2 ≤ 23*j := by rw [← hj]; exact multiplier ha i
    have hsum : digitSum 24 (a i * (23*j)) = 23*j := by rw [← hu', hj]
    have hjle := cap24 hw hjpos hsum
    have hp : a i * (23*j) < 24^45 := by
      rw [show (45 : ℕ) = 42+3 by decide, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hw (by omega)
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr ?_, ?_⟩
    · change j < 46
      omega
    · change (if 1 ≤ j ∧ eval 45 (a i * (23*j)) = 23*j then some (a i * (23*j))
        else none) = some (a (i+1))
      have hv : eval 45 (a i * (23*j)) = digitSum 24 (a i * (23*j)) :=
        eval_ok (by decide : 2 ≤ 24) _ _ hp
      rw [hv, if_pos ⟨by omega, hsum⟩, hu']
  have follow (n i : ℕ) (hi : 1 ≤ i) (xs ys : List ℕ)
      (hin : a i ∈ xs) (hr : run n xs = some ys) : a (i+n) ∈ ys := by
    induction n generalizing i xs with
    | zero =>
      have eq : xs = ys := Option.some.inj hr
      simpa [← eq] using hin
    | succ n ih =>
      change (advance xs).bind (run n) = some ys at hr
      unfold advance at hr
      split at hr
      next hw =>
        have hw' : a i < 24^42 := of_decide_eq_true (List.all_eq_true.mp hw _ hin)
        have hn := List.mem_flatMap.mpr ⟨a i, hin, child i hi hw'⟩
        rw [show i + n.succ = (i+1) + n by omega]
        exact ih (i+1) (by omega) _ hn hr
      next => contradiction
  have start : a 1 ∈ List.range' 2 22 := by
    exact List.mem_range'.mpr ⟨a 1 - 2, by omega, by omega⟩
  have empty : run 27 (List.range' 2 22) = some [] := by
    unfold run advance children eval b D
    decide +kernel
  exact List.not_mem_nil (follow 27 1 le_rfl _ _ start empty)

/-- Reverse division never increases the input, so the same width covers the entire path. -/
lemma certify {b n x f : ℕ} (hb : 2 ≤ b) (size : f ≤ (n+1)^2)
    (test :
      let eval := fun fuel : ℕ =>
        Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun _ recSum x => if x = 0 then 0 else x % b + recSum (x / b)) fuel
      let step := fun y : ℕ =>
        if 2 ≤ eval f y ∧ eval f y ∣ y then y / eval f y else 0
      x < b^f ∧ (b-1)^(n-1) ∣ x ∧ step^[n] x = 1) :
    let prev := fun y : ℕ =>
      if 2 ≤ digitSum b y ∧ digitSum b y ∣ y then y / digitSum b y else 0
    x < b^((n+1)^2) ∧ (b-1)^(n-1) ∣ x ∧ prev^[n] x = 1 := by
  intro prev
  let eval := fun fuel : ℕ =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ recSum x => if x = 0 then 0 else x % b + recSum (x / b)) fuel
  let step := fun y : ℕ =>
    if 2 ≤ eval f y ∧ eval f y ∣ y then y / eval f y else 0
  change x < b^f ∧ (b-1)^(n-1) ∣ x ∧ step^[n] x = 1 at test
  obtain ⟨hw, hd, he⟩ := test
  have agree (i y : ℕ) (hy : y < b^f) : prev^[i] y = step^[i] y := by
    induction i generalizing y with
    | zero => rfl
    | succ i ih =>
      have eq : prev y = step y := by
        have hv : eval f y = digitSum b y := eval_ok hb f y hy
        simp only [prev, step, hv]
      have hle : prev y ≤ y := by
        unfold prev
        split
        · exact Nat.div_le_self _ _
        · exact Nat.zero_le _
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply step, ← eq]
      exact ih _ (hle.trans_lt hy)
  exact ⟨hw.trans_le (Nat.pow_le_pow_right (by omega) size), hd, (agree n x hw).trans he⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
/-- Four positive endpoint tests for H1 at t = 2. Each number returns to one in
the stated number of exact steps. None of these computations asserts maximality. -/
theorem long_paths :
  let survives := fun b n x : ℕ =>
    let prev := fun y : ℕ =>
      if 2 ≤ digitSum b y ∧ digitSum b y ∣ y then y / digitSum b y else 0
    x < b^((n+1)^2) ∧ (b-1)^(n-1) ∣ x ∧ prev^[n] x = 1
  survives 38 123
    2861777616096650346309296383472099417626124591273716827689083979108578556210546212981137315347686959448179969834774100050551604533728251921761541686014487053673900511305020140080381367996867798176641468473118505057200822223941614108692866014184553799207010171519832446808466768370841374137236151460540106503994132694623562071590335603766360627333812850304797900800000000000000000000000000 ∧
  survives 44 137
    1443823447093426001805094779907318921272249385853450245056227236904146979981346707937126444762224218318531369458671326307004220319737587469288547411268176675013365533887276298201446091442521249541283982226252799267486963480740423409296453198712396960779570941270287568625692857242701245141804981829565455209015880212628930751345248636461223296562173730770357697640126954308665608134139601456967073237437513728000000000000000000000000000000000000 ∧
  survives 68 108
    4937704603154516192352227897227361773609654269916326774567226438175484410694673063597374749727341198601222494613222651317398762994114924589661489682687247822758435298924982775937696549649244216865312322682245955516901904916547833059148353554176913242940234260739484179450323010356142122779145289402568293175044134443941888000000000000000000000000000000000000 ∧
  survives 72 103
    120860234107133406993092585758312011342568512594560955809563549274416845176013396818976788525034630670044326005892319858342414868722079878310975194473861128308586139690487133754110676972260762139102671039984735238125758680917261760124972537978951937414406850617251399623219217130211696170599102278260903635326704025600000000000000000000000 := by
  intro survives
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    unfold survives
    refine certify (f := 271) (by decide) (by decide) ?_
    decide +kernel

/-- An endpoint on any infinite path would violate one of the two tests. -/
theorem main : H1 → H2 → OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1.H2 := by
  rintro full mixed b hb h32 ⟨a, h0, ha⟩
  have h24 : b ≠ 24 := by
    intro h
    subst b
    exact base24 ⟨a, h0, ha⟩
  obtain ⟨t, hs⟩ := stable b (by omega) a ha
  let d := Nat.gcd (a t) (b-1)
  let q := (b-1) / d
  have hdq : d * q = b - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hq (i : ℕ) : a i ≡ 1 [MOD q] := complement (by omega) ha hs i
  have hd : 1 < d := by
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
    by_contra! h
    have de : d = 1 := by omega
    have qe : q = b - 1 := by simpa [de] using hdq
    obtain ⟨hl, hu⟩ := first_digit (by omega : 2 ≤ b) h0 ha
    have hm := (Nat.modEq_iff_dvd' (show 1 ≤ a 1 by omega)).mp (hq 1).symm
    have := Nat.le_of_dvd (by omega : 0 < a 1 - 1) hm
    omega
  have hc : d.Coprime q := by
    have hdiv : d.gcd q ∣ a t :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_one_of_dvd_one (((hq t).dvd_iff (Nat.gcd_dvd_right d q)).mp hdiv))
  by_cases h : q = 1
  · have he : d = b-1 := by simpa [h] using hdq
    obtain ⟨k, hk⟩ := full b hb h32 h24 t
    have hp : d^(k+1) ∣ a (t+k) := powers b (by omega) a ha t k
    rw [he] at hp
    exact hk _ (width (by omega) h0 ha _) hp ((reverse_path ha _).trans h0)
  · have hq' : 1 < q := by
      have hpos : 0 < q := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [hz, mul_zero] at hdq
        omega
      exact lt_of_le_of_ne (show 1 ≤ q from hpos) (fun e => h e.symm)
    obtain ⟨k, hk⟩ := mixed b d q hb h32 hdq hd hq' hc t
    exact hk _ (width (by omega) h0 ha _) (powers b (by omega) a ha t k) (hq _) ((reverse_path ha _).trans h0)

end OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H2_R1
