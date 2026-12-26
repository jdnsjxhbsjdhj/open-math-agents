import OMAReductions.R_oeis_a392732_R2_H1_R1

-- Credit: @AvPrince26
-- Source: https://oeis.org/A392732, conjecture (i).

/-!
# A single eighth power tests the upper window

The target is equivalent to unbounded Sophie Germain primes whose
successive ratios tend to one. In fact the same two conditions are
equivalent to the full limit for any single fixed nontrivial eighth
power, for instance 256. The full limit over all signed bases also
requires the independent order condition from the parent reduction.

The key finite result is unconditional. For n at least 64 and
0 < m ≤ 8n-4, a separating modulus for any eighth power must be
a safe prime 2q+1 with q at least 2n-1. For 256 the converse holds.
The examples at (n,m) = (64,509) and (64,257) test the cutoff and
the exponent, respectively.

The pair lemmas of the parent are applied with auxiliary size 4n-6.
The eighth power compensates for that change of size in tail_period.
Euler's totient then has to be twice a large odd prime. This handles
composite and non-unit moduli without any asymptotic assumptions.
-/

open ArithmeticFunction Filter OMA.S_oeis_a392732 OMA.R_oeis_a392732_R2_H1_R1

namespace OMA.R_oeis_a392732_R2_H1_R1_H2_R1

/-- Unboundedness of the Sophie Germain primes. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ (2*q+1).Prime

/-- Above a threshold depending on r, each Sophie Germain prime has
another strictly between it and r times itself. -/
def H2 : Prop :=
  ∀ r : ℝ, 1 < r → ∀ᶠ p : ℕ in atTop, p.Prime → (2*p+1).Prime →
    ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ p < q ∧ (q : ℝ) < r*p

/-- The factor 2q in the totient comes from a single prime when
the modulus is at most 4q. The cutoff on q rules out 9. -/
lemma totient_twice {m q : ℕ} (ht : m.totient = 2*q) (hq : q.Prime)
    (hl : 5 ≤ q) (hu : m ≤ 4*q) : m.Prime := by
  have hm := Nat.totient_le m
  have hqo := hq.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨p,hp,r,rfl⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hp2 := hp.two_le
  have hr : 0 < r := Nat.pos_of_mul_pos_left (show 0 < p*r by omega)
  have hr' := Nat.totient_le r
  by_cases hd : p ∣ r
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd] at ht
    have hv : p ∣ 2*q := ⟨r.totient,ht.symm⟩
    rcases hp.dvd_mul.mp hv with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p
      have := (Nat.totient_even (show 2 < r by omega)).two_dvd
      omega
    · have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
      subst p
      have := Nat.mul_le_mul hl (Nat.le_of_dvd hr hd)
      omega
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hd] at ht
  by_cases h : r = 1
  · rwa [h,mul_one]
  by_cases h2 : p = 2
  · subst p
    have ht' : 1*r.totient = 2*q := ht
    have := Nat.totient_lt r (by omega)
    omega
  by_cases h3 : r = 2
  · subst r
    rw [Nat.totient_prime Nat.prime_two] at ht
    omega
  have h4 := Nat.mul_dvd_mul (Nat.totient_even (show 2 < p by omega)).two_dvd
    (Nat.totient_even (show 2 < r by omega)).two_dvd
  rw [Nat.totient_prime hp,ht] at h4
  omega

/-- Work with the base z at eight times the exponents.
The geometric pair construction need only clear 4n-6 for the
first power, because taking its eighth power clears m. -/
lemma period_obstruction {z : ℤ} {n m L : ℕ} (hn : 64 ≤ n) (hm : 0 < m)
    (hu : m+4 ≤ 8*n) (hs : Separates (z^8) n m) (ht : m.totient ∣ 8*L)
    (hp : ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ 4*n-6 < 2^(i*(i-1)/2) ∧
      L ∣ j*(j-1)/2 - i*(i-1)/2) : False := by
  obtain ⟨i,j,hi,hij,hj,hsize,hdiv⟩ := hp
  have hle : i*(i-1)/2 ≤ j*(j-1)/2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hij.le (by omega))
  have ha : m < 2^(8*(i*(i-1)/2)) := by
    have hpos : 0 < i*(i-1)/2 := by
      by_contra! h
      rw [show i*(i-1)/2 = 0 by omega, pow_zero] at hsize
      omega
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i*(i-1)/2+2 ≤ 8*(i*(i-1)/2) by omega)
    rw [pow_add] at hh
    omega
  have hc := OMA.R_oeis_a392732_R2.tail_period z _ (8*(j*(j-1)/2)) m hm
    (Nat.mul_le_mul_left 8 hle) ha (by
      rw [← Nat.mul_sub]
      exact (carmichael_dvd_totient _).trans (ht.trans (Nat.mul_dvd_mul_left 8 hdiv)))
  rw [pow_mul,pow_mul] at hc
  apply hs i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩) hij.ne
  exact hc

/-- All short odd periods, including the boundary value 2n-3. -/
lemma odd_period {z : ℤ} {n m d : ℕ} (hn : 64 ≤ n) (hm : 0 < m) (hu : m+4 ≤ 8*n)
    (hs : Separates (z^8) n m) (ht : m.totient ∣ 8*d) (hd : Odd d) : 2*n ≤ d+1 := by
  by_contra! h
  apply period_obstruction hn hm hu hs ht
  have ho := Nat.odd_iff.mp hd
  by_cases hhi : 2*d < 4*n-6
  · simpa only [one_mul] using make_collision (4*n-6) n 1 d hn (by omega)
      (by decide) hd (by omega) (by omega) (Or.inl hhi)
  exact build_pair (4*n-6) n 2 d d hn (by omega) (by decide) (by omega)
    (by omega) (by rw [Nat.odd_iff]; omega) (dvd_refl _)

/-- A large composite odd period can be split into two factors. -/
lemma split_odd {z : ℤ} {n m : ℕ} (hn : 64 ≤ n) (hm : 0 < m) (hu : m+4 ≤ 8*n)
    (hs : Separates (z^8) n m) (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (ho : Odd (a*b)) (ht : m.totient = 2*(a*b)) : False := by
  have hm' := Nat.totient_le m
  obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
  have ha3 : 3 ≤ a := by rw [Nat.odd_iff] at oa; omega
  have hb := Nat.mul_le_mul_right b ha3
  apply period_obstruction (L := a*b) hn hm hu hs
    (by rw [ht]; exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 8) _)
  rw [Nat.odd_iff] at ob
  by_cases h : n < 2*b
  · have ha8 : a < 8 := by
      by_contra! h'
      have := Nat.mul_le_mul_right b h'
      omega
    exact build_pair (4*n-6) n (2*a) b (a*b) hn (by omega) (by omega) (by omega)
      (by omega) (by rw [Nat.odd_iff]; omega) (by rw [mul_assoc])
  have ha4 : 4*a < n := by
    by_contra! he
    nlinarith [Nat.mul_le_mul_left a hab,Nat.mul_le_mul he he,Nat.mul_le_mul_left n hn]
  let y := n-n%(2*a)+2*a
  have hy : 2*a ∣ y := dvd_add (Nat.dvd_sub_mod n) (dvd_refl _)
  have hy' := (dvd_mul_right 2 a).trans hy
  have hr : n < y ∧ y ≤ n+2*a := by
    have := Nat.mod_lt n (show 0 < 2*a by omega)
    dsimp [y]; omega
  exact build_pair (4*n-6) n b y (a*b) hn (by omega) (by omega) (by omega)
    (by omega) (by rw [Nat.odd_iff]; omega) (by
      rw [← mul_assoc, mul_comm b _]
      exact Nat.mul_dvd_mul_right hy b)

/-- Classification in the full range up to and including 8n-4.
Only the multiplicative structure of an eighth power is used. -/
theorem eighth_power {z : ℤ} {n m : ℕ} (hn : 64 ≤ n) (hm : 0 < m)
    (hu : m+4 ≤ 8*n) (hs : Separates (z^8) n m) :
    ∃ q : ℕ, q.Prime ∧ m.Prime ∧ m = 2*q+1 ∧ 2*n ≤ q+1 := by
  have hm2 : 2 < m := by
    by_contra! h
    have hc := hs 2 (Finset.mem_Icc.mpr (by omega)) 3 (Finset.mem_Icc.mpr (by omega))
      (by decide)
    apply hc
    change (z^8)^1 ≡ (z^8)^3 [ZMOD (m:ℤ)]
    rw [pow_one]
    interval_cases m
    · simp [Int.ModEq]
    · change z^8 ≡ (z^8)^3 [ZMOD 2]
      rcases (show z^8 ≡ 0 [ZMOD 2] ∨ z^8 ≡ 1 [ZMOD 2] by unfold Int.ModEq; omega) with hz | hz
      · exact hz.trans (show (z^8)^3 ≡ 0 [ZMOD 2] by simpa using hz.pow 3).symm
      · exact hz.trans (show (z^8)^3 ≡ 1 [ZMOD 2] by simpa using hz.pow 3).symm
  have hpos := Nat.totient_pos.mpr hm
  have hlt := Nat.totient_lt m (by omega)
  by_cases h8 : 8 ∣ m.totient
  · obtain ⟨u,he⟩ := h8
    exfalso
    apply period_obstruction (L := u) hn hm hu hs (dvd_of_eq he)
    by_cases h : u+2 ≤ n
    · simpa only [mul_one] using make_collision (4*n-6) n u 1 hn
        (by omega) (by omega) odd_one (by omega) h (Or.inr (by decide))
    exact build_pair (4*n-6) n 1 (2*u) u hn (by omega) (by decide) (by omega)
      (by omega) (by rw [Nat.odd_iff]; omega) (by rw [one_mul])
  by_cases h4 : 4 ∣ m.totient
  · obtain ⟨u,he⟩ := h4
    have hd : m.totient ∣ 8*u := by rw [he]; exact Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) _
    have := odd_period hn hm hu hs hd (by rw [Nat.odd_iff]; omega)
    omega
  obtain ⟨q,hq⟩ := (Nat.totient_even hm2).two_dvd
  have ht : m.totient ∣ 8*q := by rw [hq]; exact Nat.mul_dvd_mul_right (by decide : 2 ∣ 8) _
  have ho : Odd q := by rw [Nat.odd_iff]; omega
  have hb := odd_period hn hm hu hs ht ho
  have hprime : q.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨by omega,?_⟩
    rintro a ha hla ⟨b,he⟩
    have hb' : 2 ≤ b := by
      by_contra! h'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show b ≤ 1 by omega) with h | h
      · rw [h,mul_zero] at he; omega
      · rw [h,mul_one] at he; omega
    rw [he] at ho hq
    rcases le_total a b with hab | hba
    · exact split_odd hn hm hu hs a b ha hab ho hq
    · rw [mul_comm a b] at ho hq
      exact split_odd hn hm hu hs b a hb' hba ho hq
  have hp := totient_twice hq hprime (by omega) (by omega)
  rw [Nat.totient_prime hp] at hq
  exact ⟨q,hprime,hp,by omega,hb⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/333294
/-- It suffices for the square of the base to have nontrivial order dividing q.
The doubled triangular differences are products of positive factors below q. -/
lemma square_sep (c : ℤ) (n q p : ℕ) (hc : 1 < |c|) (hn : c.natAbs+1 < p)
    (hq : q.Prime) (hp : p.Prime) (hpq : p-1 ∣ 2*q ∨ (c : ZMod p)^(2*q) = 1) (hq2 : 2*n ≤ q+1) :
    Separates c n p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← Int.natCast_natAbs] at hc
  have avoid (a : ℤ) (ha : -1 ≤ a) (ha' : a ≤ 1) : (c : ZMod p) ≠ (a : ZMod p) := by
    intro he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  have h0 : (c : ZMod p) ≠ 0 := by simpa using avoid 0 (by decide) (by decide)
  have hsq : (c : ZMod p)^2 ≠ 1 := by
    intro hs
    rcases sq_eq_one_iff.mp hs with h | h
    · exact avoid 1 (by decide) (by decide) (by simpa using h)
    · exact avoid (-1) (by decide) (by decide) (by simpa using h)
  have ho : orderOf ((c : ZMod p)^2) = q := by
    have hh : ((c : ZMod p)^2)^q = 1 := by
      rw [← pow_mul]
      rcases hpq with ⟨r,hr⟩ | he
      · rw [hr,pow_mul,ZMod.pow_card_sub_one_eq_one h0,one_pow]
      · exact he
    exact ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hh)).resolve_left
      (fun he => hsq (orderOf_eq_one_iff.mp he))
  have hf : IsOfFinOrder ((c : ZMod p)^2) := orderOf_pos_iff.mp (by rw [ho]; exact hq.pos)
  have distinct (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
      ¬ a*(a-1)/2 ≡ b*(b-1)/2 [MOD q] := by
    intro he
    have he' := he.mul_right 2
    rw [Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd,
        Nat.div_mul_cancel (Nat.even_mul_pred_self b).two_dvd] at he'
    have hprod : b*(b-1) = a*(a-1)+(b-a)*(b+a-1) := by
      zify [show 1 ≤ b by omega, ha, hab.le, show 1 ≤ b+a by omega]
      ring
    rw [hprod, Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at he'
    rcases hq.dvd_mul.mp he' with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
  intro i hi j hj hne h
  obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  push_cast at he
  have hs := congrArg (fun x : ZMod p => x^2) he
  rw [pow_right_comm, pow_right_comm (c : ZMod p) (j*(j-1)/2)] at hs
  have hm := hf.pow_eq_pow_iff_modEq.mp hs
  rw [ho] at hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact distinct i j hi hlt hj' hm
  · exact distinct j i hj hgt hi' hm.symm

/-- Exact classification for the fixed base 256. -/
theorem characterize (n m : ℕ) (hn : 64 ≤ n) (hm : 0 < m) (hu : m+4 ≤ 8*n) :
    Separates 256 n m ↔ ∃ q : ℕ, q.Prime ∧ m.Prime ∧ m = 2*q+1 ∧ 2*n ≤ q+1 := by
  constructor
  · intro hs
    exact eighth_power (z := 2) hn hm hu (by rwa [show (2:ℤ)^8 = 256 by decide])
  rintro ⟨q,hq,hp,rfl,hb⟩
  have hh : 2*q+1 ≠ 255 := by
    intro he
    rw [he] at hp
    norm_num at hp
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  exact square_sep _ _ q _ (by decide) (by change 257 < 2*q+1; omega) hq hp
    (Or.inl (by rw [Nat.add_sub_cancel])) hb

/-- At the very next modulus, the conclusion can fail. -/
theorem sharp : Separates 256 64 (8*64-3) ∧ ¬ (((8*64-3 : ℕ)/2).Prime) := by
  change Separates 256 64 509 ∧ ¬ Nat.Prime 254
  refine ⟨square_sep 256 64 127 509 (by decide) (by decide) (by norm_num)
    (by norm_num) (Or.inr ?_) (by decide), by norm_num⟩
  let : Fact (Nat.Prime 509) := ⟨by norm_num⟩
  have hh := ZMod.pow_card_sub_one_eq_one (by decide : (2:ZMod 509) ≠ 0)
  rw [show (256:ℤ) = 2^8 by decide, Int.cast_pow, ← pow_mul,
    show 8*(2*127) = (509-1)*4 by decide, pow_mul]
  norm_num [hh]

/-- Replacing all eighth powers by all fourth powers would fail
inside the window. Here the order is exactly 64. -/
theorem fourth_power : Separates ((3:ℤ)^4) 64 257 ∧ ¬ (((257:ℕ)/2).Prime) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he : orderOf (((3:ℤ)^4) : ZMod 257) = 2^6 :=
    orderOf_eq_prime_pow (p := 2) (n := 5) (by decide +kernel) (by decide +kernel)
  exact ⟨prime_separates _ _ 6 (by rw [Int.cast_pow,he]; decide)
    (by rw [Int.cast_pow,he]),by norm_num⟩

/-- A common window for safe primes follows from any single eighth-power base. -/
lemma common_window {z : ℤ} (h : ∀ b : ℝ, 4 < b → ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, 4*n < m ∧ (m : ℝ) < b*n ∧ Separates (z^8) n m)
    (b : ℝ) (hb : 4 < b) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧
      4*n < 2*q+1 ∧ ((2*q+1 : ℕ) : ℝ) < b*n := by
  filter_upwards [h (min b 5) (lt_min hb (by norm_num)),eventually_ge_atTop 64] with n hh hn
  obtain ⟨m,hl,hu,hs⟩ := hh
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hm : (m:ℝ) < 5*n := hu.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hn')
  have hm' : m < 5*n := by exact_mod_cast hm
  obtain ⟨q,hq,hp,rfl,_⟩ := eighth_power hn (by omega) (by omega) hs
  exact ⟨q,hq,hp,hl,hu.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hn')⟩

/-- The factor 4 leaves room to start the window just after p/2.
The conclusion holds for every large p, even without primality. -/
theorem necessary {z : ℤ} (h : ∀ b : ℝ, 4 < b → ∀ᶠ n : ℕ in atTop,
    ∃ m : ℕ, 4*n < m ∧ (m : ℝ) < b*n ∧ Separates (z^8) n m) : H1 ∧ H2 := by
  constructor
  · intro N
    obtain ⟨B,hB⟩ := eventually_atTop.1 (common_window h 5 (by norm_num))
    obtain ⟨q,hq,hp,hl,_⟩ := hB (N+B+1) (by omega)
    exact ⟨q,by omega,hq,hp⟩
  intro r hr
  let b := 2+2*r
  have hb : 4 < b := by dsimp [b]; linarith
  obtain ⟨B,hB⟩ := eventually_atTop.1 (common_window h b hb)
  filter_upwards [eventually_ge_atTop (2*B),eventually_above b (4*r) (2*b)
    (by dsimp [b]; linarith)] with p hp hroom _ _
  obtain ⟨q,hq,hq',hl,hu⟩ := hB (p/2+1) (by omega)
  refine ⟨q,hq,hq',by omega,?_⟩
  have hv : 2*((p/2+1 : ℕ) : ℝ) ≤ p+2 := by exact_mod_cast (show 2*(p/2+1) ≤ p+2 by omega)
  have hw : 2*(q : ℝ)+1 < b*((p/2+1 : ℕ) : ℝ) := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ b by linarith),hw,hroom]

/-- Starting from one Sophie Germain prime above the cutoff, reuse the
current prime as the lower endpoint advances. A new prime is needed
only when the endpoint passes the current one. -/
lemma coverage (ha : H1) (hb : H2) (b : ℝ) (h : 4 < b) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧
      4*n < 2*q+1 ∧ ((2*q+1 : ℕ) : ℝ) < b*n := by
  let r := (b+4)/8
  have hr : 1 < r := by dsimp [r]; linarith
  have hroom : 4*r < b := by dsimp [r]; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb r hr)
  obtain ⟨p,hp,hp',hp''⟩ := ha N
  have step (k : ℕ) (hk : p ≤ k) :
      ∃ q : ℕ, q.Prime ∧ (2*q+1).Prime ∧ k ≤ q ∧ (q : ℝ) < r*k := by
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨p,hp',hp'',le_rfl,?_⟩
      have hpos : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
      simpa only [one_mul] using mul_lt_mul_of_pos_right hr hpos
    | succ k hk ih =>
      obtain ⟨q,hq,hq',hle,hu⟩ := ih
      have hm : r*(k : ℝ) ≤ r*((k+1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ k)) (by linarith)
      rcases eq_or_lt_of_le hle with he | hlt
      · subst q
        obtain ⟨a,ha',ha'',hl,hu'⟩ := hN k (by omega) hq hq'
        exact ⟨a,ha',ha'',hl,hu'.trans_le hm⟩
      · exact ⟨q,hq,hq',hlt,hu.trans_le hm⟩
  filter_upwards [eventually_ge_atTop p, eventually_above (4*r) b 1 hroom] with n hn hgap
  obtain ⟨q,hq,hq',hl,hu⟩ := step (2*n) (by omega)
  refine ⟨q,hq,hq',by omega,?_⟩
  push_cast at hu ⊢
  linarith only [hu,hgap]

theorem main : H1 → H2 → OMA.R_oeis_a392732_R2_H1_R1.H2 := by
  intro ha hb c hc b h
  filter_upwards [coverage ha hb b h,eventually_gt_atTop (c.natAbs+1)] with n hq hn
  obtain ⟨q,hq,hp,hl,hu⟩ := hq
  exact ⟨2*q+1,hl,hu,square_sep c n q _ hc (by omega) hq hp
    (Or.inl (by rw [Nat.add_sub_cancel])) (by omega)⟩

/-- A single fixed base controls the full upper-window problem. -/
theorem one_base (z : ℤ) (hz : 1 < |z^8|) : OMA.R_oeis_a392732_R2_H1_R1.H2 ↔
    ∀ b : ℝ, 4 < b → ∀ᶠ n : ℕ in atTop,
      ∃ m : ℕ, 4*n < m ∧ (m : ℝ) < b*n ∧ Separates (z^8) n m := by
  exact ⟨fun h => h _ hz, fun h => (necessary h).elim main⟩

theorem equivalent : OMA.R_oeis_a392732_R2_H1_R1.H2 ↔ H1 ∧ H2 :=
  ⟨fun h => necessary (h ((2:ℤ)^8) (by decide)), fun h => h.elim main⟩

/-- A uniform lower bound for a single eighth-power base, whenever
the set of positive separators is nonempty. -/
lemma lower (z : ℤ) (n : ℕ) (hn : 64 ≤ n) (hp : 0 < D (z^8) n) :
    4*n ≤ D (z^8) n + 1 := by
  by_cases hu : D (z^8) n + 4 ≤ 8*n
  · obtain ⟨q,_,_,he,hb⟩ := eighth_power hn hp hu (mem_D _ _ hp).2
    omega
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/619e85fe96eeed4bdee5c1412403236e8469e82c/reductions/oeis-a392732.R2.H1.R1.lean#L479-L499 (via LTS Wiki)
/-- For any fixed nontrivial eighth power the original limit, with no
extra lower-window assumption, is equivalent to the two prime statements. -/
theorem limit_iff (z : ℤ) (hz : 1 < |z^8|) :
    Tendsto (fun n : ℕ => (D (z^8) n : ℝ) / n) atTop (nhds 4) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    apply necessary (z := z)
    intro b hb
    let a := (b+4)/2
    have ha : 4 < a := by dsimp [a]; linarith
    have hab : a < b := by dsimp [a]; linarith
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (((tendsto_order.mp h).1 0 (by norm_num)).and ((tendsto_order.mp h).2 a ha))
    filter_upwards [eventually_ge_atTop (N+64),eventually_above a b a hab] with n hn hg
    obtain ⟨hp,hu⟩ := hN (n+1) (by omega)
    change (0 : ℝ) < (D (z^8) (n+1) : ℝ) / ((n+1 : ℕ) : ℝ) at hp
    change (D (z^8) (n+1) : ℝ) / ((n+1 : ℕ) : ℝ) < a at hu
    rw [lt_div_iff₀ (by positivity),zero_mul] at hp
    rw [div_lt_iff₀ (by positivity)] at hu
    have hd : 0 < D (z^8) (n+1) := by exact_mod_cast hp
    have hl := lower z (n+1) (by omega) hd
    refine ⟨D (z^8) (n+1),by omega,?_,?_⟩
    · push_cast at hu
      linarith
    · have hs := (mem_D _ _ hd).2
      intro i hi j hj
      exact hs i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
        (Finset.mem_Icc.mp hi).2.trans (by omega)⟩) j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.trans (by omega)⟩)
  intro h
  have hw := (equivalent.mpr h) _ hz
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 64,hw 5 (by norm_num),eventually_above a 4 1 ha]
      with n hn hs hgap
    obtain ⟨m,hl,_,hsep⟩ := hs
    have hmem : D (z^8) n ∈ {d : ℕ | 0 < d ∧ Separates (z^8) n d} :=
      Nat.sInf_mem ⟨m,by omega,hsep⟩
    have hh : 4*(n:ℝ) ≤ (D (z^8) n : ℝ)+1 := by exact_mod_cast lower z n hn hmem.1
    change a < (D (z^8) n : ℝ) / n
    rw [lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega))]
    linarith only [hh,hgap]
  · intro b hb
    filter_upwards [hw b hb,eventually_gt_atTop 0] with n hs hn
    obtain ⟨m,hl,hu,hsep⟩ := hs
    have hd : D (z^8) n ≤ m := Nat.sInf_le
      (show m ∈ {d : ℕ | 0 < d ∧ Separates (z^8) n d} from ⟨by omega,hsep⟩)
    exact (div_lt_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr hd).trans_lt hu)

/-- Full part (i) splits into the parent's order obstruction and the
two statements about Sophie Germain primes. -/
theorem full_iff : OMA.R_oeis_a392732_R2.H1 ↔
    OMA.R_oeis_a392732_R2_H1_R1.H1 ∧ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨necessary_orders h,equivalent.mp (necessary_window h)⟩
  · rintro ⟨ho,ha,hb⟩
    exact OMA.R_oeis_a392732_R2_H1_R1.main ho (main ha hb)

end OMA.R_oeis_a392732_R2_H1_R1_H2_R1
