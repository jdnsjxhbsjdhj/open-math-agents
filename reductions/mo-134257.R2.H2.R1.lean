import OMAReductions.R_mo_134257_R2

-- Reduction mo-134257.R2.H2.R1 of step mo-134257.R2.H2
-- Credit: @Coglizer
-- The fourth-index period lemmas are from the merged mo-134257.R1,
-- with the source permalink below. The remaining arguments use the
-- cofactor k to force the exponent on the smaller side and restrict
-- the size of each search. The square case uses cyclotomic estimates.

namespace OMA.R_mo_134257_R2_H2_R1

open OMA.S_mo_134257 (ppd)

/- At fixed k the three tests below are finite. For a prime p, either
2*r < k^2 or p divides k^k-1. For a proper power p^a the base is below k
and a is forced by p,k. The equation p^a = k*r+1 determines r and the
period at index four forces b. No upper bound on k is asserted. -/

/-- Prime on the smaller side. -/
def H1 : Prop := ∀ k p r b : ℕ, 0 < k → Even k → p.Prime → r.Prime → Odd p → Odd r →
    p = k*r+1 → (2*r < k^2 ∨ p ∣ k^k-1) → (6 ≤ k → p < k^(k/2)) →
    3 ≤ b → ((p^2+1)/2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) = 4*b →
    p < r^b → p ∣ r^b-1 →
    (∀ m : ℕ, m=3 ∨ m=4 ∨ m=6 ∨ m=8 → ppd p m = ppd (r^b) m) →
    ∃ m : ℕ, (m=5 ∨ m=7 ∨ m=9 ∨ m=10) ∧ ppd p m ≠ ppd (r^b) m

/-- Square on the larger side. Small exponents and exponents with
2φ(a) ≤ a+1 have already been excluded. -/
def H2 : Prop := ∀ k p r a : ℕ, 0 < k → Even k → p.Prime → r.Prime → Odd p → Odd r →
    p < k → orderOf (p : ZMod k) = a → a ∣ k.totient → a ≤ k/2 →
    Odd a → 7 ≤ a → a+1 < 2*a.totient → 3*r ≤ 2*p^a.totient →
    p^a = k*r+1 → p^a < r^2 → p ∣ r^2-1 →
    (∀ m : ℕ, m=3 ∨ m=4 ∨ m=6 ∨ m=8 → ppd (p^a) m = ppd (r^2) m) →
    ∃ m : ℕ, (m=5 ∨ m=7 ∨ m=9 ∨ m=10) ∧ ppd (p^a) m ≠ ppd (r^2) m

/-- Proper powers with b at least three. -/
def H3 : Prop := ∀ k p r a b : ℕ, 0 < k → Even k → p.Prime → r.Prime → Odd p → Odd r →
    p < k → orderOf (p : ZMod k) = a → a ∣ k.totient → 2 ≤ a → a ≤ k/2 →
    (b=3 → ¬6 ∣ a) → (Odd a → 3*r ≤ 2*p^a.totient ∧ a < b*a.totient) →
    p^a = k*r+1 → p^a < r^b → p ∣ r^b-1 →
    3 ≤ b → (((p^a)^2+1)/2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) = 4*b →
    (∀ m : ℕ, m=3 ∨ m=4 ∨ m=6 ∨ m=8 → ppd (p^a) m = ppd (r^b) m) →
    ∃ m : ℕ, (m=5 ∨ m=7 ∨ m=9 ∨ m=10) ∧ ppd (p^a) m ≠ ppd (r^b) m

namespace MO134257Gap
open OMA.S_mo_134257
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9f0ca6b3f642456d932df19048899356316b5697/reductions/mo-134257.R1.lean (via LTS Wiki)
private lemma half_spec {q : ℕ} (hq : Odd q) :
    2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 ∧ Odd ((q ^ 2 + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hq
  have h : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
  simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨trivial, ⟨_, rfl⟩⟩

private lemma ppd_order {q n s : ℕ} (hq : 0 < q) (hn : 0 < n) :
    s ∈ ppd q n ↔ s.Prime ∧ orderOf (q : ZMod s) = n := by
  have hd (i : ℕ) : s ∣ q ^ i - 1 ↔ (q : ZMod s) ^ i = 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq), ← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  change (_ ∧ _ ∧ _) ↔ _
  simp only [hd, orderOf_eq_iff hn]
  tauto

private lemma order_two_pow {M : Type*} [Monoid M] (x : M) (k : ℕ) :
    orderOf x = 2 ^ (k + 1) ↔ x ^ (2 ^ (k + 1)) = 1 ∧ x ^ (2 ^ k) ≠ 1 := by
  constructor
  · intro h
    obtain ⟨full, short⟩ := (orderOf_eq_iff (by positivity)).mp h
    exact ⟨full, short _ (by simp [pow_succ]) (by positivity)⟩
  · rintro ⟨full, short⟩
    exact orderOf_eq_prime_pow (p := 2) short full

private lemma four_factors {q s : ℕ} (hq : Odd q) :
    s ∈ ppd q 4 ↔ s ∈ ((q ^ 2 + 1) / 2).primeFactors := by
  have ⟨hh, ho⟩ := half_spec hq
  rw [ppd_order hq.pos (by decide), Nat.mem_primeFactors_of_ne_zero ho.pos.ne']
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  have criterion : orderOf (q : ZMod s) = 4 ↔
      (q : ZMod s) ^ 4 = 1 ∧ (q : ZMod s) ^ 2 ≠ 1 := order_two_pow _ 1
  rw [criterion]
  by_cases h2 : s = 2
  · subst s
    have hq1 : (q : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hq
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hq1, ho.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm h2)⟩
    have hf : s ∣ (q ^ 2 + 1) / 2 ↔ s ∣ q ^ 2 + 1 := by
      conv_rhs => rw [← hh]
      rw [hs.dvd_mul, or_iff_right (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h))]
    rw [hf, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      ← eq_neg_iff_add_eq_zero]
    constructor
    · rintro ⟨h4, hsq⟩
      exact (sq_eq_one_iff.mp (by simpa only [← pow_mul] using h4)).resolve_left hsq
    · intro h
      have hf' : (q : ZMod s) ^ 4 = ((q : ZMod s) ^ 2) ^ 2 := by rw [← pow_mul]
      exact ⟨by rw [hf', h]; norm_num, h ▸ ZMod.neg_one_ne_one⟩

private lemma supported_dvd {A x t : ℕ} (hA : Odd A) (ht : Odd t)
    (hdiv : A ∣ x ^ t + 1) (cover : ∀ s ∈ A.primeFactors, s ∣ x + 1) :
    A ∣ (x + 1) * t := by
  apply (Nat.factorization_le_iff_dvd hA.pos.ne' (mul_ne_zero (Nat.succ_ne_zero x) ht.pos.ne')).mp
  intro s
  by_cases hm : s ∈ A.primeFactors
  · have hs := Nat.prime_of_mem_primeFactors hm
    have : Fact s.Prime := ⟨hs⟩
    have hsodd : Odd s := hs.odd_of_ne_two (fun e => hA.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hm))
    have hx : ¬s ∣ x := fun hd => hs.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr (cover s hm))
    have hval := padicValNat.pow_add_pow (x := x) (y := 1) hsodd (cover s hm) hx ht
    have hle := (Nat.factorization_le_iff_dvd hA.pos.ne' (by positivity)).mpr hdiv s
    rw [Nat.factorization_mul (by omega : x + 1 ≠ 0) ht.pos.ne', Finsupp.add_apply]
    simp only [one_pow] at hval
    simpa only [Nat.factorization_def _ hs, hval] using hle
  · have hz : A.factorization s = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hm
    simp [hz]

private lemma growth {x n : ℕ} (hx : 6 ≤ x) (hn : 2 ≤ n) :
    2 * (x + 1) * n ≤ x ^ n := by
  induction n, hn using Nat.le_induction with
  | base => nlinarith [Nat.mul_le_mul_right x hx]
  | succ n hn ih =>
    have hstep : 2 * (x + 1) ≤ 2 * (x + 1) * n :=
      Nat.le_mul_of_pos_right _ (by omega)
    rw [pow_succ, Nat.mul_succ]
    nlinarith [Nat.mul_le_mul_left (x ^ n) (show 2 ≤ x by omega)]

/-- The least common multiple of the orders at the odd primes dividing the
quadratic factor of an odd power base is four times its exponent. -/
theorem period_pow {r n : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hn : 0 < n) :
    (((r ^ n) ^ 2 + 1) / 2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) = 4 * n := by
  let A := ((r ^ n) ^ 2 + 1) / 2
  let L := A.primeFactors.lcm (fun s => orderOf (r : ZMod s))
  change L = 4 * n
  have ⟨hA, hodd⟩ := half_spec (hr.pow (n := n))
  change 2 * A = (r ^ n) ^ 2 + 1 at hA
  change Odd A at hodd
  have hbase : 3 ≤ r ^ n := hr3.trans (le_self_pow (by omega) hn.ne')
  have hlarge : 1 < A := by nlinarith [Nat.mul_le_mul hbase hbase]
  have hpow (s : ℕ) (hs : s ∈ A.primeFactors) :
      (r : ZMod s) ^ (4 * n) = 1 ∧ (r : ZMod s) ^ (2 * n) ≠ 1 := by
    have horder := ((ppd_order (pow_pos hr.pos n) (by decide : 0 < 4)).mp
      ((four_factors (hr.pow (n := n))).mpr hs)).2
    rw [Nat.cast_pow] at horder
    have htest := (order_two_pow ((r : ZMod s) ^ n) 1).mp horder
    simpa only [← pow_mul, Nat.mul_comm n, Nat.reducePow, Nat.reduceAdd] using htest
  have hfull : L ∣ 4 * n :=
    Finset.lcm_dvd fun s hs => orderOf_dvd_iff_pow_eq_one.mpr (hpow s hs).1
  have hlocal {s : ℕ} (hs : s ∈ A.primeFactors) : (r : ZMod s) ^ L = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm hs)
  -- An even quotient would make r^(2*n) equal to one at a primitive prime.
  obtain ⟨t, ht⟩ := hfull
  have hot : Odd t := by
    by_contra h
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
    obtain ⟨s, hs, hd⟩ := Nat.exists_prime_and_dvd hlarge.ne'
    have hm := hs.mem_primeFactors hd hodd.pos.ne'
    have he : 2 * n = L * j := by rw [hj, Nat.mul_add] at ht; omega
    exact (hpow s hm).2 (by rw [he, pow_mul, hlocal hm, one_pow])
  have h4 : 4 ∣ L := by
    have hc : Nat.Coprime 4 t := (Nat.prime_two.coprime_iff_not_dvd.mpr hot.not_two_dvd_nat).pow_left 2
    exact hc.dvd_of_dvd_mul_right (ht ▸ dvd_mul_right 4 n)
  obtain ⟨d, hd⟩ := h4
  have hnt : n = d * t := by rw [hd, Nat.mul_assoc] at ht; omega
  have hdpos : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hnt; omega
  let x := r ^ (2 * d)
  have hx : 6 ≤ x := by
    have hd1 : r ≤ r ^ d := le_self_pow (by omega) hdpos.ne'
    change 6 ≤ r ^ (2 * d)
    rw [Nat.mul_comm, pow_mul]
    nlinarith [Nat.mul_le_mul (hr3.trans hd1) (hr3.trans hd1)]
  have hbig : 2 * A = x ^ t + 1 := by
    rw [hA, hnt]
    simp only [x, ← pow_mul]
    ring_nf
  have ha : A ∣ x ^ t + 1 := hbig ▸ dvd_mul_left A 2
  -- Since t is odd and r^(4*d) is one locally, every prime of A divides x+1.
  have hcover (s : ℕ) (hs : s ∈ A.primeFactors) : s ∣ x + 1 := by
    have htop := (Nat.dvd_of_mem_primeFactors hs).trans ha
    have hp : (r : ZMod s) ^ (4 * d) = 1 := hd ▸ hlocal hs
    obtain ⟨u, hu⟩ := hot
    have he : (2 * d) * t = (4 * d) * u + 2 * d := by rw [hu]; ring
    rw [← ZMod.natCast_eq_zero_iff] at htop ⊢
    dsimp only [x] at htop ⊢
    push_cast at htop ⊢
    rwa [← pow_mul, he, pow_add, pow_mul (r : ZMod s) (4 * d) u, hp, one_pow, one_mul] at htop
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos x) hot.pos) (supported_dvd hodd hot ha hcover)
  -- Lifting the exponent bounds A by (x+1)*t. Exponential growth forces t=1.
  have ht1 : t = 1 := by
    by_contra h
    have hgrowth := growth hx (show 2 ≤ t by have := hot.pos; omega)
    nlinarith
  simpa [ht1] using ht.symm

/-- Agreement at index four recovers the exponent of the partner from the
first prime power and the partner base alone. -/
theorem period_of_agreement {q r n : ℕ} (hq : Odd q) (hr : Odd r) (hr3 : 3 ≤ r) (hn : 0 < n)
    (same : ppd q 4 = ppd (r ^ n) 4) :
    ((q ^ 2 + 1) / 2).primeFactors.lcm (fun s => orderOf (r : ZMod s)) = 4 * n := by
  have hs : ((q ^ 2 + 1) / 2).primeFactors = (((r ^ n) ^ 2 + 1) / 2).primeFactors := by
    ext s
    rw [← four_factors hq, ← four_factors hr.pow, same]
  rw [hs]
  exact period_pow hr hr3 hn

/-- A singleton at index four rules out every nontrivial odd factor of the exponent. -/
lemma singleton_four_no_odd_factor {r b s t : ℕ} (hr : r.Prime) (hor : Odd r)
    (hb : 0 < b) (ht : 1 < t) (hot : Odd t) (htb : t ∣ b) (he : ppd (r^b) 4 = {s}) :
    False := by
  have hr3 : 3 ≤ r := by
    have h2 := hr.two_le
    have ho := hor.not_two_dvd_nat
    omega
  obtain ⟨d, rfl⟩ := htb
  have hd : 0 < d := Nat.pos_of_ne_zero fun hz => by simp [hz] at hb
  have hlt : d < t*d := by nlinarith
  have hdper := period_pow hor hr3 hd
  have hne : (ppd (r^d) 4).Nonempty := by
    by_contra hn
    have hem : (((r^d)^2 + 1)/2).primeFactors = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      exact hn ⟨z, (four_factors hor.pow).mpr hz⟩
    rw [hem, Finset.lcm_empty] at hdper
    omega
  have hsub : ppd (r^d) 4 ⊆ ppd (r^(t*d)) 4 := by
    intro z hz
    obtain ⟨hzp, hzo⟩ := (ppd_order (pow_pos hr.pos d) (by decide : 0 < 4)).mp hz
    have hcop : Nat.Coprime (orderOf ((r^d : ℕ) : ZMod z)) t := by
      rw [hzo]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hot.not_two_dvd_nat).pow_left 2
    apply (ppd_order (pow_pos hr.pos (t*d)) (by decide : 0 < 4)).mpr
    refine ⟨hzp, ?_⟩
    rw [Nat.mul_comm t d, pow_mul, Nat.cast_pow, hcop.orderOf_pow, hzo]
  have heq : ppd (r^d) 4 = ppd (r^(t*d)) 4 := by
    refine Set.Subset.antisymm hsub ?_
    obtain ⟨z, hz⟩ := hne
    have hz' := hsub hz
    rw [he, Set.mem_singleton_iff] at hz'
    rw [he, ← hz']
    exact Set.singleton_subset_iff.mpr hz
  have hper := period_of_agreement hor.pow hor hr3 hb heq
  omega

lemma safe_two {r b s ℓ : ℕ} (hr : r.Prime) (hor : Odd r) (hb : 0 < b)
    (hℓ : ℓ.Prime) (hoℓ : Odd ℓ) (hℓb : ℓ ∣ b) (he : ppd (r^b) 4 = {s}) : False :=
  singleton_four_no_odd_factor hr hor hb hℓ.one_lt hoℓ hℓb he

lemma safe_witness {r b ℓ : ℕ} (hr : r.Prime) (hor : Odd r) (hb : 0 < b)
    (hℓ : ℓ.Prime) (hoℓ : Odd ℓ) (hℓb : ℓ ∣ b) :
    ∃ s : ℕ, s ∈ ppd (r^b) 4 ∧ ℓ ∣ s-1 ∧ 4*ℓ ≤ s-1 := by
  let T := (((r^b)^2 + 1) / 2).primeFactors
  let o (s : ℕ) := orderOf (r : ZMod s)
  have hr3 : 3 ≤ r := by have := hr.two_le; have := hor.not_two_dvd_nat; omega
  have hperiod : T.lcm o = 4*b := period_pow hor hr3 hb
  have hd : ℓ ∣ T.lcm o := by
    rw [hperiod]
    exact dvd_mul_of_dvd_right hℓb 4
  obtain ⟨s, hs, hℓo⟩ := (hℓ.prime.dvd_finsetProd_iff o).mp (hd.trans (T.lcm_dvd_prod o))
  have hppd : s ∈ ppd (r^b) 4 := (four_factors hor.pow).mpr hs
  have hsp := hppd.1
  have : Fact s.Prime := ⟨hsp⟩
  have hfour := ((ppd_order (pow_pos hr.pos b) (by decide : 0 < 4)).mp hppd).2
  rw [Nat.cast_pow] at hfour
  have hnz : (r : ZMod s) ≠ 0 := by
    intro hz
    simp [hz, zero_pow hb.ne', orderOf_zero] at hfour
  have hs1 : o s ∣ s-1 := ZMod.orderOf_dvd_card_sub_one hnz
  have h4 : 4 ∣ o s := by
    rw [← hfour]
    exact orderOf_pow_dvd b
  have hcop : Nat.Coprime 4 ℓ :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hoℓ.not_two_dvd_nat).pow_left 2
  exact ⟨s, hppd, hℓo.trans hs1, Nat.le_of_dvd (Nat.sub_pos_of_lt hsp.one_lt)
    ((hcop.mul_dvd_of_dvd_of_dvd h4 hℓo).trans hs1)⟩

lemma gap_arithmetic {k m n l : ℕ} (hl : l.Prime) (ol : Odd l)
    (hm : 0 < m) (hn : 0 < n) (he : 2*(m*n*l+(m+n)) = k^2*l + 2*k) :
    2*l < k^2 := by
  have hpos := hl.pos
  have hsum : k < m+n := by
    by_contra! h
    have hc : 2*(m*n) < k^2 := by
      nlinarith [Nat.pow_le_pow_left h 2, Nat.mul_pos hm hm]
    have hg := Nat.mul_lt_mul_of_pos_right hc hpos
    nlinarith
  have hd : l ∣ 2*((m+n)-k) := by
    have he' : 2*(m+n)+2*m*n*l = k^2*l+2*k := by linarith
    rw [Nat.mul_sub, show 2*(m+n)-2*k = k^2*l-2*m*n*l by omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  have hn2 : ¬ l ∣ 2 := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h
    exact ol.not_two_dvd_nat (by rw [h2])
  have hd' := (hl.dvd_mul.mp hd).resolve_left hn2
  have hub := Nat.le_of_dvd (Nat.sub_pos_of_lt hsum) hd'
  have hmn : l ≤ m*n := by
    have hk : 0 < k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      rw [hk0] at he
      simp at he
      omega
    have haux : m+n ≤ m*n+1 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from hm)
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n from hn)
      nlinarith
    omega
  by_contra! hf
  nlinarith [Nat.mul_le_mul_right l (hf.trans (Nat.mul_le_mul_left 2 hmn))]

lemma split_gap {x s l k : ℕ} (hl : l.Prime) (ol : Odd l) (ox : Odd x)
    (hx : x = k*l+1) (hs : 1 < s) (hs1 : l ∣ s-1)
    (hd : s ∣ (x^2+1)/2) (hneq : (x^2+1)/2 ≠ s) :
    2*l < k^2 := by
  have hx2 : 2*((x^2+1)/2) = x^2+1 := by
    obtain ⟨j,hj⟩ : Odd (x^2) := ox.pow
    omega
  obtain ⟨t,ht⟩ := hd
  have ht1 : 1 < t := by
    have hpos : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < s*t)
    by_contra! h
    rw [show t = 1 by omega, mul_one] at ht
    contradiction
  have hlpos := hl.pos
  obtain ⟨m,hm⟩ := hs1
  have hs2 : s = m*l+1 := by rw [mul_comm]; omega
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < l*m)
  have ht2 : l ∣ t-1 := by
    have he : 2*(t-1) = k^2*l^2+2*k*l-2*m*l*t := by
      rw [ht,hs2,hx] at hx2
      have he' : 2*t+2*m*l*t = k^2*l^2+2*k*l+2 := by linarith
      rw [Nat.mul_sub]
      omega
    have hc : l ∣ 2*(t-1) := by
      rw [he,show k^2*l^2+2*k*l=(k^2*l+2*k)*l by ring,
        show 2*m*l*t = 2*m*t*l by ring]
      exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
    have hn2 : ¬ l ∣ 2 := by
      intro h
      have h2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h
      exact ol.not_two_dvd_nat (by rw [h2])
    exact (hl.dvd_mul.mp hc).resolve_left hn2
  obtain ⟨n,hn⟩ := ht2
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left (by omega : 0 < l*n)
  have ht3 : t = n*l+1 := by rw [mul_comm]; omega
  apply gap_arithmetic hl ol hm0 hn0
  apply Nat.eq_of_mul_eq_mul_left hlpos
  rw [ht,hs2,ht3,hx] at hx2
  linarith

/-- If agreement holds at four, any odd prime l dividing both the
exponent b and x-1 is limited by the size of its cofactor k. -/
theorem common_factor_bound {x r b l k : ℕ} (ox : Odd x)
    (hr : r.Prime) (hor : Odd r) (hb : 0 < b)
    (hl : l.Prime) (ol : Odd l) (hb' : l ∣ b) (hx : x = k*l+1)
    (same : ppd x 4 = ppd (r^b) 4) : 2*l < k^2 := by
  obtain ⟨s,hs,hd,_⟩ := safe_witness hr hor hb hl ol hb'
  have hs' : s ∈ ppd x 4 := same.symm ▸ hs
  apply split_gap hl ol ox hx hs.1.one_lt hd (Nat.dvd_of_mem_primeFactors ((four_factors ox).mp hs'))
  intro he
  apply safe_two hr hor hb hl ol hb' (s := s)
  rw [← same]
  ext t
  rw [four_factors ox, he, hs.1.primeFactors]
  simp

end MO134257Gap

open OMA.S_mo_134257

namespace MO134257Repunit

lemma ord_dvd {y s : ℕ} (hy : 1 < y) (k : ℕ) :
    s ∣ y ^ k - 1 ↔ orderOf (y : ZMod s) ∣ k := by
  have hk : 1 ≤ y ^ k := Nat.one_le_pow k y (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk, Nat.cast_one, Nat.cast_pow,
    sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

lemma mem_pow {y s : ℕ} (hy : 1 < y) (hs : s.Prime) {m : ℕ}
    (ho : orderOf (y : ZMod s) = m) : s ∈ ppd y m := by
  refine ⟨hs, (ord_dvd hy _).mpr (ho ▸ dvd_refl _), ?_⟩
  intro i hi hlt hd
  exact hlt.not_ge (ho ▸ Nat.le_of_dvd hi ((ord_dvd hy _).mp hd))

lemma order_pow2 {s n : ℕ} [Fact s.Prime] {x : ZMod s} (hs : s ≠ 2)
    (hn : n = 2 ∨ n = 4) (he : x ^ n = -1) : orderOf x = 2*n := by
  have hne : (-1:ZMod s) ≠ 1 := by
    intro h
    have hc : ((2:ℕ) : ZMod s) = 0 := by push_cast; linear_combination -h
    exact hs ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hc))
  have hd : orderOf x ∣ 2*n := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, he]
    norm_num
  have hnd : ¬ orderOf x ∣ n := by rw [orderOf_dvd_iff_pow_eq_one, he]; exact hne
  have hle : orderOf x ≤ 8 := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  generalize orderOf x = d at *
  rcases hn with rfl | rfl <;> interval_cases d <;> norm_num at *

lemma transfer {s n q r b : ℕ} [Fact s.Prime] (hs : s ≠ 2) (hq : 1 < q)
    (hr : 1 < r ^ b) (hb : Odd b) (hn : n = 2 ∨ n = 4)
    (h : ppd q (2*n) = ppd (r ^ b) (2*n)) (he : (r : ZMod s)^n = -1) :
    (q : ZMod s)^n = -1 := by
  have ho : ((r^b : ℕ) : ZMod s)^n = -1 := by
    rw [Nat.cast_pow, pow_right_comm, he, hb.neg_one_pow]
  have hm := mem_pow hr Fact.out (order_pow2 hs hn ho)
  rw [← h] at hm
  have hg := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hq _).mp hm.2.1)
  have hne : (q : ZMod s)^n ≠ 1 := by
    intro hq'
    exact hm.2.2 n (by omega) (by omega) ((ord_dvd hq _).mpr
      (orderOf_dvd_iff_pow_eq_one.mpr hq'))
  rw [mul_comm, pow_mul] at hg
  exact (sq_eq_one_iff.mp hg).resolve_left hne

lemma odd_prime_divisor {p : ℕ} (hp : 1 < p) (op : Odd p) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ∣ p ^ 2 + 1 := by
  obtain ⟨k, rfl⟩ := op
  obtain ⟨s, hs, hd⟩ := Nat.exists_prime_and_dvd
    (show 2*k^2+2*k+1 ≠ 1 by nlinarith)
  refine ⟨s,hs,?_,?_⟩
  · intro he
    rw [he] at hd
    omega
  · rw [show (2*k+1)^2+1 = 2*(2*k^2+2*k+1) by ring]
    exact dvd_mul_of_dvd_right hd _

lemma three_odd {p b : ℕ} (hp : 1 < p) (op : Odd p) (hb : 0 < b)
    (h : ppd (p^3) 4 = ppd ((p^2+p+1)^b) 4) : Odd b := by
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor hp op
  let : Fact s.Prime := ⟨hs⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
  have hp2 : (p : ZMod s)^2 = -1 := by linear_combination hd
  have hp4 : (p : ZMod s)^4 = 1 := by
    rw [show 4 = 2*2 by rfl, pow_mul, hp2]; norm_num
  have hp6 : ((p^3 : ℕ) : ZMod s)^2 = -1 := by
    rw [Nat.cast_pow, pow_right_comm, hp2]; norm_num
  have hm := mem_pow (one_lt_pow₀ hp (by decide : (3:ℕ) ≠ 0)) hs
    (order_pow2 hs2 (Or.inl rfl) hp6)
  change s ∈ ppd (p^3) 4 at hm
  rw [h] at hm
  rcases Nat.even_or_odd b with ⟨k,hk⟩|hodd
  · exfalso
    apply hm.2.2 2 (by decide) (by decide)
    rw [ord_dvd (one_lt_pow₀ (by omega : 1 < p^2+p+1) hb.ne'), orderOf_dvd_iff_pow_eq_one]
    push_cast
    rw [hp2, show (-1:ZMod s) + p + 1 = p by ring, hk, ← two_mul,
      ← pow_mul, show 2*k*2 = 4*k by ring, pow_mul, hp4, one_pow]
  · exact hodd

lemma only_five_thirteen {n : ℕ} (hn : 0 < n)
    (h : ∀ s : ℕ, s.Prime → s ∣ n → s ∣ 65) : ∃ c d : ℕ, n = 5^c * 13^d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · exact ⟨0,0,by simp [he]⟩
    obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd he
    have hd' := h s hs hd
    obtain ⟨k,hk⟩ := hd
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hk; omega)
    have hlt : k < n := by rw [hk]; exact (lt_mul_iff_one_lt_left hkpos).mpr hs.one_lt
    obtain ⟨c,d,he'⟩ := ih k hlt hkpos (fun t ht hdt => h t ht (dvd_trans hdt
      (by rw [hk]; exact dvd_mul_left _ _)))
    rcases hs.dvd_mul.mp (show s ∣ 5*13 from hd') with h5|h13
    · have hs5 := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 5)).mp h5
      exact ⟨c+1,d,by rw [hk, hs5, he']; ring⟩
    · have hs13 := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 13)).mp h13
      exact ⟨c,d+1,by rw [hk, hs13, he']; ring⟩

lemma three_smooth {p b : ℕ} (hp : 1 < p) (op : Odd p) (hb : 0 < b)
    (h : ppd (p^3) 4 = ppd ((p^2+p+1)^b) 4) :
    ∃ c d : ℕ, (p+1)^2 + 1 = 5^c * 13^d := by
  apply only_five_thirteen (by positivity)
  intro s hs hd
  let : Fact s.Prime := ⟨hs⟩
  have hs2 : s ≠ 2 := by
    rintro rfl
    obtain ⟨k,rfl⟩ := op
    rw [show (2*k+1+1)^2+1 = 2*(2*k^2 + 4*k + 2)+1 by ring] at hd
    omega
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  have he : ((p^2+p+1:ℕ) : ZMod s)^2 = -1 := by
    push_cast
    linear_combination ((p:ZMod s)^2+1) * hd
  have hq := transfer hs2 (one_lt_pow₀ hp (by decide : (3:ℕ) ≠ 0))
    (one_lt_pow₀ (by omega : 1 < p^2+p+1) hb.ne') (three_odd hp op hb h) (Or.inl rfl) h he
  push_cast at hq
  have hl : 8 * (p : ZMod s) + 9 = 0 := by
    linear_combination hq - ((p : ZMod s)^4 - 2*p^3 + 2*p^2 - 4) * hd
  linear_combination 64 * hd - (8*(p:ZMod s)+7) * hl

lemma three_candidates {s : ℕ} (hs : s.Prime) (hs2 : s ≠ 2)
    {x : ZMod s} (h : (x^3)^4 = -1) (hr : (x^2+x+1)^4 = -1) :
    s = 97 ∨ s = 193 := by
  have hd : s ∣ 748840 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination
      (80528 - 991078*x - 2532804*x^2 - 3651864*x^3 - 3391168*x^4 - 2192109*x^5
        - 891092*x^6 - 211653*x^7)*h +
      (334156 - 172773*x - 58832*x^2 + 134213*x^3 - 70980*x^4 + 5701*x^5 -
        14352*x^6 + 65051*x^7 - 30716*x^8 - 102341*x^9 + 44480*x^10 + 211653*x^11)*hr
  change s ∣ 2^3 * (5 * (97 * 193)) at hd
  rcases hs.dvd_mul.mp hd with h2|h'
  · exact (hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow h2))).elim
  rcases hs.dvd_mul.mp h' with h5|h''
  · have hs5 := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 5)).mp h5
    subst s
    exact ((by decide : ∀ w : ZMod 5, w^4 ≠ -1) _ hr).elim
  exact (hs.dvd_mul.mp h'').imp
    (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 97)).mp
    (Nat.prime_dvd_prime_iff_eq hs (by norm_num : Nat.Prime 193)).mp

lemma three_test {s p c d : ℕ} {j : ℕ} {x : ZMod s}
    (H : ((p:ZMod s)^3)^4 = -1)
    (R : ((p:ZMod s)^2+p+1)^4 = -1)
    (ht : (p+1)^2+1=5^c*13^d) (hc : (c+d)%4 = 0 ∨ (c+d)%4 = 3)
    (hx5 : (5:ZMod s)^j = x) (hx13 : (13:ZMod s)^j = x) (hx4 : x^4=1)
    (hcheck : ∀ z : ZMod s, (z^3)^4 = -1 → (z^2+z+1)^4 = -1 →
      ((z+1)^2+1)^j ≠ 1 ∧ ((z+1)^2+1)^j ≠ x^3) : False := by
  have he' := congrArg (Nat.cast : ℕ → ZMod s) ht
  push_cast at he'
  have he : (((p:ZMod s)+1)^2+1)^j = x^((c+d)%4) := by
    rw [he', mul_pow, pow_right_comm _ c, pow_right_comm _ d, hx5, hx13, ← pow_add]
    conv => lhs; rw [← Nat.mod_add_div (c+d) 4, pow_add, pow_mul, hx4, one_pow, mul_one]
  obtain ⟨h1,h3⟩ := hcheck _ H R
  rcases hc with h|h
  · rw [h,pow_zero] at he
    exact h1 he
  · rw [h] at he
    exact h3 he

lemma sixth_prime {p : ℕ} (hp : 3 ≤ p) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ∣ p^2-p+1 := by
  have hsq : p ≤ p^2 := by nlinarith
  let t := p^2-p+1
  have hgt : 3 < t := by
    dsimp [t]
    have : p+6 ≤ p^2 := by nlinarith
    omega
  have h2 (s : ℕ) (hd : s ∣ t) : s ≠ 2 := by
    rintro rfl
    dsimp [t] at hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at hd
    exact (by decide : ∀ x : ZMod 2, x^2-x+1 ≠ 0) _ hd
  by_cases hd : 3 ∣ t
  · obtain ⟨k,hk⟩ := hd
    obtain ⟨s,hs,hds⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hdt : s ∣ t := hk.symm ▸ dvd_mul_of_dvd_right hds 3
    refine ⟨s,hs,h2 _ hdt,?_,hdt⟩
    rintro rfl
    have h9 : 9 ∣ t := by rw [hk]; exact Nat.mul_dvd_mul (dvd_refl 3) hds
    dsimp [t] at h9
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at h9
    exact (by decide : ∀ x : ZMod 9, x^2-x+1 ≠ 0) _ h9
  · obtain ⟨s,hs,hds⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    exact ⟨s,hs,h2 _ hds,fun h => hd (h ▸ hds), hds⟩

lemma rep_six {p r a b : ℕ} (hp : 3 ≤ p) (hr : 1 < r) (hb : 0 < b)
    (ha : ¬ 2 ∣ a) (ha' : ¬ 3 ∣ a) (hh : p^a+r=p*r+1) :
    ppd (p^a) 6 ≠ ppd (r^b) 6 := by
  obtain ⟨s,hs,hs2,hs3,hd⟩ := sixth_prime hp
  let : Fact s.Prime := ⟨hs⟩
  have hsq : p ≤ p^2 := by nlinarith
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at hd
  have h3 : (p : ZMod s)^3 = -1 := by linear_combination ((p:ZMod s)+1)*hd
  have h6 : (p : ZMod s)^6 = 1 := by rw [show 6 = 3*2 by rfl, pow_mul, h3]; norm_num
  have h2ne : (p : ZMod s)^2 ≠ 1 := by
    intro he
    have h2 : (p : ZMod s) = 2 := by linear_combination he - hd
    have h0 : ((3:ℕ):ZMod s) = 0 := by
      push_cast
      linear_combination he - ((p:ZMod s)+2)*h2
    exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have h3ne : (p : ZMod s)^3 ≠ 1 := by
    intro he
    have h0 : ((2:ℕ):ZMod s) = 0 := by push_cast; linear_combination h3 - he
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have ho : orderOf (p : ZMod s) = 6 := by
    have hd6 := orderOf_dvd_iff_pow_eq_one.mpr h6
    rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one] at h2ne h3ne
    have hle := Nat.le_of_dvd (by decide) hd6
    generalize orderOf (p : ZMod s) = d at hd6 h2ne h3ne hle ⊢
    interval_cases d <;> norm_num at *
  have hcop : (orderOf (p : ZMod s)).Coprime a := by
    rw [ho, show 6 = 2*3 by rfl, Nat.coprime_mul_iff_left]
    exact ⟨Nat.prime_two.coprime_iff_not_dvd.mpr ha, Nat.prime_three.coprime_iff_not_dvd.mpr ha'⟩
  have hpord : orderOf ((p^a:ℕ) : ZMod s) = 6 := by rw [Nat.cast_pow, hcop.orderOf_pow, ho]
  have hm := mem_pow (one_lt_pow₀ (by omega : 1 < p) (by omega : a ≠ 0)) hs hpord
  have hh' := congrArg (Nat.cast : ℕ → ZMod s) hh
  push_cast at hh'
  have hn : (p : ZMod s)-1 ≠ 0 := by
    intro he
    exact h2ne (by rw [sub_eq_zero.mp he, one_pow])
  have hrc : (r : ZMod s)^3 = 1 := by
    rw [← pow_mod_orderOf, ho] at hh'
    rcases show a%6 = 1 ∨ a%6 = 5 by omega with h|h
    · have hr1 : (r:ZMod s) = 1 := by
        apply mul_left_cancel₀ hn
        rw [h, pow_one] at hh'
        linear_combination -hh'
      rw [hr1,one_pow]
    · have hr2 : (r:ZMod s) = (p:ZMod s)^2 := by
        apply mul_left_cancel₀ hn
        rw [h] at hh'
        linear_combination -hh' + ((p:ZMod s)^2-1)*h3
      rw [hr2, pow_right_comm, h3]; norm_num
  intro heq
  rw [heq] at hm
  apply hm.2.2 3 (by decide) (by decide)
  rw [ord_dvd (one_lt_pow₀ hr hb.ne'), orderOf_dvd_iff_pow_eq_one, Nat.cast_pow,
    pow_right_comm, hrc, one_pow]

end MO134257Repunit

namespace MO134257Cofactor
open OMA.S_mo_134257 MO134257Repunit MO134257Gap

lemma three_mod' {p c d : ℕ} (hp : 1 < p) (hn : ¬ 3 ∣ p) (op : Odd p)
    (hr : (p^2+p+1).Prime) (ht : (p+1)^2+1=5^c*13^d) :
    (c+d)%4 = 0 ∨ (c+d)%4 = 3 := by
  have h3 : p % 3 = 2 := by
    have h3p : p % 3 ≠ 0 := by
      exact fun h => hn (Nat.dvd_of_mod_eq_zero h)
    have h3r : p % 3 ≠ 1 := by
      intro hp1
      have hd : 3 ∣ p^2+p+1 := Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod, Nat.add_mod (p^2) p, Nat.pow_mod, hp1])
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
      nlinarith
    omega
  have hmod : 2^c % 3 = 1 := by
    have H := congrArg (· % 3) ht
    rw [Nat.add_mod, Nat.pow_mod, Nat.add_mod p 1, h3, Nat.mul_mod, Nat.pow_mod 5, Nat.pow_mod 13] at H
    norm_num at H
    exact H.symm
  have hev : Even c := by
    rcases Nat.even_or_odd c with h|⟨k,hk⟩
    · exact h
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod] at hmod
    norm_num at hmod
  have h16 : ((13:ZMod 16) ^ (c+d)) = 1 ∨ ((13:ZMod 16) ^ (c+d)) = 5 := by
    have He : (5:ZMod 16)^c = 13^c := by
      obtain ⟨k,hk⟩ := hev
      rw [hk, ← two_mul, pow_mul, pow_mul, show (5:ZMod 16)^2 = 13^2 by decide]
    have ht' := congrArg (Nat.cast : ℕ → ZMod 16) ht
    push_cast at ht'
    rw [He, ← pow_add] at ht'
    rw [← ht']
    obtain ⟨k,hk⟩ := op
    rw [hk]
    push_cast
    exact (by decide : ∀ z : ZMod 16, (2*z+1+1)^2+1=1 ∨ (2*z+1+1)^2+1=5) k
  have hq : (13 : ZMod 16)^(c+d) = 13^((c+d)%4) := by
    conv => lhs; rw [← Nat.mod_add_div (c+d) 4, pow_add, pow_mul, show (13:ZMod 16)^4=1 by decide,
      one_pow, mul_one]
  rw [hq] at h16
  have hle : (c+d)%4 < 4 := Nat.mod_lt _ (by decide)
  generalize (c+d)%4 = m at *
  interval_cases m <;> revert h16 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem rep_three' {p b : ℕ} (hp : 1 < p) (h3p : 3 ∣ p → ∃ e : ℕ, p=3^e) (op : Odd p) (hr : (p^2+p+1).Prime)
    (hb : 0 < b) (h4 : ppd (p^3) 4 = ppd ((p^2+p+1)^b) 4)
    (h8 : ppd (p^3) 8 = ppd ((p^2+p+1)^b) 8) : False := by
  obtain ⟨c,d,ht⟩ := three_smooth hp op hb h4
  have hor : Odd (p^2+p+1) := (op.pow.add_odd op).add_odd (by decide)
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor
    (one_lt_pow₀ hr.one_lt (by decide : (2:ℕ) ≠ 0)) hor.pow
  have he : ((p^2+p+1 : ℕ) : ZMod s)^4 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hd
    rw [show 4 = 2*2 by rfl, pow_mul]
    linear_combination hd
  have hq : ((p^3:ℕ) : ZMod s)^4 = -1 := by
    let : Fact s.Prime := ⟨hs⟩
    exact transfer hs2 (one_lt_pow₀ hp (by decide : (3:ℕ) ≠ 0))
      (one_lt_pow₀ hr.one_lt hb.ne') (three_odd hp op hb h4) (Or.inr rfl) h8 he
  push_cast at hq he
  by_cases hdiv : 3 ∣ p
  · obtain ⟨e,rfl⟩ := h3p hdiv
    have hoe : Odd e := by
      rcases Nat.even_or_odd e with ⟨j,hj⟩|ho
      · exfalso
        rw [hj, ← two_mul, Nat.mul_comm, pow_mul] at hp hr
        have hj1 : 1 < (3:ℕ)^j := by
          by_contra! h
          exact hp.not_ge (by simpa using Nat.pow_le_pow_left h 2)
        let t := 3^j
        have ht1 : t < t^2 := by dsimp [t]; nlinarith
        have hf : (t^2)^2+t^2+1 = (t^2-t+1)*(t^2+t+1) := by
          rw [Nat.add_mul, Nat.sub_mul]
          have hle : t*(t^2+t+1) ≤ t^2*(t^2+t+1) := Nat.mul_le_mul_right _ ht1.le
          have H : (t^2)^2+t^2+1+t*(t^2+t+1) = t^2*(t^2+t+1)+1*(t^2+t+1) := by ring
          omega
        have hu := hr.eq_one_or_self_of_dvd _ (show t^2-t+1 ∣ (t^2)^2+t^2+1 from ⟨_,hf⟩)
        change t^2-t+1 = 1 ∨ t^2-t+1 = (t^2)^2+t^2+1 at hu
        omega
      · exact ho
    push_cast at hq he
    have hq' : ((3:ZMod s)^24)^e = 1 := by
      rw [pow_right_comm, show 24 = 3*4*2 by rfl, pow_mul, pow_mul, hq]
      norm_num
    rcases three_candidates hs hs2 hq he with rfl|rfl
    · rw [show (3:ZMod 97)^24 = -1 by decide, hoe.neg_one_pow] at hq'
      exact (by decide : (-1:ZMod 97) ≠ 1) hq'
    · rw [show (3:ZMod 193)^24 = -1 by decide, hoe.neg_one_pow] at hq'
      exact (by decide : (-1:ZMod 193) ≠ 1) hq'
  have hc := three_mod' hp hdiv op hr ht
  rcases three_candidates hs hs2 hq he with rfl|rfl
  · exact three_test (j:=24) (x:=22) hq he ht hc (by decide) (by decide) (by decide) (by decide)
  · exact three_test (j:=48) (x:=112) hq he ht hc (by decide) (by decide) (by decide) (by decide)

/-- No prime repunit r = (p^a - 1) / (p - 1) can be a partner base,
for any positive power of r. -/
theorem power_repunit {p r a b : ℕ} (hp : 1 < p) (h3p : 3 ∣ p → ∃ e : ℕ, p=3^e) (hr : r.Prime)
    (op : Odd p) (ho : Odd r) (hb : 0 < b) (hh : p^a+r=p*r+1) :
    ¬ ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m := by
  intro he
  have hp1 := hp
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := op; omega
  have hx : p^a-1=(p-1)*r := by rw [Nat.sub_mul,one_mul]; omega
  have h2 : ¬ 2 ∣ a := by
    intro h
    have hd := Nat.pow_sub_one_dvd_pow_sub_one p h
    rw [hx,show p^2-1=(p-1)*(p+1) by
      rw [Nat.sub_mul,one_mul,show p*(p+1)=p^2+p by ring]; omega] at hd
    have h2 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p-1) hd
    have hh2 := (hr.eq_one_or_self_of_dvd _ h2).resolve_left (by omega)
    obtain ⟨j,hj⟩ := op
    obtain ⟨k,hk⟩ := ho
    omega
  by_cases h3 : 3 ∣ a
  · have hd := Nat.pow_sub_one_dvd_pow_sub_one p h3
    have heq : p^3-1=(p-1)*(p^2+p+1) := by
      rw [Nat.sub_mul,one_mul,show p*(p^2+p+1)=p^3+p^2+p by ring]
      omega
    rw [hx,heq] at hd
    have h3d := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<p-1) hd
    have hr3 := (hr.eq_one_or_self_of_dvd _ h3d).resolve_left (by omega)
    subst r
    have hq : p^a=p^3 := by nlinarith
    rw [hq] at he
    exact rep_three' hp h3p op hr hb (he 4 (by decide)) (he 8 (by decide))
  · exact rep_six hp3 hr.one_lt hb h2 h3 hh (he 6 (by decide))

lemma transfer_exponent {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (_ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1) (h : p ∣ r^b-1)
    (same : ppd (p^a) 4 = ppd (r^b) 4) (hg : k^2 ≤ 2*r) : p ∣ r^k-1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ r ∣ b := fun hd => hg.not_gt (common_factor_bound op.pow hr orr hb hr orr hd he same)
  have hdb := (ord_dvd hr.one_lt b).mp h
  have hc := (hr.coprime_iff_not_dvd.mpr (fun he' => hn (he'.trans hdb))).symm
  have hnz : (r:ZMod p) ≠ 0 := by
    intro hz
    rw [orderOf_dvd_iff_pow_eq_one,hz,zero_pow hb.ne'] at hdb
    exact zero_ne_one hdb
  have hpa : p-1 ∣ k*r := by
    have hd := Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd a)
    rwa [pow_one, he, Nat.add_sub_cancel] at hd
  exact (ord_dvd hr.one_lt k).mpr
    (hc.dvd_of_dvd_mul_right ((ZMod.orderOf_dvd_card_sub_one hnz).trans hpa))

lemma even_cofactor {p r a k : ℕ} (op : Odd p) (orr : Odd r) (he : p^a = k*r+1) :
    Even k := by
  have hodd : Odd (p^a) := op.pow
  obtain ⟨t,ht⟩ := hodd
  have heven : Even (k*r) := ⟨t,by omega⟩
  exact (Nat.even_mul.mp heven).resolve_right (Nat.not_even_iff_odd.mpr orr)

lemma cofactor_bound {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1) (h : p ∣ r^b-1)
    (same : ppd (p^a) 4 = ppd (r^b) 4) (hg : k^2 ≤ 2*r) : p ∣ k^k-1 := by
  have hk : 0 < k := Nat.pos_of_mul_pos_right
    (by have := one_lt_pow₀ hp.one_lt ha.ne'; omega : 0 < k*r)
  have hd := transfer_exponent hp hr op orr ha hb he h same hg
  rw [ord_dvd hr.one_lt, orderOf_dvd_iff_pow_eq_one] at hd
  have he' := congrArg (Nat.cast : ℕ → ZMod p) he
  push_cast at he'
  rw [ZMod.natCast_self,zero_pow ha.ne'] at he'
  have he1 : (k:ZMod p)*r = -1 := by linear_combination -he'
  have hpow := congrArg (fun t : ZMod p => t^k) he1
  simp only [mul_pow, hd, mul_one, (even_cofactor op orr he).neg_pow, one_pow] at hpow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow k k hk),
    Nat.cast_one, Nat.cast_pow, sub_eq_zero]
  exact hpow

/-- Agreement forces a to be the *first* exponent giving 1 modulo k. -/
theorem exact_order {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1)
    (same : ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m) :
    orderOf (p:ZMod k) = a := by
  let d := orderOf (p:ZMod k)
  have hd : d ∣ a := (ord_dvd hp.one_lt a).mp (by rw [he,Nat.add_sub_cancel]; exact dvd_mul_right _ _)
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd ha
  have hkl : k ∣ p^d-1 := (ord_dvd hp.one_lt d).mpr dvd_rfl
  have hx1 := one_lt_pow₀ hp.one_lt hdp.ne'
  have hkle := Nat.le_of_dvd (Nat.sub_pos_of_lt hx1) hkl
  change d = a
  by_contra hn
  obtain ⟨t,ht⟩ := hd
  have ht2 : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hsq : (p^d)^2 ≤ p^a := by
    rw [← pow_mul,ht]
    exact Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left _ ht2)
  have hlarge : p^d-1 < r := by
    by_contra! h
    have hlow : k*r ≤ (p^d-1)^2 := by rw [sq]; exact Nat.mul_le_mul hkle h
    rw [show p^d = (p^d-1)+1 by omega] at hsq
    have hpos : 0 < p^d-1 := Nat.sub_pos_of_lt hx1
    nlinarith only [hpos, hlow, hsq, he]
  have hrc := (hr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hx1) hlarge)).symm
  have hdiv := Nat.pow_sub_one_dvd_pow_sub_one p (show d ∣ a from ⟨t,ht⟩)
  rw [he, Nat.add_sub_cancel] at hdiv
  have hk := Nat.dvd_antisymm hkl (hrc.dvd_of_dvd_mul_right hdiv)
  have ht3 : 3 ∣ p^d → ∃ e : ℕ, p^d = 3^e := by
    intro h
    have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    exact ⟨d, by rw [hp3]⟩
  have he' : (p^d)^t + r = p^d*r + 1 := by
    rw [← pow_mul, ← ht,he]
    have hh : p^d = k+1 := by rw [hk, Nat.sub_add_cancel hx1.le]
    rw [hh]; ring
  apply power_repunit hx1 ht3 hr op.pow orr hb he'
  rw [← pow_mul, ← ht]
  exact same

theorem exponent_bound {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1)
    (same : ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m) :
    a ∣ k.totient ∧ a ≤ k/2 := by
  have hk : 0 < k := Nat.pos_of_mul_pos_right
    (by have := one_lt_pow₀ hp.one_lt ha.ne'; omega : 0 < k*r)
  have hc : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hz : p ∣ k*r+1 := he ▸ dvd_pow_self _ ha.ne'
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd r)).mpr hz)
  have hd : a ∣ k.totient := by
    rw [← exact_order hp hr op orr ha hb he same, ← ord_dvd hp.one_lt]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).mp (Nat.ModEq.pow_totient hc).symm
  refine ⟨hd,(Nat.le_of_dvd (Nat.totient_pos.mpr hk) hd).trans ?_⟩
  have even_phi (j : ℕ) (hj : Even j) (hj0 : 0 < j) : 2*j.totient ≤ j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain ⟨i,hi⟩ := hj
      rw [hi, ← two_mul] at hj0 ⊢
      rcases Nat.even_or_odd i with h|h
      · rw [Nat.totient_two_mul_of_even h]
        exact Nat.mul_le_mul_left 2 (ih i (by omega) h (by omega))
      · rw [Nat.totient_two_mul_of_odd h]
        exact Nat.mul_le_mul_left 2 (Nat.totient_le _)
  have := even_phi k (even_cofactor op orr he) hk
  omega

/-- In the nonprime case the base is below k. -/
lemma base_lt_cofactor {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 2 ≤ a) (hb : 0 < b) (he : p^a = k*r+1)
    (same : ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m) :
    p < k := by
  by_contra! hh
  have hpa := Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd a)
  rw [pow_one,he,Nat.add_sub_cancel] at hpa
  have hsq := Nat.pow_le_pow_right hp.pos ha
  have hpr : p-1 < r := by
    by_contra! h
    have := Nat.mul_le_mul hh h
    rw [Nat.mul_sub, mul_one] at this
    have hle : p ≤ p*p := Nat.le_mul_of_pos_left _ hp.pos
    rw [sq] at hsq
    have := hp.two_le
    omega
  have hp' := hp.one_lt
  have hrc := (hr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp') hpr)).symm
  have hdiv := hrc.dvd_of_dvd_mul_right hpa
  have hk : 0 < k := Nat.pos_of_mul_pos_right (by nlinarith : 0 < k*r)
  have hlow := Nat.le_of_dvd hk hdiv
  have hne : k ≠ p := fun heq => (Nat.not_even_iff_odd.mpr op)
    (heq ▸ even_cofactor op orr he)
  have heq : k = p-1 := by omega
  have hdiv' : k ∣ p^1-1 := by rw [heq, pow_one]
  rw [ord_dvd hp.one_lt, exact_order hp hr op orr (by omega) hb he same] at hdiv'
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiv'
  omega

/-- For any odd prime power satisfying the three support equalities, once
k ≥ 6 the power itself is strictly below k^(k/2). -/
theorem uniform_bound {p r a b k : ℕ} (hp : p.Prime) (hr : r.Prime) (op : Odd p)
    (orr : Odd r) (ha : 0 < a) (hb : 0 < b) (he : p^a = k*r+1) (h : p ∣ r^b-1)
    (same : ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m)
    (hk : 6 ≤ k) : p^a < k^(k/2) := by
  by_cases ha2 : 2 ≤ a
  · have hpk := base_lt_cofactor hp hr op orr ha2 hb he same
    have hab := (exponent_bound hp hr op orr ha hb he same).2
    exact (Nat.pow_lt_pow_left hpk ha.ne').trans_le (Nat.pow_le_pow_right (by omega) hab)
  have ha1 : a = 1 := by omega
  subst a
  rw [pow_one] at he ⊢
  by_cases hg : k^2 ≤ 2*r
  · have hd := cofactor_bound hp hr op orr (by decide : 0 < 1) hb
      (by rwa [pow_one] : p^1=k*r+1) h (same 4 (by decide)) hg
    have hev := even_cofactor op orr (by rwa [pow_one] : p^1=k*r+1)
    have he2 : (k/2)*2 = k := Nat.div_mul_cancel hev.two_dvd
    let t := k^(k/2)
    have ht : 1 < t := one_lt_pow₀ (by omega : 1 < k) (by omega : k/2 ≠ 0)
    have hf : k^k-1 = (t-1)*(t+1) := by
      have hsq : t^2 = k^k := by dsimp [t]; rw [← pow_mul, he2]
      rw [← hsq, Nat.sub_mul, one_mul, show t*(t+1)=t^2+t by ring]
      omega
    rw [hf] at hd
    change p < t
    rcases hp.dvd_mul.mp hd with hm|hm
    · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt ht) hm
      omega
    · obtain ⟨u,hu⟩ := hm
      have hu1 : 2 ≤ u := by
        by_contra! hlt
        interval_cases u
        · omega
        · rw [mul_one,he] at hu
          have hkr : k^(k/2-1) = r := by
            apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k/2)]
            change k^(k/2)+1 = k*r+1 at hu
            omega
          exact orr.not_two_dvd_nat (hkr ▸ hev.two_dvd.trans
            (dvd_pow_self _ (by omega : k/2-1 ≠ 0)))
      have hle := Nat.mul_le_mul_left p hu1
      have := hp.two_le
      omega
  · have hlt := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hg) (by omega : 0 < k)
    have hr' := hr.two_le
    have hlt' : p < k^3 := by nlinarith
    exact hlt'.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
end MO134257Cofactor

namespace MO134257Repunit

theorem prime_repunit {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (op : Odd p) (ho : Odd r) (hb : 0 < b) (hh : p^a+r=p*r+1) :
    ¬ ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m := by
  apply MO134257Cofactor.power_repunit hp.one_lt _ hr op ho hb hh
  intro hd
  exact ⟨1, by rw [pow_one, (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd]⟩

end MO134257Repunit

/-!
# MO 134257 for p^5 < r^2

The cross-divisibilities alone force either r = Φ₅(p) or (p,r) = (5,71).
The first case is covered by the repunit theorem. In the second case,
13 distinguishes the powers at index four.
-/

open OMA.S_mo_134257 (ppd)

namespace MO134257Fifth

lemma size {p r t k : ℕ} (hp : 5 ≤ p) (op : Odd p) (hk : Even k)
    (h : (p^4+p^3+p^2+p+1) = r*t) (hlt : p^5 < r^2) (hkt : k*p ≤ t+1) :
    k^2 ≤ p+3 := by
  have hx : ((p^4+p^3+p^2+p+1))^2 < (p^3+3*p^2)*p^5 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hp
    have he : ((5+z)^3+3*(5+z)^2)*(5+z)^5 =
        ((5+z)^4+(5+z)^3+(5+z)^2+(5+z)+1)^2
        + (15039+37793*z+31687*z^2+13271*z^3+3145*z^4+431*z^5+32*z^6+z^7) := by ring
    rw [he]
    exact Nat.lt_add_of_pos_right (by positivity)
  have ht : t^2 < p^3+3*p^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^5)
    calc
      _ ≤ t^2*r^2 := Nat.mul_le_mul_left _ hlt.le
      _ = ((p^4+p^3+p^2+p+1))^2 := by rw [h]; ring
      _ < _ := hx
  have ht2 : t < p^2 := by
    by_contra! he
    have hx' : p+3 ≤ p^2 := by nlinarith
    nlinarith [Nat.pow_le_pow_left he 2, Nat.mul_le_mul_left (p^2) hx']
  have hbound : k^2 < p+5 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^2)
    nlinarith [Nat.pow_le_pow_left hkt 2]
  obtain ⟨z,hz⟩ := op
  obtain ⟨w,hw⟩ := (show Even (k^2) by rw [sq]; exact hk.mul_right k)
  omega

lemma flip {p t k : ℕ} (hd : t ∣ (p^4+p^3+p^2+p+1)) :
    let z := (k : ZMod t)*p
    z^4 + k*z^3 + k^2*z^2 + k^3*z + k^4 = 0 := by
  rw [← ZMod.natCast_eq_zero_iff] at hd
  push_cast at hd
  dsimp only
  linear_combination (k:ZMod t)^4 * hd

lemma plus_case {p t k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk : 2 ≤ k) (ht : t = k*p+1) (hd : t ∣ (p^4+p^3+p^2+p+1)) (hkp : k^2 ≤ p+3) :
    p = 5 ∧ t = 11 := by
  have htk : (k:ZMod t)*p = -1 := by
    have he := (ZMod.natCast_eq_zero_iff (k*p+1) t).mpr (ht ▸ dvd_refl _)
    push_cast at he
    linear_combination he
  let M := (k-1)*(k^2+1)
  have hf : t ∣ M*k+1 := by
    have he := flip (k:=k) hd
    dsimp only at he
    rw [htk] at he
    dsimp [M]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ k by omega)]
    push_cast
    linear_combination he
  have hle : p ≤ M := by
    have hu := Nat.le_of_dvd (by positivity) hf
    exact Nat.le_of_mul_le_mul_right (by nlinarith : p*k ≤ M*k) (by omega)
  have hlt : M < p+t := by
    dsimp [M]
    rw [ht]
    by_cases h : k=2
    · subst k; nlinarith
    have hk3 : 3 ≤ k := by omega
    have hke : k-1+1=k := by omega
    have haux : 4*k+1 < 2*k^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (k+1) hkp,
      congrArg (fun v => v*(k^2+1)) hke]
  have hc : t.Coprime k := by
    apply Nat.coprime_of_dvd'
    intro s _ hs hd'
    rw [ht] at hs
    simpa using Nat.dvd_sub hs (dvd_mul_of_dvd_left hd' p)
  have hdm : t ∣ M-p := by
    apply hc.dvd_of_dvd_mul_right
    rw [Nat.sub_mul]
    have he : (M*k+1)-t = M*k-p*k := by rw [ht,mul_comm k p]; omega
    rw [← he]
    exact Nat.dvd_sub hf (dvd_refl _)
  have hp' : M = p := by
    by_contra h
    have := Nat.le_of_dvd (by omega) hdm
    omega
  dsimp [M] at hp'
  have hdiv : k-1 ∣ p := ⟨k^2+1,hp'.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ hdiv with h|h
  · rw [show k=2 by omega] at hp' ht
    omega
  · rw [h] at hp'
    nlinarith [Nat.mul_pos hp.pos (show 0 < k^2 by positivity)]

lemma minus_case {p t k : ℕ} (op : Odd p) (hp : 5 ≤ p)
    (hk : 2 ≤ k) (ok : Even k) (ht : t+1 = k*p) (hd : t ∣ (p^4+p^3+p^2+p+1))
    (hkp : k^2 ≤ p+3) : False := by
  have htk : (k:ZMod t)*p = 1 := by
    have he := congrArg (Nat.cast : ℕ → ZMod t) ht
    push_cast at he
    rw [(ZMod.natCast_eq_zero_iff t t).mpr dvd_rfl] at he
    simpa using he.symm
  let M := k*(k^2+k+1)+1
  have hf : t ∣ M*k+1 := by
    have he := flip (k:=k) hd
    dsimp only at he
    rw [htk] at he
    dsimp [M]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination he
  have ht1 : 1 < t := by nlinarith
  by_cases h2 : k=2
  · subst k
    have ht31 := ((by decide : Nat.Prime 31).eq_one_or_self_of_dvd t hf).resolve_left ht1.ne'
    obtain ⟨w,hw⟩ := op
    omega
  have hk4 : 4 ≤ k := by obtain ⟨j,hj⟩ := ok; omega
  have hc : t.Coprime k := by
    apply Nat.coprime_of_dvd'
    intro s _ hs hd'
    have hm : s ∣ t+1 := by rw [ht]; exact dvd_mul_of_dvd_left hd' p
    simpa using Nat.dvd_sub hm hs
  have hdm : t ∣ M+p := by
    apply hc.dvd_of_dvd_mul_right
    rw [show (M+p)*k = M*k+1+t by nlinarith]
    exact dvd_add hf (dvd_refl _)
  have hlt : M+p < 2*t := by
    dsimp [M]
    have haux : 2*k+7 < k^2 := by nlinarith
    have htwo : 2*k-1+1=2*k := by omega
    have h1 := Nat.mul_le_mul_left (2*k-1) hkp
    have h2' := Nat.mul_lt_mul_of_pos_left haux (by omega : 0 < k)
    nlinarith [congrArg (fun u => u*k^2) htwo, congrArg (fun u => u*(p+3)) htwo]
  obtain ⟨j,hj⟩ := hdm
  have hj0 : 0 < j := Nat.pos_of_mul_pos_left (by omega : 0 < t*j)
  have hjlt : j < 2 := Nat.lt_of_mul_lt_mul_left (a:=t) (by nlinarith)
  rw [show j=1 by omega,mul_one] at hj
  dsimp [M] at hj
  obtain ⟨u,hu⟩ := op
  obtain ⟨v,hv⟩ := ok
  rw [hv] at hj ht
  rw [add_mul] at hj ht
  omega

lemma k_even {p t k : ℕ} (op : Odd p) (ot : Odd t) (ht : 1 < t)
    (h : t = k*p+1 ∨ t+1 = k*p) : Even k ∧ 2 ≤ k := by
  have hok : Even k := by
    rcases Nat.even_or_odd k with he|ho
    · exact he
    obtain ⟨u,hu⟩ := ho.mul op
    obtain ⟨v,hv⟩ := ot
    omega
  refine ⟨hok, ?_⟩
  have hk0 : k ≠ 0 := by intro h0; rw [h0,zero_mul] at h; omega
  obtain ⟨u,hu⟩ := hok
  omega

theorem classify {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (hpr : p ∣ r^2-1) (hrp : r ∣ p^5-1) (hlt : p^5 < r^2) :
    r = (p^4+p^3+p^2+p+1) ∨ (p=5 ∧ r=71) := by
  have hpp := hp.two_le
  have hpp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  have hpr' : p < r := by
    by_contra! he
    exact hlt.not_ge ((Nat.pow_le_pow_left he 2).trans
      (Nat.pow_le_pow_right hp.pos (by decide)))
  have he : p^5-1=(p-1)*(p^4+p^3+p^2+p+1) := by
    rw [Nat.sub_mul,one_mul,show p*(p^4+p^3+p^2+p+1)=p^5+p^4+p^3+p^2+p by ring]
    omega
  rw [he] at hrp
  have hdr := (hr.dvd_mul.mp hrp).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hp5 : 5 ≤ p := by
    by_contra! hp'
    have hp3 : p=3 := by obtain ⟨u,hu⟩ := op; omega
    subst p
    have h11 := hr.dvd_of_dvd_pow (show r ∣ 11^2 from hdr)
    have he11 := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp h11
    subst r
    exact (by decide : ¬ (3:ℕ)^5 < 11^2) hlt
  obtain ⟨t,ht⟩ := hdr
  by_cases h1 : t=1
  · rw [h1,mul_one] at ht
    exact Or.inl ht.symm
  have ot : Odd t := by
    have hh : Odd (r*t) := by
      rw [← ht]
      exact (((op.pow.add_odd op.pow).add_odd op.pow).add_odd op).add_odd (by decide)
    exact (Nat.odd_mul.mp hh).2
  have ht1 : 1 < t := by have := ot.pos; omega
  have hdt : t ∣ (p^4+p^3+p^2+p+1) := by rw [ht]; exact dvd_mul_left _ _
  let : Fact p.Prime := ⟨hp⟩
  have htsq : (t:ZMod p)^2=1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr.pos),
      Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hpr
    have hmt := congrArg (Nat.cast : ℕ → ZMod p) ht
    push_cast at hmt
    rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at hmt
    norm_num at hmt
    have hmt2 := congrArg (fun z : ZMod p => z^2) hmt
    rw [one_pow,mul_pow,hpr,one_mul] at hmt2
    exact hmt2.symm
  rcases sq_eq_one_iff.mp htsq with h|h
  · have hdiv : p ∣ t-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ht1.le,Nat.cast_one,sub_eq_zero]
      exact h
    obtain ⟨k,hk⟩ := hdiv
    have heq : t = k*p+1 := by rw [mul_comm]; omega
    obtain ⟨ok,hk2⟩ := k_even op ot ht1 (Or.inl heq)
    obtain ⟨hp',ht'⟩ := plus_case hp hp5 hk2 heq hdt (size hp5 op ok ht hlt (by omega))
    right
    subst p t
    norm_num at ht
    omega
  · have hdiv : p ∣ t+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    obtain ⟨k,hk⟩ := hdiv
    have heq : t+1 = k*p := by rw [mul_comm]; exact hk
    obtain ⟨ok,hk2⟩ := k_even op ot ht1 (Or.inr heq)
    exact (minus_case op hp5 hk2 ok heq hdt (size hp5 op ok ht hlt (by omega))).elim

/-- Under the cross conditions, a smaller fifth power cannot match a square. -/
theorem fifth_square {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (hor : Odd r) (hpr : p ∣ r^2-1) (hrp : r ∣ p^5-1) (hlt : p^5 < r^2) :
    ¬ ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^5) m = ppd (r^2) m := by
  rcases classify hp op hr hpr hrp hlt with h|⟨rfl,rfl⟩
  · apply MO134257Repunit.prime_repunit hp hr op hor (by decide : (0:ℕ)<2)
    rw [h]
    ring
  · intro same
    have h : 13 ∈ ppd (5^5) 4 := by
      refine ⟨by decide,by decide,?_⟩
      intro i hi hi'
      interval_cases i <;> decide
    rw [same 4 (by decide)] at h
    exact (by decide : ¬13 ∣ ((71:ℕ)^2)^4-1) h.2.1

end MO134257Fifth

/-!
# MO 134257 when the larger prime power is a square

The smaller exponent must be odd and at least seven.
-/

namespace MO134257Square
open OMA.S_mo_134257 (ppd)

/-- Any odd prime dividing p^a - 1 and exceeding the square root of p^a
forces the exponent to be odd. -/
lemma odd_exp {p r a : ℕ} (hp : 1 < p) (op : Odd p) (hr : r.Prime)
    (hor : Odd r) (ha : 0 < a) (hrp : r ∣ p^a-1) (hlt : p^a < r^2) :
    Odd a := by
  rcases Nat.even_or_odd a with ⟨j,hj⟩ | ho
  · have hjp : 0 < j := by omega
    rw [hj, ← two_mul, mul_comm, pow_mul] at hlt hrp
    let w := p^j
    have hw : 1 < w := one_lt_pow₀ hp hjp.ne'
    have hwlt : w < r := by
      by_contra! h
      exact hlt.not_ge (Nat.pow_le_pow_left h 2)
    have hwlt' : w+1 < r := by
      obtain ⟨z,hz⟩ : Odd w := op.pow
      obtain ⟨u,hu⟩ := hor
      omega
    change r ∣ w^2-1 at hrp
    rw [show w^2-1=(w-1)*(w+1) by
      rw [Nat.sub_mul,one_mul,show w*(w+1)=w^2+w by ring]; omega] at hrp
    rcases hr.dvd_mul.mp hrp with h|h
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h).elim
    · exact (Nat.not_dvd_of_pos_of_lt (by omega) hwlt' h).elim
  · exact ho

/-- The factor t inherits the congruence t² = 1 modulo p. -/
lemma small_factor {p r t : ℕ} (hp : p.Prime) (op : Odd p) (ot : Odd t)
    (hpr : p ∣ r^2-1) (hr : 1 < r) (he : (r:ZMod p)*t=1) (hlt : t < p) :
    t=1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr.le),
    Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hpr
  have htsq := congrArg (fun z : ZMod p => z^2) he
  rw [one_pow,mul_pow,hpr,one_mul] at htsq
  rcases sq_eq_one_iff.mp htsq with h|h
  · rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hp.one_lt] at h
    exact h
  · have hd : p ∣ t+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    have := Nat.le_of_dvd (by omega) hd
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := ot
    omega

lemma cube {p r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (hor : Odd r)
    (hpr : p ∣ r^2-1) (hrp : r ∣ p^3-1) (hlt : p^3 < r^2) :
    r = p^2+p+1 := by
  have hp1 := hp.one_lt
  have hpr' : p < r := by
    by_contra! he
    exact hlt.not_ge ((Nat.pow_le_pow_left he 2).trans
      (Nat.pow_le_pow_right hp.pos (by decide)))
  have hrp' : p+2 ≤ r := by
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := hor
    omega
  rw [show p^3-1=(p-1)*(p^2+p+1) by
    rw [Nat.sub_mul,one_mul,show p*(p^2+p+1)=p^3+p^2+p by ring]; omega] at hrp
  obtain ⟨t,ht⟩ := (hr.dvd_mul.mp hrp).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have ot : Odd t := (Nat.odd_mul.mp (show Odd (r*t) by
    rw [← ht]; exact (op.pow.add_odd op).add_odd (by decide))).2
  have hlt' : t < p := by
    by_contra! h
    nlinarith [Nat.mul_le_mul hrp' h]
  have he := congrArg (Nat.cast : ℕ → ZMod p) ht
  push_cast at he
  rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at he
  norm_num at he
  rw [small_factor hp op ot hpr hr.one_lt he.symm hlt',mul_one] at ht
  exact ht.symm

theorem square_seven {p r a : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (hor : Odd r) (ha : 0 < a) (hpr : p ∣ r^2-1) (hrp : r ∣ p^a-1)
    (hlt : p^a < r^2)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^2) m) :
    Odd a ∧ 7 ≤ a := by
  have ho := odd_exp hp.one_lt op hr hor ha hrp hlt
  refine ⟨ho, ?_⟩
  by_contra! h
  obtain ⟨u,hu⟩ := ho
  rcases show a=1 ∨ a=3 ∨ a=5 by omega with rfl|rfl|rfl
  · rw [pow_one] at hrp
    have hp1 := hp.one_lt
    have hr1 := hr.one_lt
    have hu' := Nat.le_of_dvd (by omega) hrp
    have hlt' : r+1 < p := by
      obtain ⟨z,hz⟩ := op
      obtain ⟨v,hv⟩ := hor
      omega
    rw [show r^2-1=(r-1)*(r+1) by
      rw [Nat.sub_mul,one_mul,show r*(r+1)=r^2+r by ring]; omega] at hpr
    rcases hp.dvd_mul.mp hpr with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
    · exact Nat.not_dvd_of_pos_of_lt (by omega) hlt' h
  · have he := cube hp op hr hor hpr hrp hlt
    exact MO134257Repunit.prime_repunit hp hr op hor (by decide : (0:ℕ)<2)
      (by rw [he]; ring) same
  · exact MO134257Fifth.fifth_square hp op hr hor hpr hrp hlt same

end MO134257Square

/-!
# Cyclotomic prime partners at odd indices

If z² = -1 in an odd-characteristic field, then Φₙ(z)² = z^φ(n)
for every odd n > 1. This identity detects a difference at index four
unless the index has very restricted prime factors.
-/

namespace MO134257Cyclo
open Polynomial OMA.S_mo_134257 MO134257Repunit

private lemma cyclo_aux {K : Type*} [Field K] {z : K}
    (hz : z^2 = -1) (ht : (2 : K) ≠ 0) {n : ℕ} (ho : Odd n) :
    (eval z (cyclotomic n K))^2 = (if n = 1 then -2 else 1) * z^n.totient := by
  have hnz : z ≠ 0 := by rintro rfl; simp at hz
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let f (d : ℕ) := (eval z (cyclotomic d K))^2
    let g (d : ℕ) := (if d = 1 then (-2:K) else 1) * z^d.totient
    have hself := n.mem_divisors_self ho.pos.ne'
    have hsmall : (n.divisors.erase n).prod f = (n.divisors.erase n).prod g := by
      apply Finset.prod_congr rfl
      intro d hd
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hmem
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd ho.pos hdvd) hne) (ho.of_dvd_nat hdvd)
    have hprod : n.divisors.prod f = n.divisors.prod g := by
      have hsq : (z^n)^2 = -1 := by rw [pow_right_comm, hz, ho.neg_one_pow]
      dsimp only [f,g]
      rw [Finset.prod_pow, ← Polynomial.eval_prod,
        prod_cyclotomic_eq_X_pow_sub_one ho.pos, eval_sub, eval_pow, eval_X, eval_one,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient,
        Finset.prod_ite_eq' _ 1 (fun _ => (-2:K)), if_pos (Nat.one_mem_divisors.mpr ho.pos.ne')]
      linear_combination hsq
    rw [← Finset.prod_erase_mul _ f hself, ← Finset.prod_erase_mul _ g hself,
      hsmall] at hprod
    have hne : (n.divisors.erase n).prod g ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun d _ => mul_ne_zero ?_ (pow_ne_zero _ hnz)
      split_ifs
      · exact neg_ne_zero.mpr ht
      · exact one_ne_zero
    exact mul_left_cancel₀ hne hprod

theorem cyclo_square {K : Type*} [Field K] {z : K}
    (hz : z^2 = -1) (ht : (2 : K) ≠ 0) {a : ℕ} (ha : 1 < a) (oa : Odd a) :
    (eval z (cyclotomic a K))^2 = z^a.totient := by
  rw [cyclo_aux hz ht oa, if_neg (ne_of_gt ha), one_mul]

theorem odd_cyclo_dvd {p r a b : ℕ} (hp : p.Prime) (op : Odd p) (ha : 1 < a)
    (oa : Odd a) (h4 : 4 ∣ a.totient * b)
    (hr : (cyclotomic a ℤ).eval (p : ℤ) = r) :
    ppd (p^a) 4 ≠ ppd (r^b) 4 := by
  intro same
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor hp.one_lt op
  have : Fact s.Prime := ⟨hs⟩
  have ht : (2:ZMod s) ≠ 0 := by
    intro hc
    have hd2 : s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 s).mp (by push_cast; exact hc)
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp hd2)
  have hz : (p:ZMod s)^2 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
    linear_combination hd
  have hx : ((p^a:ℕ):ZMod s)^2 = -1 := by
    rw [Nat.cast_pow, pow_right_comm, hz, oa.neg_one_pow]
  have hm : s ∈ ppd (r^b) 4 := by
    rw [← same]
    exact mem_pow (one_lt_pow₀ hp.one_lt oa.pos.ne') hs (order_pow2 hs2 (.inl rfl) hx)
  have hc : eval (p:ZMod s) (cyclotomic a (ZMod s)) = r := by
    have he := eval_intCast_map (Int.castRingHom (ZMod s)) (cyclotomic a ℤ) (p:ℤ)
    simpa only [map_cyclotomic_int, Int.cast_id, hr, Int.coe_castRingHom,
      Int.cast_natCast] using he
  have hsq := cyclo_square hz ht ha oa
  rw [hc] at hsq
  have h1 : ((r^b:ℕ):ZMod s)^2 = 1 := by
    rw [Nat.cast_pow, pow_right_comm, hsq, ← pow_mul]
    obtain ⟨k,hk⟩ := h4
    rw [hk, pow_mul, show 4=2*2 by rfl, pow_mul, hz]
    norm_num
  have hpos : 0 < (r^b)^2 := by
    by_contra! h
    have he := congrArg (Nat.cast : ℕ → ZMod s) (Nat.eq_zero_of_le_zero h)
    rw [Nat.cast_pow, h1, Nat.cast_zero] at he
    exact one_ne_zero he
  apply hm.2.2 2 (by decide) (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos, Nat.cast_one, Nat.cast_pow, h1, sub_self]

theorem odd_cyclo {p r a b : ℕ} (hp : p.Prime) (op : Odd p) (ha : 1 < a)
    (oa : Odd a) (h4 : 4 ∣ a.totient) (hr : (cyclotomic a ℤ).eval (p : ℤ) = r) :
    ppd (p^a) 4 ≠ ppd (r^b) 4 :=
  odd_cyclo_dvd hp op ha oa (dvd_mul_of_dvd_left h4 b) hr

theorem odd_cyclo_square {p r a : ℕ} (hp : p.Prime) (op : Odd p) (ha : 1 < a)
    (oa : Odd a) (hr : (cyclotomic a ℤ).eval (p : ℤ) = r) :
    ppd (p^a) 4 ≠ ppd (r^2) 4 := by
  have ha2 : 2 < a := by obtain ⟨k,hk⟩ := oa; omega
  exact odd_cyclo_dvd hp op ha oa (Nat.mul_dvd_mul (Nat.totient_even ha2).two_dvd
    (dvd_refl 2)) hr

theorem four_dvd_totient {a : ℕ} (ha : 1 < a) (oa : Odd a) (hna : ¬ IsPrimePow a) :
    4 ∣ a.totient := by
  obtain ⟨u,hu,v,hv,huv⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le ha).mp hna
  obtain ⟨hup,hua,_⟩ := Nat.mem_primeFactors.mp hu
  obtain ⟨hvp,hva,_⟩ := Nat.mem_primeFactors.mp hv
  have hc := (Nat.coprime_primes hup hvp).mpr huv
  apply dvd_trans _ (Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hua hva))
  rw [Nat.totient_mul hc, Nat.totient_prime hup, Nat.totient_prime hvp]
  have he {n : ℕ} (hn : n ∣ a) : 2 ∣ n-1 := by
    obtain ⟨k,hk⟩ := oa.of_dvd_nat hn
    omega
  exact Nat.mul_dvd_mul (he hua) (he hva)

/-- At an odd index, a cyclotomic prime partner is ruled out by the three
support equalities alone, without the cross-divisibility hypotheses. -/
theorem odd_cyclo_partner {p r a b : ℕ} (hp : p.Prime) (hr : r.Prime)
    (op : Odd p) (orr : Odd r) (oa : Odd a) (hb : 0 < b)
    (hc : (cyclotomic a ℤ).eval (p : ℤ) = r) :
    ¬ ∀ m : ℕ, (m = 4 ∨ m = 6 ∨ m = 8) → ppd (p^a) m = ppd (r^b) m := by
  intro same
  have ha : 1 < a := by
    by_contra! h
    rw [show a = 1 by have := oa.pos; omega, cyclotomic_one, eval_sub, eval_X, eval_one] at hc
    obtain ⟨i,hi⟩ := op
    obtain ⟨j,hj⟩ := orr
    omega
  by_cases hn : IsPrimePow a
  · obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff a).mp hn
    obtain _|k := k
    · omega
    have : Fact q.Prime := ⟨hq⟩
    have he := congrArg (eval (p:ℤ)) (cyclotomic_prime_pow_mul_X_pow_sub_one ℤ q k)
    rw [eval_mul, hc, eval_sub, eval_pow, eval_X, eval_one, eval_sub, eval_pow, eval_X, eval_one] at he
    have hrep : (p^(q^k))^q+r = (p^(q^k))*r+1 := by
      rw [← pow_mul, ← pow_succ]
      zify
      linarith only [he]
    have h3p (h : 3 ∣ p^(q^k)) : ∃ e : ℕ, p^(q^k) = 3^e := by
      have he' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      exact ⟨q^k,by rw [he']⟩
    apply MO134257Cofactor.power_repunit
      (one_lt_pow₀ hp.one_lt (pow_pos hq.pos k).ne') h3p hr op.pow orr hb hrep
    rw [← pow_mul, ← pow_succ]
    exact same
  · exact odd_cyclo hp op ha oa (four_dvd_totient ha oa hn) hc (same 4 (.inl rfl))

end MO134257Cyclo

/-!
# A uniform cyclotomic evaluation bound

For q at least three, Φₙ(q) ≤ 2 q^φ(n). Apply Möbius inversion after
normalizing the polynomials by their leading monomials. Every inverted
factor 1-q^(-d) is charged at most once, so a geometric sum suffices.
-/

namespace MO134257CycloBound
open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma product_lower (S : Finset ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - ∑ d ∈ S, x^d ≤ ∏ d ∈ S, (1-x^d) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,prod_insert ha]
    have hs : 0 ≤ ∑ d ∈ S, x^d := sum_nonneg (fun _ _ => by positivity)
    have hb : 0 ≤ 1-x^a := sub_nonneg.mpr (pow_le_one₀ hx hx1)
    nlinarith [mul_nonneg (pow_nonneg hx a) hs, mul_le_mul_of_nonneg_left ih hb]

lemma product_half (n : ℕ) {q : ℝ} (hq : 3 ≤ q) :
    1/2 ≤ ∏ d ∈ n.divisors, (1-(q⁻¹)^d) := by
  have hq0 : 0 < q := by linarith
  have hx : 0 < q⁻¹ := by positivity
  have h3 : q⁻¹ ≤ 1/3 := by rw [inv_eq_one_div]; gcongr
  have hx1 : q⁻¹ < 1 := by linarith
  have hsub : n.divisors ⊆ Ico 1 (n+1) := by
    intro d hd
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))⟩
  have hs : ∑ d ∈ n.divisors, (q⁻¹)^d ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ d ∈ Ico 1 (n+1), (q⁻¹)^d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (q⁻¹)^1/(1-q⁻¹) := geom_sum_Ico_le_of_lt_one hx.le hx1
      _ ≤ _ := by rw [pow_one,div_le_iff₀ (by linarith : 0 < 1-q⁻¹)]; linarith
  exact le_trans (by linarith : (1:ℝ)/2 ≤ 1 - ∑ d ∈ n.divisors, (q⁻¹)^d)
    (product_lower _ _ hx.le hx1.le)

theorem eval_bound {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 3 ≤ q) :
    eval q (cyclotomic n ℝ) ≤ 2*q^n.totient := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let f (i : ℕ) := eval q (cyclotomic i ℝ) / q^i.totient
  let g (i : ℕ) := 1 - (q⁻¹)^i
  have hf (i : ℕ) (_ : 0 < i) : 0 < f i :=
    div_pos (cyclotomic_pos' i hq1) (by positivity)
  have hg (i : ℕ) (hi : 0 < i) : 0 < g i := by
    dsimp [g]
    rw [inv_pow]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 hi.ne'))
  have hprod : ∀ i : ℕ, 0 < i → ∏ d ∈ i.divisors, f d = g i := by
    intro i hi
    dsimp [f,g]
    rw [Finset.prod_div_distrib, ← Polynomial.eval_prod, prod_cyclotomic_eq_X_pow_sub_one hi,
      eval_sub, eval_pow, eval_X, eval_one, Finset.prod_pow_eq_pow_sum, Nat.sum_totient, inv_pow]
    field_simp
  have hm := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (fun i hi => (hf i hi).ne') (fun i hi => (hg i hi).ne')).mp hprod n hn
  have hbound : f n ≤ 2 := by
    rw [← hm, Nat.prod_divisorsAntidiagonal' (fun j i => g i ^ μ j)]
    calc
      _ ≤ ∏ d ∈ n.divisors, (g d)⁻¹ := by
        apply Finset.prod_le_prod
        · intro d hd
          exact (zpow_pos (hg d (Nat.pos_of_mem_divisors hd)) _).le
        · intro d hd
          have hg0 := hg d (Nat.pos_of_mem_divisors hd)
          have hg1 : g d ≤ 1 := sub_le_self _ (by positivity)
          have hu : 1 ≤ (g d)⁻¹ := (one_le_inv₀ hg0).mpr hg1
          rcases moebius_eq_or (n/d) with h|h|h
          · rw [h,zpow_zero]; exact hu
          · rw [h,zpow_one]; exact hg1.trans hu
          · rw [h,zpow_neg_one]
      _ ≤ 2 := by
        rw [Finset.prod_inv_distrib]
        have hg2 : 1/2 ≤ ∏ d ∈ n.divisors, g d := product_half n hq
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < ∏ d ∈ n.divisors, g d)]
        linarith
  exact (div_le_iff₀ (by positivity : 0 < q^n.totient)).mp hbound

lemma large_prime_order {p a r : ℕ} (hp : 1 < p) (ha : 0 < a)
    (hrp : r ∣ p^a-1) (hlt : p^a < r^2) : orderOf (p : ZMod r) = a := by
  have hd := (MO134257Repunit.ord_dvd hp a).mp hrp
  let d := orderOf (p:ZMod r)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd ha
  by_contra h
  have hdle : d*2 ≤ a := by
    obtain ⟨c,hc⟩ := hd
    change a=d*c at hc
    have h2 : 2 ≤ c := by
      by_contra! he
      interval_cases c
      · rw [mul_zero] at hc; omega
      · rw [mul_one] at hc; exact h hc.symm
    rw [hc]
    exact Nat.mul_le_mul_left _ h2
  have he' : r ∣ p^d-1 := (MO134257Repunit.ord_dvd hp d).mpr dvd_rfl
  have hpd := one_lt_pow₀ hp hdpos.ne'
  have hle := Nat.le_of_dvd (by omega) he'
  apply hlt.not_ge
  calc
    _ ≤ (p^d)^2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ p^a := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) hdle

lemma cyclo_cast {K : Type*} [CommRing K] (p a : ℕ) :
    eval (p:K) (cyclotomic a K) = ((eval (p:ℤ) (cyclotomic a ℤ) : ℤ) : K) := by
  simpa using cyclotomic.eval_apply (p:ℤ) a (Int.castRingHom K)

lemma large_prime_factor {p a r : ℕ} (hp : 1 < p) (ha : 0 < a) (hr : r.Prime)
    (hrp : r ∣ p^a-1) (hlt : p^a < r^2) :
    ∃ t : ℕ, 0 < t ∧ eval (p : ℤ) (cyclotomic a ℤ) = (r:ℤ)*t := by
  let : Fact r.Prime := ⟨hr⟩
  have hroot := IsPrimitiveRoot.iff_orderOf.mpr (large_prime_order hp ha hrp hlt)
  have he : eval (p:ZMod r) (cyclotomic a (ZMod r)) = 0 := hroot.isRoot_cyclotomic ha
  rw [cyclo_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨u,hu⟩ := he
  have hh := cyclotomic_pos' a (show (1:ℤ)<p by exact_mod_cast hp)
  rw [hu] at hh
  have hru : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hu0 : 0 < u := pos_of_mul_pos_right hh hru.le
  exact ⟨u.toNat, by omega, by rw [Int.toNat_of_nonneg hu0.le,hu]⟩

lemma cyclo_odd {p a r t : ℕ} (op : Odd p) (oa : Odd a) (ha : 1 < a)
    (he : eval (p : ℤ) (cyclotomic a ℤ) = (r:ℤ)*t) : Odd t := by
  have hona : (a : ZMod 2) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact oa.not_two_dvd_nat
  let : NeZero (a:ZMod 2) := ⟨hona⟩
  rcases Nat.even_or_odd t with het|hot
  · exfalso
    have ht : (t:ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr het.two_dvd
    have hroot : IsRoot (cyclotomic a (ZMod 2)) (p:ZMod 2) := by
      rw [IsRoot.def, cyclo_cast, he, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ht, mul_zero]
    have hp1 : (p:ZMod 2)=1 := by
      obtain ⟨k,hk⟩ := op
      rw [hk,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl]
      simp
    have heq := (isRoot_cyclotomic_iff.mp hroot).eq_orderOf
    rw [hp1, orderOf_one] at heq
    omega
  · exact hot

lemma cyclo_small {p a r t : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (oa : Odd a) (ha : 1 < a) (hpr : p ∣ r^2-1) (hlt : p^a < r^2)
    (ht : 0 < t) (he : eval (p:ℤ) (cyclotomic a ℤ) = (r:ℤ)*t)
    (hdeg : 2*a.totient ≤ a+1) : t = 1 := by
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  have hB := eval_bound (by omega : 0 < a) (by exact_mod_cast hp3 : (3:ℝ) ≤ p)
  rw [cyclo_cast, he, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hB
  have hb : r*t ≤ 2*p^a.totient := by exact_mod_cast hB
  have hsq : t^2 < 4*p := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r^2)
    calc
      r^2*t^2 = (r*t)^2 := by ring
      _ ≤ (2*p^a.totient)^2 := Nat.pow_le_pow_left hb 2
      _ = 4*p^(2*a.totient) := by rw [mul_comm 2 a.totient, pow_mul]; ring
      _ ≤ 4*p^(a+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hdeg)
      _ < r^2*(4*p) := by rw [pow_succ]; nlinarith [Nat.mul_lt_mul_of_pos_right hlt hp.pos]
  have ot := cyclo_odd op oa ha he
  let : Fact p.Prime := ⟨hp⟩
  have hrt : (r:ZMod p)*t = 1 := by
    have hc := cyclo_cast (K:=ZMod p) p a
    rw [he, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl, ← coeff_zero_eq_eval_zero,
      cyclotomic_coeff_zero _ ha] at hc
    exact hc.symm
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hr.pos),
    Nat.cast_one, Nat.cast_pow, sub_eq_zero] at hpr
  have htsq := congrArg (fun z : ZMod p => z^2) hrt
  rw [one_pow,mul_pow,hpr,one_mul] at htsq
  have hsmall : t+1 < 2*p := by
    by_contra! hn
    nlinarith [Nat.pow_le_pow_left hn 2]
  have ha' (v : ℕ) (hv : v < 2*p) (hev : Even v) (hd : p ∣ v) : v = 0 := by
    obtain ⟨j,hj⟩ := hd
    have hj' : j < 2 := Nat.lt_of_mul_lt_mul_left (a:=p) (by nlinarith)
    interval_cases j
    · simpa using hj
    · rw [mul_one] at hj
      exact (op.not_two_dvd_nat (hj ▸ hev.two_dvd)).elim
  rcases sq_eq_one_iff.mp htsq with h|h
  · have hd : p ∣ t-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ht,Nat.cast_one,sub_eq_zero]
      exact h
    have hev : Even (t-1) := by obtain ⟨j,hj⟩ := ot; exact ⟨j,by omega⟩
    have := ha' (t-1) (by omega) hev hd
    omega
  · have hd : p ∣ t+1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,h,neg_add_cancel]
    have := ha' (t+1) hsmall (ot.add_odd (by decide)) hd
    omega

open OMA.S_mo_134257 (ppd)

theorem totient_obstruction {p a r : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (oa : Odd a) (ha : 1 < a) (hpr : p ∣ r^2-1) (hrp : r ∣ p^a-1) (hlt : p^a < r^2)
    (same : ppd (p^a) 4 = ppd (r^2) 4) : a+1 < 2*a.totient := by
  by_contra! hdeg
  obtain ⟨t,ht,he⟩ := large_prime_factor hp.one_lt (by omega) hr hrp hlt
  rw [cyclo_small hp op hr oa ha hpr hlt ht he hdeg, Nat.cast_one, mul_one] at he
  exact MO134257Cyclo.odd_cyclo_square hp op ha oa he same

/-- For every odd exponent a > 1, the opposite prime has a uniform
bound independent of the exponent b and the ordering of the powers. -/
theorem odd_partner_bound {p a r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (oa : Odd a) (ha : 1 < a) (hb : 0 < b) (hrp : r ∣ p^a-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m) :
    3*r ≤ 2*p^a.totient := by
  let : Fact r.Prime := ⟨hr⟩
  let d := orderOf (p : ZMod r)
  have hd : d ∣ a := (MO134257Repunit.ord_dvd hp.one_lt a).mp hrp
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd oa.pos
  have hroot : IsPrimitiveRoot (p:ZMod r) d := IsPrimitiveRoot.orderOf _
  have he : eval (p:ZMod r) (cyclotomic d (ZMod r)) = 0 := hroot.isRoot_cyclotomic hdpos
  rw [cyclo_cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  obtain ⟨u,hu⟩ := he
  have hh := cyclotomic_pos' d (show (1:ℤ)<p by exact_mod_cast hp.one_lt)
  rw [hu] at hh
  have hru : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hu0 : 0 < u := pos_of_mul_pos_right hh hru.le
  let t := u.toNat
  have ht : 0 < t := by dsimp [t]; omega
  have heval : eval (p:ℤ) (cyclotomic d ℤ) = (r:ℤ)*t := by
    dsimp [t]
    rw [Int.toNat_of_nonneg hu0.le,hu]
  have hp1 := hp.one_lt
  have hp3 : 3 ≤ p := by obtain ⟨u,hu⟩ := op; omega
  have hB := eval_bound hdpos (by exact_mod_cast hp3 : (3:ℝ) ≤ p)
  rw [cyclo_cast, heval, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hB
  have hbound : r*t ≤ 2*p^d.totient := by exact_mod_cast hB
  by_cases heq : d = a
  · rw [heq] at heval hbound
    have ho := cyclo_odd op oa ha heval
    have ht1 : t ≠ 1 := by
      intro h
      rw [h, Nat.cast_one, mul_one] at heval
      exact MO134257Cyclo.odd_cyclo_partner hp hr op orr oa hb heval same
    have ht3 : 3 ≤ t := by obtain ⟨v,hv⟩ := ho; omega
    exact le_trans (by rw [mul_comm 3 r]; exact Nat.mul_le_mul_left r ht3) hbound
  · obtain ⟨e,hde⟩ := hd
    have oe : Odd e := (Nat.odd_mul.mp (hde ▸ oa : Odd (d*e))).2
    have he1 : e ≠ 1 := fun h => heq (by rw [h,mul_one] at hde; exact hde.symm)
    have he2 : 2 < e := by obtain ⟨v,hv⟩ := oe; omega
    have hφ : d.totient+1 ≤ a.totient := by
      rw [hde]
      apply le_trans _ (Nat.totient_super_multiplicative d e)
      have hp' := Nat.totient_pos.mpr hdpos
      have he' := Nat.totient_pos.mpr (by omega : 0 < e)
      have h2 : 2 ≤ e.totient := by obtain ⟨k,hk⟩ := Nat.totient_even he2; omega
      nlinarith
    calc
      3*r ≤ p*(r*t) := Nat.mul_le_mul hp3 (Nat.le_mul_of_pos_right _ ht)
      _ ≤ p*(2*p^d.totient) := Nat.mul_le_mul_left p hbound
      _ = 2*p^(d.totient+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hφ)

/-- Consequently, an odd smaller exponent a > 1 requires a < b φ(a). -/
theorem odd_exponent_bound {p a r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (oa : Odd a) (ha : 1 < a) (hb : 0 < b)
    (hrp : r ∣ p^a-1) (hlt : p^a < r^b)
    (same : ∀ m : ℕ, (m=4 ∨ m=6 ∨ m=8) → ppd (p^a) m = ppd (r^b) m) :
    a < b*a.totient := by
  have h := odd_partner_bound hp op hr orr oa ha hb hrp same
  have hle : r ≤ p^a.totient := by omega
  by_contra! hge
  apply hlt.not_ge
  calc
    r^b ≤ (p^a.totient)^b := Nat.pow_le_pow_left hle b
    _ ≤ p^a := by rw [← pow_mul, mul_comm a.totient b]; exact Nat.pow_le_pow_right hp.pos hge

end MO134257CycloBound

/-!
# No cube can be the larger partner of a sixth power in MO 134257

The factorization of P⁶−1 leaves only r=P²+P+1. At a prime
s dividing P⁴+1, the value u=P−P³ has square two, and r=P(1+u).
Order four for r³ then requires (1+u)^6=−P². The relation
(1+u)^6=99+70u forces s to divide 198, which is impossible.
-/
namespace MO134257SixCube
open OMA.S_mo_134257 MO134257Repunit

private lemma six_ident {s : ℕ} [Fact s.Prime] {z : ZMod s}
    (hz : z^4 = -1) (hr : (z^2+z+1)^6 = -1) : s ∣ 198 := by
  let u := z-z^3
  have hu : u^2 = 2 := by
    dsimp [u]
    linear_combination (z^2-2)*hz
  have he : z^2+z+1 = z*(1+u) := by
    dsimp [u]
    linear_combination hz
  have he' : (1+u)^6 = 99+70*u := by
    linear_combination (u^4+6*u^3+17*u^2+32*u+49)*hu
  rw [he,mul_pow,show 6 = 4+2 by rfl,pow_add,hz,he'] at hr
  have hh : z^2*(99+70*u) = 1 := by linear_combination -hr
  have hv : 99+70*u = -z^2 := by
    linear_combination (99+70*u)*hz - z^2*hh
  have hi : (99+70*u)^2 = -1 := by rw [hv,neg_sq,← pow_mul,hz]
  have h198 : (198:ZMod s)*(99+70*u) = 0 := by linear_combination hi - 4900*hu
  have hn : 99+70*u ≠ 0 := by
    intro h
    rw [h,mul_zero] at hh
    exact zero_ne_one hh
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact (mul_eq_zero.mp h198).resolve_right hn

private lemma six_partner {P r : ℕ} (hp : 1 < P) (hr : r.Prime)
    (hd : r ∣ P^6-1) (hlt : P^2 < r) : r = P^2+P+1 := by
  have h6 : 1 ≤ P^6 := Nat.one_le_pow _ _ (by omega)
  have h2 : P ≤ P^2 := by nlinarith
  have h1 : 1 ≤ P := hp.le
  have hf : P^6-1 = (P-1)*((P+1)*((P^2-P+1)*(P^2+P+1))) := by
    zify [h6,h2,h1]
    ring
  rw [hf] at hd
  have hp1 : P+1 ≤ P^2 := by nlinarith
  rcases hr.dvd_mul.mp hd with h|hd
  · have := Nat.le_of_dvd (by omega) h
    omega
  rcases hr.dvd_mul.mp hd with h|hd
  · have := Nat.le_of_dvd (by omega) h
    omega
  rcases hr.dvd_mul.mp hd with h|hd
  · have := Nat.le_of_dvd (by omega) h
    omega
  obtain ⟨t,ht⟩ := hd
  have ht2 : t < 2 := Nat.lt_of_mul_lt_mul_left (a:=r) (by omega)
  interval_cases t
  · omega
  · simpa using ht.symm

theorem six_cube {P r b : ℕ} (hp : 1 < P) (op : Odd P) (hr : r.Prime)
    (hb : b ≤ 3) (hd : r ∣ P^6-1) (hlt : P^6 < r^b)
    (same : ppd (P^6) 4 = ppd (r^b) 4) : False := by
  have hr2 : P^2 < r := by
    by_contra! he
    apply hlt.not_ge
    calc
      _ ≤ r^3 := Nat.pow_le_pow_right hr.pos hb
      _ ≤ (P^2)^3 := Nat.pow_le_pow_left he _
      _ = P^6 := by ring
  have hrp := six_partner hp hr hd hr2
  have hb3 : b = 3 := by
    by_contra hh
    have hr3 : r ≤ P^3 := by nlinarith [Nat.mul_le_mul_left P (show P+1 ≤ P^2 by nlinarith)]
    apply hlt.not_ge
    calc
      _ ≤ r^2 := Nat.pow_le_pow_right hr.pos (by omega)
      _ ≤ (P^3)^2 := Nat.pow_le_pow_left hr3 _
      _ = P^6 := by ring
  subst b
  obtain ⟨s,hs,hs2,hds⟩ := odd_prime_divisor (p:=P^2)
    (one_lt_pow₀ hp (by decide)) op.pow
  have : Fact s.Prime := ⟨hs⟩
  have hz : (P:ZMod s)^4 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hds
    rw [show 4 = 2*2 by rfl, pow_mul]
    linear_combination hds
  have hx : ((P^6:ℕ):ZMod s)^2 = -1 := by
    rw [Nat.cast_pow,← pow_mul,show 6*2=4*3 by rfl,pow_mul,hz]
    norm_num
  have hm : s ∈ ppd (P^6) 4 := mem_pow (one_lt_pow₀ hp
    (by decide)) hs (order_pow2 hs2 (.inl rfl) hx)
  rw [same] at hm
  have hry := one_lt_pow₀ hr.one_lt (by decide : (3:ℕ) ≠ 0)
  have hy : ((r^3:ℕ):ZMod s)^2 = -1 := by
    have hh := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hry _).mp hm.2.1)
    rw [show 4 = 2*2 by rfl,pow_mul] at hh
    apply (sq_eq_one_iff.mp hh).resolve_left
    intro he
    exact hm.2.2 2 (by decide) (by decide)
      ((ord_dvd hry _).mpr (orderOf_dvd_iff_pow_eq_one.mpr he))
  rw [Nat.cast_pow,← pow_mul,hrp] at hy
  push_cast at hy
  have h198 := six_ident hz hy
  have hn : (P:ZMod s) ≠ 0 := by intro h; simp [h] at hz
  have ho := ZMod.orderOf_dvd_card_sub_one hn
  rw [order_pow2 hs2 (.inr rfl) hz] at ho
  change s ∣ 2*(3^2*11) at h198
  rcases hs.dvd_mul.mp h198 with h2|h
  · exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h2)
  rcases hs.dvd_mul.mp h with h3|h11
  · have := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp (hs.dvd_of_dvd_pow h3)
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 11)).mp h11
    omega

theorem six_dvd {p r a b : ℕ} (hp : 1 < p) (op : Odd p) (hr : r.Prime)
    (ha : 0 < a) (h6 : 6 ∣ a) (hb : b ≤ 3) (hd : r ∣ p^a-1) (hlt : p^a < r^b) :
    ppd (p^a) 4 ≠ ppd (r^b) 4 := by
  obtain ⟨e,rfl⟩ := h6
  rw [mul_comm 6 e,pow_mul] at hd hlt ⊢
  exact six_cube (one_lt_pow₀ hp (by omega)) op.pow hr hb hd hlt

end MO134257SixCube

open MO134257Cofactor MO134257CycloBound MO134257Square MO134257Gap

lemma ordered_split (one : H1) (two : H2) (many : H3) {p r a b : ℕ}
    (hp : p.Prime) (hr : r.Prime) (op : Odd p) (orr : Odd r) (ha : 0 < a)
    (hb : 0 < b) (hpr : p ∣ r^b-1) (hrp : r ∣ p^a-1) (hlt : p^a < r^b)
    (he : ∀ m : ℕ, 3 ≤ m → m ≤ 10 → ppd (p^a) m = ppd (r^b) m) : False := by
  have sx : ∀ m : ℕ, m=3 ∨ m=4 ∨ m=6 ∨ m=8 → ppd (p^a) m = ppd (r^b) m :=
    fun m hm => he m (by omega) (by omega)
  have same : ∀ m : ℕ, m=4 ∨ m=6 ∨ m=8 → ppd (p^a) m = ppd (r^b) m :=
    fun m hm => sx m (.inr hm)
  have hnot : ¬ ∃ m : ℕ, (m=5 ∨ m=7 ∨ m=9 ∨ m=10) ∧ ppd (p^a) m ≠ ppd (r^b) m := by
    rintro ⟨m,hm,hne⟩
    exact hne (he m (by omega) (by omega))
  have hx := one_lt_pow₀ hp.one_lt ha.ne'
  have hrx := Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hrp
  have hb2 : 2 ≤ b := by
    by_contra! hn
    rw [show b = 1 by omega, pow_one] at hlt
    omega
  have hr3 : 3 ≤ r := by have := hr.two_le; have := orr.not_two_dvd_nat; omega
  obtain ⟨k,hk⟩ := hrp
  have hd : r ∣ p^a-1 := ⟨k,hk⟩
  have hke : p^a = k*r+1 := by rw [mul_comm]; omega
  have hkp : 0 < k := Nat.pos_of_mul_pos_right (by omega : 0 < k*r)
  have hko := even_cofactor op orr hke
  have horder := exact_order hp hr op orr ha hb hke same
  have ⟨hdiv,hbound⟩ := exponent_bound hp hr op orr ha hb hke same
  have per := period_of_agreement op.pow orr hr3 hb (same 4 (.inl rfl))
  have hsquare (hb' : b=2) : Odd a ∧ 7 ≤ a := by
    subst b
    exact square_seven hp op hr orr ha hpr hd hlt same
  by_cases h1 : a=1
  · subst h1
    have hb3 : 3 ≤ b := by
      by_contra! hn
      have := (hsquare (by omega)).2
      omega
    have hy : 2*r < k^2 ∨ p ∣ k^k-1 := or_iff_not_imp_left.mpr fun h =>
      cofactor_bound hp hr op orr ha hb hke hpr (same 4 (.inl rfl)) (le_of_not_gt h)
    have hu := uniform_bound hp hr op orr ha hb hke hpr same
    simp only [pow_one] at hke per hlt hu sx hnot
    exact hnot (one k p r b hkp hko hp hr op orr hke hy hu hb3 per hlt hpr sx)
  have ha2 : 2 ≤ a := by omega
  have hpk := base_lt_cofactor hp hr op orr ha2 hb hke same
  have hu (oa : Odd a) : 3*r ≤ 2*p^a.totient ∧ a < b*a.totient :=
    ⟨odd_partner_bound hp op hr orr oa ha2 hb hd same,
     odd_exponent_bound hp op hr orr oa ha2 hb hd hlt same⟩
  by_cases h2 : b=2
  · obtain ⟨oa,ha7⟩ := hsquare h2
    subst b
    have hφ := totient_obstruction hp op hr oa ha2 hpr hd hlt (same 4 (.inl rfl))
    exact hnot (two k p r a hkp hko hp hr op orr hpk horder hdiv hbound oa ha7 hφ
      (hu oa).1 hke hlt hpr sx)
  have h6 (he3 : b=3) : ¬6 ∣ a := by
    intro h6a
    exact MO134257SixCube.six_dvd hp.one_lt op hr ha h6a he3.le hd hlt (same 4 (.inl rfl))
  exact hnot (many k p r a b hkp hko hp hr op orr hpk horder hdiv ha2 hbound h6 hu
    hke hlt hpr (by omega) per sx)

theorem main : H1 → H2 → H3 → OMA.R_mo_134257_R2.H2 := by
  intro one two many p r a b hp hr op orr ha hb hpr hrp _ h3
  by_contra! h
  have same (m : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 10) : ppd (p^a) m = ppd (r^b) m := by
    rcases eq_or_lt_of_le hm with he|hlt
    · exact he ▸ h3
    · exact h m hlt hm'
  have hne : p^a ≠ r^b := by
    intro he
    rw [he] at hrp
    have hd : r ∣ (r^b-1)+1 := by
      rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ hr.pos)]
      exact dvd_pow_self r hb.ne'
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right hrp).mpr hd)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ordered_split one two many hp hr op orr ha hb hpr hrp hlt same
  · exact ordered_split one two many hr hp orr op hb ha hrp hpr hlt
      (fun m hm hm' => (same m hm hm').symm)

end OMA.R_mo_134257_R2_H2_R1

