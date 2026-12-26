import OMAReductions.R_oeis_a380386_R1_H2_R1

/-!
The source is Robert Israel's OEIS A380386 (https://oeis.org/A380386), with the
same base-n pandigital and exact quotient definitions. This proves only the
existence step for n=101, not minimality or the unbounded conjecture. The
construction pairs each base-101 digit d with 100-d, placing the pairs 50
positions apart and the remaining digit 50 at position 100. The quotient's
predecessor has a known factored divisor (101^50-1)*61/50 exceeding its square
root. The factor primality and modular congruences below are all checked in
the Lean kernel by Pocklington's criterion; no probabilistic primality test
is used in the proof. Credit to the statement formalization @julianibarz and
exact reduction @thread3d.
-/

namespace DotPocklington

-- Pocklington's criterion, using a multiplicative order modulo the least prime factor.
-- If q divides the known factor F of n-1, the gcd conditions force q not to divide
-- the complementary factor of the order in n-1. Thus F divides the order modulo
-- every prime divisor r, contradicting r ≤ sqrt n for a composite n.
lemma pocklington (n a F : ℕ) (hn : 1<n) (hFd : F ∣ n-1)
    (hsize : n < F^2) (hpow : (a : ZMod n)^(n-1)=1)
    (z : ℕ → ℕ)
    (hz : ∀ q, q.Prime → q ∣ F → (z q : ZMod n)=(a : ZMod n)^((n-1)/q))
    (hcop : ∀ q, q.Prime → q ∣ F → (z q-1).Coprime n) : n.Prime := by
  by_contra hnpr
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hrdvd : r ∣ n := Nat.minFac_dvd n
  let : Fact r.Prime := ⟨hr⟩
  let φ : ZMod n →+* ZMod r := ZMod.castHom hrdvd (ZMod r)
  have hpowr : (a : ZMod r)^(n-1)=1 := by
    have h := congrArg φ hpow
    simpa only [map_pow, map_natCast, map_one] using h
  have hnonzero : (a : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : n-1 ≠ 0)] at hpowr
    exact zero_ne_one hpowr
  have hbad (q : ℕ) (hq : q.Prime) (hqd : q ∣ F) :
      (a : ZMod r)^((n-1)/q) ≠ 1 := by
    intro h
    have hcast := congrArg φ (hz q hq hqd)
    simp only [map_natCast, map_pow] at hcast
    rw [h] at hcast
    have hmod : 1 ≡ z q [MOD r] := (ZMod.natCast_eq_natCast_iff 1 (z q) r).mp (by simpa using hcast.symm)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,hmod.dvd',hrdvd⟩) (hcop q hq hqd)
  obtain ⟨c,hc⟩ := exists_eq_mul_right_of_dvd (orderOf_dvd_of_pow_eq_one hpowr)
  have hcopFc : F.Coprime c := by
    by_contra hnc
    obtain ⟨q,hq,hqF,hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hqN : q ∣ n-1 := hqF.trans hFd
    apply hbad q hq hqF
    rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hqN, hc]
    rw [mul_comm q]
    exact Nat.mul_dvd_mul_left _ hqc
  have hForder : F ∣ orderOf (a : ZMod r) := hcopFc.dvd_of_dvd_mul_right (by rwa [← hc])
  have hFr : F ∣ r-1 := hForder.trans (ZMod.orderOf_dvd_card_sub_one hnonzero)
  have hFle : F ≤ r-1 := Nat.le_of_dvd (by have := hr.two_le; omega) hFr
  have hmin : r^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnpr
  have hh : F^2 ≤ r^2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Force the intermediate residue to a numeral before using it twice. -/
def squareStep (p a e z : ℕ) : ℕ :=
  match z with
  | 0 => 0
  | z+1 => if e%2 = 0 then ((z+1)*(z+1))%p else ((z+1)*(z+1)*a)%p

theorem squareStep_eq (p a e z : ℕ) : squareStep p a e z =
    (if e%2 = 0 then (z*z)%p else (z*z*a)%p) := by
  cases z <;> simp [squareStep]

def mpowFuel (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | n+1, e =>
    if e = 0 then 1 % p
    else
      squareStep p a e (mpowFuel p a n (e/2))

theorem mpowFuel_cast (p a n e : ℕ) (h : e < 2^n) :
    (mpowFuel p a n e : ZMod p) = (a : ZMod p)^e := by
  induction n generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    subst e
    rw [mpowFuel,ZMod.natCast_mod]
    simp
  | succ n ih =>
    rw [mpowFuel]
    split
    · rename_i he
      subst e
      rw [ZMod.natCast_mod]
      simp
    · rename_i he
      have hl : e/2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by simpa [pow_succ] using h)
      rw [squareStep_eq]
      split
      · rename_i hm
        rw [ZMod.natCast_mod, Nat.cast_mul, ih _ hl, ← pow_add]
        congr 1
        omega
      · rename_i hm
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ hl, ← pow_add, ← pow_succ]
        congr 1
        omega

def mpow (p a e : ℕ) : ℕ := mpowFuel p a 700 e

theorem mpow_cast (p a e : ℕ) (h : e < 2^700) : (mpow p a e : ZMod p) = (a : ZMod p)^e :=
  mpowFuel_cast _ _ _ _ h

theorem mpowFuel_lt (p a n e : ℕ) (hp : 0 < p) : mpowFuel p a n e < p := by
  cases n with
  | zero => exact Nat.mod_lt _ hp
  | succ n =>
    rw [mpowFuel]
    split
    · exact Nat.mod_lt _ hp
    · rw [squareStep_eq]
      split <;> exact Nat.mod_lt _ hp

theorem mpow_lt (p a e : ℕ) (hp : 0 < p) : mpow p a e < p :=
  mpowFuel_lt _ _ _ _ hp

theorem prime_div_prod_mem (q : ℕ) (hq : q.Prime) (fs : List ℕ)
    (hfs : ∀ r ∈ fs, r.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp at hd; exact False.elim (hq.ne_one hd)
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · have he := ((hfs f List.mem_cons_self).eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
      exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hfs r (List.mem_cons_of_mem _ hr)) h))


-- Only a factored part of n - 1 of size exceeding sqrt n is needed.
def Certificate := ℕ × ℕ × List ℕ

def check (c : Certificate) : Bool :=
  let n := c.1; let a := c.2.1; let fs := c.2.2; let F := fs.prod
  decide (1<n ∧ n<2^700 ∧ F ∣ n-1 ∧ n<F^2) &&
    decide (mpow n a (n-1)=1) &&
    fs.eraseDups.all (fun q => decide ((mpow n a ((n-1)/q)-1).Coprime n))

lemma check_sound (c : Certificate) (h : check c=true)
    (hf : ∀ q ∈ c.2.2, q.Prime) : c.1.Prime := by
  rcases c with ⟨n,a,fs⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hn,hbound,hFd,hsize⟩,hpow⟩,hlist⟩
  have he : n-1<2^700 := by omega
  have hpow' : (a : ZMod n)^(n-1)=1 := by
    rw [← mpow_cast n a (n-1) he,hpow]
    simp
  apply pocklington n a fs.prod hn hFd hsize hpow' (fun q => mpow n a ((n-1)/q))
  · intro q hq hqd
    exact mpow_cast n a _ (lt_of_le_of_lt (Nat.div_le_self _ _) he)
  · intro q hq hqd
    have hm : q ∈ fs := prime_div_prod_mem q hq fs hf hqd
    exact of_decide_eq_true (List.all_eq_true.mp hlist q (List.mem_eraseDups.mpr hm))

end DotPocklington

namespace Base101Proof
open DotPocklington
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_18899 : Nat.Prime 18899 := by
  apply check_sound (18899, 2, [2, 11, 859]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · decide
  · decide
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_22013 : Nat.Prime 22013 := by
  apply check_sound (22013, 2, [2, 2, 5503]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · decide
  · decide
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_25873 : Nat.Prime 25873 := by
  apply check_sound (25873, 10, [2, 2, 2, 2, 3, 7, 7, 11]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_44027 : Nat.Prime 44027 := by
  apply check_sound (44027, 2, [2, 22013]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · decide
  · exact prime_22013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_228989 : Nat.Prime 228989 := by
  apply check_sound (228989, 2, [2, 2, 19, 23, 131]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_7231907 : Nat.Prime 7231907 := by
  apply check_sound (7231907, 2, [2, 11, 271, 1213]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_9071521 : Nat.Prime 9071521 := by
  apply check_sound (9071521, 11, [2, 2, 2, 2, 2, 3, 5, 18899]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_18899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_9367291 : Nat.Prime 9367291 := by
  apply check_sound (9367291, 2, [2, 3, 3, 5, 29, 37, 97]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_27595151 : Nat.Prime 27595151 := by
  apply check_sound (27595151, 17, [2, 5, 5, 11, 131, 383]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_39945859 : Nat.Prime 39945859 := by
  apply check_sound (39945859, 2, [2, 3, 2089, 3187]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_405048401 : Nat.Prime 405048401 := by
  apply check_sound (405048401, 6, [2, 2, 2, 2, 5, 5, 23, 44027]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_44027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_929715880099 : Nat.Prime 929715880099 := by
  apply check_sound (929715880099, 2, [2, 3, 19, 383, 823, 25873]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_25873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_1299742800378403 : Nat.Prime 1299742800378403 := by
  apply check_sound (1299742800378403, 2, [2, 3, 233, 929715880099]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime_929715880099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_10313185122435134101 : Nat.Prime 10313185122435134101 := by
  apply check_sound (10313185122435134101, 6, [2, 2, 3, 5, 5, 7, 17, 7231907, 39945859]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_7231907
  · exact prime_39945859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem prime_2440380080128127440061590332648845701001 : Nat.Prime 2440380080128127440061590332648845701001 := by
  apply check_sound (2440380080128127440061590332648845701001, 7, [2, 2, 2, 5, 5, 5, 31, 43, 491, 1381, 228989, 9071521, 1299742800378403]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_228989
  · exact prime_9071521
  · exact prime_1299742800378403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem topPrime : Nat.Prime 273813426118065244013929346468287354918641899729230150778005985654330060827431927840626753154541340751522572644523301876985123405069987678973319896002352642121083681392978211953612442336985622413171601 := by
  apply check_sound (273813426118065244013929346468287354918641899729230150778005985654330060827431927840626753154541340751522572644523301876985123405069987678973319896002352642121083681392978211953612442336985622413171601, 26, [2, 2, 3, 5, 5, 11, 17, 31, 61, 151, 491, 701, 1381, 9367291, 27595151, 405048401, 10313185122435134101, 2440380080128127440061590332648845701001]) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime_9367291
  · exact prime_27595151
  · exact prime_405048401
  · exact prime_10313185122435134101
  · exact prime_2440380080128127440061590332648845701001

end Base101Proof

open OMA.S_oeis_a380386

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a380386_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  refine ⟨13690671305903262200696467323414367745932094986461507538900299282716503041371596392031337657727067037576128632226165093849256170253499383948665994800117632106054184069648910597680622116849281120658580050, ?_⟩
  constructor
  · unfold IsPandigital
    decide +kernel
  · unfold QuotientPrime
    rw [if_neg (by decide : ¬ Even (101 : ℕ))]
    refine ⟨by decide +kernel, ?_⟩
    have hquot : (2 * 13690671305903262200696467323414367745932094986461507538900299282716503041371596392031337657727067037576128632226165093849256170253499383948665994800117632106054184069648910597680622116849281120658580050 : ℕ) / (101 - 1) = 273813426118065244013929346468287354918641899729230150778005985654330060827431927840626753154541340751522572644523301876985123405069987678973319896002352642121083681392978211953612442336985622413171601 := by decide +kernel
    rw [hquot]
    exact Base101Proof.topPrime
