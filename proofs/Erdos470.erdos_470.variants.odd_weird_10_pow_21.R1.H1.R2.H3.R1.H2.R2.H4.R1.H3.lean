import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-
After 3^a and 11^b are removed, the remaining five primes are
handled in increasing order. Write the excess as A σ(X) − B X.
The final prime q lies in [(A−74)/(B−A), 1+A/(B−A)] if the excess
is at most 74. A separate size test ensures that each of the
three largest primes can extend the divisor-sum interval.
-/
namespace OMA.E470SevenEleven
open Finset ArithmeticFunction

private def X (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, p^f p
private def Y (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, sigma 1 (p^f p)
private def limit : ℕ := 2000000000000000000000

private def Grow (S : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ T ⊆ S, S.card ≤ T.card+3 → ∀ p ∈ S \ T, (∀ q ∈ S \ T, p ≤ q) → p ≤ m*X T f

private structure Valid (S : Finset ℕ) (f : ℕ → ℕ) (e r A B : ℕ) : Prop where
  hc : S.card = r
  hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p
  hf : ∀ p ∈ S, 0 < f p
  hb : 0 < B
  he : 0 < e
  hn : B*X S f < limit
  hd : ∀ T ⊂ S, A*Y T f < B*X T f
  heq : A*Y S f = B*X S f+e

variable {S : Finset ℕ} {f : ℕ → ℕ} {e r A B m p : ℕ}

private lemma Valid.bare (h : Valid S f e r A B) (hr : 0 < r) : A < B := by
  have hs : S.Nonempty := card_pos.mp (by have := h.hc;omega)
  simpa [X,Y] using h.hd ∅ (empty_ssubset.mpr hs)

private lemma Valid.gcd (h : Valid S f e r A B) : Nat.gcd A B ≤ e := by
  apply Nat.le_of_dvd h.he
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A B) (X S f))).mp
  rw [← h.heq]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left A B) _

private lemma Valid.peel (h : Valid S f e (r+1) A B) (hp : p ∈ S) :
    Valid (S.erase p) f e r (A*sigma 1 (p^f p)) (B*p^f p) := by
  have hx : p^f p*X (S.erase p) f = X S f := mul_prod_erase S (fun q => q^f q) hp
  have hy : sigma 1 (p^f p)*Y (S.erase p) f = Y S f :=
    mul_prod_erase S (fun q => sigma 1 (q^f q)) hp
  refine ⟨by have := card_erase_add_one hp; have := h.hc; omega,
    fun q hq => h.hp q (mem_of_mem_erase hq),fun q hq => h.hf q (mem_of_mem_erase hq),
    Nat.mul_pos h.hb (pow_pos (h.hp p hp).1.pos _),h.he,
    by rw [mul_assoc,hx];exact h.hn,?_,by rw [mul_assoc,hy,mul_assoc,hx];exact h.heq⟩
  intro T ht
  have hnp : p ∉ T := fun h' => notMem_erase _ _ (ht.1 h')
  have hi : insert p T ⊂ S := by
    refine ⟨insert_subset hp (ht.1.trans (erase_subset _ _)),?_⟩
    intro hs
    have hh := card_le_card hs
    rw [card_insert_of_notMem hnp] at hh
    have := card_erase_add_one hp
    have := card_lt_card ht
    omega
  have hh := h.hd _ hi
  unfold X Y at hh ⊢
  rwa [prod_insert hnp,prod_insert hnp,← mul_assoc,← mul_assoc] at hh

private lemma grow_cons (h : Valid S f e (r+1) A B) (hm : 0 < m)
    (hp : p ∈ S) (hl : ∀ q ∈ S, p ≤ q) (hbound : r+1 ≤ 3 → p ≤ m)
    (ht : Grow (S.erase p) f (m*p^f p)) : Grow S f m := by
  intro T hT hc q hq hqmin
  by_cases hpt : p ∈ T
  · have hs : T.erase p ⊆ S.erase p := erase_subset_erase _ hT
    have hdiff : S.erase p \ T.erase p = S \ T := by
      ext i
      simp only [mem_sdiff,mem_erase]
      by_cases hi : i = p
      · simp [hi,hpt]
      simp [hi]
    have hcard : (S.erase p).card ≤ (T.erase p).card+3 := by
      have := card_erase_add_one hp
      have := card_erase_add_one hpt
      omega
    have hh := ht _ hs hcard q (hdiff.symm ▸ hq) (by rwa [hdiff])
    rw [mul_assoc,show p^f p*X (T.erase p) f = X T f from
      mul_prod_erase T (fun i => i^f i) hpt] at hh
    exact hh
  have hqp := hqmin p (mem_sdiff.mpr ⟨hp,hpt⟩)
  by_cases hc' : r+1 ≤ 3
  · exact (hqp.trans (hbound hc')).trans (Nat.le_mul_of_pos_right _
      (prod_pos (fun x hx => pow_pos (h.hp x (hT hx)).1.pos _)))
  have ht : T.Nonempty := card_pos.mp (by have := h.hc; omega)
  obtain ⟨i,hi⟩ := ht
  have hpos : 0 < X T f := prod_pos (fun x hx => pow_pos (h.hp x (hT hx)).1.pos _)
  have hd : i ∣ X T f := (dvd_pow_self _ (h.hf i (hT hi)).ne').trans
    (dvd_prod_of_mem (fun x => x^f x) hi)
  exact ((hqp.trans (hl i (hT hi))).trans (Nat.le_of_dvd hpos hd)).trans
    (Nat.le_mul_of_pos_left _ hm)

private lemma sp_power {p R : ℕ} (hp : p.Prime) (h : R + 1 ≤ p) (k : ℕ) :
    R * sigma 1 (p^k) ≤ (R+1) * p^k := by
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, pow_succ]
    have hl := Nat.mul_le_mul_right (p^k) h
    nlinarith only [hl, ih]

private lemma sp_prod (T : Finset ℕ) (f : ℕ → ℕ) (R : ℕ)
    (h : ∀ p ∈ T, p.Prime ∧ R+1 ≤ p) :
    R^T.card * (∏ p ∈ T, sigma 1 (p^f p)) ≤ (R+1)^T.card * (∏ p ∈ T, p^f p) := by
  rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => sp_power (h p hp).1 (h p hp).2 (f p))

private lemma cutoff (h : Valid S f e r A B) (q : ℕ) (hq : 1 < q) (hl : ∀ p ∈ S, q ≤ p) :
    B*q^r < limit ∧ B*(q-1)^r < A*q^r := by
  have hx : q^r ≤ X S f := by
    rw [← h.hc,← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      (hl p hp).trans (Nat.le_self_pow (h.hf p hp).ne' p))
  refine ⟨(Nat.mul_le_mul_left _ hx).trans_lt h.hn,?_⟩
  have hs := sp_prod S f (q-1) (fun p hp => ⟨(h.hp p hp).1,by have := hl p hp; omega⟩)
  rw [h.hc,Nat.sub_add_cancel (by omega : 1 ≤ q)] at hs
  change (q-1)^r*Y S f ≤ q^r*X S f at hs
  have hh : B*X S f < A*Y S f := by rw [h.heq]; exact Nat.lt_add_of_pos_right h.he
  apply Nat.lt_of_mul_lt_mul_right (a:=X S f)
  calc
    _ = (q-1)^r*(B*X S f) := by ring
    _ < (q-1)^r*(A*Y S f) := Nat.mul_lt_mul_of_pos_left hh (pow_pos (by omega) _)
    _ = A*((q-1)^r*Y S f) := by ring
    _ ≤ A*(q^r*X S f) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

private def geom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, t+1 => geom q t + q^(t+1)

private lemma geom_eq {q : ℕ} (hq : q.Prime) (t : ℕ) : geom q t = sigma 1 (q^t) := by
  rw [sigma_one_apply_prime_pow hq]
  induction t with
  | zero => simp [geom]
  | succ t ih => rw [geom,sum_range_succ,ih]

private def rough (q : ℕ) : Bool :=
  if q ≤ 167 then Nat.gcd q 1155 == 1
  else Nat.gcd q 481473710367991963528473107950567214598209565303106537707981745635 == 1

set_option maxHeartbeats 900000 in
private lemma rough_prime (p : ℕ) (hp : p.Prime) (hl : 13 ≤ p) : rough p = true := by
  have good (N : ℕ) (F : Finset ℕ) (he : N = ∏ r ∈ F, r)
      (hF : ∀ r ∈ F, r.Prime ∧ r < p) : Nat.gcd p N = 1 := by
    rw [he]
    apply Nat.Coprime.prod_right
    intro r hr
    exact (Nat.coprime_primes hp (hF r hr).1).mpr (hF r hr).2.ne'
  unfold rough
  split
  · let F : Finset ℕ := {3,5,7,11}
    have hs : ∀ r ∈ F, r.Prime ∧ r < 13 := by unfold F; decide
    exact beq_iff_eq.mpr (good _ F (by unfold F; decide) (fun r hr => ⟨(hs r hr).1,(hs r hr).2.trans_le hl⟩))
  next hu =>
    let F : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167}
    have hs : ∀ r ∈ F, r.Prime ∧ r ≤ 167 := by unfold F; decide +kernel
    exact beq_iff_eq.mpr (good _ F (by unfold F; decide +kernel)
      (fun r hr => ⟨(hs r hr).1,(hs r hr).2.trans_lt (lt_of_not_ge hu)⟩))

def scan (stop next : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, q =>
    if stop q then true
    else if !rough q || next q then scan stop next fuel (q+2)
    else false

private lemma scan_false (stop next : ℕ → Bool) (p : ℕ) (hp : p.Prime) (hl : 13 ≤ p)
    (hs : ∀ q, 1 < q → q ≤ p → stop q = false) (hn : next p = false)
    (fuel q : ℕ) (hq : q ≤ p) (ho : Odd q) (hm : 1 < q) : scan stop next fuel q = false := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    rw [scan,hs q hm hq,if_neg (by decide : ¬ false = true)]
    by_cases he : q = p
    · simp [he,hn,rough_prime p hp hl]
    obtain ⟨k,hk⟩ := ho
    obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
    split
    · exact ih _ (by omega) ⟨k+1,by omega⟩ (by omega)
    · rfl

private def stopAt (r A B q : ℕ) := decide (limit ≤ B*q^r) || decide (A*q^r ≤ B*(q-1)^r)

private lemma Valid.stop (h : Valid S f e r A B) (q : ℕ) (hq : 1 < q) (hl : ∀ p ∈ S, q ≤ p) :
    stopAt r A B q = false := by
  obtain ⟨h1,h2⟩ := cutoff h q hq hl
  exact Bool.or_eq_false_iff.mpr
    ⟨decide_eq_false (not_le_of_gt h1),decide_eq_false (not_le_of_gt h2)⟩

private def finish (A B q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, t =>
    let u := A*geom q t
    let v := B*q^t
    if limit ≤ v then true
    else if v < u ∧ u ≤ v+74 then false else finish A B q fuel (t+1)

private lemma finish_false (hq : p.Prime) (he : 0 < e) (he' : e ≤ 74) (t : ℕ)
    (hn : B*p^t < limit) (heq : A*sigma 1 (p^t) = B*p^t+e)
    (fuel i : ℕ) (hi : i ≤ t) : finish A B p fuel i = false := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    have hn' := (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hq.pos hi)).trans_lt hn
    rw [finish]
    rw [if_neg (not_le_of_gt hn')]
    split
    · rfl
    next hu =>
      apply ih
      by_contra! hm
      rw [show i = t by omega,geom_eq hq] at hu
      omega

private def leaf (A B l : ℕ) :=
  let d := B-A
  let u := max l ((A-74)/d)
  if limit ≤ B*u^2 ∧ 74 ≤ (A-1)%d then true
  else scan (stopAt 1 A B) (fun p => finish A B p 20 1) 40 (2*(u/2)+1)

private lemma leaf_false (h : Valid S f e 1 A B) (he : e ≤ 74) (l : ℕ) (hl : 13 ≤ l)
    (hlo : ∀ q ∈ S, l ≤ q) : leaf A B l = false := by
  obtain ⟨q,hS⟩ := card_eq_one.mp h.hc
  have hq : q ∈ S := by simp [hS]
  have hp := (h.hp q hq).1
  have h13 := hl.trans (hlo q hq)
  have hf := h.hf q hq
  have hd := h.bare (by decide)
  have hpos := h.he
  have hn := h.hn
  have heq := h.heq
  simp only [X,Y,hS,prod_singleton] at hn heq
  let d := B-A
  let u := max l ((A-74)/d)
  have hd' : d+A = B := Nat.sub_add_cancel hd.le
  have hu : u ≤ q := by
    refine max_le (hlo q hq) (Nat.div_le_of_le_mul ?_)
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    rw [ht,sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have hg : q^t ≤ ∑ i ∈ range (t+1), q^i :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self t))
    have hy : A*q^t ≤ d*q*q^t+74*q^t := by
      have hh : A*(∑ i ∈ range (t+1), q^i) = d*q*q^t+e := by
        rw [← hd',add_mul,mul_add,pow_succ'] at heq
        rw [mul_assoc]
        omega
      have hx := Nat.mul_le_mul_left A hg
      have hy := he.trans (Nat.le_mul_of_pos_right 74 (pow_pos hp.pos t))
      omega
    have hh : A ≤ d*q+74 := Nat.le_of_mul_le_mul_right (by rwa [add_mul]) (pow_pos hp.pos t)
    omega
  unfold leaf
  dsimp only
  split
  next ht =>
    have ht1 : f q = 1 := by
      by_contra h0
      have hw := (Nat.pow_le_pow_left hu 2).trans (Nat.pow_le_pow_right hp.pos (show 2 ≤ f q by omega))
      exact (not_le_of_gt hn) (ht.1.trans (Nat.mul_le_mul_left B hw))
    rw [ht1,sigma_one_apply_prime_pow hp,← hd'] at heq
    simp only [sum_range_succ,sum_range_zero,pow_one,pow_zero,zero_add,mul_add,mul_one,add_mul] at heq
    have hm : A-1 = (e-1)+d*q := by omega
    have hh : (A-1)%d < 74 := by
      rw [hm,Nat.add_mul_mod_self_left]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    exact False.elim ((not_le_of_gt hh) ht.2)
  have ho := hp.odd_of_ne_two (by omega)
  refine scan_false _ _ q hp h13 ?_ ?_ _ _ ?_ ?_ ?_
  · intro x hx hxq
    exact h.stop x hx (by intro i hi; rw [hS,mem_singleton] at hi; rwa [hi])
  · exact finish_false hp hpos he _ hn heq _ _ hf
  · change 2*(u/2)+1 ≤ q
    obtain ⟨k,hk⟩ := ho
    omega
  · exact ⟨_,rfl⟩
  · change 1 < 2*(u/2)+1
    have : l ≤ u := le_max_left _ _
    omega

private def powers (r A B p : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, t =>
    let x := p^t
    let a := A*geom p t
    let b := B*x
    if limit ≤ b*p^r ∨ b ≤ a then true
    else if next a b x then powers r A B p next fuel (t+1)
    else false

-- The divisor obtained by appending just p is still deficient.
private lemma start_bound (h : Valid S f e (r+2) A B) (hp : p ∈ S) :
    A/(B-A)+1 ≤ p := by
  have hl := h.bare (by omega)
  have hh := (h.peel hp).bare (by omega)
  have hpr := (h.hp p hp).1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (h.hf p hp).ne'
  rw [hk,sigma_one_apply_prime_pow hpr,sum_range_succ,pow_succ] at hh
  have ht : p^k ≤ ∑ i ∈ range (k+1), p^i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self k))
  have hu : A*(p+1) < B*p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^k)
    calc
      _ = A*(p^k+p^k*p) := by ring
      _ ≤ A*((∑ i ∈ range (k+1), p^i)+p^k*p) := Nat.mul_le_mul_left _ (Nat.add_le_add_right ht _)
      _ < B*(p^k*p) := hh
      _ = _ := by ring
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < B-A)).mpr
  rw [Nat.mul_sub,mul_comm p, mul_comm p]
  rw [mul_add,mul_one] at hu
  omega

private def beginAt (A B l : ℕ) : ℕ := 2*(max l (A/(B-A)+1)/2)+1

private lemma begin_ok (h : Valid S f e (r+2) A B) (l : ℕ) (hl : 13 ≤ l)
    (hs : ∀ q ∈ S, l ≤ q) : 13 ≤ beginAt A B l ∧ ∀ q ∈ S, beginAt A B l ≤ q := by
  unfold beginAt
  constructor
  · omega
  intro q hq
  have hv := hs q hq
  have hu := start_bound h hq
  obtain ⟨k,hk⟩ := (h.hp q hq).1.odd_of_ne_two (by omega)
  omega

-- Two Euclidean divisions preserve a*x = b*y+e and return to
-- a positive left variable with a smaller upper bound.
def cut (E : ℕ) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, a, b, u =>
    let c := a%b
    if c ≤ E then decide (c = 0 ∧ E < b)
    else
      let d := b%c
      let w := (d*(c*u/b)+E)/c
      if w == 0 then true else cut E fuel c d w

def test (a b : Nat) : Bool :=
  let E := 74
  let u := (2000000000000000000000+E)/a
  u == 0 || cut E 40 a b u

private lemma cut_false {e E : Nat} (he : 0 < e) (he7 : e ≤ E) (fuel a b u x y : Nat)
    (hx : 0 < x) (hu : x ≤ u) (h : a*x = b*y+e) :
    cut E fuel a b u = false := by
  induction fuel generalizing a b u x y with
  | zero => rfl
  | succ fuel ih =>
    let c := a%b
    have hd : a*x = c*x + b*(a/b*x) := by
      unfold c
      rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
    rw [cut]
    split
    · apply decide_eq_false
      rintro ⟨hc,hb⟩
      change c = 0 at hc
      rw [hc,zero_mul] at hd
      have hq : a/b*x ≤ y := by
        have ht : b*(a/b*x) < b*(y+1) := by rw [mul_add,mul_one]; omega
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)
      have := Nat.mul_le_mul_left b hq
      omega
    next hc =>
      change ¬ c ≤ E at hc
      have hb : 0 < b := by
        by_contra! hb
        have h0 : b = 0 := by omega
        rw [h0,zero_mul] at h hd
        have hh := Nat.mul_le_mul_left c (show 1 ≤ x from hx)
        rw [mul_one] at hh
        omega
      have hc' : c < b := Nat.mod_lt _ hb
      have hq : a/b*x ≤ y := by
        have ht : b*(a/b*x) < b*(y+1) := by rw [mul_add,mul_one]; omega
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ht)
      let v := y-a/b*x
      have heq : c*x = b*v+e := by
        have := Nat.mul_le_mul_left b hq
        unfold v
        rw [Nat.mul_sub]
        omega
      have hv : v ≤ c*u/b := (Nat.le_div_iff_mul_le hb).mpr (by
        rw [mul_comm]; exact le_trans (by omega : b*v ≤ c*x) (Nat.mul_le_mul_left _ hu))
      have hd' : b*v = b%c*v + c*(b/c*v) := by
        rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
      have heq' : c*(x-b/c*v) = b%c*v+e := by rw [Nat.mul_sub]; omega
      have hp : 0 < x-b/c*v := by
        by_contra! h0
        rw [show x-b/c*v = 0 by omega, mul_zero] at heq'
        omega
      have hw : x-b/c*v ≤ (b%c*(c*u/b)+E)/c :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          rw [mul_comm,heq']; exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) he7)
      have ht := (hp.trans_le hw).ne'
      change (if ((b%c*(c*u/b)+E)/c == 0) then true else cut E fuel c (b%c) ((b%c*(c*u/b)+E)/c)) = false
      rw [if_neg (show ¬ ((b%c*(c*u/b)+E)/c == 0) = true from fun h => ht (beq_iff_eq.mp h))]
      exact ih _ _ _ (x-b/c*v) v hp hw heq'

private def excluded (A B : ℕ) := decide (74 < Nat.gcd A B)

-- At this stage two primes remain. If the cube of their lower bound
-- exceeds the size budget then both exponents are one.
private def pairCheck (j A B m l : ℕ) : Bool :=
  (decide (j = 0 ∧ 1 < m ∧ limit ≤ B*m*l^2) && stopAt 2 A B m) &&
    (excluded A B || (decide (limit ≤ B*l^3) && test (4*A) B))

private lemma grow_pair (h : Valid S f e 2 A B) (l : ℕ) (hl : 13 ≤ l)
    (hlo : ∀ p ∈ S, l ≤ p) (hm : 1 < m)
    (hc : limit ≤ B*m*l^2) (hs : stopAt 2 A B m = true) : Grow S f m := by
  intro T hT _ p hp hmin
  obtain ⟨hpm,hpt⟩ := mem_sdiff.mp hp
  by_cases ht : T = ∅
  · simp only [ht,X,prod_empty,mul_one]
    by_contra! hmp
    have hh := h.stop m hm (fun q hq => hmp.le.trans (hmin q (by simp [ht,hq])))
    exact Bool.false_ne_true (hh.symm.trans hs)
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr ht
  have hlT : l ≤ X T f := by
    have hd : q ∣ X T f := (dvd_pow_self _ (h.hf q (hT hq)).ne').trans
      (dvd_prod_of_mem (fun t => t^f t) hq)
    have hx : 0 < X T f := prod_pos (fun i hi => pow_pos (h.hp i (hT hi)).1.pos _)
    exact (hlo q (hT hq)).trans (Nat.le_of_dvd hx hd)
  have hh := (cutoff (h.peel hpm) l (by omega)
    (fun x hx => hlo x (mem_of_mem_erase hx))).1
  rw [pow_one] at hh
  have hq' : B*p^f p*l < B*m*l^2 := hh.trans_le hc
  rw [sq,← mul_assoc] at hq'
  have hlt : p^f p < m*l := Nat.lt_of_mul_lt_mul_left (a:=B) (by
    rw [← mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right hq')
  exact (Nat.le_self_pow (h.hf p hpm).ne' p).trans (hlt.le.trans (Nat.mul_le_mul_left _ hlT))

private lemma pair_false (h : Valid S f e 2 A B) (l : ℕ) (hl : 13 ≤ l)
    (hlo : ∀ p ∈ S, l ≤ p) (hc : limit ≤ B*l^3) (he : e ≤ 74) : test (4*A) B = false := by
  have simple (p : ℕ) (hp : p ∈ S) : f p = 1 := by
    have hh := (cutoff (h.peel hp) l (by omega)
      (fun x hx => hlo x (mem_of_mem_erase hx))).1
    rw [pow_one] at hh
    have hf := h.hf p hp
    by_contra h2
    have hb := (Nat.pow_le_pow_left (hlo p hp) 2).trans
      (Nat.pow_le_pow_right (h.hp p hp).1.pos (show 2 ≤ f p by omega))
    have hu : B*l^3 ≤ B*p^f p*l := by
      rw [show (3 : ℕ) = 2+1 by rfl,pow_succ,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B hb)
    exact (not_lt_of_ge hc) (hu.trans_lt hh)
  have hx : 4 ∣ Y S f := by
    change 2^2 ∣ ∏ p ∈ S, sigma 1 (p^f p)
    rw [← h.hc,← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    have hpr := (h.hp p hp).1
    obtain ⟨i,hi⟩ := hpr.odd_of_ne_two (by have := hlo p hp;omega)
    rw [h.hc,simple p hp, ← geom_eq hpr]
    change 2 ∣ 1+p^1
    exact ⟨i+1,by rw [pow_one];omega⟩
  obtain ⟨x,hx⟩ := hx
  have heq : 4*A*x = B*X S f+e := by
    rw [mul_comm 4 A,mul_assoc,← hx]
    exact h.heq
  have he' := h.he
  have ha : 0 < 4*A := by
    by_contra! hz
    rw [show 4*A = 0 by omega,zero_mul] at heq
    omega
  have hx' : 0 < x := by
    by_contra! hz
    rw [show x = 0 by omega,mul_zero] at heq
    omega
  have hn := h.hn
  unfold limit at hn
  have hu : x ≤ (2000000000000000000000+74)/(4*A) :=
    (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm];omega)
  exact Bool.or_eq_false_iff.mpr ⟨beq_eq_false_iff_ne.mpr (hx'.trans_le hu).ne',
    cut_false he' he _ _ _ _ x (X S f) hx' hu heq⟩

private lemma pair_ok (j : ℕ) (h : Valid S f e (j+2) A B) (l : ℕ) (hl : 13 ≤ l)
    (hlo : ∀ p ∈ S, l ≤ p) (ht : pairCheck j A B m l = true) :
    74 < e ∧ Grow S f m := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨h3,hs⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨rfl,hm,hc⟩ := of_decide_eq_true h3
  refine ⟨?_,grow_pair h l hl hlo hm hc hs⟩
  rcases Bool.or_eq_true_iff.mp h2 with hu|hu
  · exact (of_decide_eq_true hu).trans_le h.gcd
  obtain ⟨hv,hw⟩ := Bool.and_eq_true_iff.mp hu
  by_contra! he
  exact Bool.false_ne_true ((pair_false h l hl hlo (of_decide_eq_true hv) he).symm.trans hw)

private def audit : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, B, m, l =>
    decide (limit ≤ B*m ∨ A ≤ (B-A)*m) &&
      (decide (74 < Nat.gcd A B) || leaf A B l)
  | j+1, A, B, m, l =>
    if 74 < Nat.gcd A B ∧ limit ≤ B*m then true
    else if pairCheck j A B m (beginAt A B l) then true
    else scan (stopAt (j+2) A B) (fun p =>
      decide (j+2 ≤ 3 → p ≤ m) &&
      powers (j+1) A B p (fun a b x => audit j a b (m*x) (p+2)) 20 1) 950 (beginAt A B l)

private lemma powers_ok (h : Valid S f e (r+1) A B) (hr : 0 < r)
    (hp : p ∈ S) (hl : ∀ q ∈ S, p ≤ q)
    (next : ℕ → ℕ → ℕ → Bool) (fuel i : ℕ) (hi : i ≤ f p)
    (hc : powers r A B p next fuel i = true) :
    next (A*sigma 1 (p^f p)) (B*p^f p) (p^f p) = true := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ fuel ih =>
    have hpr := (h.hp p hp).1
    have hh := h.peel hp
    have hn := (cutoff hh p hpr.one_lt (fun q hq => hl q (mem_of_mem_erase hq))).1
    have hn' := (Nat.mul_le_mul_right (p^r) (Nat.mul_le_mul_left B
      (Nat.pow_le_pow_right hpr.pos hi))).trans_lt hn
    have hd : A*geom p i < B*p^i := by
      let t := f p-i
      have ht : f p = i+t := by unfold t;omega
      have hg : sigma 1 (p^i)*p^t ≤ sigma 1 (p^f p) := by
        rw [ht,sigma_one_apply_prime_pow hpr,sigma_one_apply_prime_pow hpr,sum_mul]
        simp_rw [← pow_add]
        rw [show i+t+1 = t+(i+1) by omega, sum_range_add (fun j => p^j) t (i+1)]
        simp_rw [add_comm _ t]
        exact Nat.le_add_left _ _
      rw [geom_eq hpr]
      apply Nat.lt_of_mul_lt_mul_right (a:=p^t)
      rw [mul_assoc,mul_assoc,← pow_add,← ht]
      exact (Nat.mul_le_mul_left _ hg).trans_lt (hh.bare hr)
    rw [powers] at hc
    rw [if_neg (not_or.mpr ⟨not_le_of_gt hn',not_le_of_gt hd⟩)] at hc
    split at hc
    next hnext =>
      by_cases he : i = f p
      · rwa [he,geom_eq hpr] at hnext
      exact ih _ (by omega) hc
    contradiction

private lemma grow_small (h : Valid S f e r A B) (hl : ∀ p ∈ S, p ≤ m) : Grow S f m := by
  intro T hT _ p hp _
  exact (hl p (mem_sdiff.mp hp).1).trans (Nat.le_mul_of_pos_right _
    (prod_pos (fun q hq => pow_pos (h.hp q (hT hq)).1.pos _)))

private lemma grow_limit (h : Valid S f e r A B) (hl : limit ≤ B*m) : Grow S f m := by
  apply grow_small h
  intro p hp
  have hd : p ∣ X S f := (dvd_pow_self _ (h.hf p hp).ne').trans
    (dvd_prod_of_mem (fun q => q^f q) hp)
  have hx : 0 < X S f := prod_pos (fun q hq => pow_pos (h.hp q hq).1.pos _)
  exact (Nat.le_of_dvd hx hd).trans (Nat.lt_of_mul_lt_mul_left (h.hn.trans_le hl)).le

set_option maxHeartbeats 1000000 in
private lemma audit_ok (j A B m l : ℕ) (S : Finset ℕ) (h : Valid S f e (j+1) A B)
    (hm : 0 < m) (hl : 13 ≤ l) (hlo : ∀ p ∈ S, l ≤ p)
    (ht : audit j A B m l = true) : 74 < e ∧ Grow S f m := by
  induction j generalizing S A B m l with
  | zero =>
    have hd := h.bare (by omega)
    rw [audit] at ht
    obtain ⟨hh,hg⟩ := Bool.and_eq_true_iff.mp ht
    refine ⟨?_,?_⟩
    · by_contra! he
      rw [leaf_false h he l hl hlo, Bool.or_false] at hg
      exact (not_lt_of_ge (h.gcd.trans he)) (of_decide_eq_true hg)
    rcases of_decide_eq_true hh with hu | hu
    · exact grow_limit h hu
    apply grow_small h
    obtain ⟨q,hS⟩ := card_eq_one.mp h.hc
    have hq : q ∈ S := by simp [hS]
    have hq1 := (h.hp q hq).1.one_lt
    have hh := (cutoff h q hq1 (by intro p hp;rw [hS,mem_singleton] at hp;omega)).2
    simp only [zero_add,pow_one] at hh
    intro p hp
    rw [hS,mem_singleton] at hp
    subst p
    by_contra! hm'
    apply (not_le_of_gt hh)
    calc
      _ = A*(q-1)+A := by rw [← mul_add_one,Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ ≤ A*(q-1)+(B-A)*(q-1) := Nat.add_le_add_left (hu.trans
        (Nat.mul_le_mul_left _ (by omega))) _
      _ = _ := by rw [← add_mul,Nat.add_sub_of_le hd.le]
  | succ j ih =>
    rw [audit] at ht
    split at ht
    next hz => exact ⟨hz.1.trans_le h.gcd,grow_limit h hz.2⟩
    obtain ⟨hl',hb⟩ := begin_ok h l hl hlo
    split at ht
    next hz => exact pair_ok j h _ hl' hb hz
    have hne : S.Nonempty := card_pos.mp (by have := h.hc; omega)
    let p := S.min' hne
    have hp : p ∈ S := S.min'_mem hne
    have hpr := (h.hp p hp).1
    have hp13 := hl.trans (hlo p hp)
    have hmin : ∀ q ∈ S, p ≤ q := fun q hq => S.min'_le q hq
    let next := fun x : ℕ =>
      decide (j+2 ≤ 3 → x ≤ m) &&
        powers (j+1) A B x (fun a b y => audit j a b (m*y) (x+2)) 20 1
    have hnext : next p = true := by
      apply Bool.eq_true_of_not_eq_false
      intro hh
      have hz := scan_false (stopAt (j+2) A B) next p hpr hp13
        (fun x hx hx' => h.stop x hx (fun q hq => hx'.trans (hmin q hq))) hh
        950 (beginAt A B l) (hb p hp) ⟨_,rfl⟩ (by omega)
      exact Bool.false_ne_true (hz.symm.trans ht)
    obtain ⟨hbound,hpow⟩ := Bool.and_eq_true_iff.mp hnext
    have htest := powers_ok h (by omega) hp hmin _ _ _ (h.hf p hp) hpow
    have hh := h.peel hp
    have hop := hpr.odd_of_ne_two (by omega)
    have hstep (q : ℕ) (hq : q ∈ S.erase p) : p+2 ≤ q := by
      obtain ⟨hne',hm'⟩ := mem_erase.mp hq
      obtain ⟨v,hv⟩ := hop
      obtain ⟨w,hw⟩ := (h.hp q hm').1.odd_of_ne_two (by have := hmin q hm';omega)
      have := hmin q hm'
      omega
    obtain ⟨he,hg⟩ := ih _ _ _ _ _ hh (Nat.mul_pos hm (pow_pos hpr.pos _))
      (by omega : 13 ≤ p+2) hstep htest
    exact ⟨he,grow_cons h hm hp hmin (of_decide_eq_true hbound) hg⟩

-- Subset-mask certificates adapted from Erdos470 odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R2.
private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def Rep (m x : ℕ) : Prop :=
  ∃ t : Finset ℕ, (∀ d ∈ t, d ∣ m) ∧ ∑ d ∈ t, d = x


-- Add one more p-adic layer. A divisor from the new layer is
-- divisible by p^(a+1), which no divisor from a previous layer is.
private lemma join {M p a x y : ℕ} (hp : 0 < p) (hf : ¬ p ∣ M)
    (hx : Rep (M*p^a) x) (hy : Rep M y) :
    Rep (M*p^(a+1)) (x + p^(a+1)*y) := by
  obtain ⟨t,ht,st⟩ := hx
  obtain ⟨u,hu,su⟩ := hy
  have hdis : Disjoint t (u.image (p^(a+1)*·)) := by
    refine disjoint_left.mpr ?_
    intro d hd hd'
    obtain ⟨v,_,rfl⟩ := mem_image.mp hd'
    have hh := (dvd_mul_right (p^(a+1)) v).trans (ht _ hd)
    rw [pow_succ,mul_comm M] at hh
    exact hf (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp a) hh)
  refine ⟨t ∪ u.image (p^(a+1)*·),?_,?_⟩
  · intro d hd
    rcases mem_union.mp hd with hd | hd
    · rw [pow_succ,← mul_assoc]
      exact (ht d hd).trans (dvd_mul_right _ _)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm M]
    exact Nat.mul_dvd_mul_left _ (hu _ hv)
  · rw [sum_union hdis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left
        (pow_pos hp (a+1)) h), ← mul_sum, st, su]

private lemma from_bits {B i : ℕ} {l : List ℕ} (hn : l.Nodup) (hd : ∀ d ∈ l, d ∣ B)
    (hi : (subsetMask l).testBit i = true) : Rep B i := by
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit hn hi
  exact ⟨t,fun d h => hd d (List.mem_toFinset.mp (ht h)),hs⟩

private def Near (m c δ : ℕ) : Prop := ∀ i ≤ c, ∃ j ≤ i, i < j+δ ∧ Rep m j

private structure Dense (m c : ℕ) : Prop where
  near : Near m c 5
  high : ∀ i ≤ c, 75 ≤ i → Rep m i

private def spread (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => spread m k ||| (m <<< k)

private lemma spread_hit {m i δ : ℕ} (h : (spread m δ).testBit i = true) :
    ∃ j ≤ i, i < j+δ ∧ m.testBit j = true := by
  induction δ with
  | zero => simp [spread] at h
  | succ k ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j,hj,hk,ht⟩ := ih h
      exact ⟨j,hj,by omega,ht⟩
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨i-k,by omega,by omega,h.2⟩

private def fullMask (m c : ℕ) : Prop :=
  m &&& ((1 <<< (c+1))-1) = (1 <<< (c+1))-1

private instance (m c : ℕ) : Decidable (fullMask m c) := by unfold fullMask; infer_instance

private lemma mask_hit {m i c : ℕ} (h : fullMask m c) (hi : i ≤ c) : m.testBit i = true := by
  have ht := congrArg (fun y : ℕ => y.testBit i) h
  simpa [Nat.testBit_and,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,
    Nat.lt_succ_of_le hi] using ht

private def nearOK (m c δ : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ d ∈ l, d ∣ m) ∧ fullMask (spread (subsetMask l) δ) c

private instance (m c δ : ℕ) (l : List ℕ) : Decidable (nearOK m c δ l) := by
  unfold nearOK
  infer_instance

private def denseOK (m c : ℕ) (l : List ℕ) : Prop :=
  nearOK m c 5 l ∧
  fullMask (subsetMask l ||| ((1 <<< 75)-1)) c

set_option synthInstance.maxSize 16384 in
private instance (m c : ℕ) (l : List ℕ) : Decidable (denseOK m c l) := by
  unfold denseOK
  infer_instance

private lemma of_near {m c δ : ℕ} {l : List ℕ} (h : nearOK m c δ l) : Near m c δ := by
  intro i hi
  obtain ⟨j,hj,hδ,ht⟩ := spread_hit (mask_hit h.2.2 hi)
  exact ⟨j,hj,hδ,from_bits h.1 h.2.1 ht⟩

private lemma of_dense {m c : ℕ} {l : List ℕ} (h : denseOK m c l) : Dense m c := by
  obtain ⟨hn,hh⟩ := h
  refine ⟨of_near hn,?_⟩
  · intro i hi hi'
    have ht := mask_hit hh hi
    rw [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_false (not_lt_of_ge hi'),Bool.or_false] at ht
    exact from_bits hn.1 hn.2.1 ht

private lemma scale {m j X : ℕ} (hx : 0 < X) (hr : Rep m j) : Rep (m*X) (X*j) := by
  obtain ⟨t,ht,hs⟩ := hr
  refine ⟨t.image (X*·),?_,?_⟩
  · intro d hd
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
    rw [mul_comm m]
    exact Nat.mul_dvd_mul_left X (ht v hv)
  · rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hx h),← mul_sum,hs]

-- Add one p-adic layer at a time. The new layer represents X*p^(a+1)
-- times a near sum, leaving a remainder in the old dense interval.
private lemma raise_to {m c X p a b δ : ℕ}
    (hn : Near m c δ) (hx : 0 < X) (hp : 0 < p) (hcop : ¬ p ∣ m*X)
    (hb : δ*p+75 ≤ c) (hd : Dense (m*X*p^a) (c*X*p^a)) (hab : a ≤ b) :
    Dense (m*X*p^b) (c*X*p^b) := by
  induction b, hab using Nat.le_induction with
  | base => exact hd
  | succ k _ ih =>
    let w := X*p^(k+1)
    have hw : 0 < w := Nat.mul_pos hx (pow_pos hp _)
    have hcap : δ*w+75 ≤ c*X*p^k := by
      have hl : 1 ≤ X*p^k := Nat.mul_pos hx (pow_pos hp _)
      calc
        _ ≤ δ*w+75*(X*p^k) := by omega
        _ = (δ*p+75)*(X*p^k) := by unfold w; ring
        _ ≤ c*(X*p^k) := Nat.mul_le_mul_right _ hb
        _ = _ := by ring
    have hmon {i : ℕ} (h : Rep (m*X*p^k) i) : Rep (m*X*p^(k+1)) i := by
      obtain ⟨t,ht,hs⟩ := h
      have hu := Nat.mul_dvd_mul_left (m*X) (pow_dvd_pow p (Nat.le_succ k))
      exact ⟨t,fun d hm => (ht d hm).trans hu,hs⟩
    have high (i : ℕ) (hi : i ≤ c*X*p^(k+1)) (hl : 75 ≤ i) :
        Rep (m*X*p^(k+1)) i := by
      have hq : (i-75)/w ≤ c := by
        rw [mul_assoc] at hi
        exact (Nat.div_le_div_right ((Nat.sub_le _ _).trans hi)).trans (by rw [Nat.mul_div_cancel _ hw])
      obtain ⟨j,hj,hj',hr⟩ := hn _ hq
      have hjw : j*w ≤ i-75 := (Nat.le_div_iff_mul_le hw).mp hj
      have hu : i - j*w ≤ c*X*p^k := by
        have ht : i-75 < ((i-75)/w+1)*w := by
          have he := Nat.mod_add_div (i-75) w
          have hm := Nat.mod_lt (i-75) hw
          rw [add_mul,one_mul,mul_comm ((i-75)/w)]
          omega
        have hh := ht.trans_le (Nat.mul_le_mul_right w hj')
        rw [add_mul] at hh
        omega
      have hh := join hp hcop (ih.high _ hu (by omega)) (scale hx hr)
      rw [show i-j*w + p^(k+1)*(X*j) = i by
        rw [show p^(k+1)*(X*j) = j*w by unfold w; ring]; omega] at hh
      exact hh
    refine ⟨?_,high⟩
    intro i hi
    by_cases h : 75 ≤ i
    · exact ⟨i,le_rfl,by omega,high i hi h⟩
    obtain ⟨j,hj,hl,ht⟩ := ih.near i (by omega)
    exact ⟨j,hj,hl,hmon ht⟩

-- Once the two other seed primes supply every residue modulo p, a
-- higher p-power needs just one small correction. All the other
-- terms are multiplied by p, so they cannot overlap the correction.
private def Residues (m p : ℕ) := ∀ x < p, ∃ j ≤ 120, j%p = x ∧ Rep m j

private lemma repeat_prime {m p n c : ℕ} (hd : Dense n c) (hm : m ∣ n) (hp : 0 < p)
    (hc : 120 + p*75 ≤ c) (hc' : ¬ p ∣ m) (hr : Residues m p) (k : ℕ) :
    Dense (n*p^k) (c*p^k) := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    have hmon {i : ℕ} (h : Rep (n*p^k) i) : Rep (n*p^k*p) i := by
      obtain ⟨t,ht,hs⟩ := h
      exact ⟨t,fun d h => (ht d h).trans (dvd_mul_right _ _),hs⟩
    have hcap : c ≤ c*p^k := Nat.le_mul_of_pos_right c (pow_pos hp k)
    have high (i : ℕ) (hi : i ≤ c*p^k*p) (hl : 75 ≤ i) : Rep (n*p^k*p) i := by
      by_cases hu : i ≤ c*p^k
      · exact hmon (ih.high i hu hl)
      obtain ⟨j,hj,hmod,hj'⟩ := hr _ (Nat.mod_lt i hp)
      have hdiv : p ∣ i-j := (Nat.modEq_iff_dvd' (by omega : j ≤ i)).mp hmod
      obtain ⟨x,hx⟩ := hdiv
      have hlow : 75 ≤ x := Nat.le_of_mul_le_mul_left (by omega) hp
      have hup : x ≤ c*p^k := by
        rw [mul_comm] at hi
        exact Nat.le_of_mul_le_mul_left (by omega) hp
      obtain ⟨s,hs,hsum⟩ := hj'
      obtain ⟨t,ht,htsum⟩ := ih.high x hup hlow
      have hdis : Disjoint s (t.image (p*·)) := by
        refine disjoint_left.mpr ?_
        intro d hd hd'
        obtain ⟨v,_,rfl⟩ := mem_image.mp hd'
        exact hc' ((dvd_mul_right p v).trans (hs _ hd))
      refine ⟨s ∪ t.image (p*·),?_,?_⟩
      · intro d hd
        rcases mem_union.mp hd with hd | hd
        · exact ((hs _ hd).trans hm).trans ((dvd_mul_right n _).trans (dvd_mul_right _ _))
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
        rw [mul_comm (n*p^k)]
        exact Nat.mul_dvd_mul_left _ (ht _ hv)
      rw [sum_union hdis,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h),
        ← mul_sum,hsum,htsum]
      omega
    refine ⟨?_,high⟩
    intro i hi
    by_cases h : 75 ≤ i
    · exact ⟨i,le_rfl,by omega,high i hi h⟩
    obtain ⟨j,hj,hl,ht⟩ := ih.near i (by omega)
    exact ⟨j,hj,hl,hmon ht⟩

private def ps : List ℕ := [13,17,19,23,29,31]

private def layers (_B c : ℕ) (L : List ℕ) : List ℕ :=
  (L.flatMap (fun t => [1,3,9].map (t*·))).filter (· ≤ c)

private def resOK (p m : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ d ∈ l, d ∣ m) ∧ ∀ x : Fin p, ∃ k : Fin 12,
    x.val+p*k.val ≤ 120 ∧ (subsetMask l).testBit (x.val+p*k.val) = true

set_option synthInstance.maxSize 16384 in
private instance (p m : ℕ) (l : List ℕ) : Decidable (resOK p m l) := by
  unfold resOK
  infer_instance

private lemma of_resOK {p m : ℕ} {l : List ℕ} (h : resOK p m l) : Residues m p := by
  intro x hx
  obtain ⟨k,hk,ht⟩ := h.2.2 ⟨x,hx⟩
  exact ⟨x+p*k.val,hk,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx],from_bits h.1 h.2.1 ht⟩

private def ready (B p q r : ℕ) : Prop :=
  denseOK (B*(p*q*r)) (6*(p*q*r)) (layers B (6*(p*q*r)) [1,p,q,r,p*q,p*r,q*r,p*q*r]) ∧
  resOK p (B*(q*r)) (layers B 120 [1,q,r,q*r]) ∧
  resOK q (B*(p*r)) (layers B 120 [1,p,r,p*r]) ∧
  resOK r (B*(p*q)) (layers B 120 [1,p,q,p*q]) ∧
  120+r*75 ≤ 6*(p*q*r)

set_option synthInstance.maxSize 16384 in
private instance (B p q r : ℕ) : Decidable (ready B p q r) := by unfold ready; infer_instance

private lemma seed {B p q r u v w : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpB : p.Coprime B) (hqB : q.Coprime B) (hrB : r.Coprime B) (hpq : p < q) (hqr : q < r)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (he : ready B p q r) :
    Dense (B*(p^u*q^v*r^w)) (6*(p^u*q^v*r^w)) := by
  obtain ⟨hd,hp',hq',hr',hc⟩ := he
  have cpq := (Nat.coprime_primes hp hq).mpr hpq.ne
  have cpr := (Nat.coprime_primes hp hr).mpr (hpq.trans hqr).ne
  have cqr := (Nat.coprime_primes hq hr).mpr hqr.ne
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have h1 := repeat_prime (of_dense hd) (show B*(q*r) ∣ B*(p*q*r) from ⟨p,by ring⟩)
    hp.pos (by omega) (hp.coprime_iff_not_dvd.mp (hpB.mul_right (cpq.mul_right cpr))) (of_resOK hp') i
  have hc1 : 6*(p*q*r) ≤ 6*(p*q*r)*p^i := Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)
  have h2 := repeat_prime h1 (show B*(p*r) ∣ B*(p*q*r)*p^i from ⟨q*p^i,by ring⟩)
    hq.pos (by omega) (hq.coprime_iff_not_dvd.mp (hqB.mul_right (cpq.symm.mul_right cqr)))
      (of_resOK hq') j
  have hc2 := Nat.le_mul_of_pos_right (6*(p*q*r)*p^i) (pow_pos hq.pos j)
  have h3 := repeat_prime h2
    (show B*(p*q) ∣ B*(p*q*r)*p^i*q^j from ⟨r*p^i*q^j,by ring⟩)
    hr.pos (by omega) (hr.coprime_iff_not_dvd.mp (hrB.mul_right (cpr.symm.mul_right cqr.symm)))
      (of_resOK hr') k
  simp only [Nat.succ_eq_add_one,pow_succ]
  convert h3 using 1 <;> ring

private lemma extend {B : ℕ} (hB : ∀ p : ℕ, p.Prime → 11 ≤ p → p.Coprime B)
    (S : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ p ∈ S, p.Prime ∧ 11 ≤ p)
    (hf : ∀ p ∈ S, 0 < f p) (P : Finset ℕ) (hne : 3 ≤ P.card) (hP : P ⊆ S)
    (hseed : Dense (B*X P f) (6*X P f))
    (hg : ∀ T ⊆ S, P ⊆ T → ∀ q ∈ S \ T, (∀ r ∈ S \ T, q ≤ r) → q ≤ X T f) :
    Dense (B*X S f) (6*X S f) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : (S \ P).Nonempty
    · let p := (S \ P).max' hs
      have hm' : p ∈ S \ P := (S \ P).max'_mem hs
      have hm : p ∈ S := (mem_sdiff.mp hm').1
      let T := S.erase p
      have hT : T ⊆ S := erase_subset _ _
      have he : p^f p * X T f = X S f := mul_prod_erase S (fun r => r^f r) hm
      have hpr := (hp p hm).1
      have hpT : P ⊆ T := by
        intro x hx
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hm').2 (h ▸ hx),hP hx⟩
      have hh : Dense (B*X T f) (6*X T f) := by
        refine ih T (erase_ssubset hm) (fun r hr => hp r (hT hr)) (fun r hr => hf r (hT hr)) hpT ?_
        intro U hu hpu q hq hl
        obtain ⟨hqm,hqu⟩ := mem_sdiff.mp hq
        apply hg U (hu.trans hT) hpu q (mem_sdiff.mpr ⟨hT hqm,hqu⟩)
        intro r hr
        by_cases hrp : r = p
        · rw [hrp]
          exact (S \ P).le_max' q (mem_sdiff.mpr ⟨hT hqm,fun h => hqu (hpu h)⟩)
        obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
        exact hl r (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hrp,hr⟩,hn⟩)
      have hstep : p ≤ X T f := by
        apply hg T hT hpT p (mem_sdiff.mpr ⟨hm,notMem_erase _ _⟩)
        intro q hq
        obtain ⟨hqm,hn⟩ := mem_sdiff.mp hq
        by_contra! hl
        exact hn (mem_erase.mpr ⟨hl.ne,hqm⟩)
      have hx : 75 ≤ X T f := by
        have hl := hne.trans (card_le_card hpT)
        apply le_trans (by decide : 75 ≤ 11^3)
        apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 11) hl)
        rw [← prod_const]
        exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq =>
          (hp q (hT hq)).2.trans (Nat.le_self_pow (hf q (hT hq)).ne' _))
      have hcop : p.Coprime (B*X T f) := by
        apply Nat.Coprime.mul_right (hB p hpr (hp p hm).2)
        apply Nat.Coprime.prod_right
        intro q hq
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact ((Nat.coprime_primes hpr (hp q hq').1).mpr hne.symm).pow_right _
      rw [← he, mul_comm (p^f p)]
      have hcop' : ¬ p ∣ B*X T f*1 := by rw [mul_one]; exact hpr.coprime_iff_not_dvd.mp hcop
      have hs' : Dense (B*X T f*1*p^0) (6*X T f*1*p^0) := by simpa using hh
      have he' := raise_to hh.near (by decide : 0 < 1) hpr.pos hcop' (by omega) hs' (Nat.zero_le (f p))
      simpa only [mul_one,mul_assoc] using he'
    · have he : S = P := Subset.antisymm (by
        intro x hx
        by_contra hn
        exact hs ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩) hP
      rwa [he]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private lemma seeds : ∀ p ∈ ps, ∀ q ∈ ps, 11 < p → p < q →
    40*(p-1)*(q-1)^4 < 33*p*q^4 → ready 9 11 p q := by decide +kernel

private lemma ready_of_bound {a p q : ℕ}
    (h : Valid S f e 6 (sigma 1 (3^a)) (2*3^a)) (h11 : 11 ∈ S)
    (hp : p ∈ S.erase 11) (hq : q ∈ (S.erase 11).erase p)
    (hpq : p < q) (hl : ∀ x ∈ (S.erase 11).erase p, q ≤ x) : ready 9 11 p q := by
  have hp' := h.hp p (mem_of_mem_erase hp)
  have hq' := h.hp q (mem_of_mem_erase (mem_of_mem_erase hq))
  have h13 : 13 ≤ p := by
    by_contra! hh
    have ht : ∀ i : Fin 13, i.val.Prime → 11 ≤ i.val → i.val = 11 := by decide
    exact (mem_erase.mp hp).1 (ht ⟨p,hh⟩ hp'.1 hp'.2)
  have hs := (h.peel h11).peel hp
  have score (u v : ℕ) (hu : 1 < u) (hv : 1 < v) (hup : u ≤ p) (hvq : v ≤ q) :
      40*(u-1)*(v-1)^4 < 33*u*v^4 := by
    have hc := (cutoff hs v hv (fun x hx => hvq.trans (hl x hx))).2
    have h1 := sp_power (R:=2) Nat.prime_three (by decide) a
    have h2 := sp_power (R:=10) (h.hp 11 h11).1 (by decide) (f 11)
    have h3 := sp_power (R:=u-1) hp'.1 (by omega) (f p)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h3
    let b := 2*3^a*11^f 11*p^f p
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    calc
      _ = 40*(u-1)*(b*(v-1)^4) := by ring
      _ < 40*(u-1)*(sigma 1 (3^a)*sigma 1 (11^f 11)*sigma 1 (p^f p)*v^4) :=
        Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos (by decide) (by omega))
      _ = 2*(2*sigma 1 (3^a)*(10*sigma 1 (11^f 11))*((u-1)*sigma 1 (p^f p)))*v^4 := by ring
      _ ≤ 2*(3*3^a*(11*11^f 11)*(u*p^f p))*v^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3))
      _ = _ := by unfold b;ring
  have hq36 : q < 37 := by
    by_contra! hh
    exact (by decide : ¬ 40*(13-1)*(37-1)^4 < 33*13*37^4)
      (score 13 37 (by decide) (by decide) h13 hh)
  have ht : ∀ i : Fin 37, i.val.Prime → 13 ≤ i.val → i.val ∈ ps := by decide
  exact seeds p (ht ⟨p,by omega⟩ hp'.1 h13) q (ht ⟨q,hq36⟩ hq'.1 (h13.trans hpq.le)) (by omega) hpq
    (score p q (by omega) (by omega) le_rfl le_rfl)

private lemma density {a : ℕ} (h : Valid S f e 6 (sigma 1 (3^a)) (2*3^a))
    (h11 : 11 ∈ S) (hg : Grow S f 1) : Dense (9*X S f) (6*X S f) := by
  have hc := h.hc
  have ht : (S.erase 11).Nonempty := card_pos.mp (by have := card_erase_add_one h11;omega)
  let p := (S.erase 11).min' ht
  have hp : p ∈ S.erase 11 := (S.erase 11).min'_mem ht
  have hpm := mem_of_mem_erase hp
  have hu : ((S.erase 11).erase p).Nonempty := card_pos.mp (by
    have := card_erase_add_one h11
    have := card_erase_add_one hp
    omega)
  let q := ((S.erase 11).erase p).min' hu
  have hq : q ∈ (S.erase 11).erase p := ((S.erase 11).erase p).min'_mem hu
  have hqm := mem_of_mem_erase (mem_of_mem_erase hq)
  have hp11 : 11 < p := lt_of_le_of_ne (h.hp p hpm).2 (mem_erase.mp hp).1.symm
  have hpq : p < q := lt_of_le_of_ne ((S.erase 11).min'_le q (mem_of_mem_erase hq))
    (mem_erase.mp hq).1.symm
  have hr := ready_of_bound h h11 hp hq hpq (fun i hi => ((S.erase 11).erase p).min'_le i hi)
  have hb (x : ℕ) (hx : x.Prime) (hl : 11 ≤ x) : x.Coprime 9 :=
    ((Nat.coprime_primes hx Nat.prime_three).mpr (by omega)).pow_right 2
  have hsub : ({11,p,q} : Finset ℕ) ⊆ S := insert_subset h11
    (insert_subset hpm (singleton_subset_iff.mpr hqm))
  have hcard : 3 ≤ ({11,p,q} : Finset ℕ).card := by simp [hp11.ne,hpq.ne,(hp11.trans hpq).ne]
  apply extend hb S f h.hp h.hf {11,p,q} hcard hsub
  · unfold X
    rw [prod_insert (by simp [hp11.ne,(hp11.trans hpq).ne]),prod_insert (by simp [hpq.ne]),
        prod_singleton,← mul_assoc (11^f 11)]
    exact seed (h.hp 11 h11).1 (h.hp p hpm).1 (h.hp q hqm).1
      (by decide) (hb p (h.hp p hpm).1 (h.hp p hpm).2)
      (hb q (h.hp q hqm).1 (h.hp q hqm).2) hp11 hpq (h.hf 11 h11) (h.hf p hpm) (h.hf q hqm) hr
  intro T hT hu p hp hl
  have := hcard.trans (card_le_card hu)
  simpa using hg T hT (by omega) p hp hl

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private lemma excess_bound {n p m a : ℕ} (hn : 0 < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp : p.Prime) (ha : 0 < a) (hc : p.Coprime m) (he : n = p^a*m) :
    sigma 1 n - 2*n < 2*m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have heq : n = p*(p^k*m) := by rw [he,pow_succ',mul_assoc]
  have hd : p^k*m ∣ n := by rw [heq]; exact dvd_mul_left _ _
  have hx := Nat.pos_of_dvd_of_pos hd hn
  have hlt : p^k*m < n := heq.symm ▸ lt_mul_of_one_lt_left hx hp.one_lt
  have hm : m ∣ p^k*m := dvd_mul_left _ _
  have hs (d : ℕ) (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2*d := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
    exact Nat.add_lt_add_right (hdef d (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)) _
  have hs1 := hs m (hm.trans hd) ((Nat.le_of_dvd hx hm).trans_lt hlt)
  have hs2 := Nat.mul_lt_mul_of_pos_left (hs _ hd hlt) hp.pos
  rw [show p*(2*(p^k*m)) = 2*n by rw [heq]; ring] at hs2
  have hw : sigma 1 (p^(k+1)) = p * sigma 1 (p^k) + 1 := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, sum_range_succ']
    simp only [pow_succ',pow_zero, mul_sum]
  have hh : sigma 1 n = p*sigma 1 (p^k*m) + sigma 1 m := by
    rw [he,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (k+1)),
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left k),hw]
    ring
  clear * - hs1 hs2 hh
  omega

private def cert (a b : ℕ) := audit 4 (geom 3 a*geom 11 b) (2*3^a*11^b) (11^b) 13

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run2 : ∀ b : Fin 14, 1 ≤ b.val → cert 2 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run3b1 : cert 3 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run3b2 : cert 3 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run3b3 : cert 3 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run3b4 : cert 3 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run3 : ∀ b : Fin 14, 5 ≤ b.val → cert 3 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run4 : ∀ b : Fin 14, 1 ≤ b.val → cert 4 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run5 : ∀ b : Fin 14, 1 ≤ b.val → cert 5 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run6b1 : cert 6 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run6b2 : cert 6 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run6b3 : cert 6 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run6b4 : cert 6 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run6 : ∀ b : Fin 14, 5 ≤ b.val → cert 6 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run7b1 : cert 7 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run7b2 : cert 7 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run7b3 : cert 7 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run7b4 : cert 7 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run7 : ∀ b : Fin 14, 5 ≤ b.val → cert 7 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run8 : ∀ b : Fin 14, 1 ≤ b.val → cert 8 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run9 : ∀ b : Fin 14, 1 ≤ b.val → cert 9 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run10 : ∀ b : Fin 14, 1 ≤ b.val → cert 10 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run11 : ∀ b : Fin 14, 1 ≤ b.val → cert 11 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run12 : ∀ b : Fin 14, 1 ≤ b.val → cert 12 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run13 : ∀ b : Fin 14, 1 ≤ b.val → cert 13 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run14 : ∀ b : Fin 14, 1 ≤ b.val → cert 14 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run15 : ∀ b : Fin 14, 1 ≤ b.val → cert 15 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run16 : ∀ b : Fin 14, 1 ≤ b.val → cert 16 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run17 : ∀ b : Fin 14, 1 ≤ b.val → cert 17 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run18 : ∀ b : Fin 14, 1 ≤ b.val → cert 18 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run19 : ∀ b : Fin 14, 1 ≤ b.val → cert 19 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run20 : ∀ b : Fin 14, 1 ≤ b.val → cert 20 b.val = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private lemma run21 : ∀ b : Fin 14, 1 ≤ b.val → cert 21 b.val = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma all_rows : ∀ a b : ℕ, 2 ≤ a → a < 22 → 0 < b → b < 14 → cert a b = true := by
  intro a b ha ha' hb hb'
  rcases eq_or_lt_of_le (show 2 ≤ a from ha) with rfl|ha
  · exact run2 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 3 ≤ a from ha) with rfl|ha
  · rcases eq_or_lt_of_le (show 1 ≤ b from hb) with rfl|hb
    · exact run3b1
    rcases eq_or_lt_of_le (show 2 ≤ b from hb) with rfl|hb
    · exact run3b2
    rcases eq_or_lt_of_le (show 3 ≤ b from hb) with rfl|hb
    · exact run3b3
    rcases eq_or_lt_of_le (show 4 ≤ b from hb) with rfl|hb
    · exact run3b4
    exact run3 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 4 ≤ a from ha) with rfl|ha
  · exact run4 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 5 ≤ a from ha) with rfl|ha
  · exact run5 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 6 ≤ a from ha) with rfl|ha
  · rcases eq_or_lt_of_le (show 1 ≤ b from hb) with rfl|hb
    · exact run6b1
    rcases eq_or_lt_of_le (show 2 ≤ b from hb) with rfl|hb
    · exact run6b2
    rcases eq_or_lt_of_le (show 3 ≤ b from hb) with rfl|hb
    · exact run6b3
    rcases eq_or_lt_of_le (show 4 ≤ b from hb) with rfl|hb
    · exact run6b4
    exact run6 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 7 ≤ a from ha) with rfl|ha
  · rcases eq_or_lt_of_le (show 1 ≤ b from hb) with rfl|hb
    · exact run7b1
    rcases eq_or_lt_of_le (show 2 ≤ b from hb) with rfl|hb
    · exact run7b2
    rcases eq_or_lt_of_le (show 3 ≤ b from hb) with rfl|hb
    · exact run7b3
    rcases eq_or_lt_of_le (show 4 ≤ b from hb) with rfl|hb
    · exact run7b4
    exact run7 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 8 ≤ a from ha) with rfl|ha
  · exact run8 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 9 ≤ a from ha) with rfl|ha
  · exact run9 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 10 ≤ a from ha) with rfl|ha
  · exact run10 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 11 ≤ a from ha) with rfl|ha
  · exact run11 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 12 ≤ a from ha) with rfl|ha
  · exact run12 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 13 ≤ a from ha) with rfl|ha
  · exact run13 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 14 ≤ a from ha) with rfl|ha
  · exact run14 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 15 ≤ a from ha) with rfl|ha
  · exact run15 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 16 ≤ a from ha) with rfl|ha
  · exact run16 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 17 ≤ a from ha) with rfl|ha
  · exact run17 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 18 ≤ a from ha) with rfl|ha
  · exact run18 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 19 ≤ a from ha) with rfl|ha
  · exact run19 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 20 ≤ a from ha) with rfl|ha
  · exact run20 ⟨b,hb'⟩ hb
  rcases eq_or_lt_of_le (show 21 ≤ a from ha) with rfl|ha
  · exact run21 ⟨b,hb'⟩ hb
  exact False.elim ((not_le_of_gt ha') ha)

private lemma certify {a : ℕ} (h : Valid S f e 6 (sigma 1 (3^a)) (2*3^a))
    (ha : 2 ≤ a) (ha' : a < 22) (h11 : 11 ∈ S) : 74 < e ∧ Grow S f 1 := by
  have hpr := (h.hp 11 h11).1
  have h13 (p : ℕ) (hp : p ∈ S.erase 11) : 13 ≤ p := by
    by_contra! hh
    have ht : ∀ i : Fin 13, i.val.Prime → 11 ≤ i.val → i.val = 11 := by decide
    have hs := h.hp p (mem_of_mem_erase hp)
    exact (mem_erase.mp hp).1 (ht ⟨p,hh⟩ hs.1 hs.2)
  have hh := h.peel h11
  have hb : f 11 < 14 := by
    by_contra! h14
    have hn := (cutoff hh 13 (by decide) h13).1
    have hl : 2*3^2*11^14*13^5 ≤ 2*3^a*11^f 11*13^5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) ha))
        (Nat.pow_le_pow_right hpr.pos h14))
    exact (not_lt_of_ge (by decide : limit ≤ 2*3^2*11^14*13^5)) (hl.trans_lt hn)
  have hc := all_rows a (f 11) ha ha' (h.hf 11 h11) hb
  rw [cert,geom_eq Nat.prime_three,geom_eq hpr] at hc
  obtain ⟨he,hg⟩ := audit_ok 4 _ _ (11^f 11) 13 _ hh (pow_pos hpr.pos _) (by decide)
    h13 hc
  refine ⟨he,grow_cons h (by decide : 0 < 1) h11 (fun q hq => (h.hp q hq).2) (by omega) ?_⟩
  simpa using hg

private lemma sigma_split {T : Finset ℕ} (hp : ∀ p ∈ T, p.Prime ∧ 11 ≤ p)
    (a : ℕ) (f : ℕ → ℕ) : sigma 1 (3^a*X T f) = sigma 1 (3^a)*Y T f := by
  have hcop : Nat.Coprime 3 (X T f) := Nat.Coprime.prod_right (fun p h =>
    ((Nat.coprime_primes Nat.prime_three (hp p h).1).mpr (by have := (hp p h).2; omega)).pow_right _)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left a)]
  unfold X Y
  rw [isMultiplicative_sigma.map_prod (fun p => p^f p) T
    (fun p hm q hq hne => ((Nat.coprime_primes (hp p hm).1 (hp q hq).1).mpr hne).pow _ _)]

set_option maxHeartbeats 1300000 in
private lemma solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1.H3 := by
  intro n hn ho ha hdef h3 hcard ha2 ha' h5 h7 h11'
  have hn0 := ho.pos
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn0.ne'⟩
  let S := n.primeFactors.erase 3
  have hc : S.card = 6 := by have he : S.card + 1 = n.primeFactors.card := card_erase_add_one hm; omega
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ 11 ≤ p := by
    obtain ⟨hne,hm'⟩ := mem_erase.mp h
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm'
    refine ⟨hpr,?_⟩
    by_contra! hlt
    have hs : ∀ i : Fin 11, i.val.Prime → i.val ≠ 3 →
        i.val = 2 ∨ i.val = 5 ∨ i.val = 7 := by decide
    rcases hs ⟨p,hlt⟩ hpr hne with h | h | h
    · change p = 2 at h
      exact ho.not_two_dvd_nat (h ▸ hd)
    · change p = 5 at h
      exact h5 (h ▸ hd)
    · change p = 7 at h
      exact h7 (h ▸ hd)
  let f := fun p => n.factorization p
  have hf (p : ℕ) (h : p ∈ S) : 0 < f p :=
    (hp p h).1.factorization_pos_of_dvd hn0.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase h))
  let a := f 3
  change 2 ≤ a at ha2
  change a < 22 at ha'
  have h11d : 11 ∣ n := by simpa using h11'
  have h11 : 11 ∈ S := mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,h11d,hn0.ne'⟩⟩
  have heq : n = 3^a*X S f := by
    have hprod : (∏ p ∈ n.primeFactors, p^f p) = n := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [← mul_prod_erase _ _ hm] at hprod
    exact hprod.symm
  have hcop : Nat.Coprime 3 (X S f) := Nat.Coprime.prod_right (fun p h =>
    ((Nat.coprime_primes Nat.prime_three (hp p h).1).mpr (mem_erase.mp h).1.symm).pow_right _)
  have hsa : 2*n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hd : 9*X S f ∣ n := by rw [heq]; exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha2) (dvd_refl _)
  let e := sigma 1 n - 2*n
  have he : e < 2*X S f := excess_bound hn0 hdef Nat.prime_three (by omega : 0 < a) hcop heq
  have he' : e < n := by have := Nat.le_of_dvd hn0 hd; omega
  have hv : Valid S f e 6 (sigma 1 (3^a)) (2*3^a) := by
    refine ⟨hc,hp,hf,by positivity,by unfold e;omega,?_,?_,?_⟩
    · rw [mul_assoc,← heq]
      unfold limit
      omega
    · intro T ht
      have hx : 0 < X T f := prod_pos (fun q hq => pow_pos (hp q (ht.1 hq)).1.pos _)
      obtain ⟨q,hq⟩ := exists_of_ssubset ht
      have hdq : q ∣ X (S \ T) f := (dvd_pow_self _ (hf q hq.1).ne').trans
        (dvd_prod_of_mem (fun p => p^f p) (mem_sdiff.mpr hq))
      have he' : X (S \ T) f * X T f = X S f := prod_sdiff ht.1
      have hpos : 0 < X (S \ T) f := prod_pos (fun p hm => pow_pos (hp p (mem_sdiff.mp hm).1).1.pos _)
      have ht' : X T f < X S f := by
        rw [← he']
        exact lt_mul_of_one_lt_left hx ((hp q hq.1).1.one_lt.trans_le (Nat.le_of_dvd hpos hdq))
      have hmem : 3^a*X T f ∈ n.properDivisors := by
        rw [heq,Nat.mem_properDivisors]
        refine ⟨Nat.mul_dvd_mul_left _ ?_,Nat.mul_lt_mul_of_pos_left ht' (by positivity)⟩
        rw [← he']
        exact dvd_mul_left _ _
      rw [← sigma_split (T:=T) (fun p hm => hp p (ht.1 hm)),mul_assoc 2,
        sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
      exact Nat.add_lt_add_right (hdef _ hmem) _
    · have hs : sigma 1 n = sigma 1 (3^a)*Y S f := by rw [heq,sigma_split hp]
      rw [← hs,mul_assoc,← heq]
      unfold e
      omega
  obtain ⟨h74,hg⟩ := certify hv ha2 ha' h11
  have hr := (density hv h11 hg).high e (by omega) h74
  obtain ⟨t,ht,hs⟩ := hr
  apply pseudoperfect_of_excess_subset ha _ hs
  intro d hm
  exact Nat.mem_properDivisors.mpr ⟨(ht d hm).trans hd,
    (show d ≤ e by rw [← hs];exact single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hm).trans_lt he'⟩

end OMA.E470SevenEleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1.H3 := OMA.E470SevenEleven.solve
