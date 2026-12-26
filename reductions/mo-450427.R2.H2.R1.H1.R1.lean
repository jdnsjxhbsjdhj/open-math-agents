import OMAReductions.R_mo_450427_R2_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Chain

-- Reduction mo-450427.R2.H2.R1.H1.R1
-- Credit: @samuelsongsam

/-!
The adjacent odd/even swap preserves every path-edge sum and leaves
n-1 as the missing label in the odd-order seed. The two-prime
arithmetic below is reused from our R1 stage (lefttosolve2/open-math-agents#296491). The elementary prime count adapts the Mathlib Bertrand
proof credited to Patrick Stevens and Bolton Bailey under Apache-2.0.
The classical two-prime-in-a-dyadic-interval fact is weaker than the
second Ramanujan prime result described by Sondow, arXiv:0907.5232.
-/

namespace OMA.R_mo_450427_R2_H2_R1_H1_R1
open Nat
open OMA.S_mo_450427 (HasPrimeSumPath Admissible)
open scoped BigOperators

/-- Quantitative counterpart of Mathlib's Bertrand factorization bound:
keep the primes in (n,2n] and charge each of them at most 2n.
The factorization argument adapts Mathlib.NumberTheory.Bertrand (Apache-2.0,
Patrick Stevens and Bolton Bailey). -/
private theorem central_le_with_count (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤
      (2*n) ^ (sqrt (2*n) + (primeCounting (2*n) - primeCounting n)) * 4^(2*n/3) := by
  have hn0 : 0 < n := by omega
  have hb : 1 ≤ 2*n := by omega
  let S := primesLE (2*n)
  let X := primesLE (2*n/3)
  let f := fun p : ℕ => p ^ (centralBinom n).factorization p
  have he : (∏ p ∈ S, f p) = centralBinom n := by
    rw [← n.prod_pow_factorization_centralBinom]
    change (∏ p ∈ (Finset.range (2*n+1)).filter Nat.Prime, f p) = _
    apply Finset.prod_filter_of_ne
    intro p _ hp
    by_contra hnp
    exact hp (by simp [f, factorization_eq_zero_of_not_prime _ hnp])
  have hX : X ⊆ S.filter (· ≤ n) := by
    intro p hp
    have h := Nat.mem_primesLE.mp hp
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_primesLE.mpr ⟨by omega, h.2⟩, by omega⟩
  have hlow : (∏ p ∈ S.filter (· ≤ n), f p) = ∏ p ∈ X, f p := by
    symm
    apply Finset.prod_subset hX
    intro p hp hnot
    obtain ⟨hs, hpn⟩ := Finset.mem_filter.mp hp
    have hp' := Nat.mem_primesLE.mp hs
    have hbig : 2*n < 3*p := by
      have hh : ¬ p ≤ 2*n/3 := fun hh => hnot (Nat.mem_primesLE.mpr ⟨hh, hp'.2⟩)
      omega
    simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn hbig]
  have hsmall : (∏ p ∈ X, f p) ≤ (2*n)^sqrt (2*n) * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not X (· ≤ sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' (fun p _ => (?_ : f p ≤ 2*n))).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos hn0)
      have heq : (Finset.Icc 1 (sqrt (2*n))).card = sqrt (2*n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      apply pow_right_mono₀ hb
      refine le_trans ?_ heq.le
      apply Finset.card_le_card
      intro p hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h₁).2.one_lt.le,h₂⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' (fun p hp => (?_ : f p ≤ p))).trans ?_
      · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Nat.mem_primesLE.mp h₁).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp h₂))
      change _ ≤ ∏ p ∈ X, p
      exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        (fun p hp _ => (Nat.mem_primesLE.mp hp).2.one_lt.le)
  have hP : S.filter (fun p => ¬ p ≤ n) = S \ primesLE n := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, S, Nat.mem_primesLE]
    tauto
  have hC : (S.filter (fun p => ¬ p ≤ n)).card = primeCounting (2*n)-primeCounting n := by
    rw [hP, Finset.card_sdiff_of_subset (Nat.primesLE_mono (by omega : n ≤ 2*n))]
    simp
  have hhigh : (∏ p ∈ S.filter (fun p => ¬ p ≤ n), f p) ≤
      (2*n)^(primeCounting (2*n)-primeCounting n) := by
    refine (Finset.prod_le_prod' (fun p _ => (?_ : f p ≤ 2*n))).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos hn0)
    · rw [Finset.prod_const, hC]
  rw [← he, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ n), hlow]
  calc
    _ ≤ ((2*n)^sqrt (2*n) * 4^(2*n/3)) * (2*n)^(primeCounting (2*n)-primeCounting n) :=
      mul_le_mul' hsmall hhigh
    _ = _ := by rw [pow_add]; ac_rfl

/-- An explicit integer inequality certifies a prime-count lower bound,
without evaluating or enumerating primes. -/
private theorem count_gt_of_binomial_bound (n q : ℕ) (hn : 4 ≤ n)
    (cert : n * ((2*n)^(sqrt (2*n)+q) * 4^(2*n/3)) ≤ 4^n) :
    q < primeCounting (2*n) - primeCounting n := by
  by_contra! h
  have hm : (2*n)^(sqrt (2*n) + (primeCounting (2*n)-primeCounting n)) ≤
      (2*n)^(sqrt (2*n)+q) := pow_right_mono₀ (by omega : 1 ≤ 2*n) (by omega)
  have hu := (central_le_with_count n (by omega)).trans (Nat.mul_le_mul_right (4^(2*n/3)) hm)
  have hle := (Nat.mul_le_mul_left n hu).trans cert
  exact (Nat.not_lt_of_ge hle) (Nat.four_pow_lt_mul_centralBinom n (by omega))

/-- A compact version of the effective certificate: compare the exponents
of two, rather than constructing the potentially huge prime-count test. -/
private theorem count_gt_of_log_budget (n q : ℕ) (hn : 4 ≤ n)
    (budget : (Nat.log 2 (2*n)+1) * (1 + sqrt (2*n) + q) + 2*(2*n/3) ≤ 2*n) :
    q < primeCounting (2*n) - primeCounting n := by
  apply count_gt_of_binomial_bound n q hn
  let L := Nat.log 2 (2*n)+1
  let a := sqrt (2*n)+q
  let b := 2*n/3
  have h₁ : 2*n ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n)).le
  have h₂ : n ≤ 2^L := le_trans (by omega) h₁
  change n * ((2*n)^a * 4^b) ≤ 4^n
  calc
    _ ≤ 2^L * ((2^L)^a * 4^b) := by
      exact Nat.mul_le_mul h₂ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ _))
    _ = 2^(L*(1+a)+2*b) := by
      rw [Nat.mul_add L 1 a, Nat.mul_one L, pow_add 2 (L+L*a) (2*b),
          pow_add 2 L (L*a), pow_mul 2 L a, pow_mul 2 2 b]
      change 2^L * ((2^L)^a * 4^b) = (2^L * (2^L)^a) * 4^b
      ac_rfl
    _ ≤ 2^(2*n) := by
      apply pow_right_mono₀ (by decide : 1 ≤ (2 : ℕ))
      dsimp [L,a,b]
      simpa [Nat.add_assoc] using budget
    _ = 4^n := by rw [pow_mul]; rfl

private theorem dyadic (k : ℕ) (hk : 8 ≤ k) :
    3 * ((2*k+3)*(1+2^(k+2))) ≤ 4^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ 4 k]
    have ha : 2*(k+1)+3 ≤ 2*(2*k+3) := by omega
    have hb : 1+2^((k+1)+2) ≤ 2*(1+2^(k+2)) := by
      rw [show (k+1)+2 = (k+2)+1 by omega, Nat.pow_succ]
      omega
    calc
      _ ≤ 3 * ((2*(2*k+3))*(2*(1+2^(k+2)))) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul ha hb)
      _ = (3*((2*k+3)*(1+2^(k+2))))*4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right 4 ih

private theorem sqrt_budget (n : ℕ) (hn : 65536 ≤ n) :
    3 * ((Nat.log 2 (2*n)+1)*(1+sqrt (2*n))) ≤ n := by
  let k := Nat.log 4 n
  have hk : 8 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 4)
    (show 4^8 ≤ n from hn)
  have hlo : 4^k ≤ n := Nat.pow_le_of_le_log (by omega : n ≠ 0) le_rfl
  have hup : n < 4^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
  have hpow : 2*n < 2^(2*k+3) := by
    rw [show 2*k+3 = 2*(k+1)+1 by omega, Nat.pow_succ, pow_mul]
    change 2*n < 4^(k+1)*2
    omega
  have hlog : Nat.log 2 (2*n)+1 ≤ 2*k+3 := by
    have hp := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : 2*n ≠ 0)).2 hpow
    omega
  have hs : sqrt (2*n) ≤ 2^(k+2) := by
    have hh : 2*n < 2^(k+2)*2^(k+2) := by
      rw [← pow_add]
      exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    exact ((Nat.sqrt_lt).2 hh).le
  exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hlog (by omega))).trans ((dyadic k hk).trans hlo)

private theorem count_gt_one (n : ℕ) (hn : 65536 ≤ n) :
    1 < primeCounting (2*n) - primeCounting n := by
  apply count_gt_of_log_budget n 1 (by omega)
  have h := sqrt_budget n hn
  have hh : Nat.log 2 (2*n)+1 ≤ (Nat.log 2 (2*n)+1)*(1+sqrt (2*n)) := by
    simp
  have hd := Nat.div_mul_le_self (2*n) 3
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bounds_of_card (n : ℕ) (hc : 1 < primeCounting (2*n)-primeCounting n) :
    ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ∧ p ≤ 2*n ∧ n < q ∧ q ≤ 2*n := by
  let s := primesLE (2*n) \ primesLE n
  have hsub : primesLE n ⊆ primesLE (2*n) := primesLE_mono (by omega)
  have hs : 1 < s.card := by
    simpa only [s, Finset.card_sdiff_of_subset hsub, primesLE_card_eq_primeCounting] using hc
  obtain ⟨p,hp,q,hq,hnq⟩ := Finset.one_lt_card.mp hs
  simp only [s, Finset.mem_sdiff, mem_primesLE] at hp hq
  exact ⟨p,q,hnq,hp.1.2,hq.1.2,Nat.lt_of_not_ge (fun h => hp.2 ⟨h,hp.1.2⟩), hp.1.1,
    Nat.lt_of_not_ge (fun h => hq.2 ⟨h,hq.1.2⟩),hq.1.1⟩

private theorem pair_below (n : ℕ) (hn : 13 ≤ n) (hhi : n < 65536) :
    ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ∧ p ≤ 2*n ∧ n < q ∧ q ≤ 2*n := by
  by_cases h19 : n < 19
  · exact ⟨19,23,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h31 : n < 31
  · exact ⟨31,37,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h59 : n < 59
  · exact ⟨59,61,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h109 : n < 109
  · exact ⟨109,113,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h199 : n < 199
  · exact ⟨199,211,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h389 : n < 389
  · exact ⟨389,397,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h769 : n < 769
  · exact ⟨769,773,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h1523 : n < 1523
  · exact ⟨1523,1531,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h3037 : n < 3037
  · exact ⟨3037,3041,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h6067 : n < 6067
  · exact ⟨6067,6073,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h12113 : n < 12113
  · exact ⟨12113,12119,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h24203 : n < 24203
  · exact ⟨24203,24223,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  by_cases h48383 : n < 48383
  · exact ⟨48383,48397,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩
  exact ⟨96757,96763,by decide,by norm_num,by norm_num,by omega,by omega,by omega,by omega⟩

/-- Above the upstream finite base, every even top vertex has two candidates
for the last edge. The smaller branch is finite interval certificates,
not enumeration of paths. -/
private theorem two_primes (n : ℕ) (hn : 13 ≤ n) :
    ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ∧ p ≤ 2*n ∧ n < q ∧ q ≤ 2*n := by
  by_cases h : n < 65536
  · exact pair_below n hn h
  · exact bounds_of_card n (count_gt_one n (by omega))

open OMA.S_mo_450427



theorem swap_involutive : Function.Involutive (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) := by
  intro x
  by_cases h : x=0
  · subst x; decide
  · by_cases hx : x%2=0
    · have hh : (x-1)%2 ≠ 0 := by omega
      simp [hx,hh]
      omega
    · have hh : (x+1)%2 = 0 := by omega
      simp [hx,hh]

theorem swap_sum {x y : ℕ} (hx : 0<x) (hy : 0<y) (h : (x+y).Prime) (hne : x+y≠2) :
    (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) x + (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) y = x+y := by
  have hp := Nat.odd_iff.mp (h.odd_of_ne_two hne)
  dsimp only
  split <;> split <;> omega

theorem swap_mem {n x : ℕ} (hn : 2 ≤ n) (he : Even n) :
    x ∈ List.range' 1 (n-1) ↔ (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) x ∈ List.range' 1 (n-2) ++ [n] := by
  have hmod := Nat.even_iff.mp he
  simp only [List.mem_range'_1,List.mem_append,List.mem_singleton]
  split <;> omega

theorem swap_range {n : ℕ} (hn : 2≤n) (he : Even n) :
    ((List.range' 1 (n-1)).map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1)).Perm (List.range' 1 (n-2) ++ [n]) := by
  have nd₁ := (List.nodup_range' (s:=1) (n:=n-1) 1 (by decide)).map
    swap_involutive.injective
  have nd₂ : (List.range' 1 (n-2) ++ [n]).Nodup := by
    apply List.nodup_append.mpr
    exact ⟨List.nodup_range' 1 (by decide),List.nodup_singleton _,by simp; omega⟩
  apply (List.perm_ext_iff_of_nodup nd₁ nd₂).mpr
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (swap_mem hn he).mp hx
  · intro hy
    refine List.mem_map.mpr ⟨(fun x : ℕ => if x % 2 = 0 then x-1 else x+1) y, ?_, swap_involutive y⟩
    exact (swap_mem hn he).mpr (by rwa [swap_involutive y])

theorem swapped_chain {w : List ℕ} (hw : w.Nodup) (pos : ∀ x ∈ w, 0<x)
    (h : w.IsChain fun x y => (x+y).Prime) :
    (w.map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1)).IsChain fun x y => (x+y).Prime := by
  rw [List.isChain_map]
  induction w with
  | nil => simp
  | cons x w ih =>
    cases w with
    | nil => simp
    | cons y w =>
      rw [List.isChain_cons_cons] at h ⊢
      have hy : y ∈ y::w := by simp
      have hx₀ := pos x (by simp)
      have hy₀ := pos y (by simp)
      have hxy : x≠y := fun e => (List.nodup_cons.mp hw).1 (e ▸ hy)
      refine ⟨?_,ih (List.nodup_cons.mp hw).2 (fun t ht => pos t (List.mem_cons_of_mem _ ht)) h.2⟩
      rw [swap_sum hx₀ hy₀ h.1 (by omega)]
      exact h.1

/-- Swap adjacent odd/even labels on the shorter odd-order path. The
unused label is n−1, not n. Append that unused label at an independently
chosen prime-sum neighbor, without requiring 2n−1 to be prime. -/
private theorem even_penultimate_all {n a : ℕ} (hn : 14≤n) (he : Even n)
    (ha : a ∈ Finset.Icc 1 (n-2)) (ae : Even a) (ih : (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
    c ≠ d → Admissible m c d → HasPrimeSumPath m c d)) :
    HasPrimeSumPath n a (n-1) := by
  obtain ⟨p,q,hpq,hp,hq,hpl,hph,hql,hqh⟩ :=
    two_primes (n-1) (by omega)
  obtain ⟨r,hr,hrl,hrh,ha'⟩ : ∃ r, r.Prime ∧ n-1<r ∧ r≤2*(n-1) ∧ r-(n-1)≠a := by
    by_cases H : p-(n-1)=a
    · exact ⟨q,hq,hql,hqh,by omega⟩
    · exact ⟨p,hp,hpl,hph,H⟩
  let c := r-(n-1)
  have horm := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hnmod := Nat.even_iff.mp he
  have hamod := Nat.even_iff.mp ae
  have haRange := Finset.mem_Icc.mp ha
  have cmod : c%2=0 := by dsimp [c]; omega
  have cR : 2≤c ∧ c≤n-2 := by dsimp [c]; omega
  have cN : c≠a := ha'
  have adm : Admissible (n-1) (a-1) (c-1) :=
    ⟨Or.inl ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega)⟩,
      by omega,by omega⟩
  obtain ⟨w,wp,wh,wl,wc⟩ := ih (n-1) (a-1) (c-1) (by omega) (by omega)
    (Finset.mem_Icc.mpr (by omega)) (Finset.mem_Icc.mpr (by omega)) (by omega) adm
  have swA : (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) (a-1)=a := by
    have hodd : (a-1)%2≠0 := by omega
    simp only [hodd,if_false]
    omega
  have swC : (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) (c-1)=c := by
    have hodd : (c-1)%2≠0 := by omega
    simp only [hodd,if_false]
    omega
  have sp := (wp.map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1)).trans (swap_range (by omega) he)
  have sh : (w.map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1)).head? = some a := by simp [wh,swA]
  have sl : (w.map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1)).getLast? = some c := by simp [wl,swC]
  have sc := swapped_chain (wp.nodup_iff.mpr (List.nodup_range' 1 (by decide)))
    (fun x hx => by
      have h := List.mem_range'_1.mp ((wp.mem_iff).mp hx)
      omega) wc
  have bridge : (c+(n-1)).Prime := by rwa [show c+(n-1)=r by dsimp [c]; omega]
  have splitN : List.range' 1 n = (List.range' 1 (n-2) ++ [n-1]) ++ [n] := by
    calc
      _ = List.range' 1 (n-1) ++ [n] := by
        simpa only [show n-1+1=n by omega,show 1+(n-1)=n by omega] using
          (List.range'_1_concat (s:=1) (n:=n-1))
      _ = _ := by
        rw [show List.range' 1 (n-1) = List.range' 1 (n-2) ++ [n-1] by
          simpa only [show n-2+1=n-1 by omega,show 1+(n-2)=n-1 by omega] using
            (List.range'_1_concat (s:=1) (n:=n-2))]
  refine ⟨w.map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) ++ [n-1],?_,by simp [List.head?_append,sh],by simp,?_⟩
  · rw [splitN]
    exact (sp.append_right [n-1]).trans (by
      simpa [List.append_assoc] using (List.Perm.swap (n-1) n []).append_left (List.range' 1 (n-2)))
  · exact sc.append (List.isChain_singleton _) (by simp [sl,bridge])


private theorem evenChild :
    OMA.R_mo_450427_R2_H2_R1.H1 ↔ (∀ n a b : ℕ, 13 ≤ n → Even n →
    a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b → b+1 < n →
    Admissible n a b → (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
    c ≠ d → Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b) := by
  constructor
  · intro h n a b hn he ha hb hab hbn had ih
    exact h n a b hn he ha hb hab (by omega) had ih
  · intro h n a b hn he ha hb hab hbn had ih
    by_cases small : b+1<n
    · exact h n a b hn he ha hb hab small had ih
    · have eq : b = n-1 := by omega
      subst b
      have en := Nat.even_iff.mp he
      have ea : Even a := by
        rcases had.1 with ⟨ho,_,_⟩ | ⟨_,hor⟩
        · have := Nat.odd_iff.mp ho
          omega
        · apply Nat.not_odd_iff_even.mp
          intro h'
          have pf := Nat.even_iff.mp (hor.mp h')
          omega
      exact even_penultimate_all (by omega) he
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1,by omega⟩) ea ih


theorem range_bounds (k x : ℕ) (hk : Even k) :
    (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) x ∈ List.range' 1 k ↔ x ∈ List.range' 1 k := by
  have hmod := Nat.even_iff.mp hk
  simp only [List.mem_range'_1]
  split <;> omega

theorem map_even_range (k : ℕ) (hk : Even k) :
    ((List.range' 1 k).map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1)).Perm (List.range' 1 k) := by
  have nd : (List.range' 1 k).Nodup := List.nodup_range' 1 (by decide)
  apply (List.perm_ext_iff_of_nodup (nd.map swap_involutive.injective) nd).mpr
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (range_bounds k x hk).mpr hx
  · intro hy
    refine List.mem_map.mpr ⟨(fun x : ℕ => if x % 2 = 0 then x-1 else x+1) y,?_,swap_involutive y⟩
    exact (range_bounds k ((fun x : ℕ => if x % 2 = 0 then x-1 else x+1) y) hk).mp (by rwa [swap_involutive y])

theorem map_even_path {n a b : ℕ} (he : Even n) (h : HasPrimeSumPath n a b) :
    HasPrimeSumPath n ((fun x : ℕ => if x % 2 = 0 then x-1 else x+1) a) ((fun x : ℕ => if x % 2 = 0 then x-1 else x+1) b) := by
  obtain ⟨w,hp,ha,hb,hc⟩ := h
  refine ⟨w.map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1),(hp.map (fun x : ℕ => if x % 2 = 0 then x-1 else x+1)).trans (map_even_range n he),by simp [ha],by simp [hb],?_⟩
  exact swapped_chain (hp.nodup_iff.mpr (List.nodup_range' 1 (by decide)))
    (fun x hx => by have h := List.mem_range'_1.mp (hp.mem_iff.mp hx); omega) hc

theorem equivalent_even {n a b : ℕ} (he : Even n) :
    HasPrimeSumPath n a b ↔ HasPrimeSumPath n ((fun x : ℕ => if x % 2 = 0 then x-1 else x+1) a) ((fun x : ℕ => if x % 2 = 0 then x-1 else x+1) b) := by
  refine ⟨map_even_path he,fun h => ?_⟩
  have h₂ := map_even_path he h
  rwa [swap_involutive a,swap_involutive b] at h₂

/-- For a live even-order internal branch, swapping the two labels
does not move either outside [1,n−2]. Unless the odd smaller endpoint
is already paired with its immediate successor, the swapped pair is
again increasing with even smaller endpoint. -/
theorem normalize_odd_first {n a b : ℕ} (hn : 13≤n) (he : Even n)
    (ha : a ∈ Finset.Icc 1 n) (hb : b ∈ Finset.Icc 1 n)
    (hab : a<b) (hbn : b+1<n) (oddA : Odd a)
    (notPair : b≠a+1) (had : Admissible n a b) :
    (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) a ∈ Finset.Icc 1 n ∧ (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) b ∈ Finset.Icc 1 n ∧ (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) a < (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) b ∧
      (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) b + 1 < n ∧ Even ((fun x : ℕ => if x % 2 = 0 then x-1 else x+1) a) ∧ Admissible n ((fun x : ℕ => if x % 2 = 0 then x-1 else x+1) a) ((fun x : ℕ => if x % 2 = 0 then x-1 else x+1) b) := by
  have hnmod := Nat.even_iff.mp he
  have hamod := Nat.odd_iff.mp oddA
  have eb : Even b := by
    rcases had.1 with ⟨ho,_,_⟩ | ⟨_,hor⟩
    · have hno := Nat.odd_iff.mp ho
      omega
    · exact hor.mp oddA
  have hbmod := Nat.even_iff.mp eb
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  have aEq : (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) a = a+1 := by
    dsimp only
    split <;> omega
  have bEq : (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) b = b-1 := by simp [hbmod]
  rw [aEq,bEq]
  have ax : Even (a+1) := Nat.even_iff.mpr (by omega)
  have by' : Odd (b-1) := Nat.odd_iff.mpr (by omega)
  exact ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega),by omega,by omega,ax,
    ⟨Or.inr ⟨he,by simp only [Nat.odd_iff,Nat.even_iff]; omega⟩,by omega,by omega⟩⟩

theorem paired_swaps (i : ℕ) :
    (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) (2*i+1)=2*i+2 ∧ (fun x : ℕ => if x % 2 = 0 then x-1 else x+1) (2*i+2)=2*i+1 := by
  dsimp only
  have b : (2*i+2)%2=0 := by omega
  simp [b]

/-- Two disjoint representative families for the remaining even branch. -/
def H1 : Prop :=
  ∀ n a b : ℕ, 13 ≤ n → Even n →
    a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b → b+1 < n →
    Even a → Admissible n a b → (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
    c ≠ d → Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b

def H2 : Prop :=
  ∀ n a b : ℕ, 13 ≤ n → Even n →
    a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b → b+1 < n →
    Odd a → b = a+1 → Admissible n a b → (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
    c ≠ d → Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b

theorem exact_residual :
    (∀ n a b : ℕ, 13 ≤ n → Even n →
    a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b → b+1 < n →
    Admissible n a b → (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m →
    c ≠ d → Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b) ↔
      H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun n a b hn he ha hb hab hbn _ had ih => h n a b hn he ha hb hab hbn had ih,
      fun n a b hn he ha hb hab hbn _ _ had ih => h n a b hn he ha hb hab hbn had ih⟩
  · rintro ⟨fa,nb⟩ n a b hn he ha hb hab hbn had ih
    by_cases ae : Even a
    · exact fa n a b hn he ha hb hab hbn ae had ih
    have ao := Nat.not_even_iff_odd.mp ae
    by_cases eq : b=a+1
    · exact nb n a b hn he ha hb hab hbn ao eq had ih
    obtain ⟨ha',hb',hab',hbn',hae,had'⟩ := normalize_odd_first hn he ha hb hab hbn ao eq had
    exact (equivalent_even he).mpr (fa n _ _ hn he ha' hb' hab' hbn' hae had' ih)


theorem main : H1 → H2 → OMA.R_mo_450427_R2_H2_R1.H1 := by
  intro evenFirst paired
  exact evenChild.mpr (exact_residual.mpr ⟨evenFirst,paired⟩)

end OMA.R_mo_450427_R2_H2_R1_H1_R1
