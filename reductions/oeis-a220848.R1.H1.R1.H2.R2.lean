import OMAReductions.R_oeis_a220848_R1_H1_R1
import Mathlib

/-!
A220848. A local and reciprocal sieve for the even partner branch.

Credit: @qma951654-ctrl
The statement is by @mradon1337, and the parent split is due to
@tongjingqi (#103238) and @MBimrose (#231040). The four-divisor
evaluation uses the argument of @intellicoins1 (#142105).
The elementary six-divisor classification and common-prime elimination
below reuse the owner's earlier work in #278053, which also records
@PythonProgrammer77's observation on even inputs. This file depends
only on the merged parent, independently of that earlier submission.

The new point exclusions retain prime and residue conditions on two
distinct branches. A companion Jacobi test applies to every odd divisor
of the output minus one, including branches of larger divisor count.
The four hypotheses remain open. No unverified number-field calculation
is used in the Lean proof.
-/
namespace OMA.R_oeis_a220848_R1_H1_R1_H2_R2
open Finset OMA.S_oeis_a220848
theorem pop {D : Finset ℕ} {x : ℕ} (hx : x ∈ D) (ht : ∀ y ∈ D, y ≤ x) :
    (∑ d ∈ D, ∏ e ∈ D.filter (· ≤ d), e) = (∑ d ∈ (D.erase x), ∏ e ∈ (D.erase x).filter (· ≤ d), e) + ∏ d ∈ D, d := by
  rw [← sum_erase_add _ _ hx, filter_true_of_mem ht]
  congr 1
  apply sum_congr rfl
  intro d hd
  obtain ⟨hne,hd⟩ := mem_erase.mp hd
  have hdx := lt_of_le_of_ne (ht d hd) hne
  have e : D.filter (· ≤ d) = (D.erase x).filter (· ≤ d) := by
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨(lt_of_le_of_lt h.2 hdx).ne, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [e]

theorem tail_lt (D : Finset ℕ) (h : ∀ d ∈ D, 0 < d) :
    (∑ d ∈ D, ∏ e ∈ D.filter (· ≤ d), e) < 2 * ∏ d ∈ D, d := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert x D hmax ih =>
    have hn : x ∉ D := fun hx => (hmax x hx).false
    have hd : ∀ d ∈ D, 0 < d := fun d h' => h d (mem_insert_of_mem h')
    have hp : 0 < x := h x (mem_insert_self ..)
    rw [pop (mem_insert_self x D) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · exact (hmax y hy).le), erase_insert hn, prod_insert hn]
    by_cases h0 : D = ∅
    · simp [h0, hp]
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr h0
    have hx : 2 ≤ x := lt_of_le_of_lt (hd y hy) (hmax y hy)
    have hb := (ih hd).trans_le (Nat.mul_le_mul_right (∏ d ∈ D, d) hx)
    omega

theorem prod_sq (n : ℕ) : (∏ d ∈ n.divisors, d) ^ 2 = n ^ n.divisors.card := by
  rw [pow_two]
  conv_lhs => rhs; rw [← Nat.prod_div_divisors n (fun d => d)]
  rw [← prod_mul_distrib]
  exact (prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).trans
    (prod_const _)

theorem max_div {n d : ℕ} (hd : d ∈ n.divisors) : d ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1

theorem interval {n : ℕ} (hn : 1 < n) :
    (∏ d ∈ n.divisors, d) + (∏ d ∈ n.divisors, d) / n ≤ a n ∧ a n * n < (∏ d ∈ n.divisors, d) * (n+2) := by
  have hm := Nat.mem_divisors_self n (by omega)
  let S := n.divisors.erase n
  have e : a n = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) + (∏ d ∈ n.divisors, d) := pop hm (fun _ h => max_div h)
  have ep : (∏ d ∈ S, d) * n = (∏ d ∈ n.divisors, d) := prod_erase_mul _ (fun d => d) hm
  have hs : S.Nonempty := ⟨1,mem_erase.mpr ⟨by omega, Nat.one_mem_divisors.mpr (by omega)⟩⟩
  have e' := pop (S.max'_mem hs) (fun _ h => S.le_max' _ h)
  have hv := tail_lt S (fun _ h => Nat.pos_of_mem_divisors (mem_erase.mp h).2)
  rw [e]
  constructor
  · rw [← ep, Nat.mul_div_cancel _ (by omega : 0 < n)]
    omega
  · have hb := Nat.mul_lt_mul_of_pos_right hv (by omega : 0 < n)
    rw [mul_assoc, ep] at hb
    rw [add_mul, mul_add, mul_comm _ 2]
    omega

theorem root_window {n x k : ℕ} (hn : 1 < n) (hxn : x ≤ n)
    (hk : 2 ≤ k) (hP : (∏ d ∈ n.divisors, d) = x^k) :
    x^k ≤ a n ∧ a n < (x+1)^k := by
  obtain ⟨hlo,hhi⟩ := interval hn
  rw [hP] at hlo hhi
  refine ⟨(Nat.le_add_right _ _).trans hlo, Nat.lt_of_mul_lt_mul_right (hhi.trans_le ?_)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have he : x^2 * (n+2) ≤ (x+1)^2 * n := by
    nlinarith [Nat.mul_le_mul_left x hxn]
  rw [pow_add, pow_add]
  calc
    _ = x^2 * (n+2) * x^j := by ring
    _ ≤ ((x+1)^2 * n) * (x+1)^j := Nat.mul_le_mul he (Nat.pow_le_pow_left (by omega) j)
    _ = _ := by ring

theorem even_window {n k : ℕ} (hn : 1 < n) (hk : 2 ≤ k)
    (h : n.divisors.card = 2*k) :
    (∏ d ∈ n.divisors, d) = n^k ∧ n^k ≤ a n ∧ a n < (n+1)^k := by
  have hp := prod_sq n
  rw [h, mul_comm 2 k, pow_mul] at hp
  have e : (∏ d ∈ n.divisors, d) = n^k := Nat.mul_self_inj.mp (by simpa only [pow_two] using hp)
  exact ⟨e,root_window hn le_rfl hk e⟩

lemma large_proper_divisor {n : ℕ} (hn : 1 < n) :
    let z := n / n.minFac
    z ∈ n.divisors.erase n ∧ z * n.minFac = n ∧ ∀ d ∈ n.divisors.erase n, d ≤ z := by
  have h0 : 0 < n := by omega
  have hp := (Nat.minFac_prime hn.ne').two_le
  have hd := Nat.minFac_dvd n
  refine ⟨mem_erase.mpr ⟨(Nat.div_lt_self h0 hp).ne,
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,h0.ne'⟩⟩, Nat.div_mul_cancel hd, ?_⟩
  intro d hd'
  obtain ⟨hne, hmem⟩ := mem_erase.mp hd'
  have hdv := Nat.dvd_of_mem_divisors hmem
  have he := Nat.div_mul_cancel hdv
  have hlt := lt_of_le_of_ne (max_div hmem) hne
  have hq : 1 < n / d := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right d h
    omega
  have hmin := Nat.minFac_le_of_dvd hq (Nat.div_dvd_of_dvd hdv)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n.minFac)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right d hmin).trans he.le

lemma primepower_card {p : ℕ} (hp : p.Prime) (e : ℕ) : (p^e).divisors.card = e+1 := by
  rw [Nat.divisors_prime_pow hp,card_map,card_range]

lemma extract_min {n : ℕ} (hn : 1 < n) :
    ∃ e b : ℕ, 0 < e ∧ 0 < b ∧ n=n.minFac^e*b ∧
      n.divisors.card = (e+1)*b.divisors.card ∧ ¬ n.minFac ∣ b := by
  let p := n.minFac
  let e := n.factorization p
  let b := ordCompl[p] n
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have he : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
  have hb : 0 < b := Nat.ordCompl_pos p (by omega)
  have prod : p^e*b=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcp : p.Coprime b := Nat.coprime_ordCompl hp (by omega : n ≠ 0)
  have h := (hcp.pow_left e).card_divisors_mul
  rw [prod,primepower_card hp] at h
  exact ⟨e,b,he,hb,prod.symm,h,hp.coprime_iff_not_dvd.mp hcp⟩

lemma prime_count {n t : ℕ} (hn : 1 < n) (ht : t.Prime) (hc : n.divisors.card=t) :
    n=n.minFac^(t-1) := by
  obtain ⟨e,b,he,_,h,hc',_⟩ := extract_min hn
  rw [hc] at hc'
  have he' := ht.eq_one_or_self_of_dvd (e+1) ⟨_,hc'⟩
  have het : e+1=t := he'.resolve_left (by omega)
  have hb : b.divisors.card=1 := by
    rw [het] at hc'
    apply Nat.eq_of_mul_eq_mul_left ht.pos
    exact hc'.symm.trans (mul_one t).symm
  rw [(Nat.divisors_card_eq_one_iff b).mp hb,mul_one,show e=t-1 by omega] at h
  exact h

lemma composite_six {n : ℕ} (hn : 1 < n) (hc : n.divisors.card=6) :
    ∃ q : ℕ, n.minFac < q ∧ q ∣ n ∧
    (∀ v : ℕ, v ∣ n → n.minFac < v → q ≤ v) ∧
    a n = 1+n.minFac+n.minFac*q+n.minFac*n+n^2+n^3 := by
  let S := n.divisors.erase n
  let z := n/n.minFac
  let T := S.erase z
  have h0 : 0 < n := by omega
  have hnmem := Nat.mem_divisors_self n h0.ne'
  obtain ⟨hzmem,hz,hzmax⟩ := large_proper_divisor hn
  change z ∈ S at hzmem
  change z * n.minFac = n at hz
  have hScard : S.card = n.divisors.card - 1 := card_erase_of_mem hnmem
  have hTcard : T.card = S.card - 1 := card_erase_of_mem hzmem
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  let w := T.max' hT
  let q := n / w
  let U := T.erase w
  have hwmem : w ∈ T := T.max'_mem hT
  have hwmax : ∀ d ∈ T, d ≤ w := fun d hd => T.le_max' _ hd
  have hUcard : U.card = T.card - 1 := card_erase_of_mem hwmem
  have hm : w ∈ S := (mem_erase.mp hwmem).2
  have hwm : w ∈ n.divisors := (mem_erase.mp hm).2
  have hw : w*q = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hwm)
  have hwz : w < z := lt_of_le_of_ne (hzmax _ hm) (mem_erase.mp hwmem).1
  have hp := (Nat.minFac_prime hn.ne').two_le
  have hpq : n.minFac < q := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left w h
    have h₂ := Nat.mul_lt_mul_of_pos_right hwz (show 0 < n.minFac by omega)
    omega
  have hq : ∀ v : ℕ, v ∣ n → n.minFac < v → q ≤ v := by
    intro v hv hlt
    let d := n/v
    have hd : d*v = n := Nat.div_mul_cancel hv
    have hdm : d ∈ S := mem_erase.mpr ⟨(Nat.div_lt_self h0 (by omega : 1<v)).ne,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv,h0.ne'⟩⟩
    have hdne : d ≠ z := by
      intro he
      have hpos : 0 < z := by omega
      rw [he] at hd
      exact hlt.ne (Nat.eq_of_mul_eq_mul_left hpos (hz.trans hd.symm))
    have hdw := hwmax d (mem_erase.mpr ⟨hdne,hdm⟩)
    have hwp := Nat.pos_of_mem_divisors hwm
    apply Nat.le_of_mul_le_mul_left _ hwp
    rw [hw, ← hd]
    exact Nat.mul_le_mul_right _ hdw
  let B := ∏ d ∈ S, d
  let C := ∏ d ∈ T, d
  let D := ∏ d ∈ U, d
  let E := (∑ d ∈ U, ∏ e ∈ U.filter (· ≤ d), e)
  have hB : n*B = (∏ d ∈ n.divisors, d) := mul_prod_erase _ id hnmem
  have hC : z*C = B := mul_prod_erase _ id hzmem
  have hD : w*D = C := mul_prod_erase _ id hwmem
  have hC' : n*C = n.minFac*B := by
    rw [← hC, ← mul_assoc, mul_comm n.minFac z, hz]
  have hD' : n*D = q*C := by rw [← hD, ← hw]; ring
  have pos : ∀ d ∈ U, 0 < d := fun d h => Nat.pos_of_mem_divisors
      (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h)))
  have hne : U.Nonempty := card_pos.mp (by omega)
  have hone : 1 ∈ T := by
    have hw0 := Nat.pos_of_mem_divisors hwm
    have h1 : 1 ∈ S := mem_erase.mpr ⟨hn.ne,Nat.one_mem_divisors.mpr h0.ne'⟩
    exact mem_erase.mpr ⟨by omega,h1⟩
  have hu : 1 < w := by
    obtain ⟨d,hd⟩ := hne
    have he := pos d hd
    have h1 := (mem_erase.mp hd).1
    have h2 := hwmax d (mem_of_mem_erase hd)
    omega
  have hP : (∏ d ∈ n.divisors, d) = n^3 := (even_window hn (by decide : 2 ≤ 3) hc).1
  have hBn : B=n^2 := Nat.eq_of_mul_eq_mul_left h0 (by rw [hB,hP];ring)
  have hCn : C=n.minFac*n := Nat.eq_of_mul_eq_mul_left h0 (by rw [hC',hBn];ring)
  have hDn : D=n.minFac*q := Nat.eq_of_mul_eq_mul_left h0 (by rw [hD',hCn];ring)
  have h1 : 1 ∈ U := mem_erase.mpr ⟨hu.ne,hone⟩
  let W := U.erase 1
  have hWc : W.card = U.card - 1 := card_erase_of_mem h1
  have hW : W.Nonempty := card_pos.mp (by omega)
  let v := W.max' hW
  have hv : v ∈ W := W.max'_mem hW
  have hv' : v ∈ U := mem_of_mem_erase hv
  have hv1 : 1 < v := lt_of_le_of_ne (pos _ hv') (mem_erase.mp hv).1.symm
  have hvw : v < w := lt_of_le_of_ne (hwmax _ (mem_of_mem_erase hv'))
    (mem_erase.mp hv').1
  have hmin : n.minFac ≤ v := Nat.minFac_le_of_dvd hv1 (Nat.dvd_of_mem_divisors
    (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv'))))
  have hpU : n.minFac ∈ U := by
    have hzn : z < n := Nat.div_lt_self h0 hp
    have hpm := Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n,h0.ne'⟩
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hpm⟩⟩⟩
  have hW1 : n.minFac ∈ W := mem_erase.mpr ⟨by omega,hpU⟩
  have hpair : (W.erase n.minFac).card=1 := by rw [card_erase_of_mem hW1]; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hpair
  have hjw : j ∈ W.erase n.minFac := by rw [hj]; simp
  have hj' : j ∈ W := mem_of_mem_erase hjw
  have hjm : j ∈ U := mem_of_mem_erase hj'
  have h1j := (mem_erase.mp hj').1
  have hpj := (mem_erase.mp hjw).1
  have hset : U={1,n.minFac,j} := by
    rw [← hj,insert_erase hW1,insert_erase h1]
  have hjq : j=q := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < n.minFac)
    unfold D at hDn
    rw [hset] at hDn
    simpa [Ne.symm h1j,Ne.symm hpj,show 1 ≠ n.minFac by omega] using hDn
  rw [hjq] at hset
  have hE : E=1+n.minFac+n.minFac*q := by
    have h1p : 1 ≠ n.minFac := by omega
    have h1q : 1 ≠ q := by omega
    have hpqn : n.minFac ≠ q := by omega
    have hqU : q ∈ U := by rw [hset]; simp
    have hqmax : ∀ d ∈ U, d ≤ q := by
      rw [hset]
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      omega
    have he' : U.erase q = {1,n.minFac} := by
      rw [hset,erase_insert_of_ne h1q,erase_insert_of_ne hpqn,erase_singleton]
      simp
    have hPmax : ∀ d ∈ ({1,n.minFac} : Finset ℕ), d ≤ n.minFac := by
      intro d hd
      simp only [mem_insert,mem_singleton] at hd
      omega
    have hsmall : (∑ d ∈ ({1,n.minFac} : Finset ℕ), ∏ e ∈ ({1,n.minFac} : Finset ℕ).filter (· ≤ d), e) = 1+n.minFac := by
      rw [pop (by simp : n.minFac ∈ ({1,n.minFac} : Finset ℕ)) hPmax,
        erase_insert_of_ne h1p, erase_singleton, prod_insert (by simpa using h1p)]
      simp
    unfold E
    rw [pop hqU hqmax,he',hsmall]
    exact congrArg ((1+n.minFac)+·) hDn
  have hfirst : a n = (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) + (∏ d ∈ n.divisors, d) := pop hnmem (fun _ hd => max_div hd)
  have hsecond : (∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e) = (∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e) + B := pop hzmem hzmax
  have hthird : (∑ d ∈ T, ∏ e ∈ T.filter (· ≤ d), e) = E + C := pop hwmem hwmax
  refine ⟨q,hpq,⟨w,by rw [mul_comm]; exact hw.symm⟩,hq,?_⟩
  rw [hfirst,hsecond,hthird,hP,hBn,hCn,hE]

private lemma square_divisors {p : ℕ} (hp : p.Prime) :
    (p^2).divisors = {1, p, p^2} := by
  rw [Nat.divisors_prime_pow hp]
  norm_num [show Finset.range 3 = {0,1,2} by decide, Finset.map_insert]

private lemma square_divisors_card {p : ℕ} (hp : p.Prime) :
    (p^2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma composite_factors {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    let p := n.minFac
    let q := n/p
    p.Prime ∧ 1 < q ∧ p ≤ q ∧ q < n ∧ p*q = n ∧
      ({1,p,q,n} : Finset ℕ) ⊆ n.divisors := by
  let p := n.minFac
  let q := n/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hqd : q ∣ n := Nat.div_dvd_of_dvd hpd
  have hpn : p < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hc (h ▸ hp))
  have he : p*q=n := Nat.mul_div_cancel' hpd
  have hq1 : 1 < q := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  refine ⟨hp,hq1,Nat.minFac_le_of_dvd hq1 hqd,Nat.div_lt_self (by omega) hp.one_lt,he,?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  · exact Nat.mem_divisors.mpr ⟨hpd,by omega⟩
  · exact Nat.mem_divisors.mpr ⟨hqd,by omega⟩
  · exact Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩

private lemma card_four_of_ordered {p q n : ℕ} (hp : 1 < p) (hpq : p < q) (hqn : q < n) :
    ({1,p,q,n} : Finset ℕ).card = 4 := by
  have h₁ : (1 : ℕ) ∉ ({p,q,n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₂ : p ∉ ({q,n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₃ : q ∉ ({n} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  simp only [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
    Finset.card_insert_of_notMem h₃, Finset.card_singleton]

private lemma nonprime_of_card_three_or_four {n : ℕ} (hcard : 3 ≤ n.divisors.card) :
    1 < n ∧ ¬ n.Prime := by
  have hn : 1 < n := by have := Nat.card_divisors_le_self n; omega
  refine ⟨hn,fun hp => ?_⟩
  rw [hp.divisors, Finset.card_insert_of_notMem, Finset.card_singleton] at hcard
  · omega
  · simp [hp.ne_one.symm]

/-- The divisors of an index with four divisors are its least prime factor,
the complementary factor, and the two endpoints. -/
lemma four_divisors {n : ℕ} (hcard : n.divisors.card = 4) :
    let p := n.minFac
    let q := n/p
    p.Prime ∧ p < q ∧ q < n ∧ p*q=n ∧ n.divisors = {1,p,q,n} := by
  obtain ⟨hn,hc⟩ := nonprime_of_card_three_or_four (by omega : 3 ≤ n.divisors.card)
  let p := n.minFac
  let q := n/p
  obtain ⟨hp,hq1,hpq,hqn,he,hsub⟩ := composite_factors hn hc
  change p.Prime at hp
  change p ≤ q at hpq
  change q < n at hqn
  change p*q = n at he
  change ({1,p,q,n} : Finset ℕ) ⊆ n.divisors at hsub
  have hlt : p < q := by
    by_contra! h
    have hh : q = p := by omega
    have hn' : n = p^2 := by simpa [hh, pow_two] using he.symm
    rw [hn',square_divisors_card hp] at hcard
    omega
  change p.Prime ∧ p < q ∧ q < n ∧ p*q=n ∧ n.divisors = {1,p,q,n}
  have hsize := card_four_of_ordered hp.one_lt hlt hqn
  exact ⟨hp,hlt,hqn,he,(Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩

lemma count4 {n : ℕ} (hcard : n.divisors.card = 4) :
    a n = 1 + n.minFac + n + n^2 := by
  obtain ⟨hp,hpq,hqn,he,hs⟩ := four_divisors hcard
  let p := n.minFac
  let q := n/p
  change p < q at hpq
  change q < n at hqn
  change p*q = n at he
  change n.divisors = {1,p,q,n} at hs
  change a n = 1+p+n+n^2
  have hp1 : 1 < p := hp.one_lt
  have h₁ : (1 : ℕ) ∉ ({p,q,n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₂ : p ∉ ({q,n} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₃ : q ∉ ({n} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h₄ : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h₅ : (1 : ℕ) ∉ ({p,q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h₆ : p ∉ ({q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [a, hs]
  simp (disch := omega) [sum_insert h₁, sum_insert h₂, sum_insert h₃,
    Finset.filter_insert, Finset.filter_singleton,
    prod_insert h₁, prod_insert h₂, prod_insert h₃, prod_insert h₄, prod_insert h₅, prod_insert h₆,
    show ¬p ≤ 1 by omega, show ¬q ≤ 1 by omega, show ¬n ≤ 1 by omega,
    show ¬q ≤ p by omega, show ¬n ≤ p by omega, show ¬n ≤ q by omega,
    show p ≤ q by omega, show p ≤ n by omega, show q ≤ n by omega,
    show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ n by omega]
  nlinarith [congrArg (· * n) he]

lemma value_four {n : ℕ} (_hn : 1 < n) (hc : n.divisors.card = 4) :
    a n=n^2+n+n.minFac+1 := by rw [count4 hc];ring

lemma two_min_even {n : ℕ} (hn : 1 < n) (he : Even n) : n.minFac=2 := by
  have h := Nat.minFac_le_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp he)
  have := (Nat.minFac_prime hn.ne').two_le
  omega

lemma small_cubic_parameters {p b c k : ℕ}
    (hp : 2 ≤ p) (hpb : p < b) (hc : 0 < c)
    (hK : p^3+k=b^2*c^2) (he : k*b^2=2*p*b*c+p^2+c) :
    c < p ∧ ∃ w : ℕ, 0 < w ∧ w < p ∧ b*w=p^2+c ∧
      k*b=2*p*c+w ∧ k ≤ 2*c ∧ c^2 ≤ p ∧ b ∣ 2*k+w := by
  have hb : 3 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have h1 : k < 3*c+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b^2)
    have h2 := Nat.pow_le_pow_left hpb.le 2
    have h3 := Nat.mul_le_mul_right (b*c) hpb.le
    have h6 := Nat.mul_lt_mul_of_pos_left (show 1 < b^2 by nlinarith) hc
    linarith only [h6,he,h2,h3]
  have hcp : c < p := by
    by_contra! h
    have h2 : p^3 ≤ b*c^2 := by
      have := Nat.mul_le_mul hpb.le (Nat.pow_le_pow_left h 2)
      linarith
    have h3 : b+6 ≤ b^2 := by nlinarith
    have h4 := Nat.mul_le_mul_right (c^2) h3
    nlinarith only [hc,h1,hK,h2,h4]
  have hd : b ∣ p^2+c := by
    have ht : b ∣ 2*p*b*c := ⟨2*p*c,by ring⟩
    apply (Nat.dvd_add_iff_right ht).mpr
    rw [← add_assoc,← he]
    exact ⟨k*b,by ring⟩
  obtain ⟨w,hw⟩ := hd
  have hw0 : 0 < w := by
    by_contra! h
    rw [show w=0 by omega,mul_zero] at hw
    omega
  have hwp : w < p := by nlinarith [Nat.mul_le_mul_right p (show p+1 ≤ b by omega)]
  have hkb : k*b=2*p*c+w := by
    apply Nat.eq_of_mul_eq_mul_right hb0
    linarith only [he,hw]
  have hk : k ≤ 2*c := by
    by_contra! h
    have h2 := Nat.mul_le_mul_right b (show 2*c+1 ≤ k by omega)
    have h3 := Nat.mul_le_mul_right c hpb.le
    linarith only [hkb,h2,h3,hwp,hpb]
  have hsmall : c^2 ≤ p := by
    by_contra! h
    have h2 := Nat.mul_le_mul_left (b^2) (show p+1 ≤ c^2 by omega)
    have h3 := Nat.mul_le_mul_right p (Nat.pow_le_pow_left hpb.le 2)
    nlinarith only [hK,h2,h3,hcp,hpb,hk,hb]
  have h4 : k+p^3 ≡ 0 [MOD b] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [add_comm,hK]
    exact ⟨b*c^2,by ring⟩
  have h5 : p*c+p^3 ≡ 0 [MOD b] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨p*w,by linarith only [congrArg (p*·) hw]⟩
  have h6 : k ≡ p*c [MOD b] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl (p^3)) (h4.trans h5.symm)
  have h7 := (h6.mul_left 2).add_right w
  rw [← mul_assoc,← hkb] at h7
  have h8 : b ∣ 2*k+w := Nat.modEq_zero_iff_dvd.mp
    (h7.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
  exact ⟨hcp,w,hw0,hwp,hw.symm,hkb,hk,hsmall,h8⟩

lemma no_shared_square_parameters {p b c : ℕ}
    (hp : p.Prime) (hb : b.Prime) (hpb : p < b) (hc : 0 < c) (hcodd : Odd c)
    (he : c^2*b^4=p^3*b^2+2*p*b*c+p^2+c) : False := by
  have hp2 := hp.two_le
  have hb0 := hb.pos
  have hle : p^3 ≤ b^2*c^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^2 by positivity)
    linarith only [he,show 0 ≤ 2*p*b*c+p^2+c by positivity]
  obtain ⟨k,hK⟩ := Nat.exists_eq_add_of_le hle
  have hkb : k*b^2=2*p*b*c+p^2+c := by
    linarith only [he,congrArg (·*b^2) hK]
  obtain ⟨hcp,w,hw0,hwp,hw,_,hk,hsmall,hd⟩ := small_cubic_parameters hp2 hpb hc hK.symm hkb
  rcases hp.eq_two_or_odd' with h2 | hpodd
  · have hc1 : c=1 := by omega
    rw [hc1,h2] at hK hw
    norm_num at hK hw
    have hw1 : w=1 := by omega
    rw [hw1,mul_one] at hw
    rw [hw] at hK
    norm_num at hK
    omega
  have hbo : Odd b := hb.eq_two_or_odd'.resolve_left (by omega)
  have hwEven : Even w := by
    have h := (hpodd.pow (n:=2)).add_odd hcodd
    rw [← hw,Nat.even_mul] at h
    exact h.resolve_left (Nat.not_even_iff_odd.mpr hbo)
  have h4 : 4*c ≤ b := by
    by_contra! h
    have hc4 : c ≤ 3 := by nlinarith
    rw [Nat.odd_iff] at hcodd hpodd hbo
    have hcase : c=1 ∨ c=3 := by omega
    rcases hcase with h1 | h3
    · omega
    rw [h3] at hsmall
    have hp9 : p=9 := by omega
    rw [hp9] at hp
    exact (by decide : ¬Nat.Prime 9) hp
  have heq := Nat.eq_of_dvd_of_lt_two_mul (by omega : 2*k+w ≠ 0) hd (by omega)
  rw [Nat.even_iff] at hwEven
  rw [Nat.odd_iff] at hbo
  omega

lemma six_large_square_equation {p b h : ℕ}
    (hp : p.Prime) (hb : b.Prime) (hh : h.Prime)
    (hpb : p < b) (hbh : b < h)
    (he : 1+p+p*b+p*(p*b^2)+(p*b^2)^2+(p*b^2)^3=(p*h)^2+p*h+p+1) :
    False := by
  have hp2 := hp.two_le
  have hbo := hb.eq_two_or_odd'.resolve_left (by omega)
  have hho := hh.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hbh.le
  let L := p*(h+b)+1
  have heq : d*L=b^4*(p*(1+p*b^2)) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    unfold L
    rw [hd] at he ⊢
    linarith only [he]
  have hnd : ¬ b ∣ d := by
    intro h
    have hb' := dvd_add (dvd_refl b) h
    rw [← hd] at hb'
    exact hbh.ne ((Nat.prime_dvd_prime_iff_eq hb hh).mp hb')
  have hdiv : b^4 ∣ L := ((hb.coprime_iff_not_dvd.mpr hnd).pow_left 4).dvd_of_dvd_mul_left
    ⟨_,heq⟩
  obtain ⟨c,hc⟩ := hdiv
  have hcodd : Odd c := by
    have hl : Odd L := (hho.add_odd hbo).mul_left p |>.add_odd odd_one
    rw [hc,Nat.odd_mul] at hl
    exact hl.2
  have hcpos : 0 < c := by rw [Nat.odd_iff] at hcodd;omega
  have hcd : c*d=p*(1+p*b^2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b^4 by have := hb.pos;positivity)
    rw [← heq,hc]
    ring
  apply no_shared_square_parameters hp hb hpb hcpos hcodd
  unfold L at hc
  rw [hd] at hc
  linarith only [congrArg (c*·) hc,congrArg (p*·) hcd]

theorem four_above_cube {n p : ℕ} (hc : n.divisors.card=4) (hpn : n.minFac=p)
    (hn : p^3 < n) : ∃ h : ℕ, h.Prime ∧ n=p*h := by
  have hn1 : 1 < n := by have := Nat.card_divisors_le_self n;omega
  obtain ⟨e,b,he,hb,heq,hcard,_⟩ := extract_min hn1
  rw [hc] at hcard
  rw [hpn] at heq
  have hb2 : 2 ≤ b.divisors.card := by
    have hb1 : 1 ≤ b.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hb.ne'⟩
    by_contra! h1
    have hone : b.divisors.card=1 := by omega
    rw [hone,mul_one] at hcard
    rw [(Nat.divisors_card_eq_one_iff b).mp hone,show e=3 by omega,mul_one] at heq
    omega
  have he1 : e=1 := by nlinarith
  rw [he1,pow_one] at heq
  rw [he1] at hcard
  have hb' : 1 < b := by have := Nat.card_divisors_le_self b;omega
  have hbp := prime_count hb' (by decide : Nat.Prime 2) (by omega)
  norm_num at hbp
  exact ⟨b,hbp.symm ▸ Nat.minFac_prime hb'.ne',heq⟩

lemma third_of_large_square {m p b : ℕ} (hm : m=p*b^2) (hp : p.Prime)
    (hb : b.Prime) (hpb : p < b) (hpm : m.minFac=p)
    (hD : m.divisors.card=6) :
    a m = 1+p+p*b+p*m+m^2+m^3 := by
  have hm1 : 1 < m := by have := Nat.card_divisors_le_self m;omega
  obtain ⟨q,hq,hqd,hmin,ha⟩ := composite_six hm1 hD
  rw [hpm] at hq hmin ha
  have hbd : b ∣ m := ⟨p*b,by rw [hm];ring⟩
  have hle := hmin b hbd hpb
  have heq : q=b := by
    by_contra! h
    have hn : ¬ b ∣ q := fun h' => h (le_antisymm hle (Nat.le_of_dvd (by omega) h'))
    rw [hm] at hqd
    have hd := ((hb.coprime_iff_not_dvd.mpr hn).symm.pow_right 2).dvd_of_dvd_mul_right hqd
    exact (not_le_of_gt hq) (Nat.le_of_dvd hp.pos hd)
  rw [heq] at ha
  exact ha

theorem six_four_large_square {m n p b : ℕ} (hlt : m < n)
    (hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (hp : p.Prime) (hb : b.Prime) (hpb : p < b) (hm : m=p*b^2)
    (hpm : m.minFac=p) (hpn : n.minFac=p) : a m ≠ a n := by
  intro he
  have hm1 : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hcube : p^3 < n := by
    have := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpb (by decide : 2 ≠ 0)) hp.pos
    rw [hm] at hlt; linarith only [this,hlt]
  obtain ⟨h,hh,hn⟩ := four_above_cube hs hpn hcube
  have hbh : b < h := by
    rw [hm,hn] at hlt
    have := Nat.lt_of_mul_lt_mul_left hlt
    nlinarith
  rw [third_of_large_square hm hp hb hpb hpm hD,value_four (by omega) hs,hpn,hm,hn] at he
  exact six_large_square_equation hp hb hh hpb hbh he

lemma six_shapes {m p : ℕ} (hD : m.divisors.card=6) (hp : m.minFac=p) :
    m=p^5 ∨ ∃ b : ℕ, b.Prime ∧ p < b ∧ (m=p*b^2 ∨ m=p^2*b) := by
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  obtain ⟨e,y,he,hy,heq,hd,hnd⟩ := extract_min hm
  rw [hD] at hd
  rw [hp] at heq hnd
  by_cases h1 : y=1
  · rw [h1,show (1:ℕ).divisors.card=1 by simp,mul_one] at hd
    left
    rw [h1,mul_one,show e=5 by omega] at heq
    exact heq
  have h2 : 2 ≤ y.divisors.card := by
    have hne := mt (Nat.divisors_card_eq_one_iff y).mp h1
    have h0 : 1 ≤ y.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hy.ne'⟩
    omega
  have he' : e ≤ 2 := by nlinarith
  have hy' : 1 < y := by omega
  have hb := Nat.minFac_prime hy'.ne'
  have hby := Nat.minFac_dvd y
  have hbd := hby.trans (show y ∣ m from ⟨_,by rw [mul_comm];exact heq⟩)
  have hpb : p < y.minFac := by
    rw [← hp] at hnd ⊢
    exact lt_of_le_of_ne (Nat.minFac_le_of_dvd hb.one_lt hbd)
      (fun hee => hnd (by rw [hee];exact hby))
  refine Or.inr ⟨y.minFac,hb,hpb,?_⟩
  rcases (show e=1 ∨ e=2 by omega) with h | h
  · rw [h] at hd heq
    have hy2 : y=y.minFac^2 := prime_count hy' (by decide : Nat.Prime 3) (by omega)
    left
    rw [pow_one] at heq
    exact heq.trans (congrArg (p*·) hy2)
  · rw [h] at hd heq
    have hy1 := prime_count hy' (by decide : Nat.Prime 2) (by omega)
    norm_num at hy1
    exact Or.inr (heq.trans (congrArg (p^2*·) hy1))

lemma six_beyond_cube {m p : ℕ} (hD : m.divisors.card=6) (hp : m.minFac=p) :
    p^3 < m := by
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hp' : p.Prime := hp ▸ Nat.minFac_prime hm.ne'
  rcases six_shapes hD hp with he | ⟨b,_,hb,he | he⟩
  · rw [he]; exact Nat.pow_lt_pow_right hp'.one_lt (by decide)
  · rw [he,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hb (by decide)) hp'.pos
  · rw [he,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hb (pow_pos hp'.pos _)

lemma no_p_square_third {m n p q : ℕ} (hlt : m < n)
    (hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (hpm : m.minFac=p) (hpn : n.minFac=p) (hq : p ∣ q)
    (ha : a m = 1+p+p*q+p*m+m^2+m^3) : a m ≠ a n := by
  intro he
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  have hp : p.Prime := hpm ▸ Nat.minFac_prime hm.ne'
  have hm3 := six_beyond_cube hD hpm
  obtain ⟨h,hh,hn⟩ := four_above_cube hs hpn (hm3.trans hlt)
  obtain ⟨x,hx⟩ := hq
  have hpd : p ∣ m := hpm ▸ Nat.minFac_dvd m
  obtain ⟨y,hy⟩ := hpd
  rw [ha,value_four (by omega) hs,hpn,hn,hx,hy] at he
  have he' : p*(x+y+y^2+p*y^3)=h*(p*h+1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linarith only [he]
  have hd : p ∣ h*(p*h+1) := ⟨_,he'.symm⟩
  rcases hp.dvd_mul.mp hd with h1 | h2
  · have hph := (Nat.prime_dvd_prime_iff_eq hp hh).mp h1
    rw [hph] at hn hm3
    have hle := Nat.pow_le_pow_right hh.pos (show 2 ≤ 3 by decide)
    rw [sq] at hle
    omega
  have h1 := (Nat.dvd_add_iff_right (dvd_mul_right p h)).mpr h2
  exact hp.not_dvd_one h1

theorem shared_six_reduction {m n : ℕ} (hlt : m < n)
    (hD : m.divisors.card=6) (hs : n.divisors.card=4)
    (hsame : n.minFac=m.minFac) (he : a m=a n) :
    ∃ b : ℕ, b.Prime ∧ m.minFac < b ∧ b < m.minFac^2 ∧ m=m.minFac^2*b := by
  have hm : 1 < m := by have := Nat.card_divisors_le_self m;omega
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  obtain ⟨q,hq,hqd,hmin,ha⟩ := composite_six hm hD
  have hnd : ¬ p ∣ q := fun hd => no_p_square_third hlt hD hs rfl hsame hd ha he
  rcases six_shapes hD (rfl : m.minFac=p) with h5 | ⟨b,hb,hpb,h | h⟩
  · have hq' : 1 < q := hp.one_lt.trans hq
    have ht := Nat.minFac_prime hq'.ne'
    have hd := (Nat.minFac_dvd q).trans hqd
    rw [h5] at hd
    have heq := (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow hd)
    exact (hnd (heq ▸ Nat.minFac_dvd q)).elim
  · exact (six_four_large_square hlt hD hs hp hb hpb h rfl hsame he).elim
  have hps := hmin (p^2) ⟨b,h⟩ (show p < p^2 by have := hp.two_le; nlinarith)
  have hqc := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2
  have hqb := hqc.dvd_of_dvd_mul_left (show q ∣ p^2*b by rw [← h];exact hqd)
  have hbq := (hb.dvd_iff_eq (hp.one_lt.trans hq).ne').mp hqb
  have hne : q ≠ p^2 := by intro eq; exact hnd (by rw [eq]; exact dvd_pow_self p (by decide))
  exact ⟨b,hb,hpb,hbq.symm ▸ lt_of_le_of_ne hps hne,h⟩

lemma third_of_small_square {m p b q : ℕ} (hm : m=p^2*b)
    (hp : p.Prime) (hb : b.Prime) (hpb : p < b)
    (hq : p < q) (hd : q ∣ m) (hmin : ∀ v : ℕ, v ∣ m → p < v → q ≤ v) :
    q=b ∨ (q=p^2 ∧ p^2 < b) := by
  have hbd : b ∣ m := ⟨p^2,by rw [hm,mul_comm]⟩
  have h1 := hmin _ hbd hpb
  have hp2 := hp.two_le
  have h2 := hmin (p^2) ⟨b,hm⟩ (by nlinarith)
  rcases h1.eq_or_lt with h | h
  · exact Or.inl h
  have hnd : ¬b ∣ q := fun h' => (not_le_of_gt h) (Nat.le_of_dvd (by omega) h')
  rw [hm] at hd
  have hq2 := (hb.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_right hd
  obtain ⟨e,he,heq⟩ := (Nat.dvd_prime_pow hp).mp hq2
  have h2' : e=2 := by
    by_contra! h'
    have h3 := Nat.pow_le_pow_right hp.pos (show e ≤ 1 by omega)
    rw [pow_one,← heq] at h3
    omega
  rw [h2'] at heq
  exact Or.inr ⟨heq,heq ▸ h⟩
/-- Four divisors force either the product of two distinct primes or a prime cube. -/
lemma four_divisor_shape {n : ℕ} (hcard : n.divisors.card = 4) :
    let p := n.minFac
    let q := n/p
    p.Prime ∧ p*q=n ∧ ((q.Prime ∧ p < q) ∨ q=p^2) := by
  let p := n.minFac
  let q := n/p
  obtain ⟨hp,hpq,hqn,he,hs⟩ := four_divisors hcard
  change p.Prime at hp
  change p < q at hpq
  change q < n at hqn
  change p*q = n at he
  change n.divisors = {1,p,q,n} at hs
  change p.Prime ∧ p*q=n ∧ ((q.Prime ∧ p < q) ∨ q=p^2)
  refine ⟨hp,he,?_⟩
  by_cases hq : q.Prime
  · exact Or.inl ⟨hq,hpq⟩
  · have hp1 := hp.one_lt
    obtain ⟨hqp,hq1,hr,hlt,hprod,_⟩ := composite_factors (by omega : 1 < q) hq
    let r := q/q.minFac
    have hqd : q ∣ n := ⟨p, by simpa [Nat.mul_comm] using he.symm⟩
    have hd₁ : q.minFac ∣ n := (Nat.minFac_dvd q).trans hqd
    have hd₂ : r ∣ n := (Nat.div_dvd_of_dvd (Nat.minFac_dvd q)).trans hqd
    have hn : n ≠ 0 := by omega
    have h₁ := Nat.mem_divisors.mpr ⟨hd₁,hn⟩
    have h₂ := Nat.mem_divisors.mpr ⟨hd₂,hn⟩
    rw [hs] at h₁ h₂
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    change q.minFac * r = q at hprod
    have hqmf : q.minFac < q := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun e => hq (e ▸ hqp))
    have hp₁ : q.minFac = p := by have := hqp.one_lt; omega
    have hp₂ : r = p := by change 1 < r at hq1; change r < q at hlt; omega
    right
    rw [hp₁,hp₂,← pow_two] at hprod
    exact hprod.symm

section
variable {x y d r : ℕ} {z W : ℤ}
lemma square_not_minus (hs : z ≡ W^2 [ZMOD (d:ℤ)]) :
    jacobiSym z d ≠ -1 := by
  rw [jacobiSym.mod_left' hs,jacobiSym.pow_left]
  exact ne_of_gt (lt_of_lt_of_le (by decide : (-1:ℤ)<0) (sq_nonneg _))

lemma negative_swap (hr : r%4=3) (hd : Odd d) :
    jacobiSym (-(r:ℤ)) d=jacobiSym d r := by
  rw [jacobiSym.neg _ hd]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hd) with h|h
  · rw [ZMod.χ₄_nat_one_mod_four h,jacobiSym.quadratic_reciprocity_one_mod_four' (by
      rw [Nat.odd_iff];omega) h,one_mul]
  · rw [ZMod.χ₄_nat_three_mod_four h,jacobiSym.quadratic_reciprocity_three_mod_four hr h]
    ring

lemma neg_norm {g n : ℕ} (hg : 1≤g) (hd : Odd d)
    (hdiv : d∣n^2+n+g) : jacobiSym d (4*g-1)≠ -1 := by
  have hs : (-(↑(4*g-1:ℕ):ℤ)) ≡ (2*(n:ℤ)+1)^2 [ZMOD (d:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [Int.natCast_sub (by omega : 1≤4*g)]
    have ht : (d:ℤ)∣4*((n:ℤ)^2+n+g) := by
      exact dvd_mul_of_dvd_right (by exact_mod_cast hdiv) _
    push_cast
    convert ht using 1
    ring
  rw [←negative_swap (by omega : (4*g-1)%4=3) hd]
  exact square_not_minus hs

/-- The smaller input has arbitrary divisor count. -/
theorem target_four (he : a y=a x) (hc : x.divisors.card=4)
    (hd : d∣a y-1) (ho : Odd d) :
    jacobiSym d (4*x.minFac-1)≠ -1 := by
  have hx : 1 < x := by have := Nat.card_divisors_le_self x;omega
  rw [he,value_four hx hc] at hd
  apply neg_norm (n:=x) (Nat.minFac_pos x) ho
  rw [show x^2+x+x.minFac+1-1=x^2+x+x.minFac by omega] at hd
  exact hd

end

section
variable {m n d : ℕ}
lemma residue11 (h : jacobiSym d 11≠ -1) : (d%11=0 ∨ d%11=1 ∨ d%11=3 ∨ d%11=4 ∨ d%11=5 ∨ d%11=9) := by
  have hh : jacobiSym (↑(d%11):ℤ) 11≠ -1 := by
    rw [Int.natCast_emod,←jacobiSym.mod_left]
    exact h
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hx : IsSquare (↑(d%11):ZMod 11) := by
    have hf := not_not.mp (mt ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hh)
    exact_mod_cast hf
  obtain ⟨t,ht⟩ := hx
  have hv := congrArg ZMod.val ht
  rw [ZMod.val_natCast,ZMod.val_mul] at hv
  have hlt := t.val_lt
  have ha : ∀ q : Fin 11, (q.val*q.val)%11 ∈ ([0,1,3,4,5,9] : List ℕ) := by
    decide +kernel
  have hw := ha ⟨_,hlt⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [Nat.mod_mod] at hv
  exact hv.symm ▸ hw

end
section
variable {m n p q b g : ℕ}

lemma distinct_primes (hn : n.divisors.card=4) (hl : m^6<n^4)
    (hu : n^4<(m+1)^6) :
    ∃ h : ℕ, h.Prime ∧ n.minFac<h ∧ n=n.minFac*h := by
  obtain ⟨_,he,h|h⟩ := four_divisor_shape hn
  · exact ⟨_,h.1,h.2,he.symm⟩
  have hh : n=n.minFac^3 := he.symm.trans (by rw [h];ring)
  have hv : n^4=(n.minFac^2)^6 := by rw [←pow_mul,show 2*6=3*4 by decide,pow_mul n.minFac 3,←hh]
  have ha := lt_of_pow_lt_pow_left' 6 (hl.trans_eq hv)
  have hb := lt_of_pow_lt_pow_left' 6 (hv.symm.trans_lt hu)
  omega

lemma residue_three (hx : ¬3∣m) (hp : p∣m) (hq : q∣m)
    (hr : 3∣p+p*q+p*m+m^2+m^3) :
    m%3=1 ∧ p%3=1 ∧ q%3=2 := by
  have ht : ∀ x y z : Fin 3, x.val≠0 → y.val≠0 → z.val≠0 →
      (y.val+y.val*z.val+y.val*x.val+x.val^2+x.val^3)%3=0 →
      x.val=1 ∧ y.val=1 ∧ z.val=2 := by decide +kernel
  have X := Nat.mod_modEq m 3
  have Y := Nat.mod_modEq p 3
  have Z := Nat.mod_modEq q 3
  have e := ((((Y.add (Y.mul Z)).add (Y.mul X)).add (X.pow 2)).add (X.pow 3))
  exact ht ⟨_,Nat.mod_lt m (by decide : 0<3)⟩ ⟨_,Nat.mod_lt p (by decide : 0<3)⟩
    ⟨_,Nat.mod_lt q (by decide : 0<3)⟩ (fun t => hx (Nat.dvd_of_mod_eq_zero t))
    (fun t => hx ((Nat.dvd_of_mod_eq_zero t).trans hp))
    (fun t => hx ((Nat.dvd_of_mod_eq_zero t).trans hq))
    (Eq.trans e (Nat.mod_eq_zero_of_dvd hr))

lemma no_shared_three (hl : m<n) (hd : m.divisors.card=6)
    (hs : n.divisors.card=4) (he : a m=a n) (hp : m.minFac=3) (hg : n.minFac=3) : False := by
  obtain ⟨u,hu,h1,h2,hm⟩ := shared_six_reduction hl hd hs (hg.trans hp.symm) he
  rw [hp] at h1 h2 hm
  have ho := Nat.odd_iff.mp (hu.odd_of_ne_two (by omega))
  rw [value_four (by omega) hs,hg] at he
  rcases (show m=45 ∨ m=63 by omega) with h|h
  · rw [h,show a 45=93304 by decide +kernel] at he
    rcases le_or_gt n 304 with hn|hn
    · have := Nat.pow_le_pow_left hn 2;omega
    have := Nat.pow_le_pow_left (show 305≤ n by omega) 2;omega
  rw [h,show a 63=254230 by decide +kernel] at he
  rcases le_or_gt n 503 with hn|hn
  · have := Nat.pow_le_pow_left hn 2;omega
  have := Nat.pow_le_pow_left (show 504≤ n by omega) 2;omega

lemma shape_three (hl : m<n) (hd : m.divisors.card=6)
    (hs : n.divisors.card=4) (he : a m=a n)
    (h3 : 3≤ p) (hpm : m.minFac=p) (hg : n.minFac=3)
    (hq : p< q) (hdq : q∣m) (hmin : ∀ v : ℕ, v∣m → p< v → q≤ v)
    (ha : a m=1+p+p*q+p*m+m^2+m^3) :
    31≤ p ∧ (p%66=1 ∨ p%66=25 ∨ p%66=31 ∨ p%66=37 ∨ p%66=49) ∧
    ∃ b : ℕ, b.Prime ∧ p< b ∧ b%3=2 ∧ q=b ∧ m=p*b^2 := by
  have hp : p.Prime := hpm ▸ Nat.minFac_prime (by have := Nat.card_divisors_le_self m;omega : m≠1)
  have hd' : p∣m := hpm ▸ Nat.minFac_dvd _
  have hx : ¬3∣m := by
    intro hu
    have hv := Nat.minFac_le_of_dvd (by decide : 1<3) hu
    exact no_shared_three hl hd hs he (by omega) hg
  have hdiv : 3∣n := hg ▸ Nat.minFac_dvd _
  have h0 : p+p*q+p*m+m^2+m^3=n^2+n+3 := by
    rw [value_four (by omega) hs,hg] at he
    omega
  obtain ⟨hm3,hp3,hq3⟩ := residue_three hx hd' hdq
    (by rw [h0];exact dvd_add (dvd_add (dvd_pow hdiv (by decide)) hdiv) (dvd_refl _))
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hv : p∣n^2+n+3 := by
    rw [←h0];exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_refl _) (dvd_mul_right _ _))
      (dvd_mul_right _ _)) (dvd_pow hd' (by decide))) (dvd_pow hd' (by decide))
  have hh := residue11 (d:=p) (neg_norm (by decide : 1≤3) ho hv)
  have hpodd := Nat.odd_iff.mp ho
  have hr : p%11≠0 := by
    intro hx
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hp).mp (Nat.dvd_of_mod_eq_zero hx)
    omega
  have ht : p≠25 := by rintro rfl;exact (by decide : ¬Nat.Prime 25) hp
  refine ⟨by omega,by omega,?_⟩
  have hp2 : p^2%3=1 := by rw [Nat.pow_mod,hp3]
  rcases six_shapes hd hpm with hf|⟨b,hb,hpb,hb'|hb'⟩
  · have hq2 := hmin (p^2) (by rw [hf];exact pow_dvd_pow p (by decide)) (by nlinarith)
    rw [hf] at hdq
    obtain ⟨i,hi,hi'⟩ := (Nat.dvd_prime_pow hp).mp hdq
    have h2 : 2≤ i := by
      by_contra! h
      have hz := Nat.pow_le_pow_right hp.pos (show i≤1 by omega)
      rw [pow_one,←hi'] at hz;omega
    have hz := Nat.pow_le_pow_right hp.pos h2
    rw [←hi'] at hz;omega
  · have heq := third_of_large_square hb' hp hb hpb hpm hd
    have ht : q=b := by
      have hv : p*q=p*b := by omega
      exact Nat.eq_of_mul_eq_mul_left hp.pos hv
    exact ⟨b,hb,hpb,by omega,ht,hb'⟩
  rcases third_of_small_square hb' hp hb hpb hq hdq hmin with h|h
  · rw [hb',Nat.mul_mod,hp2] at hm3
    omega
  omega
end
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma catalog (p g : ℕ) (hp : 3 ≤ p) (hg : 3 ≤ g) (pp : p.Prime) (pg : g.Prime)
    (ne : p≠g) (u : p≤43) (v : g≤257)
    (hs : (∃ t : Fin p, (t.val≠0 ∧ (t.val^2+4*g)%p=(1+4*p)%p) ∨
      ((p*t.val)^2+4*g)%p^3=(1+4*p)%p^3))
    (hl : ∀ q : ℕ, q.Prime → q≤7 →
      (q=p ∨ q=g ∨ ∃ x y : Fin q, 0 < x.val ∧ 0 < y.val ∧
        (x.val^3+x.val^2+p*(x.val+1)+p^3)%q=(y.val*(y.val+1)+g)%q))
    (hv : (∃ x : Fin g, 0 < x.val ∧ (x.val^3+x.val^2+p*(x.val+1)+p^3)%g=0)) : (p,g) ∈ [
    (3,109),(3,199),(5,23),(5,83),(5,173),(5,233),(7,19),(7,29),(7,43),(7,47),
    (7,61),(7,89),(7,113),(7,127),(7,197),(7,211),(7,229),(7,257),(11,5),(11,53),
    (11,71),(11,233),(13,59),(13,61),(13,71),(13,79),(13,89),(13,97),(13,113),(13,131),
    (13,137),(13,139),(13,163),(13,193),(13,227),(13,241),(17,29),(17,83),(17,89),(17,107),
    (17,113),(17,131),(17,167),(17,179),(17,191),(19,17),(19,53),(19,83),(19,103),(19,127),
    (19,131),(19,151),(19,167),(19,179),(19,191),(19,197),(19,227),(19,229),(19,241),(19,251),
    (23,5),(23,17),(23,59),(23,71),(23,89),(23,131),(23,197),(23,233),(23,251),(29,23),
    (29,47),(29,71),(29,89),(29,113),(29,173),(29,197),(31,11),(31,23),(31,61),(31,73),
    (31,83),(31,149),(31,193),(31,211),(37,7),(37,17),(37,29),(37,31),(37,101),(37,109),
    (37,113),(37,127),(37,173),(37,197),(37,229),(37,239),(37,241),(37,251),(37,257),(41,11),
    (41,23),(41,71),(41,131),(41,179),(41,191),(43,5),(43,13),(43,19),(43,23),(43,29),
    (43,31),(43,41),(43,53),(43,59),(43,61),(43,73),(43,83),(43,109),(43,131),(43,139),
    (43,167),(43,179),(43,191),(43,211),(43,229),(43,233)] := by
  let rows : List (ℕ × ℕ) := [
    (3,109),(3,199),(5,23),(5,83),(5,173),(5,233),(7,19),(7,29),(7,43),(7,47),
    (7,61),(7,89),(7,113),(7,127),(7,197),(7,211),(7,229),(7,257),(11,5),(11,53),
    (11,71),(11,233),(13,59),(13,61),(13,71),(13,79),(13,89),(13,97),(13,113),(13,131),
    (13,137),(13,139),(13,163),(13,193),(13,227),(13,241),(17,29),(17,83),(17,89),(17,107),
    (17,113),(17,131),(17,167),(17,179),(17,191),(19,17),(19,53),(19,83),(19,103),(19,127),
    (19,131),(19,151),(19,167),(19,179),(19,191),(19,197),(19,227),(19,229),(19,241),(19,251),
    (23,5),(23,17),(23,59),(23,71),(23,89),(23,131),(23,197),(23,233),(23,251),(29,23),
    (29,47),(29,71),(29,89),(29,113),(29,173),(29,197),(31,11),(31,23),(31,61),(31,73),
    (31,83),(31,149),(31,193),(31,211),(37,7),(37,17),(37,29),(37,31),(37,101),(37,109),
    (37,113),(37,127),(37,173),(37,197),(37,229),(37,239),(37,241),(37,251),(37,257),(41,11),
    (41,23),(41,71),(41,131),(41,179),(41,191),(43,5),(43,13),(43,19),(43,23),(43,29),
    (43,31),(43,41),(43,53),(43,59),(43,61),(43,73),(43,83),(43,109),(43,131),(43,139),
    (43,167),(43,179),(43,191),(43,211),(43,229),(43,233)]
  let check : ℕ → ℕ → Bool := fun p g =>
    if (p,g)∈rows then true else decide (p≠g →
      (∃ t : Fin p, (t.val≠0 ∧ (t.val^2+4*g)%p=(1+4*p)%p) ∨
      ((p*t.val)^2+4*g)%p^3=(1+4*p)%p^3) →
      (3=p ∨ 3=g ∨ ∃ x y : Fin 3, 0 < x.val ∧ 0 < y.val ∧
      (x.val^3+x.val^2+p*(x.val+1)+p^3)%3=(y.val*(y.val+1)+g)%3) →
      (5=p ∨ 5=g ∨ ∃ x y : Fin 5, 0 < x.val ∧ 0 < y.val ∧
      (x.val^3+x.val^2+p*(x.val+1)+p^3)%5=(y.val*(y.val+1)+g)%5) →
      (7=p ∨ 7=g ∨ ∃ x y : Fin 7, 0 < x.val ∧ 0 < y.val ∧
      (x.val^3+x.val^2+p*(x.val+1)+p^3)%7=(y.val*(y.val+1)+g)%7) →
      (∃ x : Fin g, 0 < x.val ∧ (x.val^3+x.val^2+p*(x.val+1)+p^3)%g=0) → False)
  let left := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  let right := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]
  have L : ∀ i : Fin 44, 3≤ i.val → i.val.Prime → i.val∈left := by
    unfold left;decide +kernel
  have U : ∀ i : Fin 258, 3≤ i.val → i.val.Prime → i.val∈right := by
    unfold right;decide +kernel
  have h : left.all (fun i => right.all (check i))=true := by
    unfold left right check rows
    decide +kernel
  have hh := List.all_eq_true.mp h p (L ⟨p,by omega⟩ hp pp)
  have hr := List.all_eq_true.mp hh g (U ⟨g,by omega⟩ hg pg)
  change (p,g) ∈ rows
  unfold check at hr
  split_ifs at hr with hz
  · exact hz
  exact ((of_decide_eq_true hr) ne hs (hl 3 (by decide) (by decide))
    (hl 5 (by decide) (by decide)) (hl 7 (by decide) (by decide)) hv).elim
section
variable {p g m n b h q : ℕ}

lemma change_x (p x q : ℕ) :
    x^3+x^2+p*(x+1)+p^3 ≡ (x%q)^3+(x%q)^2+p*(x%q+1)+p^3 [MOD q] := by
  have r := (Nat.mod_modEq x q).symm
  exact (((r.pow 3).add (r.pow 2)).add ((r.add_right 1).mul_left p)).add_right _

lemma enter (hp : p.Prime) (hg : g.Prime) (hb : b.Prime) (hh : h.Prime)
    (hp3 : 3 ≤ p) (hg3 : 3 ≤ g) (ht : p^2 < b) (ho : g<h)
    (hm : m=p^2*b) (hn : n=g*h) (hl : m<n) (hd : p≠g)
    (he : m^3+m^2+p*(m+1)+p^3=n*(n+1)+g)
    (hu : p≤43) (hv : g≤257) :
    (p,g)∈[
    (3,109),(3,199),(5,23),(5,83),(5,173),(5,233),(7,19),(7,29),(7,43),(7,47),
    (7,61),(7,89),(7,113),(7,127),(7,197),(7,211),(7,229),(7,257),(11,5),(11,53),
    (11,71),(11,233),(13,59),(13,61),(13,71),(13,79),(13,89),(13,97),(13,113),(13,131),
    (13,137),(13,139),(13,163),(13,193),(13,227),(13,241),(17,29),(17,83),(17,89),(17,107),
    (17,113),(17,131),(17,167),(17,179),(17,191),(19,17),(19,53),(19,83),(19,103),(19,127),
    (19,131),(19,151),(19,167),(19,179),(19,191),(19,197),(19,227),(19,229),(19,241),(19,251),
    (23,5),(23,17),(23,59),(23,71),(23,89),(23,131),(23,197),(23,233),(23,251),(29,23),
    (29,47),(29,71),(29,89),(29,113),(29,173),(29,197),(31,11),(31,23),(31,61),(31,73),
    (31,83),(31,149),(31,193),(31,211),(37,7),(37,17),(37,29),(37,31),(37,101),(37,109),
    (37,113),(37,127),(37,173),(37,197),(37,229),(37,239),(37,241),(37,251),(37,257),(41,11),
    (41,23),(41,71),(41,131),(41,179),(41,191),(43,5),(43,13),(43,19),(43,23),(43,29),
    (43,31),(43,41),(43,53),(43,59),(43,61),(43,73),(43,83),(43,109),(43,131),(43,139),
    (43,167),(43,179),(43,191),(43,211),(43,229),(43,233)] := by
  have hh9 : 9 < b ∧ 9 < h := by
    have h1 : 9≤p^2 := Nat.pow_le_pow_left hp3 2
    constructor
    · omega
    nlinarith
  have hgn : g∣n := ⟨_,hn⟩
  apply catalog _ _ hp3 hg3 hp hg hd hu hv
  · let w := 2*n+1
    have hw : w^2+4*g ≡ 1+4*p [MOD p^3] := by
      have hx : n*(n+1)+g=p+p^3*(1+b+p*b^2+p^3*b^3) := by rw [←he,hm];ring
      have h0 : n*(n+1)+g ≡ p [MOD p^3] := by rw [hx,Nat.ModEq,Nat.add_mul_mod_self_left]
      rw [show w^2+4*g=1+4*(n*(n+1)+g) by unfold w;ring]
      exact (h0.mul_left _).add_left _
    by_cases hw0 : w%p=0
    · obtain ⟨v,ev⟩ := Nat.dvd_of_mod_eq_zero hw0
      have h1 := (Nat.mod_modEq v p).symm
      have h2 : (p*v)^2 ≡ (p*(v%p))^2 [MOD p^3] := by
        rw [mul_pow,mul_pow,pow_succ p 2]
        exact (h1.pow 2).mul_left' (p^2)
      rw [ev] at hw
      exact ⟨⟨_,Nat.mod_lt v hp.pos⟩,Or.inr ((h2.symm.add_right _).trans hw)⟩
    have hr := Nat.mod_modEq w p
    exact ⟨⟨_,Nat.mod_lt w hp.pos⟩,Or.inl ⟨hw0,((hr.pow 2).add_right _).trans
      (hw.of_dvd (dvd_pow_self _ (by decide)))⟩⟩
  · intro q hq hle
    by_cases ep : q=p
    · exact Or.inl ep
    by_cases eg : q=g
    · exact Or.inr (Or.inl eg)
    have hx : m%q≠0 := by
      intro ht0
      have hm' := Nat.dvd_of_mod_eq_zero ht0
      rw [hm] at hm'
      rcases hq.dvd_mul.mp hm' with h1|h1
      · exact ep ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1))
      have := (Nat.prime_dvd_prime_iff_eq hq hb).mp h1
      omega
    have hy : n%q≠0 := by
      intro ht0
      have hn' := Nat.dvd_of_mod_eq_zero ht0
      rw [hn] at hn'
      rcases hq.dvd_mul.mp hn' with h1|h1
      · exact eg ((Nat.prime_dvd_prime_iff_eq hq hg).mp h1)
      have := (Nat.prime_dvd_prime_iff_eq hq hh).mp h1
      omega
    refine Or.inr (Or.inr ⟨⟨_,Nat.mod_lt m hq.pos⟩,⟨_,Nat.mod_lt n hq.pos⟩,
      Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero hy,?_⟩)
    have hr := (Nat.mod_modEq n q).symm
    have h0 := (change_x p m q).symm
    rw [he] at h0
    exact h0.trans ((hr.mul (hr.add_right _)).add_right _)
  have hx : m%g≠0 := by
    intro hx
    have hd0 := Nat.dvd_of_mod_eq_zero hx
    have h1 := hd0
    rw [hm] at h1
    rcases hg.dvd_mul.mp h1 with h2|h2
    · exact hd ((Nat.prime_dvd_prime_iff_eq hg hp).mp (hg.dvd_of_dvd_pow h2)).symm
    have h3 := (Nat.prime_dvd_prime_iff_eq hg hb).mp h2
    have hu0 : g∣m^3+m^2+p*(m+1)+p^3 := by
      rw [he];exact dvd_add (dvd_mul_of_dvd_left hgn _) (dvd_refl _)
    have ha : g∣m^3+m^2+p*m :=
      dvd_add (dvd_add (dvd_pow hd0 (by decide : 3≠0)) (dvd_pow hd0 (by decide : 2≠0)))
        (dvd_mul_of_dvd_right hd0 _)
    rw [show m^3+m^2+p*(m+1)+p^3=m^3+m^2+p*m+p*(p^2+1) by ring] at hu0
    have h4 := (hg.dvd_mul.mp ((Nat.dvd_add_right ha).mp hu0)).resolve_left
      (fun h => hd ((Nat.prime_dvd_prime_iff_eq hg hp).mp h).symm)
    have ht0 := Nat.le_of_dvd (by positivity) h4
    have h5 := Nat.odd_iff.mp (hg.odd_of_ne_two (by omega))
    have h6 := Nat.odd_iff.mp (show Odd (p^2) from (hp.odd_of_ne_two (by omega)).pow)
    omega
  refine ⟨⟨_,Nat.mod_lt m hg.pos⟩,Nat.pos_of_ne_zero hx,?_⟩
  have hh0 := (change_x p m g).symm
  rw [he] at hh0
  exact Eq.trans hh0 (Nat.mod_eq_zero_of_dvd (dvd_add (dvd_mul_of_dvd_left hgn _) (dvd_refl _)))

end
/-- A prime-restricted sextic. These are the only candidate residues when
    the larger member of a six-versus-four pair is divisible by three. -/
def H1 : Prop := ∀ p b h : ℕ, p.Prime → b.Prime → h.Prime → p < b → 3 < h →
    31 ≤ p → (p%66=1 ∨ p%66=25 ∨ p%66=31 ∨ p%66=37 ∨ p%66=49) →
    b%3=2 → p*b^2 < 3*h →
    4*(p:ℤ)^3*b^6+4*(p:ℤ)^2*b^4+(2*(p:ℤ)*b+1)^2+4*(p:ℤ)-12 ≠ (6*(h:ℤ)+1)^2

/-- The p squared times b branch. The list is the complete surviving
    grid of smaller prime pairs in the indicated box. Outside the box
    the statement still requires an exclusion, with no cut on b or h. -/
def H2 : Prop := ∀ p b g h : ℕ, p.Prime → b.Prime → g.Prime → h.Prime →
    3 ≤ p → 3 < g → p^2 < b → g < h → p^2*b < g*h → p≠g →
    (p≤43 → g≤257 → (p,g) ∈ [
    (3,109),(3,199),(5,23),(5,83),(5,173),(5,233),(7,19),(7,29),(7,43),(7,47),
    (7,61),(7,89),(7,113),(7,127),(7,197),(7,211),(7,229),(7,257),(11,5),(11,53),
    (11,71),(11,233),(13,59),(13,61),(13,71),(13,79),(13,89),(13,97),(13,113),(13,131),
    (13,137),(13,139),(13,163),(13,193),(13,227),(13,241),(17,29),(17,83),(17,89),(17,107),
    (17,113),(17,131),(17,167),(17,179),(17,191),(19,17),(19,53),(19,83),(19,103),(19,127),
    (19,131),(19,151),(19,167),(19,179),(19,191),(19,197),(19,227),(19,229),(19,241),(19,251),
    (23,5),(23,17),(23,59),(23,71),(23,89),(23,131),(23,197),(23,233),(23,251),(29,23),
    (29,47),(29,71),(29,89),(29,113),(29,173),(29,197),(31,11),(31,23),(31,61),(31,73),
    (31,83),(31,149),(31,193),(31,211),(37,7),(37,17),(37,29),(37,31),(37,101),(37,109),
    (37,113),(37,127),(37,173),(37,197),(37,229),(37,239),(37,241),(37,251),(37,257),(41,11),
    (41,23),(41,71),(41,131),(41,179),(41,191),(43,5),(43,13),(43,19),(43,23),(43,29),
    (43,31),(43,41),(43,53),(43,59),(43,61),(43,73),(43,83),(43,109),(43,131),(43,139),
    (43,167),(43,179),(43,191),(43,211),(43,229),(43,233)]) →
    let m := p^2*b
    let n := g*h
    let F := m^3+m^2+p*(m+1)+p^3
    (∀ d : ℕ, d∣F → Odd d → jacobiSym d (4*g-1) ≠ -1) →
    F ≠ n*(n+1)+g

/-- Remaining six-divisor shapes, subject to the same character obstruction. -/
def H3 : Prop := ∀ m n p q g h : ℕ, 24 < m → m<n → m.divisors.card=6 →
    n.divisors.card=4 → p=m.minFac → 3 ≤ p → g=n.minFac → 3<g →
    h.Prime → g<h → n=g*h → p<q → q∣m → (∀ d : ℕ, d∣m → p < d → q≤ d) →
    (¬∃ b : ℕ, b.Prime ∧ p^2 < b ∧ m=p^2*b) →
    m^6<n^4 → n^4<(m+1)^6 →
    let F := p+p*q+p*m+m^2+m^3
    (∀ d : ℕ, d∣F → Odd d → jacobiSym d (4*g-1) ≠ -1) →
    F ≠ n^2+n+g

/-- Longer left lists. The integer root recovers the smaller index.
    When the right count is four the character test remains necessary. -/
def H4 : Prop := ∀ n D : ℕ, 7≤D → ¬n.Prime → Even n.divisors.card → n.divisors.card<D →
    let m := Nat.nthRoot D (n^n.divisors.card)
    24 < m → m<n → m.divisors.card=D → m^D<n^n.divisors.card →
    ((Even m ∧ Even n) ∨ (Odd m ∧ Even n ∧ Odd D) ∨ (Odd m ∧ Odd n ∧ Even D)) →
    (n.divisors.card=4 → ∀ d : ℕ, d∣a m-1 → Odd d →
      jacobiSym d (4*n.minFac-1) ≠ -1) → a m ≠ a n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a220848_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 m n hyps res h24 he
  obtain ⟨hm,hl,hnp,hdrop,hD,hlo,hhi,hpar⟩ := hyps
  have hn : 1 < n := by omega
  have recov : Nat.nthRoot m.divisors.card (n^n.divisors.card)=m :=
    Nat.nthRoot_eq_of_le_of_lt hlo.le hhi
  by_cases hd : m.divisors.card=6
  case neg =>
    have ht := h4 n m.divisors.card (by omega) hnp hpar hdrop
    dsimp only at ht
    rw [recov] at ht
    exact ht h24 hl rfl hlo res (fun hs _ hu hv => target_four he hs hu hv) he
  have hs : n.divisors.card=4 := by
    have hu : 0 < n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩
    have hn2 : n.divisors.card≠2 := by
      intro hh
      have hh2 := prime_count hn (by decide : Nat.Prime 2) hh
      norm_num at hh2
      exact hnp (hh2.symm ▸ Nat.minFac_prime hn.ne')
    obtain ⟨i,hi⟩ := hpar
    omega
  rw [hd,hs] at hlo hhi
  have ho : Odd m ∧ Odd n := by
    rcases res with ⟨hmm,hnn⟩|⟨_,_,hodd⟩|⟨hmm,hnn,_⟩
    · have p2 := two_min_even (by omega) hmm
      have g2 := two_min_even hn hnn
      obtain ⟨b,_,ht,hu,hv⟩ := shared_six_reduction hl hd hs (g2.trans p2.symm) he
      rw [p2] at ht hu hv
      omega
    · rw [hd] at hodd
      exact (by decide : ¬Odd (6:ℕ)) hodd |>.elim
    exact ⟨hmm,hnn⟩
  have hp := Nat.minFac_prime (by omega : m≠1)
  have hg := Nat.minFac_prime hn.ne'
  have hp3 : 3 ≤ m.minFac := by
    have ha := Nat.minFac_dvd m
    have hb := hp.two_le
    have hc := Nat.odd_iff.mp ho.1
    by_contra! h
    rw [show m.minFac=2 by omega] at ha
    omega
  have hg3 : 3 ≤ n.minFac := by
    have ha := Nat.minFac_dvd n
    have hb := hg.two_le
    have hc := Nat.odd_iff.mp ho.2
    by_contra! h
    rw [show n.minFac=2 by omega] at ha
    omega
  obtain ⟨q,hq,hqd,hmin,ha⟩ := composite_six (by omega) hd
  obtain ⟨h,hh,hgh,hen⟩ := distinct_primes hs hlo hhi
  have value := value_four hn hs
  by_cases hG : n.minFac=3
  · obtain ⟨h31,h66,b,hb,hpb,hb3,hqb,hem⟩ := shape_three hl hd hs he hp3 rfl hG hq hqd hmin ha
    rw [hG] at hgh hen value
    apply h1 _ _ _ hp hb hh hpb hgh h31 h66 hb3 (by rw [←hem,←hen];exact hl)
    have h0 : 1+m.minFac+m.minFac*q+m.minFac*m+m^2+m^3=n^2+n+3+1 := ha.symm.trans (he.trans value)
    rw [hqb] at h0
    generalize m.minFac=p at h0 hem ⊢
    rw [hem,hen] at h0
    have hx := congrArg (fun x : ℕ => (x:ℤ)) h0
    push_cast at hx
    linear_combination 4*hx
  have hhigh : 3 < n.minFac := by omega
  have hE : m.minFac+m.minFac*q+m.minFac*m+m^2+m^3=n^2+n+n.minFac := by omega
  by_cases HH : ∃ b : ℕ, b.Prime ∧ m.minFac^2 < b ∧ m=m.minFac^2*b
  · obtain ⟨b,hb,hb2,hem⟩ := HH
    have hpb := (Nat.le_self_pow (by decide : 2≠0) m.minFac).trans_lt hb2
    have heq : q=m.minFac^2 := by
      rcases third_of_small_square hem hp hb hpb hq hqd hmin with h|h
      · have ht := hmin (m.minFac^2) ⟨_,hem⟩ (by nlinarith)
        omega
      exact h.1
    have hdg : m.minFac≠n.minFac := by
      intro e
      obtain ⟨z,_,_,hz,he0⟩ := shared_six_reduction hl hd hs e.symm he
      have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < m.minFac^2) (hem.symm.trans he0)
      omega
    have hF : m^3+m^2+m.minFac*(m+1)+m.minFac^3=n*(n+1)+n.minFac := by
      rw [heq] at hE
      linarith only [hE]
    have hkey := enter hp hg hb hh hp3 hg3 hb2 hgh hem hen hl hdg hF
    have H := h2 _ _ _ _ hp hb hg hh hp3 hhigh hb2 hgh (by rw [←hem,←hen];exact hl) hdg hkey
    dsimp only at H
    rw [←hem,←hen] at H
    apply H _ hF
    intro d hd0 hodd
    rw [hF,show n*(n+1)+n.minFac=n^2+n+n.minFac by ring] at hd0
    exact neg_norm (Nat.minFac_pos n) hodd hd0
  apply h3 m n m.minFac q n.minFac h h24 hl hd hs rfl hp3 rfl hhigh hh hgh hen hq hqd hmin HH hlo hhi _ hE
  intro d hd0 hodd
  rw [hE] at hd0
  exact neg_norm (Nat.minFac_pos n) hodd hd0

end OMA.R_oeis_a220848_R1_H1_R1_H2_R2
