import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/-! Sort the eight prime factors and apply the three supplied closures.
With 5 occurring once, the excess is divisible by six. Intervals of sums
of divisors of 405·11 and 405·13 extend by base-prime expansion, with
the last carry controlled by the prefix deficiency. For higher powers
of 5, deficiency leaves only the prefix 26325 below the high closure.
AM–GM on the next three reciprocals gives the size obstruction when
the first prime after 13 is below 601. -/

namespace FourthBridge
open Finset ArithmeticFunction

set_option maxHeartbeats 1000000 in
private lemma sorted {n : ℕ} (odd : Odd n) (h3 : 3 ∣ n) (card : n.primeFactors.card = 8)
    (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n) (e3 : n.factorization 3 = 4) :
    ∃ w p q r s t v z i j k l m : ℕ,
    w.Prime ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ t.Prime ∧
    11 ≤ w ∧ w+2 ≤ p ∧ p+2 ≤ q ∧ q+2 ≤ r ∧ r+2 ≤ s ∧ s+2 ≤ t ∧
    0 < v ∧ 0 < z ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < l ∧ 0 < m ∧
    n = 3^4*5^v*w^z*p^i*q^j*r^k*s^l*t^m := by
  have hn : n ≠ 0 := by intro h; rw [h] at odd; simp at odd
  have pf := Nat.prod_primeFactors_pow_factorization hn
  have sorted := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have size : (n.primeFactors.sort (· ≤ ·)).length = 8 := by rw [Finset.length_sort,card]
  have conv := List.prod_toFinset (fun p => p^n.factorization p) (n.primeFactors.sort_nodup (· ≤ ·))
  rw [Finset.sort_toFinset] at conv
  rw [conv] at pf
  have three := (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn⟩)
  have five := (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn⟩)
  have info : ∀ p ∈ n.primeFactors.sort (· ≤ ·), p.Prime ∧ Odd p ∧ 0 < n.factorization p ∧ p ≠ 7 := by
    intro p hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort (· ≤ ·)).mp hp)
    refine ⟨pp,odd.of_dvd_nat hd,Nat.pos_of_ne_zero ?_,fun hh => h7 (hh ▸ hd)⟩
    rw [ne_eq,Nat.factorization_eq_zero_iff]; exact not_or_intro (not_not_intro pp) (not_or_intro (not_not_intro hd) hn)
  generalize n.primeFactors.sort (· ≤ ·) = xs at info pf size sorted three five
  obtain ⟨a,xs7,rfl,len7⟩ := List.length_eq_succ_iff.mp size
  obtain ⟨b,xs6,rfl,len6⟩ := List.length_eq_succ_iff.mp len7
  obtain ⟨w,xs5,rfl,len5⟩ := List.length_eq_succ_iff.mp len6
  obtain ⟨p,xs4,rfl,len4⟩ := List.length_eq_succ_iff.mp len5
  obtain ⟨q,xs3,rfl,len3⟩ := List.length_eq_succ_iff.mp len4
  obtain ⟨r,s,t,rfl⟩ := List.length_eq_three.mp len3
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at sorted
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at info three five
  obtain ⟨⟨ap,oa,ha,ua⟩,⟨bp,ob,hb,ub⟩,⟨wp,ow,hw,uw⟩,⟨pp,op,hp,up⟩,⟨qp,oq,hq,uq⟩,⟨rp,or,hr,ur⟩,⟨sp,os,hs,us⟩,⟨tp,ot,ht,ut⟩⟩ := info
  have la := ap.two_le
  simp only [Nat.odd_iff] at oa ob ow op oq or os ot
  have A : a = 3 := by omega
  have B : b = 5 := by omega
  subst a b
  have W : 11 ≤ w := by
    by_contra! h
    have hh : w = 9 := by omega
    rw [hh] at wp
    exact (by decide : ¬ Nat.Prime 9) wp
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc,e3] at pf
  exact ⟨w,p,q,r,s,t,n.factorization 5,n.factorization w,n.factorization p,n.factorization q,n.factorization r,n.factorization s,n.factorization t,
    wp,pp,qp,rp,sp,tp,W,by omega,by omega,by omega,by omega,by omega,hb,hw,hp,hq,hr,hs,ht,pf⟩

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private lemma enlarge {n m a : ℕ} (h : Rep n a) (d : n ∣ m) : Rep m a := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,fun i hi => (hs i hi).trans d, he⟩

private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private lemma reachable_sound {ds : List ℕ} {t : ℕ} (nd : ds.Nodup)
    (h : reachable ds t = true) : ∃ s : Finset ℕ, (∀ i ∈ s, i ∈ ds) ∧ ∑ i ∈ s, i = t := by
  induction ds generalizing t with
  | nil => simp [reachable] at h; exact ⟨∅, by simp, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nd
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      exact ⟨s,fun i hi => List.mem_cons_of_mem _ (hs i hi),he⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      refine ⟨insert d s, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs i hi)
      · rw [sum_insert (fun hm => hd (hs d hm)), he, Nat.add_sub_of_le hle]

private lemma join {n m p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (dv : n ∣ m) (ha : Rep n a) (hb : Rep m b) : Rep (m*p) (a+b*p) := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (hs _ hi))
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hs i hi).trans (dv.trans (Nat.dvd_mul_right _ _))
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mul_dvd_mul_right (ht j hj) p
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private def Span (L n : ℕ) : Prop := ∀ t, L ≤ t → 5*t ≤ 4*n → Rep n t

private def Window (L n b u : ℕ) : Prop := ∀ t, L ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

private def certificate (L n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, u => decide (4*n ≤ 5*u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ n ∧ d + (L-1) ≤ u) && certificate L n ds d (u+d)

private lemma extend {ds : List ℕ} {L n b u : ℕ} (w : Window L n b u)
    (h : certificate L n ds b u = true) : Span L n := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (by omega)
    exact ⟨s,fun i hi => (hs i hi).1,he⟩
  | cons d ds ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbd,hd,hdu⟩,hc⟩ := h
    apply ih _ hc
    intro t lo hi
    by_cases ht : t ≤ u
    · obtain ⟨s,hs,he⟩ := w t lo ht
      exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := w (t-d) (by omega) (by omega)
    refine ⟨insert d s,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hd,le_rfl⟩
      · exact ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩
    · rw [sum_insert (fun hm => hbd.not_ge (hs d hm).2),he]
      omega

private lemma repeat_power {L n m p : ℕ} (seed : Span L m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(L*p+83) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 83, d%p = t%p ∧ Rep n d) (i : ℕ) : Span L (m*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    by_cases small : 5*t ≤ 4*(m*p^i)
    · exact enlarge (ih t lo small) (Nat.dvd_mul_right _ _)
    have big := wide.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hp i)))
    obtain ⟨d,hd,he,rep⟩ := digit t
    have le : d ≤ t := by omega
    have dl : p ∣ t-d := (Nat.modEq_iff_dvd' le).mp he
    have lower : L ≤ (t-d)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have upper : 5*((t-d)/p) ≤ 4*(m*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,Nat.div_mul_cancel dl,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi
    have r := join hp fresh (div.trans (Nat.dvd_mul_right _ _)) rep (ih _ lower upper)
    rwa [Nat.div_mul_cancel dl,Nat.add_sub_of_le le] at r

private lemma grow {L B p : ℕ} (seed : Span L B)
    (low : ∀ y, y < L → Rep B y ∨ (0 < y ∧ Rep B (y-1))) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(2*p+L) ≤ 4*B) (i : ℕ) : Span L (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    have hrem := Nat.mod_lt (t-L) hp
    have hu : 5*((t-L)/p) ≤ 4*(B*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : L+(t-L)%p+(t-L)/p*p = t := by
      rw [add_assoc,mul_comm ((t-L)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have d := Nat.dvd_mul_right B (p^i)
    have near : Rep (B*p^i) ((t-L)/p) ∨ (0 < (t-L)/p ∧ Rep (B*p^i) ((t-L)/p-1)) := by
      by_cases big : L ≤ (t-L)/p
      · exact Or.inl (ih _ big hu)
      rcases low _ (by omega : (t-L)/p < L) with h|⟨h,k⟩
      · exact Or.inl (enlarge h d)
      exact Or.inr ⟨h,enlarge k d⟩
    rcases near with k|⟨g,k⟩
    · exact eq ▸ join hp fresh d (seed (L+(t-L)%p) (by omega) (by omega)) k
    · have eq' : L+(t-L)%p+p+((t-L)/p-1)*p = t := by
        rw [Nat.sub_mul,one_mul]
        have := Nat.le_mul_of_pos_left p g
        omega
      exact eq' ▸ join hp fresh d (seed (L+(t-L)%p+p) (by omega) (by omega)) k

private def weight (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => weight p i + p^(i+1)

private lemma expansion (p i : ℕ) : weight p i = ∑ j ∈ range (i+1), p^j := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [sum_range_succ,weight,ih]

private lemma sigma_step {n p : ℕ} (pp : p.Prime) (fresh : ¬p ∣ n) (i : ℕ) :
    sigma 1 (n*p^i) = sigma 1 n * weight p i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (pp.coprime_pow_of_not_dvd fresh).gcd_eq_one,
      sigma_one_apply_prime_pow pp,expansion]

private lemma exact_ratio (p i : ℕ) : weight p i*p+1 = weight p i+p*p^i := by
  induction i with
  | zero => simp [weight,add_comm]
  | succ i ih =>
    rw [weight,add_mul,add_right_comm,ih,mul_comm p (p^i),← pow_succ,mul_comm p (p^(i+1))]

private lemma single_ratio {p a i : ℕ} (hp : 0 < p) (ha : a ≤ p) :
    weight p i*(a-1) ≤ a*p^i := by
  have H : weight p i*(p-1) ≤ p*p^i := by
    have eq := exact_ratio p i
    rw [Nat.mul_sub,mul_one]; omega
  have h : p*(a-1) ≤ (p-1)*a := by rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]; omega
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = weight p i*(p*(a-1)) := by ring
    _ ≤ weight p i*((p-1)*a) := Nat.mul_le_mul_left _ h
    _ = weight p i*(p-1)*a := by rw [mul_assoc]
    _ ≤ p*p^i*a := Nat.mul_le_mul_right _ H
    _ = _ := by ring

private lemma scale {p a i T M B C : ℕ} (h : T*B ≤ C*M) (pp : 0 < p) (hp : a ≤ p) :
    (T*weight p i)*(B*(a-1)) ≤ (C*a)*(M*p^i) := by
  simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul h (single_ratio (i := i) pp hp)

private lemma avoids (e : ℕ) {p : ℕ} (pp : p.Prime) (hp : 11 ≤ p) : ¬p ∣ 81*5^e := by
  rw [pp.dvd_mul]
  have h : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hd : ¬p ∣ 3^4 := fun d => h (pp.dvd_of_dvd_pow d)
  exact not_or_intro hd
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (pp.dvd_of_dvd_pow h))

private lemma sigma_calc {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) :
    sigma 1 (81*5^e*p^i*q^j*r^k*s^l*t^m*u^o) = 121*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
  have fp : ¬ p ∣ 81*5^e :=
    avoids e pp (by omega)
  have fq : ¬ q ∣ 81*5^e*p^i :=
    prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 81*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 81*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 81*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 81*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  rw [sigma_step up fu o,
      sigma_step tp ft m,
      sigma_step sp fs l,
      sigma_step rp fr k,
      sigma_step qp fq j,
      sigma_step pp fp i,
      sigma_step (show Nat.Prime 5 by decide) (by decide : ¬5 ∣ 81) e]
  have h : sigma 1 81 = 121 := by
    rw [sigma_one_apply]; decide +kernel
  rw [h]

private lemma gap {p a b : ℕ} (pp : p.Prime) (h : a ≤ p)
    (test : ∀ t : Fin b, a ≤ t.val → ¬t.val.Prime) : b ≤ p := by
  by_contra! bad
  exact test ⟨p,bad⟩ h pp

private lemma transport {T M A B C D : ℕ} (hp : 0 < A) (h : T*A ≤ B*M) (hc : B*C ≤ D*A) :
    T*C ≤ D*M := by
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm T,mul_right_comm D]
  apply le_trans (Nat.mul_le_mul_right C h)
  rw [mul_right_comm B]
  exact Nat.mul_le_mul_right _ hc

private lemma fourth {r s t u k l m o F L d : ℕ} (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (preBound : L ≤ F)
    (size : F*r^k*s^l*t^m*u^o < 2*10^21) (test : 2*10^21 ≤ L*d*d*d*d) : r < d := by
  by_contra! bad
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul preBound
    (bad.trans (Nat.le_self_pow hk.ne' r))) ((by omega : d ≤ s).trans (Nat.le_self_pow hl.ne' s)))
    ((by omega : d ≤ t).trans (Nat.le_self_pow hm.ne' t))) ((by omega : d ≤ u).trans (Nat.le_self_pow ho.ne' u))
  exact test.not_gt (h.trans_lt size)

private lemma weird_excess {n : ℕ} (hw : n.Weird) : ∃ x, 0 < x ∧ sigma 1 n = 2*n+x := by
  have h := hw.1
  unfold Nat.Abundant at h
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact ⟨(∑ j ∈ n.properDivisors, j)-n,by omega,by omega⟩

private lemma width {T B u o : ℕ} (hu : 1 < u) (b : 1000 ≤ B)
    (gap : 6 ∣ T) (dv : 3 ∣ B) (defic : T < 2*B)
    (ab : 2*(B*u^o) < T*weight u o) : 5*(2*u+35) ≤ 4*B := by
  have dm : 6 ∣ 2*B := Nat.mul_dvd_mul (dvd_refl 2) dv
  have d : T+6 ≤ 2*B := by omega
  have k := Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < u-1)
  rw [← mul_assoc 2 B, mul_assoc T] at k
  have lt := k.trans_le (Nat.mul_le_mul_left T (single_ratio (i := o) (by omega : 0 < u) (le_refl u)))
  rw [mul_assoc (2*B), mul_comm (u^o), ← mul_assoc, ← mul_assoc] at lt
  have core := lt_of_mul_lt_mul_right lt (Nat.zero_le _)
  rw [Nat.mul_sub,mul_one] at core
  have h := Nat.mul_le_mul_right u d
  rw [add_mul] at h
  omega

private lemma linear_low {n y : ℕ} (d : 405 ∣ n) (h : y < 35) :
    (Rep n y ∨ (0 < y ∧ Rep n (y-1))) ∧ (6 ∣ y → Rep n y) := by
  let ds : List ℕ := [1,3,5,9,15,27]
  have sound : ∀ i ∈ ds, i ∣ 405 := by decide
  have cert : ∀ a : Fin 35, (reachable ds a.val = true ∨
      (0 < a.val ∧ reachable ds (a.val-1) = true)) ∧
      (6 ∣ a.val → reachable ds a.val = true) := by decide +kernel
  have rep {u : ℕ} (hu : reachable ds u = true) : Rep n u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) hu
    exact ⟨s,fun i hi => (sound i (hs i hi)).trans d,he⟩
  obtain ⟨k,g⟩ := cert ⟨y,h⟩
  refine ⟨?_,fun h6 => rep (g h6)⟩
  rcases k with k|⟨a,k⟩
  · exact .inl (rep k)
  · exact .inr ⟨a,rep k⟩

private lemma seed11 : Span 35 4455 := by
  let ds : List ℕ := [1,3,5,9,11,15,27,33]
  have cert : ∀ t : Fin 81, 35 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 4455 ∧ i ≤ 33 := by decide
  apply extend (ds := [45,55,81,99,135,165,297,405,495,891,1485]) (b := 33) (u := 80) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma start11 {p i : ℕ} (pc : 11 = p) (hi : 0 < i) : Span 35 (405*p^i) := by
  subst p
  have digits : ∀ t, ∃ d ≤ 83, d%11 = t%11 ∧ Rep 405 d := by
    let ds : List ℕ := [1,3,5,9,15,27,45]
    have cert : ∀ i : Fin 11, ∃ v : Fin 58, v.val%11 = i.val ∧ reachable ds v.val = true := by
      decide +kernel
    intro t
    obtain ⟨v,he,hr⟩ := cert ⟨t%11,Nat.mod_lt _ (by decide)⟩
    have sound : ∀ i ∈ ds, i ∣ 405 := by decide
    obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
    exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [pow_succ',← mul_assoc]
  exact repeat_power seed11 (by decide) (by decide) (by decide) (by decide) digits j

private lemma seed13 : Span 35 5265 := by
  let ds : List ℕ := [1,3,5,9,13,15,27,39]
  have cert : ∀ t : Fin 81, 35 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 5265 ∧ i ≤ 39 := by decide
  apply extend (ds := [45,65,81,117,135,195,351,405,585,1053,1755]) (b := 39) (u := 80) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma start13 {p i : ℕ} (pc : 13 = p) (hi : 0 < i) : Span 35 (405*p^i) := by
  subst p
  have digits : ∀ t, ∃ d ≤ 83, d%13 = t%13 ∧ Rep 405 d := by
    let ds : List ℕ := [1,3,5,9,15,27,45]
    have cert : ∀ i : Fin 13, ∃ v : Fin 58, v.val%13 = i.val ∧ reachable ds v.val = true := by
      decide +kernel
    intro t
    obtain ⟨v,he,hr⟩ := cert ⟨t%13,Nat.mod_lt _ (by decide)⟩
    have sound : ∀ i ∈ ds, i ∣ 405 := by decide
    obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
    exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [pow_succ',← mul_assoc]
  exact repeat_power seed13 (by decide) (by decide) (by decide) (by decide) digits j

private lemma linear_start {p i : ℕ} (pc : p = 11 ∨ p = 13) (hi : 0 < i) : Span 35 (405*p^i) := by
  rcases pc with h|h
  · exact start11 h.symm hi
  exact start13 h.symm hi

set_option maxHeartbeats 1500000 in
private lemma linear_cover {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (hq : 13 ≤ q) (hr : 17 ≤ r) (hs : 19 ≤ s) (ht : 21 ≤ t) (hu : 23 ≤ u)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (pc : p = 11 ∨ p = 13) (size : 405*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (ab : 2*(405*p^i*q^j*r^k*s^l*t^m*u^o) < 726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (prim : ∀ d ∈ (405*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) :
    Span 35 (405*p^i*q^j*r^k*s^l*t^m*u^o) ∧ 405 ∣ 405*p^i*q^j*r^k*s^l*t^m*u^o := by
  have fq : ¬ q ∣ 405*p^i := prime_step qp (avoids 1 qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 405*p^i*q^j :=
    prime_step rp (prime_step rp (avoids 1 rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 405*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids 1 sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 405*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids 1 tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 405*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids 1 up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c1 := linear_start pc hi
  have g1 := Nat.mul_le_mul_left 405 (hp.trans (Nat.le_self_pow hi.ne' p))
  have g2 := Nat.mul_le_mul g1 (hq.trans (Nat.le_self_pow hj.ne' q))
  have d1 := Nat.dvd_mul_right 405 (p^i)
  have d2 := dvd_mul_of_dvd_left d1 (q^j)
  have g3 := Nat.mul_le_mul g2 (hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have d3 := dvd_mul_of_dvd_left d2 (r^k)
  have g4 := Nat.mul_le_mul g3 (hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s))
  have d4 := dvd_mul_of_dvd_left d3 (s^l)
  have g5 := Nat.mul_le_mul g4 (ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t))
  have d5 := dvd_mul_of_dvd_left d4 (t^m)
  have wide : 5*(2*u+35) ≤ 4*(405*p^i*q^j*r^k*s^l*t^m) := by
    refine width (T := 726*weight p i*weight q j*weight r k*weight s l*weight t m) (by omega : 1 < u) (by omega) ?_ ?_ ?_ ab
    · iterate 5 apply dvd_mul_of_dvd_left
      decide
    · exact dvd_trans (by decide : 3 ∣ 405) d5
    · have h := prim (405*p^i*q^j*r^k*s^l*t^m) (Nat.mem_properDivisors.mpr ⟨Nat.dvd_mul_right _ _, by
        have grow := hu.trans (Nat.le_self_pow ho.ne' u)
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < u^o)
          (show 0 < 405*p^i*q^j*r^k*s^l*t^m by omega)⟩)
      have sig := sigma_calc (e := 1) (i := i) (j := j) (k := k) (l := l) (m := m) (o := 0)
        pp qp rp sp tp up hp pq qr rs st tu
      simp only [pow_zero,weight,mul_one] at sig
      change sigma 1 (405*p^i*q^j*r^k*s^l*t^m) = 726*weight p i*weight q j*weight r k*weight s l*weight t m at sig
      rw [← sig,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold Nat.Deficient at h
      omega
  have rlim : r < 15000 := fourth rs st tu hk hl hm ho (Nat.mul_le_mul_left 2 g2)
    (by simpa only [← mul_assoc] using Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)) (by decide)
  have qlim : q < 500 := by
    by_contra! z
    have g := (scale (a := 500) (i := o) (scale (a := 500) (i := m) (scale (a := 500) (i := l) (scale (a := 500) (i := k) (scale (a := 500) (i := j) (scale (a := 11) (i := i) (show 726*405 ≤ 726*405 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega))
    have h : (726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1 ≤ 2*(405*p^i*q^j*r^k*s^l*t^m*u^o) := transport (by decide) g (by decide)
    rw [mul_one] at h
    exact ab.not_ge h
  have us : s < 105000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g3
      (z.trans (Nat.le_self_pow (by omega : l ≠ 0) s)))
      ((by omega : 105000 ≤ t).trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 105000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬405*11*13*17*105000*105000*105000 < 10^21 by decide) (g.trans_lt size)
  have ut : t < 7400000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul g4 (z.trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 7400000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬405*11*13*17*19*7400000*7400000 < 10^21 by decide) (g.trans_lt size)
  have low {n y : ℕ} (d : 405 ∣ n) (h : y < 35) : Rep n y ∨ (0 < y ∧ Rep n (y-1)) := (linear_low d h).1
  have c2 := grow c1 (fun _ => low d1) qp.pos fq (by omega) j
  have c3 := grow c2 (fun _ => low d2) rp.pos fr (by omega) k
  have c4 := grow c3 (fun _ => low d3) sp.pos fs (by omega) l
  have c5 := grow c4 (fun _ => low d4) tp.pos ft (by omega) m
  exact ⟨grow c5 (fun _ => low d5) up.pos fu wide o, dvd_mul_of_dvd_left d5 _⟩


set_option maxHeartbeats 1200000 in
private lemma linear {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pc : p = 11 ∨ p = 13) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 405*p^i*q^j*r^k*s^l*t^m*u^o < 10^21)
    (hw : (405*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (405*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have hq : 13 ≤ q := by omega
  have hr := gap (a := 15) (b := 17) rp (by omega) (by decide +kernel)
  have hs : 19 ≤ s := by omega
  have ht : 21 ≤ t := by omega
  have hu : 23 ≤ u := by omega
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig : sigma 1 (405*p^i*q^j*r^k*s^l*t^m*u^o) = 726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o :=
    sigma_calc (e := 1) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o)
      pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  have ab : 2*(405*p^i*q^j*r^k*s^l*t^m*u^o) < 726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by rw [eq']; exact Nat.lt_add_of_pos_right hx
  obtain ⟨reach,d⟩ := linear_cover pp qp rp sp tp up hp hq hr hs ht hu pq qr rs st tu
    hi hj hk hl hm ho pc size ab prim
  have ub : (726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤
      8*(405*p^i*q^j*r^k*s^l*t^m*u^o) :=
    transport (by decide) (scale (a := 23) (i := o) (scale (a := 21) (i := m) (scale (a := 19) (i := l) (scale (a := 17) (i := k) (scale (a := 13) (i := j) (scale (a := 11) (i := i) (show 726*405 ≤ 726*405 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)) (by decide)
  have dx : 6 ∣ x := by
    have a : 6 ∣ 726*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    have b : 3 ∣ 405*p^i*q^j*r^k*s^l*t^m*u^o := by
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    omega
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  apply contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  by_cases h : x < 35
  · exact (linear_low d h).2 dx
  exact reach x (by omega) (by omega)


private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma amgm2 (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  have aux (x y : ℕ) (h : y ≤ x) : 4*x*y ≤ (x+y)^2 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+z+y)^2 = 4*(y+z)*y+z^2 by ring]
    omega
  rcases le_total a b with h | h
  · simpa only [mul_assoc,mul_comm,mul_left_comm,add_comm] using aux b a h
  exact aux a b h

private lemma amgm4 (a b c d : ℕ) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 4^2*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 4^2*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (amgm2 _ _) (amgm2 _ _))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (amgm2 _ _) _
    _ = _ := by ring

private lemma amgm3 (a b c : ℕ) (pos : 0 < a+b+c) : 3^3*(a*b*c) ≤ (a+b+c)^3 := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4^4) pos)
  calc
    _ = 4^4*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
    _ ≤ _ := (amgm4 (3*a) (3*b) (3*c) (a+b+c)).trans (le_of_eq (by ring))

private lemma weaken {p A B V W m : ℕ} (pm : p ≤ m) (pp : 0 < p)
    (hd : A*(p+1)*W < B*p*V) : A*(m+1)*W < B*m*V := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le p)
  calc
    _ = A*W*((m+1)*p) := by ring
    _ ≤ A*W*((p+1)*m) := by
      apply Nat.mul_le_mul_left
      rw [add_mul,add_mul,one_mul,one_mul,mul_comm m p]
      omega
    _ = A*(p+1)*W*m := by ring
    _ < B*p*V*m := Nat.mul_lt_mul_of_pos_right hd (pp.trans_le pm)
    _ = _ := by ring

private lemma cube {q r s : ℕ} (qp : 0 < q) (rp : 0 < r) (sp : 0 < s)
    (hd : 31560914*((q+1)*(r+1)*(s+1)) < 31590000*(q*r*s)) :
    3250^3 ≤ q*r*s := by
  let A := q*r+q*s+r*s
  let V := q*r*s
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos qp rp) sp
  have h : 3250*A < 3*V := by
    rw [show (q+1)*(r+1)*(s+1) = V+A+(q+r+s+1) by unfold V A; ring] at hd
    change 31560914*(V+A+(q+r+s+1)) < 31590000*V at hd
    omega
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos qp rp) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (q*r) (q*s) (r*s) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
  calc
    _ = 3250^3*(3^3*V^2) := by unfold V; ring
    _ ≤ 3250^3*A^3 := Nat.mul_le_mul_left _ ha
    _ = (3250*A)^3 := by ring
    _ ≤ (3*V)^3 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold V; ring

private lemma low_prefix {n p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (sp : s.Prime) (tp : t.Prime) (hp : 15 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r)
    (rs : r+2 ≤ s) (st : s+2 ≤ t) (pos : 0 < n) (size : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (dv : 26325*p*q*r*s*t ∣ n) : 601 ≤ p := by
  by_contra! bad
  have sig : sigma 1 (26325*p*q*r*s) = 52514*(p+1)*(q+1)*(r+1)*(s+1) := by
    have eq := sigma_calc (e := 2) (p := 13) (i := 1) (j := 1) (k := 1) (l := 1) (m := 1) (o := 0)
      (by decide) pp qp rp sp tp (by decide) hp pq qr rs st
    rw [show 81*5^2*13^1 = 26325 by decide,
      show 121*weight 5 2*weight 13 1 = 52514 by decide] at eq
    have wr (a : ℕ) : weight a 1 = a+1 := by
      change 1+a^1 = a+1
      rw [pow_one,add_comm]
    rw [pow_zero,mul_one,show weight t 0 = 1 from rfl,mul_one,wr,wr,wr,wr,
      pow_one,pow_one,pow_one,pow_one] at eq
    exact eq
  have b0 := proper_bound pos prim
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 26325) pp.pos) qp.pos) rp.pos) sp.pos)
    tp.one_lt dv
  rw [sig] at b0
  have base : 52514*(p+1)*((q+1)*(r+1)*(s+1)) < 52650*p*(q*r*s) := by
    simpa only [← mul_assoc,show 2*26325 = 52650 by decide] using b0
  have lb : 387 ≤ p := by
    by_contra! p0
    apply base.not_ge
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  have h := weaken (by omega : p ≤ 600) pp.pos base
  have vol := cube qp.pos rp.pos sp.pos h
  have ht : 3250 ≤ t := by
    by_contra! lt
    have b : q*r*s ≤ 3249*3249*3249 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have l := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 26325 lb) vol) ht
  simp only [← mul_assoc] at l
  have big := l.trans (Nat.le_of_dvd pos dv)
  omega

private lemma saturated {n p w e f : ℕ} (pp : p.Prime) (wp : w.Prime) (lw : 11 ≤ w)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (dv : 81*5^e*w^f*p ∣ n) (lt : 2*(81*5^e*w^f) ≤ 121*weight 5 e*weight w f) : False := by
  have h := proper_bound pos prim
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 81) (pow_pos (by decide) e)) (pow_pos wp.pos f)) pp.one_lt dv
  rw [sigma_step wp (avoids e wp lw) f, sigma_step (by decide : Nat.Prime 5) (by decide) e] at h
  have hh : sigma 1 81 = 121 := by
    rw [show 81 = 3^4 by decide,sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  rw [hh] at h
  exact lt.not_gt h

end FourthBridge

open FourthBridge

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro ⟨high,fixed,upper⟩ n size odd ab prim h3 card h5 h7 e3
  by_contra contra
  obtain ⟨w,p,q,r,s,t,v,z,i,j,k,l,m,wp,pp,qp,rp,sp,tp,lo,pw,pq,qr,rs,st,hv,hz,hi,hj,hk,hl,hm,shape⟩ :=
    sorted odd h3 card h5 h7 e3
  have ordered : (∀ x ∈ ([(3,4),(5,v),(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] : List (ℕ × ℕ)), x.1.Prime) ∧
      ([(3,4),(5,v),(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] : List (ℕ × ℕ)).Pairwise (fun x y => x.1 < y.1) := by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    constructor
    · exact ⟨Nat.prime_three,by decide,wp,pp,qp,rp,sp,tp⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,fun _ h => h.elim,List.Pairwise.nil⟩ <;> omega
  have tail : ∀ p : ℕ, p.Prime → 11 ≤ p → Odd p :=
    fun p hp lo => Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hw : n.Weird := ⟨ab,contra⟩
  have first : w < 15 := by
    by_contra! hh
    refine high [(3,4),(5,v)] [(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,hv,by intro h; contradiction⟩ .nil)
    · simp only [List.foldr]
      exact ⟨hh,by omega,wp,tail _ wp lo,hz,pw,by omega,pp,tail _ pp (by omega),hi,
        pq,by omega,qp,tail _ qp (by omega),hj,qr,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,st,by omega,tp,tail _ tp (by omega),hm,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  have cases : w = 11 ∨ w = 13 := by
    have test : ∀ w : Fin 15, w.val.Prime → 11 ≤ w.val → w.val = 11 ∨ w.val = 13 := by decide +kernel
    exact test ⟨w,first⟩ wp lo
  by_cases eq : v = 1
  · subst v
    rw [shape] at size hw prim
    exact linear wp pp qp rp sp tp lo cases pw pq qr rs st hz hi hj hk hl hm size hw prim
  have pos : 0 < n := Nat.pos_of_ne_zero (by intro h; rw [h] at odd; simp at odd)
  have div {e f : ℕ} (he : e ≤ v) (hf : f ≤ z) : 81*5^e*w^f*p ∣ n := by
    rw [shape]
    iterate 4 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
      (pow_dvd_pow 5 he)) (pow_dvd_pow w hf)) (dvd_pow_self p hi.ne')
  have v2 : 2 ≤ v := by omega
  rcases cases with rfl|rfl
  · exact saturated (w := 11) pp wp lo pos prim (div v2 hz) (by decide)
  have ev : v = 2 := by
    by_contra h
    exact saturated (w := 13) pp wp lo pos prim (div (by omega : 3 ≤ v) hz) (by decide)
  have ez : z = 1 := by
    by_contra h
    exact saturated (w := 13) pp wp lo pos prim (div v2 (by omega : 2 ≤ z)) (by decide)
  subst v z
  have dv : 26325*p*q*r*s*t ∣ n := by
    rw [shape]
    refine Nat.mul_dvd_mul ?_ (dvd_pow_self t hm.ne')
    refine Nat.mul_dvd_mul ?_ (dvd_pow_self s hl.ne')
    refine Nat.mul_dvd_mul ?_ (dvd_pow_self r hk.ne')
    refine Nat.mul_dvd_mul ?_ (dvd_pow_self q hj.ne')
    refine Nat.mul_dvd_mul ?_ (dvd_pow_self p hi.ne')
    exact dvd_refl 26325
  have lower := low_prefix pp qp rp sp tp pw pq qr rs st pos size prim dv
  by_cases hp : p = 601
  · subst p
    refine fixed [(3,4),(5,2),(13,1),(601,i)] [(q,j),(r,k),(s,l),(t,m)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
    · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨(by decide : Nat.Prime 5),rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨wp,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨(show Nat.Prime 601 from pp),rfl,(show 1 ≤ i from hi),fun h => nomatch h⟩ .nil)))
    · simp only [List.foldr]
      exact ⟨pq,by omega,qp,tail _ qp (by omega),hj,qr,by omega,rp,tail _ rp (by omega),hk,
        rs,by omega,sp,tail _ sp (by omega),hl,st,by omega,tp,tail _ tp (by omega),hm,trivial⟩
    all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,← mul_assoc,← shape]
    · exact size
    · exact hw
    exact prim
  have hh : 603 ≤ p := gap (a := 602) pp (by omega) (by decide +kernel)
  refine upper [(3,4),(5,2),(13,1)] [(p,i),(q,j),(r,k),(s,l),(t,m)] ⟨?_,?_,rfl⟩ ordered ?_ ?_ ?_
  · exact .cons ⟨Nat.prime_three,rfl,le_rfl,fun _ => rfl⟩
      (.cons ⟨(by decide : Nat.Prime 5),rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨wp,rfl,le_rfl,fun _ => rfl⟩ .nil))
  · simp only [List.foldr]
    exact ⟨hh,by omega,pp,tail _ pp (by omega),hi,pq,by omega,qp,tail _ qp (by omega),hj,
      qr,by omega,rp,tail _ rp (by omega),hk,rs,by omega,sp,tail _ sp (by omega),hl,
      st,by omega,tp,tail _ tp (by omega),hm,trivial⟩
  all_goals simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc,← shape]
  · exact size
  · exact hw
  exact prim
