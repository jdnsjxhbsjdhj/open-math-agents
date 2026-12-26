import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! Use the supplied closures and lift the divisor interval of 495 through
all later prime powers. The small missing excesses force 5 and 11 to be
repeated. Strict deficiency and AM–GM then force the prefix 1824075 and
bound the next primes. A divisibility certificate for the last two primes
eliminates the remaining excess. -/

namespace Eleven13
open Finset ArithmeticFunction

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

private lemma five_digit (t : ℕ) : ∃ d ≤ 12, d%5 = t%5 ∧ Rep 9 d := by
  have cert : ∀ i : Fin 5, ∃ v : Fin 13, v.val%5 = i.val ∧ reachable [1,3,9] v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%5,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ([1,3,9] : List ℕ), i ∣ 9 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := [1,3,9]) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

/-- For a repeated prime, reserve a set of digits free of that prime. -/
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

private lemma avoids (e : ℕ) {p : ℕ} (pp : p.Prime) (hp : 11 ≤ p) : ¬p ∣ 9*5^e := by
  rw [pp.dvd_mul]
  have h : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hd : ¬p ∣ 3^2 := fun d => h (pp.dvd_of_dvd_pow d)
  exact not_or_intro hd
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (pp.dvd_of_dvd_pow h))

private lemma sigma_calc {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) :
    sigma 1 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) = 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by
  have fp : ¬ p ∣ 9*5^e :=
    avoids e pp (by omega)
  have fq : ¬ q ∣ 9*5^e*p^i :=
    prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 9*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 9*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 9*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  rw [sigma_step up fu o,
      sigma_step tp ft m,
      sigma_step sp fs l,
      sigma_step rp fr k,
      sigma_step qp fq j,
      sigma_step pp fp i,
      sigma_step (show Nat.Prime 5 by decide) (by decide : ¬5 ∣ 9) e]
  have h : sigma 1 9 = 13 := by
    rw [sigma_one_apply]; decide +kernel
  rw [h]

private lemma transport {T M A B C D : ℕ} (hp : 0 < A) (h : T*A ≤ B*M) (hc : B*C ≤ D*A) :
    T*C ≤ D*M := by
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm T,mul_right_comm D]
  apply le_trans (Nat.mul_le_mul_right C h)
  rw [mul_right_comm B]
  exact Nat.mul_le_mul_right _ hc

private lemma upper {e p q r s t u i j k l m o : ℕ}
    (hp : 11 ≤ p) (hq : 19 ≤ q) (hr : 21 ≤ r) (hs : 23 ≤ s) (ht : 25 ≤ t) (hu : 27 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤ 8*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 27) (i := o) (scale (a := 25) (i := m) (scale (a := 23) (i := l) (scale (a := 21) (i := k) (scale (a := 19) (i := j) (scale (a := 11) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (by omega)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*197683200 ≤ 4429049625*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 197683200) g (by decide)

private lemma qbound {e p q r s t u i j k l m o : ℕ}
    (hp : 11 ≤ p) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) (he : 1 ≤ e)
    (case5 : 2 ≤ e → q < 69) (ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o) : q < 150 := by
  by_contra! z
  obtain rfl : e = 1 := by omega
  change 90*p^i*q^j*r^k*s^l*t^m*u^o < 78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o at ab
  have g := scale (a := 150) (i := o) (scale (a := 150) (i := m) (scale (a := 150) (i := l) (scale (a := 150) (i := k) (scale (a := 150) (i := j) (scale (a := 11) (i := i) (show 78*1 ≤ 78*1 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*734397757490 ≤ 65154375000000*(p^i*q^j*r^k*s^l*t^m*u^o) at g
  exact ab.not_ge (by simpa only [← mul_assoc,mul_one] using transport (C := 1) (D := 90) (by decide : 0 < 734397757490) g (by decide))

private lemma fourth {r s t u k l m o F L d : ℕ} (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (preBound : L ≤ F)
    (size : F*r^k*s^l*t^m*u^o < 2*10^21) (test : 2*10^21 ≤ L*d*d*d*d) : r < d := by
  by_contra! bad
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul preBound
    (bad.trans (Nat.le_self_pow hk.ne' r))) ((by omega : d ≤ s).trans (Nat.le_self_pow hl.ne' s)))
    ((by omega : d ≤ t).trans (Nat.le_self_pow hm.ne' t))) ((by omega : d ≤ u).trans (Nat.le_self_pow ho.ne' u))
  exact test.not_gt (h.trans_lt size)

private lemma seed : Span 23 495 := by
  let ds : List ℕ := [1,3,5,9,11,15,33,45]
  have cert : ∀ t : Fin 100, 23 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 495 ∧ i ≤ 45 := by decide
  apply extend (ds := [55,99,165]) (b := 45) (u := 99) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma start {p i e : ℕ} (pc : p = 11) (hi : 0 < i) (he : 1 ≤ e) : Span 23 (9*5^e*p^i) := by
  subst p
  have digits : ∀ t, ∃ d ≤ 83, d%11 = t%11 ∧ Rep 45 d := by
    let ds : List ℕ := [1,3,5,9,15]
    have cert : ∀ i : Fin 11, ∃ v : Fin 29, v.val%11 = i.val ∧ reachable ds v.val = true := by
      decide +kernel
    intro t
    obtain ⟨v,he,hr⟩ := cert ⟨t%11,Nat.mod_lt _ (by decide)⟩
    have sound : ∀ i ∈ ds, i ∣ 45 := by decide
    obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
    exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩
  have ds : ∀ t, ∃ d ≤ 83, d%5 = t%5 ∧ Rep 9 d := by
    intro t
    obtain ⟨d,hd,he,r⟩ := five_digit t
    exact ⟨d,by omega,he,r⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
  have c := repeat_power seed (by decide) (by decide) (by decide) (by decide) ds a
  rw [show 9*5^(1+a)*11^(j+1) = 495*5^a*11^j by rw [pow_add,pow_succ]; ring]
  have g := Nat.le_mul_of_pos_right 495 (by positivity : 0 < 5^a)
  exact repeat_power c (by decide) (by decide) (dvd_mul_of_dvd_left (by decide) _) (by omega) digits j

private lemma low {n x : ℕ} (dv : 495 ∣ n) (small : x < 23) :
    (Rep n x ∨ (0 < x ∧ Rep n (x-1))) ∧ (¬(x = 2 ∨ x = 7 ∨ x = 22) → Rep n x) := by
  let ds : List ℕ := [1,3,5,9,11,15]
  have sound : ∀ i ∈ ds, i ∣ 495 := by decide
  have cert : ∀ a : Fin 23, (reachable ds a.val = true ∨
      (0 < a.val ∧ reachable ds (a.val-1) = true)) ∧
      (¬(a.val = 2 ∨ a.val = 7 ∨ a.val = 22) → reachable ds a.val = true) := by decide +kernel
  have rep {u : ℕ} (hu : reachable ds u = true) : Rep n u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) hu
    exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩
  obtain ⟨k,g⟩ := cert ⟨x,small⟩
  refine ⟨?_,fun h6 => rep (g h6)⟩
  rcases k with k|⟨a,k⟩
  · exact .inl (rep k)
  · exact .inr ⟨a,rep k⟩

private lemma first_weight (d : ℕ) : weight d 1 = d+1 := by
  change 1+d^1 = d+1
  rw [pow_one,add_comm]

private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))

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

private lemma volume {r s t u T M : ℕ} (pr : 0 < r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (h : T*((r+1)*(s+1)*(t+1)) < M*(r*s*t)) :
    T < M ∧ T/(M-T) < r ∧ (3*T/(M-T))^4 ≤ r*s*t*u := by
  have f : T*(r+1) < M*r := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s*t))
    rw [mul_assoc T,mul_assoc M]
    apply lt_of_le_of_lt _ (by simpa only [mul_assoc] using h :
      T*((r+1)*((s+1)*(t+1))) < M*(r*(s*t)))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
  have lt : T < M := by
    by_contra! bad
    exact f.not_ge (Nat.mul_le_mul bad (by omega))
  have gp : 0 < M-T := by omega
  refine ⟨lt,(Nat.div_lt_iff_lt_mul gp).mpr ?_,?_⟩
  · rw [mul_comm,Nat.sub_mul]
    rw [mul_add,mul_one] at f
    omega
  let L := 3*T/(M-T)
  let A := r*s+r*t+s*t
  let V := r*s*t
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos pr (by omega)) (by omega)
  have small : L*A ≤ 3*V := by
    rw [show (r+1)*(s+1)*(t+1) = V+A+(r+s+t+1) by unfold V A; ring] at h
    rw [mul_add,mul_add] at h
    have k : T*A ≤ (M-T)*V := by rw [Nat.sub_mul]; change T*V+T*A+_ < M*V at h; omega
    apply le_of_mul_le_mul_left _ gp
    rw [← mul_assoc, mul_comm (M-T) L]
    have h' := Nat.mul_le_mul_right A (Nat.div_mul_le_self (3*T) (M-T))
    rw [mul_assoc 3 T A] at h'
    exact h'.trans ((Nat.mul_le_mul_left 3 k).trans (by rw [mul_left_comm]))
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos pr (by omega)) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (r*s) (r*t) (s*t) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  have b : L^3 ≤ V := by
    apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
    calc
      _ = L^3*(3^3*V^2) := by ring
      _ ≤ L^3*A^3 := Nat.mul_le_mul_left _ ha
      _ = (L*A)^3 := by ring
      _ ≤ (3*V)^3 := Nat.pow_le_pow_left small _
      _ = _ := by ring
  have c : L ≤ u := by
    by_contra! z
    have j : V ≤ u^3 := by rw [show u^3 = u*u*u by ring]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (Nat.pow_lt_pow_left z (by decide : 3 ≠ 0)).not_ge (b.trans j)
  rw [show (3*T/(M-T))^4 = L^3*L by rfl]
  exact Nat.mul_le_mul b c

private lemma weight_zero (d : ℕ) : weight d 0 = 1 := rfl

private lemma strict {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)

    (ho : 0 < o) (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    {a b c d f g : ℕ} (ha : a ≤ e) (hb : b ≤ i) (hc : c ≤ j) (hd : d ≤ k) (hf : f ≤ l) (hg : g ≤ m) :
    13*weight 5 a*weight p b*weight q c*weight r d*weight s f*weight t g < 18*5^a*p^b*q^c*r^d*s^f*t^g := by
  have p0 := pp.pos
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have F : 0 < 9*5^a*p^b*q^c*r^d*s^f*t^g := by positivity
  have dv : 9*5^a*p^b*q^c*r^d*s^f*t^g ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 ha)) (pow_dvd_pow p hb)) (pow_dvd_pow q hc))
      (pow_dvd_pow r hd)) (pow_dvd_pow s hf)) (pow_dvd_pow t hg)
  have lt : 9*5^a*p^b*q^c*r^d*s^f*t^g < 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
    have v := Nat.mul_lt_mul_of_pos_left (up.one_lt.trans_le (Nat.le_self_pow ho.ne' u)) F
    rw [mul_one] at v
    exact v.trans_le (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) dv))
  have h := prim _ (Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt⟩)
  have sig := sigma_calc (e := a) (i := b) (j := c) (k := d) (l := f) (m := g) (o := 0)
    pp qp rp sp tp up hp pq qr rs st tu
  rw [pow_zero,mul_one,weight_zero,mul_one,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at sig
  unfold Nat.Deficient at h
  rw [← sig]
  have r' := Nat.add_lt_add_right h (9*5^a*p^b*q^c*r^d*s^f*t^g)
  simpa only [← two_mul,← mul_assoc,show 2*9 = 18 by decide] using r'

private lemma carry {u o F T : ℕ} (up : 1 < u) (wide : 200 ≤ F)
    (d : T < 2*F) (ab : 2*F*u^o < T*weight u o) (m6 : 6 ∣ 2*F) (t6 : 6 ∣ T) :
    5*(2*u+23) ≤ 4*F := by
  have h : 2*F*(u-1) < T*u := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (u^o))
    rw [mul_right_comm,mul_assoc T]
    exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < u-1)).trans_le (by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (single_ratio (by omega : 0 < u) le_rfl))
  rw [Nat.mul_sub,mul_one] at h
  have h' := Nat.mul_le_mul_right u (by omega : T+6 ≤ 2*F)
  rw [add_mul] at h'
  omega

private lemma middle {q r : ℕ} (hq : 19 ≤ q) (qr : q+2 ≤ r)
    (d : 936*(q+1)*(r+1) < 990*q*r) : 1200 ≤ q*r ∧ 35 ≤ r := by
  have v : 936*(q+r) < 54*(q*r) := by nlinarith only [d]
  have p : 0 < q*r := Nat.mul_pos (by omega) (by omega)
  have bound : 936^2*(4*q*r) ≤ 54^2*(q*r)^2 := by
    have h := Nat.pow_le_pow_left v.le 2
    rw [mul_pow,mul_pow] at h
    exact (Nat.mul_le_mul_left _ (amgm2 q r)).trans h
  have k : 1200 ≤ q*r := by
    rw [show 4*q*r = 4*(q*r) by ring,← mul_assoc (936^2) 4 (q*r), sq (q*r),← mul_assoc (54^2) (q*r) (q*r)] at bound
    by_contra! z
    have h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega : q*r < 1200) (by decide : 0 < 54^2)) p
    omega
  refine ⟨k,?_⟩
  by_contra! h
  have z := Nat.mul_le_mul (by omega : q ≤ 34) (by omega : r ≤ 34)
  omega

private lemma secondCarry {e p q r s t u i j k l m o : ℕ}
    (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (pc : p = 11) (hq : 19 ≤ q) (ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o) (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) :
    5*(2*r+23) ≤ 4*(9*5^e*p^i*q^j) := by
  have gb := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have gp := hp.trans (Nat.le_self_pow hi.ne' p)
  have gq := hq.trans (Nat.le_self_pow hj.ne' q)
  have F := Nat.mul_le_mul (Nat.mul_le_mul gb gp) gq
  by_cases large : 47025 ≤ 9*5^e*p^i*q^j
  · have ub : r < 18000 := fourth rs st tu hk hl hm ho (Nat.mul_le_mul_left 2 large)
      (by simpa only [← mul_assoc] using Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)) (by decide)
    omega
  have ee : e = 1 := by
    by_contra! z
    exact large (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9
      (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ e))) gp) gq)
  have ii : i = 1 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul gb ((Nat.pow_le_pow_left hp 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ i)))) gq
    omega
  have jj : j = 1 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul gb gp) ((Nat.pow_le_pow_left hq 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ j)))
    omega
  by_contra! z
  have rlo : 3600 ≤ r := by omega
  clear * - ab pc ee ii jj hq qr rs st tu rp sp tp up rlo
  subst p e i j
  rw [pow_one,pow_one,pow_one,first_weight q] at ab
  change 990*q*r^k*s^l*t^m*u^o < 936*(q+1)*weight r k*weight s l*weight t m*weight u o at ab
  have base : 936*(q+1)*19 ≤ 18720*q := by linarith only [hq]
  have h := scale (i := o) (a := 3600) (scale (i := m) (a := 3600)
    (scale (i := l) (a := 3600) (scale (i := k) (a := 3600) base rp.pos rlo)
      sp.pos (rlo.trans ((Nat.le_add_right _ 2).trans rs))) tp.pos (rlo.trans ((Nat.le_add_right _ 2).trans rs |>.trans ((Nat.le_add_right _ 2).trans st)))) up.pos (rlo.trans ((Nat.le_add_right _ 2).trans rs |>.trans ((Nat.le_add_right _ 2).trans st) |>.trans ((Nat.le_add_right _ 2).trans tu)))
  have g := transport (C := 1) (D := 990) (by decide : 0 < 19*3599*3599*3599*3599) h (by decide)
  exact ab.not_ge (by simpa only [mul_one,← mul_assoc] using g)

private lemma bigQ {q e i j k l m o r s t u : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (tp : t.Prime) (up : u.Prime) (pq : 11+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s)
    (st : s+2 ≤ t) (tu : t+2 ≤ u) (he : 2 ≤ e) (hi : 2 ≤ i) (hj : 0 < j) (ho : 0 < o)
    (prim : ∀ d ∈ (9*5^e*11^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : 63 ≤ q := by
  have g := strict (p := 11) (by decide) qp rp sp tp up (by decide) pq qr rs st tu ho prim he hi hj
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  simp only [pow_zero,weight_zero,mul_one,first_weight q,pow_one] at g
  change 53599*(q+1) < 54450*q at g
  omega

set_option maxHeartbeats 2000000 in
private lemma lastCarry {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (pc : p = 11) (ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o) (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    (wide : 200 ≤ 9*5^e*p^i*q^j*r^k*s^l*t^m) : 5*(2*u+23) ≤ 4*(9*5^e*p^i*q^j*r^k*s^l*t^m) := by
  have d := strict pp qp rp sp tp up hp pq qr rs st tu ho prim (le_refl e) (le_refl i) (le_refl j) (le_refl k) (le_refl l) (le_refl m)
  by_cases small : e = 1 ∨ i = 1
  · apply carry (T := 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m) (o := o) up.one_lt wide
    · simpa only [← mul_assoc,show 2*9 = 18 by decide] using d
    · simpa only [← mul_assoc,show 2*9 = 18 by decide] using ab
    · simp only [← mul_assoc]
      iterate 6 apply dvd_mul_of_dvd_left
      decide
    · iterate 4 apply dvd_mul_of_dvd_left
      rcases small with h|h
      · rw [h]; apply dvd_mul_of_dvd_left; decide
      · rw [h,pc]; apply dvd_mul_of_dvd_right; decide
  subst p
  have ge : 2 ≤ e := by omega
  have gi : 2 ≤ i := by omega
  have lo := bigQ qp rp sp tp up pq qr rs st tu ge gi hj ho prim
  have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) ge))
    (Nat.pow_le_pow_right (by decide : 0 < 11) gi)) (lo.trans (Nat.le_self_pow hj.ne' _)))
    ((by omega : 65 ≤ r).trans (Nat.le_self_pow hk.ne' _)))
    ((by omega : 67 ≤ s).trans (Nat.le_self_pow hl.ne' _)))
    ((by omega : 69 ≤ t).trans (Nat.le_self_pow hm.ne' _))
  have lim := (Nat.mul_le_mul g (Nat.le_self_pow ho.ne' _)).trans_lt size
  omega

set_option maxHeartbeats 2500000 in
private lemma cover {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (pc : p = 11) (hq : 19 ≤ q) (qlim : q < 150) (ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) :
    Span 23 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) ∧ 495 ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
  have fq : ¬ q ∣ 9*5^e*p^i := prime_step qp (avoids e qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 9*5^e*p^i*q^j :=
    prime_step rp (prime_step rp (avoids e rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 9*5^e*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 9*5^e*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c1 := start pc hi he
  have g0 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have d0 : 45 ∣ 9*5^e := Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 he)
  have g1 := Nat.mul_le_mul g0 (hp.trans (Nat.le_self_pow hi.ne' p))
  have g2 := Nat.mul_le_mul g1 (hq.trans (Nat.le_self_pow hj.ne' q))
  have d1 : 495 ∣ 9*5^e*p^i := Nat.mul_dvd_mul d0 (show 11 ∣ p^i by rw [pc]; exact dvd_pow_self 11 hi.ne')
  have d2 := dvd_mul_of_dvd_left d1 (q^j)
  have d3 := dvd_mul_of_dvd_left d2 (r^k)
  have d4 := dvd_mul_of_dvd_left d3 (s^l)
  have d5 := dvd_mul_of_dvd_left d4 (t^m)
  have d := strict pp qp rp sp tp up hp pq qr rs st tu ho prim he hi hj hk (Nat.zero_le _) (Nat.zero_le _)
  rw [pc] at d
  simp only [weight_zero,pow_zero,mul_one,first_weight q,first_weight r,pow_one] at d
  obtain ⟨prod,r35⟩ := middle hq qr d
  have g3 := Nat.mul_le_mul g1 (prod.trans (Nat.mul_le_mul (Nat.le_self_pow hj.ne' q) (Nat.le_self_pow hk.ne' r)))
  rw [← mul_assoc (9*5^e*p^i)] at g3
  have g4 := Nat.mul_le_mul g3 ((by omega : 37 ≤ s).trans (Nat.le_self_pow hl.ne' s))
  have g5 := Nat.mul_le_mul g4 ((by omega : 39 ≤ t).trans (Nat.le_self_pow hm.ne' t))
  have wide := lastCarry pp qp rp sp tp up hp pq qr rs st tu he hi hj hk hl hm ho pc ab size prim (by omega)
  have rwide := secondCarry rp sp tp up hp qr rs st tu he hi hj hk hl hm ho pc hq ab size
  have us : s < 190000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g3
      (z.trans (Nat.le_self_pow hl.ne' s))) ((by omega : 190000 ≤ t).trans (Nat.le_self_pow hm.ne' t)))
      ((by omega : 190000 ≤ u).trans (Nat.le_self_pow ho.ne' u))
    exact (show ¬495*1200*190000*190000*190000 < 10^21 by decide) (g.trans_lt size)
  have ut : t < 8000000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul g4 (z.trans (Nat.le_self_pow hm.ne' t)))
      ((by omega : 8000000 ≤ u).trans (Nat.le_self_pow ho.ne' u))
    exact (show ¬495*1200*37*8000000*8000000 < 10^21 by decide) (g.trans_lt size)
  have lower {n y : ℕ} (d : 495 ∣ n) (h : y < 23) : Rep n y ∨ (0 < y ∧ Rep n (y-1)) := (low d h).1
  have c2 := grow c1 (fun _ => lower d1) qp.pos fq (by omega) j
  have c3 := grow c2 (fun _ => lower d2) rp.pos fr rwide k
  have c4 := grow c3 (fun _ => lower d3) sp.pos fs (by omega) l
  have c5 := grow c4 (fun _ => lower d4) tp.pos ft (by omega) m
  exact ⟨grow c5 (fun _ => lower d5) up.pos fu wide o, dvd_mul_of_dvd_left d5 _⟩

private lemma pair {s t u T M L : ℕ} (hs : 0 < s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (d : T*(s+1)*(t+1) < M*s*t) (h : M*L ≤ T*(L+2)) : L^3 ≤ s*t*u := by
  have g : T*(s+t) ≤ (M-T)*(s*t) := by
    rw [Nat.sub_mul,← mul_assoc,Nat.le_sub_iff_add_le]
    · nlinarith only [d,Nat.zero_le T]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (drop (drop d)).le)
  have pos : 0 < M-T := Nat.sub_pos_of_lt (drop (drop d))
  have low : L*(s+t) ≤ 2*(s*t) := by
    have k : (M-T)*L ≤ 2*T := by rw [Nat.sub_mul,Nat.sub_le_iff_le_add]; nlinarith only [h]
    apply le_of_mul_le_mul_left _ pos
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ k).trans
    simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left 2 g
  have b : L^2 ≤ s*t := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hs) (by omega : 0 < t))
    calc
      _ ≤ L^2*(s+t)^2 := Nat.mul_le_mul_left _ (amgm2 s t)
      _ = (L*(s+t))^2 := (mul_pow _ _ _).symm
      _ ≤ (2*(s*t))^2 := Nat.pow_le_pow_left low _
      _ = _ := by ring
  have c : L ≤ u := by
    by_contra! bad
    exact (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)).not_ge
      (b.trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)))
  exact Nat.mul_le_mul b c

private lemma window {r s t u : ℕ} (hr : 1067 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (rh : r < 1657) (d : 3644732*(r+1)*(s+1)*(t+1) < 3648150*r*s*t)
    (sz : 1824075*r*s*t*u < 10^21) : 1501 ≤ r ∧ 2900 ≤ s := by
  have min1 : 1451 ≤ r := by
    by_contra! z
    have h := pair (L := 8065) (by omega) st tu d (by omega)
    have k := Nat.mul_le_mul (Nat.mul_le_mul_left 1824075 hr) h
    rw [← mul_assoc,← mul_assoc] at k
    omega
  have min2 : 1501 ≤ r := by
    by_contra! z
    have h := pair (L := 7381) (by omega) st tu d (by omega)
    have k := Nat.mul_le_mul (Nat.mul_le_mul_left 1824075 min1) h
    rw [← mul_assoc,← mul_assoc] at k
    omega
  have g := drop d
  have pos : 3644732*(r+1) < 3648150*r := drop g
  have hi : (3648150*r-3644732*(r+1))*2900 ≤ 3644732*(r+1) := by omega
  refine ⟨min2,?_⟩
  by_contra! z
  have n := (Nat.mul_le_mul_left (3648150*r-3644732*(r+1)) (by omega : s ≤ 2900)).trans hi
  rw [Nat.sub_mul] at n
  rw [mul_add,mul_one] at g
  omega

private def allowed (a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 109) == 1 && Nat.gcd (a+1) 55 == 1

private def candidates : List ℕ :=
  [1531,1543,1567,1597,1621,1657,1663,1723,1741,1747,1753,1777,1783,1801,
    1831,1861,1867,1873,1933,1951,1987,1993,2011,2017,2053,2083,2113,2131,
    2137,2143,2161,2203,2251,2281,2293,2311,2341,2347,2371,2377,2383,2437,
    2467,2473,2503,2521,2557,2593,2647,2671,2677,2707,2713,2731,2767,2791,
    2797,2803,2833,2851,2857,2887,2917,2953,2971,3001,3037,3061,3067,3121,
    3163,3181,3187,3217,3253,3271,3301,3307,3313,3331,3361,3373,3391,3433,
    3457,3463,3511,3517,3547,3571,3583,3613,3631,3637,3643,3691,3697,3727,
    3733,3793,3823,3847,3853,3877,3907,3931,3943,3967,4021,4027,4051,4057,
    4093,4111,4153,4177,4231,4243,4261,4273,4297,4327,4357,4363,4423,4441,
    4447,4483,4507,4513,4561,4567,4591,4603,4621,4651,4657,4723,4783,4801,
    4813,4831,4903,4933,4951,4957,4987,5011,5023,5077,5101,5107,5113,5167,
    5197,5227,5233,5281,5347,5407,5413,5431,5437,5443,5503,5527,5557,5563,
    5581,5623,5641,5647,5683,5701,5737,5743,5791,5821,5827,5857,5881,5923,
    5953,6007,6037,6043,6067,6073,6091,6121,6133,6151,6163,6211,6217,6271,
    6277,6301,6337,6343,6361,6367,6373,6397,6421,6427,6451,6481,6547,6553,
    6571,6607,6637,6661,6673,6691,6703,6733,6763,6781,6793,6823,6871,6883,
    6961,6967,6991,6997,7027,7057,7177,7207,7213,7243,7297,7321,7333,7351,
    7393,7411,7417,7477,7507,7537,7561,7573,7591,7603,7621,7681,7687,7717,
    7723,7741,7753,7867,7873,7927,7933,7951,7993,8011,8017,8053,8101,8167,
    8191,8221,8233,8263,8287,8311,8317,8353,8377,8431,8443,8461,8467,8521,
    8527,8563,8581,8641,8647,8677,8707,8713,8731,8737,8761,8803,8863,8893,
    8923,8941,8971,9001,9007,9013,9043,9067,9091,9103,9127,9133,9157,9181,
    9187,9241,9277,9337,9343,9391,9397,9403,9421,9433,9463,9511,9601,9631,
    9643,9661,9697,9721,9733,9781,9787,9817,9871,9883,9901,9907,9931,9967,
    9973,10093,10111,10177,10243,10267,10303,10321,10333,10357,10453,10477,10501,10513,
    10531,10567,10597,10627,10651,10657,10663,10687,10711,10723,10753,10771,10831,10837,
    10861,10891,10903,10957,10987,10993,11047,11071,11083,11113,11161,11173,11251,11257,
    11287,11311,11317,11353,11383,11437,11443,11467,11491,11497]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma candidates_eq :
    candidates = (List.range' 1501 1667 6).filter allowed := by decide +kernel

/- The two smaller primes a,b determine T=σ(Bab), A=2Bab−T and C=T²+A(T−2).
The ordered pair c<d makes Ac<2T and (Ac−T)(Ad−T)=C. -/
private def testThird (A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c) || (C % (A*c-T) != 0 && testThird A T C cs)

private def testSecond (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := 3644732*(a+1)*(b+1)
    let A := 3648150*a*b-T
    decide (10^21 ≤ 1824075*a*b^3) ||
      ((decide (b ≤ a ∨ b < 2900) || testThird A T (T*T+A*(T-2)) bs) && testSecond a bs)

private def first : ℕ → ℕ → Bool
  | 0,z => decide (6*z+1 < 1501) || !allowed (6*z+1) || testSecond (6*z+1) candidates
  | k+1,z => first k z && first k (z+2^k)

private lemma sorted : candidates.Pairwise (· < ·) := by
  rw [candidates_eq]
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 6)

private lemma candidate {a : ℕ} (ha : 1501 ≤ a) (hu : a < 11500)
    (res : a = 6*(a/6)+1) (ok : allowed a = true) : a ∈ candidates := by
  rw [candidates_eq,List.mem_filter,List.mem_range']
  exact ⟨⟨a/6-250,by omega,by omega⟩,ok⟩

private lemma third_sound {A T C c : ℕ} {cs : List ℕ} (sorted : cs.Pairwise (· < ·))
    (ok : testThird A T C cs = true) (mem : c ∈ cs) (hi : A*c < 2*T) : ¬ (A*c-T) ∣ C := by
  induction cs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ c := by
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · exact (hx c h).le
    have hy := Nat.mul_le_mul_left A le
    simp only [testThird,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mem with rfl | hm
    · simpa [Nat.dvd_iff_mod_eq_zero] using h
    · exact ih hs ht hm

private lemma second_sound {a b c A T : ℕ} {bs : List ℕ} (sorted : bs.Pairwise (· < ·))
    (ok : testSecond a bs = true) (mb : b ∈ bs) (mc : c ∈ bs) (ab : a < b) (bc : b < c) (hb : 2900 ≤ b)
    (bound : 1824075*a*b^3 < 10^21) (tdef : T = 3644732*(a+1)*(b+1))
    (adef : A = 3648150*a*b-T) (hi : A*c < 2*T) : ¬ (A*c-T) ∣ T*T+A*(T-2) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (1824075*a) (Nat.pow_le_pow_left le 3)
    have mc' : c ∈ xs := (List.mem_cons.mp mc).resolve_left (by omega)
    simp only [testSecond,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mb with rfl | hm
    · apply third_sound hs _ mc' hi
      rw [adef,tdef]
      exact h.resolve_left (by omega)
    · exact ih hs ht hm mc'

private lemma first_sound {k z w : ℕ} (ok : first k z = true) (lo : z ≤ w) (hi : w < z+2^k)
    (ha : 1501 ≤ 6*w+1) (good : allowed (6*w+1) = true) : testSecond (6*w+1) candidates = true := by
  induction k generalizing z with
  | zero =>
    have : w = z := by simp at hi; omega
    subst w
    simpa only [first,good,Bool.not_true,Bool.false_or,decide_eq_false ha.not_gt] using ok
  | succ k ih =>
    rw [first,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    rcases lt_or_ge w (z+2^k) with h|h
    · exact ih ok.1 lo h
    · exact ih ok.2 h (by omega)

set_option maxHeartbeats 2500000 in
private lemma exception_test {a b c d t : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 1501 ≤ a) (hb : 2900 ≤ b) (ah : a < 1657) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 1824075*a*b*c*d < 10^21) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (eq : 3644732*(a+1)*(b+1)*(c+1)*(d+1) = 2*(1824075*a*b*c*d)+t)
    (cert : first 5 244 = true) : False := by
  let M := 3644732*(a+1)*(b+1)*(c+1)*(d+1)
  have mt : 3 ∣ 2*(1824075*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have mod3 {p : ℕ} (pp : p.Prime) (ph : 1501 ≤ p) (div : p+1 ∣ M) :
      p = 6*(p/6)+1 := by
    have odd := pp.eq_two_or_odd
    have nd : ¬3 ∣ p := by rw [Nat.dvd_prime pp]; omega
    have ne : ¬3 ∣ p+1 := by
      intro h
      have h' := h.trans div
      unfold M at h'
      omega
    have cases : p = 6*(p/6)+1 ∨ p = 6*(p/6)+3 ∨ p = 6*(p/6)+5 := by omega
    rcases cases with h|h|h <;> omega
  have ha' : a+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _) _
  have hb' : b+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _
  have hc' : c+1 ∣ M := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have hd' : d+1 ∣ M := Nat.dvd_mul_left _ _
  have ra := mod3 pa ha ha'
  have rb := mod3 pb (by omega) hb'
  have rc := mod3 pc (by omega) hc'
  have rd := mod3 pd (by omega) hd'
  have val : t = 2 := by
    have aux {x y p : ℕ} (h : x % 3 = y % 3) (res : p = 6*(p/6)+1) :
        x*(p+1) % 3 = y*2 % 3 := by
      rw [Nat.mul_mod x,Nat.mul_mod y,h,show (p+1)%3 = 2%3 by omega]
    have h := aux (aux (aux (aux (show 3644732 % 3 = 2 % 3 by decide) ra) rb) rc) rd
    rw [eq] at h
    omega
  subst t
  have good {p : ℕ} (pp : p.Prime) (ph : 1501 ≤ p) (div : p+1 ∣ M) : allowed p = true := by
    have hp : Nat.gcd p (Nat.factorial 109) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) 55
    have h₁ := (Nat.gcd_dvd_left (p+1) 55).trans div
    have h₂ : 55 ∣ 2*(1824075*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    unfold M at h₁
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) 55 ∣ 1 := Nat.dvd_gcd hd h₁
    simp [allowed,hp,Nat.eq_one_of_dvd_one h₃]
  have ch : c < 11500 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1824075 ha) hb) low) (low.trans cd.le)) bound
    norm_num at h
  have bh : 1824075*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  have ga := good pa ha ha'
  have mb := candidate (by omega : 1501 ≤ b) (by omega) rb (good pb (by omega) hb')
  have mc := candidate (by omega : 1501 ≤ c) ch rc (good pc (by omega) hc')
  have ok := first_sound (w := a/6) cert (by omega) (by norm_num; omega) (by omega) (by rwa [← ra])
  rw [← ra] at ok
  let T := 3644732*(a+1)*(b+1)
  let A := 3648150*a*b-T
  have hT : 2 < T := by
    unfold T
    nlinarith only [Nat.zero_le a,Nat.zero_le b,Nat.zero_le (a*b)]
  have hA : A+T = 3648150*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at eq
    by_contra! big
    nlinarith only [eq,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + 2 = T*(c+d+1) := by
    change T*(c+1)*(d+1) = _ at eq
    nlinarith only [eq,congrArg (fun x => x*c*d) hA]
  have hi : A*c < 2*T := by
    by_contra! hn
    nlinarith only [exc,Nat.mul_le_mul_right d hn,Nat.mul_le_mul_left T cd]
  have lt : T < A*c := by
    by_contra! hn
    nlinarith only [exc,hT,Nat.mul_le_mul_right d hn,Nat.zero_le (T*c)]
  have lt' := lt.trans_le (Nat.mul_le_mul_left A cd.le)
  apply second_sound (T := T) (A := A) sorted ok mb mc ab bc hb bh rfl rfl hi
  refine ⟨A*d-T,?_⟩
  have h₁ := congrArg (fun x => x * (A*d-T)) (Nat.sub_add_cancel lt.le)
  have h₂ := congrArg (fun x => x * (A*c)) (Nat.sub_add_cancel lt'.le)
  have h₃ := congrArg (fun x => x * T) (Nat.sub_add_cancel lt'.le)
  have h₄ := congrArg (fun x => x * A) (Nat.sub_add_cancel hT.le)
  nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x*A) exc]

private lemma ones {T M r s t u k l m o : ℕ} (hr : 157 ≤ r) (rs : r+2 ≤ s)
    (st : s+2 ≤ t) (tu : t+2 ≤ u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (h : (3*T/(M-T))^4 ≤ r*s*t*u) (big : 2*10^21 ≤ M*(3*T/(M-T))^4*157)
    (size : M*r^k*s^l*t^m*u^o < 2*10^21) : k = 1 ∧ l = 1 ∧ m = 1 ∧ o = 1 := by
  have block : M*(r*s*t*u)*157 ≤ M*r^k*s^l*t^m*u^o → False := by
    intro z
    exact size.not_ge (big.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans z))
  have g {a b : ℕ} (ha : 157 ≤ a) (hb : 2 ≤ b) : a*157 ≤ a^b :=
    (Nat.mul_le_mul_left a ha).trans ((show a*a = a^2 from (sq _).symm).le.trans (Nat.pow_le_pow_right (by omega) hb))
  have hr := Nat.le_self_pow hk.ne' r
  have hs := Nat.le_self_pow hl.ne' s
  have ht := Nat.le_self_pow hm.ne' t
  have hu := Nat.le_self_pow ho.ne' u
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! z
    apply block
    rw [show M*(r*s*t*u)*157 = M*(r*157)*s*t*u by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) (g (by omega) (by omega))) hs) ht) hu
  · by_contra! z
    apply block
    rw [show M*(r*s*t*u)*157 = M*r*(s*157)*t*u by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) hr) (g (by omega) (by omega))) ht) hu
  · by_contra! z
    apply block
    rw [show M*(r*s*t*u)*157 = M*r*s*(t*157)*u by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) hr) hs) (g (by omega) (by omega))) hu
  · by_contra! z
    apply block
    rw [show M*(r*s*t*u)*157 = M*r*s*t*(u*157) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl M) hr) hs) ht) (g (by omega) (by omega))

set_option maxHeartbeats 2000000 in
private lemma force {e i j k l m o r s t u x : ℕ} (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (qr : 67+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 2 ≤ i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (cut : ¬(e = 2 ∧ i = 2 ∧ 1657 ≤ r)) (size : 9*5^e*11^i*67^j*r^k*s^l*t^m*u^o < 10^21)
    (prim : ∀ d ∈ (9*5^e*11^i*67^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    (hx : x = 2 ∨ x = 7 ∨ x = 22)
    (eq : 13*weight 5 e*weight 11 i*weight 67 j*weight r k*weight s l*weight t m*weight u o =
      18*5^e*11^i*67^j*r^k*s^l*t^m*u^o+x) (cert : first 5 244 = true) : False := by
  have d := strict (p := 11) (q := 67) (by decide) (by decide) rp sp tp up (by decide) (by decide)
    qr rs st tu ho prim he hi hj hk hl hm
  simp only [first_weight r,first_weight s,first_weight t,pow_one] at d
  change 3644732*(r+1)*(s+1)*(t+1) < 3648150*r*s*t at d
  obtain ⟨_,lo,vol⟩ := volume rp.pos rs st tu (by simpa only [← mul_assoc] using d :
    3644732*((r+1)*(s+1)*(t+1)) < 3648150*(r*s*t))
  have hr : 1067 ≤ r := by exact le_trans (by decide : 1067 ≤ 3644732/(3648150-3644732)+1) lo
  obtain rfl : e = 2 := by
    by_contra! z
    have h := strict (p := 11) (q := 67) (by decide) (by decide) rp sp tp up (by decide) (by decide)
      qr rs st tu ho prim (by omega : 3 ≤ e) hi hj (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact (by decide : ¬13*weight 5 3*weight 11 2*weight 67 1 < 18*5^3*11^2*67^1)
      (by simpa only [weight_zero,pow_zero,mul_one] using h)
  have lim : 9*5^2*11^i*67^j < 1824075*11 := by
    by_contra! z
    have w : r*s*t*u ≤ r^k*s^l*t^m*u^o := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_self_pow hk.ne' _) (Nat.le_self_pow hl.ne' _)) (Nat.le_self_pow hm.ne' _)) (Nat.le_self_pow ho.ne' _)
    have g := Nat.mul_le_mul z (vol.trans w)
    simp only [← mul_assoc] at g
    exact (by decide : ¬1824075*11*(3*3644732/(3648150-3644732))^4 < 10^21) (g.trans_lt size)
  obtain rfl : i = 2 := by
    by_contra! h
    have g := Nat.mul_le_mul (Nat.mul_le_mul_left (9*5^2) (Nat.pow_le_pow_right (by decide : 0 < 11)
      (by omega : 3 ≤ i))) (Nat.le_self_pow hj.ne' 67)
    omega
  obtain rfl : j = 1 := by
    by_contra! h
    have b := Nat.mul_le_mul_left (9*5^2*11^2) (Nat.pow_le_pow_right (by decide : 0 < 67) (by omega : 2 ≤ j))
    omega
  have sz := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc] at sz
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ones (by omega : 157 ≤ r) rs st tu hk hl hm ho vol (by decide) sz
  simp only [pow_one,first_weight r,first_weight s,first_weight t,first_weight u] at eq size
  have rh : r < 1657 := by omega
  obtain ⟨ra,sa⟩ := window hr rs st tu rh d size
  exact exception_test rp sp tp up ra sa rh (by omega) (by omega) (by omega) size hx
    (by simp only [← mul_assoc]; exact eq) cert

private lemma finish {n x : ℕ} (hw : n.Weird) (dv : 495 ∣ n) (seed : Span 23 n)
    (eq : sigma 1 n = 2*n+x) (bound : sigma 1 n * 3 ≤ 8*n)
    (ok : ¬ (x = 2 ∨ x = 7 ∨ x = 22)) (pos : 0 < x) : False := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at bound
  apply contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  by_cases h : x < 23
  · exact (low dv h).2 (by tauto)
  exact seed x (by omega) (by omega)

private lemma weird_excess {n : ℕ} (hw : n.Weird) : ∃ x, 0 < x ∧ sigma 1 n = 2*n+x := by
  have h := hw.1
  unfold Nat.Abundant at h
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact ⟨(∑ j ∈ n.properDivisors, j)-n,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
private lemma close {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (pc : p = 11) (case5 : 2 ≤ e → q < 69)
    (cut : ¬(e = 2 ∧ i = 2 ∧ q = 67 ∧ 1657 ≤ r)) (cert : first 5 244 = true)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have hq : 19 ≤ q := by
    have d := strict pp qp rp sp tp up hp pq qr rs st tu ho prim he hi hj (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    rw [pc] at d
    simp only [weight_zero,pow_zero,mul_one,first_weight q,pow_one] at d
    change 936*(q+1) < 990*q at d
    by_contra! bad
    obtain rfl : q = 18 := by omega
    exact (by decide : ¬ Nat.Prime 18) qp
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig := sigma_calc (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  simp only [← mul_assoc,show 2*9 = 18 by decide] at eq'
  have ab : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by omega
  have qlim := qbound hp qr rs st tu he case5 ab
  obtain ⟨seed,d⟩ := cover pp qp rp sp tp up hp pq qr rs st tu he hi hj hk hl hm ho pc hq qlim ab size prim
  refine finish hw d seed eq ?_ ?_ hx
  · rw [sig]; exact upper hp hq (by omega) (by omega) (by omega) (by omega)
  intro bad
  have mp : 3 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
    iterate 7 apply dvd_mul_of_dvd_left
    decide
  have ng : ¬3 ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o := by omega
  have he2 : 2 ≤ e := by
    by_contra! z
    obtain rfl : e = 1 := by omega
    apply ng
    iterate 6 apply dvd_mul_of_dvd_left
    decide
  have hi2 : 2 ≤ i := by
    by_contra! z
    obtain rfl : i = 1 := by omega
    apply ng
    iterate 5 apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    rw [pc]; decide
  subst p
  have big := bigQ qp rp sp tp up pq qr rs st tu he2 hi2 hj ho prim
  have z : ∀ v : Fin 69, 63 ≤ v.val → v.val.Prime → v.val = 67 := by decide +kernel
  obtain rfl : q = 67 := z ⟨q,case5 he2⟩ big qp
  exact force rp sp tp up qr rs st tu he2 hi2 hj hk hl hm ho (by omega) size prim bad eq' cert

private lemma combine {k z : ℕ} (left : first k z = true) (right : first k (z+2^k) = true) :
    first (k+1) z = true := by
  rw [first,left,right]; rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private lemma all_rows : first 5 244 = true := by
  have block244 : first 2 244 = true := by decide +kernel
  have block248 : first 2 248 = true := by decide +kernel
  have block252 : first 2 252 = true := by decide +kernel
  have block256 : first 2 256 = true := by decide +kernel
  have block260 : first 2 260 = true := by decide +kernel
  have block264 : first 2 264 = true := by decide +kernel
  have block268 : first 2 268 = true := by decide +kernel
  have block272 : first 2 272 = true := by decide +kernel
  exact (combine (combine (combine block244 block248) (combine block252 block256)) (combine (combine block260 block264) (combine block268 block272)))

end Eleven13

open Eleven13 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1.H1 := by
  intro ⟨h69,h1291,h1297,h1303,h1321,h1657,h1659⟩ xs ys ⟨hxs,hys,len⟩ ord
  obtain ⟨⟨q,j⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨r,k⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,o⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr] at hys
  obtain ⟨lo,_,qp,oq,hj,qr,_,rp,or',hk,rs,_,sp,os,hl,st,_,tp,ot',hm,tu,_,up,ou,ho,_⟩ := hys
  dsimp only
  intro size hw prim
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨a3,rfl,_,ha⟩,⟨⟨b,e⟩,_,⟨b5,rfl,he,_⟩,⟨⟨p,i⟩,_,⟨pp,rfl,hi,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ea := ha trivial
  change 13 ≤ q at lo
  change 1 ≤ e at he
  change 1 ≤ i at hi
  by_cases case5 : 2 ≤ e ∧ 69 ≤ q
  · refine h69 [(3,2),(5,e),(11,i)] [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · exact .cons ⟨a3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨b5,rfl,case5.1,by simp⟩
        (.cons ⟨pp,rfl,hi,by simp⟩ .nil))
    simp only [List.foldr]
    exact ⟨case5.2,by omega,qp,oq,hj,qr,by omega,rp,or',hk,rs,by omega,sp,os,hl,
      st,by omega,tp,ot',hm,tu,by omega,up,ou,ho,trivial⟩
  have input {v : ℕ} (h : e = 2 ∧ 2 ≤ i ∧ q = 67 ∧ r = v) :
      List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,2,true),(11,2,false),(67,1,false),(v,1,false)] [(3,2),(5,e),(11,i),(q,j),(r,k)] ∧
      ([(s,l),(t,m),(u,o)].foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1+2))
        (fun _ : ℕ => True) (v+2)) ∧ ([(s,l),(t,m),(u,o)] : List (ℕ × ℕ)).length = 3 := by
    refine ⟨.cons ⟨a3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨b5,rfl,h.1.ge,fun _ => h.1.symm⟩
      (.cons ⟨pp,rfl,h.2.1,by simp⟩ (.cons ⟨qp,h.2.2.1.symm,hj,by simp⟩
      (.cons ⟨rp,h.2.2.2.symm,hk,by simp⟩ .nil)))),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,sp,os,hl,st,by omega,tp,ot',hm,tu,by omega,up,ou,ho,trivial⟩
  by_cases c1291 : e = 2 ∧ 2 ≤ i ∧ q = 67 ∧ r = 1291
  · exact h1291 [(3,2),(5,e),(11,i),(q,j),(r,k)] [(s,l),(t,m),(u,o)] (input c1291) ord size hw prim
  by_cases c1297 : e = 2 ∧ 2 ≤ i ∧ q = 67 ∧ r = 1297
  · exact h1297 [(3,2),(5,e),(11,i),(q,j),(r,k)] [(s,l),(t,m),(u,o)] (input c1297) ord size hw prim
  by_cases c1303 : e = 2 ∧ 2 ≤ i ∧ q = 67 ∧ r = 1303
  · exact h1303 [(3,2),(5,e),(11,i),(q,j),(r,k)] [(s,l),(t,m),(u,o)] (input c1303) ord size hw prim
  by_cases c1321 : e = 2 ∧ 2 ≤ i ∧ q = 67 ∧ r = 1321
  · exact h1321 [(3,2),(5,e),(11,i),(q,j),(r,k)] [(s,l),(t,m),(u,o)] (input c1321) ord size hw prim
  by_cases special : e = 2 ∧ i = 2 ∧ q = 67 ∧ 1657 ≤ r
  · have hr : 1657 = r ∨ 1659 ≤ r := by obtain ⟨v,hv⟩ := or'; omega
    rcases hr with hr|hr
    · refine h1657 [(3,2),(5,e),(11,i),(q,j),(r,k)] [(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
      · exact .cons ⟨a3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨b5,rfl,special.1.ge,fun _ => special.1.symm⟩
          (.cons ⟨pp,rfl,special.2.1.ge,fun _ => special.2.1.symm⟩ (.cons ⟨qp,special.2.2.1.symm,hj,by simp⟩
          (.cons ⟨rp,hr,hk,by simp⟩ .nil))))
      simp only [List.foldr]
      exact ⟨by omega,by omega,sp,os,hl,st,by omega,tp,ot',hm,tu,by omega,up,ou,ho,trivial⟩
    refine h1659 [(3,2),(5,e),(11,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · exact .cons ⟨a3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨b5,rfl,special.1.ge,fun _ => special.1.symm⟩
        (.cons ⟨pp,rfl,special.2.1.ge,fun _ => special.2.1.symm⟩ (.cons ⟨qp,special.2.2.1.symm,hj,by simp⟩ .nil)))
    simp only [List.foldr]
    exact ⟨hr,by omega,rp,or',hk,rs,by omega,sp,os,hl,st,by omega,tp,ot',hm,tu,by omega,up,ou,ho,trivial⟩
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw prim
  exact close (p := 11) pp qp rp sp tp up (by decide) (by omega) qr rs st tu he hi hj hk hl hm ho
    rfl (by omega) special all_rows size hw prim
