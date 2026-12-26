import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Credit: @para1lel
/-! The seven supplied closures remove the indicated prime slots. Lift the
interval of divisor sums of 2475 through arbitrary powers. For the only
missing excesses 2, 7, 22, use the deficiency through the penultimate
prime and AM–GM to bound the product of the last four primes. Only two
prefixes survive, both with first powers in the tail. Check the last
prime by the remainder of the divisor sum modulo the deficiency. -/

namespace Eleven69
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
    (hp : 11 ≤ p) (hq : 71 ≤ q) (hr : 73 ≤ r) (hs : 75 ≤ s) (ht : 77 ≤ t) (hu : 79 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤ 8*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 79) (i := o) (scale (a := 77) (i := m) (scale (a := 75) (i := l) (scale (a := 73) (i := k) (scale (a := 71) (i := j) (scale (a := 11) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (le_refl 5)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*88436275200 ≤ 1690699135125*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 88436275200) g (by decide)

private lemma fourth {r s t u k l m o F L d : ℕ} (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (preBound : L ≤ F)
    (size : F*r^k*s^l*t^m*u^o < 2*10^21) (test : 2*10^21 ≤ L*d*d*d*d) : r < d := by
  by_contra! bad
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul preBound
    (bad.trans (Nat.le_self_pow hk.ne' r))) ((by omega : d ≤ s).trans (Nat.le_self_pow hl.ne' s)))
    ((by omega : d ≤ t).trans (Nat.le_self_pow hm.ne' t))) ((by omega : d ≤ u).trans (Nat.le_self_pow ho.ne' u))
  exact test.not_gt (h.trans_lt size)

private lemma seed : Span 23 2475 := by
  let ds : List ℕ := [1,3,5,9,11,15,25,33]
  have cert : ∀ t : Fin 80, 23 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 2475 ∧ i ≤ 33 := by decide
  apply extend (ds := [45,55,75,99,165,225,275,495,825]) (b := 33) (u := 79) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma start {p i e : ℕ} (pc : p = 11) (hi : 0 < i) (he : 2 ≤ e) : Span 23 (9*5^e*p^i) := by
  subst p
  have digits : ∀ t, ∃ d ≤ 83, d%11 = t%11 ∧ Rep 225 d := by
    let ds : List ℕ := [1,3,5,9,15,25]
    have cert : ∀ i : Fin 11, ∃ v : Fin 29, v.val%11 = i.val ∧ reachable ds v.val = true := by
      decide +kernel
    intro t
    obtain ⟨v,he,hr⟩ := cert ⟨t%11,Nat.mod_lt _ (by decide)⟩
    have sound : ∀ i ∈ ds, i ∣ 225 := by decide
    obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
    exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩
  have ds : ∀ t, ∃ d ≤ 83, d%5 = t%5 ∧ Rep 9 d := by
    intro t
    obtain ⟨d,hd,he,r⟩ := five_digit t
    exact ⟨d,by omega,he,r⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
  have c := repeat_power seed (by decide) (by decide) (by decide) (by decide) ds a
  rw [show 9*5^(2+a)*11^(j+1) = 2475*5^a*11^j by rw [pow_add,pow_succ]; ring]
  have g := Nat.le_mul_of_pos_right 2475 (by positivity : 0 < 5^a)
  exact repeat_power c (by decide) (by decide) (dvd_mul_of_dvd_left (by decide) _) (by omega) digits j

private lemma low {n x : ℕ} (dv : 2475 ∣ n) (small : x < 23) :
    (Rep n x ∨ (0 < x ∧ Rep n (x-1))) ∧ (¬(x = 2 ∨ x = 7 ∨ x = 22) → Rep n x) := by
  let ds : List ℕ := [1,3,5,9,11,15]
  have sound : ∀ i ∈ ds, i ∣ 2475 := by decide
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

private lemma cover {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (hq : 71 ≤ q) (hr : 73 ≤ r) (hs : 75 ≤ s) (ht : 77 ≤ t) (hu : 79 ≤ u)
    (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (he : 2 ≤ e) (pc : p = 11) (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (qlim : q < 111) :
    Span 23 (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) ∧ 2475 ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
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
  have d0 : 225 ∣ 9*5^e := Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 he)
  have g1 := Nat.mul_le_mul g0 (hp.trans (Nat.le_self_pow hi.ne' p))
  have g2 := Nat.mul_le_mul g1 (hq.trans (Nat.le_self_pow hj.ne' q))
  have d1 : 2475 ∣ 9*5^e*p^i := Nat.mul_dvd_mul d0 (show 11 ∣ p^i by rw [pc]; exact dvd_pow_self 11 hi.ne')
  have d2 := dvd_mul_of_dvd_left d1 (q^j)
  have g3 := Nat.mul_le_mul g2 (hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have d3 := dvd_mul_of_dvd_left d2 (r^k)
  have g4 := Nat.mul_le_mul g3 (hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s))
  have d4 := dvd_mul_of_dvd_left d3 (s^l)
  have g5 := Nat.mul_le_mul g4 (ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t))
  have d5 := dvd_mul_of_dvd_left d4 (t^m)
  have wide : 5*(2*u+23) ≤ 4*(9*5^e*p^i*q^j*r^k*s^l*t^m) := by
    have ulim : u < 15000000000 := by
      by_contra! z
      have g := Nat.mul_le_mul g5 (z.trans (Nat.le_self_pow ho.ne' u))
      exact (show ¬2475*71*73*75*77*15000000000 < 10^21 by decide) (g.trans_lt size)
    omega
  have rlim : r < 12000 := fourth rs st tu hk hl hm ho (Nat.mul_le_mul_left 2 g2)
    (by simpa only [← mul_assoc] using Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)) (by decide)
  have us : s < 50000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g3
      (z.trans (Nat.le_self_pow (by omega : l ≠ 0) s)))
      ((by omega : 50000 ≤ t).trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 50000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬2475*71*73*50000*50000*50000 < 10^21 by decide) (g.trans_lt size)
  have ut : t < 1200000 := by
    by_contra! z
    have g := Nat.mul_le_mul (Nat.mul_le_mul g4 (z.trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
      ((by omega : 1200000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u))
    exact (show ¬2475*71*73*75*1200000*1200000 < 10^21 by decide) (g.trans_lt size)
  have lower {n y : ℕ} (d : 2475 ∣ n) (h : y < 23) : Rep n y ∨ (0 < y ∧ Rep n (y-1)) := (low d h).1
  have c2 := grow c1 (fun _ => lower d1) qp.pos fq (by omega) j
  have c3 := grow c2 (fun _ => lower d2) rp.pos fr (by omega) k
  have c4 := grow c3 (fun _ => lower d3) sp.pos fs (by omega) l
  have c5 := grow c4 (fun _ => lower d4) tp.pos ft (by omega) m
  exact ⟨grow c5 (fun _ => lower d5) up.pos fu wide o, dvd_mul_of_dvd_left d5 _⟩

private lemma bounds {e p q r s t u i j k l m o : ℕ}
    (hp : 11 ≤ p) (hq : 71 ≤ q) (hr : 73 ≤ r) (hs : 75 ≤ s) (ht : 77 ≤ t) (hu : 79 ≤ u)
    (he : 2 ≤ e) (hi : 2 ≤ i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) :
    e ≤ 14 ∧ i ≤ 8 ∧ j ≤ 7 := by
  have base := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have gp := (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) hi)
  have gq := hq.trans (Nat.le_self_pow (by omega : j ≠ 0) q)
  have gr := hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r)
  have gs := hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s)
  have gt := ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t)
  have gu := hu.trans (Nat.le_self_pow (by omega : o ≠ 0) u)
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 15 ≤ e))) (gp)) (gq)) (gr)) (gs)) (gt)) (gu)
    exact (show ¬9*5^15*11^2*71*73*75*77*79 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 11^9 ≤ p^i from (Nat.pow_le_pow_left hp 9).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gq)) (gr)) (gs)) (gt)) (gu)
    exact (show ¬225*11^9*71*73*75*77*79 < 10^21 by decide) (h.trans_lt size)
  · by_contra! bad
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (gp)) (show 71^8 ≤ q^j from (Nat.pow_le_pow_left hq 8).trans (Nat.pow_le_pow_right (by omega) (by omega)))) (gr)) (gs)) (gt)) (gu)
    exact (show ¬225*11^2*71^8*73*75*77*79 < 10^21 by decide) (h.trans_lt size)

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

private def admissible (e i q j : ℕ) : Bool :=
  let T := 13*weight 5 e*weight 11 i*weight q j
  let M := 18*5^e*11^i*q^j
  decide (T < M ∧ T%3 ≠ 0 ∧ T%5 ≠ 0 ∧ M*(3*T/(M-T))^4 < 2*10^21)

private def rows : List (ℕ × ℕ × ℕ × ℕ) :=
  [71,79,101,107,109].flatMap fun q =>
    (List.range' 2 13).flatMap fun e => (List.range' 2 7).flatMap fun i =>
      ((List.range' 1 7).filter fun j => admissible e i q j).map fun j => (e,i,q,j)

set_option maxHeartbeats 1000000 in
private lemma select {q e i j : ℕ} (hq : q ∈ ([71,79,101,107,109] : List ℕ))
    (he : 2 ≤ e) (hi : 2 ≤ i) (hj : 0 < j) (ue : e ≤ 14) (ui : i ≤ 8) (uj : j ≤ 7)
    (h : admissible e i q j = true) : e = 2 ∧ i = 2 ∧ (q = 101 ∨ q = 107) ∧ j = 2 := by
  have tab : rows = [(2,2,101,2),(2,2,107,2)] := by decide +kernel
  have mem : (e,i,q,j) ∈ rows := by
    simp only [rows,List.mem_flatMap,List.mem_map,List.mem_filter]
    exact ⟨q,hq,e,by simp; omega,i,by simp; omega,j,⟨by simp; omega,h⟩,rfl⟩
  rw [tab] at mem
  simp at mem
  tauto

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

private def primes (b : ℕ) : List ℕ :=
  (List.range' 157 (b-157)).filter fun p =>
    (p+1)%3 != 0 && (p+1)%5 != 0 && p.gcd (Nat.factorial 113) == 1

private lemma member {p b : ℕ} (pp : p.Prime) (lo : 157 ≤ p) (hi : p < b)
    (ok : ¬3 ∣ p+1 ∧ ¬5 ∣ p+1) : p ∈ primes b := by
  simp only [primes,List.mem_filter,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨by simp; omega,⟨fun h => ok.1 (Nat.dvd_of_mod_eq_zero h),fun h => ok.2 (Nat.dvd_of_mod_eq_zero h)⟩,
    (pp.coprime_factorial_of_lt (by omega : 113 < p)).gcd_eq_one⟩

private def smallR : List ℕ :=
  [157,163,181,193,211,223,241,271,277,283,307,313,331,337,367,373,397,421,433,457,
    463,487,523,541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,
    811,823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,1093,1117,1123,1153,1171,
    1201,1213,1231,1237,1291,1297,1303,1321,1327,1381]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
private lemma smallR_def : primes 1400 = smallR := by decide +kernel

private def smallS : List ℕ :=
  [157,163,181,193,211,223,241,271,277,283,307,313,331,337,367,373,397,421,433,457,
    463,487,523,541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,
    811,823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,1093,1117,1123,1153,1171,
    1201,1213,1231,1237,1291,1297,1303,1321,1327,1381,1423,1447,1453,1471,1483,1531,1543,1567,1597,1621,
    1627,1657,1663,1693,1723,1741,1747,1753,1777,1783,1801,1831,1861,1867,1873,1933,1951,1987,1993,2011,
    2017,2053,2083,2113,2131,2137,2143,2161,2203,2221,2251,2281,2287,2293,2311,2341,2347,2371,2377,2383,
    2437,2467,2473,2503,2521,2551,2557,2593,2617,2647,2671,2677,2683,2707,2713,2731,2767,2791,2797,2803,
    2833,2851,2857,2887,2917,2953,2971]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
private lemma smallS_def : primes 3000 = smallS := by decide +kernel

private def smallT : List ℕ :=
  [157,163,181,193,211,223,241,271,277,283,307,313,331,337,367,373,397,421,433,457,
    463,487,523,541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,
    811,823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,1093,1117,1123,1153,1171,
    1201,1213,1231,1237,1291,1297,1303,1321,1327,1381,1423,1447,1453,1471,1483,1531,1543,1567,1597,1621,
    1627,1657,1663,1693,1723,1741,1747,1753,1777,1783,1801,1831,1861,1867,1873,1933,1951,1987,1993,2011,
    2017,2053,2083,2113,2131,2137,2143,2161,2203,2221,2251,2281,2287,2293,2311,2341,2347,2371,2377,2383,
    2437,2467,2473,2503,2521,2551,2557,2593,2617,2647,2671,2677,2683,2707,2713,2731,2767,2791,2797,2803,
    2833,2851,2857,2887,2917,2953,2971,3001,3037,3061,3067,3121,3163,3181,3187,3217,3253,3271,3301,3307,
    3313,3331,3343,3361,3373,3391,3433,3457,3463,3511,3517,3541,3547,3571,3583,3607,3613,3631,3637,3643,
    3673,3691,3697,3727,3733,3793,3823,3847,3853,3877,3907,3931,3943,3967,4003,4021,4027,4051,4057,4093,
    4111,4153,4177,4201,4231,4243,4261,4273,4297,4327,4357,4363,4423,4441,4447,4483,4507,4513,4561,4567,
    4591,4597,4603,4621,4651,4657,4663,4723,4783,4801,4813,4831,4861,4903,4933,4951,4957,4987,4993,5011,
    5023,5077,5101,5107,5113,5167,5197,5227,5233,5281,5323,5347,5407,5413,5431,5437,5443,5503,5521,5527,
    5557,5563,5581,5623,5641,5647,5653,5683,5701,5737,5743,5791,5821,5827,5851,5857,5881,5923,5953,6007,
    6037,6043,6067,6073,6091,6121,6133,6151,6163,6211,6217,6247,6271,6277,6301,6337,6343,6361,6367,6373,
    6397,6421,6427,6451,6481,6547,6553,6571,6577,6607,6637,6661,6673,6691,6703,6733,6763,6781,6793,6823,
    6841,6871,6883,6907,6961,6967,6991,6997,7027,7057,7177,7207,7213,7237,7243,7297,7321,7333,7351,7393,
    7411,7417,7477,7507,7537,7561,7573,7591,7603,7621,7681,7687,7717,7723,7741,7753,7867,7873,7927,7933,
    7951,7963,7993,8011,8017,8053,8101,8161,8167,8191,8221,8233,8263,8287,8293,8311,8317,8353,8377,8431,
    8443,8461,8467,8521,8527,8563,8581,8623,8641,8647,8677,8707,8713,8731,8737,8761,8803,8821,8863,8887,
    8893,8923,8941,8971,9001,9007,9013,9043,9067,9091,9103,9127,9133,9151,9157,9181,9187,9241,9277,9283,
    9337,9343,9391,9397,9403,9421,9433,9463,9511,9547,9601,9613,9631,9643,9661,9697,9721,9733,9781,9787,
    9811,9817,9871,9883,9901,9907,9931,9967,9973,10093,10111,10141,10177,10243,10267,10273,10303,10321,10333,10357,
    10453,10477,10501,10513,10531,10567,10597,10627,10651,10657,10663,10687,10711,10723,10753,10771,10831,10837,10861,10867,
    10891,10903,10957,10987,10993,11047,11071,11083,11113,11131,11161,11173,11197,11251,11257,11287,11311,11317,11353,11383,
    11437,11443,11467,11491,11497,11503,11527,11551,11587,11593,11617,11677,11701,11731,11743,11821,11827,11833,11863,11887,
    11923,11941,11953,11971,12007,12037,12043,12073,12097,12157,12163,12211,12241,12253,12277,12301,12343,12373,12391,12421,
    12433,12451,12457,12487]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
private lemma smallT_def : primes 12500 = smallT := by decide +kernel

private def finalRow (T M t : ℕ) : Bool :=
  let a := T*(t+1)
  let b := M*t
  decide (b ≤ a) ||
    let d := b-a
    let v := a%d
    v != 2%d && v != 7%d && v != 22%d

private def nextRow (T M r s : ℕ) : Bool :=
  if r+2 ≤ s ∧ M*(s-1)^3 < T*s^3 ∧ T*(s+1) < M*s ∧ M*s^3 < 2*10^21 then
    smallT.all (finalRow (T*(s+1)) (M*s))
  else true

private def startRow (T M hi r : ℕ) : Bool :=
  if r < hi ∧ T*(r+1) < M*r then smallS.all (nextRow (T*(r+1)) (M*r) r) else true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
private lemma checked : smallR.all (startRow 552230497 555444450 259) = true ∧
    smallR.all (startRow 619443643 623398050 1400) = true := by
  have a0 : [157,163,181].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b0 : [157,163,181].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a1 : [193].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b1 : [193].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a2 : [211].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b2 : [211].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a3 : [223].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b3 : [223].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a4 : [241].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b4 : [241].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a5 : [271,277].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b5 : [271,277].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a6 : [283,307].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b6 : [283,307].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a7 : [313,331].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b7 : [313,331].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a8 : [337,367,373].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b8 : [337,367,373].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a9 : [397,421,433,457].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b9 : [397,421,433,457].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  have a10 : [463,487,523,541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,811,823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,1093,1117,1123,1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,1327,1381].all (startRow 552230497 555444450 259) = true := by decide +kernel
  have b10 : [463,487,523,541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,811,823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,1093,1117,1123,1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,1327,1381].all (startRow 619443643 623398050 1400) = true := by decide +kernel
  change ([157,163,181] ++ [193] ++ [211] ++ [223] ++ [241] ++ [271,277] ++ [283,307] ++ [313,331] ++ [337,367,373] ++ [397,421,433,457] ++ [463,487,523,541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,811,823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,1093,1117,1123,1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,1327,1381]).all _ = true ∧
    ([157,163,181] ++ [193] ++ [211] ++ [223] ++ [241] ++ [271,277] ++ [283,307] ++ [313,331] ++ [337,367,373] ++ [397,421,433,457] ++ [463,487,523,541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,757,787,811,823,853,877,883,907,937,967,991,997,1021,1033,1051,1063,1087,1093,1117,1123,1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,1327,1381]).all _ = true
  simp only [List.all_append,a0,b0,a1,b1,a2,b2,a3,b3,a4,b4,a5,b5,a6,b6,a7,b7,a8,b8,a9,b9,a10,b10, Bool.and_self, and_self]

private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))

private lemma through {T M s t u : ℕ} (hs : 2 ≤ s) (pt : 0 < t) (pu : 0 < u)
    (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (ab : M*s*t*u < T*(s+1)*(t+1)*(u+1)) : M*(s-1)^3 < T*s^3 := by
  have rat {p : ℕ} (pp : 0 < p) (ge : s ≤ p) : (p+1)*(s-1) ≤ s*p := by
    simpa only [weight,zero_add,pow_one,add_comm 1] using single_ratio (i := 1) pp ge
  have h := Nat.mul_le_mul (Nat.mul_le_mul (rat (by omega : 0 < s) (le_refl _)) (rat pt (by omega))) (rat pu (by omega))
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s*t*u))
  calc
    _ = M*s*t*u*(s-1)^3 := by ring
    _ < T*(s+1)*(t+1)*(u+1)*(s-1)^3 := Nat.mul_lt_mul_of_pos_right ab (pow_pos (by omega : 0 < s-1) 3)
    _ ≤ _ := by simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_comm,mul_left_comm,mul_assoc]
      using Nat.mul_le_mul_left T h

set_option maxHeartbeats 1800000 in
private lemma table {T M hi r s t u x : ℕ} (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hr : 157 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) (rh : r < hi) (hm : 555444450 ≤ M)
    (good : ∀ d, d ∣ T*(r+1)*(s+1)*(t+1)*(u+1) → ¬3 ∣ d ∧ ¬5 ∣ d)
    (size : M*r*s*t*u < 2*10^21) (hx : x = 2 ∨ x = 7 ∨ x = 22)
    (eq : T*(r+1)*(s+1)*(t+1)*(u+1) = M*r*s*t*u+x)
    (d : T*(r+1)*(s+1)*(t+1) < M*r*s*t) (chk : smallR.all (startRow T M hi) = true) : False := by
  have hr' : r < 1400 := by
    by_contra! b
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm b)
      (by omega : 1400 ≤ s)) (by omega : 1400 ≤ t)) (by omega : 1400 ≤ u)
    omega
  have hs' : s < 3000 := by
    by_contra! b
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm hr) b)
      (by omega : 3000 ≤ t)) (by omega : 3000 ≤ u)
    omega
  have ht' : t < 12500 := by
    by_contra! b
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm hr)
      (by omega : 159 ≤ s)) b) (by omega : 12500 ≤ u)
    omega
  have near := drop d
  have early := drop near
  rw [← smallR_def,List.all_eq_true] at chk
  have a := chk r (member rp hr hr' (good _ (by
    iterate 3 apply dvd_mul_of_dvd_left
    exact dvd_mul_left _ _)))
  simp only [startRow,if_pos (And.intro rh early),← smallS_def,List.all_eq_true] at a
  have b := a s (member sp (by omega) hs' (good _ (by
    iterate 2 apply dvd_mul_of_dvd_left
    exact dvd_mul_left _ _)))
  have lower : M*r*s^3 < 2*10^21 := by
    rw [show s^3 = s*s*s by ring,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)).trans_lt size
  have ab := through (T := T*(r+1)) (M := M*r) (by omega : 2 ≤ s) tp.pos up.pos st tu (by omega)
  simp only [nextRow,if_pos (And.intro rs (And.intro ab (And.intro near lower))),← smallT_def,List.all_eq_true] at b
  have z := b t (member tp (by omega) ht' (good _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)))
  let V := T*(r+1)*(s+1)*(t+1)
  let N := M*r*s*t
  have rem : V%(N-V) = x%(N-V) := by
    change V*(u+1) = N*u+x at eq
    rw [mul_add,mul_one] at eq
    have hp : V*u ≤ N*u := Nat.mul_le_mul_right u d.le
    have e : V = (N-V)*u+x := by rw [Nat.sub_mul]; omega
    conv_lhs => lhs; rw [e]
    rw [Nat.mul_add_mod_self_left]
  simp only [finalRow,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at z
  obtain ⟨⟨a,b⟩,c⟩ := z.resolve_left d.not_ge
  rcases hx with rfl|rfl|rfl
  · exact a rem
  · exact b rem
  exact c rem

private lemma first_weight (d : ℕ) : weight d 1 = d+1 := by
  change 1+d^1 = d+1
  rw [pow_one,add_comm]

private lemma strict {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) :
    13*weight 5 e*weight p i*weight q j*(r+1)*(s+1)*(t+1) < 18*5^e*p^i*q^j*r*s*t := by
  have F : 0 < 9*5^e*p^i*q^j*r*s*t := by
    have rp' := rp.pos
    have sp' := sp.pos
    have tp' := tp.pos
    have qp' := qp.pos
    positivity
  have dv : 9*5^e*p^i*q^j*r*s*t ∣ 9*5^e*p^i*q^j*r^k*s^l*t^m :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
      (dvd_pow_self r hk.ne')) (dvd_pow_self s hl.ne')) (dvd_pow_self t hm.ne')
  have lt : 9*5^e*p^i*q^j*r*s*t < 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
    have g := Nat.mul_lt_mul_of_pos_left (up.one_lt.trans_le (Nat.le_self_pow ho.ne' u)) F
    rw [mul_one] at g
    exact g.trans_le (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by have := rp.pos; have := sp.pos; have := tp.pos; have := qp.pos; positivity) dv))
  have a := prim _ (Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt⟩)
  have b := sigma_calc (e := e) (i := i) (j := j) (k := 1) (l := 1) (m := 1) (o := 0)
    pp qp rp sp tp up hp pq qr rs st tu
  rw [pow_zero,mul_one,show weight u 0 = 1 from rfl,mul_one,first_weight,first_weight,first_weight,
    pow_one,pow_one,pow_one,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at b
  unfold Nat.Deficient at a
  rw [← b]
  have c := Nat.add_lt_add_right a (9*5^e*p^i*q^j*r*s*t)
  simpa only [← two_mul,← mul_assoc,show 2*9 = 18 by decide] using c

set_option maxHeartbeats 2500000 in
private lemma exceptions {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 11 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (pclass : p = 11) (qclass : q ∈ ([71,79,101,107,109] : List ℕ))
    (cut : ¬ (e = 2 ∧ 2 ≤ i ∧ q = 101 ∧ 259 ≤ r))
    (ue : e ≤ 14) (ui : i ≤ 8) (uj : j ≤ 7) {x : ℕ} (hx : x = 2 ∨ x = 7 ∨ x = 22)
    (size : 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 2*10^21) (eq : 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o = 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o+x)
    (d : 13*weight 5 e*weight p i*weight q j*(r+1)*(s+1)*(t+1) < 18*5^e*p^i*q^j*r*s*t) : False := by
  have m3 : 3 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
    iterate 7 apply dvd_mul_of_dvd_left
    decide
  have m5 : 5 ∣ 18*5^e*p^i*q^j*r^k*s^l*t^m*u^o := by
    iterate 6 apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega)) _
  have good : ∀ v, v ∣ 13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o → ¬3 ∣ v ∧ ¬5 ∣ v := by
    intro v hv
    constructor
    · intro h; have := h.trans hv; omega
    intro h; have := h.trans hv; omega
  have hi2 : 2 ≤ i := by
    by_contra! z
    obtain rfl : i = 1 := by omega
    have a := (good (weight p 1) (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_left _ _)).1
    rw [pclass] at a
    exact a (by decide)
  obtain ⟨lt,lo,vol⟩ := volume rp.pos rs st tu (by simpa only [← mul_assoc] using d :
    13*weight 5 e*weight p i*weight q j*((r+1)*(s+1)*(t+1)) < 18*5^e*p^i*q^j*(r*s*t))
  have w : r*s*t*u ≤ r^k*s^l*t^m*u^o := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.le_self_pow hk.ne' _) (Nat.le_self_pow hl.ne' _)) (Nat.le_self_pow hm.ne' _)) (Nat.le_self_pow ho.ne' _)
  have clean := good (13*weight 5 e*weight p i*weight q j) (by
    iterate 4 apply dvd_mul_of_dvd_left
    exact dvd_refl _)
  subst p
  have ok : admissible e i q j = true := by
    simp only [admissible,decide_eq_true_eq]
    exact ⟨lt,fun h => clean.1 (Nat.dvd_of_mod_eq_zero h),fun h => clean.2 (Nat.dvd_of_mod_eq_zero h),
      (Nat.mul_le_mul_left _ (vol.trans w)).trans_lt (by simpa only [← mul_assoc] using size)⟩
  obtain ⟨rfl,rfl,cases,rfl⟩ := select qclass he hi2 hj ue ui uj ok
  have cap : 157 ≤ r := by
    rcases cases with rfl|rfl
    · exact le_trans (by decide : 157 ≤ 13*weight 5 2*weight 11 2*weight 101 2/(18*5^2*11^2*101^2-13*weight 5 2*weight 11 2*weight 101 2)+1) lo
    · exact le_trans (by decide : 157 ≤ 13*weight 5 2*weight 11 2*weight 107 2/(18*5^2*11^2*107^2-13*weight 5 2*weight 11 2*weight 107 2)+1) lo
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ones cap rs st tu hk hl hm ho vol (by rcases cases with rfl|rfl <;> decide) size
  simp only [first_weight,pow_one] at eq good size
  rcases cases with rfl|rfl
  · have bound : r < 259 := by omega
    exact table (T := 552230497) rp sp tp up cap rs st tu bound (by decide : 555444450 ≤ 555444450) good size hx eq d checked.1
  · have bound : r < 1400 := by
      by_contra! z
      have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 623398050) z)
        (by omega : 1400 ≤ s)) (by omega : 1400 ≤ t)) (by omega : 1400 ≤ u)
      change 623398050*r*s*t*u < 2*10^21 at size
      omega
    exact table (T := 619443643) rp sp tp up cap rs st tu bound (by decide : 555444450 ≤ 623398050) good size hx eq d checked.2

private lemma finish {n x : ℕ} (hw : n.Weird) (dv : 2475 ∣ n) (seed : Span 23 n)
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
    (he : 2 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o) (pclass : p = 11) (qclass : q ∈ ([71,79,101,107,109] : List ℕ))
    (cut : ¬ (e = 2 ∧ 2 ≤ i ∧ q = 101 ∧ 259 ≤ r))
    (size : 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (9*5^e*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have hq : 71 ≤ q := by simp only [List.mem_cons,List.not_mem_nil,or_false] at qclass; omega
  have qlim : q < 111 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at qclass; omega
  have hr : 73 ≤ r := by omega
  have hs : 75 ≤ s := by omega
  have ht : 77 ≤ t := by omega
  have hu : 79 ≤ u := by omega
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig := sigma_calc (e := e) (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) pp qp rp sp tp up hp pq qr rs st tu
  have eq' := sig.symm.trans eq
  have sz := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc,show 2*9 = 18 by decide] at eq' sz
  obtain ⟨seed,d⟩ := cover pp qp rp sp tp up hp hq hr hs ht hu qr rs st tu hi hj hk hl hm ho he pclass size qlim
  refine finish hw d seed eq ?_ ?_ hx
  · rw [sig]; exact upper hp hq hr hs ht hu
  intro bad
  have hi2 : 2 ≤ i := by
    by_contra! z
    obtain rfl : i = 1 := by omega
    have h : 3 ∣ 18*5^e*p^1*q^j*r^k*s^l*t^m*u^o := by
      iterate 7 apply dvd_mul_of_dvd_left
      decide
    have a : 3 ∣ 13*weight 5 e*weight p 1*weight q j*weight r k*weight s l*weight t m*weight u o := by
      iterate 5 apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      rw [pclass]; decide
    omega
  obtain ⟨ue,ui,uj⟩ := bounds hp hq hr hs ht hu he hi2 hj hk hl hm ho size
  exact exceptions pp qp rp sp tp up hp pq qr rs st tu he hi hj hk hl hm ho pclass qclass cut ue ui uj bad sz eq'
    (strict pp qp rp sp tp up hp pq qr rs st tu hk hl hm ho prim)

end Eleven69

open Eleven69 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro ⟨h73,h83,h89,h97,h103,h111,h101⟩ xs ys ⟨hxs,hys,len⟩ ord
  obtain ⟨⟨q,j⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨r,k⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,o⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr] at hys
  obtain ⟨lo,_,qp,oq,hj,qr,_,rp,or',hk,rs,_,sp,os,hl,st,_,tp,ot',hm,tu,_,up,ou,ho,_⟩ := hys
  dsimp only
  intro size hw prim
  by_cases hq : 111 ≤ q
  · refine h111 xs [(q,j),(r,k),(s,l),(t,m),(u,o)] ⟨hxs,?_,rfl⟩ ord size hw prim
    simp only [List.foldr]
    exact ⟨hq,by omega,qp,oq,hj,qr,by omega,rp,or',hk,rs,by omega,sp,os,hl,
      st,by omega,tp,ot',hm,tu,by omega,up,ou,ho,trivial⟩
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨a3,rfl,_,ha⟩,⟨⟨b,e⟩,_,⟨b5,rfl,he,_⟩,⟨⟨p,i⟩,_,⟨pp,rfl,hi,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ea := ha trivial
  change 69 ≤ q at lo
  change 2 ≤ e at he
  change 1 ≤ i at hi
  have input (v : ℕ) (h : v = q) :
      List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,2,true),(5,2,false),(11,1,false),(v,1,false)] [(3,2),(5,e),(11,i),(q,j)] ∧
      ([(r,k),(s,l),(t,m),(u,o)].foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1+2))
        (fun _ : ℕ => True) (v+2)) ∧ ([(r,k),(s,l),(t,m),(u,o)] : List (ℕ × ℕ)).length = 4 := by
    refine ⟨.cons ⟨a3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨b5,rfl,he,by simp⟩
      (.cons ⟨pp,rfl,hi,by simp⟩ (.cons ⟨qp,h,hj,by simp⟩ .nil))),?_,rfl⟩
    simp only [List.foldr]
    exact ⟨by omega,by omega,rp,or',hk,rs,by omega,sp,os,hl,
      st,by omega,tp,ot',hm,tu,by omega,up,ou,ho,trivial⟩
  by_cases c73 : 73 = q
  · exact h73 [(3,2),(5,e),(11,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] (input 73 c73) ord size hw prim
  by_cases c83 : 83 = q
  · exact h83 [(3,2),(5,e),(11,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] (input 83 c83) ord size hw prim
  by_cases c89 : 89 = q
  · exact h89 [(3,2),(5,e),(11,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] (input 89 c89) ord size hw prim
  by_cases c97 : 97 = q
  · exact h97 [(3,2),(5,e),(11,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] (input 97 c97) ord size hw prim
  by_cases c103 : 103 = q
  · exact h103 [(3,2),(5,e),(11,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] (input 103 c103) ord size hw prim
  by_cases special : e = 2 ∧ 2 ≤ i ∧ q = 101 ∧ 259 ≤ r
  · refine h101 [(3,2),(5,e),(11,i),(q,j)] [(r,k),(s,l),(t,m),(u,o)] ⟨?_,?_,rfl⟩ ord size hw prim
    · exact .cons ⟨a3,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨b5,rfl,he,fun _ => special.1.symm⟩
        (.cons ⟨pp,rfl,special.2.1,by simp⟩ (.cons ⟨qp,special.2.2.1.symm,hj,by simp⟩ .nil)))
    simp only [List.foldr]
    exact ⟨special.2.2.2,by omega,rp,or',hk,rs,by omega,sp,os,hl,
      st,by omega,tp,ot',hm,tu,by omega,up,ou,ho,trivial⟩
  have hc : q ∈ ([71,79,101,107,109] : List ℕ) := by
    have test : ∀ z : Fin 111, 69 ≤ z.val → z.val.Prime →
        z.val ∈ ([71,73,79,83,89,97,101,103,107,109] : List ℕ) := by decide +kernel
    have choice := test ⟨q,by omega⟩ lo qp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choice ⊢
    omega
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw prim
  exact close (p := 11) pp qp rp sp tp up (by decide) (by omega) qr rs st tu he hi hj hk hl hm ho
    rfl hc special size hw prim
