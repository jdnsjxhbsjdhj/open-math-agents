import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1
-- Credit: @para1lel

/-! The divisors of 45·17·23 cover all sums from 12 up to four fifths
of that product. Extend this interval through the higher powers and the
four additional primes. Deficiency of proper prefixes supplies the width
for the last carry. An uncovered positive excess forces 5², 17² and 23².
A product estimate on the next three primes leaves no repeated prime
among the last four, so parity and reduction modulo three finish. -/
namespace Odd77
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

private lemma seed : Span 12 17595 := by
  let ds : List ℕ := [1,3,5,9,15,17,23,45]
  have cert : ∀ t : Fin 90, 12 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 17595 ∧ i ≤ 45 := by decide
  apply extend (ds := [51,69,85,115,153,207,255,345,391,765,1035,1173,1955,3519,5865]) (b := 45) (u := 89) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma digits17 {p : ℕ} (hp : p = 17) (t : ℕ) :
    ∃ d ≤ 83, d%p = t%p ∧ Rep 1035 d := by
  let ds : List ℕ := [1,3,5,9,15,23,45]
  have cert : ∀ i : Fin 17, i.val < p →
      reachable ds i.val = true ∨ (i.val+p ≤ 83 ∧ reachable ds (i.val+p) = true) := by
    subst p; decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 1035 := by decide
  have rep {u : ℕ} (h : reachable ds u = true) : Rep 1035 u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) h
    exact ⟨s,fun i hi => sound i (hs i hi),he⟩
  have lt := Nat.mod_lt t (by omega : 0 < p)
  rcases cert ⟨t%p,by omega⟩ lt with h|⟨h,k⟩
  · exact ⟨_,by omega,Nat.mod_eq_of_lt lt,rep h⟩
  · exact ⟨_,h,by change (t%p+p)%p = t%p; simp,rep k⟩

private lemma digits23 {p : ℕ} (hp : p = 23) (t : ℕ) :
    ∃ d ≤ 83, d%p = t%p ∧ Rep 765 d := by
  let ds : List ℕ := [1,3,5,9,15,17,45]
  have cert : ∀ i : Fin 23, i.val < p →
      reachable ds i.val = true ∨ (i.val+p ≤ 83 ∧ reachable ds (i.val+p) = true) := by
    subst p; decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 765 := by decide
  have rep {u : ℕ} (h : reachable ds u = true) : Rep 765 u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) h
    exact ⟨s,fun i hi => sound i (hs i hi),he⟩
  have lt := Nat.mod_lt t (by omega : 0 < p)
  rcases cert ⟨t%p,by omega⟩ lt with h|⟨h,k⟩
  · exact ⟨_,by omega,Nat.mod_eq_of_lt lt,rep h⟩
  · exact ⟨_,h,by change (t%p+p)%p = t%p; simp,rep k⟩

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

private lemma first (a i j : ℕ) : Span 12 (9*5^(a+1)*17^(i+1)*23^(j+1)) := by
  have h := repeat_power seed (by decide : 0 < 17) (by decide : ¬17 ∣ 1035) (by decide)
    (by decide) (digits17 rfl) i
  have g : 17595 ≤ 17595*17^i := Nat.le_mul_of_pos_right _ (by positivity)
  have h' := repeat_power h (by decide : 0 < 23) (by decide : ¬23 ∣ 765)
    (dvd_mul_of_dvd_left (by decide) _) (by omega) (digits23 rfl) j
  have gt := g.trans (Nat.le_mul_of_pos_right (17595*17^i) (show 0 < 23^j by positivity))
  have digits : ∀ t, ∃ d ≤ 83, d%5 = t%5 ∧ Rep 9 d := by
    intro t
    obtain ⟨d,hd,he,r⟩ := five_digit t
    exact ⟨d,by omega,he,r⟩
  have d : 9 ∣ 17595*17^i*23^j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  rw [show 9*5^(a+1)*17^(i+1)*23^(j+1) = 17595*17^i*23^j*5^a by rw [pow_succ,pow_succ,pow_succ]; ring]
  exact repeat_power h' (by decide) (by decide) d (by omega) digits a

private lemma adjacent {n y : ℕ} (dv : 45 ∣ n) (h : y < 12) :
    Rep n y ∨ (0 < y ∧ Rep n (y-1)) := by
  let ds : List ℕ := [1,3,5,9,15]
  have cert : ∀ t : Fin 12, reachable ds t.val = true ∨
      (0 < t.val ∧ reachable ds (t.val-1) = true) := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 45 := by decide
  have rep {u : ℕ} (h : reachable ds u = true) : Rep n u := by
    obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) h
    exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩
  rcases cert ⟨y,by omega⟩ with k|⟨g,k⟩
  · exact .inl (rep k)
  · exact .inr ⟨g,rep k⟩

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

private lemma positive (p i : ℕ) : 0 < weight p i := by
  induction i with
  | zero => simp [weight]
  | succ i ih => rw [weight]; omega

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

private lemma parity {p : ℕ} (pp : p.Prime) (lo : 17 ≤ p) : 2 ∣ weight p 1 := by
  have h := pp.eq_two_or_odd.resolve_left (by omega)
  simp [weight]
  omega

private lemma avoids (e : ℕ) {p : ℕ} (pp : p.Prime) (hp : 17 ≤ p) : ¬p ∣ 9*5^e := by
  rw [pp.dvd_mul]
  exact not_or_intro (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    (fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (pp.dvd_of_dvd_pow h))

private lemma sigma_calc {e p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 17 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u) :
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

private lemma upper {e p q r s t u i j k l m o : ℕ}
    (hp : 17 ≤ p) (hq : 23 ≤ q) (hr : 29 ≤ r) (hs : 31 ≤ s) (ht : 37 ≤ t) (hu : 41 ≤ u) :
    (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*3 ≤ 8*(9*5^e*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 41) (i := o) (scale (a := 37) (i := m) (scale (a := 31) (i := l) (scale (a := 29) (i := k) (scale (a := 23) (i := j) (scale (a := 17) (i := i) (scale (a := 5) (i := e) (show 13*1 ≤ 13*1 by decide) (by decide : 0 < 5) (le_refl 5)) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (13*weight 5 e*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1703116800 ≤ 34660544945*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 9*5^e*p^i*q^j*r^k*s^l*t^m*u^o = 9*(5^e*p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 1703116800) g (by decide)

private lemma width {T B u o : ℕ} (hu : 1 < u) (b : 1000 ≤ B)
    (gap : 6 ∣ T) (dv : 45 ∣ B) (defic : T < 2*B)
    (ab : 2*(B*u^o) < T*weight u o) : 5*(2*u+12) ≤ 4*B := by
  have dm : 6 ∣ 2*B := Nat.mul_dvd_mul (dvd_refl 2) (dvd_trans (by decide : 3 ∣ 45) dv)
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

private lemma proper {a b c : ℕ} (prim : ∀ d ∈ (a*c).properDivisors, d.Deficient)
    (pos : 0 < a) (large : 1 < c) (dv : b ∣ a) : sigma 1 b < 2*b := by
  have le := Nat.le_of_dvd pos dv
  have lt : a < a*c := by simpa using Nat.mul_lt_mul_of_pos_left large pos
  have dq := Nat.dvd_mul_right a c
  have d := prim b (Nat.mem_properDivisors.mpr ⟨dv.trans dq,le.trans_lt lt⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at d
  omega

private lemma baseDiv {a e i j : ℕ} (he : a ≤ e) (hi : a ≤ i) (hj : a ≤ j) :
    9*5^a*17^a*23^a ∣ 9*5^e*17^i*23^j :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9)
    (pow_dvd_pow 5 he)) (pow_dvd_pow 17 hi)) (pow_dvd_pow 23 hj)

private lemma large_second {e r s t u i j k l m o : ℕ}
    (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hr : 29 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (ho : 1 ≤ o)
    (size : 9*5^e*17^i*23^j*r^k*s^l*t^m*u^o < 10^21) (prim : ∀ d ∈ (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : 39 ≤ s := by
  have dv : 17595*r*s ∣ 9*5^e*17^i*23^j*r^k*s^l*t^m := by
    apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (baseDiv he hi hj) (dvd_pow_self r (by omega)))
      (dvd_pow_self s (by omega))
  have h := proper prim (by have := rp.pos; have := sp.pos; have := tp.pos; positivity)
    (by have g := Nat.le_self_pow (by omega : o ≠ 0) u; omega) dv
  have sig : sigma 1 (17595*r*s) = 33696*(r+1)*(s+1) := by
    have a := sigma_calc (p := 17) (q := 23) (e := 1) (i := 1) (j := 1) (k := 1) (l := 1) (m := 0) (o := 0)
      (by decide) (by decide) rp sp tp up le_rfl (by decide) (by omega) rs st tu
    simpa [weight,add_comm] using a
  rw [sig] at h
  by_contra! bad
  have x := Nat.mul_le_mul (show r*39 ≤ (r+1)*38 by omega) (show s*39 ≤ (s+1)*38 by omega)
  have c := Nat.mul_le_mul_left (38*38) h
  nlinarith only [x,c,show 0 < r*s from Nat.mul_pos rp.pos sp.pos]

private lemma small_linear {p q r s t u i j k l m o : ℕ}
    (hp : 17 ≤ p) (hq : 23 ≤ q) (hr : 200 ≤ r) (hs : 200 ≤ s) (ht : 200 ≤ t) (hu : 200 ≤ u) :
    (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*1 ≤ 2*(45*p^i*q^j*r^k*s^l*t^m*u^o) := by
  have g := scale (a := 200) (i := o) (scale (a := 200) (i := m) (scale (a := 200) (i := l) (scale (a := 200) (i := k) (scale (a := 23) (i := j) (scale (a := 17) (i := i) (show 78*1 ≤ 78*1 by decide) (by omega : 0 < p) (by omega)) (by omega : 0 < q) (by omega)) (by omega : 0 < r) (by omega)) (by omega : 0 < s) (by omega)) (by omega : 0 < t) (by omega)) (by omega : 0 < u) (by omega)
  simp only [one_mul] at g
  change (78*weight p i*weight q j*weight r k*weight s l*weight t m*weight u o)*552020198752 ≤ 48796800000000*(p^i*q^j*r^k*s^l*t^m*u^o) at g
  rw [show 45*p^i*q^j*r^k*s^l*t^m*u^o = 45*(p^i*q^j*r^k*s^l*t^m*u^o) by simp only [mul_assoc],← mul_assoc]
  exact transport (by decide : 0 < 552020198752) g (by decide)

private lemma cover {e r s t u i j k l m o : ℕ}
    (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hr : 29 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (ho : 1 ≤ o)
    (size : 9*5^e*17^i*23^j*r^k*s^l*t^m*u^o < 10^21) (prim : ∀ d ∈ (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    (sig : sigma 1 (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o) = 13*weight 5 e*weight 17 i*weight 23 j*weight r k*weight s l*weight t m*weight u o) (ab : 2*(9*5^e*17^i*23^j*r^k*s^l*t^m*u^o) < 13*weight 5 e*weight 17 i*weight 23 j*weight r k*weight s l*weight t m*weight u o) : Span 12 (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o) := by
  have hs := large_second rp sp tp up hr rs st tu he hi hj hk hl hm ho size prim
  have ht : 41 ≤ t := by omega
  have hu : 43 ≤ u := by omega
  have seed' : Span 12 (9*5^e*17^i*23^j) := by
    obtain ⟨a,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    obtain ⟨b,g⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨c,f⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [h,g,f]
    exact first a b c
  have fr : ¬ r ∣ 9*5^e*17^i*23^j := prime_step rp (prime_step rp (avoids e rp (by omega))
    (by decide : 0 < 17) (by omega)) (by decide : 0 < 23) (by omega)
  have fs : ¬ s ∣ 9*5^e*17^i*23^j*r^k := prime_step sp (prime_step sp (prime_step sp (avoids e sp (by omega))
    (by decide : 0 < 17) (by omega)) (by decide : 0 < 23) (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 9*5^e*17^i*23^j*r^k*s^l := prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids e tp (by omega))
    (by decide : 0 < 17) (by omega)) (by decide : 0 < 23) (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 9*5^e*17^i*23^j*r^k*s^l*t^m := prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids e up (by omega))
    (by decide : 0 < 17) (by omega)) (by decide : 0 < 23) (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have d0 : 17595 ∣ 9*5^e*17^i*23^j := baseDiv he hi hj
  have d2 : 45 ∣ 9*5^e*17^i*23^j := dvd_trans (by decide) d0
  have d3 : 45 ∣ 9*5^e*17^i*23^j*r^k := dvd_mul_of_dvd_left d2 _
  have d4 : 45 ∣ 9*5^e*17^i*23^j*r^k*s^l := dvd_mul_of_dvd_left d3 _
  have d5 : 45 ∣ 9*5^e*17^i*23^j*r^k*s^l*t^m := dvd_mul_of_dvd_left d4 _
  have g2 := Nat.le_of_dvd (by positivity) d0
  have g3 := Nat.mul_le_mul g2 (hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have g4 := Nat.mul_le_mul g3 (hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s))
  have g5 := Nat.mul_le_mul g4 (ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t))
  have wide : 5*(2*u+12) ≤ 4*(9*5^e*17^i*23^j*r^k*s^l*t^m) := by
    by_cases simple : e = 1 ∨ i = 1
    · refine width (T := 13*weight 5 e*weight 17 i*weight 23 j*weight r k*weight s l*weight t m) (by omega : 1 < u) (by omega) ?_ d5 ?_ ab
      · rcases simple with simple|simple
        · iterate 5 apply dvd_mul_of_dvd_left
          apply dvd_mul_of_dvd_right
          rw [simple]
          decide
        · iterate 4 apply dvd_mul_of_dvd_left
          apply dvd_mul_of_dvd_right
          rw [simple]
          decide
      · rw [sigma_step up fu o] at sig
        have eq := Nat.eq_of_mul_eq_mul_right (positive u o) sig
        rw [← eq]
        exact proper prim (by omega) (by have g := Nat.le_self_pow (by omega : o ≠ 0) u; omega) (dvd_refl _)
    have more : 1495575 ∣ 9*5^e*17^i*23^j := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9)
      (pow_dvd_pow 5 (by omega : 2 ≤ e))) (pow_dvd_pow 17 (by omega : 2 ≤ i))) (pow_dvd_pow 23 hj)
    have g := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_dvd (by positivity) more) (hr.trans (Nat.le_self_pow (by omega : k ≠ 0) r))) (hs.trans (Nat.le_self_pow (by omega : l ≠ 0) s))) (ht.trans (Nat.le_self_pow (by omega : m ≠ 0) t)))
    have ug := (Nat.mul_le_mul g (Nat.le_self_pow (by omega : o ≠ 0) u)).trans_lt size
    omega
  have smallr : r < 16000 := by
    by_contra! bad
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g2 ((by omega : 16000 ≤ r).trans (Nat.le_self_pow (by omega : k ≠ 0) r))) ((by omega : 16000 ≤ s).trans (Nat.le_self_pow (by omega : l ≠ 0) s))) ((by omega : 16000 ≤ t).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((by omega : 16000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u)))
    exact (show ¬17595*16000*16000*16000*16000 < 10^21 by decide) (h.trans_lt size)
  have smalls : s < 130000 := by
    by_contra! bad
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g3 ((by omega : 130000 ≤ s).trans (Nat.le_self_pow (by omega : l ≠ 0) s))) ((by omega : 130000 ≤ t).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((by omega : 130000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u)))
    exact (show ¬17595*29*130000*130000*130000 < 10^21 by decide) (h.trans_lt size)
  have smallt : t < 7400000 := by
    by_contra! bad
    have h := (Nat.mul_le_mul (Nat.mul_le_mul g4 ((by omega : 7400000 ≤ t).trans (Nat.le_self_pow (by omega : m ≠ 0) t))) ((by omega : 7400000 ≤ u).trans (Nat.le_self_pow (by omega : o ≠ 0) u)))
    exact (show ¬17595*29*39*7400000*7400000 < 10^21 by decide) (h.trans_lt size)
  have good : 5*(2*r+12) ≤ 4*(9*5^e*17^i*23^j) := by
    by_cases simple : e = 1
    · have small : r < 200 := by
        by_contra! bad
        subst e
        have a := small_linear (p := 17) (q := 23) (r := r) (s := s) (t := t) (u := u)
          (i := i) (j := j) (k := k) (l := l) (m := m) (o := o) le_rfl le_rfl bad (by omega) (by omega) (by omega)
        rw [mul_one] at a
        exact ab.not_ge a
      omega
    have more : 87975 ∣ 9*5^e*17^i*23^j := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 9)
      (pow_dvd_pow 5 (by omega : 2 ≤ e))) (pow_dvd_pow 17 hi)) (pow_dvd_pow 23 hj)
    have b := Nat.le_of_dvd (by positivity) more
    omega
  have c3 := grow seed' (fun _ h => adjacent d2 h) rp.pos fr good k
  have c4 := grow c3 (fun _ h => adjacent d3 h) sp.pos fs (by omega) l
  have c5 := grow c4 (fun _ h => adjacent d4 h) tp.pos ft (by omega) m
  exact grow c5 (fun _ h => adjacent d5 h) up.pos fu wide o

private lemma squares {s t v : ℕ} (h : v*(s+t) < 2*(s*t)) (st : s ≤ t) :
    v*v ≤ s*t ∧ v ≤ t := by
  have a : 2*v ≤ s+t := by
    by_contra! bad
    have g := Nat.mul_le_mul_right (s+t) bad.le
    have b := Nat.mul_le_mul_left (t-s) st
    rw [Nat.sub_mul,Nat.sub_mul] at b
    have c := Nat.mul_le_mul_left s st
    have d := Nat.mul_le_mul_right t st
    nlinarith only [g,h,show t*s+s*t ≤ s*s+t*t by rw [mul_comm t s] at b ⊢; omega]
  have b := Nat.mul_le_mul_left v a
  exact ⟨by nlinarith only [b,h],by omega⟩

private lemma harmonic {r s t top v : ℕ} (pos : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (st : s ≤ t) (vp : 0 < v) (hi : r ≤ top) (hv : v*378737*top ≤ 68417713*(v+2*top))
    (h : 68417713*(r+1)*(s+1)*(t+1) < 2*(34398225*r*s*t)) :
    v*v ≤ s*t ∧ v ≤ t := by
  have hc : v*378737*r ≤ 68417713*(v+2*r) := by
    by_cases small : v ≤ 361
    · have g := Nat.mul_le_mul_right r small
      nlinarith only [g,Nat.zero_le v,Nat.zero_le r]
    have z := Nat.mul_le_mul_left (v*378737 - 2*68417713) hi
    rw [Nat.sub_mul,Nat.sub_mul] at z
    omega
  have core : 68417713*(s*t+r*(s+t)) < 378737*r*(s*t) := by
    nlinarith only [h,Nat.zero_le s,Nat.zero_le t,Nat.zero_le r]
  apply squares _ st
  have d := Nat.mul_le_mul_right (s*t) hc
  have k := Nat.mul_lt_mul_of_pos_left core vp
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (68417713*r))
  nlinarith only [d,k]

private lemma volume {r s t u : ℕ} (hr : 0 < r) (rs : r < s) (st : s < t) (tu : t < u)
    (h : 68417713*(r+1)*(s+1)*(t+1) < 2*(34398225*r*s*t)) :
    10^21 ≤ 34398225*r*s*t*u*r := by
  have b : 181 ≤ r := by
    by_contra! bad
    have c := Nat.mul_le_mul_right (s*t) (show 378737*r ≤ 68417713 by omega)
    nlinarith only [c,h,Nat.zero_le r,Nat.zero_le s,Nat.zero_le t,Nat.zero_le (r*s),Nat.zero_le (r*t)]
  rw [mul_assoc (34398225*r) s t]
  by_cases h289 : r ≤ 289
  · have ⟨a,d⟩ := harmonic (v := 963) hr (by omega) (by omega) st.le (by decide) h289 (by decide) h
    exact le_trans (by decide : 10^21 ≤ 34398225*181*(963*963)*963*181)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) a) (by omega)) (by omega))
  by_cases h372 : r ≤ 372
  · have ⟨a,d⟩ := harmonic (v := 702) hr (by omega) (by omega) st.le (by decide) h372 (by decide) h
    exact le_trans (by decide : 10^21 ≤ 34398225*290*(702*702)*702*290)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) a) (by omega)) (by omega))
  by_cases h461 : r ≤ 461
  · have ⟨a,d⟩ := harmonic (v := 594) hr (by omega) (by omega) st.le (by decide) h461 (by decide) h
    exact le_trans (by decide : 10^21 ≤ 34398225*373*(594*594)*594*373)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) a) (by omega)) (by omega))
  by_cases h605 : r ≤ 605
  · have ⟨a,d⟩ := harmonic (v := 515) hr (by omega) (by omega) st.le (by decide) h605 (by decide) h
    exact le_trans (by decide : 10^21 ≤ 34398225*462*(515*515)*515*462)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) a) (by omega)) (by omega))
  exact le_trans (by decide : 10^21 ≤ 34398225*606*(606*606)*606*606)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul (by omega) (by omega))) (by omega)) (by omega))

private lemma plain {e r s t u i j k l m o : ℕ}
    (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hr : 29 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (ho : 1 ≤ o)
    (size : 9*5^e*17^i*23^j*r^k*s^l*t^m*u^o < 10^21) (prim : ∀ d ∈ (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient)
    (e2 : 2 ≤ e) (i2 : 2 ≤ i) (j2 : 2 ≤ j) : k = 1 ∧ l = 1 ∧ m = 1 ∧ o = 1 := by
  have bd : 34398225 ∣ 9*5^e*17^i*23^j := baseDiv e2 i2 j2
  have dv : 34398225*r*s*t ∣ 9*5^e*17^i*23^j*r^k*s^l*t^m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul bd (dvd_pow_self r (by omega))) (dvd_pow_self s (by omega)))
      (dvd_pow_self t (by omega))
  have h := proper prim (by have := rp.pos; have := sp.pos; have := tp.pos; positivity)
    (by have g := Nat.le_self_pow (by omega : o ≠ 0) u; omega) dv
  have sig : sigma 1 (34398225*r*s*t) = 68417713*(r+1)*(s+1)*(t+1) := by
    have a := sigma_calc (p := 17) (q := 23) (e := 2) (i := 2) (j := 2) (k := 1) (l := 1) (m := 1) (o := 0)
      (by decide) (by decide) rp sp tp up le_rfl (by decide) (by omega) rs st tu
    simpa [weight,add_comm] using a
  rw [sig] at h
  have big := volume rp.pos (by omega : r < s) (by omega : s < t) (by omega : t < u) h
  have no : ¬ 34398225*r*s*t*u*r ≤ 9*5^e*17^i*23^j*r^k*s^l*t^m*u^o := (size.trans_le big).not_ge
  have b0 := Nat.le_of_dvd (by positivity) bd
  have br := Nat.le_self_pow (by omega : k ≠ 0) r
  have bs := Nat.le_self_pow (by omega : l ≠ 0) s
  have bt := Nat.le_self_pow (by omega : m ≠ 0) t
  have bu := Nat.le_self_pow (by omega : o ≠ 0) u
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! bad
    have g : r*r ≤ r^k := by
      have l := Nat.mul_le_mul_left r (by omega : r ≤ r)
      rw [← sq]
      exact Nat.pow_le_pow_right rp.pos (by omega : 2 ≤ k)
    apply no
    rw [show 34398225*r*s*t*u*r = 34398225*(r*r)*s*t*u by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 g) bs) bt) bu)
  · by_contra! bad
    have g : s*r ≤ s^l := by
      have l := Nat.mul_le_mul_left s (by omega : r ≤ s)
      rw [← sq] at l
      exact l.trans (Nat.pow_le_pow_right sp.pos (by omega))
    apply no
    rw [show 34398225*r*s*t*u*r = 34398225*r*(s*r)*t*u by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 br) g) bt) bu)
  · by_contra! bad
    have g : t*r ≤ t^m := by
      have l := Nat.mul_le_mul_left t (by omega : r ≤ t)
      rw [← sq] at l
      exact l.trans (Nat.pow_le_pow_right tp.pos (by omega))
    apply no
    rw [show 34398225*r*s*t*u*r = 34398225*r*s*(t*r)*u by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 br) bs) g) bu)
  · by_contra! bad
    have g : u*r ≤ u^o := by
      have l := Nat.mul_le_mul_left u (by omega : r ≤ u)
      rw [← sq] at l
      exact l.trans (Nat.pow_le_pow_right up.pos (by omega))
    apply no
    rw [show 34398225*r*s*t*u*r = 34398225*r*s*t*(u*r) by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b0 br) bs) bt) g)

private lemma base_residue {p : ℕ} (hp : p%3 = 2) (i : ℕ) : weight p i % 3 ≤ 1 := by
  induction i with
  | zero => simp [weight]
  | succ i ih =>
    rw [weight,pow_succ,mul_comm (p^i),← exact_ratio,Nat.add_mod,Nat.mul_mod,hp]
    rcases (by omega : weight p i % 3 = 0 ∨ weight p i % 3 = 1) with h|h <;> rw [h] <;> decide

private lemma add_large {p M : ℕ} (pp : p.Prime) (hp : 17 ≤ p) (a : M%3 ≤ 1) :
    M*(p+1)%3 = 0 ∨ M*(p+1)%3 = 2 := by
  have nd : ¬3 ∣ p := fun h => by
    rcases (Nat.dvd_prime pp).mp h with h|h <;> omega
  rw [Nat.mul_mod]
  have b : (p+1)%3 = 0 ∨ (p+1)%3 = 2 := by omega
  rcases b with h|h <;> rw [h] <;> omega

private lemma two_large {p q M : ℕ} (pp : p.Prime) (qp : q.Prime) (hp : 17 ≤ p) (hq : 17 ≤ q)
    (a : M%3 ≤ 1) : M*(p+1)*(q+1)%3 ≤ 1 := by
  have b := add_large pp hp a
  have c := add_large (M := 1) qp hq (by decide)
  rw [one_mul] at c
  rw [Nat.mul_mod]
  rcases b with h|h <;> rw [h] <;> omega

private lemma residue_mul {a b : ℕ} (ha : a%3 ≤ 1) (hb : b%3 ≤ 1) : a*b%3 ≤ 1 := by
  rw [Nat.mul_mod]
  exact (Nat.mod_le _ _).trans (Nat.mul_le_mul ha hb)

private lemma leftover {e r s t u i j k l m o : ℕ}
    (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hr : 29 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (ho : 1 ≤ o)
    (size : 9*5^e*17^i*23^j*r^k*s^l*t^m*u^o < 10^21) (prim : ∀ d ∈ (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) {x : ℕ}
    (hx : x = 2 ∨ x = 7 ∨ x = 11) (eq : 13*weight 5 e*weight 17 i*weight 23 j*weight r k*weight s l*weight t m*weight u o = 2*(9*5^e*17^i*23^j*r^k*s^l*t^m*u^o)+x) : False := by
  have dv : 3 ∣ 2*(9*5^e*17^i*23^j*r^k*s^l*t^m*u^o) := by
    apply dvd_mul_of_dvd_right
    iterate 7 apply dvd_mul_of_dvd_left
    decide
  have ng : ¬ 3 ∣ 13*weight 5 e*weight 17 i*weight 23 j*weight r k*weight s l*weight t m*weight u o := by
    intro h
    rw [eq] at h
    omega
  have e2 : 2 ≤ e := by
    by_contra! bad
    apply ng
    iterate 6 apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    rw [show e = 1 by omega]
    decide
  have i2 : 2 ≤ i := by
    by_contra! bad
    apply ng
    iterate 5 apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    rw [show i = 1 by omega]
    decide
  have j2 : 2 ≤ j := by
    by_contra! bad
    apply ng
    iterate 4 apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    rw [show j = 1 by omega]
    decide
  obtain ⟨rfl,rfl,rfl,rfl⟩ := plain rp sp tp up hr rs st tu he hi hj hk hl hm ho size prim e2 i2 j2
  have ev : 2 ∣ 13*weight 5 e*weight 17 i*weight 23 j*weight r 1*weight s 1*weight t 1*weight u 1 :=
    dvd_mul_of_dvd_right (parity up (by omega)) _
  have two : x = 2 := by clear * - hx eq ev; omega
  have first := residue_mul (by decide : 13%3 ≤ 1) (base_residue (by decide : 5%3 = 2) e)
  have second := residue_mul (residue_mul first (base_residue (by decide : 17%3 = 2) i))
    (base_residue (by decide : 23%3 = 2) j)
  have h := two_large tp up (by omega) (by omega) (two_large rp sp (by omega) (by omega) second)
  have wt (a : ℕ) : weight a 1 = a+1 := by simp [weight,add_comm]
  rw [wt r,wt s,wt t,wt u] at eq
  rw [eq] at h
  clear * - dv h two
  omega

private lemma low {n x : ℕ} (dv : 45 ∣ n) (small : x < 12)
    (ok : ¬ (x = 2 ∨ x = 7 ∨ x = 11)) : Rep n x := by
  let ds : List ℕ := [1,3,5,9,15]
  have cert : ∀ t : Fin 12, (¬(t.val = 2 ∨ t.val = 7 ∨ t.val = 11)) →
      reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 45 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨x,small⟩ ok)
  exact ⟨s,fun i hi => (sound i (hs i hi)).trans dv,he⟩

private lemma finish {n x : ℕ} (hw : n.Weird) (dv : 45 ∣ n) (seed : Span 12 n)
    (eq : sigma 1 n = 2*n+x) (bound : sigma 1 n * 3 ≤ 8*n)
    (ok : ¬ (x = 2 ∨ x = 7 ∨ x = 11)) (pos : 0 < x) : False := by
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at bound
  apply contradict_weird hw (by omega) (x := x) (by omega) (by omega)
  by_cases h : x < 12
  · exact low dv h ok
  exact seed x (by omega) (by omega)

private lemma weird_excess {n : ℕ} (hw : n.Weird) : ∃ x, 0 < x ∧ sigma 1 n = 2*n+x := by
  have h := hw.1
  unfold Nat.Abundant at h
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact ⟨(∑ j ∈ n.properDivisors, j)-n,by omega,by omega⟩

private theorem close {e r s t u i j k l m o : ℕ}
    (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hr : 29 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) (ho : 1 ≤ o)
    (size : 9*5^e*17^i*23^j*r^k*s^l*t^m*u^o < 10^21) (prim : ∀ d ∈ (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) (hw : (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o).Weird) : False := by
  obtain ⟨x,hx,eq⟩ := weird_excess hw
  have sig : sigma 1 (9*5^e*17^i*23^j*r^k*s^l*t^m*u^o) = 13*weight 5 e*weight 17 i*weight 23 j*weight r k*weight s l*weight t m*weight u o := (sigma_calc (p := 17) (q := 23) (by decide) (by decide) rp sp tp up le_rfl (by decide) (by omega) rs st tu)
  have total : 13*weight 5 e*weight 17 i*weight 23 j*weight r k*weight s l*weight t m*weight u o = 2*(9*5^e*17^i*23^j*r^k*s^l*t^m*u^o)+x := sig.symm.trans eq
  have ab : 2*(9*5^e*17^i*23^j*r^k*s^l*t^m*u^o) < 13*weight 5 e*weight 17 i*weight 23 j*weight r k*weight s l*weight t m*weight u o := by rw [total]; omega
  have ok : ¬(x = 2 ∨ x = 7 ∨ x = 11) := fun h => leftover rp sp tp up hr rs st tu he hi hj hk hl hm ho size prim h total
  have dv : 45 ∣ 9*5^e*17^i*23^j*r^k*s^l*t^m*u^o := by
    iterate 6 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (dvd_refl 9) (pow_dvd_pow 5 he)
  have hs : 31 ≤ s := by omega
  have ht := gap (a := 33) (b := 37) tp (by omega) (by decide +kernel)
  have hu := gap (a := 39) (b := 41) up (by omega) (by decide +kernel)
  refine finish hw dv (cover rp sp tp up hr rs st tu he hi hj hk hl hm ho size prim sig ab) eq ?_ ok hx
  rw [sig]
  exact upper le_rfl le_rfl hr hs ht hu

end Odd77

open Odd77 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1.H3 := by
  intro xs ys ⟨hxs,hys,len⟩ ord
  obtain ⟨⟨r,k⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨s,l⟩,⟨t,m⟩,⟨u,o⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr] at hys
  obtain ⟨lo,_,rp,or',hk,rs,_,sp,os,hl,st,_,tp,ot',hm,tu,_,up,ou,ho,_⟩ := hys
  dsimp only
  intro size hw prim
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨a3,rfl,_,ha⟩,⟨⟨b,e⟩,_,⟨b5,rfl,he,_⟩,⟨⟨p,i⟩,_,⟨pp,rfl,hi,_⟩,
    ⟨⟨q,j⟩,_,⟨qp,rfl,hj,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ea := ha trivial
  change 25 ≤ r at lo
  have hr := gap (a := 25) (b := 29) rp lo (by decide +kernel)
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw prim
  exact close rp sp tp up hr rs st tu he hi hj hk hl hm ho size prim hw
