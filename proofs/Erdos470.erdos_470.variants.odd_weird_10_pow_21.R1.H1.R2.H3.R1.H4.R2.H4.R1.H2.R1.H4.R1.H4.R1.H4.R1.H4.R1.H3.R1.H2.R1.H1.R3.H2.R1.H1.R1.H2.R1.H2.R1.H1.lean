import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/- Beyond the two supplied cutoffs, deficiency forces a single seven. When
   13 occurs once, the excess is a multiple of fourteen. We represent these
   sums by adjusting a quotient by at most two. For a higher power of 13,
   AM–GM leaves only the primes 41 and 43. At 43 the remaining small
   excesses are ruled out by factoring the last two prime factors. -/
namespace Small45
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

private lemma seed : Span 19 7371 := by
  let ds : List ℕ := [1,3,7,9,13,21,27,39]
  have cert : ∀ t : Fin 102, 19 ≤ t.val → reachable ds t.val = true := by decide +kernel
  have sound : ∀ i ∈ ds, i ∣ 7371 ∧ i ≤ 39 := by decide
  apply extend (ds := [63,81,91,117,189,273,351,567,819,1053,2457]) (b := 39) (u := 101) _ (by decide +kernel)
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := ds) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma low {B y : ℕ} (dv : 7371 ∣ B) (hy : y < 19) :
    ∃ k ≤ 2, k ≤ y ∧ Rep B (y-k) := by
  let ds : List ℕ := [1,3,7,9,13]
  have cert : ∀ y : Fin 19, ∃ k : Fin 3, k.val ≤ y.val ∧ reachable ds (y.val-k.val) = true := by
    decide +kernel
  obtain ⟨k,he,hr⟩ := cert ⟨y,hy⟩
  have sound : ∀ i ∈ ds, i ∣ 7371 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨k.val,by omega,he,s,fun i hi => (sound i (hs i hi)).trans dv,h⟩

private lemma digit (t : ℕ) : ∃ d ≤ 31, d%13 = t%13 ∧ Rep 567 d := by
  let ds : List ℕ := [1,3,7,9,21,27]
  have cert : ∀ i : Fin 13, ∃ v : Fin 32, v.val%13 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%13,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 567 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma repeat_power {L n m p : ℕ} (seed : Span L m) (hp : 0 < p)
    (fresh : ¬p ∣ n) (div : n ∣ m) (wide : 5*(L*p+31) ≤ 4*m)
    (digit : ∀ t, ∃ d ≤ 31, d%p = t%p ∧ Rep n d) (i : ℕ) : Span L (m*p^i) := by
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

private lemma grow {B p : ℕ} (seed : Span 19 B) (dv : 7371 ∣ B) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 5*(3*p+19) ≤ 4*B) (i : ℕ) : Span 19 (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    have hrem := Nat.mod_lt (t-19) hp
    have hu : 5*((t-19)/p) ≤ 4*(B*p^i) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc,mul_assoc 4]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
        ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hi)
    have eq : 19+(t-19)%p+(t-19)/p*p = t := by
      rw [add_assoc,mul_comm ((t-19)/p),Nat.mod_add_div,Nat.add_sub_of_le lo]
    have d := Nat.dvd_mul_right B (p^i)
    obtain ⟨k,hk,hq,h⟩ : ∃ k ≤ 2, k ≤ (t-19)/p ∧ Rep (B*p^i) ((t-19)/p-k) := by
      by_cases big : 19 ≤ (t-19)/p
      · exact ⟨0,by decide,Nat.zero_le _,ih _ big hu⟩
      exact low (dv.trans d) (by omega)
    have kp := Nat.mul_le_mul_right p hk
    have lower := Nat.mul_le_mul_right p hq
    have eq' : 19+(t-19)%p+k*p+((t-19)/p-k)*p = t := by
      rw [Nat.sub_mul]
      omega
    exact eq' ▸ join hp fresh d (seed (19+(t-19)%p+k*p) (by omega) (by omega)) h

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

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma final_digit {F t o : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F) (large : 2000 ≤ F)
    (multiple : 14 ∣ sigma 1 F) (tp : t.Prime) (fresh : ¬t ∣ F) (ht : 31 ≤ t) (ho : 0 < o)
    (hw : Nat.Weird (F*t^o)) (prim : ∀ d ∈ (F*t^o).properDivisors, d.Deficient) : False := by
  have pos := Nat.mul_pos (show 0 < F by omega) (pow_pos tp.pos o)
  have dep := proper_bound pos prim (show 0 < F by omega)
    (tp.one_lt.trans_le (Nat.le_self_pow ho.ne' t)) (dvd_refl _)
  have two : 14 ∣ 2*F := mul_dvd_mul (dvd_refl 2) ((by decide : 7 ∣ 7371).trans dv)
  have gap : sigma 1 F + 14 ≤ 2*F := by omega
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le h.le
  have sig := sigma_step tp fresh o
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he] at sig
  have eq : 2*F*t^o+x = sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have ab : 2*F*t^o < sigma 1 F*weight t o := by rw [mul_assoc]; omega
  have frac : (2*F*t^o+x)*(t-1) ≤ sigma 1 F*(t*t^o) := by
    rw [eq,mul_assoc]
    exact Nat.mul_le_mul_left _ (single_ratio tp.pos le_rfl)
  have carry : 5*(3*t+19) ≤ 4*F := by
    have h : 2*F*(t-1) < sigma 1 F*t := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^o))
      rw [mul_right_comm,mul_assoc (sigma 1 F)]
      exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < t-1)).trans_le (by rwa [eq] at frac)
    rw [Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t gap
    rw [add_mul] at h'
    omega
  have cap : 5*x ≤ 4*(F*t^o) := by
    have hi := frac.trans (Nat.mul_le_mul_right _ dep.le)
    rw [add_mul,mul_right_comm (2*F),← mul_assoc (2*F) t] at hi
    have div : 5 ≤ t-1 := by omega
    have le := Nat.mul_le_mul_left x div
    rw [Nat.mul_sub,mul_one,Nat.sub_mul] at hi
    rw [mul_assoc 2 F (t^o)] at hi
    clear * - hi le
    omega
  have g : 14 ∣ x := (Nat.dvd_add_right (dvd_mul_of_dvd_left two (t^o))).mp
    (eq.symm ▸ dvd_mul_of_dvd_left multiple (weight t o))
  apply contradict_weird hw pos he (by omega)
  by_cases hx : 19 ≤ x
  · exact grow seed dv tp.pos fresh carry o x hx cap
  have gx : x = 14 := by omega
  rw [gx]
  apply enlarge _ (dv.trans (Nat.dvd_mul_right _ _))
  exact ⟨{1,13},by decide,by decide⟩

private lemma regular {F q r s t k l m o : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F)
    (large : 4341519 ≤ F) (multiple : 14 ∣ sigma 1 F)
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (fq : ¬q ∣ F) (fr : ¬r ∣ F) (fs : ¬s ∣ F) (ft : ¬t ∣ F)
    (hq : 33 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : F*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (F*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (F*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have u : s < 447000 := by
    by_contra! hs
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (hq.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 35 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      (hs.trans (Nat.le_self_pow hm.ne' _))) ((by omega : 447000 ≤ t).trans (Nat.le_self_pow ho.ne' _))) size
    norm_num at z
  have fq' : ¬ r ∣ F*q^k := prime_step rp fr qp.pos (by omega)
  have fs' : ¬ s ∣ F*q^k*r^l := prime_step sp (prime_step sp fs qp.pos (by omega)) rp.pos (by omega)
  have ft' : ¬ t ∣ F*q^k*r^l*s^m := prime_step tp
    (prime_step tp (prime_step tp ft qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have d₁ := dvd_mul_of_dvd_left dv (q^k)
  have d₂ := dvd_mul_of_dvd_left d₁ (r^l)
  have d₃ := dvd_mul_of_dvd_left d₂ (s^m)
  have a := Nat.le_mul_of_pos_right F (pow_pos qp.pos k)
  have b := Nat.le_mul_of_pos_right (F*q^k) (pow_pos rp.pos l)
  have c := Nat.le_mul_of_pos_right (F*q^k*r^l) (pow_pos sp.pos m)
  have wq := grow seed dv qp.pos fq (by omega) k
  have wr := grow wq d₁ rp.pos fq' (by omega) l
  have ws := grow wr d₂ sp.pos fs' (by omega) m
  apply final_digit ws d₃ (by omega) _ tp ft' (by omega) ho hw prim
  rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left multiple _) _) _

private lemma start {i : ℕ} (hi : 1 ≤ i) : Span 19 (567*13^i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,pow_one,← mul_assoc]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digit _

private lemma general {p q r s t i j u k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (ph : p < 45) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (multiple : i = 1 ∨ i = 3 ∨ p = 41 ∧ u = 1)
    (size : 567*13^i*19^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (567*13^i*19^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (567*13^i*19^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have d₁ : 7371 ∣ 567*13^i := mul_dvd_mul (dvd_refl 567) (Nat.pow_dvd_pow 13 hi)
  have d₂ := dvd_mul_of_dvd_left d₁ (19^j)
  have d₃ := dvd_mul_of_dvd_left d₂ (p^u)
  have large := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 567 (Nat.le_self_pow (show 0 < i from hi).ne' 13)) (Nat.le_self_pow (show 0 < j from hj).ne' 19))
    (hp.trans (Nat.le_self_pow hu.ne' p))
  have size₁ := Nat.mul_le_mul_left 567 (Nat.le_self_pow (show 0 < i from hi).ne' 13)
  have size₂ := Nat.le_mul_of_pos_right (567*13^i) (pow_pos (by decide : 0 < 19) j)
  have nd {d : ℕ} (dp : d.Prime) (dh : 19 ≤ d) : ¬ d ∣ 567*13^i := by
    apply prime_step dp _ (by decide : 0 < 13) (by omega)
    change ¬ d ∣ 81*7
    rw [dp.dvd_mul]
    intro h
    rcases h with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
        (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  have fp : ¬ p ∣ 567*13^i*19^j := prime_step pp (nd pp (by omega)) (by decide) (by omega)
  have free {d : ℕ} (dp : d.Prime) (dh : p < d) : ¬ d ∣ 567*13^i*19^j*p^u :=
    prime_step dp (prime_step dp (nd dp (by omega)) (by decide) (by omega)) pp.pos dh
  have f19 := nd (by decide : Nat.Prime 19) le_rfl
  have w₁ := grow (start hi) d₁ (by decide) f19 (by omega) j
  have w₂ := grow w₁ d₂ pp.pos fp (by omega) u
  apply regular w₂ d₃ large _ qp rp sp tp (free qp (by omega)) (free rp (by omega))
    (free sp (by omega)) (free tp (by omega)) (by omega) qr rs st hk hl hm ho size hw prim
  rw [sigma_step pp fp,sigma_step (by decide : Nat.Prime 19) f19,
    sigma_step (by decide : Nat.Prime 13) (by decide : ¬13 ∣ 567)]
  rcases multiple with rfl | rfl | ⟨rfl,rfl⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (by decide : 14 ∣ weight 13 1) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (by decide : 14 ∣ weight 13 3) _) _) _
  exact dvd_mul_of_dvd_right (by decide : 14 ∣ weight 41 1) _

private lemma sigBase {f i j p u : ℕ} (pp : p.Prime) (hp : 21 ≤ p) :
    sigma 1 (81*7^f*13^i*19^j*p^u) = 121*weight 7 f*weight 13 i*weight 19 j*weight p u := by
  have free {d : ℕ} (dp : d.Prime) (dh : 7 ≤ d) : ¬ d ∣ 81 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
  have fp : ¬p ∣ 81*7^f*13^i*19^j := prime_step pp (prime_step pp
    (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have f19 : ¬19 ∣ 81*7^f*13^i := prime_step (by decide : Nat.Prime 19)
    (prime_step (by decide : Nat.Prime 19) (by decide : ¬19 ∣ 81) (by decide) (by decide)) (by decide) (by decide)
  have f13 : ¬13 ∣ 81*7^f := prime_step (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
  have sg : sigma 1 81 = 121 := by
    rw [show 81 = 3^4 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [sigma_step pp fp,sigma_step (by decide : Nat.Prime 19) f19,
    sigma_step (by decide : Nat.Prime 13) f13,sigma_step (by decide : Nat.Prime 7) (by decide),sg]

private lemma pref {n f i j p u a b c d : ℕ} (pp : p.Prime) (hp : 21 ≤ p)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (dv : 81*7^f*13^i*19^j*p^u*a*b*c*d ∣ n) (qa : 1 < a) :
    121*weight 7 f*weight 13 i*weight 19 j*weight p u < 162*7^f*13^i*19^j*p^u := by
  have p0 := pp.pos
  have sub := proper_bound (f := 81*7^f*13^i*19^j*p^u) pos prim (by positivity) qa
    ((Nat.dvd_mul_right _ b).trans ((Nat.dvd_mul_right _ c).trans ((Nat.dvd_mul_right _ d).trans dv)))
  rw [sigBase pp hp] at sub
  simpa only [← mul_assoc,show 2*81 = 162 by decide] using sub

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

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

private lemma cube {q r s L : ℕ} (qp : 0 < q) (rp : 0 < r) (sp : 0 < s)
    (hd : L*(q*r+q*s+r*s) < 3*(q*r*s)) :
    L^3 ≤ q*r*s := by
  let A := q*r+q*s+r*s
  let V := q*r*s
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos qp rp) sp
  have h : L*A < 3*V := hd
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos qp rp) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (q*r) (q*s) (r*s) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
  calc
    _ = L^3*(3^3*V^2) := by unfold V; ring
    _ ≤ L^3*A^3 := Nat.mul_le_mul_left _ ha
    _ = (L*A)^3 := by ring
    _ ≤ (3*V)^3 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold V; ring

private lemma prefix3 {n a b c d f i j u p : ℕ} (pp : p.Prime)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hp : 21 ≤ p) (ha : p < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (dv : 81*7^f*13^i*19^j*p^u*a*b*c*d ∣ n) :
    121*weight 7 f*weight 13 i*weight 19 j*weight p u*(a+1)*(b+1)*(c+1) <
      162*7^f*13^i*19^j*p^u*a*b*c := by
  let F := 81*7^f*13^i*19^j*p^u
  have free {d : ℕ} (dp : d.Prime) (dh : p < d) : ¬d ∣ F := by
    have hn : ¬ d ∣ 81 := fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3)
      (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
    exact prime_step dp (prime_step dp (prime_step dp (prime_step dp hn (by decide) (by omega))
      (by decide) (by omega)) (by decide) (by omega)) pp.pos dh
  have p0 := pp.pos
  have fp : 0 < F := by unfold F; positivity
  have fb : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (free pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (free pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have sub := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos fp pa.pos) pb.pos) pc.pos) (show 1 < d by omega) dv
  rw [append_prime pc fc,append_prime pb fb,append_prime pa (free pa ha)] at sub
  unfold F at sub
  rw [sigBase pp hp] at sub
  simpa only [← mul_assoc,show 2*81 = 162 by decide] using sub

private lemma volume {a b c d F S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sub : S*(a+1)*(b+1)*(c+1) < 2*F*a*b*c) (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) :
    L^4 ≤ a*b*c*d := by
  have prod : L*(a*b+a*c+b*c) < 3*(a*b*c) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le S)
    have lo : S*(a*b*c+(a*b+a*c+b*c)) < 2*F*(a*b*c) := by
      nlinarith only [sub,Nat.zero_le S,Nat.zero_le (S*a),Nat.zero_le (S*b),Nat.zero_le (S*c)]
    nlinarith only [Nat.mul_lt_mul_of_pos_left lo lp,Nat.mul_le_mul_right (a*b*c) coeff]
  have cub := cube pa.pos pb.pos pc.pos prod
  have dd : L ≤ d := by
    have up := Nat.mul_le_mul (Nat.mul_le_mul (ab.trans (bc.trans cd)).le (bc.trans cd).le) cd.le
    by_contra! h
    have hl := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    rw [show d^3 = d*d*d by ring] at hl
    exact hl.not_ge (cub.trans up)
  rw [pow_succ]
  exact Nat.mul_le_mul cub dd

private lemma excessVolume {a b c d F S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (sub : S*(a+1)*(b+1)*(c+1) < 2*F*a*b*c) (fit : F*a*b*c*d < 10^21)
    (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) (limit : 10^21 ≤ F*L^4) : False := by
  have low := volume pa pb pc ab bc cd sub lp coeff
  apply not_le_of_gt fit
  simpa only [mul_assoc] using limit.trans (Nat.mul_le_mul_left F low)

private lemma sum78287391 : sigma 1 78287391 = 155886720 := by
  have h := sigBase (u := 1) (i := 2) (j := 1) (f := 1) (by decide : Nat.Prime 43) (by decide)
  exact h.trans (by decide)

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 227 ≤ p) : ¬ p ∣ 78287391 := by
  change ¬ p ∣ 3^4*7*13^2*19*43
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((a|a)|a)|a)|a
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) (hp.dvd_of_dvd_pow a)
  all_goals exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a

private def allowed (a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 100) == 1 && Nat.gcd (a+1) 74347 == 1 && (a+1)%9 != 0

private def candidates : List ℕ :=
  [1103,1109,1123,1129,1153,1163,1171,1181,1193,1201,1213,1229,1237,1249,
    1279,1283,1297,1303,1307,1319,1321,1327,1361,1373,1381,1409,1423,1433,
    1447,1451,1453,1459,1471,1487,1489,1499,1523,1531,1543,1549,1571,1579,
    1597,1607,1613,1621,1627,1657,1667,1669,1697,1699,1723,1733,1753,1759,
    1783,1787,1789,1801,1811,1831,1867,1873,1877,1879,1901,1913,1933,1951,
    1993,1999,2003,2011,2017,2039,2081,2083,2111,2129,2137,2143,2153,2161,
    2179,2207,2221,2237,2243,2251,2269,2273,2293,2297,2311,2333,2341,2347,
    2371,2377,2381,2383,2389,2399,2423,2437,2441,2459,2467,2473,2503,2531,
    2539,2543,2549,2551,2557,2593,2633,2647,2657,2671,2683,2689,2693,2707,
    2711,2713,2719,2731,2741,2749,2767,2777,2791,2797,2801,2803,2819,2851,
    2857,2903,2909,2917,2927,2957,2971,2999,3011,3019,3049,3061,3083,3089,
    3109,3137,3169,3187,3209,3217,3251,3253,3259,3271,3299,3307,3313,3319,
    3323,3361,3371,3389,3391,3407,3413,3433,3449,3461,3463,3467,3469,3511,
    3517,3529,3539,3547,3557,3559,3593,3607,3623,3631,3637,3643,3659,3673,
    3677,3701,3719,3727,3733,3739,3767,3803,3823,3853,3881,3889,3907,3911,
    3917,3929,3931,3943,3967,4001,4007,4019,4021,4051,4057,4079,4091,4093,
    4099,4111,4153,4177,4201,4219,4231,4243,4253,4259,4261,4271,4273,4327,
    4349,4357,4363,4397,4421,4441,4447,4457,4513,4519,4547,4561,4567,4583,
    4603,4621,4637,4639,4649,4651,4657,4663,4691,4721,4723,4789,4793,4799,
    4813,4817,4831,4889,4903,4909,4919,4933,4937,4943,4951,4957,4973,4993,
    4999,5009,5023,5051,5059,5077,5087,5099,5101,5107,5113,5119,5153,5171,
    5189,5197,5209,5227,5231,5233,5261,5279,5297,5323,5351,5387,5393,5413,
    5419,5437,5441,5443,5449,5477,5479,5483,5519,5521,5527,5531,5569,5573,
    5581,5591,5639,5647,5653,5657,5659,5689,5701,5717,5743,5749,5779,5783,
    5791,5801,5807,5821,5827,5839,5843,5857,5861,5869,5881,5897,5923,5981,
    5987,6007,6037,6043,6053,6067,6073,6091,6113,6121,6133,6143,6151,6163,
    6197,6199,6203,6211,6217,6221,6247,6287,6301,6311,6323,6329,6337,6359,
    6361,6367,6373,6379,6427,6451,6469,6491,6521,6529,6547,6553,6563,6571,
    6581,6599,6619,6637,6653,6661,6673,6679,6689,6701,6703,6709,6737,6779,
    6781,6791,6823,6827,6829,6833,6841,6869,6871,6883,6899,6907,6917,6949,
    6959,6961,6977,6997,7039,7043,7057,7079,7103,7121,7129,7151]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 14000 in
private lemma candidates_eq :
    candidates = (List.range' 1101 3027 2).filter allowed := by decide +kernel

/- Both possible excesses are checked in one pass by multiplying the two
   constants from the factorization in the last two primes. -/
private def testThird (V A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c ∨ 10^21 ≤ V*c^2) || (C % (A*c-T) != 0 && testThird V A T C cs)

private def testSecond (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := 155886720*(a+1)*(b+1)
    let A := 156574782*a*b-T
    decide (10^21 ≤ 78287391*a*b^3) ||
      ((decide (b ≤ a) || testThird (78287391*a*b) A T ((T*T+A*(T-6))*(T*T+A*(T-18))) bs) && testSecond a bs)

private def first : ℕ → ℕ → Bool
  | 0,z => !allowed (2*z+1) || testSecond (2*z+1) candidates
  | k+1,z => first k z && first k (z+2^k)

private lemma sorted : candidates.Pairwise (· < ·) := by
  rw [candidates_eq]
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 2)

private lemma candidate {a : ℕ} (ha : 1101 ≤ a) (hu : a < 7155)
    (res : a = 2*(a/2)+1) (ok : allowed a = true) : a ∈ candidates := by
  rw [candidates_eq,List.mem_filter,List.mem_range']
  exact ⟨⟨a/2-550,by omega,by omega⟩,ok⟩

private lemma third_sound {V A T C c : ℕ} {cs : List ℕ} (sorted : cs.Pairwise (· < ·))
    (ok : testThird V A T C cs = true) (mem : c ∈ cs) (hi : A*c < 2*T)
    (size : V*c^2 < 10^21) : ¬ (A*c-T) ∣ C := by
  induction cs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ c := by
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · exact (hx c h).le
    have hy := Nat.mul_le_mul_left A le
    have hv := Nat.mul_le_mul_left V (Nat.pow_le_pow_left le 2)
    simp only [testThird,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mem with rfl | hm
    · simpa [Nat.dvd_iff_mod_eq_zero] using h
    · exact ih hs ht hm

private lemma second_sound {a b c A T : ℕ} {bs : List ℕ} (sorted : bs.Pairwise (· < ·))
    (ok : testSecond a bs = true) (mb : b ∈ bs) (mc : c ∈ bs) (ab : a < b) (bc : b < c)
    (bound : 78287391*a*b^3 < 10^21) (tdef : T = 155886720*(a+1)*(b+1))
    (adef : A = 156574782*a*b-T) (hi : A*c < 2*T)
    (size : 78287391*a*b*c^2 < 10^21) : ¬ (A*c-T) ∣ (T*T+A*(T-6))*(T*T+A*(T-18)) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (78287391*a) (Nat.pow_le_pow_left le 3)
    have mc' : c ∈ xs := (List.mem_cons.mp mc).resolve_left (by omega)
    simp only [testSecond,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mb with rfl | hm
    · apply third_sound hs _ mc' hi size
      rw [adef,tdef]
      exact h.resolve_left (by omega)
    · exact ih hs ht hm mc'

private lemma first_sound {k z w : ℕ} (ok : first k z = true) (lo : z ≤ w) (hi : w < z+2^k)
    (good : allowed (2*w+1) = true) : testSecond (2*w+1) candidates = true := by
  induction k generalizing z with
  | zero =>
    have : w = z := by simp at hi; omega
    subst w
    simpa only [first,good,Bool.not_true,Bool.false_or] using ok
  | succ k ih =>
    rw [first,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    rcases lt_or_ge w (z+2^k) with h|h
    · exact ih ok.1 lo h
    · exact ih ok.2 h (by omega)

set_option maxHeartbeats 2500000 in
private lemma exception_test {a b c d x : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 227 ≤ a) (ah : a < 283) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 78287391*a*b*c*d < 10^21) (hb : 1101 ≤ b) (hx : x = 6 ∨ x = 18)
    (h₀ : 155886720*(a+1)*(b+1)*(c+1)*(d+1) = 2*(78287391*a*b*c*d)+x)
    (cert : first 5 113 = true) : False := by
  obtain ⟨y,hy,xy⟩ : ∃ y : ℕ, (y = 2 ∨ y = 6) ∧ x = 3*y := by
    rcases hx with rfl | rfl
    · exact ⟨2,Or.inl rfl,rfl⟩
    · exact ⟨6,Or.inr rfl,rfl⟩
  let M := 51962240*(a+1)*(b+1)*(c+1)*(d+1)
  have eq : M = 2*(26095797*a*b*c*d)+y := by
    apply Nat.mul_left_cancel (by decide : 0 < 3)
    unfold M
    rw [xy] at h₀
    convert h₀ using 1 <;> ring
  have mt : 9 ∣ 2*(26095797*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have good {p : ℕ} (pp : p.Prime) (ph : 227 ≤ p) (div : p+1 ∣ M) :
      p = 2*(p/2)+1 ∧ allowed p = true := by
    have odd := pp.eq_two_or_odd
    have hp : Nat.gcd p (Nat.factorial 100) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) 74347
    have h₁ := (Nat.gcd_dvd_left (p+1) 74347).trans div
    have h₂ : 74347 ∣ 2*(26095797*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) 74347 ∣ 1 := by
      have hm := Nat.dvd_gcd hd h₁
      rcases hy with rfl | rfl <;> exact hm
    have h₄ : (p+1)%9 ≠ 0 := by
      intro h
      have ho := (Nat.dvd_of_mod_eq_zero h).trans div
      omega
    exact ⟨by omega,by simp [allowed,hp,Nat.eq_one_of_dvd_one h₃,h₄]⟩
  have ha' : a+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _) _
  have hb' : b+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _
  have hc' : c+1 ∣ M := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  obtain ⟨ra,ga⟩ := good pa ha ha'
  obtain ⟨rb,gb⟩ := good pb (by omega) hb'
  obtain ⟨rc,gc⟩ := good pc (by omega) hc'
  have ch : c < 7155 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 78287391 ha) hb) low) (low.trans cd.le)) bound
    norm_num at h
  have bh : 78287391*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  have mb := candidate (by omega : 1101 ≤ b) (by omega) rb gb
  have mc := candidate (by omega : 1101 ≤ c) ch rc gc
  have ok := first_sound (w := a/2) cert (by omega) (by norm_num; omega) (by rwa [← ra])
  rw [← ra] at ok
  let T := 155886720*(a+1)*(b+1)
  let A := 156574782*a*b-T
  have hT : x < T := by
    unfold T
    nlinarith only [show x ≤ 18 by omega,Nat.zero_le a,Nat.zero_le b,Nat.zero_le (a*b)]
  have hA : A+T = 156574782*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at h₀
    by_contra! big
    nlinarith only [h₀,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + x = T*(c+d+1) := by
    change T*(c+1)*(d+1) = _ at h₀
    nlinarith only [h₀,congrArg (fun x => x*c*d) hA]
  have hi : A*c < 2*T := by
    by_contra! hn
    nlinarith only [exc,show 0 < x by omega,Nat.mul_le_mul_right d hn,Nat.mul_le_mul_left T cd]
  have lt : T < A*c := by
    by_contra! hn
    nlinarith only [exc,hT,Nat.mul_le_mul_right d hn,Nat.zero_le (T*c)]
  have lt' := lt.trans_le (Nat.mul_le_mul_left A cd.le)
  have size : 78287391*a*b*c^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ cd.le) bound
  have div : A*c-T ∣ T*T+A*(T-x) := by
    refine ⟨A*d-T,?_⟩
    have h₁ := congrArg (fun x => x * (A*d-T)) (Nat.sub_add_cancel lt.le)
    have h₂ := congrArg (fun x => x * (A*c)) (Nat.sub_add_cancel lt'.le)
    have h₃ := congrArg (fun x => x * T) (Nat.sub_add_cancel lt'.le)
    have h₄ := congrArg (fun x => x * A) (Nat.sub_add_cancel hT.le)
    nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x*A) exc]
  apply second_sound (T := T) (A := A) sorted ok mb mc ab bc bh rfl rfl hi size
  rcases hx with rfl | rfl
  · exact dvd_mul_of_dvd_left div _
  · exact dvd_mul_of_dvd_right div _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma impossible {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 227 ≤ a) (ah : a < 283) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 78287391*a*b*c*d < 10^21) (hw : Nat.Weird (78287391*a*b*c*d))
    (hb : 1101 ≤ b) (cert : first 5 113 = true) : False := by
  have fa := fresh pa (by omega)
  have fb : ¬ b ∣ 78287391*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ 78287391*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (fresh pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have fd : ¬ d ∣ 78287391*a*b*c := by
    rw [pd.dvd_mul,pd.dvd_mul,pd.dvd_mul]
    exact not_or_intro (not_or_intro (not_or_intro (fresh pd (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (by omega))) (Nat.not_dvd_of_pos_of_lt pb.pos (by omega)))
      (Nat.not_dvd_of_pos_of_lt pc.pos cd)
  have dh : d ≤ 220000 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 78287391 ha) hb) (hb.trans bc.le))) bound
    omega
  have d₀ : 7371 ∣ 78287391 := by decide
  have w₀ : Span 19 78287391 := by
    have i := start (by decide : 1 ≤ 2)
    have w := grow i (by decide) (by decide : 0 < 19) (by decide) (by decide) 1
    exact grow w (by decide) (by decide : 0 < 43) (by decide) (by decide) 1
  have d₁ := dvd_mul_of_dvd_left d₀ a
  have d₂ := dvd_mul_of_dvd_left d₁ b
  have d₃ := dvd_mul_of_dvd_left d₂ c
  have u₁ := Nat.le_mul_of_pos_right 78287391 pa.pos
  have u₂ := Nat.le_mul_of_pos_right (78287391*a) pb.pos
  have u₃ := Nat.le_mul_of_pos_right (78287391*a*b) pc.pos
  have va : Span 19 (78287391*a) := by simpa using grow w₀ d₀ pa.pos fa (by omega) 1
  have vb : Span 19 (78287391*a*b) := by simpa using grow va d₁ pb.pos fb (by omega) 1
  have vc : Span 19 (78287391*a*b*c) := by simpa using grow vb d₂ pc.pos fc (by omega) 1
  have vd : Span 19 (78287391*a*b*c*d) := by simpa using grow vc d₃ pd.pos fd (by omega) 1
  have total : (∑ i ∈ (78287391*a*b*c*d).properDivisors, i) + 78287391*a*b*c*d =
      155886720*(a+1)*(b+1)*(c+1)*(d+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime pd fd,append_prime pc fc,append_prime pb fb,append_prime pa fa,sum78287391]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : 155886720*(a+1)*(b+1)*(c+1)*(d+1) = 2*(78287391*a*b*c*d)+t := by omega
  have pos : 0 < 78287391*a*b*c*d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pa.pos) pb.pos) pc.pos) pd.pos
  have cap : 5*t ≤ 4*(78287391*a*b*c*d) := by
    have aux (x : ℕ) (hx : 227 ≤ x) : 19*(x+1) ≤ 20*x := by omega
    have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux a ha)
      (aux b (ha.trans ab.le))) (aux c (ha.trans (ab.trans bc).le)))
      (aux d (ha.trans (ab.trans (bc.trans cd)).le))
    nlinarith only [est,eq,Nat.zero_le (a*b*c*d)]
  apply contradict_weird hw pos he (by omega)
  by_cases big : 19 ≤ t
  · exact vd t big cap
  have gap : 6 ∣ t := by
      have h₁ : 6 ∣ 2*(78287391*a*b*c*d) := by
        apply Nat.mul_dvd_mul (dvd_refl 2) (show 3 ∣ 78287391*a*b*c*d from ?_)
        repeat apply dvd_mul_of_dvd_left
        decide
      apply (Nat.dvd_add_right h₁).mp
      rw [← eq]
      repeat apply dvd_mul_of_dvd_left
      decide
  by_cases heq : t = 12
  · rw [heq]
    apply enlarge _ (dvd_mul_of_dvd_left d₃ d)
    exact ⟨{3,9},by decide,by decide⟩
  exact (exception_test pa pb pc ha ah ab bc cd bound hb (by omega) eq cert).elim

private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))

private lemma powers {a b c d i j k l : ℕ} (ha : 227 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (vol : 679^4 ≤ a*b*c*d) (bound : 78287391*a^i*b^j*c^k*d^l < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have base {p e : ℕ} (hp : 227 ≤ p) (he : 0 < e) : p*227^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 78287391 (base ha hi)) (base (by omega : 227 ≤ b) hj))
    (base (by omega : 227 ≤ c) hk)) (base (by omega : 227 ≤ d) hl)) bound
  have eq : 78287391*(a*227^(i-1))*(b*227^(j-1))*(c*227^(k-1))*(d*227^(l-1)) =
      78287391*(a*b*c*d)*227^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  have sum : (i-1)+(j-1)+(k-1)+(l-1) < 1 := by
    by_contra! hlower
    have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 78287391 vol)
      (Nat.pow_le_pow_right (by decide : 0 < 227) hlower)) h
    norm_num at h'
  omega

private lemma end43 {q r s t k l m o : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (qr : q < r) (rs : r < s) (st : s < t) (small : q < 283)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : 155886720*(q+1)*(r+1)*(s+1) < 2*78287391*q*r*s)
    (size : 78287391*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (78287391*q^k*r^l*s^m*t^o)) (cert : first 5 113 = true) : False := by
  have two := drop sub
  have one := drop two
  have hq : 227 ≤ q := by omega
  have hr : 1101 ≤ r := by
    by_contra! low
    have est := Nat.mul_le_mul (show 283*q ≤ 282*(q+1) by omega) (show 1101*r ≤ 1100*(r+1) by omega)
    nlinarith only [est,two,Nat.zero_le (q*r)]
  have vol := volume (L := 679) qp rp sp qr rs st sub (by decide) (by decide)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := powers hq qr rs st hk hl hm ho vol size
  simp only [pow_one] at size hw
  exact impossible qp rp sp tp hq small qr rs st size hw hr cert

set_option maxHeartbeats 2600000 in
private lemma finish {p q r s t f i j u k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 21 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (ph : p < 45) (avoid : f = 1 → i = 2 → p = 43 → q < 283)
    (size : 81*7^f*13^i*19^j*p^u*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (81*7^f*13^i*19^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*19^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient)
    (cert : first 5 113 = true) : False := by
  have p0 := pp.pos
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have pos : 0 < 81*7^f*13^i*19^j*p^u*q^k*r^l*s^m*t^o := by positivity
  have dv {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :
      81*7^g*13^v*19^w*p^z*q*r*s*t ∣ 81*7^f*13^i*19^j*p^u*q^k*r^l*s^m*t^o := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
        (Nat.pow_dvd_pow 7 hg)) (Nat.pow_dvd_pow 13 hv)) (Nat.pow_dvd_pow 19 hw))
        (Nat.pow_dvd_pow p hz)) (one hk)) (one hl)) (one hm)) (one ho)
  have h1 : 1 ≤ u := hu
  have small {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    pref pp hp pos prim (dv hg hv hw hz) (by omega)
  have lower : 31 ≤ p := by
    have h := small hf hi hj h1
    change 271040*(1+p^1) < 280098*p^1 at h
    rw [pow_one] at h
    have h30 : 30 ≤ p := by omega
    exact lt_of_le_of_ne h30 (fun he => (by decide : ¬Nat.Prime 30) (he.symm ▸ pp))
  have hf1 : f = 1 := by
    by_contra! h
    have h' := small (by omega : 2 ≤ f) hi hj h1
    change 1931160*(1+p^1) < 1960686*p^1 at h'
    rw [pow_one] at h'
    omega
  have regularCase (m : i = 1 ∨ i = 3 ∨ p = 41 ∧ u = 1) : False := by
    subst f
    exact general pp qp rp sp tp lower ph pq qr rs st hi hj hu hk hl hm ho m size hw prim
  have ql : p < q := by omega
  have rl : q < r := by omega
  have sl : r < s := by omega
  have tl : s < t := by omega
  have sub {v w z : ℕ} (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    prefix3 pp qp rp sp hp ql rl sl tl pos prim (dv hf hv hw hz)
  have fits {v w z : ℕ} (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    lt_of_le_of_lt (Nat.le_of_dvd pos (dv hf hv hw hz)) size
  by_cases h : i = 1
  · exact regularCase (Or.inl h)
  have hi2 : 2 ≤ i := by omega
  have h2 := small hf hi2 hj h1
  change 3542880*(1+p^1) < 3641274*p^1 at h2
  rw [pow_one] at h2
  have pc : p = 37 ∨ p = 41 ∨ p = 43 := by
    have check : ∀ p : Fin 45, 37 ≤ p.val → p.val.Prime → p.val = 37 ∨ p.val = 41 ∨ p.val = 43 := by decide
    exact check ⟨p,ph⟩ (show 37 ≤ p by omega) pp
  rcases pc with rfl | rfl | rfl
  · exact excessVolume (S := 134629440) (F := 67363569) (L := 4134) qp rp sp rl sl tl
      (sub (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (fits (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (by decide) (by decide) (by decide)
  · by_cases h' : u = 1
    · exact regularCase (Or.inr (Or.inr ⟨rfl,h'⟩))
    exact excessVolume (S := 6104382240) (F := 3060490797) (L := 1103) qp rp sp rl sl tl
      (sub (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
      (fits (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
      (by decide) (by decide) (by decide)
  by_cases h3 : i = 3
  · exact regularCase (Or.inr (Or.inl h3))
  by_cases hi' : i = 2
  · by_cases hj' : j = 1
    · by_cases hu' : u = 1
      · have xx := avoid hf1 hi' rfl
        subst f i j u
        exact end43 qp rp sp tp rl sl tl xx hk hl hm ho (sub hi2 hj h1) size hw cert
      exact excessVolume (S := 6706671840) (F := 3366357813) (L := 772) qp rp sp rl sl tl
        (sub (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
        (fits (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
        (by decide) (by decide) (by decide)
    exact excessVolume (S := 2969642016) (F := 1487460429) (L := 1687) qp rp sp rl sl tl
      (sub (by omega : 2 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
      (fits (by omega : 2 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
      (by decide) (by decide) (by decide)
  exact excessVolume (S := 26356781440) (F := 13230569079) (L := 757) qp rp sp rl sl tl
    (sub (by omega : 4 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
    (fits (by omega : 4 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
    (by decide) (by decide) (by decide)

private lemma combine {k z : ℕ} (left : first k z = true) (right : first k (z+2^k) = true) :
    first (k+1) z = true := by
  rw [first,left,right]; rfl

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 6000 in
private lemma rows : first 5 113 = true := by
  have h0 : first 4 113 = true := by decide +kernel
  have h1 : first 2 129 = true := by decide +kernel
  have h2 : first 1 133 = true := by decide +kernel
  have h3 : first 1 135 = true := by decide +kernel
  have h4 : first 1 137 = true := by decide +kernel
  have h5 : first 1 139 = true := by decide +kernel
  have h6 : first 2 141 = true := by decide +kernel
  exact combine h0 (combine (combine h1 (combine h2 h3)) (combine (combine h4 h5) h6))

end Small45

open Small45 in
set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨h45,h43⟩ xs ys ⟨hxs,hys,hlen⟩ hall
  obtain ⟨⟨p,u⟩,zs,rfl,h4⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,k⟩,⟨r,l⟩,⟨s,m⟩,⟨t,o⟩,rfl⟩ := List.length_eq_four.mp h4
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,p2,pp,po,hu,pq,q2,qp,qo,hk,qr,r2,rp,ro,hl,rs,s2,sp,so,hm,st,t2,tp,to',ho⟩ := hys
  by_cases big : 45 ≤ p
  · exact h45 xs [(p,u),(q,k),(r,l),(s,m),(t,o)]
      ⟨hxs,by simp only [List.foldr,and_true]; exact ⟨big,p2,pp,po,hu,pq,q2,qp,qo,hk,qr,r2,rp,ro,hl,rs,s2,sp,so,hm,st,t2,tp,to',ho⟩,rfl⟩ hall
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,f⟩,_,⟨_,rfl,hf,_⟩,
    ⟨⟨y,i⟩,_,⟨_,rfl,hi,_⟩,⟨⟨z,j⟩,_,⟨_,rfl,hj,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  change 1 ≤ f at hf
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  by_cases use43 : f = 1 ∧ i = 2 ∧ p = 43 ∧ 283 ≤ q
  · obtain ⟨rfl,rfl,rfl,hq⟩ := use43
    refine h43 [(3,4),(7,1),(13,2),(19,j),(43,u)] [(q,k),(r,l),(s,m),(t,o)] ⟨?_,?_,rfl⟩ hall
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,by decide,⟨(7,1),_,by decide,⟨(13,2),_,by decide,
        ⟨(19,j),_,⟨(by decide : Nat.Prime 19),rfl,hj,by simp⟩,⟨(43,u),_,⟨pp,rfl,hu,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr,and_true]
      exact ⟨hq,q2,qp,qo,hk,qr,r2,rp,ro,hl,rs,s2,sp,so,hm,st,t2,tp,to',ho⟩
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  intro size hw prim
  exact finish pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (by omega)
    (by intro h1 h2 h3; exact lt_of_not_ge (fun h4 => use43 ⟨h1,h2,h3,h4⟩)) size hw prim rows
