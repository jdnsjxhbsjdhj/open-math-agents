import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! Lift the divisor-sum interval above 19 from 7371. The sum 18 is
1 + 17. Volume bounds for the final five primes reduce the only possible
small excess, 6, to the prefix 3⁴·7·13²·17². Two harmonic mean bounds
force the last five primes to occur once, contradicting the excess
identity modulo nine. -/
namespace Fixed17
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

private lemma final_digit {F t o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F) (large : 2000 ≤ F)
    (_hk : 2 ≤ K) (d17 : 17 ∣ F) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F) (tp : t.Prime) (fresh : ¬t ∣ F) (ht : 27 ≤ t) (ho : 0 < o)
    (room : 14 ≤ K ∨ 5*(3*t+19) ≤ 4*F)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 18 →
      2*(F*t^o)+x = sigma 1 F*weight t o → False)
    (hw : Nat.Weird (F*t^o)) (prim : ∀ d ∈ (F*t^o).properDivisors, d.Deficient) : False := by
  have pos := Nat.mul_pos (show 0 < F by omega) (pow_pos tp.pos o)
  have dep := proper_bound pos prim (show 0 < F by omega)
    (tp.one_lt.trans_le (Nat.le_self_pow ho.ne' t)) (dvd_refl _)
  have gap : sigma 1 F + K ≤ 2*F := by
    have gd : K ∣ 2*F-sigma 1 F := Nat.dvd_sub two multiple
    have ge := Nat.le_of_dvd (Nat.sub_pos_of_lt dep) gd
    omega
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
  have aux (gap : sigma 1 F + 14 ≤ 2*F) : 5*(3*t+19) ≤ 4*F := by
    have h : 2*F*(t-1) < sigma 1 F*t := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (t^o))
      rw [mul_right_comm,mul_assoc (sigma 1 F)]
      exact (Nat.mul_lt_mul_of_pos_right ab (by omega : 0 < t-1)).trans_le (by rwa [eq] at frac)
    rw [Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t gap
    rw [add_mul] at h'
    omega
  have carry := room.elim (fun _ => aux (by omega)) id
  have cap : 5*x ≤ 4*(F*t^o) := by
    have hi := frac.trans (Nat.mul_le_mul_right _ dep.le)
    rw [add_mul,mul_right_comm (2*F),← mul_assoc (2*F) t] at hi
    have div : 5 ≤ t-1 := by omega
    have le := Nat.mul_le_mul_left x div
    rw [Nat.mul_sub,mul_one,Nat.sub_mul] at hi
    rw [mul_assoc 2 F (t^o)] at hi
    clear * - hi le
    omega
  have g : K ∣ x := (Nat.dvd_add_right (dvd_mul_of_dvd_left two (t^o))).mp
    (eq.symm ▸ dvd_mul_of_dvd_left multiple (weight t o))
  by_cases hx : 19 ≤ x
  · exact contradict_weird hw pos he (by omega) (grow seed dv tp.pos fresh carry o x hx cap)
  have lift : 7371 ∣ F*t^o := dvd_mul_of_dvd_left dv _
  by_cases h₁ : x = 12
  · apply contradict_weird hw pos he (by omega)
    rw [h₁]
    exact enlarge ⟨{3,9},by decide,by decide⟩ lift
  by_cases h₂ : x = 14
  · apply contradict_weird hw pos he (by omega)
    rw [h₂]
    exact enlarge ⟨{1,13},by decide,by decide⟩ lift
  by_cases h₃ : x = 18
  · apply contradict_weird hw pos he (by omega)
    rw [h₃]
    exact enlarge ⟨{1,17},by decide,by decide⟩ (dvd_mul_of_dvd_left d17 _)
  exact exclude x (by omega) (by omega) g h₁ h₂ h₃ (by rw [← mul_assoc]; exact eq)

private lemma regular {F q r s t k l m o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F)
    (large : 2380833 ≤ F) (hk₀ : 2 ≤ K) (d17 : 17 ∣ F) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F)
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (fq : ¬q ∣ F) (fr : ¬r ∣ F) (fs : ¬s ∣ F) (ft : ¬t ∣ F)
    (hq : 21 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (room : 14 ≤ K ∨ 47 ≤ q)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 18 →
       sigma 1 F*weight q k*weight r l*weight s m*weight t o =
       2*(F*q^k*r^l*s^m*t^o)+x → False)
    (size : F*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (F*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (F*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have u : s < 1100000 := by
    by_contra! hs
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (hq.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 23 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      (hs.trans (Nat.le_self_pow hm.ne' _))) ((by omega : 1100000 ≤ t).trans (Nat.le_self_pow ho.ne' _))) size
    norm_num at z
  have w : q < 500000 := by
    by_contra! h
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (h.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 500000 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      ((by omega : 500000 ≤ s).trans (Nat.le_self_pow hm.ne' _))) (Nat.le_self_pow ho.ne' _)) size
    norm_num at z
    omega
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
  have ab := Nat.mul_le_mul large (hq.trans (Nat.le_self_pow hk.ne' q))
  have wq := grow seed dv qp.pos fq (by omega) k
  have wr := grow wq d₁ rp.pos fq' (by omega) l
  have ws := grow wr d₂ sp.pos fs' (by omega) m
  refine final_digit ws d₃ (by omega) hk₀ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d17 _) _) _) ?_ ?_ tp ft' (by omega) ho ?_ ?_ hw prim
  · rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left two _) _) _
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left multiple _) _) _
  · rcases room with h|h
    · exact Or.inl h
    right
    have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (h.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 49 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      ((by omega : 51 ≤ s).trans (Nat.le_self_pow hm.ne' _))
    have u := lt_of_le_of_lt (Nat.mul_le_mul lo (Nat.le_self_pow ho.ne' _)) size
    omega
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact fun x b c d e f g h => exclude x b c d e f g h.symm

private lemma start {i : ℕ} (hi : 1 ≤ i) : Span 19 (567*13^i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,pow_one,← mul_assoc]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digit _

private lemma sigBase {f i j p u : ℕ} (pp : p.Prime) (hp : 19 ≤ p) :
    sigma 1 (81*7^f*13^i*17^j*p^u) = 121*weight 7 f*weight 13 i*weight 17 j*weight p u := by
  have free {d : ℕ} (dp : d.Prime) (dh : 7 ≤ d) : ¬ d ∣ 81 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
  have fp : ¬p ∣ 81*7^f*13^i*17^j := prime_step pp (prime_step pp
    (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have f17 : ¬17 ∣ 81*7^f*13^i := prime_step (by decide : Nat.Prime 17)
    (prime_step (by decide : Nat.Prime 17) (by decide : ¬17 ∣ 81) (by decide) (by decide)) (by decide) (by decide)
  have f13 : ¬13 ∣ 81*7^f := prime_step (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
  have sg : sigma 1 81 = 121 := by
    rw [show 81 = 3^4 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [sigma_step pp fp,sigma_step (by decide : Nat.Prime 17) f17,
    sigma_step (by decide : Nat.Prime 13) f13,sigma_step (by decide : Nat.Prime 7) (by decide),sg]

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

private lemma product_bound {p q r s B S L : ℕ}
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) (pos : 0 < p*q*r*s) :
    L^4 ≤ p*q*r*s := by
  let A := p*q*r+p*q*s+p*r*s+q*r*s
  let U := p*q*r*s
  have h : S*A < (2*B-S)*U := by
    have h₁ : S*(U+A) ≤ S*(p+1)*(q+1)*(r+1)*(s+1) := by
      rw [show S*(p+1)*(q+1)*(r+1)*(s+1) =
        S*((U+A)+(p*q+p*r+p*s+q*r+q*s+r*s+p+q+r+s+1)) by unfold U A; ring]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    have h₂ := h₁.trans_lt hd
    rw [mul_add] at h₂
    rw [Nat.sub_mul]
    have hu : 2*B*U = 2*B*p*q*r*s := by simp only [U,mul_assoc]
    omega
  have ha : 4^4*U^3 ≤ A^4 := by
    simpa only [pow_succ,pow_zero,mul_one,mul_assoc,mul_left_comm,mul_comm,U,A]
      using amgm4 (p*q*r) (p*q*s) (p*r*s) (q*r*s)
  have vd : 0 < 2*B-S := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) h)
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (pow_pos vd 4) (pow_pos pos 3))
  calc
    _ = ((2*B-S)*L)^4 * U^3 := by unfold U; ring
    _ ≤ (4*S)^4 * U^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left coef _)
    _ = S^4 * (4^4*U^3) := by ring
    _ ≤ S^4 * A^4 := Nat.mul_le_mul_left _ ha
    _ = (S*A)^4 := by ring
    _ ≤ ((2*B-S)*U)^4 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold U; ring

private lemma prefix3 {n a b c d f i j u p : ℕ} (pp : p.Prime)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hp : 19 ≤ p) (ha : p < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (dv : 81*7^f*13^i*17^j*p^u*a*b*c*d ∣ n) :
    121*weight 7 f*weight 13 i*weight 17 j*weight p u*(a+1)*(b+1)*(c+1) <
      162*7^f*13^i*17^j*p^u*a*b*c := by
  let F := 81*7^f*13^i*17^j*p^u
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

private lemma smallDigit (t : ℕ) : ∃ d ≤ 31, d%7 = t%7 ∧ Rep 81 d := by
  let ds : List ℕ := [1,3,9]
  have cert : ∀ i : Fin 7, ∃ v : Fin 32, v.val%7 = i.val ∧ reachable ds v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%7,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ds, i ∣ 81 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := ds) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

set_option maxHeartbeats 1000000 in
private lemma general {f i j u p q r s t k l m o K : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 19 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (room : 14 ≤ K ∨ 47 ≤ q) (wide : 2 ≤ K) (two : K ∣ 2*(81*7^f*13^i*17^j))
    (multiple : K ∣ 121*weight 7 f*weight 13 i*weight 17 j)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 → x ≠ 18 →
      121*weight 7 f*weight 13 i*weight 17 j*weight p u*weight q k*weight r l*weight s m*weight t o =
       2*(81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o)+x → False)
    (size : 81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have initial : Span 19 (81*7^f*13^i) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f by omega)
    have base := start hi
    have h := repeat_power base (by decide : 0 < 7) (by decide : ¬7 ∣ 81)
      (dvd_mul_of_dvd_left (by decide : 81 ∣ 567) _) (by
        have z := Nat.mul_le_mul_left 567 (Nat.le_self_pow (show 0 < i from hi).ne' 13)
        omega) smallDigit a
    rw [ha,pow_add,pow_one,← mul_assoc,mul_right_comm (81*7)]
    exact h
  have d₁ : 7371 ∣ 81*7^f*13^i := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_refl 81) (Nat.pow_dvd_pow 7 (show 1 ≤ f by omega))) (Nat.pow_dvd_pow 13 hi)
  have d₂ := dvd_mul_of_dvd_left d₁ (17^j)
  have d₃ := dvd_mul_of_dvd_left d₂ (p^u)
  have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.le_self_pow (show 0 < f by omega).ne' 7))
    (Nat.le_self_pow (show 0 < i from hi).ne' 13)
  have mid := Nat.mul_le_mul lo (Nat.le_self_pow (show 0 < j from hj).ne' 17)
  have large := Nat.mul_le_mul mid (hp.trans (Nat.le_self_pow hu.ne' p))
  have pu : p < 10000 := by
    by_contra! h
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul mid (h.trans (Nat.le_self_pow hu.ne' p)))
      ((by omega : 10000 ≤ q).trans (Nat.le_self_pow hk.ne' q)))
      ((by omega : 10000 ≤ r).trans (Nat.le_self_pow hl.ne' r)))
      ((by omega : 10000 ≤ s).trans (Nat.le_self_pow hm.ne' s)))
      ((by omega : 10000 ≤ t).trans (Nat.le_self_pow ho.ne' t))) size
    norm_num at z
  have free {p : ℕ} (pp : p.Prime) (hp : 17 ≤ p) : ¬p ∣ 81*7^f*13^i := by
    apply prime_step pp _ (by decide) (by omega)
    apply prime_step pp _ (by decide) (by omega)
    exact fun he => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
      (pp.dvd_of_dvd_pow (show p ∣ 3^4 from he))
  have f17 := free (by decide : Nat.Prime 17) le_rfl
  have fp : ¬p ∣ 81*7^f*13^i*17^j := prime_step pp (free pp (by omega)) (by decide) (by omega)
  have next {b : ℕ} (bp : b.Prime) (hb : p < b) : ¬b ∣ 81*7^f*13^i*17^j*p^u :=
    prime_step bp (prime_step bp (free bp (by omega)) (by decide) (by omega)) pp.pos hb
  have w₁ := grow initial d₁ (by decide) f17 (by omega) j
  have w₂ := grow w₁ d₂ pp.pos fp (by omega) u
  have eq := sigBase (f := f) (i := i) (j := j) (u := u) pp (by omega)
  have d17 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 17 ∣ 17^j by simpa only [pow_one] using Nat.pow_dvd_pow 17 hj) (81*7^f*13^i)) (p^u)
  refine regular w₂ d₃ (by omega) (by omega : 2 ≤ K) d17 (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left two _)
    (by rw [eq]; exact dvd_mul_of_dvd_left multiple _) qp rp sp tp
    (next qp (by omega)) (next rp (by omega)) (next sp (by omega)) (next tp (by omega))
    (by omega) qr rs st hk hl hm ho room ?_ size hw prim
  rw [eq]
  exact exclude

private lemma volume {p q r s t B S L : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (coef : (2*B-S)*L ≤ 4*S) : L^4 ≤ p*q*r*s ∧ L^5 ≤ p*q*r*s*t := by
  have bound := product_bound hd coef (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pp.pos qp.pos) rp.pos) sp.pos)
  have lt : L ≤ t := by
    by_contra! ht
    have small : p*q*r*s ≤ t^4 := by
      simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (by omega : p ≤ t) (by omega : q ≤ t)) (by omega : r ≤ t)) (by omega : s ≤ t)
    exact (Nat.pow_lt_pow_left ht (by decide : 4 ≠ 0)).not_ge (bound.trans small)
  exact ⟨bound,by rw [pow_succ]; exact Nat.mul_le_mul bound lt⟩

private lemma forbid {p q r s t B S L : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hd : S*(p+1)*(q+1)*(r+1)*(s+1) < 2*B*p*q*r*s)
    (size : B*p*q*r*s*t < 10^21)
    (coef : (2*B-S)*L ≤ 4*S) (limit : 10^21 ≤ B*L^5) : False := by
  have z := limit.trans (Nat.mul_le_mul_left B (volume pp qp rp sp pq qr rs st hd coef).2)
  exact size.not_ge (by simpa only [← mul_assoc] using z)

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
private lemma volume3 {a b c d F S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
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

private lemma count {a b c d w i j k l u F L Q : ℕ} (pos : 0 < Q) (limit : 10^21 ≤ F*L^5*Q^1)
    (ha : Q ≤ a) (ab : a < b) (bc : b < c) (cd : c < d) (dw : d < w)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hu : 0 < u)
    (vol : L^5 ≤ a*b*c*d*w) (bound : F*a^i*b^j*c^k*d^l*w^u < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 ∧ u = 1 := by
  have base {p e : ℕ} (hp : Q ≤ p) (he : 0 < e) : p*Q^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left F (base ha hi)) (base (by omega : Q ≤ b) hj))
    (base (by omega : Q ≤ c) hk)) (base (by omega : Q ≤ d) hl)) (base (by omega : Q ≤ w) hu)) bound
  have eq : F*(a*Q^(i-1))*(b*Q^(j-1))*(c*Q^(k-1))*(d*Q^(l-1))*(w*Q^(u-1)) =
      F*(a*b*c*d*w)*Q^((i-1)+(j-1)+(k-1)+(l-1)+(u-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  by_contra! hnot
  have hlower : 1 ≤ (i-1)+(j-1)+(k-1)+(l-1)+(u-1) := by omega
  have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left F vol)
    (Nat.pow_le_pow_right pos hlower)) h
  exact limit.not_gt (by simpa using h')

private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))

private lemma next_mod {a b p : ℕ} (pp : p.Prime) (hp : 19 ≤ p)
    (h : a%9 = 0 ∨ a%9 = b%9) (hb : b%3 = 0) :
    (a*(p+1))%9 = 0 ∨ (a*(p+1))%9 = (b*2)%9 := by
  have nz : p%3 ≠ 0 := by
    intro z
    have h := (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero z : 3 ∣ p)
    omega
  have table : ∀ x y z : Fin 9, (x.val = 0 ∨ x.val = y.val) → y.val%3 = 0 → z.val%3 ≠ 0 →
      (x.val*(z.val+1))%9 = 0 ∨ (x.val*(z.val+1))%9 = (y.val*2)%9 := by decide +kernel
  have t := table ⟨a%9,by omega⟩ ⟨b%9,by omega⟩ ⟨p%9,by omega⟩ h
    (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using hb)
    (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using nz)
  have he : (a%9*(p%9+1))%9 = (a*(p+1))%9 := by
    rw [Nat.mod_mul_mod, Nat.mul_mod, Nat.mod_add_mod, ← Nat.mul_mod]
  simpa only [he,Nat.mod_mul_mod] using t

private lemma six {p q r s t u k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 19 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hu : 0 < u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (hd : 54383208*(p+1)*(q+1)*(r+1)*(s+1) < 2*27692847*p*q*r*s)
    (size : 27692847*p^u*q^k*r^l*s^m*t^o < 10^21)
    (eq : 54383208*weight p u*weight q k*weight r l*weight s m*weight t o =
        2*(27692847*p^u*q^k*r^l*s^m*t^o)+6) : False := by
  have lo : 55 ≤ p := by have := drop (drop (drop hd)); omega
  have ord₁ : p < q := by omega
  have ord₂ : q < r := by omega
  have ord₃ : r < s := by omega
  have ord₄ : s < t := by omega
  have ones : u = 1 ∧ k = 1 ∧ l = 1 ∧ m = 1 ∧ o = 1 := by
    by_cases h : 77 ≤ p
    · have vb := volume (L := 216) pp qp rp sp pq qr rs st hd (by decide)
      exact count (by decide) (by decide) h ord₁ ord₂ ord₃ ord₄ hu hk hl hm ho vb.2 size
    have co : 500*(2*(27692847*p)) ≤ (500+3)*(54383208*(p+1)) := by omega
    have h₄ := volume3 qp rp sp ord₂ ord₃ ord₄ (by rwa [← mul_assoc 2]) (by decide) co
    have v : 300^5 ≤ p*q*r*s*t := by
      rw [mul_assoc p q,mul_assoc p,mul_assoc p]
      exact le_trans (by decide : 300^5 ≤ 55*500^4) (Nat.mul_le_mul lo h₄)
    exact count (by decide) (by decide) lo ord₁ ord₂ ord₃ ord₄ hu hk hl hm ho v size
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ones
  simp only [weight,Nat.reduceAdd,one_mul,pow_one,add_comm 1] at eq
  have h₁ := next_mod (a := 54383208) (b := 6) pp hp (by decide) (by decide)
  have h₂ := next_mod qp (by omega) h₁ (by decide)
  have h₃ := next_mod rp (by omega) h₂ (by decide)
  have h₄ := next_mod sp (by omega) h₃ (by decide)
  have h₅ := next_mod tp (by omega) h₄ (by decide)
  rw [eq] at h₅
  simp only [← mul_assoc] at h₅
  have d : 9 ∣ 2*27692847*p*q*r*s*t := by
    iterate 5 apply dvd_mul_of_dvd_left
    decide
  omega

set_option maxHeartbeats 1800000 in
private lemma finish {f i j u p q r s t k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 19 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have p0 := pp.pos
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have pos : 0 < 81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o := by positivity
  have dv {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      81*7^g*13^v*17^w*p^1*q*r*s*t ∣ 81*7^f*13^i*17^j*p^u*q^k*r^l*s^m*t^o := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
        (Nat.pow_dvd_pow 7 hg)) (Nat.pow_dvd_pow 13 hv)) (Nat.pow_dvd_pow 17 hw))
        (Nat.pow_dvd_pow p hu)) (one hk)) (one hl)) (one hm)) (one ho)
  have sub {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      121*weight 7 g*weight 13 v*weight 17 w*(p+1)*(q+1)*(r+1)*(s+1) <
        2*(81*7^g*13^v*17^w)*p*q*r*s := by
    have z := prefix3 pp qp rp sp (by omega) (by omega) (by omega) (by omega) (by omega)
      pos prim (dv hg hv hw)
    simpa only [weight,Nat.reduceAdd,pow_one,add_comm 1,← mul_assoc,show 2*81 = 162 by decide] using z
  have fits {g v w : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) :
      81*7^g*13^v*17^w*p*q*r*s*t < 10^21 := by
    simpa only [pow_one] using lt_of_le_of_lt (Nat.le_of_dvd pos (dv hg hv hw)) size
  by_cases big : 6 ≤ i
  · exact forbid (S := 91110845232) (B := 46525611951) (L := 187) pp qp rp sp pq qr rs st
      (sub (v := 6) (w := 1) (g := 1) (by omega) (by omega) (by omega))
      (fits (v := 6) (w := 1) (g := 1) (by omega) (by omega) (by omega)) (by decide) (by decide)
  by_cases h : i = 1 ∨ i = 3 ∨ i = 5
  · refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 14) (Or.inl (by decide))
      (by decide) ?_ ?_ ?_ size hw prim
    · rw [← mul_assoc,← mul_assoc]
      iterate 2 apply dvd_mul_of_dvd_left
      rw [← mul_assoc]
      exact Nat.mul_dvd_mul (dvd_mul_right 2 81) (dvd_pow_self 7 (by omega))
    · apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_right
      rcases h with rfl|rfl|rfl <;> decide
    · intro x hx xb dv n r w
      omega
  by_cases more : 2 ≤ f
  · exact forbid (S := 22718718) (B := 11402937) (L := 1042) pp qp rp sp pq qr rs st
      (sub (v := 2) (w := 1) (g := 2) (by omega) (by omega) (by omega))
      (fits (v := 2) (w := 1) (g := 2) (by omega) (by omega) (by omega)) (by decide) (by decide)
  by_cases extra : 4 ≤ j
  · exact forbid (S := 15719935704) (B := 8003232783) (L := 219) pp qp rp sp pq qr rs st
      (sub (v := 2) (w := 4) (g := 1) (by omega) (by omega) (by omega))
      (fits (v := 2) (w := 4) (g := 1) (by omega) (by omega) (by omega)) (by decide) (by decide)
  by_cases many : 4 ≤ i ∧ 2 ≤ j
  · exact forbid (S := 9194922616) (B := 4680091143) (L := 222) pp qp rp sp pq qr rs st
      (sub (v := 4) (w := 2) (g := 1) (by omega) (by omega) (by omega))
      (fits (v := 4) (w := 2) (g := 1) (by omega) (by omega) (by omega)) (by decide) (by decide)
  have one : f = 1 := by omega
  subst f
  by_cases even : i = 2 ∧ j = 2
  · obtain ⟨rfl,rfl⟩ := even
    have hs : 54383208*(p+1)*(q+1)*(r+1)*(s+1) < 2*27692847*p*q*r*s := sub le_rfl le_rfl le_rfl
    have h55 := drop (drop (drop hs))
    refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 6)
      (Or.inr (by omega)) (by decide) (by decide) (by decide) ?_ size hw prim
    intro x hx xb dx n r w eq
    have he : x = 6 := by omega
    subst x
    exact six pp qp rp sp tp hp pq qr rs st hu hk hl hm ho hs size eq
  have left : (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 1) := by omega
  refine general pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (K := 18)
    (Or.inl (by decide)) (by decide) ?_ ?_ ?_ size hw prim
  · rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · intro x hx xb dx n r w
    omega

end Fixed17

open Fixed17 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  rintro xs ys ⟨hxs,hys,hlen⟩ _
  obtain ⟨⟨p,u⟩,ys₄,rfl,h₄⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,k⟩,⟨r,l⟩,⟨s,m⟩,⟨t,o⟩,rfl⟩ := List.length_eq_four.mp h₄
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,_,pp,_,hu,pq,_,qp,_,hk,qr,_,rp,_,hl,rs,_,sp,_,hm,st,_,tp,_,ho⟩ := hys
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,f⟩,_,⟨_,rfl,hf,_⟩,
    ⟨⟨y,i⟩,_,⟨_,rfl,hi,_⟩,⟨⟨z,j⟩,_,⟨_,rfl,hj,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  exact finish pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho
