import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

-- Credit: @para1lel
/-! Apply the supplied closures at 39, 111 and 333. For the remaining primes
   29, 31, 37, a repeated 7 makes the prefix abundant. When 13 occurs once
   or three times, represent the excess using its divisibility by fourteen.
   Otherwise use strict deficiency through the penultimate prime and AM–GM
   to limit the exponents. For the two residual squarefree tails, check the
   factored equation in the last pair of primes. -/
namespace Cutoff25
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
    (hk : 6 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F) (tp : t.Prime) (fresh : ¬t ∣ F) (ht : 31 ≤ t) (ho : 0 < o)
    (room : 14 ≤ K ∨ 5*(3*t+19) ≤ 4*F)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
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
  exact exclude x (by omega) (by omega) g h₁ h₂ (by rw [← mul_assoc]; exact eq)

private lemma regular {F q r s t k l m o K : ℕ} (seed : Span 19 F) (dv : 7371 ∣ F)
    (large : 4916457 ≤ F) (hk₀ : 6 ≤ K) (two : K ∣ 2*F) (multiple : K ∣ sigma 1 F)
    (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (fq : ¬q ∣ F) (fr : ¬r ∣ F) (fs : ¬s ∣ F) (ft : ¬t ∣ F)
    (hq : 31 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (room : 14 ≤ K ∨ 111 ≤ q)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
       sigma 1 F*weight q k*weight r l*weight s m*weight t o =
       2*(F*q^k*r^l*s^m*t^o)+x → False)
    (size : F*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (F*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (F*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have u : s < 500000 := by
    by_contra! hs
    have z := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (hq.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 33 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      (hs.trans (Nat.le_self_pow hm.ne' _))) ((by omega : 500000 ≤ t).trans (Nat.le_self_pow ho.ne' _))) size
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
  refine final_digit ws d₃ (by omega) hk₀ ?_ ?_ tp ft' (by omega) ho ?_ ?_ hw prim
  · rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left two _) _) _
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left multiple _) _) _
  · rcases room with h|h
    · exact Or.inl h
    right
    have lo := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul large
      (h.trans (Nat.le_self_pow hk.ne' _))) ((by omega : 111 ≤ r).trans (Nat.le_self_pow hl.ne' _)))
      ((by omega : 111 ≤ s).trans (Nat.le_self_pow hm.ne' _))
    have u := lt_of_le_of_lt (Nat.mul_le_mul lo (Nat.le_self_pow ho.ne' _)) size
    omega
  · rw [sigma_step sp fs',sigma_step rp fq',sigma_step qp fq]
    exact fun x b c d e f h => exclude x b c d e f h.symm

private lemma start {i : ℕ} (hi : 1 ≤ i) : Span 19 (567*13^i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,pow_one,← mul_assoc]
  exact repeat_power seed (by decide) (by decide) (by decide) (by decide) digit _

private lemma sigBase {f i j p u : ℕ} (pp : p.Prime) (hp : 25 ≤ p) :
    sigma 1 (81*7^f*13^i*23^j*p^u) = 121*weight 7 f*weight 13 i*weight 23 j*weight p u := by
  have free {d : ℕ} (dp : d.Prime) (dh : 7 ≤ d) : ¬ d ∣ 81 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
  have fp : ¬p ∣ 81*7^f*13^i*23^j := prime_step pp (prime_step pp
    (prime_step pp (free pp (by omega)) (by decide) (by omega)) (by decide) (by omega)) (by decide) (by omega)
  have f23 : ¬23 ∣ 81*7^f*13^i := prime_step (by decide : Nat.Prime 23)
    (prime_step (by decide : Nat.Prime 23) (by decide : ¬23 ∣ 81) (by decide) (by decide)) (by decide) (by decide)
  have f13 : ¬13 ∣ 81*7^f := prime_step (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
  have sg : sigma 1 81 = 121 := by
    rw [show 81 = 3^4 by decide,sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [sigma_step pp fp,sigma_step (by decide : Nat.Prime 23) f23,
    sigma_step (by decide : Nat.Prime 13) f13,sigma_step (by decide : Nat.Prime 7) (by decide),sg]

private lemma pref {n f i j p u a b c d : ℕ} (pp : p.Prime) (hp : 25 ≤ p)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (dv : 81*7^f*13^i*23^j*p^u*a*b*c*d ∣ n) (qa : 1 < a) :
    121*weight 7 f*weight 13 i*weight 23 j*weight p u < 162*7^f*13^i*23^j*p^u := by
  have p0 := pp.pos
  have sub := proper_bound (f := 81*7^f*13^i*23^j*p^u) pos prim (by positivity) qa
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
    (hp : 25 ≤ p) (ha : p < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (dv : 81*7^f*13^i*23^j*p^u*a*b*c*d ∣ n) :
    121*weight 7 f*weight 13 i*weight 23 j*weight p u*(a+1)*(b+1)*(c+1) <
      162*7^f*13^i*23^j*p^u*a*b*c := by
  let F := 81*7^f*13^i*23^j*p^u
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

set_option maxHeartbeats 400000 in
private lemma general {p q r s t i j u k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 29 ≤ p) (ph : p < 39) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    {K : ℕ} (hk₀ : 6 ≤ K) (two : K ∣ 2*(567*13^i*23^j*p^u))
    (multiple : K ∣ 121*weight 7 1*weight 13 i*weight 23 j*weight p u)
    (room : 14 ≤ K ∨ 111 ≤ q)
    (exclude : ∀ x : ℕ, 0 < x → x < 19 → K ∣ x → x ≠ 12 → x ≠ 14 →
      121*weight 7 1*weight 13 i*weight 23 j*weight p u*weight q k*weight r l*weight s m*weight t o =
       2*(567*13^i*23^j*p^u*q^k*r^l*s^m*t^o)+x → False)
    (size : 567*13^i*23^j*p^u*q^k*r^l*s^m*t^o < 10^21)
    (hw : Nat.Weird (567*13^i*23^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (567*13^i*23^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have d₁ : 7371 ∣ 567*13^i := mul_dvd_mul (dvd_refl 567) (Nat.pow_dvd_pow 13 hi)
  have d₂ := dvd_mul_of_dvd_left d₁ (23^j)
  have d₃ := dvd_mul_of_dvd_left d₂ (p^u)
  have large := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 567 (Nat.le_self_pow (show 0 < i from hi).ne' 13)) (Nat.le_self_pow (show 0 < j from hj).ne' 23))
    (hp.trans (Nat.le_self_pow hu.ne' p))
  have size₁ := Nat.mul_le_mul_left 567 (Nat.le_self_pow (show 0 < i from hi).ne' 13)
  have size₂ := Nat.le_mul_of_pos_right (567*13^i) (pow_pos (by decide : 0 < 23) j)
  have nd {d : ℕ} (dp : d.Prime) (dh : 23 ≤ d) : ¬ d ∣ 567*13^i := by
    apply prime_step dp _ (by decide : 0 < 13) (by omega)
    change ¬ d ∣ 81*7
    rw [dp.dvd_mul]
    intro h
    rcases h with h|h
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega)
        (dp.dvd_of_dvd_pow (show d ∣ 3^4 from h))
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  have fp : ¬ p ∣ 567*13^i*23^j := prime_step pp (nd pp (by omega)) (by decide) (by omega)
  have free {d : ℕ} (dp : d.Prime) (dh : p < d) : ¬ d ∣ 567*13^i*23^j*p^u :=
    prime_step dp (prime_step dp (nd dp (by omega)) (by decide) (by omega)) pp.pos dh
  have f23 := nd (by decide : Nat.Prime 23) le_rfl
  have w₁ := grow (start hi) d₁ (by decide) f23 (by omega) j
  have w₂ := grow w₁ d₂ pp.pos fp (by omega) u
  have eq : sigma 1 (567*13^i*23^j*p^u) = 121*weight 7 1*weight 13 i*weight 23 j*weight p u :=
    sigBase (f := 1) (i := i) (j := j) (u := u) pp (by omega)
  refine regular w₂ d₃ large hk₀ two (by rw [eq]; exact multiple) qp rp sp tp
    (free qp (by omega)) (free rp (by omega)) (free sp (by omega)) (free tp (by omega))
    (by omega) qr rs st hk hl hm ho room ?_ size hw prim
  rw [eq]
  exact exclude

private lemma drop {a b p : ℕ} (h : a*(p+1) < b*p) : a < b := by
  by_contra! z
  exact h.not_ge (Nat.mul_le_mul z (by omega))

private def allowed (S G a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 100) == 1 && Nat.gcd (a+1) G == 1 && S*(a+1)%27 != 0

/- Both possible excesses are checked in one pass by multiplying the two
   constants from the factorization in the last two primes. -/
private def testThird (V A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c ∨ 10^21 ≤ V*c^2) || (C % (A*c-T) != 0 && testThird V A T C cs)

private def testSecond (F S a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := S*(a+1)*(b+1)
    let A := (2*F)*a*b-T
    decide (10^21 ≤ F*a*b^3) ||
      ((decide (b ≤ a) || testThird (F*a*b) A T ((T*T+A*(T-6))*(T*T+A*(T-18))) bs) && testSecond F S a bs)

private def first (F S G : ℕ) (cs : List ℕ) : ℕ → ℕ → Bool
  | 0,z => !allowed S G (2*z+1) || testSecond F S (2*z+1) cs
  | k+1,z => first F S G cs k z && first F S G cs k (z+2^k)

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

private lemma second_sound {F S a b c A T : ℕ} {bs : List ℕ} (sorted : bs.Pairwise (· < ·))
    (ok : testSecond F S a bs = true) (mb : b ∈ bs) (mc : c ∈ bs) (ab : a < b) (bc : b < c)
    (bound : F*a*b^3 < 10^21) (tdef : T = S*(a+1)*(b+1))
    (adef : A = (2*F)*a*b-T) (hi : A*c < 2*T)
    (size : F*a*b*c^2 < 10^21) : ¬ (A*c-T) ∣ (T*T+A*(T-6))*(T*T+A*(T-18)) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (F*a) (Nat.pow_le_pow_left le 3)
    have mc' : c ∈ xs := (List.mem_cons.mp mc).resolve_left (by omega)
    simp only [testSecond,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mb with rfl | hm
    · apply third_sound hs _ mc' hi size
      rw [adef,tdef]
      exact h.resolve_left (by omega)
    · exact ih hs ht hm mc'

private lemma first_sound {cs : List ℕ} {F S G k z w : ℕ} (ok : first F S G cs k z = true) (lo : z ≤ w) (hi : w < z+2^k)
    (good : allowed S G (2*w+1) = true) : testSecond F S (2*w+1) cs = true := by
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

set_option maxHeartbeats 3000000 in
private lemma exclude {F S G k z m n a b c d x : ℕ} {cs : List ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (ha : 101 ≤ a)
    (lo : z ≤ a/2) (hi : a/2 < z+2^k) (ab : a < b) (bc : b < c) (cd : c < d)
    (lb : 2*m+1 ≤ b) (uc : c < 2*(m+n)+1) (lf : 27 ∣ F) (ls : 18 < S)
    (gf : G ∣ F) (cop : Nat.Coprime G 18) (bound : F*a*b*c*d < 10^21)
    (hx : x = 6 ∨ x = 18) (h₀ : S*(a+1)*(b+1)*(c+1)*(d+1) = 2*(F*a*b*c*d)+x)
    (list : cs = (List.range' (2*m+1) n 2).filter (allowed S G))
    (cert : first F S G cs k z = true) : False := by
  let M := S*(a+1)*(b+1)*(c+1)*(d+1)
  have good {p : ℕ} (pp : p.Prime) (ph : 101 ≤ p) (div : S*(p+1) ∣ M) :
      p = 2*(p/2)+1 ∧ allowed S G p = true := by
    have odd := pp.eq_two_or_odd
    have hp : Nat.gcd p (Nat.factorial 100) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) G
    have h₁ := ((Nat.gcd_dvd_left (p+1) G).trans (Nat.dvd_mul_left _ S)).trans div
    have h₂ : G ∣ 2*(F*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left gf _) _) _) _
    have eq : M = 2*(F*a*b*c*d)+x := h₀
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) G ∣ 1 := by
      exact (Nat.dvd_gcd hd (h₁.trans (show x ∣ 18 by rcases hx with rfl|rfl <;> decide))).trans
        (dvd_of_eq cop.gcd_eq_one)
    have h₄ : S*(p+1)%27 ≠ 0 := by
      intro h
      have ho := (Nat.dvd_of_mod_eq_zero h).trans div
      have hu : 27 ∣ 2*(F*a*b*c*d) := by
        apply dvd_mul_of_dvd_right
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left lf _) _) _) _
      omega
    exact ⟨by omega,by simp [allowed,hp,Nat.eq_one_of_dvd_one h₃,h₄]⟩
  obtain ⟨ra,ga⟩ := good pa ha (by exact ⟨(b+1)*(c+1)*(d+1),by unfold M; ring⟩)
  obtain ⟨rb,gb⟩ := good pb (by omega) (by exact ⟨(a+1)*(c+1)*(d+1),by unfold M; ring⟩)
  obtain ⟨rc,gc⟩ := good pc (by omega) (by exact ⟨(a+1)*(b+1)*(d+1),by unfold M; ring⟩)
  have sorted : cs.Pairwise (· < ·) := by
    rw [list]
    exact List.Pairwise.filter _ (List.pairwise_lt_range' 2)
  have candidate {y : ℕ} (hy : 2*m+1 ≤ y) (hu : y < 2*(m+n)+1)
      (res : y = 2*(y/2)+1) (ok : allowed S G y = true) : y ∈ cs := by
    rw [list,List.mem_filter,List.mem_range']
    exact ⟨⟨y/2-m,by omega,by omega⟩,ok⟩
  have mb := candidate lb (by omega) rb gb
  have mc := candidate (by omega) uc rc gc
  have ok := first_sound (w := a/2) cert lo hi (by rwa [← ra])
  rw [← ra] at ok
  have bh : F*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  let T := S*(a+1)*(b+1)
  let A := (2*F)*a*b-T
  have hT : x < T := by
    unfold T
    exact lt_of_lt_of_le (lt_of_le_of_lt (by omega : x ≤ 18) ls)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hA : A+T = (2*F)*a*b := by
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
  have size : F*a*b*c^2 < 10^21 := by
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

private lemma combine {F S G k z : ℕ} {cs : List ℕ} (left : first F S G cs k z = true)
    (right : first F S G cs k (z+2^k) = true) : first F S G cs (k+1) z = true := by
  rw [first,left,right]; rfl

private def candidates31 : List ℕ :=
  [709,733,739,751,757,787,823,829,859,877,907,967,997,1009,
    1033,1051,1069,1087,1093,1123,1129,1153,1171,1201,1213,1237,1249,1279,
    1291,1297,1303,1321,1327,1381,1423,1447,1453,1459,1489,1531,1543,1579,
    1597,1621,1627,1657,1669,1699,1723,1753,1759,1783,1789,1801,1831,1867,
    1873,1879,1933,1951,1993,1999,2011,2017,2083,2089,2137,2143,2179,2203,
    2221,2251,2269,2311,2341,2347,2371,2377,2383,2389,2467,2473,2503,2539,
    2551,2557,2593,2647,2671,2683,2689,2707,2719,2731,2749,2767,2791,2797,
    2803,2857,2887,2917,2971,3001,3019,3049,3061,3109,3169,3181,3187,3217,
    3229,3253,3259,3271,3307,3313,3319,3343,3361,3391,3433,3463,3469,3511,
    3517,3529,3547,3559,3571,3607,3631,3637,3643,3673,3697,3727,3733,3739,
    3823,3853,3889,3907,3931,3943,4021,4027,4051,4057,4099,4111,4177,4201,
    4219,4243,4261,4273,4327,4357,4363,4441,4447,4483,4513,4519,4561,4567,
    4597,4603,4621,4639,4651,4657,4663,4723,4729,4789,4813,4831,4903,4909,
    4933,4951,4957,4987,4993,4999,5023,5077,5101,5107,5113,5119,5167,5209,
    5227,5233,5281,5323,5413,5419,5437,5443,5449,5479,5503,5521,5527,5569,
    5581,5623,5647,5653,5659,5689,5701,5737,5743,5779,5791,5821,5839,5857,
    5869,5881,5923,6007,6037,6043,6067,6073,6079,6091,6121,6133,6151,6211,
    6217,6247,6277,6337,6361,6367,6373,6379,6427,6451,6469,6529,6547,6553,
    6619,6637,6661,6673,6679,6703,6709,6763,6781,6793,6823,6829,6841,6871,
    6883,6907,6949,6961,6997,7039,7057,7159,7177,7207,7213,7219,7243,7297,
    7309,7333,7351,7369,7393,7411,7417,7459,7477,7507,7537,7549,7561,7603,
    7621,7639,7717,7723,7753,7759,7789,7879,7927,7933,7963,8011,8017,8053,
    8089,8101,8167,8179,8191,8209,8221,8263,8269,8311,8317,8353,8377,8389,
    8419,8443,8461,8467,8521,8563,8599,8629,8641,8677,8689,8713,8719,8731,
    8737,8779,8821,8863,8887,8893,8929,8941,8971,9007,9013,9049,9067,9091,
    9103,9109,9133,9157,9181,9187,9241,9277,9283,9319,9343,9349,9391,9397,
    9403,9433,9439,9511]

set_option maxHeartbeats 6000000 in
private lemma list31 :
    candidates31 = (List.range' (2*350+1) 4450 2).filter (allowed 136046592 64883) := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 90000000 in
private lemma rows31 : first 68321799 136046592 64883 candidates31 6 114 = true := by
  have h114 : first 68321799 136046592 64883 candidates31 2 114 = true := by decide +kernel
  have h118 : first 68321799 136046592 64883 candidates31 2 118 = true := by decide +kernel
  have h122 : first 68321799 136046592 64883 candidates31 2 122 = true := by decide +kernel
  have h126 : first 68321799 136046592 64883 candidates31 2 126 = true := by decide +kernel
  have h130 : first 68321799 136046592 64883 candidates31 2 130 = true := by decide +kernel
  have h134 : first 68321799 136046592 64883 candidates31 2 134 = true := by decide +kernel
  have h138 : first 68321799 136046592 64883 candidates31 2 138 = true := by decide +kernel
  have h142 : first 68321799 136046592 64883 candidates31 2 142 = true := by decide +kernel
  have h146 : first 68321799 136046592 64883 candidates31 2 146 = true := by decide +kernel
  have h150 : first 68321799 136046592 64883 candidates31 2 150 = true := by decide +kernel
  have h154 : first 68321799 136046592 64883 candidates31 2 154 = true := by decide +kernel
  have h158 : first 68321799 136046592 64883 candidates31 2 158 = true := by decide +kernel
  have h162 : first 68321799 136046592 64883 candidates31 2 162 = true := by decide +kernel
  have h166 : first 68321799 136046592 64883 candidates31 2 166 = true := by decide +kernel
  have h170 : first 68321799 136046592 64883 candidates31 2 170 = true := by decide +kernel
  have h174 : first 68321799 136046592 64883 candidates31 2 174 = true := by decide +kernel
  exact (combine (combine (combine (combine h114 h118)
    (combine h122 h126))
    (combine (combine h130 h134)
    (combine h138 h142)))
    (combine (combine (combine h146 h150)
    (combine h154 h158))
    (combine (combine h162 h166)
    (combine h170 h174))))

private def candidates37 : List ℕ :=
  [227,239,241,257,263,271,277,281,283,313,317,331,347,353,
    373,379,383,397,401,409,421,439,457,463,479,487,491,499,
    509,523,541,547,563,569,577,599,607,613,617,619,631,641,
    653,659,661,673,677,691,709,733,743,751,757,761,787,821,
    823,829,859,877,907,911,929,941,947,967,977,983,991,997,
    1009,1019,1031,1033,1051,1069,1087,1093,1123,1129,1153,1163,1171,1181,
    1193,1201,1213,1229,1237,1249,1279,1283,1289,1291,1297,1303,1307,1319,
    1321,1327,1361,1373,1381,1409,1423,1433,1447,1451,1453,1459,1487,1489,
    1499,1523,1531,1543,1549,1571,1579,1597,1607,1613,1621,1657,1667,1669,
    1697,1699,1723]

set_option maxHeartbeats 6000000 in
private lemma list37 :
    candidates37 = (List.range' (2*110+1) 752 2).filter (allowed 27315209856 77441) := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 90000000 in
private lemma rows37 : first 13781168037 27315209856 77441 candidates37 8 55 = true := by
  have h55 : first 13781168037 27315209856 77441 candidates37 3 55 = true := by decide +kernel
  have h63 : first 13781168037 27315209856 77441 candidates37 3 63 = true := by decide +kernel
  have h71 : first 13781168037 27315209856 77441 candidates37 3 71 = true := by decide +kernel
  have h79 : first 13781168037 27315209856 77441 candidates37 3 79 = true := by decide +kernel
  have h87 : first 13781168037 27315209856 77441 candidates37 3 87 = true := by decide +kernel
  have h95 : first 13781168037 27315209856 77441 candidates37 3 95 = true := by decide +kernel
  have h103 : first 13781168037 27315209856 77441 candidates37 3 103 = true := by decide +kernel
  have h111 : first 13781168037 27315209856 77441 candidates37 3 111 = true := by decide +kernel
  have h119 : first 13781168037 27315209856 77441 candidates37 3 119 = true := by decide +kernel
  have h127 : first 13781168037 27315209856 77441 candidates37 3 127 = true := by decide +kernel
  have h135 : first 13781168037 27315209856 77441 candidates37 3 135 = true := by decide +kernel
  have h143 : first 13781168037 27315209856 77441 candidates37 3 143 = true := by decide +kernel
  have h151 : first 13781168037 27315209856 77441 candidates37 3 151 = true := by decide +kernel
  have h159 : first 13781168037 27315209856 77441 candidates37 3 159 = true := by decide +kernel
  have h167 : first 13781168037 27315209856 77441 candidates37 3 167 = true := by decide +kernel
  have h175 : first 13781168037 27315209856 77441 candidates37 3 175 = true := by decide +kernel
  have h183 : first 13781168037 27315209856 77441 candidates37 3 183 = true := by decide +kernel
  have h191 : first 13781168037 27315209856 77441 candidates37 3 191 = true := by decide +kernel
  have h199 : first 13781168037 27315209856 77441 candidates37 3 199 = true := by decide +kernel
  have h207 : first 13781168037 27315209856 77441 candidates37 3 207 = true := by decide +kernel
  have h215 : first 13781168037 27315209856 77441 candidates37 3 215 = true := by decide +kernel
  have h223 : first 13781168037 27315209856 77441 candidates37 3 223 = true := by decide +kernel
  have h231 : first 13781168037 27315209856 77441 candidates37 3 231 = true := by decide +kernel
  have h239 : first 13781168037 27315209856 77441 candidates37 3 239 = true := by decide +kernel
  have h247 : first 13781168037 27315209856 77441 candidates37 3 247 = true := by decide +kernel
  have h255 : first 13781168037 27315209856 77441 candidates37 3 255 = true := by decide +kernel
  have h263 : first 13781168037 27315209856 77441 candidates37 3 263 = true := by decide +kernel
  have h271 : first 13781168037 27315209856 77441 candidates37 3 271 = true := by decide +kernel
  have h279 : first 13781168037 27315209856 77441 candidates37 3 279 = true := by decide +kernel
  have h287 : first 13781168037 27315209856 77441 candidates37 3 287 = true := by decide +kernel
  have h295 : first 13781168037 27315209856 77441 candidates37 3 295 = true := by decide +kernel
  have h303 : first 13781168037 27315209856 77441 candidates37 3 303 = true := by decide +kernel
  exact (combine (combine (combine (combine (combine h55 h63)
    (combine h71 h79))
    (combine (combine h87 h95)
    (combine h103 h111)))
    (combine (combine (combine h119 h127)
    (combine h135 h143))
    (combine (combine h151 h159)
    (combine h167 h175))))
    (combine (combine (combine (combine h183 h191)
    (combine h199 h207))
    (combine (combine h215 h223)
    (combine h231 h239)))
    (combine (combine (combine h247 h255)
    (combine h263 h271))
    (combine (combine h279 h287)
    (combine h295 h303)))))

private lemma powers {a b c d i j k l F L Q : ℕ} (pos : 0 < Q) (limit : 10^21 ≤ F*L^4*Q)
    (ha : Q ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (vol : L^4 ≤ a*b*c*d) (bound : F*a^i*b^j*c^k*d^l < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have base {p e : ℕ} (hp : Q ≤ p) (he : 0 < e) : p*Q^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left F (base ha hi)) (base (by omega : Q ≤ b) hj))
    (base (by omega : Q ≤ c) hk)) (base (by omega : Q ≤ d) hl)) bound
  have eq : F*(a*Q^(i-1))*(b*Q^(j-1))*(c*Q^(k-1))*(d*Q^(l-1)) =
      F*(a*b*c*d)*Q^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  have sum : (i-1)+(j-1)+(k-1)+(l-1) < 1 := by
    by_contra! hlower
    have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left F vol)
      (Nat.pow_le_pow_right (pos) hlower)) h
    exact limit.not_gt (by simpa using h')
  omega

private lemma small37 {q r s t : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (rs : r < s) (st : s < t) (small : q < 111)
    (sub : 161555328*(q+1)*(r+1)*(s+1) < 2*81545373*q*r*s)
    (size : 81545373*q*r*s*t < 10^21) : False := by
  have one := drop (drop sub)
  have lo : 106 ≤ q := by omega
  have hi : q ≤ 109 := by
    by_contra! h
    exact (by decide : ¬Nat.Prime 110) ((show q = 110 by omega) ▸ qp)
  let M := 2*81545373*q
  let T := 161555328*(q+1)
  change T*(r+1)*(s+1) < M*r*s at sub
  have coeff : 3000*M ≤ 3001*T := by unfold M T; omega
  have pair : 3000*(r+s) < r*s := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le T)
    nlinarith only [Nat.mul_le_mul_right (r*s) coeff,sub,Nat.zero_le T]
  have bound : 6000^2 ≤ r*s := by
    apply le_of_mul_le_mul_right _ (Nat.mul_pos rp.pos sp.pos)
    nlinarith only [amgm2 r s,Nat.pow_le_pow_left pair.le 2]
  have last : 6000 ≤ t := by
    by_contra! h
    nlinarith only [bound,Nat.mul_le_mul (rs.trans st).le st.le,Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 81545373 lo) bound) last
  rw [← mul_assoc] at h
  exact (show 10^21 ≤ 81545373*106*6000^2*6000 by decide).not_gt (h.trans_lt size)

set_option maxHeartbeats 1500000 in
private lemma tail31 {q r s t k l m o : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (qr : q < r) (rs : r < s) (st : s < t) (small : q < 333)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : 136046592*(q+1)*(r+1)*(s+1) < 2*68321799*q*r*s)
    (size : 68321799*q^k*r^l*s^m*t^o < 10^21)
    (x : ℕ) (hx : 0 < x) (up : x < 19) (mul : 6 ∣ x) (nx : x ≠ 12) (_ : x ≠ 14)
    (e : 136046592*weight q k*weight r l*weight s m*weight t o =
       2*(68321799*q^k*r^l*s^m*t^o)+x) : False := by
  have two := drop sub
  have one := drop two
  have hq : 228 ≤ q := by omega
  have hr : 701 ≤ r := by
    by_contra! low
    have est := Nat.mul_le_mul (show 333*q ≤ 332*(q+1) by omega) (show 701*r ≤ 700*(r+1) by omega)
    nlinarith only [est,two,Nat.zero_le (q*r)]
  have vol := volume (L := 683) qp rp sp qr rs st sub (by decide) (by decide)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := powers (by decide) (by decide) hq qr rs st hk hl hm ho vol size
  simp only [pow_one] at size
  simp only [weight,Nat.reduceAdd,pow_one,add_comm 1] at e
  have hs : s < 9601 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 68321799 hq) hr) low) (low.trans st.le)) size
    norm_num at h
  exact exclude qp rp sp (by omega) (by omega) (by norm_num; omega) qr rs st hr hs (by decide)
    (by decide) (by decide) (by decide) size (by omega) e list31 rows31

set_option maxHeartbeats 1500000 in
private lemma tail37 {q r s t k l m o : ℕ} (qp : q.Prime) (rp : r.Prime) (sp : s.Prime)
    (qr : q < r) (rs : r < s) (st : s < t)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (sub : 27315209856*(q+1)*(r+1)*(s+1) < 2*13781168037*q*r*s)
    (size : 13781168037*q^k*r^l*s^m*t^o < 10^21)
    (x : ℕ) (hx : 0 < x) (up : x < 19) (mul : 6 ∣ x) (nx : x ≠ 12) (_ : x ≠ 14)
    (e : 27315209856*weight q k*weight r l*weight s m*weight t o =
       2*(13781168037*q^k*r^l*s^m*t^o)+x) : False := by
  have two := drop sub
  have one := drop two
  have hq : 111 ≤ q := by omega
  have hr : 221 ≤ r := by
    by_contra! low
    have est := Nat.mul_le_mul (show 221*q ≤ 220*(q+1) by omega) (show 221*r ≤ 220*(r+1) by omega)
    nlinarith only [est,two,Nat.zero_le (q*r)]
  have vol := volume (L := 331) qp rp sp qr rs st sub (by decide) (by decide)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := powers (by decide) (by decide) hq qr rs st hk hl hm ho vol size
  simp only [pow_one] at size
  simp only [weight,Nat.reduceAdd,pow_one,add_comm 1] at e
  have hs : s < 1725 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 13781168037 hq) hr) low) (low.trans st.le)) size
    norm_num at h
  have small : q < 600 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 13781168037 low) (low.trans qr.le)) (low.trans (qr.trans rs).le))
      (low.trans (qr.trans (rs.trans st)).le)) size
    norm_num at h
  exact exclude qp rp sp (by omega) (by omega) (by norm_num; omega) qr rs st hr hs (by decide)
    (by decide) (by decide) (by decide) size (by omega) e list37 rows37

set_option maxHeartbeats 4800000 in
private lemma finish {p q r s t f i j u k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 25 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hu : 0 < u) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (ph : p < 39) (avoid37 : f = 1 → i = 2 → p = 37 → q < 111)
    (avoid31 : f = 1 → i = 2 → p = 31 → q < 333)
    (size : 81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o < 10^21) (hw : Nat.Weird (81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o))
    (prim : ∀ d ∈ (81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o).properDivisors, d.Deficient) : False := by
  have p0 := pp.pos
  have q0 := qp.pos
  have r0 := rp.pos
  have s0 := sp.pos
  have t0 := tp.pos
  have pos : 0 < 81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o := by positivity
  have dv {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :
      81*7^g*13^v*23^w*p^z*q*r*s*t ∣ 81*7^f*13^i*23^j*p^u*q^k*r^l*s^m*t^o := by
    have one {a b : ℕ} (h : 0 < b) : a ∣ a^b := by simpa using Nat.pow_dvd_pow a (show 1 ≤ b from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81)
        (Nat.pow_dvd_pow 7 hg)) (Nat.pow_dvd_pow 13 hv)) (Nat.pow_dvd_pow 23 hw))
        (Nat.pow_dvd_pow p hz)) (one hk)) (one hl)) (one hm)) (one ho)
  have h1 : 1 ≤ u := hu
  have small {g v w z : ℕ} (hg : g ≤ f) (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    pref pp hp pos prim (dv hg hv hw hz) (by omega)
  have pc : p = 29 ∨ p = 31 ∨ p = 37 := by
    have check : ∀ p : Fin 39, 25 ≤ p.val → p.val.Prime → p.val = 29 ∨ p.val = 31 ∨ p.val = 37 := by decide
    exact check ⟨p,ph⟩ hp pp
  have lower : 29 ≤ p := by omega
  have hf1 : f = 1 := by
    by_contra! h
    have h' := small (by omega : 2 ≤ f) hi hj h1
    change 2317392*(1+p^1) < 2373462*p^1 at h'
    rw [pow_one] at h'
    omega
  have ql : p < q := by omega
  have rl : q < r := by omega
  have sl : r < s := by omega
  have tl : s < t := by omega
  have sub {v w z : ℕ} (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    prefix3 pp qp rp sp hp ql rl sl tl pos prim (dv hf hv hw hz)
  have fits {v w z : ℕ} (hv : v ≤ i) (hw : w ≤ j) (hz : z ≤ u) :=
    lt_of_le_of_lt (Nat.le_of_dvd pos (dv hf hv hw hz)) size
  by_cases h : i = 1 ∨ i = 3
  · subst f
    refine general pp qp rp sp tp lower ph pq qr rs st hi hj hu hk hl hm ho (K := 14)
      (by decide) ?_ ?_ (Or.inl (by decide)) ?_ size hw prim
    · rw [← mul_assoc,← mul_assoc,← mul_assoc]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
    · rcases h with rfl | rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · intro x hx xb dv n r
      omega
  have hi2 : 2 ≤ i := by omega
  rcases pc with rfl | rfl | rfl
  · by_cases hi' : i = 2
    · by_cases hj' : j = 1
      · by_cases hu' : u = 1
        · subst f i j u
          refine general pp qp rp sp tp lower ph pq qr rs st hi hj hu hk hl hm ho (K := 54)
            (by decide) (by decide) (by decide) (Or.inl (by decide)) ?_ size hw prim
          intro x hx xb dv
          omega
        exact excessVolume (S := 3703018176) (F := 1853504289) (L := 2783) qp rp sp rl sl tl
          (sub (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
          (fits (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
          (by decide) (by decide) (by decide)
      exact excessVolume (S := 2938818960) (F := 1470020643) (L := 7212) qp rp sp rl sl tl
        (sub (by omega : 2 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
        (fits (by omega : 2 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
        (by decide) (by decide) (by decide)
    exact excessVolume (S := 1658764800) (F := 830881233) (L := 1660) qp rp sp rl sl tl
      (sub (by omega : 3 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (fits (by omega : 3 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (by decide) (by decide) (by decide)
  · by_cases hi' : i = 2
    · by_cases hj' : j = 1
      · by_cases hu' : u = 1
        · have sm := avoid31 hf1 hi' rfl
          have hq : 228 ≤ q := by
            have hd := drop (drop (sub hi'.ge hj h1))
            change 136046592*(q+1) < 2*68321799*q at hd
            omega
          subst f i j u
          refine general pp qp rp sp tp lower ph pq qr rs st hi hj hu hk hl hm ho (K := 6)
            (by decide) (by decide) (by decide) (Or.inr (by omega)) ?_ size hw prim
          exact tail31 qp rp sp rl sl tl sm hk hl hm ho (sub le_rfl hj h1) size
        exact excessVolume (S := 4221695808) (F := 2117975769) (L := 888) qp rp sp rl sl tl
          (sub (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
          (fits (by omega : 2 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
          (by decide) (by decide) (by decide)
      exact excessVolume (S := 3134740224) (F := 1571401377) (L := 1166) qp rp sp rl sl tl
        (sub (by omega : 2 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
        (fits (by omega : 2 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
        (by decide) (by decide) (by decide)
    exact excessVolume (S := 23002281984) (F := 11546384031) (L := 762) qp rp sp rl sl tl
      (sub (by omega : 4 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (fits (by omega : 4 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
      (by decide) (by decide) (by decide)
  · by_cases hi' : i = 2
    · exact small37 qp rp sp sl tl (avoid37 hf1 hi' rfl) (sub hi'.ge hj h1) (fits hi'.ge hj h1)
    by_cases h5 : 5 ≤ i
    · exact excessVolume (S := 355098610944) (F := 179155184481) (L := 331) qp rp sp rl sl tl
        (sub (by omega : 5 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
        (fits (by omega : 5 ≤ i) (by omega : 1 ≤ j) (by omega : 1 ≤ u))
        (by decide) (by decide) (by decide)
    have hi' : i = 4 := by omega
    by_cases hj' : j = 1
    · by_cases hu' : u = 1
      · have hq : 111 ≤ q := by
          have hd := drop (drop (sub hi'.ge hj h1))
          change 27315209856*(q+1) < 2*13781168037*q at hd
          omega
        subst f i j u
        refine general pp qp rp sp tp lower ph pq qr rs st hi hj hu hk hl hm ho (K := 6)
          (by decide) (by decide) (by decide) (Or.inr (by omega)) ?_ size hw prim
        exact tail37 qp rp sp rl sl tl hk hl hm ho (sub le_rfl hj h1) size
      exact excessVolume (S := 1011381585984) (F := 509903217369) (L := 360) qp rp sp rl sl tl
        (sub (by omega : 4 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
        (fits (by omega : 4 ≤ i) (by omega : 1 ≤ j) (by omega : 2 ≤ u))
        (by decide) (by decide) (by decide)
    exact excessVolume (S := 629387960432) (F := 316966864851) (L := 415) qp rp sp rl sl tl
      (sub (by omega : 4 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
      (fits (by omega : 4 ≤ i) (by omega : 2 ≤ j) (by omega : 1 ≤ u))
      (by decide) (by decide) (by decide)

end Cutoff25

open Cutoff25 in
set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨h39,h37,h31⟩ xs ys ⟨hxs,hys,hlen⟩ hall
  obtain ⟨⟨p,u⟩,zs,rfl,h4⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨q,k⟩,⟨r,l⟩,⟨s,m⟩,⟨t,o⟩,rfl⟩ := List.length_eq_four.mp h4
  simp only [List.foldr,and_true] at hys
  obtain ⟨hp,p2,pp,po,hu,pq,q2,qp,qo,hk,qr,r2,rp,ro,hl,rs,s2,sp,so,hm,st,t2,tp,to',ho⟩ := hys
  by_cases big : 39 ≤ p
  · exact h39 xs [(p,u),(q,k),(r,l),(s,m),(t,o)]
      ⟨hxs,by simp only [List.foldr,and_true]; exact ⟨big,p2,pp,po,hu,pq,q2,qp,qo,hk,qr,r2,rp,ro,hl,rs,s2,sp,so,hm,st,t2,tp,to',ho⟩,rfl⟩ hall
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,f⟩,_,⟨_,rfl,hf,_⟩,
    ⟨⟨y,i⟩,_,⟨_,rfl,hi,_⟩,⟨⟨z,j⟩,_,⟨_,rfl,hj,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  change 1 ≤ f at hf
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  by_cases use37 : f = 1 ∧ i = 2 ∧ p = 37 ∧ 111 ≤ q
  · obtain ⟨rfl,rfl,rfl,hq⟩ := use37
    refine h37 [(3,4),(7,1),(13,2),(23,j),(37,u)] [(q,k),(r,l),(s,m),(t,o)] ⟨?_,?_,rfl⟩ hall
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,by decide,⟨(7,1),_,by decide,⟨(13,2),_,by decide,
        ⟨(23,j),_,⟨(by decide : Nat.Prime 23),rfl,hj,by simp⟩,⟨(37,u),_,⟨pp,rfl,hu,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr,and_true]
      exact ⟨hq,q2,qp,qo,hk,qr,r2,rp,ro,hl,rs,s2,sp,so,hm,st,t2,tp,to',ho⟩
  by_cases use31 : f = 1 ∧ i = 2 ∧ p = 31 ∧ 333 ≤ q
  · obtain ⟨rfl,rfl,rfl,hq⟩ := use31
    refine h31 [(3,4),(7,1),(13,2),(23,j),(31,u)] [(q,k),(r,l),(s,m),(t,o)] ⟨?_,?_,rfl⟩ hall
    · simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff]
      exact ⟨(3,4),_,by decide,⟨(7,1),_,by decide,⟨(13,2),_,by decide,
        ⟨(23,j),_,⟨(by decide : Nat.Prime 23),rfl,hj,by simp⟩,⟨(31,u),_,⟨pp,rfl,hu,by simp⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    · simp only [List.foldr,and_true]
      exact ⟨hq,q2,qp,qo,hk,qr,r2,rp,ro,hl,rs,s2,sp,so,hm,st,t2,tp,to',ho⟩
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc]
  intro size hw prim
  exact finish pp qp rp sp tp hp pq qr rs st hf hi hj hu hk hl hm ho (by omega)
    (by intro h1 h2 h3; exact lt_of_not_ge (fun h4 => use37 ⟨h1,h2,h3,h4⟩))
    (by intro h1 h2 h3; exact lt_of_not_ge (fun h4 => use31 ⟨h1,h2,h3,h4⟩)) size hw prim
