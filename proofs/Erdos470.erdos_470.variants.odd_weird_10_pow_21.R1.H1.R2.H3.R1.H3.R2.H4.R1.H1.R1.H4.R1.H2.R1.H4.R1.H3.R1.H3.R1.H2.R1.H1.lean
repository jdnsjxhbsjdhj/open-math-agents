import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 8, true), (5, 2, false)] 39 6 (10 ^ 21) ∧     closes [(3, 8, true), (5, 2, false), (37, 1, false)] 43 5 (10 ^ 21) ∧     closes [(3, 8, true), (5, 2, false), (31, 1, false)] 43 5 (10 ^ 21)) →   closes [(3, 8, true), (5, 1, false)] 25 6 (10 ^ 21)

/-! A primitive abundant number under consideration has all proper divisors deficient.
For a single 5, represent the excess by base-prime digits in multiples of three. For
higher powers, digits lift an interval starting at 23 through the entire factorization.
Deficiency after removing one 3 puts the excess below half the number. Among the
smaller positive even values only 2 and 22 need a separate argument.

For these exceptions sigma is prime to 3, 5 and the third prime. Four-factor AM-GM
on reciprocals bounds the product of repeated factors. Ten exponent profiles remain.
The kernel checks grouped candidate primes by size and abundance ratio. At the last
prime, a linear equation gives a remainder test, and a quadratic gives a unique
candidate strictly above the ratio of divisor sum to deficiency. -/
namespace Tail25
open Finset ArithmeticFunction

private def Rep (n t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n) ∧ ∑ i ∈ s, i = t

private def Span (P : ℕ → Prop) (l u : ℕ) : Prop :=
  ∀ t, l ≤ t → t ≤ u → P t

private lemma zero (n : ℕ) : Rep n 0 := ⟨∅,by simp,by simp⟩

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

private def initial : List ℕ := [1,3,5,9,15,25,27,45]

private def Window (b u : ℕ) : Prop := ∀ t, 23 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 164025 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 45 107 := by
  have cert : ∀ t : Fin 108, 23 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 164025 ∧ i ≤ 45 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 164025 ∧ 140000 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 164025 ∧ d + 22 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Window 164024 140000 := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (hi.trans h.2)
    exact ⟨s, fun i hi => ⟨(hs i hi).1, by have := (hs i hi).2; omega⟩, he⟩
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

private lemma initial_span : Window 164024 140000 :=
  extend (ds := [75,81,135,225,243,405,675,729,1215,2025,2187,
   3645,6075,6561,10935,18225,32805,54675]) start (by decide)

private lemma low : Span (Rep 164025) 23 140000 := by
  intro t lo hi
  obtain ⟨s,h,e⟩ := initial_span t lo hi
  exact ⟨s, fun i hi => (h i hi).1, e⟩

private lemma small {x : ℕ} (hx : x < 23) (even : 2 ∣ x)
    (h2 : x ≠ 2) (h22 : x ≠ 22) : Rep 164025 x := by
  have check : ∀ t : Fin 23, 2 ∣ t.val → t.val ≠ 2 → t.val ≠ 22 →
      reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 164025 := by decide
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (check ⟨x,hx⟩ even h2 h22)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma fresh {p n q : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q := by
  rw [pp.dvd_mul]
  exact not_or_intro h (Nat.not_dvd_of_pos_of_lt hq qp)

private lemma contradict_weird {n x : ℕ} (hw : n.Weird) (hn : 0 < n)
    (he : (∑ i ∈ n.properDivisors, i) = n+x) (hx : x < n) (h : Rep n x) : False := by
  obtain ⟨s,hs,hsum⟩ := h
  have sub : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact Nat.mem_properDivisors.mpr ⟨hs i hi,by omega⟩
  have hd := sum_sdiff sub (f := fun i => i)
  exact hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,by omega⟩

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

namespace Digits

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

private def Window (b v : ℕ) : Prop := ∀ t, t ≤ v →
    ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 32805 ∧ i ≤ b) ∧ ∑ i ∈ s, i = 3*t

private lemma start : Window 5 3 := by
  have cert : ∀ t : Fin 4, ∃ s ∈ ({1,3,5} : Finset ℕ).powerset, ∑ i ∈ s, i = 3*t.val :=
    by decide +kernel
  intro t ht
  obtain ⟨s,hm,he⟩ := cert ⟨t,by omega⟩
  refine ⟨s,fun i hi => ?_,he⟩
  have h := mem_powerset.mp hm hi
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;> decide

private lemma add {b v : ℕ} (h : Window b v) (d : ℕ) (ord : b < 3*d)
    (dvd : 3*d ∣ 32805) (fits : d ≤ v+1) : Window (3*d) (v+d) := by
  intro t ht
  by_cases small : t ≤ v
  · obtain ⟨s,hs,he⟩ := h t small
    exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans ord.le⟩,he⟩
  obtain ⟨s,hs,he⟩ := h (t-d) (by omega)
  refine ⟨insert (3*d) s,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨dvd,le_rfl⟩
    · exact ⟨(hs i hi).1,(hs i hi).2.trans ord.le⟩
  rw [sum_insert (fun hm => ord.not_ge (hs _ hm).2),he]
  omega

private def Covers (n : ℕ) : Prop := ∀ t, 9*t ≤ n → Rep n (3*t)

private lemma base : Covers 32805 := by
  have h1 := add start 3 (by decide) (by decide) (by decide)
  have h2 := add h1 5 (by decide) (by decide) (by decide)
  have h3 := add h2 9 (by decide) (by decide) (by decide)
  have h4 := add h3 15 (by decide) (by decide) (by decide)
  have h5 := add h4 27 (by decide) (by decide) (by decide)
  have h6 := add h5 45 (by decide) (by decide) (by decide)
  have h7 := add h6 81 (by decide) (by decide) (by decide)
  have h8 := add h7 135 (by decide) (by decide) (by decide)
  have h9 := add h8 243 (by decide) (by decide) (by decide)
  have h10 := add h9 405 (by decide) (by decide) (by decide)
  have h11 := add h10 729 (by decide) (by decide) (by decide)
  have h12 := add h11 1215 (by decide) (by decide) (by decide)
  have h13 := add h12 2187 (by decide) (by decide) (by decide)
  have h14 := add h13 3645 (by decide) (by decide) (by decide)
  intro t ht
  obtain ⟨s,hs,he⟩ := h14 t (by omega)
  exact ⟨s,fun i hi => (hs i hi).1,he⟩

private lemma lift {n p : ℕ} (h : Covers n) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (bound : 9*p ≤ n) (i : ℕ) : Covers (n*p^i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t ht
    have q : 9*(t/p) ≤ n*p^i := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self t p)).trans ht
    have rem := h (t%p) ((Nat.mul_le_mul_left _ (Nat.mod_lt t hp).le).trans bound)
    have both := join hp fresh (Nat.dvd_mul_right n (p^i)) rem (ih _ q)
    rw [show 3*(t%p)+3*(t/p)*p = 3*t by
      rw [mul_assoc,← mul_add,mul_comm (t/p),Nat.mod_add_div]] at both
    exact both

private lemma prime_step {n p q i : ℕ} (pp : p.Prime) (h : ¬ p ∣ n) (hq : 0 < q) (qp : q < p) :
    ¬ p ∣ n*q^i := by
  rw [pp.dvd_mul]
  exact not_or_intro h (fun hd => Nat.not_dvd_of_pos_of_lt hq qp (pp.dvd_of_dvd_pow hd))

private lemma base_sigma : sigma 1 32805 = 59046 ∧ sigma 1 10935 = 19680 := by
  have a : sigma 1 (3^8) = 9841 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have b : sigma 1 (3^7) = 3280 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have c : sigma 1 5 = 6 := by decide +kernel
  constructor
  · rw [show 32805 = 3^8*5 by decide,
       isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3^8) 5 = 1),a,c]
    decide
  rw [show 10935 = 3^7*5 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.gcd (3^7) 5 = 1),b,c]
  decide

private lemma finish {d : ℕ} (pos : 0 < d) (cop : Nat.Coprime 32805 d)
    (cover : Covers (32805*d)) (hw : (32805*d).Weird)
    (prim : ∀ k ∈ (32805*d).properDivisors, k.Deficient) : False := by
  have hn := Nat.mul_pos (by decide : 0 < 32805) pos
  have hd := proper_bound hn prim (Nat.mul_pos (by decide : 0 < 10935) pos)
    (show 1 < 3 by decide) (dvd_of_eq (by ring))
  have cop' := Nat.Coprime.of_dvd_left (show 10935 ∣ 32805 by decide) cop
  rw [isMultiplicative_sigma.map_mul_of_coprime cop'.gcd_eq_one,base_sigma.2] at hd
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 (32805*d) = 2*(32805*d)+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]
    omega
  rw [isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,base_sigma.1] at eq
  have hx : 3 ∣ x := by omega
  obtain ⟨y,rfl⟩ := hx
  exact contradict_weird hw hn he (by omega) (cover y (by omega))

private lemma avoids {p : ℕ} (pp : p.Prime) (lo : 11 ≤ p) : ¬ p ∣ 32805 := by
  rw [show 32805 = 3^8*5 by decide,pp.dvd_mul]
  exact not_or_intro (fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h))
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))

set_option maxHeartbeats 1400000 in
private lemma linear {p q r s t u i j k l m o : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime) (up : u.Prime)
    (hp : 25 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t) (tu : t+2 ≤ u)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m) (ho : 0 < o)
    (size : 32805*p^i*q^j*r^k*s^l*t^m*u^o < 10^21) (hw : (32805*p^i*q^j*r^k*s^l*t^m*u^o).Weird)
    (prim : ∀ d ∈ (32805*p^i*q^j*r^k*s^l*t^m*u^o).properDivisors, d.Deficient) : False := by
  have ge {a i : ℕ} (ha : 0 < a) (hi : 0 < i) : a ≤ a^i := by
    simpa using Nat.pow_le_pow_right ha (show 1 ≤ i from hi)
  have gp := ge pp.pos hi
  have gq := ge qp.pos hj
  have gr := ge rp.pos hk
  have gs := ge sp.pos hl
  have gt := ge tp.pos hm
  have gu := ge up.pos ho
  have small := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 32805) (gp)) (gq)) (gr)) (gs)) (gt)) (gu)) size
  have strong : 300 ≤ p*q ∧ 19 ≤ q :=
    ⟨le_trans (by decide : 300 ≤ 25*27) (Nat.mul_le_mul hp (by omega)),by omega⟩
  have hpq : 300 ≤ p^i*q^j := strong.1.trans (Nat.mul_le_mul gp gq)
  have bpq := Nat.mul_le_mul_left 32805 hpq
  rw [← mul_assoc] at bpq
  have plim : p < 3000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 32805) (show 3000 ≤ p by omega)) (show 3000 ≤ q by omega)) (show 3000 ≤ r by omega)) (show 3000 ≤ s by omega)) (show 3000 ≤ t by omega)) (show 3000 ≤ u by omega)
    exact (show ¬32805*3000^6 < 10^21 by decide) (low.trans_lt small)
  have rlim : r < 5000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 32805) (show 11 ≤ p by omega)) (show 13 ≤ q by omega)) (show 5000 ≤ r by omega)) (show 5000 ≤ s by omega)) (show 5000 ≤ t by omega)) (show 5000 ≤ u by omega)
    exact (show ¬32805*11*13*5000^4 < 10^21 by decide) (low.trans_lt small)
  have tlim : t < 1000000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 32805) (show 11 ≤ p by omega)) (show 13 ≤ q by omega)) (show 21 ≤ r by omega)) (show 23 ≤ s by omega)) (show 1000000 ≤ t by omega)) (show 1000000 ≤ u by omega)
    exact (show ¬32805*11*13*21*23*1000000^2 < 10^21 by decide) (low.trans_lt small)
  have ulim : u < 10000000000 := by
    by_contra! hh
    have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 32805 strong.1) (show 21 ≤ r by omega)) (show 23 ≤ s by omega)) (show 25 ≤ t by omega)) (show 10000000000 ≤ u by omega)
    rw [← mul_assoc 32805 p q] at low
    exact (show ¬32805*300*21*23*25*10000000000 < 10^21 by decide) (low.trans_lt small)
  have h1 := Nat.mul_le_mul (le_refl 32805) ((show 11 ≤ p by omega).trans gp)
  have h2 := bpq
  have h3 := Nat.mul_le_mul h2 ((show 21 ≤ r by omega).trans gr)
  have h4 := Nat.mul_le_mul h3 ((show 23 ≤ s by omega).trans gs)
  have h5 := Nat.mul_le_mul h4 ((show 25 ≤ t by omega).trans gt)
  have fp : ¬ p ∣ 32805 :=
    avoids pp (by omega)
  have fq : ¬ q ∣ 32805*p^i :=
    prime_step qp (avoids qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ 32805*p^i*q^j :=
    prime_step rp (prime_step rp (avoids rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ 32805*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (avoids sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ 32805*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (avoids tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  have fu : ¬ u ∣ 32805*p^i*q^j*r^k*s^l*t^m :=
    prime_step up (prime_step up (prime_step up (prime_step up (prime_step up (avoids up (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)) tp.pos (by omega)
  have c1 := lift base pp.pos fp (by omega) i
  have c2 := lift c1 qp.pos fq (le_trans (by omega) h1) j
  have c3 := lift c2 rp.pos fr (le_trans (by omega) h2) k
  have c4 := lift c3 sp.pos fs (le_trans (by omega) h3) l
  have c5 := lift c4 tp.pos ft (le_trans (by omega) h4) m
  have c6 := lift c5 up.pos fu (le_trans (by omega) h5) o
  have cp : Nat.Coprime 32805 (p^i*q^j*r^k*s^l*t^m*u^o) := by
    simp only [Nat.coprime_mul_iff_right]
    exact And.intro (And.intro (And.intro (And.intro (And.intro ((pp.coprime_iff_not_dvd.mpr fp).symm.pow_right _) ((qp.coprime_iff_not_dvd.mpr (avoids qp (by omega))).symm.pow_right _)) ((rp.coprime_iff_not_dvd.mpr (avoids rp (by omega))).symm.pow_right _)) ((sp.coprime_iff_not_dvd.mpr (avoids sp (by omega))).symm.pow_right _)) ((tp.coprime_iff_not_dvd.mpr (avoids tp (by omega))).symm.pow_right _)) ((up.coprime_iff_not_dvd.mpr (avoids up (by omega))).symm.pow_right _)
  have pos : 0 < p^i*q^j*r^k*s^l*t^m*u^o :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos i) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)) (pow_pos up.pos o)
  simp only [mul_assoc] at hw prim c6 cp pos
  exact finish pos cp c6 hw prim

end Digits

open Digits (prime_step)

private def Interval (n : ℕ) : Prop := ∀ t, 23 ≤ t → 2*t ≤ n → Rep n t

/-- The digits 0, 1, 12, 3 and 9 represent all residues without using a factor of 5. -/
private lemma five_digit (t : ℕ) : ∃ d ≤ 12, d%5 = t%5 ∧ Rep 6561 d := by
  have cert : ∀ i : Fin 5, ∃ v : Fin 13, v.val%5 = i.val ∧ reachable [1,3,9] v.val = true := by
    decide +kernel
  obtain ⟨v,he,hr⟩ := cert ⟨t%5,Nat.mod_lt _ (by decide)⟩
  have sound : ∀ i ∈ ([1,3,9] : List ℕ), i ∣ 6561 := by decide
  obtain ⟨s,hs,h⟩ := reachable_sound (ds := [1,3,9]) (by decide) hr
  exact ⟨v.val,by omega,he,s,fun i hi => sound i (hs i hi),h⟩

private lemma five (a : ℕ) : Interval (3^8*5^(a+2)) := by
  induction a with
  | zero => exact fun t lo hi => low t lo (by change 2*t ≤ 164025 at hi; omega)
  | succ a ih =>
    rw [show a+1+2 = a+2+1 by omega, pow_succ 5,← mul_assoc]
    intro t lo hi
    have big : 164025 ≤ 3^8*5^(a+2) := Nat.mul_le_mul_left (3^8) (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a+2))
    by_cases h : 2*t ≤ 3^8*5^(a+2)
    · exact enlarge (ih t lo h) (Nat.dvd_mul_right _ _)
    obtain ⟨d,hd,he,rep⟩ := five_digit t
    have hq := ih ((t-d)/5) (by omega) (by omega)
    have r := Digits.join (show 0 < 5 by decide) (show ¬ 5 ∣ 6561 by decide) (Nat.dvd_mul_right _ _) rep hq
    rwa [show d+(t-d)/5*5 = t by omega] at r

/-- Keep the residue between 23 and 22+p. Its divisors omit p, whereas all divisors
    in the translated quotient representation are multiples of p. -/
private lemma grow {B p : ℕ} (seed : Interval B) (hp : 0 < p) (fresh : ¬p ∣ B)
    (wide : 48*p+48 ≤ B) (i : ℕ) : Interval (B*p^i) := by
  induction i with
  | zero => simpa using seed
  | succ i ih =>
    rw [pow_succ,← mul_assoc]
    intro t lo hi
    by_cases small : 2*t ≤ B*p^i
    · exact enlarge (ih t lo small) (Nat.dvd_mul_right _ _)
    have big := wide.trans (Nat.le_mul_of_pos_right _ (pow_pos hp i))
    have hrem := Nat.mod_lt (t-23) hp
    have hl : 23 ≤ (t-23)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have hu : 2*((t-23)/p) ≤ B*p^i := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans (by omega)
    have d := seed (23+(t-23)%p) (by omega) (by omega)
    have r := Digits.join hp fresh (Nat.dvd_mul_right _ _) d (ih _ hl hu)
    rw [add_assoc,mul_comm ((t-23)/p),Nat.mod_add_div,Nat.add_sub_of_le lo] at r
    exact r

private lemma full {w p q r s t a b i j k l m : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (wp : w.Prime) (hw : 29 ≤ w) (wu : w ≤ 37) (pw : w+2 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (sm : 164025*w*p*q*r*s*t < 10^21) : Interval (3^8*5^(a+2)*w^(b+1)*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)) := by
  have limp : p < 2500 := by
    by_contra! hh
    have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 164025) (show 29 ≤ w by omega)) (show 2500 ≤ p by omega)) (show 2500 ≤ q by omega)) (show 2500 ≤ r by omega)) (show 2500 ≤ s by omega)) (show 2500 ≤ t by omega)
    exact (show ¬164025*29*2500^5 < 10^21 by decide) (u.trans_lt sm)
  have limq : q < 10000 := by
    by_contra! hh
    have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 164025) (show 29 ≤ w by omega)) (show 31 ≤ p by omega)) (show 10000 ≤ q by omega)) (show 10000 ≤ r by omega)) (show 10000 ≤ s by omega)) (show 10000 ≤ t by omega)
    exact (show ¬164025*29*31*10000^4 < 10^21 by decide) (u.trans_lt sm)
  have limr : r < 100000 := by
    by_contra! hh
    have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 164025) (show 29 ≤ w by omega)) (show 31 ≤ p by omega)) (show 33 ≤ q by omega)) (show 100000 ≤ r by omega)) (show 100000 ≤ s by omega)) (show 100000 ≤ t by omega)
    exact (show ¬164025*29*31*33*100000^3 < 10^21 by decide) (u.trans_lt sm)
  have lims : s < 2000000 := by
    by_contra! hh
    have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 164025) (show 29 ≤ w by omega)) (show 31 ≤ p by omega)) (show 33 ≤ q by omega)) (show 35 ≤ r by omega)) (show 2000000 ≤ s by omega)) (show 2000000 ≤ t by omega)
    exact (show ¬164025*29*31*33*35*2000000^2 < 10^21 by decide) (u.trans_lt sm)
  have limt : t < 235000000 := by
    by_contra! hh
    have u := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 164025) (show 29 ≤ w by omega)) (show 31 ≤ p by omega)) (show 33 ≤ q by omega)) (show 35 ≤ r by omega)) (show 37 ≤ s by omega)) (show 235000000 ≤ t by omega)
    exact (show ¬164025*29*31*33*35*37*235000000^1 < 10^21 by decide) (u.trans_lt sm)
  have u0 : 164025 ≤ 3^8*5^(a+2) := Nat.mul_le_mul_left (3^8) (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a+2))
  have fw : ¬w ∣ 3^8*5^(a+2) := by
    rw [wp.dvd_mul]
    exact not_or_intro
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 3 by decide) (by omega) (wp.dvd_of_dvd_pow h))
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 5 by decide) (by omega) (wp.dvd_of_dvd_pow h))
  have u1 := Nat.mul_le_mul u0 ((show 29 ≤ w by omega).trans (Nat.le_self_pow (by omega : b+1 ≠ 0) w))
  have span1 := grow (five a) wp.pos fw (by omega) (b+1)
  have fp : ¬p ∣ 3^8*5^(a+2)*w^(b+1) := by
    refine prime_step pp ?_ wp.pos (by omega)
    rw [pp.dvd_mul]
    exact not_or_intro
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 3 by decide) (by omega) (pp.dvd_of_dvd_pow h))
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 5 by decide) (by omega) (pp.dvd_of_dvd_pow h))
  have u2 := Nat.mul_le_mul u1 ((show 31 ≤ p by omega).trans (Nat.le_self_pow (by omega : i+1 ≠ 0) p))
  have span2 := grow span1 pp.pos fp (by omega) (i+1)
  have fq : ¬q ∣ 3^8*5^(a+2)*w^(b+1)*p^(i+1) := by
    refine prime_step qp ?_ pp.pos (by omega)
    refine prime_step qp ?_ wp.pos (by omega)
    rw [qp.dvd_mul]
    exact not_or_intro
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 3 by decide) (by omega) (qp.dvd_of_dvd_pow h))
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 5 by decide) (by omega) (qp.dvd_of_dvd_pow h))
  have u3 := Nat.mul_le_mul u2 ((show 33 ≤ q by omega).trans (Nat.le_self_pow (by omega : j+1 ≠ 0) q))
  have span3 := grow span2 qp.pos fq (by omega) (j+1)
  have fr : ¬r ∣ 3^8*5^(a+2)*w^(b+1)*p^(i+1)*q^(j+1) := by
    refine prime_step rp ?_ qp.pos (by omega)
    refine prime_step rp ?_ pp.pos (by omega)
    refine prime_step rp ?_ wp.pos (by omega)
    rw [rp.dvd_mul]
    exact not_or_intro
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 3 by decide) (by omega) (rp.dvd_of_dvd_pow h))
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 5 by decide) (by omega) (rp.dvd_of_dvd_pow h))
  have u4 := Nat.mul_le_mul u3 ((show 35 ≤ r by omega).trans (Nat.le_self_pow (by omega : k+1 ≠ 0) r))
  have span4 := grow span3 rp.pos fr (by omega) (k+1)
  have fs : ¬s ∣ 3^8*5^(a+2)*w^(b+1)*p^(i+1)*q^(j+1)*r^(k+1) := by
    refine prime_step sp ?_ rp.pos (by omega)
    refine prime_step sp ?_ qp.pos (by omega)
    refine prime_step sp ?_ pp.pos (by omega)
    refine prime_step sp ?_ wp.pos (by omega)
    rw [sp.dvd_mul]
    exact not_or_intro
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 3 by decide) (by omega) (sp.dvd_of_dvd_pow h))
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 5 by decide) (by omega) (sp.dvd_of_dvd_pow h))
  have u5 := Nat.mul_le_mul u4 ((show 37 ≤ s by omega).trans (Nat.le_self_pow (by omega : l+1 ≠ 0) s))
  have span5 := grow span4 sp.pos fs (by omega) (l+1)
  have ft : ¬t ∣ 3^8*5^(a+2)*w^(b+1)*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1) := by
    refine prime_step tp ?_ sp.pos (by omega)
    refine prime_step tp ?_ rp.pos (by omega)
    refine prime_step tp ?_ qp.pos (by omega)
    refine prime_step tp ?_ pp.pos (by omega)
    refine prime_step tp ?_ wp.pos (by omega)
    rw [tp.dvd_mul]
    exact not_or_intro
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 3 by decide) (by omega) (tp.dvd_of_dvd_pow h))
      (fun h => Nat.not_dvd_of_pos_of_lt (show 0 < 5 by decide) (by omega) (tp.dvd_of_dvd_pow h))
  have span6 := grow span5 tp.pos ft (by omega) (m+1)
  exact span6

private lemma conclude {n : ℕ} (hw : n.Weird) (pos : 0 < n) (dv : 164025 ∣ n)
    (even : 2 ∣ sigma 1 n) (bound : 4920*sigma 1 n < 9841*n)
    (cover : Interval n) (avoid : ∀ x : ℕ, x = 2 ∨ x = 22 → sigma 1 n = 2*n+x → False) : False := by
  have ab := hw.1
  unfold Nat.Abundant at ab
  obtain ⟨x,he⟩ := Nat.exists_eq_add_of_le ab.le
  have eq : sigma 1 n = 2*n+x := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,he]; omega
  apply contradict_weird hw pos he (by omega)
  by_cases smallx : x < 23
  · have h2 : x ≠ 2 := fun h => avoid x (.inl h) eq
    have h22 : x ≠ 22 := fun h => avoid x (.inr h) eq
    exact enlarge (small smallx (by omega) h2 h22) dv
  exact cover x (by omega) (by omega)

private structure Profile (w B S : ℕ) : Prop where
  value : sigma 1 B = S
  pos : 0 < B
  free : ∀ {p : ℕ}, p.Prime → w < p → ¬p ∣ B

private lemma prefix_profile {w B S a b : ℕ} (wp : w.Prime) (hw : 29 ≤ w)
    (eb : B = 3^8*5^a*w^b) (es : S = 9841*(∑ i ∈ range (a+1), 5^i)*(∑ i ∈ range (b+1), w^i))
    (cop : Nat.Coprime (3^8*5^a) (w^b)) : Profile w B S := by
  rw [eb]
  refine ⟨?_,Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos wp.pos _),?_⟩
  · have h : sigma 1 (3^8) = 9841 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
      decide +kernel
    have hc := Nat.Coprime.pow_right a (show Nat.Coprime (3^8) 5 by decide)
    rw [isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one,h,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5),sigma_one_apply_prime_pow wp,es]
  intro p pp hp
  simp only [pp.dvd_mul,not_or]
  exact ⟨⟨fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) (pp.dvd_of_dvd_pow h),
    fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega) (pp.dvd_of_dvd_pow h)⟩,
    fun h => Nat.not_dvd_of_pos_of_lt wp.pos (by omega) (pp.dvd_of_dvd_pow h)⟩

private lemma v29_0_0 : Profile 29 4756725 9152130 :=
  prefix_profile (w := 29) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v31_0_0 : Profile 31 5084775 9762272 :=
  prefix_profile (w := 31) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v37_0_0 : Profile 37 6068925 11592698 :=
  prefix_profile (w := 37) (a := 2) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v29_0_1 : Profile 29 137945025 265716841 :=
  prefix_profile (w := 29) (a := 2) (b := 2) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v29_2_1 : Profile 29 3448625625 6694350091 :=
  prefix_profile (w := 29) (a := 4) (b := 2) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v29_4_1 : Profile 29 86215640625 167410181341 :=
  prefix_profile (w := 29) (a := 6) (b := 2) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v31_2_0 : Profile 31 127119375 245946272 :=
  prefix_profile (w := 31) (a := 4) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v31_2_2 : Profile 31 122161719375 236600313664 :=
  prefix_profile (w := 31) (a := 4) (b := 3) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v31_4_0 : Profile 31 3177984375 6150546272 :=
  prefix_profile (w := 31) (a := 6) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v37_2_0 : Profile 37 151723125 292061198 :=
  prefix_profile (w := 37) (a := 4) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v37_4_0 : Profile 37 3793078125 7303773698 :=
  prefix_profile (w := 37) (a := 6) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

private lemma v37_6_0 : Profile 37 94826953125 182596586198 :=
  prefix_profile (w := 37) (a := 8) (b := 1) (by decide) (by decide) rfl (by decide +kernel) (by decide)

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

private lemma tail_volume {w p q r s t n B S L : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : w < p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (profile : Profile w B S) (coef : (2*B-S)*L ≤ 4*S)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient) (div : B*p*q*r*s*t ∣ n) :
    L^5 ≤ p*q*r*s*t := by
  have fp : ¬ p ∣ B :=
    profile.free pp (by omega)
  have fq : ¬ q ∣ B*p :=
    fresh qp (profile.free qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ B*p*q :=
    fresh rp (fresh rp (profile.free rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p*q*r :=
    fresh sp (fresh sp (fresh sp (profile.free sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have bpos : 0 < B := profile.pos
  have h := proper_bound pos prim (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bpos) (pp.pos)) (qp.pos)) (rp.pos)) (sp.pos)) tp.one_lt div
  rw [append_prime sp fs,
    append_prime rp fr,
    append_prime qp fq,
    append_prime pp fp,profile.value] at h
  rw [show 2*(B*p*q*r*s) = 2*B*p*q*r*s by ring] at h
  have bound := product_bound h coef (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pp.pos) (qp.pos)) (rp.pos)) (sp.pos))
  have lt : L ≤ t := by
    by_contra! ht
    have small : p*q*r*s ≤ t^4 := by
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    exact (Nat.pow_lt_pow_left ht (by decide : 4 ≠ 0)).not_ge (bound.trans small)
  rw [pow_succ]
  exact Nat.mul_le_mul bound lt

private lemma cap_bound {w B S L K p q r s t M n : ℕ}
    (profile : Profile w B S) (coef : (2*B-S)*L ≤ 4*S) (large : 10^21 ≤ B*L^5*K)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : w < p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (pos : 0 < n) (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (ef : n = B*p*q*r*s*t*M) (size : n < 10^21) : M < K := by
  have vol := tail_volume pp qp rp sp tp (by omega) pq qr rs st profile coef pos prim ⟨M,ef⟩
  by_contra! bad
  have le := Nat.mul_le_mul (Nat.mul_le_mul_left B vol) bad
  simp only [← mul_assoc] at le
  exact (large.trans le).not_gt (ef ▸ size)

private def weight (p i : ℕ) := if i = 1 then p+1 else p*p+p+1

private lemma sigma_step {n p i : ℕ} (pp : p.Prime) (fresh : ¬p ∣ n) (hi : 0 < i) (hu : i ≤ 2) :
    sigma 1 (n*p^i) = sigma 1 n * weight p i := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (pp.coprime_pow_of_not_dvd fresh).gcd_eq_one,
      sigma_one_apply_prime_pow pp]
  congr 1
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;>
    simp [weight,Finset.sum_range_succ] <;> ring

private lemma excess_bound {d : ℕ} (hd : 0 < d) (cop : Nat.Coprime (3^8) d)
    (prim : ∀ f ∈ (3^8*d).properDivisors, f.Deficient) :
    sigma 1 (3^8*d) = 9841*sigma 1 d ∧ 4920*sigma 1 (3^8*d) < 9841*(3^8*d) := by
  have a : sigma 1 (3^8) = 9841 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have b : sigma 1 (3^7) = 3280 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    decide +kernel
  have low := proper_bound (Nat.mul_pos (by decide : 0 < 3^8) hd) prim
    (Nat.mul_pos (by decide : 0 < 3^7) hd) (show 1 < 3 by decide) (dvd_of_eq (by ring))
  have cop' := Nat.Coprime.of_dvd_left (show 3^7 ∣ 3^8 by decide) cop
  rw [isMultiplicative_sigma.map_mul_of_coprime cop'.gcd_eq_one,b] at low
  rw [isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,a]
  constructor
  · rfl
  omega

private lemma cop_tail {p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (_hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    {z : ℕ} (hz : 0 < z) (zl : z < p) (i j k l m : ℕ) :
    Nat.Coprime z (p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)) := by
  simp only [Nat.coprime_mul_iff_right]
  exact And.intro (And.intro (And.intro (And.intro ((pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _) ((qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((sp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)) ((tp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz (by omega))).symm.pow_right _)

private lemma even_tail {p q r s t i j k l m : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (h : p^i*q^j*r^k*s^l*t^m < 37136) :
    2 ∣ sigma 1 (p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)) := by
  have fp : ¬ q ∣ p^(i+1) := fun hh =>
    Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (qp.dvd_of_dvd_pow hh)
  have fr : ¬ r ∣ p^(i+1)*q^(j+1) :=
    prime_step rp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (rp.dvd_of_dvd_pow hh)) qp.pos (by omega)
  have fs : ¬ s ∣ p^(i+1)*q^(j+1)*r^(k+1) :=
    prime_step sp (prime_step sp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (sp.dvd_of_dvd_pow hh)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1) :=
    prime_step tp (prime_step tp (prime_step tp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (tp.dvd_of_dvd_pow hh)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime (tp.coprime_pow_of_not_dvd ft).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (sp.coprime_pow_of_not_dvd fs).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (rp.coprime_pow_of_not_dvd fr).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (qp.coprime_pow_of_not_dvd fp).gcd_eq_one]
  have d {a : ℕ} (ap : a.Prime) (ha : 31 ≤ a) : 2 ∣ sigma 1 (a^(0+1)) := by
    rw [pow_one,sigma_one_apply,ap.divisors,Finset.sum_insert (by have := ap.one_lt; simp; omega),Finset.sum_singleton]
    have h := ap.eq_two_or_odd.resolve_left (by omega)
    omega
  apply dvd_mul_of_dvd_left
  by_cases f4 : l = 0
  · exact dvd_mul_of_dvd_right (f4.symm ▸ d sp (by omega)) _
  apply dvd_mul_of_dvd_left
  by_cases c : k = 0
  · exact dvd_mul_of_dvd_right (c.symm ▸ d rp (by omega)) _
  apply dvd_mul_of_dvd_left
  by_cases e : j = 0
  · exact dvd_mul_of_dvd_right (e.symm ▸ d qp (by omega)) _
  by_cases f : i = 0
  · exact dvd_mul_of_dvd_left (f.symm ▸ d pp hp) _
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (hp.trans (Nat.le_self_pow (by omega : i ≠ 0) p))
      ((show 31 ≤ q by omega).trans (Nat.le_self_pow e q)))
    ((show 31 ≤ r by omega).trans (Nat.le_self_pow c r))) ((show 31 ≤ s by omega).trans (Nat.le_self_pow f4 s))) (pow_pos tp.pos m)
  exact False.elim ((show ¬31*31*31*31*1 < 37136 by decide) (low.trans_lt h))

private lemma starts {p q r s t i j k l m : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (_hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (h : ¬3 ∣ sigma 1 (p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1))) (ep : p = 41) (hi : i ≤ 2) : i = 1 := by
  have fp : ¬ q ∣ p^(i+1) := fun hh =>
    Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (qp.dvd_of_dvd_pow hh)
  have fr : ¬ r ∣ p^(i+1)*q^(j+1) :=
    prime_step rp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (rp.dvd_of_dvd_pow hh)) qp.pos (by omega)
  have fs : ¬ s ∣ p^(i+1)*q^(j+1)*r^(k+1) :=
    prime_step sp (prime_step sp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (sp.dvd_of_dvd_pow hh)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1) :=
    prime_step tp (prime_step tp (prime_step tp (fun hh => Nat.not_dvd_of_pos_of_lt pp.pos (by omega) (tp.dvd_of_dvd_pow hh)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime (tp.coprime_pow_of_not_dvd ft).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (sp.coprime_pow_of_not_dvd fs).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (rp.coprime_pow_of_not_dvd fr).gcd_eq_one,
    isMultiplicative_sigma.map_mul_of_coprime (qp.coprime_pow_of_not_dvd fp).gcd_eq_one] at h
  by_contra bad
  apply h
  iterate 4 apply dvd_mul_of_dvd_left
  rw [ep,sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
  rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl <;> decide +kernel

set_option maxRecDepth 14000 in
set_option synthInstance.maxSize 4096 in
private lemma cases_of_small {w a b : ℕ} (cases : w = 29 ∨ w = 31 ∨ w = 37)
    (wp : w.Prime) (lim : 5^a*w^b < 37136)
    (lim29 : w = 29 → 5^a*w^b < 20003) (lim31 : w = 31 → 5^a*w^b < 25417)
    (nc5 : ¬3 ∣ sigma 1 (5^(a+2))) (ncw : ¬3 ∣ sigma 1 (w^(b+1)))
    (nw : ¬w ∣ sigma 1 (5^(a+2))) (nf : ¬5 ∣ sigma 1 (w^(b+1))) :
    (w = 29 ∧ a = 0 ∧ b = 1) ∨
      (w = 29 ∧ a = 2 ∧ b = 1) ∨
      (w = 29 ∧ a = 4 ∧ b = 1) ∨
      (w = 31 ∧ a = 2 ∧ b = 0) ∨
      (w = 31 ∧ a = 2 ∧ b = 2) ∨
      (w = 31 ∧ a = 4 ∧ b = 0) ∨
      (w = 37 ∧ a = 0 ∧ b = 0) ∨
      (w = 37 ∧ a = 2 ∧ b = 0) ∨
      (w = 37 ∧ a = 4 ∧ b = 0) ∨
      (w = 37 ∧ a = 6 ∧ b = 0) := by
  rw [sigma_one_apply_prime_pow wp] at ncw nf
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at nc5 nw
  have w0 : 0 < w := wp.pos
  have asmall : a < 7 := by
    by_contra! bad
    exact (show ¬ 5^7 < 37136 by decide) ((Nat.pow_le_pow_right (by decide) bad).trans_lt
      ((Nat.le_mul_of_pos_right _ (pow_pos w0 b)).trans_lt lim))
  have bsmall : b < 4 := by
    by_contra! bad
    have hu := Nat.le_mul_of_pos_left (w^b) (pow_pos (show 0 < 5 by decide) a)
    exact (show ¬ 29^4 < 37136 by decide) ((Nat.pow_le_pow_left (show 29 ≤ w by omega) _).trans_lt
      ((Nat.pow_le_pow_right w0 bad).trans_lt (hu.trans_lt lim)))
  have check : ∀ W : Fin 38, ∀ A : Fin 7, ∀ C : Fin 4,
      let w := W.val
      let a := A.val
      let b := C.val
      (w = 29 ∨ w = 31 ∨ w = 37) → 5^a*w^b < 37136 →
      (w = 29 → 5^a*w^b < 20003) → (w = 31 → 5^a*w^b < 25417) →
      (¬3 ∣ (∑ i ∈ range (a+2+1), 5^i : ℕ)) → (¬3 ∣ (∑ i ∈ range (b+1+1), w^i : ℕ)) →
      (¬w ∣ (∑ i ∈ range (a+2+1), 5^i : ℕ)) →
      (¬5 ∣ (∑ i ∈ range (b+1+1), w^i : ℕ)) →
      (w = 29 ∧ a = 0 ∧ b = 1) ∨
      (w = 29 ∧ a = 2 ∧ b = 1) ∨
      (w = 29 ∧ a = 4 ∧ b = 1) ∨
      (w = 31 ∧ a = 2 ∧ b = 0) ∨
      (w = 31 ∧ a = 2 ∧ b = 2) ∨
      (w = 31 ∧ a = 4 ∧ b = 0) ∨
      (w = 37 ∧ a = 0 ∧ b = 0) ∨
      (w = 37 ∧ a = 2 ∧ b = 0) ∨
      (w = 37 ∧ a = 4 ∧ b = 0) ∨
      (w = 37 ∧ a = 6 ∧ b = 0) := by
    dsimp only
    decide +kernel
  exact check ⟨w,by omega⟩ ⟨a,asmall⟩ ⟨b,bsmall⟩ cases lim lim29 lim31 nc5 ncw nw nf

private lemma extra_bound {k₀ : ℕ} {p q r s t i j k l m : ℕ}
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (h : p^i*q^j*r^k*s^l*t^m < p^k₀) : i+j+k+l+m < k₀ := by
  have pos : 0 < p := by omega
  by_contra! big
  have low := Nat.pow_le_pow_right pos (show k₀ ≤ i+j+k+l+m from big)
  simp only [pow_add] at low
  exact h.not_ge (low.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (le_refl (p^i)) (Nat.pow_le_pow_left (by omega : p ≤ q) j)) (Nat.pow_le_pow_left (by omega : p ≤ r) k))
    (Nat.pow_le_pow_left (by omega : p ≤ s) l)) (Nat.pow_le_pow_left (by omega : p ≤ t) m)))

private def allowed (i a : ℕ) : Bool :=
  a.gcd (Nat.factorial 30) == 1 && weight a i % 3 != 0 && weight a i % 5 != 0

private def lin : List ℕ :=
  [31,37,43,61,67,73,97,103,127,151,157,163,181,193,211,223,
   241,271,277,283,307,313,331,337,367,373,397,421,433,457,463,487,
   523,541,547,571,577,601,607,613,631,643,661,673,691,727,733,751,
   757,787,811,823,853,877,883,907,937,961,967,991,997,1021,1033,1051,
   1063,1087,1093,1117,1123,1147,1153,1171,1201,1213,1231,1237,1291,1297,1303,1321,
   1327,1333,1381,1423,1447,1453,1471,1483,1531,1543,1567,1591,1597,1621,1627,1657,
   1663,1681,1693,1723,1741,1747,1753,1777,1783,1801,1831,1861,1867,1873,1891,1927,
   1933,1951,1987,1993,2011,2017,2053,2077,2083]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma lin_list : lin = (List.range' 31 (2100-31)).filter (allowed 1) := by
  decide +kernel

private def sqrs : List ℕ :=
  [41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,
   191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,
   383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,
   569,587,593,599,617,641,647,653,659,677,683,701,719]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma sqrs_list : sqrs = (List.range' 31 (720-31)).filter (allowed 2) := by
  decide +kernel

set_option maxRecDepth 16000 in
private def hi : List ℕ :=
  [2113,2131,2137,2143,2161,2173,2203,2221,2251,2257,2263,2281,2287,2293,2311,2341,
   2347,2371,2377,2383,2437,2467,2473,2491,2503,2521,2551,2557,2593,2617,2623,2647,
   2671,2677,2683,2701,2707,2713,2731,2767,2773,2791,2797,2803,2833,2851,2857,2881,
   2887,2911,2917,2923,2953,2971,3001,3007,3037,3061,3067,3121,3127,3163,3181,3187,
   3193,3217,3253,3271,3301,3307,3313,3331,3337,3343,3361,3373,3391,3397,3403,3433,
   3457,3463,3481,3511,3517,3541,3547,3571,3583,3607,3613,3631,3637,3643,3673,3691,
   3697,3721,3727,3733,3763,3793,3811,3823,3847,3853,3877,3901,3907,3931,3937,3943,
   3967,4003,4021,4027,4033,4051,4057,4087,4093,4111,4141,4153,4171,4177,4183,4201,
   4231,4243,4261,4273,4297,4327,4357,4363,4387,4423,4441,4447,4453,4483,4507,4513,
   4561,4567,4591,4597,4603,4621,4633,4651,4657,4663,4681,4687,4717,4723,4747,4783,
   4801,4813,4831,4861,4867,4891,4897,4903,4933,4951,4957,4987,4993,5011,5023,5041,
   5053,5077,5101,5107,5113,5143,5167,5197,5227,5233,5251,5281,5293,5311,5323,5347,
   5353,5371,5407,5413,5431,5437,5443,5461,5503,5521,5527,5557,5563,5581,5587,5611,
   5617,5623,5641,5647,5653,5671,5683,5701,5737,5743,5767,5791,5821,5827,5851,5857,
   5881,5893,5917,5923,5953,5977,5983,6007,6031,6037,6043,6067,6073,6091,6121,6133,
   6151,6157,6163,6211,6217,6241,6247,6271,6277,6283,6301,6313,6337,6343,6361,6367,
   6373,6397,6421,6427,6451,6481,6493,6541,6547,6553,6571,6577,6607,6637,6661,6667,
   6673,6691,6697,6703,6733,6751,6763,6781,6793,6823,6841,6847,6871,6883,6901,6907,
   6913,6943,6961,6967,6991,6997,7003,7027,7057,7081,7093,7141,7171,7177,7207,7213,
   7237,7243,7261,7297,7303,7321,7333,7351,7363,7387,7393,7411,7417,7471,7477,7507,
   7537,7561,7573,7591,7597,7603,7621,7663,7681,7687,7717,7723,7741,7747,7753,7783,
   7807,7831,7867,7873,7897,7921,7927,7933,7951,7957,7963,7993,8011,8017,8023,8053,
   8077,8083,8101,8131,8137,8161,8167,8191,8221,8233,8251,8263,8287,8293,8311,8317,
   8353,8377,8383,8401,8413,8431,8443,8461,8467,8473,8521,8527,8557,8563,8581,8587,
   8611,8623,8641,8647,8677,8707,8713,8731,8737,8761,8773,8791,8803,8821,8851,8863,
   8881,8887,8893,8917,8923,8941,8971,8977,9001,9007,9013,9043,9067,9073,9091,9103,
   9127,9133,9151,9157,9181,9187,9211,9241,9271,9277,9283,9301,9307,9313,9337,9343,
   9391,9397,9403,9421,9433,9463,9487,9511,9517,9523,9547,9553,9577,9601,9613,9631,
   9643,9661,9697,9703,9721,9727,9733,9781,9787,9811,9817,9847,9853,9871,9883,9901,
   9907,9931,9943,9967,9973,9991,10027,10033,10057,10093,10111,10117,10123,10141,10147,10177,
   10201,10207,10243,10261,10267,10273,10291,10303,10321,10333,10357,10363,10441,10447,10453,10471,
   10477,10501,10513,10531,10537,10561,10567,10573,10597,10627,10651,10657,10663,10687,10711,10723,
   10753,10771,10783,10807,10831,10837,10861,10867,10873,10891,10903,10921,10951,10957,10981,10987,
   10993,11023,11041,11047,11071,11083,11113,11131,11161,11173,11197,11227,11233,11251,11257,11287,
   11311,11317,11353,11371,11377,11383,11413,11437,11443,11461,11467,11491,11497,11503,11521,11527,
   11551,11563,11581,11587,11593,11617,11623,11653,11677,11701,11731,11743,11773,11797,11821,11827,
   11833,11857,11863,11881,11887,11911,11923,11941,11953,11971,12007,12013,12031,12037,12043,12073,
   12091,12097,12127,12157,12163,12193,12211,12241,12247,12253,12277,12283,12301,12307,12343,12361,
   12367,12373,12391,12403,12421,12433,12451,12457,12487,12511,12517,12541,12547,12553,12577,12583,
   12601,12613,12637,12643,12667,12697,12703,12721,12751,12757,12763,12781,12823,12841,12853,12871,
   12877,12907,12913,12931,12967,12973,12997,13003,13033,13051,13063,13081,13093,13147,13171,13177,
   13183,13201,13207,13213,13231,13261,13267,13291,13297,13303,13327,13333,13381,13393,13411,13417,
   13423,13441,13477,13483,13513,13537,13561,13567,13591,13597,13603,13621,13627,13633,13681,13687,
   13693,13711,13723,13747,13771,13801,13807,13831,13837,13843,13861,13873,13903,13921,13933,13963,
   13987,14011,14017,14023,14071,14083,14101,14107,14137,14143,14167,14173,14197,14221,14227,14233,
   14251,14257,14281,14293,14317,14323,14341,14347,14353,14401,14407,14431,14437,14461,14473,14491,
   14503,14527,14533,14551,14557,14563,14593,14617,14647,14653,14683,14701,14713,14731,14737,14767,
   14797,14803,14821,14827,14851,14857,14863,14887,14893,14923,14941,14947,14983,15007,15013,15031,
   15061,15073,15091,15097,15121,15133,15151,15163,15187,15193,15217,15241,15247,15271,15277,15307,
   15313,15331,15343,15361,15373,15391,15397,15403,15427,15451,15481,15493,15511,15517,15541,15553,
   15577,15583,15601,15607,15643,15661,15667,15703,15721,15727,15733,15781,15787,15811,15817,15823,
   15853,15871,15877,15901,15907,15913,15931,15937,15943,15973,15991,16021,16033,16057,16063,16087,
   16111,16117,16141,16147,16171,16183,16213,16231,16243,16267,16273,16297,16333,16351,16363,16381,
   16411,16417,16441,16447,16453,16477,16483,16531,16543,16561,16567,16573,16591,16603,16633,16651,
   16657,16693,16717,16741,16747,16771,16801,16831,16837,16843,16867,16873,16897,16903,16921,16927,
   16957,16963,16981,16987,16993]

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 40000 in
private lemma hi_list : hi = (List.range' 2100 (17000-2100)).filter (allowed 1) := by
  decide +kernel

private def primes : List (ℕ × ℕ) := (lin.map fun p => (p,1)) ++ (sqrs.map fun p => (p,2))

private def groups : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(31,163,[(31,1),(37,1),(43,1),(61,1),(67,1),(73,1),(97,1),(103,1),(127,1),(151,1),(157,1),(163,1)]),
   (181,337,[(181,1),(193,1),(211,1),(223,1),(241,1),(271,1),(277,1),(283,1),(307,1),(313,1),(331,1),(337,1)]),
   (367,571,[(367,1),(373,1),(397,1),(421,1),(433,1),(457,1),(463,1),(487,1),(523,1),(541,1),(547,1),(571,1)]),
   (577,751,[(577,1),(601,1),(607,1),(613,1),(631,1),(643,1),(661,1),(673,1),(691,1),(727,1),(733,1),(751,1)]),
   (757,991,[(757,1),(787,1),(811,1),(823,1),(853,1),(877,1),(883,1),(907,1),(937,1),(961,1),(967,1),(991,1)]),
   (997,1171,[(997,1),(1021,1),(1033,1),(1051,1),(1063,1),(1087,1),(1093,1),(1117,1),(1123,1),(1147,1),(1153,1),(1171,1)]),
   (1201,1423,[(1201,1),(1213,1),(1231,1),(1237,1),(1291,1),(1297,1),(1303,1),(1321,1),(1327,1),(1333,1),(1381,1),(1423,1)]),
   (1447,1657,[(1447,1),(1453,1),(1471,1),(1483,1),(1531,1),(1543,1),(1567,1),(1591,1),(1597,1),(1621,1),(1627,1),(1657,1)]),
   (1663,1861,[(1663,1),(1681,1),(1693,1),(1723,1),(1741,1),(1747,1),(1753,1),(1777,1),(1783,1),(1801,1),(1831,1),(1861,1)]),
   (1867,2077,[(1867,1),(1873,1),(1891,1),(1927,1),(1933,1),(1951,1),(1987,1),(1993,1),(2011,1),(2017,1),(2053,1),(2077,1)]),
   (2083,2083,[(2083,1)]),
   (41,137,[(41,2),(47,2),(53,2),(59,2),(71,2),(83,2),(89,2),(101,2),(107,2),(113,2),(131,2),(137,2)]),
   (149,263,[(149,2),(167,2),(173,2),(179,2),(191,2),(197,2),(227,2),(233,2),(239,2),(251,2),(257,2),(263,2)]),
   (269,419,[(269,2),(281,2),(293,2),(311,2),(317,2),(347,2),(353,2),(359,2),(383,2),(389,2),(401,2),(419,2)]),
   (431,563,[(431,2),(443,2),(449,2),(461,2),(467,2),(479,2),(491,2),(503,2),(509,2),(521,2),(557,2),(563,2)]),
   (569,701,[(569,2),(587,2),(593,2),(599,2),(617,2),(641,2),(647,2),(653,2),(659,2),(677,2),(683,2),(701,2)]),
   (719,719,[(719,2)])]

set_option maxRecDepth 6000 in
private lemma grouped {p i : ℕ} (mem : (p,i) ∈ primes) :
    ∃ g ∈ groups, 31 ≤ g.1 ∧ g.1 ≤ p ∧ p ≤ g.2.1 ∧ (p,i) ∈ g.2.2 := by
  have cover : groups.flatMap (fun g => g.2.2) = primes := by decide +kernel
  have bounds : groups.all (fun g => g.2.2.all (fun x => decide (31 ≤ g.1 ∧ g.1 ≤ x.1 ∧ x.1 ≤ g.2.1))) = true := by decide +kernel
  rw [← cover] at mem
  obtain ⟨g,hg,hp⟩ := List.mem_flatMap.mp mem
  simp only [List.all_eq_true, decide_eq_true_eq] at bounds
  obtain ⟨a,b,c⟩ := bounds g hg (p,i) hp
  exact ⟨g,hg,a,b,c,hp⟩

private def last (T M : ℕ) : Bool :=
  decide (M ≤ T) ||
    (T%(M-T) != 2%(M-T) && T%(M-T) != 22%(M-T) &&
     let t := T/(M-T)+1
     let lhs := T*(t*t+t+1)
     let rhs := M*(t*t)
     lhs != rhs+2 && lhs != rhs+22)

private def row (v T M : ℕ) : Bool :=
  groups.all fun g => decide (g.2.1 ≤ v) || decide (2*M ≤ (M-T)*g.1) ||
    g.2.2.all fun (s,l) => decide (s ≤ v) || last (T * weight s l) (M*s^l)

private def wideRow (v T M : ℕ) : Bool :=
  hi.all fun s => decide (s ≤ v) || last (T * weight s 1) (M*s^1)

private def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, v, T, M => decide (M ≤ T) || decide (2*10^21*(M-T)^2 ≤ M*T^2) ||
    (row v T M && (decide (2*10^21 ≤ M*2100^2) || decide (T*2100^2 ≤ M*2099^2) || wideRow v T M))
  | k+1, v, T, M => groups.all fun g =>
    decide (g.2.1 ≤ v) || decide (T*g.1^(k+3) ≤ M*(g.1-1)^(k+3)) || decide (2*10^21 ≤ M*g.1^(k+3)) ||
    g.2.2.all fun (p,i) => decide (p ≤ v) ||
    decide (T*weight p i*p^(k+2) ≤ M*p^i*(p-1)^(k+2)) || decide (2*10^21 ≤ M*p^i*p^(k+2)) ||
    walk k p (T*weight p i) (M*p^i)

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert0 : walk 3 30 265716841 275890050 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert1 : walk 3 30 6694350091 6897251250 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert2 : walk 3 30 167410181341 172431281250 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert3 : walk 3 30 245946272 254238750 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert4 : walk 3 30 236600313664 244323438750 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert5 : walk 3 30 6150546272 6355968750 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert6 : walk 2 41 19974218654 20403725850 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert7 : walk 2 41 503221444154 510093146250 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert8 : walk 2 41 12584402081654 12752328656250 = true := by decide +kernel

set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private lemma cert9 : walk 2 41 314613918019154 318808216406250 = true := by decide +kernel

private lemma candidate {p i : ℕ} (pp : p.Prime) (lo : 31 ≤ p) (lim : p < 17000)
    (sq : i = 2 → p < 720) (hi' : 0 < i) (ui : i ≤ 2)
    (h3 : ¬3 ∣ weight p i) (h5 : ¬5 ∣ weight p i) :
    (p < 2100 → (p,i) ∈ primes) ∧ (2100 ≤ p → p ∈ hi ∧ i = 1) := by
  have cop := (pp.coprime_factorial_of_lt (show 30 < p by omega)).gcd_eq_one
  have good : allowed i p = true := by
    simp [allowed,cop,show weight p i % 3 ≠ 0 from fun h => h3 (Nat.dvd_of_mod_eq_zero h),
      show weight p i % 5 ≠ 0 from fun h => h5 (Nat.dvd_of_mod_eq_zero h)]
  constructor
  · intro small
    rw [primes,List.mem_append,lin_list,sqrs_list]
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · exact .inl (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨List.mem_range'.mpr ⟨p-31,by omega,by omega⟩,good⟩,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨p,List.mem_filter.mpr
        ⟨List.mem_range'.mpr ⟨p-31,by omega,by omega⟩,good⟩,rfl⟩)
  intro large
  have ii : i = 1 := by omega
  subst i
  rw [hi_list]
  exact ⟨List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨p-2100,by omega,by omega⟩,good⟩,rfl⟩

private lemma single_ratio {p a i : ℕ} (hp : 0 < p) (ha : a ≤ p) (hi : 0 < i) (ui : i ≤ 2) :
    weight p i*(a-1) ≤ a*p^i := by
  have H : weight p i*(p-1) ≤ p*p^i := by
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;>
      simp only [weight,if_true,show (2:ℕ) ≠ 1 by decide,if_false,pow_one,sq,Nat.mul_sub,mul_one] <;>
      simp only [add_mul,one_mul,← mul_assoc] <;> omega
  have h : p*(a-1) ≤ (p-1)*a := by rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]; omega
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = weight p i*(p*(a-1)) := by ring
    _ ≤ weight p i*((p-1)*a) := Nat.mul_le_mul_left _ h
    _ = weight p i*(p-1)*a := by rw [mul_assoc]
    _ ≤ p*p^i*a := Nat.mul_le_mul_right _ H
    _ = _ := by ring

private lemma advance {k v p i T M W V : ℕ} (h : walk (k+1) v T M = true)
    (ord : v < p) (mem : (p,i) ∈ primes) (lo : 31 ≤ p) (ip : 0 < i) (iu : i ≤ 2)
    (ab : M*p^i*V < T*weight p i*W) (size : M*p^i*V < 2*10^21)
    (ratio : W*(p-1)^(k+2) ≤ p^(k+2)*V) (low : p^(k+2) ≤ V) :
    walk k p (T*weight p i) (M*p^i) = true := by
  have hi : M*p^i*(p-1)^(k+2) < T*weight p i*p^(k+2) := by
    have pos : 0 < (p-1)^(k+2) := pow_pos (by omega) _
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le V)
    calc
      M*p^i*(p-1)^(k+2)*V = M*p^i*V*(p-1)^(k+2) := by ring
      _ < T*weight p i*W*(p-1)^(k+2) := Nat.mul_lt_mul_of_pos_right ab pos
      _ ≤ T*weight p i*p^(k+2)*V := by simpa only [mul_assoc] using Nat.mul_le_mul_left (T*weight p i) ratio
  have lo : M*p^i*p^(k+2) < 2*10^21 := (Nat.mul_le_mul_left _ low).trans_lt size
  obtain ⟨g,hg,lb,lg,ug,hpg⟩ := grouped mem
  have big : M*g.1^(k+3) < 2*10^21 := by
    have v' := (Nat.pow_le_pow_left lg (k+2)).trans low
    rw [show k+3 = 1+(k+2) by omega,pow_add,pow_one,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left M (lg.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) ip))) v').trans_lt size
  have sm : M*(g.1-1)^(k+3) < T*g.1^(k+3) := by
    have comp : (g.1-1)*p ≤ g.1*(p-1) := by
      rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
      omega
    have h1 := Nat.pow_le_pow_left comp (k+2)
    rw [mul_pow,mul_pow] at h1
    have h2 : W*(g.1-1)^(k+2) ≤ g.1^(k+2)*V := by
      apply le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < p) (k+2))
      calc
        _ = W*((g.1-1)^(k+2)*p^(k+2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
        _ = g.1^(k+2)*(W*(p-1)^(k+2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ratio
        _ = _ := by ring
    have h3 := single_ratio (by omega : 0 < p) lg ip iu
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p^i*V))
    calc
      _ = M*p^i*V*(g.1-1)^(k+3) := by ring
      _ < T*weight p i*W*(g.1-1)^(k+3) := Nat.mul_lt_mul_of_pos_right ab (pow_pos (by omega) _)
      _ = T*((weight p i*(g.1-1))*(W*(g.1-1)^(k+2))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h2)
      _ = _ := by ring
  have skip : ¬g.2.1 ≤ v := by omega
  rw [walk,List.all_eq_true] at h
  have h' := h g hg
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,skip,sm.not_ge,big.not_ge,false_or] at h'
  simpa only [ord.not_ge,hi.not_ge,lo.not_ge,false_or] using h' (p,i) hpg

private lemma step {a p i V W D E : ℕ} (h : W*D ≤ E*V) (hp : 0 < p) (ha : a ≤ p)
    (hi : 0 < i) (ui : i ≤ 2) : W*weight p i*(D*(a-1)) ≤ E*a*(V*p^i) := by
  rw [mul_mul_mul_comm W,mul_mul_mul_comm E]
  exact Nat.mul_le_mul h (single_ratio hp ha hi ui)

private lemma terminal {T M t i x : ℕ} (hx : x = 2 ∨ x = 22)
    (hh : 22 < T) (ht : 0 < t) (hi : 0 < i) (ui : i ≤ 2)
    (eq : T*weight t i = M*t^i+x) (hd : T < M) (chk : last T M = true) : False := by
  simp only [last,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at chk
  obtain ⟨⟨a,b⟩,c,d⟩ := chk.resolve_left hd.not_ge
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
  · simp only [weight,if_true,pow_one,mul_add,mul_one] at eq
    have he : T = (M-T)*t+x := by rw [Nat.sub_mul]; omega
    have hr : T%(M-T) = x%(M-T) := by
      conv_lhs => lhs; rw [he]
      rw [Nat.mul_add_mod_self_left]
    rcases hx with rfl|rfl
    · exact a hr
    exact b hr
  simp only [weight,show (2:ℕ) ≠ 1 by decide,if_false,sq] at eq
  have hd' : 0 < M-T := by omega
  have he : (M-T)*t*t+x = T*t+T := by
    rw [mul_assoc,Nat.sub_mul]
    simp only [mul_add,mul_one] at eq
    omega
  have lo : T/(M-T) < t := by
    apply (Nat.div_lt_iff_lt_mul hd').mpr
    rw [mul_comm]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le t)
    omega
  have hi : t ≤ T/(M-T)+1 := by
    by_contra! bad
    have h := (Nat.div_lt_iff_lt_mul hd').mp (show T/(M-T) < t-1 by omega)
    rw [mul_comm,Nat.mul_sub,mul_one] at h
    have h' := Nat.mul_le_mul_right t (show T+(M-T) ≤ (M-T)*t by omega)
    rw [add_mul] at h'
    omega
  have et : T/(M-T)+1 = t := by omega
  rw [et] at c d
  rcases hx with rfl|rfl
  · exact c eq
  exact d eq

private lemma terminal_row {T M s t l m x : ℕ} (hx : x = 2 ∨ x = 22)
    (eq : T*weight s l*weight t m = M*s^l*t^m+x) (hd : T*weight s l < M*s^l)
    (size : M*s^l*t^m < 2*10^21) (st : s+2 ≤ t) (sp : 31 ≤ s)
    (hl : 0 < l) (ul : l ≤ 2) (hm : 0 < m) (um : m ≤ 2)
    (hh : 22 < T*weight s l)
    (row_s : (s < 2100 → (s,l) ∈ primes) ∧ (2100 ≤ s → s ∈ hi ∧ l = 1))
    {r : ℕ} (rs : r+2 ≤ s) (h : walk 0 r T M = true) : False := by
  have hs : 0 < s := by omega
  have ht : 0 < t := by omega
  have le : s^l ≤ weight s l := by
    rcases (show l = 1 ∨ l = 2 by omega) with rfl|rfl <;>
      simp only [weight,if_true,show (2:ℕ) ≠ 1 by decide,if_false,pow_one,sq] <;> omega
  have lt : T < M := by
    by_contra! bad
    exact hd.not_ge (Nat.mul_le_mul bad le)
  have hsm : M*s^2 < 2*10^21 := by
    rw [sq,← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left M (by simpa using Nat.pow_le_pow_right hs hl))
      (le_trans (show s ≤ t by omega) (by simpa using Nat.pow_le_pow_right ht hm))).trans_lt size
  have bad : M*T^2 < 2*10^21*(M-T)^2 := by
    have ht : T < (M-T)*s := by
      rw [Nat.sub_mul]
      rcases (show l = 1 ∨ l = 2 by omega) with rfl|rfl
      · simp only [weight,if_true,pow_one,mul_add,mul_one] at hd; omega
      simp only [weight,show (2:ℕ) ≠ 1 by decide,if_false,sq,mul_add,mul_one,← mul_assoc] at hd
      have hh : T*s+T < M*s := by
        apply lt_of_mul_lt_mul_right _ (Nat.zero_le s)
        rw [add_mul]; omega
      omega
    calc
      _ ≤ M*((M-T)*s)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht.le _)
      _ = M*s^2*(M-T)^2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hsm (pow_pos (by omega) _)
  simp only [walk,row,wideRow,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    lt.not_ge,bad.not_ge,false_or] at h
  apply terminal hx hh ht hm um eq hd
  have guard : (M-T)*s < 2*M := by
    have h1 := single_ratio hs (le_refl s) hl ul
    have h2 := single_ratio ht (show s ≤ t by omega) hm um
    have h : M*(s-1)^2 < T*s^2 := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s^l*t^m))
      calc
        M*(s-1)^2*(s^l*t^m) = M*s^l*t^m*(s-1)^2 := by ring
        _ < T*weight s l*weight t m*(s-1)^2 := by
          apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) _); omega
        _ = T*((weight s l*(s-1))*(weight t m*(s-1))) := by ring
        _ ≤ T*((s*s^l)*(s*t^m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ = _ := by ring
    rw [Nat.sub_mul]
    have h' : M*s < T*s+2*M := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le s)
      have heq : (s-1)^2+2*s = s*s+1 := by
        obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
        rw [hz,Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
      have he := congrArg (M*·) heq
      rw [mul_add,mul_add,mul_one] at he
      rw [sq s] at h
      rw [add_mul,mul_assoc T s s,mul_assoc M s s,show 2*M*s = M*(2*s) by ring]
      omega
    omega
  by_cases small : s < 2100
  · obtain ⟨g,hg,_,lg,ug,msg⟩ := grouped (row_s.1 small)
    have hg' := h.1 g hg
    have low : (M-T)*g.1 < 2*M := (Nat.mul_le_mul_left _ lg).trans_lt guard
    exact ((hg'.resolve_left (not_or_intro (by omega) low.not_ge)) (s,l) msg).resolve_left (by omega)
  have hi : M*2100^2 < 2*10^21 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2100 ≤ s by omega) _)).trans_lt hsm
  have ratio : M*2099^2 < T*2100^2 := by
    have h1 := single_ratio hs (show 2100 ≤ s by omega) hl ul
    have h2 := single_ratio ht (show 2100 ≤ t by omega) hm um
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (s^l*t^m))
    calc
      M*2099^2*(s^l*t^m) = M*s^l*t^m*2099^2 := by ring
      _ < T*weight s l*weight t m*2099^2 := by
        apply Nat.mul_lt_mul_of_pos_right _ (by decide); omega
      _ = T*((weight s l*(2100-1))*(weight t m*(2100-1))) := by rw [show (2100:ℕ)-1=2099 by decide]; ring
      _ ≤ T*((2100*s^l)*(2100*t^m)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = _ := by ring
  obtain ⟨mem,rfl⟩ := row_s.2 (by omega)
  exact (h.2.resolve_left (not_or_intro hi.not_ge ratio.not_ge) s mem).resolve_left (by omega)

set_option maxHeartbeats 2400000 in
private lemma avoid {p q r s t i j k l m B S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ui : i ≤ 2) (uj : j ≤ 2) (uk : k ≤ 2) (ul : l ≤ 2) (um : m ≤ 2)
    (hb : 15 ∣ B) (low : 127119375*31 ≤ B*p^i) (cert : walk 3 30 S (2*B) = true ∨
      walk 2 p (S*weight p i) (2*B*p^i) = true)
    {x : ℕ} (hx : x = 2 ∨ x = 22)
    (hd : S*weight p i*weight q j*weight r k*weight s l < 2*B*p^i*q^j*r^k*s^l)
    (hh : 22 < S*weight p i*weight q j*weight r k*weight s l)
    (size : 2*B*p^i*q^j*r^k*s^l*t^m < 2*10^21) (eq : S*weight p i*weight q j*weight r k*weight s l*weight t m = 2*B*p^i*q^j*r^k*s^l*t^m+x) : False := by
  have ab : 2*B*p^i*q^j*r^k*s^l*t^m < S*weight p i*weight q j*weight r k*weight s l*weight t m := by rw [eq]; omega
  have gp : p ≤ p^i := by simpa using Nat.pow_le_pow_right pp.pos hi
  have gq : q ≤ q^j := by simpa using Nat.pow_le_pow_right qp.pos hj
  have gr : r ≤ r^k := by simpa using Nat.pow_le_pow_right rp.pos hk
  have gs : s ≤ s^l := by simpa using Nat.pow_le_pow_right sp.pos hl
  have gt : t ≤ t^m := by simpa using Nat.pow_le_pow_right tp.pos hm
  have base := Nat.mul_le_mul_left 2 low
  rw [← mul_assoc 2 B] at base
  have rlim : r < 2100 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 31 ≤ q^j by exact le_trans (by omega : 31 ≤ q) gq)) (show 2100 ≤ r^k by exact le_trans (by omega : 2100 ≤ r) gr)) (show 2100 ≤ s^l by exact le_trans (by omega : 2100 ≤ s) gs)) (show 2100 ≤ t^m by exact le_trans (by omega : 2100 ≤ t) gt)
    exact (show ¬2*127119375*31^2*2100^3 < 2*10^21 by decide) (h.trans_lt size)
  have slim : s < 17000 := by
    by_contra! hh
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 31 ≤ q^j by exact le_trans (by omega : 31 ≤ q) gq)) (show 31 ≤ r^k by exact le_trans (by omega : 31 ≤ r) gr)) (show 17000 ≤ s^l by exact le_trans (by omega : 17000 ≤ s) gs)) (show 17000 ≤ t^m by exact le_trans (by omega : 17000 ≤ t) gt)
    exact (show ¬2*127119375*31^3*17000^2 < 2*10^21 by decide) (h.trans_lt size)
  have sqi : i = 2 → p < 720 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 720 ≤ q^j by exact le_trans (by omega : 720 ≤ q) gq)) (show 720 ≤ r^k by exact le_trans (by omega : 720 ≤ r) gr)) (show 720 ≤ s^l by exact le_trans (by omega : 720 ≤ s) gs)) (show 720 ≤ t^m by exact le_trans (by omega : 720 ≤ t) gt)
    exact (show ¬2*(127119375*31)*720^4 < 2*10^21 by decide) (h.trans_lt size)
  have sqj : j = 2 → q < 720 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 720^2 ≤ q^j by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 31 ≤ r^k by exact le_trans (by omega : 31 ≤ r) gr)) (show 720 ≤ s^l by exact le_trans (by omega : 720 ≤ s) gs)) (show 720 ≤ t^m by exact le_trans (by omega : 720 ≤ t) gt)
    exact (show ¬2*127119375*31^2*720^4 < 2*10^21 by decide) (h.trans_lt size)
  have sqk : k = 2 → r < 720 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 31 ≤ q^j by exact le_trans (by omega : 31 ≤ q) gq)) (show 720^2 ≤ r^k by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 720 ≤ s^l by exact le_trans (by omega : 720 ≤ s) gs)) (show 720 ≤ t^m by exact le_trans (by omega : 720 ≤ t) gt)
    exact (show ¬2*127119375*31^2*720^4 < 2*10^21 by decide) (h.trans_lt size)
  have sql : l = 2 → s < 720 := by
    intro ii
    by_contra! big
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (base) (show 31 ≤ q^j by exact le_trans (by omega : 31 ≤ q) gq)) (show 31 ≤ r^k by exact le_trans (by omega : 31 ≤ r) gr)) (show 720^2 ≤ s^l by rw [ii]; exact Nat.pow_le_pow_left big _)) (show 720 ≤ t^m by exact le_trans (by omega : 720 ≤ t) gt)
    exact (show ¬2*127119375*31^3*720^3 < 2*10^21 by decide) (h.trans_lt size)
  have h3 : ¬3 ∣ S*weight p i*weight q j*weight r k*weight s l*weight t m := by
    have d3 : 3 ∣ B := dvd_trans (by decide) hb
    rw [eq,Nat.dvd_add_right (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right d3 2)]
    rcases hx with rfl|rfl <;> decide
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at h3
  obtain ⟨⟨⟨⟨⟨_,p3⟩,q3⟩,r3⟩,s3⟩,_⟩ := h3
  have h5 : ¬5 ∣ S*weight p i*weight q j*weight r k*weight s l*weight t m := by
    have d5 : 5 ∣ B := dvd_trans (by decide) hb
    rw [eq,Nat.dvd_add_right (by
      iterate 5 apply dvd_mul_of_dvd_left
      exact dvd_mul_of_dvd_right d5 2)]
    rcases hx with rfl|rfl <;> decide
  simp only [(show Nat.Prime 5 by decide).dvd_mul,not_or] at h5
  obtain ⟨⟨⟨⟨⟨_,p5⟩,q5⟩,r5⟩,s5⟩,_⟩ := h5
  have mp := candidate pp (by omega) (by omega) sqi hi ui p3 p5
  have mq := candidate qp (by omega) (by omega) sqj hj uj q3 q5
  have mr := candidate rp (by omega) (by omega) sqk hk uk r3 r5
  have ms := candidate sp (by omega) (by omega) sql hl ul s3 s5
  have a1 : walk 2 p (S*weight p i) (2*B*p^i) = true := by
    rcases cert with cert|h
    case inr => exact h
    apply advance (W := weight q j*weight r k*weight s l*weight t m) (V := q^j*r^k*s^l*t^m) cert (by omega) (mp.1 (by omega)) (by omega) hi ui
    · simpa only [← mul_assoc] using ab
    · simpa only [← mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) qp.pos (by omega : p ≤ q) hj uj
      have b2 := step b1 rp.pos (by omega : p ≤ r) hk uk
      have b3 := step b2 sp.pos (by omega : p ≤ s) hl ul
      have b4 := step b3 tp.pos (by omega : p ≤ t) hm um
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 2+2 = 4 by decide] using b4
    · change p^4 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show p ≤ q by omega).trans gq) ((show p ≤ r by omega).trans gr)) ((show p ≤ s by omega).trans gs)) ((show p ≤ t by omega).trans gt)
  have a2 : walk 1 q (S*weight p i*weight q j) (2*B*p^i*q^j) = true := by
    apply advance (W := weight r k*weight s l*weight t m) (V := r^k*s^l*t^m) a1 (by omega) (mq.1 (by omega)) (by omega) hj uj
    · simpa only [← mul_assoc] using ab
    · simpa only [← mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) rp.pos (by omega : q ≤ r) hk uk
      have b2 := step b1 sp.pos (by omega : q ≤ s) hl ul
      have b3 := step b2 tp.pos (by omega : q ≤ t) hm um
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 1+2 = 3 by decide] using b3
    · change q^3 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((show q ≤ r by omega).trans gr) ((show q ≤ s by omega).trans gs)) ((show q ≤ t by omega).trans gt)
  have a3 : walk 0 r (S*weight p i*weight q j*weight r k) (2*B*p^i*q^j*r^k) = true := by
    apply advance (W := weight s l*weight t m) (V := s^l*t^m) a2 (by omega) (mr.1 (by omega)) (by omega) hk uk
    · simpa only [← mul_assoc] using ab
    · simpa only [← mul_assoc] using size
    · have b1 := step (show 1*1 ≤ 1*1 by decide) sp.pos (by omega : r ≤ s) hl ul
      have b2 := step b1 tp.pos (by omega : r ≤ t) hm um
      simpa only [pow_succ,pow_zero,one_mul,mul_one,show 0+2 = 2 by decide] using b2
    · change r^2 ≤ _
      simp only [pow_succ,pow_zero,one_mul]
      exact Nat.mul_le_mul ((show r ≤ s by omega).trans gs) ((show r ≤ t by omega).trans gt)
  exact terminal_row hx eq hd size st (by omega) hl ul hm um hh ms rs a3

private lemma end_case {p q r s t i j k l m B S : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (hp : 31 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (ui : i ≤ 2) (uj : j ≤ 2) (uk : k ≤ 2) (ul : l ≤ 2) (um : m ≤ 2)
    {w : ℕ} (profile : Profile w B S) (pw : w < p) (dv : 15 ∣ B) (low : 127119375*31 ≤ B*p^i) (cert : walk 3 30 S (2*B) = true ∨
      walk 2 p (S*weight p i) (2*B*p^i) = true) (ss : 22 < S)
    {x : ℕ} (hx : x = 2 ∨ x = 22)
    (size : B*p^i*q^j*r^k*s^l*t^m < 10^21) (prim : ∀ d ∈ (B*p^i*q^j*r^k*s^l*t^m).properDivisors, d.Deficient)
    (eq : sigma 1 (B*p^i*q^j*r^k*s^l*t^m) = 2*(B*p^i*q^j*r^k*s^l*t^m)+x) : False := by
  have bp : 0 < B := profile.pos
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (bp) (pow_pos pp.pos i)) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)
  have hd := proper_bound (Nat.mul_pos pos (pow_pos tp.pos m)) prim pos
    (show 1 < t^m by exact lt_of_lt_of_le tp.one_lt (by simpa using Nat.pow_le_pow_right tp.pos hm)) (dvd_refl _)
  have fp : ¬ p ∣ B :=
    profile.free pp (by omega)
  have fq : ¬ q ∣ B*p^i :=
    prime_step qp (profile.free qp (by omega)) pp.pos (by omega)
  have fr : ¬ r ∣ B*p^i*q^j :=
    prime_step rp (prime_step rp (profile.free rp (by omega)) pp.pos (by omega)) qp.pos (by omega)
  have fs : ¬ s ∣ B*p^i*q^j*r^k :=
    prime_step sp (prime_step sp (prime_step sp (profile.free sp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)
  have ft : ¬ t ∣ B*p^i*q^j*r^k*s^l :=
    prime_step tp (prime_step tp (prime_step tp (prime_step tp (profile.free tp (by omega)) pp.pos (by omega)) qp.pos (by omega)) rp.pos (by omega)) sp.pos (by omega)
  rw [sigma_step sp fs hl ul,
      sigma_step rp fr hk uk,
      sigma_step qp fq hj uj,
      sigma_step pp fp hi ui,profile.value] at hd
  rw [sigma_step tp ft hm um,
      sigma_step sp fs hl ul,
      sigma_step rp fr hk uk,
      sigma_step qp fq hj uj,
      sigma_step pp fp hi ui,profile.value] at eq
  have sm := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  simp only [← mul_assoc] at hd sm eq
  have hh : 22 < S*weight p i*weight q j*weight r k*weight s l := by
    apply ss.trans_le
    iterate 4 apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold weight; split <;> omega))
    exact le_rfl
  exact avoid pp qp rp sp tp hp pq qr rs st hi hj hk hl hm ui uj uk ul um dv low cert hx hd hh sm eq

private lemma tail_exponents {p q r s t i j k l m w a b : ℕ}
    (hp : 31 ≤ p) (pw : w+2 ≤ p) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (small : (w = 29 ∧ a = 0 ∧ b = 1) ∨
      (w = 29 ∧ a = 2 ∧ b = 1) ∨
      (w = 29 ∧ a = 4 ∧ b = 1) ∨
      (w = 31 ∧ a = 2 ∧ b = 0) ∨
      (w = 31 ∧ a = 2 ∧ b = 2) ∨
      (w = 31 ∧ a = 4 ∧ b = 0) ∨
      (w = 37 ∧ a = 0 ∧ b = 0) ∨
      (w = 37 ∧ a = 2 ∧ b = 0) ∨
      (w = 37 ∧ a = 4 ∧ b = 0) ∨
      (w = 37 ∧ a = 6 ∧ b = 0))
    (lim29 : w = 29 → 5^a*w^b*(p^i*q^j*r^k*s^l*t^m) < 20003)
    (lim31 : w = 31 → 5^a*w^b*(p^i*q^j*r^k*s^l*t^m) < 25417)
    (h37 : w = 37 → i = 1 ∧ i+j+k+l+m < 3) :
    i+1 ≤ 2 ∧ j+1 ≤ 2 ∧ k+1 ≤ 2 ∧ l+1 ≤ 2 ∧ m+1 ≤ 2 := by
  by_cases h : w = 37
  · have := h37 h
    clear * - this
    omega
  have ex : i+j+k+l+m < 2 := by
    apply extra_bound hp pq qr rs st
    have gt : 25 ≤ 5^a*w^b := by
      clear * - h small
      rcases small with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> first | contradiction | decide
    have cases : w = 29 ∨ w = 31 := by clear * - small h; omega
    clear small
    have hu := Nat.mul_le_mul gt (le_refl (p^i*q^j*r^k*s^l*t^m))
    rcases cases with e|e
    · have hh := hu.trans_lt (lim29 e)
      have lo := Nat.pow_le_pow_left hp 2
      clear * - hh lo
      omega
    · have hh := hu.trans_lt (lim31 e)
      have lo := Nat.pow_le_pow_left (by omega : 33 ≤ p) 2
      clear * - hh lo
      omega
  clear * - ex
  omega

set_option maxHeartbeats 4300000 in
private lemma nonlinear {w p q r s t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (sp : s.Prime) (tp : t.Prime)
    (wp : w.Prime) (pw : w+2 ≤ p) (cases : w = 29 ∨ w = 31 ∨ w = 37) (cutoff : w = 37 → p = 41) (pq : p+2 ≤ q) (qr : q+2 ≤ r) (rs : r+2 ≤ s) (st : s+2 ≤ t)
    (a b i j k l m : ℕ) {n : ℕ}
    (shape : n = 3^8*(5^(a+2)*(w^(b+1)*(p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)))))
    (size : n < 10^21) (hw : n.Weird) (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let R := p^i*q^j*r^k*s^l*t^m
  let V := p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1)
  let M := 5^a*w^b*R
  let d := 5^(a+2)*(w^(b+1)*V)
  have es : n = 3^8*d := shape
  have ef : n = 164025*w*p*q*r*s*t*M := by
    rw [shape]
    unfold M R
    simp only [pow_add,pow_one]
    ring
  have rp' : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos i) (pow_pos qp.pos j)) (pow_pos rp.pos k)) (pow_pos sp.pos l)) (pow_pos tp.pos m)
  have vp : 0 < V := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos pp.pos (i+1)) (pow_pos qp.pos (j+1))) (pow_pos rp.pos (k+1))) (pow_pos sp.pos (l+1))) (pow_pos tp.pos (m+1))
  have dp : 0 < d := Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (pow_pos wp.pos _) vp)
  have pos : 0 < n := es.symm ▸ Nat.mul_pos (show 0 < 3^8 by decide) dp
  have div : 164025*w*p*q*r*s*t ∣ n := ⟨M,ef⟩
  have wm : 29 ≤ w := by omega
  have wx : w ≤ 37 := by omega
  have hp : 31 ≤ p := by omega
  have lim29 : w = 29 → M < 20003 := by
    intro e; subst w
    exact cap_bound (L := 101) v29_0_0 (by decide) (by decide)
      pp qp rp sp tp (by omega) pq qr rs st pos prim ef size
  have lim31 : w = 31 → M < 25417 := by
    intro e; subst w
    exact cap_bound (L := 95) v31_0_0 (by decide) (by decide)
      pp qp rp sp tp (by omega) pq qr rs st pos prim ef size
  have lim37 : w = 37 → M < 37136 := by
    intro e; subst w
    exact cap_bound (L := 85) v37_0_0 (by decide) (by decide)
      pp qp rp sp tp (by omega) pq qr rs st pos prim ef size
  have cap : M < 37136 := by
    rcases cases with h|h|h
    · exact (lim29 h).trans (by decide)
    · exact (lim31 h).trans (by decide)
    exact lim37 h
  have cop3 : Nat.Coprime (3^8) d := by
    refine Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (by decide),?_⟩)
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (wp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm,
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by omega) i j k l m⟩
  have bd := excess_bound dp cop3 (es ▸ prim)
  rw [← es] at bd
  have hm : R ≤ M := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos (by decide) _) (pow_pos wp.pos _))
  have ev : 2 ∣ sigma 1 V := even_tail (i := i) (j := j) (k := k) (l := l) (m := m) pp qp rp sp tp hp pq qr rs st (hm.trans_lt cap)
  have cop5 : Nat.Coprime (5^(a+2)) (w^(b+1)*V) := by
    exact Nat.Coprime.pow_left _ (Nat.coprime_mul_iff_right.mpr ⟨Nat.Coprime.pow_right _ (wp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm,
      cop_tail pp qp rp sp tp hp pq qr rs st (by decide) (by omega) i j k l m⟩)
  have copw : Nat.Coprime (w^(b+1)) V := Nat.Coprime.pow_left _
    (cop_tail pp qp rp sp tp hp pq qr rs st wp.pos (by omega) i j k l m)
  have even : 2 ∣ sigma 1 n := by
    rw [bd.1]
    unfold d
    rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime copw.gcd_eq_one]
    iterate 3 apply dvd_mul_of_dvd_right
    exact ev
  have dw : 164025*w ∣ n := by
    refine dvd_trans ?_ div
    iterate 5 apply dvd_mul_of_dvd_left
    exact dvd_refl _
  apply conclude hw pos (dvd_trans (Nat.dvd_mul_right _ _) dw) even bd.2
  · rw [shape]
    simp only [← mul_assoc]
    exact full pp qp rp sp tp wp wm wx pw pq qr rs st ((Nat.le_of_dvd pos div).trans_lt size)
  intro x hx eq
  have nc : ¬ 3 ∣ sigma 1 n := by
    rw [eq,Nat.dvd_add_right (show 3 ∣ 2*n by rw [es]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _)]
    rcases hx with rfl|rfl <;> decide
  rw [bd.1] at nc
  unfold d at nc
  rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime copw.gcd_eq_one] at nc
  simp only [(show Nat.Prime 3 by decide).dvd_mul,not_or] at nc
  have lim : 5^a*w^b < 37136 := (Nat.le_mul_of_pos_right _ rp').trans_lt cap
  have nf : ¬ 5 ∣ sigma 1 (w^(b+1)) := by
    have bad : ¬ 5 ∣ sigma 1 n := by
      have h5 : 5 ∣ 164025*w := dvd_mul_of_dvd_left (by decide) _
      rw [eq,Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_trans h5 dw) 2)]
      rcases hx with rfl|rfl <;> decide
    rw [bd.1] at bad
    unfold d at bad
    rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one,
      isMultiplicative_sigma.map_mul_of_coprime copw.gcd_eq_one] at bad
    intro hh
    exact bad (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hh _) _) _)
  have nw : ¬ w ∣ sigma 1 (5^(a+2)) := by
    have bad : ¬ w ∣ sigma 1 n := by
      rw [eq,Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_trans (Nat.dvd_mul_left w 164025) dw) 2)]
      clear * - hx wm
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [bd.1] at bad
    unfold d at bad
    rw [isMultiplicative_sigma.map_mul_of_coprime cop5.gcd_eq_one] at bad
    intro hh
    exact bad (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hh _) _)
  have small := cases_of_small cases wp lim
    (fun e => (Nat.le_mul_of_pos_right _ rp').trans_lt (lim29 e))
    (fun e => (Nat.le_mul_of_pos_right _ rp').trans_lt (lim31 e)) nc.2.1 nc.2.2.1 nw nf
  have h37 : w = 37 → i = 1 ∧ i+j+k+l+m < 3 := by
    intro h
    have he := cutoff h
    have ii : i+j+k+l+m < 3 := by
      exact extra_bound hp pq qr rs st ((hm.trans_lt cap).trans_le (by rw [he]; decide))
    exact ⟨starts (i := i) (j := j) (k := k) (l := l) (m := m) pp qp rp sp tp hp pq qr rs st nc.2.2.2 he (by clear * - ii; omega),ii⟩
  have exps := tail_exponents hp pw pq qr rs st (i := i) (j := j) (k := k) (l := l) (m := m) small lim29 lim31 h37
  obtain ⟨ui,uj,uk,ul,um⟩ := exps
  have low : 31 ≤ p^(i+1) := hp.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  rcases small with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have en : n = 137945025*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v29_0_1 (by clear * - pw; omega) (by decide) (Nat.mul_le_mul (by decide) low) (.inl cert0) (by decide) hx size prim eq
  · have en : n = 3448625625*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v29_2_1 (by clear * - pw; omega) (by decide) (Nat.mul_le_mul (by decide) low) (.inl cert1) (by decide) hx size prim eq
  · have en : n = 86215640625*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v29_4_1 (by clear * - pw; omega) (by decide) (Nat.mul_le_mul (by decide) low) (.inl cert2) (by decide) hx size prim eq
  · have en : n = 127119375*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v31_2_0 (by clear * - pw; omega) (by decide) (Nat.mul_le_mul (by decide) low) (.inl cert3) (by decide) hx size prim eq
  · have en : n = 122161719375*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v31_2_2 (by clear * - pw; omega) (by decide) (Nat.mul_le_mul (by decide) low) (.inl cert4) (by decide) hx size prim eq
  · have en : n = 3177984375*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v31_4_0 (by clear * - pw; omega) (by decide) (Nat.mul_le_mul (by decide) low) (.inl cert5) (by decide) hx size prim eq
  · have en : n = 6068925*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    obtain ⟨ei,_⟩ := h37 rfl
    have ep := cutoff rfl
    subst p i
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v37_0_0 (by clear * - pw; omega) (by decide) (by decide) (.inr cert6) (by decide) hx size prim eq
  · have en : n = 151723125*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    obtain ⟨ei,_⟩ := h37 rfl
    have ep := cutoff rfl
    subst p i
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v37_2_0 (by clear * - pw; omega) (by decide) (by decide) (.inr cert7) (by decide) hx size prim eq
  · have en : n = 3793078125*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    obtain ⟨ei,_⟩ := h37 rfl
    have ep := cutoff rfl
    subst p i
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v37_4_0 (by clear * - pw; omega) (by decide) (by decide) (.inr cert8) (by decide) hx size prim eq
  · have en : n = 94826953125*p^(i+1)*q^(j+1)*r^(k+1)*s^(l+1)*t^(m+1) := by
      rw [shape]
      simp only [← mul_assoc]
      rfl
    rw [en] at size prim eq
    obtain ⟨ei,_⟩ := h37 rfl
    have ep := cutoff rfl
    subst p i
    exact end_case pp qp rp sp tp hp pq qr rs st
      (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) ui uj uk ul um
      v37_6_0 (by clear * - pw; omega) (by decide) (by decide) (.inr cert9) (by decide) hx size prim eq

private lemma shift {j k : ℕ} (h : j ≤ k) : ∃ l, k = l+j := ⟨k-j,by omega⟩

private lemma first_cases {p : ℕ} (pp : p.Prime) (lo : 25 ≤ p) :
    p = 29 ∨ p = 31 ∨ p = 37 ∨ 39 ≤ p := by
  by_cases big : 39 ≤ p
  · exact .inr (.inr (.inr big))
  have h : ∀ i : Fin 39, 25 ≤ i.val → i.val.Prime →
      i.val = 29 ∨ i.val = 31 ∨ i.val = 37 := by decide +kernel
  have c := h ⟨p,by omega⟩ lo pp
  simp only at c
  omega

end Tail25

open Tail25 in
set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro ⟨c39,c37,_⟩ xs ys ⟨hxs,hys,len⟩ sorted
  obtain ⟨⟨w,z⟩,ys₅,rfl,len₅⟩ := List.length_eq_succ_iff.mp len
  obtain ⟨⟨p,i⟩,ys₄,rfl,len₄⟩ := List.length_eq_succ_iff.mp len₅
  obtain ⟨⟨q,j⟩,ys₃,rfl,len₃⟩ := List.length_eq_succ_iff.mp len₄
  obtain ⟨⟨r,k⟩,⟨s,l⟩,⟨t,m⟩,rfl⟩ := List.length_eq_three.mp len₃
  simp only [List.foldr] at hys
  obtain ⟨lo,bw,wp,ow,hz,pw,bp,pp,op,hi,pq,bq,qp,oq,hj,qr,br,rp,or',hk,rs,bs,sp,os,hl,st,bt,tp,ot,hm,_⟩ := hys
  dsimp only
  intro size hw prim
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨a,ea⟩,_,⟨pa,rfl,_,ha⟩,⟨⟨b,eb⟩,_,⟨pb,rfl,hb,_⟩,rfl,rfl⟩,rfl⟩ := hxs
  obtain rfl : 8 = ea := ha trivial
  change 1 ≤ eb at hb
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← mul_assoc] at size hw prim
  by_cases es : 2 ≤ eb
  · have hys : ∀ cut : ℕ, cut ≤ p →
        ([(p,i),(q,j),(r,k),(s,l),(t,m)] : List (ℕ × ℕ)).foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) cut := by
      intro cut hc
      exact ⟨hc,bp,pp,op,hi,pq,bq,qp,oq,hj,qr,br,rp,or',hk,rs,bs,sp,os,hl,st,bt,tp,ot,hm,trivial⟩
    have cases : w = 29 ∨ w = 31 ∨ w = 37 := by
      rcases first_cases wp lo with h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      exfalso
      refine c39 [(3,8),(5,eb)] [(w,z),(p,i),(q,j),(r,k),(s,l),(t,m)]
        ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,es,by simp⟩ .nil),
         ⟨h,bw,wp,ow,hz,hys _ pw⟩,rfl⟩ sorted ?_ ?_ ?_ <;>
        simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc] <;> assumption
    have cutoff : w = 37 → p = 41 := by
      intro e
      subst w
      by_cases h : 43 ≤ p
      · exfalso
        refine c37 [(3,8),(5,eb),(37,z)] [(p,i),(q,j),(r,k),(s,l),(t,m)]
          ⟨.cons ⟨pa,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨pb,rfl,es,by simp⟩
            (.cons ⟨wp,rfl,hz,by simp⟩ .nil)),hys _ h,rfl⟩ sorted ?_ ?_ ?_ <;>
          simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,← mul_assoc] <;> assumption
      have check : ∀ i : Fin 43, 39 ≤ i.val → i.val.Prime → i.val = 41 := by decide +kernel
      exact check ⟨p,by omega⟩ pw pp
    obtain ⟨a,rfl⟩ := shift es
    obtain ⟨b,rfl⟩ := shift hz
    obtain ⟨e,rfl⟩ := shift hi
    obtain ⟨f,rfl⟩ := shift hj
    obtain ⟨g,rfl⟩ := shift hk
    obtain ⟨h,rfl⟩ := shift hl
    obtain ⟨u,rfl⟩ := shift hm
    refine nonlinear pp qp rp sp tp wp pw cases cutoff pq qr rs st a b e f g h u ?_ size hw prim
    simp only [mul_assoc]
  obtain rfl : 1 = eb := by omega
  exact Digits.linear wp pp qp rp sp tp lo pw pq qr rs st hz hi hj hk hl hm size hw prim
