import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @para1lel

/-
When 5 occurs only once, the excess is divisible by three. Divisors of
405 cover all multiples of three through 321. Each prime power scales
this interval by its full size. A Bernoulli estimate applied to a
proper divisor forces the first five tail primes to have product above
45⁵, giving room to lift even across the final prime.
-/

namespace SixPrimes

open Finset Nat ArithmeticFunction

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, ht, hs, mul_comm y]

private def Covers (m hi : ℕ) : Prop := ∀ t ≤ hi, Represents m (3*t)

private def Good (m : ℕ) : Prop := ∃ hi, Covers m hi ∧ 405*hi = m*107

private lemma basic : Good 405 := by
  let f : Fin 108 → List ℕ := fun i =>
    [[], [3], [1,5], [1,3,5], [3,9], [1,5,9],
     [1,3,5,9], [1,5,15], [1,3,5,15], [3,9,15], [1,5,9,15], [1,3,5,9,15],
     [1,3,5,27], [3,9,27], [1,5,9,27], [1,3,5,9,27], [1,5,15,27], [1,3,5,15,27],
     [3,9,15,27], [1,5,9,15,27], [1,3,5,9,15,27], [1,3,5,9,45], [1,5,15,45], [1,3,5,15,45],
     [3,9,15,45], [1,5,9,15,45], [1,3,5,9,15,45], [1,3,5,27,45], [3,9,27,45], [1,5,9,27,45],
     [1,3,5,9,27,45], [1,5,15,27,45], [1,3,5,15,27,45], [3,9,15,27,45], [1,5,9,15,27,45], [1,3,5,9,15,27,45],
     [3,9,15,81], [1,5,9,15,81], [1,3,5,9,15,81], [1,3,5,27,81], [3,9,27,81], [1,5,9,27,81],
     [1,3,5,9,27,81], [1,5,15,27,81], [1,3,5,15,27,81], [3,9,15,27,81], [1,5,9,15,27,81], [1,3,5,9,15,27,81],
     [1,3,5,9,45,81], [1,5,15,45,81], [1,3,5,15,45,81], [3,9,15,45,81], [1,5,9,15,45,81], [1,3,5,9,15,45,81],
     [1,3,5,27,45,81], [3,9,27,45,81], [1,5,9,27,45,81], [1,3,5,9,27,45,81], [1,5,15,27,45,81], [1,3,5,15,27,45,81],
     [3,9,15,27,45,81], [1,5,9,15,27,45,81], [1,3,5,9,15,27,45,81], [3,9,15,27,135], [1,5,9,15,27,135], [1,3,5,9,15,27,135],
     [1,3,5,9,45,135], [1,5,15,45,135], [1,3,5,15,45,135], [3,9,15,45,135], [1,5,9,15,45,135], [1,3,5,9,15,45,135],
     [1,3,5,27,45,135], [3,9,27,45,135], [1,5,9,27,45,135], [1,3,5,9,27,45,135], [1,5,15,27,45,135], [1,3,5,15,27,45,135],
     [3,9,15,27,45,135], [1,5,9,15,27,45,135], [1,3,5,9,15,27,45,135], [3,9,15,81,135], [1,5,9,15,81,135], [1,3,5,9,15,81,135],
     [1,3,5,27,81,135], [3,9,27,81,135], [1,5,9,27,81,135], [1,3,5,9,27,81,135], [1,5,15,27,81,135], [1,3,5,15,27,81,135],
     [3,9,15,27,81,135], [1,5,9,15,27,81,135], [1,3,5,9,15,27,81,135], [1,3,5,9,45,81,135], [1,5,15,45,81,135], [1,3,5,15,45,81,135],
     [3,9,15,45,81,135], [1,5,9,15,45,81,135], [1,3,5,9,15,45,81,135], [1,3,5,27,45,81,135], [3,9,27,45,81,135], [1,5,9,27,45,81,135],
     [1,3,5,9,27,45,81,135], [1,5,15,27,45,81,135], [1,3,5,15,27,45,81,135], [3,9,15,27,45,81,135], [1,5,9,15,27,45,81,135], [1,3,5,9,15,27,45,81,135]][i.val]!
  have h : ∀ i : Fin 108, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 405) ∧ (f i).sum = 3*i.val := by
    decide +kernel
  refine ⟨107,?_,rfl⟩
  intro t ht
  let i : Fin 108 := ⟨t,by omega⟩
  obtain ⟨hn,hd,he⟩ := h i
  refine ⟨(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]
  exact he

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (le : 405*p ≤ m*107) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hi,cover,hh⟩ := h
  have pl : p ≤ hi := by omega
  refine ⟨hi*p^e,?_,by rw [← mul_assoc,hh]; ring⟩
  induction e with
  | zero => simpa using cover
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t ht
    have hu : t/p ≤ hi*p^e := Nat.le_of_mul_le_mul_right
      (le_trans (by rw [mul_comm]; exact Nat.mul_div_le t p) ht) hp.pos
    have hr : t%p ≤ hi := (Nat.mod_lt t hp.pos).le.trans pl
    have hr' := combine hp.pos (dvd_mul_right m (p^e)) (hp.coprime_iff_not_dvd.mp cp)
      (cover _ hr) (ih _ hu)
    rw [show 3*(t%p)+p*(3*(t/p))=3*t by
      rw [show 3*(t%p)+p*(3*(t/p))=3*(t%p+p*(t/p)) by ring, Nat.mod_add_div]] at hr'
    exact hr'

private lemma represented_excess {n t : ℕ} (hn : n.Weird) (h : sigma 1 n = 2 * n + t)
    {s : Finset ℕ} (hd : s ⊆ n.properDivisors) (hs : ∑ d ∈ s, d = t) : False := by
  apply hn.2
  refine ⟨hn.1.pos, n.properDivisors \ s, sdiff_subset, ?_⟩
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have := sum_sdiff (f := fun d => d) hd
  omega

private lemma upper_one {p : ℕ} (hp : p.Prime) (u : ℕ) (pl : u + 1 ≤ p) (e : ℕ) :
    u * sigma 1 (p ^ e) ≤ (u+1) * p ^ e := by
  have bound : sigma 1 (p ^ e) * (p - 1) ≤ p ^ e * p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le, pow_succ]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have coeff : u * p ≤ (u+1) * (p - 1) := by
    have : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun x => u*x) this]
  calc
    _ = u * (sigma 1 (p ^ e) * (p - 1)) := by ring
    _ ≤ u * (p ^ e * p) := Nat.mul_le_mul_left _ bound
    _ = u * p * p ^ e := by ring
    _ ≤ (u+1) * (p - 1) * p ^ e := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

private lemma sigma405 : sigma 1 405 = 726 := by
  change sigma 1 (3^4*5) = 121*6
  apply sigma_mul (by decide : Nat.Coprime (3^4) 5)
  · rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide
  exact sigma_prime (by decide : Nat.Prime 5)

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 5 < p) : p.Coprime 405 := by
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3^4*5
  rw [hp.dvd_mul]
  rintro (h|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  exact Nat.not_dvd_of_pos_of_lt (by decide) hl h

private lemma shifted_product (s : Finset ℕ) (hs : s.card = 5)
    (hp : ∀ p ∈ s, 0 < p) (h : ∏ p ∈ s, p ≤ 45 ^ 5) :
    46 ^ 5 * (∏ p ∈ s, p) ≤ 45 ^ 5 * ∏ p ∈ s, (p + 1) := by
  have pos : 0 < ∏ p ∈ s, (p : ℚ) := prod_pos fun p hps => by exact_mod_cast hp p hps
  have bound : (∏ p ∈ s, (p : ℚ)) ≤ 45 ^ 5 := by
    simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr h
  have step (p : ℕ) (hps : p ∈ s) :
      45 / (p : ℚ) ≤ (45 * ((p : ℚ) + 1) / (46 * p)) ^ 46 := by
    have hp' : 0 < (p : ℚ) := by exact_mod_cast hp p hps
    let x := 45 * ((p : ℚ) + 1) / (46 * p)
    have hx : 0 ≤ x := by unfold x; positivity
    calc
      _ = 1 + (↑(46 : ℕ) : ℚ) * (x - 1) := by unfold x; norm_num; field_simp; ring
      _ ≤ x ^ 46 := one_add_mul_sub_le_pow (by linarith) 46
  have mul := prod_le_prod (s := s) (fun p _ => by positivity) step
  rw [prod_div_distrib, prod_const, prod_pow, prod_div_distrib,
    prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, hs] at mul
  have hpow := ((one_le_div pos).mpr bound).trans mul
  have hden : 0 < (46 : ℚ) ^ 5 * ∏ p ∈ s, (p : ℚ) := by positivity
  have hratio := (one_le_pow_iff_of_nonneg (by positivity) (by decide : 46 ≠ 0)).mp hpow
  apply (Nat.cast_le (α := ℚ)).mp
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  exact (one_le_div hden).mp hratio

private lemma large {x p q r s : ℕ} (hx : x.Prime) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (rs : r < s) (hd : sigma 1 (405*x*p*q*r*s) < 2*(405*x*p*q*r*s)) :
    45^5 ≤ x*p*q*r*s := by
  have cx := prefix_coprime hx (by omega)
  have cp := (prefix_coprime hp (by omega)).mul_right ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega)).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right ((Nat.coprime_primes hq hp).mpr pq.ne')
  have cr := (((prefix_coprime hr (by omega)).mul_right
    ((Nat.coprime_primes hr hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right ((Nat.coprime_primes hr hq).mpr qr.ne')
  have cs := ((((prefix_coprime hs (by omega)).mul_right
    ((Nat.coprime_primes hs hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hs hp).mpr (by omega))).mul_right
    ((Nat.coprime_primes hs hq).mpr (by omega))).mul_right ((Nat.coprime_primes hs hr).mpr rs.ne')
  have sp := sigma_mul cs.symm (sigma_mul cr.symm (sigma_mul cq.symm
    (sigma_mul cp.symm (sigma_mul cx.symm sigma405 (sigma_prime hx)) (sigma_prime hp))
    (sigma_prime hq)) (sigma_prime hr)) (sigma_prime hs)
  rw [sp] at hd
  by_contra! sm
  have xx : x ∉ ({p,q,r,s} : Finset ℕ) := by simp; omega
  have pp : p ∉ ({q,r,s} : Finset ℕ) := by simp; omega
  have qq : q ∉ ({r,s} : Finset ℕ) := by simp; omega
  have rr : r ∉ ({s} : Finset ℕ) := by simp; omega
  have h := shifted_product {x,p,q,r,s}
    (by rw [card_insert_of_notMem xx, card_insert_of_notMem pp, card_insert_of_notMem qq,
      card_insert_of_notMem rr, card_singleton])
    (by intro i hi; simp at hi; omega)
    (by simp only [prod_insert xx,prod_insert pp,prod_insert qq,prod_insert rr,prod_singleton,
      ← mul_assoc]; exact sm.le)
  simp only [prod_insert xx,prod_insert pp,prod_insert qq,prod_insert rr,prod_singleton] at h
  rw [mul_assoc 726,mul_assoc 726,mul_assoc 726,mul_assoc 726,
    mul_assoc 405,mul_assoc 405,mul_assoc 405,mul_assoc 405] at hd
  simp only [mul_assoc] at h hd
  linarith only [h,hd,Nat.zero_le (x*(p*(q*(r*s))))]

private lemma exclude {x p q r s y f i j k l g : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hy : y.Prime)
    (xl : 29 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (rs : r < s) (sy : s < y)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hg : 0 < g)
    (hn : 405 * x^f * p^i * q^j * r^k * s^l * y^g < 10^21)
    (hw : (405 * x^f * p^i * q^j * r^k * s^l * y^g).Weird)
    (hdef : ∀ u ∈ (405 * x^f * p^i * q^j * r^k * s^l * y^g).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega)
  have cp := (prefix_coprime hp (by omega)).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega)).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega)).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have cs := ((((prefix_coprime hs (by omega)).mul_right
    (((Nat.coprime_primes hs hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hs hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hs hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hs hr).mpr rs.ne').pow_right k)
  have cy := (((((prefix_coprime hy (by omega)).mul_right
    (((Nat.coprime_primes hy hx).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes hy hp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes hy hq).mpr (by omega)).pow_right j)).mul_right
    (((Nat.coprime_primes hy hr).mpr (by omega)).pow_right k)).mul_right
    (((Nat.coprime_primes hy hs).mpr sy.ne').pow_right l)
  let m := 405 * x^f * p^i * q^j * r^k * s^l
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have ls := (show 29 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
  have ly := (show 29 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
  have lm : 405 ≤ 405 := le_rfl
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have mr := Nat.mul_le_mul mq lr
  have ms : 405*45^5 ≤ m := by
    have dv : 405*x*p*q*r*s ∣ m := by
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (dvd_refl _) (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne'))
        (dvd_pow_self _ hj.ne')) (dvd_pow_self _ hk.ne')) (dvd_pow_self _ hl.ne')
    have ml : 0 < m := by unfold m; positivity
    have small := Nat.le_of_dvd ml dv
    have hd := deficient_bound hdef (dv.trans (dvd_mul_right m (y^g)))
      (lt_of_le_of_lt small (lt_mul_of_one_lt_right ml
        (hy.one_lt.trans_le (Nat.le_self_pow hg.ne' y))))
    have bound := Nat.mul_le_mul_left 405 (large hx hp hq hr hs xl xp pq qr rs hd)
    simp only [← mul_assoc] at bound
    exact bound.trans small
  have ab : m*y^g < ∑ u ∈ (m*y^g).properDivisors, u := hw.1
  obtain ⟨t, ht, he⟩ : ∃ t, 0 < t ∧ sigma 1 (m*y^g) = 2*(m*y^g)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*y^g).properDivisors, u) - m*y^g, by omega, by omega⟩
  have eq := he
  rw [isMultiplicative_sigma.map_mul_of_coprime (cy.symm.pow_right g)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) ms
  have defm := deficient_bound hdef (dvd_mul_right m (y^g))
    (lt_mul_of_one_lt_right mp' (hy.one_lt.trans_le (Nat.le_self_pow hg.ne' y)))
  have hu : 3*t ≤ m*y^g := by
    have upper := Nat.mul_le_mul defm.le (upper_one hy 28 (by omega) g)
    change sigma 1 m * (28 * sigma 1 (y^g)) ≤ 2 * m * (29 * y^g) at upper
    change sigma 1 m * sigma 1 (y^g) = 2*(m*y^g)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*y^g)]
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cs.symm.pow_right l),
    isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k),
    isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  rw [sigma405] at eq
  have td : 3 ∣ t := by
    have hd : 3 ∣ m*y^g := by
      unfold m
      repeat' first | exact (by decide : 3 ∣ 405) | apply dvd_mul_of_dvd_left
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd 2)).mpr
    unfold m
    rw [← eq]
    repeat' first | exact (by decide : 3 ∣ 726) | apply dvd_mul_of_dvd_left
  have xu : x < 59 := by
    by_contra! ge
    have max := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 726) (upper_one hx 58 (by omega) f))
      (upper_one hp 58 (by omega) i)) (upper_one hq 58 (by omega) j))
      (upper_one hr 58 (by omega) k)) (upper_one hs 58 (by omega) l))
      (upper_one hy 58 (by omega) g)
    change 726*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k)*sigma 1 (s^l)*
      sigma 1 (y^g) = 2*(405*x^f*p^i*q^j*r^k*s^l*y^g)+t at eq
    linarith only [eq,max,ht,Nat.zero_le (x^f*p^i*q^j*r^k*s^l*y^g)]
  have pu : p < 3000 := by
    by_contra! ge
    have pp := ge.trans (Nat.le_self_pow hi.ne' p)
    have qq := (show 3000 ≤ q by omega).trans (Nat.le_self_pow hj.ne' q)
    have rr := (show 3000 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
    have ss := (show 3000 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    have yy := (show 3000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬405*29*3000*3000*3000*3000*3000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul mx pp) qq) rr) ss) yy) hn)
  have qu : q < 15000 := by
    by_contra! ge
    have qq := (show 15000 ≤ q by omega).trans (Nat.le_self_pow hj.ne' q)
    have rr := (show 15000 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
    have ss := (show 15000 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    have yy := (show 15000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬405*29*29*15000*15000*15000*15000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) ss) yy) hn)
  have ru : r < 150000 := by
    by_contra! ge
    have rr := (show 150000 ≤ r by omega).trans (Nat.le_self_pow hk.ne' r)
    have ss := (show 150000 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    have yy := (show 150000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬405*29*29*29*150000*150000*150000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul mq rr) ss) yy) hn)
  have su : s < 5000000 := by
    by_contra! ge
    have ss := (show 5000000 ≤ s by omega).trans (Nat.le_self_pow hl.ne' s)
    have yy := (show 5000000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬405*29*29*29*29*5000000*5000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mr ss) yy) hn)
  have yu : y < 19000000000 := by
    by_contra! ge
    have yy := (show 19000000000 ≤ y by omega).trans (Nat.le_self_pow hg.ne' y)
    exact (by decide : ¬405*45^5*19000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul ms yy) hn)
  have gx := basic.mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr := gq.mul hr cr (by omega) k
  have gs := gr.mul hs cs (by omega) l
  have gy : Good (m*y^g) := gs.mul hy cy (by omega) g
  obtain ⟨v,rfl⟩ := td
  obtain ⟨hi',cover,hhi⟩ := gy
  obtain ⟨z,dz,st⟩ := cover v (by omega)
  apply represented_excess hw he _ st
  intro u h
  have ul : u ≤ 3*v := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨dz u h,lt_of_le_of_lt ul (by omega : 3*v < m*y^g)⟩

end SixPrimes

/- The supplied 41 branch starts at 45, so treat 41,43 separately.
Coverage from 9225 leaves four small gaps. These rule out divisibility
of σ by 3 or 5. AM–GM gives 99⁴ for the product of the last four primes,
leaving four prefix coefficients. The Euclidean certificates check the
congruence on the product of the last two primes of exponent one. -/
namespace FourPrimes

open Finset ArithmeticFunction SixPrimes

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 160) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,5,41], [3,5,15,25], [1,3,5,15,25], [1,9,15,25], [1,9,41],
    [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [1,5,9,41], [3,5,9,15,25], [1,3,5,9,15,25],
    [1,3,5,9,41], [1,3,15,41], [5,15,41], [1,5,15,41], [1,3,5,9,45], [3,5,15,41], [1,3,5,15,41],
    [1,9,15,41], [1,25,41], [3,9,15,41], [1,3,9,15,41], [5,9,15,41], [1,5,9,15,41], [1,5,25,41],
    [3,5,9,15,41], [1,3,5,9,15,41], [1,3,5,25,41], [1,9,25,41], [3,5,9,15,45], [3,9,25,41],
    [1,3,9,25,41], [5,9,25,41], [1,5,9,25,41], [1,15,25,41], [3,5,9,25,41], [1,3,5,9,25,41],
    [1,3,15,25,41], [5,15,25,41], [1,5,15,25,41], [1,3,5,9,25,45], [3,5,15,25,41], [1,3,5,15,25,41],
    [1,9,15,25,41], [1,5,41,45], [3,9,15,25,41], [1,3,9,15,25,41], [5,9,15,25,41], [1,5,9,15,25,41],
    [3,9,15,25,45], [3,5,9,15,25,41], [1,3,5,9,15,25,41], [1,5,9,15,25,45], [1,5,9,41,45],
    [3,5,9,15,25,45], [1,3,5,9,15,25,45], [1,3,5,9,41,45], [1,3,15,41,45], [5,15,41,45],
    [1,5,15,41,45], [1,3,5,9,15,75], [3,5,15,41,45], [1,3,5,15,41,45], [1,9,15,41,45], [1,25,41,45],
    [3,9,15,41,45], [1,3,9,15,41,45], [5,9,15,41,45], [1,5,9,15,41,45], [1,5,25,41,45],
    [3,5,9,15,41,45], [1,3,5,9,15,41,45], [1,3,5,25,41,45], [1,9,25,41,45], [1,5,41,75],
    [3,9,25,41,45], [1,3,9,25,41,45], [5,9,25,41,45], [1,5,9,25,41,45], [1,15,25,41,45],
    [3,5,9,25,41,45], [1,3,5,9,25,41,45], [1,3,15,25,41,45], [5,15,25,41,45], [1,5,15,25,41,45],
    [1,3,5,9,15,25,75], [3,5,15,25,41,45], [1,3,5,15,25,41,45], [1,9,15,25,41,45], [1,5,15,41,75],
    [3,9,15,25,41,45], [1,3,9,15,25,41,45], [5,9,15,25,41,45], [1,5,9,15,25,41,45], [1,25,41,75],
    [3,5,9,15,25,41,45], [1,3,5,9,15,25,41,45], [5,9,15,41,75], [1,5,9,15,41,75], [1,5,25,41,75],
    [3,5,9,15,41,75], [1,3,5,9,15,41,75], [1,3,5,25,41,75], [1,9,25,41,75], [3,5,9,15,45,75],
    [3,9,25,41,75], [1,3,9,25,41,75], [5,9,25,41,75], [1,5,9,25,41,75], [1,15,25,41,75],
    [3,5,9,25,41,75], [1,3,5,9,25,41,75]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 159) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 9225 ∧ d ≤ 75) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 160, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22 ∧ i.val ≠ 36) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 9225 ∧ d ≤ 75) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 160 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 36 ≤ hi) : Limited m a (hi + a) := by
  intro t hlo hhi
  by_cases ht : t ≤ hi
  · obtain ⟨s, hd, hs⟩ := h t hlo ht
    exact ⟨s, fun d hds => ⟨(hd d hds).1, (hd d hds).2.trans ha.2.1.le⟩, hs⟩
  obtain ⟨s, hd, hs⟩ := h (t - a) (by omega) (by omega)
  have hnot : a ∉ s := fun hm => ha.2.1.not_ge (hd a hm).2
  refine ⟨insert a s, ?_, ?_⟩
  · intro d hds
    rcases mem_insert.mp hds with rfl | hm
    · exact ⟨ha.1, le_rfl⟩
    · exact ⟨(hd d hm).1, (hd d hm).2.trans ha.2.1.le⟩
  · rw [sum_insert hnot, hs]
    omega

private def Represents (m t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m) ∧ ∑ d ∈ s, d = t

private def Covers (m hi : ℕ) : Prop :=
  ∀ t : ℕ, 37 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 9225 3075 := by
  have h : Limited 9225 75 159 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 123 (by decide)
  have h := extend h 205 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 369 (by decide)
  have h := extend h 615 (by decide)
  have h := extend h 1025 (by decide)
  have h := extend h 1845 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 9225 ∣ m) (ht : t ≤ 159) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 ∧ t ≠ 36) :
    Represents m t := by
  obtain ⟨s, hd, hs⟩ := seed_cover t ht hg
  exact ⟨s, fun d hds => (hd d hds).1.trans hm, hs⟩

private lemma combine {m v p x y : ℕ} (hp : 0 < p) (hv : v ∣ m) (hvp : ¬p ∣ v)
    (hx : Represents v x) (hy : Represents m y) : Represents (m*p) (x+p*y) := by
  obtain ⟨s, hd, hs⟩ := hx
  obtain ⟨u, hu, ht⟩ := hy
  have hdisj : Disjoint s (u.image (· * p)) := by
    refine disjoint_left.mpr fun d hds hdu => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hdu
    exact hvp (dvd_trans (dvd_mul_left _ _) (hd _ hds))
  refine ⟨s ∪ u.image (· * p), ?_, ?_⟩
  · intro d hds
    rcases mem_union.mp hds with hm | hm
    · exact dvd_mul_of_dvd_left ((hd d hm).trans hv) _
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    exact Nat.mul_dvd_mul_right (hu a ha) p
  · rw [sum_union hdisj, sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab),
      ← sum_mul, ht, hs, mul_comm y]

private def Digits (p m : ℕ) : Prop :=
  ∀ t : ℕ, ∃ d, d ≤ 77 ∧ d % p = t % p ∧ Represents m d

private lemma digits3 : Digits 3 5 := by
  let f : Fin 3 → List ℕ := fun i =>
    [[], [1], [5]][i.val]!
  have h : ∀ i : Fin 3, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 5) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 3 = i.val := by decide +kernel
  intro t
  let i : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits5 : Digits 5 9 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 9) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits41 : Digits 41 225 := by
  let f : Fin 41 → List ℕ := fun i =>
    [[], [1], [1,3,5,9,25], [3], [1,3], [5], [1,5], [3,5,15,25], [3,5], [1,3,5], [1,9], [3,9,15,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,3,5,9,45],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25],
    [3,5,9,15], [1,3,5,9,15], [1,3,5,25], [1,9,25], [3,5,9,15,45], [3,9,25], [1,3,9,25], [5,9,25],
    [1,5,9,25]][i.val]!
  have h : ∀ i : Fin 41, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 41 = i.val := by decide +kernel
  intro t
  let i : Fin 41 := ⟨t % 41, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 37*p + 77 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    obtain ⟨d,dl,de,ds⟩ := hd t
    obtain ⟨u,he⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ t)).mp de
    have ht : d + p*u = t := by omega
    have low : 37 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 37]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 9225 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 37 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-37)/p
    let d := (t-37)%p + 37
    have hd : d < p+37 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 37 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-37) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22 ∧ w ≠ 36) :
        Represents (m*p^e) w := by
      by_cases low : 37 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22 ∧ u ≠ 36
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 9225 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 37) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c d : ℕ) := 81*5^b*43^c*41^d

private lemma cp41 (b c : ℕ) : Nat.Coprime 41 (81*5^b*43^c) :=
  (((by decide : Nat.Coprime 41 81).mul_right
    ((by decide : Nat.Coprime 41 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 41 43).pow_right c))

private lemma prefix_good {b c d : ℕ} (hb : 2 ≤ b) (hd' : 1 ≤ d) :
    Good (core b c d) := by
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3
    (by decide) (by decide) (by decide) 2
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 41) digits41
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 37*41+77 ≤ 3075*3^2) (Nat.le_mul_of_pos_right _ (by positivity))) (d-1)
  have hm : 9225 * 3^2 * 5^(b-2) * 41^(d-1) = 81 * 5^b * 41^d := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₃₇ : 41^d = 41^1*41^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd']
    rw [h₅,h₃₇]; ring
  rw [hm] at h₂
  have hd : 9225 ∣ 81*5^b*41^d := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have good : Good (81 * 5^b * 41^d) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
  have cp : Nat.Coprime 43 (81*5^b*41^d) :=
    (((by decide : Nat.Coprime 43 81).mul_right
      ((by decide : Nat.Coprime 43 5).pow_right b)).mul_right
      ((by decide : Nat.Coprime 43 41).pow_right d))
  have hl := Nat.le_of_dvd (by positivity) hd
  unfold core
  rw [mul_right_comm]
  exact good.mul (by decide) cp (by omega) c

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 43 < p) (b c d : ℕ) :
    p.Coprime (core b c d) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h|h)|h)|h)
  · change p ∣ 3^4 at h
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_core (b c d : ℕ) : sigma 1 (core b c d) =
    121*sigma 1 (5^b)*sigma 1 (43^c)*sigma 1 (41^d) := by
  have cp : (81*5^b).Coprime (43^c) := ((by decide : Nat.Coprime 81 43).mul_left
    ((by decide : Nat.Coprime 5 43).pow_left b)).pow_right c
  have sq : sigma 1 81 = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp41 b c).symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 81 5).pow_right b),sq]

private lemma lower {u v w b c d : ℕ} (hb : u ≤ b) (hc : v ≤ c) (hd : w ≤ d) :
    core u v w ≤ core b c d := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
      (Nat.pow_le_pow_right (by decide) hc)) (Nat.pow_le_pow_right (by decide) hd)

private lemma cubic_am (a b c : ℕ) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  zify
  have ha := mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ c by positivity)
  have hb := mul_nonneg (sq_nonneg ((a:ℤ)+b-2*c))
    (show (0:ℤ) ≤ 4*(a+b)+c by positivity)
  linarith only [ha,hb]

private lemma triple_lower {L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 27*L^3 ≤ p*q*r := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (p*q*r)^2 by positivity)
  linarith only [Nat.pow_le_pow_left h 3, Nat.mul_le_mul_left (L^3) (cubic_am (p*q) (p*r) (q*r))]

private lemma sigma_min : sigma 1 (core 2 1 2) = 284370812 := by
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 43),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
  decide

private lemma mean_bound {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 45 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 2 1 2*x*p*q) < 2*(core 2 1 2*x*p*q)) : 99^4 ≤ x*p*q*r := by
  have cx := prefix_coprime hx (by omega) 2 1 2
  have cp := (prefix_coprime hp (by omega) 2 1 2).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 1 2).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_min] at hd
  change 284370812*(x+1)*(p+1)*(q+1) < 2*(146373075*x*p*q) at hd
  have h : 33*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 99^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 99 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 98*98*98 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬99^3 ≤ 98*98*98) (ht.trans hl)
  exact Nat.mul_le_mul ht hr

private lemma force {x p q r b c d f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 99^4 ≤ x*p*q*r) (hn : core b c d*x^f*p^i*q^j*r^k < 10^21) :
    b < 9 ∧ c < 4 ∧ d < 6 ∧ core b c d * 99^4 < 10^21 ∧ f+i+j+k ≤ 6 := by
  have small : core b c d * 99^4 * 43^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have eq : core b c d*x^f*p^i*q^j*r^k =
        core b c d*(x*p*q*r)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    rw [eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
  have base : core b c d * 99^4 < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) small
  refine ⟨?_,?_,?_,base,?_⟩
  · by_contra! ge
    exact (by decide : ¬core 9 1 2 * 99^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc hd)) base)
  · by_contra! ge
    exact (by decide : ¬core 2 4 2 * 99^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge hd)) base)
  · by_contra! ge
    exact (by decide : ¬core 2 1 6 * 99^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb hc ge)) base)
  · by_contra! ge
    exact (by decide : ¬core 2 1 2 * 99^4 * 43^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (lower hb hc hd))
        (Nat.pow_le_pow_right (by decide) (by omega))) small)

private def gap (b : ℕ) := if b%3 = 1 then 11 else 1

private lemma residue_one {p : ℕ} (hp : p.Prime) (pl : 43 ≤ p) (op : Odd p)
    (bad : ¬3 ∣ p+1) : p%6 = 1 := by
  have np : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  rw [Nat.odd_iff] at op
  have hm : (p%6)%2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]; exact op
  have hn : ¬3 ∣ p%6 := by
    simpa [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using np
  have he : ¬3 ∣ p%6+1 := by
    intro h
    apply bad
    rw [← Nat.mod_add_div p 6,add_right_comm]
    exact dvd_add h (dvd_mul_of_dvd_left (by decide) _)
  have hl : p%6 < 6 := Nat.mod_lt _ (by decide)
  generalize p%6 = u at hm hn he hl ⊢
  interval_cases u <;> omega

private def start (e : ℕ) := if e = 2 then 47 else 43

private def sieve (e n : ℕ) : List ℕ :=
  ((List.range (n/6+1)).map fun i => start e + 6*i).filter fun p =>
    decide (p ≤ n ∧ p.gcd 152125131763605 = 1)

private lemma residue {p e : ℕ} (hp : p.Prime) (op : Odd p) (lo : 43 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) :
    (if e=2 then p%6 = 5 else p%6 = 1) := by
  have np : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  rw [sigma_one_apply_prime_pow hp] at bad
  rcases (by omega : e=1 ∨ e=2 ∨ e=3) with rfl|rfl|rfl
  · apply residue_one hp lo op
    simpa [sum_range_succ,add_comm] using bad
  · simp only [if_true]
    rw [Nat.odd_iff] at op
    by_contra hb
    obtain ⟨u,rfl⟩ : ∃ u, p = 3*u+1 := ⟨p/3,by omega⟩
    apply bad
    refine ⟨3*u^2+3*u+1,?_⟩
    simp only [sum_range_succ,sum_range_zero]
    ring
  · apply residue_one hp lo op
    intro h
    apply bad
    have eq : ∑ i ∈ range (3+1), p^i = (p+1)*(p^2+1) := by
      simp only [sum_range_succ,sum_range_zero]
      ring
    rw [eq]
    exact dvd_mul_of_dvd_left h _

private lemma sieve_mem {p e n : ℕ} (hp : p.Prime) (op : Odd p) (lo : 43 ≤ p)
    (he : 1 ≤ e ∧ e ≤ 3) (bad : ¬3 ∣ sigma 1 (p^e)) (hi : p ≤ n) : p ∈ sieve e n := by
  have hm := residue hp op lo he bad
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p - start e) / 6, List.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold start
    split <;> split at hm <;> omega
  apply decide_eq_true
  refine ⟨hi,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41
  simp only [hp.dvd_mul]
  intro h
  rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private lemma double_gap {a b t q r : ℕ} (ha : 3 ∣ a)
    (hq : q.Prime) (hr : r.Prime) (oq : Odd q) (or' : Odd r) (ql : 43 ≤ q) (qr : q < r)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (h : b*(q+1)*(r+1) = 2*(a*(q*r))+t) : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
  have bn : ¬3 ∣ b*(q+1)*(r+1) := by
    have := dvd_mul_of_dvd_left ha (q*r)
    omega
  have qe := residue_one hq ql oq
    (fun h => bn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have re := residue_one hr (ql.trans qr.le) or' (fun h => bn (dvd_mul_of_dvd_right h _))
  obtain ⟨u,hu⟩ : ∃ u, q = 6*u+1 := ⟨q/6,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v, r = 6*v+1 := ⟨r/6,by omega⟩
  have tt : t = 2*gap b := by
    have be : b*(q+1)*(r+1) = 6*(b*(6*u*v+2*u+2*v))+4*b := by rw [hu,hv]; ring
    have := dvd_mul_of_dvd_left ha (q*r)
    unfold gap
    split <;> omega
  rw [tt] at h
  have hm : 18*b ∣ (a+17*b)*(q*r)+(gap b+17*b) := by
    refine ⟨35*u*v+6*u+6*v+2,?_⟩
    rw [hu,hv] at h ⊢
    linarith only [h]
  exact hm

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

private def blocked (a b : ℕ) : Bool :=
  smallmod (18*b) (10^21/a) 27 (18*b) ((a+17*b)%(18*b)) 0 (gap b+17*b)

private lemma smallmod_sound {M L z : ℕ} (hm : 0 < M) (hz : z ≤ L) (k u v a b : ℕ)
    (hu : M ∣ u*z+a) (hv : M ∣ v*z+b) (hc : smallmod M L k u v a b = true) : False := by
  induction k generalizing u v a b with
  | zero => simp [smallmod] at hc
  | succ k ih =>
    rw [smallmod,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨bp,lt⟩|h
    · have hl := Nat.le_of_dvd (Nat.add_pos_right _ bp) hv
      exact lt.not_ge (hl.trans (by rw [add_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hz) _))
    refine ih _ _ _ _ hv ?_ h
    let w := (u/v*b)%M
    have wl : w ≤ a+M := (Nat.mod_lt _ hm).le.trans (by omega)
    have hw : M ∣ u%v*z+(a+M-w) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv (u/v))).mpr
      have h₁ := congrArg (fun t => t*z) (Nat.mod_add_div u v)
      have h₂ : w+M*(u/v*b/M) = u/v*b := Nat.mod_add_div _ _
      have h₃ := Nat.sub_add_cancel wl
      have h₄ : u%v*z+(a+M-w)+u/v*(v*z+b) = u*z+a + M*(1+u/v*b/M) := by
        linarith only [h₁,h₂,h₃]
      rw [h₄]
      exact dvd_add hu (dvd_mul_right _ _)
    rw [Nat.dvd_iff_mod_eq_zero] at hw ⊢
    rw [Nat.add_mod,Nat.mod_mod]
    rw [Nat.add_mod] at hw
    exact hw

private lemma blocked_sound {a b z : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : 18*b ∣ (a+17*b)*z + (gap b+17*b)) (h : blocked a b = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : 18*b ∣ 18*b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  refine smallmod_sound (by positivity) hz _ _ _ _ _ hu ?_ h
  rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  rw [Nat.add_mod,Nat.mul_mod] at hd
  exact hd

private def limit (a b f : ℕ) :=
  if f = 1 then if b < 2*a then min 5700 (4*b/(2*a-b)) else 5700 else 1524

private def second (a b f lo : ℕ) :=
  (sieve f (limit a b f)).all fun p =>
    decide (p ≤ lo ∨ 10^21 ≤ a*p^f*43^2 ∨ (f=1 ∧ 10^21 ≤ a*p^3)) ||
      blocked (a*p^f) (b*(∑ i ∈ range (f+1), p^i))

private def screen (A B e f : ℕ) :=
  (sieve e (if e=1 then 1680 else 10000)).all fun x =>
    decide (10^21 ≤ A*x^e*43^(f+2) ∨ (e=1 ∧ 10^21 ≤ A*x^e*x^3)) ||
      second (A*x^e) (B*(∑ i ∈ range (e+1), x^i)) f (if e=f then x else 0)

private def coeffs (A B : ℕ) :=
  125948925 ≤ A ∧ 0 < B ∧ 3 ∣ A ∧
    screen A B 1 1 = true ∧ screen A B 2 1 = true ∧
    screen A B 3 1 = true ∧ screen A B 2 2 = true

private lemma limit_single {a b p q r t : ℕ} (pp : 43 ≤ p) (tp : 0 < t)
    (pq : p < q) (qr : q < r) (pu : p ≤ 5700)
    (he : b*(p+1)*(q+1)*(r+1) = 2*(a*p*q*r)+t) : p ≤ limit a b 1 := by
  unfold limit
  rw [if_pos rfl]
  split
  · next h =>
    refine le_min pu ((Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt h)).mpr ?_)
    have h₁ : (q+1)*p ≤ (p+1)*q := by linarith only [pq]
    have h₂ : (r+1)*p ≤ (p+1)*r := by linarith only [pq,qr]
    have h₃ := Nat.mul_le_mul_left (b*(p+1)) (Nat.mul_le_mul h₁ h₂)
    have h₄ : 2*a*p^3 < b*(p+1)^3 := by
      by_contra! ge
      have h₄ := Nat.mul_le_mul_right (q*r) ge
      linarith only [h₃,h₄,congrArg (fun u => u*p^2) he,show 0 < t*p^2 by positivity]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    have h₅ : (p+1)^3 ≤ p^3+4*p^2 := by nlinarith only [pp]
    have h₆ := congrArg (fun u => u*p^3) (Nat.sub_add_cancel h.le)
    linarith only [h₄,Nat.mul_le_mul_left b h₅,h₆]
  · exact pu

private lemma sorted {A B x p q r e f t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 43 ≤ x) (pl : 43 ≤ p) (ql : 43 ≤ q) (qr : q < r)
    (ee : 1 ≤ e) (ff : 1 ≤ f) (fe : f ≤ e) (ef : e+f ≤ 4)
    (xp : e=f → x < p) (pq : f=1 → p < q)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^e*p^f*q*r < 10^21)
    (he : B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r =
      2*(A*x^e*p^f*q*r)+t) : False := by
  obtain ⟨al,bp,da,c₁,c₂,c₃,c₄⟩ := c
  have run : screen A B e f = true := by
    rcases (by omega : (e=1 ∧ f=1) ∨ (e=2 ∧ f=1) ∨ (e=3 ∧ f=1) ∨ (e=2 ∧ f=2)) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact c₁
    · exact c₂
    · exact c₃
    · exact c₄
  have bad : ¬3 ∣ B*sigma 1 (x^e)*sigma 1 (p^f)*sigma 1 q*sigma 1 r := by
    have := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da (x^e)) (p^f)) q) r
    omega
  have bx : ¬3 ∣ sigma 1 (x^e) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have bp' : ¬3 ∣ sigma 1 (p^f) := fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right h _) _) _)
  have lx := xl.trans (Nat.le_self_pow (by omega : e ≠ 0) x)
  have lr := ql.trans qr.le
  have small : A*x^e*p^f*43^2 < 10^21 := by
    rw [show A*x^e*p^f*43^2 = A*x^e*p^f*43*43 by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ql) lr) hn
  have small' : A*x^e*43^(f+2) < 10^21 := by
    rw [pow_add,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left pl _))) small
  have single : f=1 → A*x^e*p^3 < 10^21 := by
    intro h
    have hl := (pq h).le
    rw [h,pow_one] at hn
    rw [show A*x^e*p^3 = A*x^e*p*p*p by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (hl.trans qr.le)) hn
  have min_x : e=1 → A*x^e*x^3 < 10^21 := fun h => lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (xp (by omega)).le _)) (single (by omega))
  have xu : x ≤ if e=1 then 1680 else 10000 := by
    split
    · next h =>
      have h₁ := min_x h
      rw [h,pow_one] at h₁
      by_contra! ge
      exact (by decide : ¬125948925*1681*1681^3 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al (by omega))
          (Nat.pow_le_pow_left (by omega) _)) h₁)
    · by_contra! ge
      have h₁ : 10001^2 ≤ x^e := (Nat.pow_le_pow_left (by omega : 10001 ≤ x) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬125948925*10001^2*43^3 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al h₁)
          (Nat.pow_le_pow_right (by decide) (by omega))) small')
  rw [sigma_prime hq,sigma_prime hr,sigma_one_apply_prime_pow hx] at he
  have pu : p ≤ limit (A*x^e) (B*(∑ i ∈ range (e+1), x^i)) f := by
    by_cases h : f=1
    · have ul : p ≤ 5700 := by
        by_contra! ge
        exact (by decide : ¬125948925*43*5701^3 < 10^21)
          (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al lx)
            (Nat.pow_le_pow_left (by omega) _)) (single h))
      subst f
      rw [pow_one,sigma_prime hp] at he
      exact limit_single pl (by omega) (pq rfl) qr ul he
    · rw [limit,if_neg h]
      by_contra! ge
      have l₁ : 43^2 ≤ x^e := (Nat.pow_le_pow_left xl _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      have l₂ : 1525^2 ≤ p^f := (Nat.pow_le_pow_left (by omega : 1525 ≤ p) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      exact (by decide : ¬125948925*43^2*1525^2*43^2 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul al l₁) l₂)) small)
  have mx := sieve_mem hx ox xl (by omega : 1 ≤ e ∧ e ≤ 3) bx xu
  have mp := sieve_mem hp op pl (by omega : 1 ≤ f ∧ f ≤ 3) bp' pu
  have first := List.all_eq_true.mp run x mx
  rw [Bool.or_eq_true,decide_eq_true_eq] at first
  rcases first with (ge|⟨h,ge⟩)|ok
  · omega
  · exact (min_x h).not_ge ge
  have next' := List.all_eq_true.mp ok p mp
  rw [Bool.or_eq_true,decide_eq_true_eq] at next'
  rcases next' with (ge|ge|⟨h,ge⟩)|ok'
  · split at ge <;> first | exact (xp (by assumption)).not_ge ge | omega
  · omega
  · exact (single h).not_ge ge
  rw [sigma_one_apply_prime_pow hp] at he
  rw [mul_assoc (A*x^e*p^f)] at hn he
  have mx' : 0 < ∑ i ∈ range (e+1), x^i := by
    exact sum_pos (fun _ _ => pow_pos hx.pos _) (nonempty_range_iff.mpr (by omega))
  have mp' : 0 < ∑ i ∈ range (f+1), p^i := by
    exact sum_pos (fun _ _ => pow_pos hp.pos _) (nonempty_range_iff.mpr (by omega))
  exact blocked_sound (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hx.pos _)) (pow_pos hp.pos _))
    (Nat.mul_pos (Nat.mul_pos bp mx') mp') hn (double_gap
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) hq hr oq or' ql qr ht he) ok'

private lemma arbitrary_order {A B x p q r f i j k t : ℕ} (c : coeffs A B)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (deg : f+i+j+k ≤ 6)
    (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (hn : A*x^f*p^i*q^j*r^k < 10^21)
    (he : B*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(A*x^f*p^i*q^j*r^k)+t) : False := by
  have plow : 43 ≤ p := by omega
  have qlow : 43 ≤ q := by omega
  have rlow : 43 ≤ r := by omega
  have ltxq : x < q := by omega
  have ltxr : x < r := by omega
  have ltpr : p < r := by omega
  rcases (by omega : f=1 ∨ f=2 ∨ f=3) with rfl|rfl|rfl
  · rcases (by omega : i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl
    · rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
      · rcases (by omega : k=1 ∨ k=2 ∨ k=3) with rfl|rfl|rfl
        · refine sorted (e := 1) (f := 1) c hx hp hq hr ox op oq or'
            xl plow qlow qr (by decide) (by decide) (by decide) (by decide)
            (fun _ => xp) (fun _ => pq) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 1) c hr hx hp hq or' ox op oq
            rlow xl plow pq (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 3) (f := 1) c hr hx hp hq or' ox op oq
            rlow xl plow pq (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · refine sorted (e := 2) (f := 1) c hq hx hp hr oq ox op or'
            qlow xl plow ltpr (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 2) c hq hr hx hp oq or' ox op
            qlow rlow xl xp (by decide) (by decide) (by decide) (by decide)
            (fun _ => qr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        refine sorted (e := 3) (f := 1) c hq hx hp hr oq ox op or'
          qlow xl plow ltpr (by decide) (by decide) (by decide) (by decide)
          (by intro h; contradiction) (fun _ => xp) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · refine sorted (e := 2) (f := 1) c hp hx hq hr op ox oq or'
            plow xl qlow qr (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 2) c hp hr hx hq op or' ox oq
            plow rlow xl ltxq (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltpr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        refine sorted (e := 2) (f := 2) c hp hq hx hr op oq ox or'
          plow qlow xl ltxr (by decide) (by decide) (by decide) (by decide)
          (fun _ => pq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hj₁ : j=1 := by omega
      subst j
      have hk₁ : k=1 := by omega
      subst k
      refine sorted (e := 3) (f := 1) c hp hx hq hr op ox oq or'
        plow xl qlow qr (by decide) (by decide) (by decide) (by decide)
        (by intro h; contradiction) (fun _ => ltxq) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · rcases (by omega : i=1 ∨ i=2) with rfl|rfl
    · rcases (by omega : j=1 ∨ j=2) with rfl|rfl
      · rcases (by omega : k=1 ∨ k=2) with rfl|rfl
        · refine sorted (e := 2) (f := 1) c hx hp hq hr ox op oq or'
            xl plow qlow qr (by decide) (by decide) (by decide) (by decide)
            (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
        · refine sorted (e := 2) (f := 2) c hx hr hp hq ox or' op oq
            xl rlow plow pq (by decide) (by decide) (by decide) (by decide)
            (fun _ => ltxr) (by intro h; contradiction) ht ?_ ?_
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
          · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
      · have hk₁ : k=1 := by omega
        subst k
        refine sorted (e := 2) (f := 2) c hx hq hp hr ox oq op or'
          xl qlow plow ltpr (by decide) (by decide) (by decide) (by decide)
          (fun _ => ltxq) (by intro h; contradiction) ht ?_ ?_
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
        · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
    · have hj₁ : j=1 := by omega
      subst j
      have hk₁ : k=1 := by omega
      subst k
      refine sorted (e := 2) (f := 2) c hx hp hq hr ox op oq or'
        xl plow qlow qr (by decide) (by decide) (by decide) (by decide)
        (fun _ => xp) (by intro h; contradiction) ht ?_ ?_
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
      · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he
  · have hi₁ : i=1 := by omega
    subst i
    have hj₁ : j=1 := by omega
    subst j
    have hk₁ : k=1 := by omega
    subst k
    refine sorted (e := 3) (f := 1) c hx hp hq hr ox op oq or'
      xl plow qlow qr (by decide) (by decide) (by decide) (by decide)
      (by intro h; contradiction) (fun _ => pq) ht ?_ ?_
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using hn
    · simpa only [pow_one,mul_assoc,mul_left_comm,mul_comm] using he

private lemma cert146373075 : coeffs 146373075 284370812 := by unfold coeffs; decide +kernel

private lemma cert3659326875 : coeffs 3659326875 7164309812 := by unfold coeffs; decide +kernel

private lemma cert91483171875 : coeffs 91483171875 179162784812 := by unfold coeffs; decide +kernel

private lemma cert2287079296875 : coeffs 2287079296875 4479124659812 := by unfold coeffs; decide +kernel

private lemma classify {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (bu : b < 9) (cu : c < 4) (du : d < 6)
    (bad : ¬3 ∣ sigma 1 (core b c d)) (bad₅ : ¬5 ∣ sigma 1 (core b c d)) :
    coeffs (core b c d) (sigma 1 (core b c d)) := by
  have c1 : c = 1 := by
    by_contra ne
    rcases (by omega : c=2 ∨ c=3) with rfl|rfl
    · apply bad
      rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 43)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
    · apply bad₅
      rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 43)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  have d2 : d = 2 := by
    by_contra ne
    rcases (by omega : d=3 ∨ d=4 ∨ d=5) with rfl|rfl|rfl
    · apply bad
      rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
      exact dvd_mul_of_dvd_right (by decide) _
    · apply bad₅
      rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
      exact dvd_mul_of_dvd_right (by decide) _
    · apply bad
      rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
      exact dvd_mul_of_dvd_right (by decide) _
  have be : b=2 ∨ b=4 ∨ b=6 ∨ b=8 := by
    by_contra! ne
    apply bad
    rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
    rcases (by omega : b=3 ∨ b=5 ∨ b=7) with rfl|rfl|rfl <;> decide
  subst c d
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 43),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
  rcases be with rfl|rfl|rfl|rfl
  · exact cert146373075
  · exact cert3659326875
  · exact cert91483171875
  · exact cert2287079296875

private lemma exclude {b c d x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 45 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b c d * x^f * p^i * q^j * r^k < 10^21)
    (hwrd : (core b c d * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b c d * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b c d
  have cp := (prefix_coprime hp (by omega) b c d).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b c d).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b c d).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b c d * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have lm : 3570075 ≤ core b c d := lower hb hc hd
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬3570075*45*45*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 6000000000 := by
    by_contra! ge
    exact (by decide : ¬3570075*45*45*45*6000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 440000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    exact (by decide : ¬3570075*440000*440000*45*45 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul lm xx) pp) lq) lr) hn)
  have g := prefix_good (c := c) hb hd
  have gx := g.mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr : Good (m*r^k) := gq.mul hr cr (by omega) k
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hwrd.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have mp' : 0 < m := lt_of_lt_of_le (by decide) mq
  have ms := deficient_bound hdef (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 3*t ≤ m*r^k := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 38 (by omega) k)
    change sigma 1 m * (38 * sigma 1 (r^k)) ≤ 2 * m * (39 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have gaps : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*r^k) t := by
      by_cases ge : 37 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gr
        exact cover t ge (by omega)
      by_cases sm : t = 36
      · have h₀ : Represents 81 36 := by
          refine ⟨{9,27},by decide,?_⟩
          decide
        rw [sm]
        exact h₀.lift (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_right _ _) _) _) _) _) _) _)
      exact small gr.1 (by omega) (by omega)
    obtain ⟨z,dz,st⟩ := hrep
    apply represented_excess hwrd hs _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨dz u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have nd {a : ℕ} (ha : a ∣ core b c d) (ht' : ¬a ∣ t) : ¬a ∣ sigma 1 (core b c d) := by
    intro hv
    have ha' : a ∣ 2*(core b c d*x^f*p^i*q^j*r^k) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _) _) _
    apply ht'
    apply (Nat.dvd_add_right ha').mp
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _) _) _
  have ds : 3 ∣ core b c d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 81) _) _) _
  have dv : 5 ∣ core b c d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self 5 (by omega : b ≠ 0)) _) _) _
  have bad := nd ds (by omega)
  have bad₅ := nd dv (by omega)
  have d2 : 2 ≤ d := by
    by_contra! lt
    apply bad
    rw [sigma_core,show d=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 41)]
    exact dvd_mul_of_dvd_right (by decide : 3 ∣ 41+1) _
  have sd : core 2 1 2 ∣ core b c d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 hb))
      (pow_dvd_pow 43 hc)) (pow_dvd_pow 41 d2)
  have sm : core 2 1 2*x*p*q ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul sd (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have dl := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' sm)
      (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  have bound := mean_bound hx hp hq xl xp pq qr dl
  obtain ⟨bu,cu,du,_,deg⟩ := force hb hc d2 (by omega) xp pq qr hf hi hj hk bound hn
  have cert := classify hb hc d2 bu cu du bad bad₅
  exact arbitrary_order cert hx hp hq hr ox op oq or' (by omega) xp pq qr hf hi hj hk deg gaps hn eq

end FourPrimes

open SixPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro branches xs ys h valid
  obtain ⟨h29,h31,h37,hh,h41⟩ := branches
  obtain ⟨slot,hys,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨p,i⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨q,j⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨r,k⟩,⟨s,l⟩,⟨y,g⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩ := hys
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain rfl := List.forall₂_nil_left_iff.mp s₂
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  have x29 : 29 ≤ x := by
    by_contra! ge
    interval_cases x <;> exact (by decide : ¬Nat.Prime _) hx
  have b1 : 1 ≤ b := hb.2.2.1
  rcases b1.eq_or_lt with rfl|b2
  · intro n hn hw hdef
    have hn' : n = 405 * x^f * p^i * q^j * r^k * s^l * y^g := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      rfl
    rw [hn'] at hn hw hdef
    exact exclude hx hp hq hr hs hy x29 (by omega) (by omega) (by omega) (by omega)
      (by omega) hf hi hj hk hl' hg hn hw hdef
  by_cases high : 43 ≤ x
  · refine hh [(3,4),(5,b)] [(x,f),(p,i),(q,j),(r,k),(s,l),(y,g)] ⟨?_,?_,rfl⟩ valid
    · exact List.Forall₂.cons ha (List.Forall₂.cons ⟨hb.1,rfl,b2,by simp⟩ List.Forall₂.nil)
    · exact ⟨high,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩
  have choices : x=29 ∨ x=31 ∨ x=37 ∨ x=41 := by
    interval_cases x <;> first | omega | exact ((by decide : ¬Nat.Prime _) hx).elim
  rcases choices with rfl|rfl|rfl|rfl
  · refine h29 [(3,4),(5,b),(29,f)] [(p,i),(q,j),(r,k),(s,l),(y,g)] ⟨?_,?_,rfl⟩ valid
    · exact List.Forall₂.cons ha (List.Forall₂.cons ⟨hb.1,rfl,b2,by simp⟩
        (List.Forall₂.cons ⟨hx,rfl,hf,by simp⟩ List.Forall₂.nil))
    · exact ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩
  · refine h31 [(3,4),(5,b),(31,f)] [(p,i),(q,j),(r,k),(s,l),(y,g)] ⟨?_,?_,rfl⟩ valid
    · exact List.Forall₂.cons ha (List.Forall₂.cons ⟨hb.1,rfl,b2,by simp⟩
        (List.Forall₂.cons ⟨hx,rfl,hf,by simp⟩ List.Forall₂.nil))
    · exact ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩
  · refine h37 [(3,4),(5,b),(37,f)] [(p,i),(q,j),(r,k),(s,l),(y,g)] ⟨?_,?_,rfl⟩ valid
    · exact List.Forall₂.cons ha (List.Forall₂.cons ⟨hb.1,rfl,b2,by simp⟩
        (List.Forall₂.cons ⟨hx,rfl,hf,by simp⟩ List.Forall₂.nil))
    · exact ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩
  · by_cases highp : 45 ≤ p
    · refine h41 [(3,4),(5,b),(41,f)] [(p,i),(q,j),(r,k),(s,l),(y,g)] ⟨?_,?_,rfl⟩ valid
      · exact List.Forall₂.cons ha (List.Forall₂.cons ⟨hb.1,rfl,b2,by simp⟩
          (List.Forall₂.cons ⟨hx,rfl,hf,by simp⟩ List.Forall₂.nil))
      · exact ⟨highp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,rs,sl,hs,os,hl',sy,yl,hy,oy,hg,hnil⟩
    have pe : p = 43 := by
      by_contra hne
      obtain rfl : p = 44 := by omega
      exact (by decide : ¬Nat.Prime 44) hp
    subst p
    intro n hn hw hdef
    have hn' : n = FourPrimes.core b i f * q^j * r^k * s^l * y^g := by
      simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
      unfold FourPrimes.core
      rw [mul_right_comm (81*5^b) (43^i) (41^f)]
      rfl
    rw [hn'] at hn hw hdef
    exact FourPrimes.exclude b2 hi hf hj hk hl' hg hq hr hs hy oq or' os oy pq
      (by omega) (by omega) (by omega) hn hw hdef
