import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1

-- Credit: @para1lel

/-!
Divisors from the base 2475 cover the interval from 23 and all smaller
positive integers except 2, 7 and 22. The geometric bound on abundance
makes the first new prime small enough to continue the interval.

The gaps force at least two factors of 11. At 5² only the first prime 113
with a small second prime needs work. Since 113 must be repeated, the
remaining primes have too large a product by AM–GM. At higher powers of
5 the same estimate on three primes forces all exponents at the first
prime and above to be one. Congruences then finish the remaining cases.
-/

namespace FivePrimes

open Finset ArithmeticFunction

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 80) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [9], [1,9], [11], [1,11], [1,3,9], [3,11], [15],
    [1,15], [1,5,11], [3,15], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [9,15], [25], [1,25],
    [1,11,15], [3,25], [1,3,25], [5,25], [1,5,25], [1,5,11,15], [33], [1,33], [1,9,25], [3,33],
    [1,3,33], [5,33], [1,5,33], [15,25], [3,5,33], [9,33], [1,9,33], [11,33], [1,11,33], [1,3,9,33],
    [3,11,33], [15,33], [1,15,33], [1,5,11,33], [3,15,33], [1,3,15,33], [5,15,33], [1,5,15,33],
    [1,3,11,15,25], [3,5,15,33], [9,15,33], [25,33], [1,25,33], [1,11,15,33], [3,25,33], [1,3,25,33],
    [5,25,33], [1,5,25,33], [1,5,11,15,33], [3,5,25,33], [9,25,33], [1,9,25,33], [11,25,33],
    [1,11,25,33], [1,3,9,25,33], [3,11,25,33], [15,25,33], [1,15,25,33], [1,5,11,25,33], [3,15,25,33],
    [1,3,15,25,33], [5,15,25,33], [1,5,15,25,33]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 79) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 2475 ∧ d ≤ 33) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 80, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 2475 ∧ d ≤ 33) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 80 := ⟨t, by omega⟩
  obtain ⟨hn, hd, hs⟩ := check i hg
  refine ⟨(seed i).toFinset, fun d h => hd d (List.mem_toFinset.mp h), ?_⟩
  change (seed i).toFinset.sum id = t
  rw [List.sum_toFinset id hn, List.map_id, hs]

private lemma extend {m cap hi : ℕ} (h : Limited m cap hi) (a : ℕ)
    (ha : a ∣ m ∧ cap < a ∧ a + 22 ≤ hi) : Limited m a (hi + a) := by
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
  ∀ t : ℕ, 23 ≤ t → t ≤ hi → Represents m t

private lemma base_cover : Covers 2475 2200 := by
  have h : Limited 2475 33 79 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 45 (by decide)
  have h := extend h 55 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 99 (by decide)
  have h := extend h 165 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 275 (by decide)
  have h := extend h 495 (by decide)
  have h := extend h 825 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 2475 ∣ m) (ht : t ≤ 79) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22) :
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
  ∀ t : ℕ, ∃ d, d ≤ 20 ∧ d % p = t % p ∧ Represents m d

private lemma digits_five : Digits 5 99 := by
  let f : Fin 5 → List ℕ := fun i => [[],[1],[1,11],[3],[1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 99) ∧
      (f i).sum ≤ 20 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits_eleven : Digits 11 225 := by
  let f : Fin 11 → List ℕ := fun i =>
    [[],[1],[1,3,9],[3],[1,3],[5],[1,5],[3,15],[3,5],[9],[1,9]][i.val]!
  have h : ∀ i : Fin 11, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 20 ∧ (f i).sum % 11 = i.val := by decide +kernel
  intro t
  let i : Fin 11 := ⟨t % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 20 ≤ hi) (e : ℕ) :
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
    have low : 23 ≤ u := Nat.le_of_mul_le_mul_left (by rw [mul_comm p 23]; omega) hp
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    rw [← ht]
    exact combine hp (dvd_mul_of_dvd_left hv _) hvp ds (ih u low high)

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 2475 ∣ m)
    (hp : 0 < p) (hm' : ¬ p ∣ m) (hl : 2*p + 23 ≤ hi) (e : ℕ) :
    Covers (m * p^e) (hi * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro t lo hu
    by_cases sm : t ≤ hi
    · exact (h t lo sm).lift (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    let u := (t-23)/p
    let d := (t-23)%p + 23
    have hd : d < p+23 := Nat.add_lt_add_right (Nat.mod_lt _ hp) _
    have ld : 23 ≤ d := by unfold d; omega
    have ht : d + p*u = t := by
      unfold d u
      have := Nat.mod_add_div (t-23) p
      omega
    have high : u ≤ hi * p^e := Nat.le_of_mul_le_mul_left (by rw [mul_comm p (hi*p^e)]; omega) hp
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 22) :
        Represents (m*p^e) w := by
      by_cases low : 23 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := ∃ hi, Covers m hi ∧ 9 * hi = 8 * m

private lemma Good.mul {m p : ℕ} (h : Good m) (hm : 2475 ∣ m) (hp : 0 < p)
    (hpm : ¬ p ∣ m) (hl : 9*(2*p + 23) ≤ 8*m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hi,h,he⟩ := h
  refine ⟨hi*p^e, scale h hm hp hpm (by omega) e, ?_⟩
  rw [← mul_assoc, he, mul_assoc]

private def core (b c s e : ℕ) := 9 * 5^b * 11^c * s^e

private lemma prefix_dvd {a b c d s e f : ℕ} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    core a c s e ∣ core b d s f :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ab))
    (Nat.pow_dvd_pow _ cd)) (Nat.pow_dvd_pow _ ef)

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (9 * 5^b * 11^c) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits_five (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 11) digits_eleven
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*11+20 ≤ 2200) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 2475 * 5^(b-2) * 11^(c-1) = 9 * 5^b * 11^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₁₁ : 11^c = 11^1*11^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₁₁]; ring
  rw [hm] at h₂
  exact ⟨_,h₂,by rw [← hm]; ring⟩
private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private lemma sigma_mul {a b x y : ℕ} (h : a.Coprime b) (ha : sigma 1 a = x)
    (hb : sigma 1 b = y) : sigma 1 (a * b) = x * y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h, ha, hb]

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

private lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 11 < p) (b c : ℕ) :
    p.Coprime (9 * 5^b * 11^c) := by
  apply hp.coprime_iff_not_dvd.mpr
  simp only [hp.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma prefix_coprime {s p : ℕ} (hp : p.Prime) (hl : 11 < p) (hs : s.Prime)
    (sp : s < p) (b c e : ℕ) : p.Coprime (core b c s e) :=
  (base_coprime hp hl b c).mul_right (((Nat.coprime_primes hp hs).mpr sp.ne').pow_right e)

private lemma sigma_prefix {s : ℕ} (hs' : s.Prime) (sl : 11 < s) (b c e : ℕ) :
    sigma 1 (core b c s e) = 13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (s^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  exact sigma_mul ((base_coprime hs' sl b c).symm.pow_right e) hc rfl

private lemma sig5_2 : sigma 1 (5^2) = 31 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig5_3 : sigma 1 (5^3) = 156 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 5)).trans (by decide)

private lemma sig11_1 : sigma 1 (11^1) = 12 :=
  (sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_2 : sigma 1 (11^2) = 133 :=
  (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_3 : sigma 1 (11^3) = 1464 :=
  (sigma_one_apply_prime_pow (i := 3) (by decide : Nat.Prime 11)).trans (by decide)

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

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

private lemma upper_first {s x p q r b d e f i j k t : ℕ} (hs : s.Prime) (hx : x.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (sx : s < x) (xp : x < p)
    (pq : p < q) (qr : q < r) (ht : 0 < t)
    (eq : sigma 1 (core b d s e)*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
      2*(core b d s e*x^f*p^i*q^j*r^k)+t) : s < 1050 := by
  by_contra! ge
  rw [sigma_prefix hs (by omega)] at eq
  have upper := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (upper_one (by decide : Nat.Prime 5) 4 (by decide) b)
      (upper_one (by decide : Nat.Prime 11) 10 (by decide) d))
    (upper_one hs 1049 ge e)) (upper_one hx 1049 (by omega) f)) (upper_one hp 1049 (by omega) i))
    (upper_one hq 1049 (by omega) j)) (upper_one hr 1049 (by omega) k)
  unfold core at eq
  linarith only [upper,eq,ht,Nat.zero_le (5^b*11^d*s^e*x^f*p^i*q^j*r^k)]

private lemma deficit {s x p q : ℕ} (hs : s.Prime) (hx : x.Prime) (hp : p.Prime)
    (hq : q.Prime) (sl : 111 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q)
    {b d e f i j k r : ℕ} (hf : 0 < f) (hi : 0 < i) (hj : 0 < j)
    (hdef : ∀ u ∈ (core b d s e*x^f*p^i*q^j*r^k).properDivisors, u.Deficient)
    (lt : core b d s e*x^f*p^i*q^j < core b d s e*x^f*p^i*q^j*r^k)
    {u v : ℕ} (ub : u ≤ b) (dd : 2 ≤ d) (ve : v ≤ e) :
    sigma 1 (core u 2 s v)*(x+1)*(p+1)*(q+1) < 2*(core u 2 s v*x*p*q) := by
  have sm : core u 2 s v*x*p*q ∣ core b d s e*x^f*p^i*q^j := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (prefix_dvd ub dd ve) (dvd_pow_self _ hf.ne'))
      (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have xp₀ := hx.pos
  have pp₀ := hp.pos
  have qp₀ := hq.pos
  have sp₀ := hs.pos
  have pos : 0 < core b d s e*x^f*p^i*q^j := by unfold core; positivity
  have hd := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd pos sm) lt)
  have cx := prefix_coprime hx (by omega) hs (by omega) u 2 v
  have cp := (prefix_coprime hp (by omega) hs (by omega) u 2 v).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) hs (by omega) u 2 v).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq] at hd
  exact hd


private lemma two_lower {C D L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (pq : p < q) (qr : q < r) (dp : 0 < D)
    (hd : D*(p+1)*(q+1) < 2*(C*p*q)) (hl : 2*C*L ≤ D*(L+1)) :
    (2*L)^3 ≤ p*q*r := by
  have h : L*(p+q) ≤ p*q := by
    apply Nat.le_of_mul_le_mul_left _ dp
    linarith only [Nat.mul_le_mul_right (p*q) hl,Nat.mul_le_mul_left L hd.le,Nat.zero_le (D*L)]
  have ht : (2*L)^2 ≤ p*q := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
    linarith only [Nat.pow_le_pow_left h 2, Nat.mul_le_mul_left (L^2) (show 4*(p*q) ≤ (p+q)^2 by zify; nlinarith [sq_nonneg ((p:ℤ)-q)])]
  have hr : 2*L ≤ r := by
    by_contra! contradict
    exact (Nat.pow_lt_pow_left contradict (by decide : 2≠0)).not_ge
      (le_trans ht (by rw [pow_two]; exact Nat.mul_le_mul (by omega) qr.le))
  rw [show 3=2+1 by rfl,pow_succ]
  exact Nat.mul_le_mul ht hr

private lemma small_tail {x p q r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (xl : 111 ≤ x) (xu : x ≤ 163) (pq : p < q) (qr : q < r)
    (hd : 690515917*(x+1)*(p+1)*(q+1) < 2*(347636025*x*p*q))
    (hn : 347636025*x*p*q*r < 10^21) : False := by
  rw [mul_assoc (347636025*x),mul_assoc (347636025*x)] at hn
  rcases le_or_gt 151 x with ge|lt
  · have bound := two_lower (L:=1336) hp hq pq qr (by positivity) hd (by omega)
    exact (by decide : ¬347636025*151*(2*1336)^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ge) bound) hn)
  · have bound := two_lower (L:=2000) hp hq pq qr (by positivity) hd (by omega)
    exact (by decide : ¬347636025*111*(2*2000)^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ xl) bound) hn)

private lemma three_lower {s x p q r L : ℕ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : 1350349*(s+1)*(x+1)*(p+1)*(q+1) < 2*(680625*s*x*p*q))
    (hl : 2*680625*s*L ≤ 1350349*(s+1)*(L+1)) : (3*L)^4 ≤ x*p*q*r := by
  have h : L*(x*p+x*q+p*q) ≤ x*p*q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 1350349*(s+1) by positivity)
    linarith only [Nat.mul_le_mul_right (x*p*q) hl,Nat.mul_le_mul_left L hd.le,
      Nat.zero_le (1350349*(s+1)*(1+x+p+q)*L)]
  have ht : (3*L)^3 ≤ x*p*q := by
    rw [mul_pow]; exact triple_lower hx hp hq h
  have hr : 3*L ≤ r := by
    by_contra! ge
    exact (Nat.pow_lt_pow_left ge (by decide : 3≠0)).not_ge
      (le_trans ht (by rw [show r^3=r*r*r by ring]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) qr.le))
  rw [show 4=3+1 by rfl,pow_succ]
  exact Nat.mul_le_mul ht hr

private lemma upper_powers {s x p q r b d e f i j k : ℕ}
    (hs : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (sl : 111 ≤ s) (su : s < 195) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hb : b=4 ∨ 6 ≤ b) (dd : 2 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hd : sigma 1 (core 4 2 s 1)*(x+1)*(p+1)*(q+1) < 2*(core 4 2 s 1*x*p*q))
    (hn : core b d s e*x^f*p^i*q^j*r^k < 10^21) :
    b=4 ∧ d=2 ∧ e=1 ∧ f=1 ∧ i=1 ∧ j=1 ∧ k=1 := by
  rw [sigma_prefix hs (by omega),sig11_2,
    show sigma 1 (5^4) = 781 from (sigma_one_apply_prime_pow (i:=4)
      (by decide : Nat.Prime 5)).trans (by decide),pow_one,sigma_prime hs] at hd
  simp only [core,pow_one] at hd
  change 1350349*(s+1)*(x+1)*(p+1)*(q+1) < 2*(680625*s*x*p*q) at hd
  have prod : 680625*s*(x*p*q*r) < 10^21 := by
    have dc : core 4 2 s 1 ∣ core b d s e := prefix_dvd (by omega) dd he
    have pos := hs.pos
    have lm := Nat.le_of_dvd (by unfold core; positivity) dc
    simp only [core,pow_one] at lm
    change 680625*s ≤ core b d s e at lm
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul lm (Nat.le_self_pow hf.ne' x)) (Nat.le_self_pow hi.ne' p))
      (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r)) hn
  have sl' : 151 ≤ s := by
    by_contra! lt
    have bound := three_lower (L:=694) hx.pos hp.pos hq.pos xp pq qr hd (by omega)
    exact (by decide : ¬680625*111*(3*694)^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ sl) bound) prod)
  have bound := three_lower (L:=344) hx.pos hp.pos hq.pos xp pq qr hd (by omega)
  let w := 5^(b-4)*11^(d-2)*s^(e-1)*x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)
  have eq : core b d s e*x^f*p^i*q^j*r^k = 680625*s*(x*p*q*r)*w := by
    unfold core w
    rw [show 5^b = 5^4*5^(b-4) by rw [← pow_add,Nat.add_sub_of_le (by omega : 4 ≤ b)],
      show 11^d = 11^2*11^(d-2) by rw [← pow_add,Nat.add_sub_of_le dd],
      show s^e = s*s^(e-1) by rw [← pow_succ', Nat.sub_add_cancel he],
      show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
      show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
      show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
      show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
    ring
  rw [eq] at hn
  have wu : w < 11 := by
    by_contra! ge
    exact (by decide : ¬680625*151*(3*344)^4*11 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ sl') bound) ge) hn)
  have wp : 0 < w := by
    unfold w
    have := hs.pos
    have := hx.pos
    have := hp.pos
    have := hq.pos
    have := hr.pos
    positivity
  have part {a : ℕ} (h : a ∣ w) : a < 11 := lt_of_le_of_lt (Nat.le_of_dvd wp h) wu
  have b' : b=4 := by
    have u : 5^(b-4) < 11 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _)
    by_contra! ne
    exact (by decide : ¬5^2 < 11) (lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ b-4)) u)
  have d' : d=2 := by
    have u : 11^(d-2) < 11 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : d-2 ≠ 0) 11
    omega
  have e' : e=1 := by
    have u : s^(e-1) < 11 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : e-1 ≠ 0) s
    omega
  have f' : f=1 := by
    have u : x^(f-1) < 11 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : f-1 ≠ 0) x
    omega
  have i' : i=1 := by
    have u : p^(i-1) < 11 := part (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : i-1 ≠ 0) p
    omega
  have j' : j=1 := by
    have u : q^(j-1) < 11 := part (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : j-1 ≠ 0) q
    omega
  have k' : k=1 := by
    have u : r^(k-1) < 11 := part (dvd_mul_left _ _)
    by_contra! ne
    have := Nat.le_self_pow (by omega : k-1 ≠ 0) r
    omega
  exact ⟨b',d',e',f',i',j',k'⟩

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 99 ≤ a) (hh : ¬3 ∣ a+1) :
    (a+1)%3=2 := by
  have ne : ¬3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h)
  omega

private lemma incompatible {n t a b c d e : ℕ} (dn : 11 ∣ n) (dn' : 3 ∣ n)
    (gaps : t=2 ∨ t=7 ∨ t=22)
    (eq : 1350349*a*b*c*d*e = 2*n+t)
    (ha : a%3=2) (hb : b%3=2) (hc : c%3=2) (hd : d%3=2) (he : e%3=2) : False := by
  have dm : 11 ∣ 1350349*a*b*c*d*e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 11 ∣ 1350349) _) _) _) _) _
  have hm : (1350349*a*b*c*d*e)%3=2 := by
    rw [Nat.mul_mod _ e,Nat.mul_mod _ d,Nat.mul_mod _ c,Nat.mul_mod _ b,Nat.mul_mod _ a,
        ha,hb,hc,hd,he]
  omega

private lemma mod_three {n t s x p q r : ℕ} (dn : 11 ∣ n) (dn' : 3 ∣ n)
    (gaps : t=2 ∨ t=7 ∨ t=22)
    (hs : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (sl : 111 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (eq : 1350349*(s+1)*(x+1)*(p+1)*(q+1)*(r+1)=2*n+t) : False := by
  have no : ¬3 ∣ 1350349*(s+1)*(x+1)*(p+1)*(q+1)*(r+1) := by rw [eq]; omega
  apply incompatible dn dn' gaps eq
  · exact prime_residue hs (by omega) (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _))
  · exact prime_residue hx (by omega) (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  · exact prime_residue hp (by omega) (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  · exact prime_residue hq (by omega) (fun h => no (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  · exact prime_residue hr (by omega) (fun h => no (dvd_mul_of_dvd_right h _))

private lemma first_prime {s : ℕ} (hs : s.Prime) (sl : 111 ≤ s) (su : s < 127) : s=113 := by
  have c : ∀ x : Fin 127, 111 ≤ x.val → x.val.Prime → x.val=113 := by decide
  exact c ⟨s,su⟩ sl hs

private lemma exclude {b d e s x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hs₀ : s.Prime) (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (sl : 111 ≤ s) (sx : s < x) (xp : x < p) (pq : p < q) (qr : q < r)
    (first : b=2 → 2 ≤ d → 127 ≤ s → False)
    (second : b=2 → 2 ≤ d → s=113 → 165 ≤ x → False)
    (higher : 3 ≤ b → 2 ≤ d → 195 ≤ s → False)
    (hn : core b d s e * x^f * p^i * q^j * r^k < 10^21)
    (hw : (core b d s e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b d s e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have xl : 111 ≤ x := by omega
  have cx := prefix_coprime hx (by omega) hs₀ (by omega) b d e
  have cp := (prefix_coprime hp (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) hs₀ (by omega) b d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b d s e * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have dh : 2475 ∣ 9*5^b*11^d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 hb)) (Nat.pow_dvd_pow 11 hd)
  have lb : 2475 ≤ 9*5^b*11^d := Nat.le_of_dvd (by positivity) dh
  have lm : 274725 ≤ core b d s e := Nat.mul_le_mul lb (sl.trans (Nat.le_self_pow (by omega : e ≠ 0) s))
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬274725*111*111*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 5000000000 := by
    by_contra! ge
    exact (by decide : ¬274725*111*111*111*5000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 10000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := ((ge.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
    have rr := (((ge.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬274725*10000*10000*10000*10000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul lm xx) pp) qq) rr) hn)
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hw.1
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
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have su := upper_first hs₀ hx hp hq hr sx xp pq qr ht eq
  have dv : 2475 ∣ core b d s e := dvd_mul_of_dvd_left dh _
  have dx := dvd_mul_of_dvd_left dv (x^f)
  have dp := dvd_mul_of_dvd_left dx (p^i)
  have dq := dvd_mul_of_dvd_left dp (q^j)
  have dr := dvd_mul_of_dvd_left dq (r^k)
  have g : Good (core b d s e) := (prefix_good hb hd).mul dh hs₀.pos
    (hs₀.coprime_iff_not_dvd.mp (base_coprime hs₀ (by omega) b d)) (by omega) e
  have gx := g.mul dv hx.pos (hx.coprime_iff_not_dvd.mp cx) (by omega) f
  have gp := gx.mul dx hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) i
  have gq := gp.mul dp hq.pos (hq.coprime_iff_not_dvd.mp cq) (by omega) j
  have gr : Good (m*r^k) := gq.mul dq hr.pos (hr.coprime_iff_not_dvd.mp cr) (by omega) k
  have gaps : t = 2 ∨ t = 7 ∨ t = 22 := by
    by_contra! exc
    have hrep : Represents (m*r^k) t := by
      by_cases hl : 23 ≤ t
      · obtain ⟨hi',cover,hhi⟩ := gr
        exact cover t hl (by omega)
      exact small dr (by omega) exc
    obtain ⟨s,ds,st⟩ := hrep
    apply represented_excess hw hs _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩
  have nd {v : ℕ} (ha : v ∣ core b d s e) (ht : ¬v ∣ t) : ¬v ∣ sigma 1 (core b d s e) := by
    intro hv
    have ha' : v ∣ 2*(core b d s e*x^f*p^i*q^j*r^k) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _) _) _
    apply ht
    apply (Nat.dvd_add_iff_right ha').mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _) _) _
  have ds : 3 ∣ core b d s e := dvd_trans (by decide : 3 ∣ 2475) dv
  have n3 := nd ds (by omega)
  rw [sigma_prefix hs₀ (by omega)] at n3
  have dd : 2 ≤ d := by
    by_contra! lt
    rw [show d=1 by omega,sig11_1] at n3
    exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have bb : b=2 ∨ b=4 ∨ 6 ≤ b := by
    have h₃ : b ≠ 3 := by
      intro h
      rw [h,sig5_3] at n3
      exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _)
    have h₅ : b ≠ 5 := by
      intro h
      rw [h,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)] at n3
      exact n3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _)
    omega
  have lt : m < m*r^k := lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))
  rcases bb with b₂|b₄
  · have s113 := first_prime hs₀ sl (lt_of_not_ge (first b₂ dd))
    have x163 : x ≤ 163 := by
      have block := lt_of_not_ge (second b₂ dd s113)
      have := hx.eq_two_or_odd
      omega
    subst s
    have ee : 2 ≤ e := by
      by_contra! lt'
      rw [show e=1 by omega,pow_one,sigma_prime hs₀] at n3
      exact n3 (dvd_mul_of_dvd_right (by decide) _)
    have bound := deficit hs₀ hx hp hq sl sx xp pq hf hi hj hdef lt hb dd ee
    rw [sigma_prefix hs₀ (by decide),sig5_2,sig11_2,
        sigma_one_apply_prime_pow (by decide : Nat.Prime 113)] at bound
    have small : 347636025*x*p*q*r < 10^21 := by
      have dc : core 2 2 113 2 ∣ core b d 113 e := prefix_dvd hb dd ee
      have lm : 347636025 ≤ core b d 113 e := Nat.le_of_dvd (by unfold core; positivity) dc
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul lm (Nat.le_self_pow hf.ne' x)) (Nat.le_self_pow hi.ne' p))
        (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r)) hn
    exact small_tail hp.pos hq.pos xl x163 pq qr bound small
  have su' : s < 195 := lt_of_not_ge (higher (by omega) dd)
  have bound := deficit hs₀ hx hp hq sl sx xp pq hf hi hj hdef lt (by omega : 4 ≤ b) dd he
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    upper_powers hs₀ hx hp hq hr sl su' sx xp pq qr b₄ dd he hf hi hj hk bound hn
  rw [sigma_prefix hs₀ (by omega),sig11_2,
    show sigma 1 (5^4) = 781 from (sigma_one_apply_prime_pow (i:=4)
      (by decide : Nat.Prime 5)).trans (by decide)] at eq
  simp only [pow_one,sigma_prime hs₀,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at eq
  simp only [pow_one] at dr
  exact mod_three (dvd_trans (by decide : 11 ∣ 2475) dr)
    (dvd_trans (by decide : 3 ∣ 2475) dr) gaps hs₀ hx hp hq hr sl sx xp pq qr eq

end FivePrimes

open FivePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro supplied xs ys h primes
  obtain ⟨high,_,_,_,wide,special⟩ := supplied
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨s,e⟩,ys⟩
  · simp at hl
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨sl,sl',hs,os,he,sx,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,d⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 11 = w := hc.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have first : b=2 → 2 ≤ d → 127 ≤ s → False := by
    intro bb dd h₁
    refine high [(3,2),(5,b),(11,d)] [(s,e),(x,f),(p,i),(q,j),(r,k)] ?_ primes hn hw hdef
    refine ⟨?_,⟨h₁,sl',hs,os,he,sx,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
    exact .cons ha (.cons ⟨hb.1,rfl,hb.2.2.1,fun _ => bb.symm⟩
      (.cons ⟨hc.1,rfl,dd,fun h => False.elim (Bool.false_ne_true h)⟩ .nil))
  have second : b=2 → 2 ≤ d → s=113 → 165 ≤ x → False := by
    intro bb dd ss h₂
    refine special [(3,2),(5,b),(11,d),(s,e)] [(x,f),(p,i),(q,j),(r,k)] ?_ primes hn hw hdef
    refine ⟨?_,⟨h₂,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
    exact .cons ha (.cons ⟨hb.1,rfl,hb.2.2.1,fun _ => bb.symm⟩
      (.cons ⟨hc.1,rfl,dd,fun h => False.elim (Bool.false_ne_true h)⟩
        (.cons ⟨hs,ss.symm,he,fun h => False.elim (Bool.false_ne_true h)⟩ .nil)))
  have higher : 3 ≤ b → 2 ≤ d → 195 ≤ s → False := by
    intro bb dd h₃
    refine wide [(3,2),(5,b),(11,d)] [(s,e),(x,f),(p,i),(q,j),(r,k)] ?_ primes hn hw hdef
    refine ⟨?_,⟨h₃,sl',hs,os,he,sx,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
    exact .cons ha (.cons ⟨hb.1,rfl,bb,fun h => False.elim (Bool.false_ne_true h)⟩
      (.cons ⟨hc.1,rfl,dd,fun h => False.elim (Bool.false_ne_true h)⟩ .nil))
  have hn' : n = core b d s e * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 he hf hi hj hk hs hx hp hq hr sl
    (by omega) (by omega) (by omega) (by omega) first second higher hn hw hdef
