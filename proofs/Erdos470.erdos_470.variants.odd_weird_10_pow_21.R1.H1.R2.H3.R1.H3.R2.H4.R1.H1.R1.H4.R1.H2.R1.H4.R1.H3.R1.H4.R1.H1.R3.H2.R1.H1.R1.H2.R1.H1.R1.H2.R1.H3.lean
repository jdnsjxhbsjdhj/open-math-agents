import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel

/-
The divisor sums of 2475 give an interval starting at 23 with only
2, 7 and 22 missing below. The same holds through eight ninths of
this family. The three possible excesses force 11² and 89². AM–GM
on three further prime factors makes every remaining exponent exact.
The four primes are 1 modulo 6. Expanding their product and the
product of their successors modulo 144 gives a progression of only
150 possible products. In each case test whether the first prime
divides the product and its successor divides the divisor sum.
-/

namespace FourPrimes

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

private def core (b c e : ℕ) := 9 * 5^b * 11^c * 89^e

private lemma prefix_dvd {a b c d e f : ℕ} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    core a c e ∣ core b d f :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ab))
    (Nat.pow_dvd_pow _ cd)) (Nat.pow_dvd_pow _ ef)

private lemma prefix_good {b c e : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (core b c e) := by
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
  have good : Good (9 * 5^b * 11^c) := ⟨_,h₂,by rw [← hm]; ring⟩
  have hd : 2475 ∣ 9*5^b*11^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hl := Nat.le_of_dvd (by positivity) hd
  apply good.mul hd (by decide) _ (by omega) e
  apply (by decide : Nat.Prime 89).coprime_iff_not_dvd.mp
  exact ((show Nat.Coprime 89 9 by decide).mul_right
    ((show Nat.Coprime 89 5 by decide).pow_right b) |>.mul_right
      ((show Nat.Coprime 89 11 by decide).pow_right c))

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

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 89 < p) (b c e : ℕ) :
    p.Coprime (core b c e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h | h) | h) | h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_prefix (b c e : ℕ) : sigma 1 (core b c e) =
    13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (89^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  exact sigma_mul ((((by decide : Nat.Coprime 9 89).mul_left
    ((by decide : Nat.Coprime 5 89).pow_left b)).mul_left
      ((by decide : Nat.Coprime 11 89).pow_left c)).pow_right e) hc rfl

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

private lemma sigma_min : sigma 1 (core 2 2 2) = 429381589 := by
  rw [sigma_prefix,sig5_2,sig11_2,sigma_one_apply_prime_pow (by decide : Nat.Prime 89)]
  decide

private lemma minimum {b c e : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (h : ¬3 ∣ sigma 1 (core b c e)) : (b=2 ∨ 4 ≤ b) ∧ (c=2 ∨ 4 ≤ c) ∧ 2 ≤ e := by
  rw [sigma_prefix] at h
  have b₃ : b ≠ 3 := by
    intro hb'
    apply h
    rw [hb',sig5_3]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _
  have c₁ : c ≠ 1 := by
    intro hc'
    apply h
    rw [hc',sig11_1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  have c₃ : c ≠ 3 := by
    intro hc'
    apply h
    rw [hc',sig11_3]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  have e₁ : e ≠ 1 := by
    intro he'
    apply h
    rw [he',pow_one,sigma_prime (by decide : Nat.Prime 89)]
    exact dvd_mul_of_dvd_right (by decide) _
  omega

private lemma lower {b c e u v w : ℕ} (hb : u ≤ b) (hc : v ≤ c) (he : w ≤ e) :
    core u v w ≤ core b c e := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd hb hc he)

private lemma mean_bound {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 91 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 2 2 2*x*p*q) < 2*(core 2 2 2*x*p*q)) : 224 ≤ x ∧ 672^4 ≤ x*p*q*r := by
  have cx := prefix_coprime hx (by omega) 2 2 2
  have cp := (prefix_coprime hp (by omega) 2 2 2).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 2 2).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_min] at hd
  change 429381589*(x+1)*(p+1)*(q+1) < 2*(215649225*x*p*q) at hd
  have h : 224*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 672^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 672 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 671*671*671 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬672^3 ≤ 671*671*671) (ht.trans hl)
  have xl' : 224 ≤ x := Nat.le_of_mul_le_mul_right
    (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (h.trans_eq (by ring : x*p*q=x*(p*q))))
    (Nat.mul_pos hp.pos hq.pos)
  exact ⟨xl',Nat.mul_le_mul ht hr⟩

private lemma force {x p q r b d e f i j k : ℕ}
    (hb : b = 2 ∨ 4 ≤ b) (hd : d = 2 ∨ 4 ≤ d) (he : 2 ≤ e)
    (xl : 91 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 672^4 ≤ x*p*q*r) (hn : core b d e*x^f*p^i*q^j*r^k < 10^21) :
    b = 2 ∧ d = 2 ∧ e = 2 ∧ f = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  have small : core b d e * 672^4 * 91^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have eq : core b d e*x^f*p^i*q^j*r^k =
        core b d e*(x*p*q*r)*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    rw [eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left xl _) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
  have bl : 2 ≤ b := by omega
  have dl : 2 ≤ d := by omega
  have base : core b d e * 672^4 < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) small
  have hb' : b=2 := by
    rcases hb with h|h
    · exact h
    exfalso
    exact (by decide : ¬core 4 2 2 * 672^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower h dl he)) base)
  have hd' : d=2 := by
    rcases hd with h|h
    · exact h
    exfalso
    exact (by decide : ¬core 2 4 2 * 672^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower bl h he)) base)
  have he' : e=2 := by
    by_contra! ge
    exact (by decide : ¬core 2 2 3 * 672^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower bl dl (by omega))) base)
  have hz : f-1+(i-1)+(j-1)+(k-1) = 0 := by
    by_contra! ge
    exact (by decide : ¬core 2 2 2 * 672^4 * 91 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (lower bl dl he))
        (Nat.le_self_pow ge 91)) small)
  omega

private lemma sieve : (List.range 150).all (fun k =>
    let z := 29204581885 + 30915474408*k
    (List.range 214).all (fun j =>
      let a := 223 + 6*j
      !decide (a ∣ z) || !decide (429381589*(a+1) ∣ 2*(215649225*z)+22))) = true := by
  decide +kernel

private lemma expansion {x p q r : ℕ} (hx : x % 6 = 1) (hp : p % 6 = 1)
    (hq : q % 6 = 1) (hr : r % 6 = 1) :
    ∃ w : ℕ, (x+1)*(p+1)*(q+1)*(r+1) + 144*w = 8*(x*p*q*r+1) := by
  obtain ⟨a,rfl⟩ : ∃ a, x = 1+6*a := ⟨x/6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, p = 1+6*b := ⟨p/6,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, q = 1+6*c := ⟨q/6,by omega⟩
  obtain ⟨d,rfl⟩ : ∃ d, r = 1+6*d := ⟨r/6,by omega⟩
  refine ⟨a*b+a*c+a*d+b*c+b*d+c*d + 9*(a*b*c+a*b*d+a*c*d+b*c*d) + 63*a*b*c*d, ?_⟩
  ring

private lemma residue {z y w : ℕ} (he : 429381589*y = 2*(215649225*z)+22)
    (hw : y + 144*w = 8*(z+1)) : z % 30915474408 = 29204581885 := by
  have hd : 30915474408 ∣ 29413597277*z + 29197948063 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right 30915474408 w)).mpr
    exact ⟨z+1,by linarith only [he,hw]⟩
  have eq : 29413597277*z + 29197948063 ≡
      29413597277*29204581885 + 29197948063 [MOD 30915474408] := by
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (by decide)
  have cp : Nat.Coprime 30915474408 29413597277 := by decide
  have h : z ≡ 29204581885 [MOD 30915474408] := Nat.ModEq.cancel_left_of_coprime cp
    (Nat.ModEq.add_right_cancel' 29197948063 eq)
  exact h

private lemma sieve_sound {z x : ℕ} (hz : z%30915474408=29204581885)
    (hn : 215649225*z < 10^21) (xl : 224 ≤ x) (xu : x < 1500) (hx : x%6=1)
    (dz : x ∣ z) (ds : 429381589*(x+1) ∣ 2*(215649225*z)+22) : False := by
  let k := z / 30915474408
  let j := (x-223) / 6
  have hz' : z = 29204581885+30915474408*k := by unfold k; omega
  have hx' : x = 223+6*j := by unfold j; omega
  have hk : k < 150 := by omega
  have hj : j < 214 := by omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp sieve k (List.mem_range.mpr hk))
    j (List.mem_range.mpr hj)
  rw [hz',hx'] at dz ds
  simp only [dz,ds,decide_true,Bool.not_true,Bool.or_self] at h
  contradiction

private lemma six {x : ℕ} (hx : x.Prime) (xl : 91 ≤ x) (h : (x+1)%3=2) : x%6=1 := by
  have := hx.eq_two_or_odd
  omega

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 91 ≤ a) (hh : ¬3 ∣ a+1) :
    (a+1)%3=2 := by
  have ne : ¬3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h)
  omega

private lemma small_gap {n s t : ℕ} (h : s=2*n+t)
    (ht : t=2 ∨ t=7 ∨ t=22) (dn : 3 ∣ n) (ds : 2 ∣ s)
    (sm : s%3=1) : t=22 := by omega

private lemma not_three {n s t : ℕ} (h : s=2*n+t) (ht : t=2 ∨ t=7 ∨ t=22)
    (dn : 3 ∣ n) : ¬3 ∣ s := by omega

private lemma mod_prod {a b c d : ℕ} (ha : a%3=2) (hb : b%3=2) (hc : c%3=2) (hd : d%3=2) :
    (429381589*a*b*c*d)%3=1 := by
  rw [Nat.mul_mod _ d, Nat.mul_mod _ c, Nat.mul_mod _ b, Nat.mul_mod _ a, ha,hb,hc,hd]

private lemma forbidden {x p q r t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 224 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : 215649225*x*p*q*r < 10^21)
    (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (eq : 429381589*(x+1)*(p+1)*(q+1)*(r+1) = 2*(215649225*x*p*q*r)+t) : False := by
  have h₃ : 3 ∣ 215649225*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 215649225) _) _) _) _
  have even : 2 ∣ 429381589*(x+1)*(p+1)*(q+1)*(r+1) := by
    apply dvd_mul_of_dvd_right
    have := hr.eq_two_or_odd
    omega
  have bad : ¬3 ∣ 429381589*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (429381589*(x+1)*(p+1)*(q+1)*(r+1))%3 = 1 :=
    mod_prod mx mp mq mr
  have tt := small_gap eq ht h₃ even sm
  rw [tt] at eq
  have xu : x < 1500 := by
    by_contra! ge
    exact (by decide : ¬215649225*1500*1500*1500*1500 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ge) (by omega)) (by omega)) (by omega)) hn)
  have hx₆ := six hx (by omega) mx
  obtain ⟨w,hw⟩ := expansion hx₆ (six hp (by omega) mp) (six hq (by omega) mq) (six hr (by omega) mr)
  have eq' : 429381589*((x+1)*(p+1)*(q+1)*(r+1)) = 2*(215649225*(x*p*q*r))+22 := by
    simpa only [← mul_assoc] using eq
  have dv : 429381589*(x+1) ∣ 2*(215649225*(x*p*q*r))+22 := by
    rw [← eq', ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact sieve_sound (residue eq' hw) (by simpa only [← mul_assoc] using hn) xl xu hx₆
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) dv

private lemma exclude {b d e x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 91 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b d e * x^f * p^i * q^j * r^k < 10^21)
    (hw : (core b d e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b d e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b d e
  have cp := (prefix_coprime hp (by omega) b d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b d e * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have lm : 220275 ≤ core b d e := lower hb hd he
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬220275*91*91*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 7000000000 := by
    by_contra! ge
    exact (by decide : ¬220275*91*91*91*7000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 10000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := ((ge.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
    have rr := (((ge.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬220275*10000*10000*10000*10000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul lm xx) pp) qq) rr) hn)
  have dv : 2475 ∣ core b d e := dvd_trans (by decide) (prefix_dvd hb hd he)
  have dx := dvd_mul_of_dvd_left dv (x^f)
  have dp := dvd_mul_of_dvd_left dx (p^i)
  have dq := dvd_mul_of_dvd_left dp (q^j)
  have dr := dvd_mul_of_dvd_left dq (r^k)
  have g : Good (core b d e) := prefix_good hb hd
  have gx := g.mul dv hx.pos (hx.coprime_iff_not_dvd.mp cx) (by omega) f
  have gp := gx.mul dx hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) i
  have gq := gp.mul dp hq.pos (hq.coprime_iff_not_dvd.mp cq) (by omega) j
  have gr : Good (m*r^k) := gq.mul dq hr.pos (hr.coprime_iff_not_dvd.mp cr) (by omega) k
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
  unfold m at eq
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
    isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)] at eq
  have nd {v : ℕ} (ha : v ∣ core b d e) (ht : ¬v ∣ t) : ¬v ∣ sigma 1 (core b d e) := by
    intro hv
    have ha' : v ∣ 2*(core b d e*x^f*p^i*q^j*r^k) := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _) _) _
    apply ht
    apply (Nat.dvd_add_iff_right ha').mpr
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _) _) _
  have ds : 3 ∣ core b d e := dvd_trans (by decide : 3 ∣ 2475) dv
  obtain ⟨bb,dd,ee⟩ := minimum hb hd he (nd ds (by omega))
  have sd : core 2 2 2 ∣ core b d e := prefix_dvd hb (by omega) ee
  have sm : core 2 2 2*x*p*q ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul sd (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have dl := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' sm)
      (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  obtain ⟨xl',bound⟩ := mean_bound hx hp hq xl xp pq qr dl
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := force bb dd ee xl xp pq qr hf hi hj hk bound hn
  rw [pow_one,pow_one,pow_one,pow_one,sigma_min,sigma_prime hx,sigma_prime hp,
    sigma_prime hq,sigma_prime hr] at eq
  simp only [pow_one] at hn
  exact forbidden hx hp hq hr xl' xp pq qr hn gaps eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro xs ys h _
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,f⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,hf,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨v,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨w,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain ⟨⟨y,d⟩,xs,hd,s₄,rfl⟩ := List.forall₂_cons_left_iff.mp s₃
  obtain rfl := List.forall₂_nil_left_iff.mp s₄
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 11 = w := hc.2.1
  obtain rfl : 89 = y := hd.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) hn hw hdef
