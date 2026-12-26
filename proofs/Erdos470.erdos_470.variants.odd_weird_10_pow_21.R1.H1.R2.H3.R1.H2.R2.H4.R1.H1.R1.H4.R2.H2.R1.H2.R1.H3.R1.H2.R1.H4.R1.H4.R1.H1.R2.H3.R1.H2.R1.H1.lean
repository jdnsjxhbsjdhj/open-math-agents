import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1

-- Credit: @para1lel

/-!
After applying the eight supplied cases, either 11 occurs once or the
first free prime is one of 109, 113, 131, 137. Starting with divisors of
2475, lift intervals of subset sums through prime powers by reserving
representatives coprime to the radix. If the last prime is too large,
use deficiency of the product preceding it instead.

For the three gaps, congruences and deficiency leave a short list of
prefixes A with divisor sum B. The small excess bounds the sum of the
reciprocals of the last three primes. A weighted arithmetic-geometric
mean inequality then bounds the total exponent by four. Congruences on
the product of the two primes occurring once and discriminant tests
certify the remaining cases.
-/

namespace Cutoff85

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

private def core (x b c e : ℕ) := 9 * 5^b * 11^c * x^e

private lemma prefix_dvd {x a b c d e f : ℕ} (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    core x a c e ∣ core x b d f :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ ab))
    (Nat.pow_dvd_pow _ cd)) (Nat.pow_dvd_pow _ ef)

private lemma prefix_good {x b c e : ℕ} (hx : x.Prime) (xl : 97 ≤ x) (xu : x ≤ 300) (hb : 2 ≤ b) (hc : 1 ≤ c) : Good (core x b c e) := by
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
  apply good.mul hd hx.pos _ (by omega) e
  simp only [hx.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)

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

private lemma prefix_coprime {p x : ℕ} (xl : 97 ≤ x) (hp : p.Prime) (hl : x < p) (b c e : ℕ) :
    p.Coprime (core x b c e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro (((h | h) | h) | h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (hp.dvd_of_dvd_pow h)

private lemma sigma_prefix {x : ℕ} (hx : x.Prime) (xl : 97 ≤ x) (b c e : ℕ) : sigma 1 (core x b c e) =
    13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (x^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  apply sigma_mul _ hc rfl
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hx.coprime_iff_not_dvd.mpr
  simp only [hx.dvd_mul]
  rintro ((h|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hx.dvd_of_dvd_pow h)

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

private lemma sig11_4 : sigma 1 (11^4) = 16105 :=
  (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_5 : sigma 1 (11^5) = 177156 :=
  (sigma_one_apply_prime_pow (i := 5) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_6 : sigma 1 (11^6) = 1948717 :=
  (sigma_one_apply_prime_pow (i := 6) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig11_7 : sigma 1 (11^7) = 21435888 :=
  (sigma_one_apply_prime_pow (i := 7) (by decide : Nat.Prime 11)).trans (by decide)

private lemma sig5_4 : sigma 1 (5^4) = 781 :=
  (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 5)).trans (by decide)

private lemma deficient_bound {n x : ℕ} (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hx : x ∣ n) (lt : x < n) : sigma 1 x < 2*x := by
  have hs : ∑ i ∈ x.properDivisors, i < x := hd x (Nat.mem_properDivisors.mpr ⟨hx,lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma prefix_bound {x a b c d e f p q r : ℕ}
    (hx : x.Prime) (xl : 97 ≤ x) (hp : p.Prime) (pl : x < p) (hq : 1 < q) (hr : 0 < r)
    {i : ℕ} (hi : 0 < i)
    (hd : ∀ u ∈ (core x b d f * p^i * q * r).properDivisors, u.Deficient)
    (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f) :
    13 * sigma 1 (5^a) * sigma 1 (11^c) * sigma 1 (x^e) * (p+1) < 2 * core x a c e * p := by
  have hdiv := Nat.mul_dvd_mul (prefix_dvd (x := x) ab cd ef) (dvd_pow_self p hi.ne')
  have ha : 0 < core x b d f * p^i := by have := hp.pos; have := hx.pos; unfold core; positivity
  have hl : core x a c e * p < core x b d f * p^i * q * r := lt_of_le_of_lt (Nat.le_of_dvd ha hdiv)
    (lt_of_lt_of_le (lt_mul_of_one_lt_right ha hq) (Nat.le_mul_of_pos_right _ hr))
  have hs := deficient_bound hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _) hl
  rw [sigma_mul (prefix_coprime xl hp pl a c e).symm (sigma_prefix hx xl a c e) (sigma_prime hp),
    ← mul_assoc] at hs
  exact hs

private lemma lower_size {x a b c d e f p q r i j k : ℕ}
    (xl : 97 ≤ x) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (pq : p < q) (qr : q < r)
    (hn : core x b d f * p^i * q^j * r^k < 10^21) (ab : a ≤ b) (cd : c ≤ d) (ef : e ≤ f)
    {w : ℕ} (hx : w ≤ p) : core x a c e * w * w * w < 10^21 := by
  have hl := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) ab cd ef)
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl
    (hx.trans (Nat.le_self_pow hi.ne' _))) ((hx.trans pq.le).trans (Nat.le_self_pow hj.ne' _)))
      (((hx.trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' _))) hn

private lemma last {m r k t : ℕ} (hgood : Good m) (hm : 2475 ∣ m)
    (hbig : 2000000000 ≤ m) (hr : r.Prime) (hrm : r.Coprime m) (hk : 0 < k)
    (hn : m*r^k < 10^21) (hd : ∀ u ∈ (m*r^k).properDivisors, u.Deficient)
    (hm3 : m < 47800000000 → 3 ∣ sigma 1 m)
    (he : sigma 1 (m*r^k) = 2*(m*r^k)+t) (ht : 23 ≤ t)
    (hbound : 9*t ≤ 8*(m*r^k)) : Represents (m*r^k) t := by
  by_cases hl : 9*(2*r+23) ≤ 8*m
  · obtain ⟨hi,h,hh⟩ := hgood.mul hm hr.pos (hr.coprime_iff_not_dvd.mp hrm) hl k
    exact h t ht (by omega)
  have rl : 800000000 ≤ r := by omega
  have mm : m < 47800000000 := by
    by_contra! ml
    exact (by decide : ¬47800000000*21000000000 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul ml ((by omega : 21000000000 ≤ r).trans (Nat.le_self_pow hk.ne' r))) hn)
  have k1 : k = 1 := by
    by_contra h
    have h' : 2 ≤ k := by omega
    exact (by decide : ¬2000000000*800000000^2 < 10^21) (lt_of_le_of_lt
      (Nat.mul_le_mul hbig ((Nat.pow_le_pow_left rl 2).trans
        (Nat.pow_le_pow_right hr.pos h'))) hn)
  subst k
  rw [pow_one] at hd he ⊢
  have ms := deficient_bound hd (dvd_mul_right m r)
    (lt_mul_of_one_lt_right (by omega) hr.one_lt)
  have md : 3 ∣ m := (by decide : 3 ∣ 2475).trans hm
  have md' := hm3 mm
  have more : sigma 1 m + 3 ≤ 2*m := by omega
  rw [isMultiplicative_sigma.map_mul_of_coprime hrm.symm, sigma_prime hr] at he
  have ht' := Nat.mul_le_mul_right r more
  obtain ⟨hi,h,hh⟩ := hgood
  exact (h t ht (by linarith only [he, ht', ms, hl, hbig, hh])).lift (dvd_mul_right _ _)

private def Options (x b : ℕ) : Prop :=
  (x = 109 ∨ x = 113 ∨ x = 131 ∨ x = 137) ∧ (127 ≤ x → b = 2)

private lemma first_two {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (bound : 2 ≤ c → Options x b ∧ 127 ≤ p)
    (hn : core x b c e * p^i * q^j * r^k < 10^21) (ht : 0 < t)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t) :
    x ≤ 300 ∧ 9*(2*p+23) ≤ 8 * core x b c e := by
  by_cases hc' : 2 ≤ c
  · obtain ⟨⟨h₁,_⟩,_⟩ := bound hc'
    have m : 331650 ≤ core x b c e := by
      have hd := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) hb hc' he)
      simp only [core,pow_one] at hd ⊢
      omega
    have ph : p < 144500 := by
      by_contra! ph
      exact (by decide : ¬331650*144500*144500*144500 < 10^21)
        (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m ph) ph) ph)
          (lower_size xl hi hj hk pq qr hn le_rfl le_rfl le_rfl le_rfl))
    exact ⟨by omega,by omega⟩
  have h₁ : c = 1 := by omega
  subst c
  have ml := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd (x := x) hb le_rfl he (c := 1))
  rw [sigma_prefix hx xl, sig11_1, core] at h
  simp only [core,pow_one] at ml ⊢
  have h₅ := upper_one (by decide : Nat.Prime 5) 4 le_rfl b
  constructor
  · by_contra! hh
    have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₅
      (upper_one hx 300 hh e)) (upper_one hp 300 (by omega) i))
      (upper_one hq 300 (by omega) j)) (upper_one hr 300 (by omega) k)
    linarith only [hu,h,ht,Nat.zero_le (5^b*x^e*p^i*q^j*r^k)]
  · by_contra! hh
    have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₅
      (upper_one hx 96 xl e)) (upper_one hp 50000 (by omega) i))
      (upper_one hq 50000 (by omega) j)) (upper_one hr 50000 (by omega) k)
    linarith only [hu,h,ht,Nat.zero_le (5^b*x^e*p^i*q^j*r^k)]

private lemma cover_large {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (bound : 2 ≤ c → Options x b ∧ 127 ≤ p)
    (hn : core x b c e * p^i * q^j * r^k < 10^21)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient)
    (ht : 23 ≤ t) (hs : sigma 1 (core x b c e * p^i * q^j * r^k) =
      2*(core x b c e * p^i * q^j * r^k)+t)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t)
    (hu : 9*t ≤ 8*(core x b c e * p^i * q^j * r^k)) :
    Represents (core x b c e * p^i * q^j * r^k) t := by
  obtain ⟨xu,sp⟩ := first_two hb hc he hi hj hk hx hp hq hr xl xp pq qr bound hn (by omega) h
  have h2475 : 2475 ∣ core x b c e := by
    have hd := prefix_dvd (x := x) hb hc (Nat.zero_le e)
    rw [show core x 2 1 0 = 2475 by unfold core; rw [pow_zero]; rfl] at hd
    exact hd
  have mp : 0 < core x b c e := by unfold core; positivity
  have hm : 240075 ≤ core x b c e := by
    have h₁ := Nat.le_of_dvd mp (prefix_dvd hb hc he)
    simp only [core,pow_one] at h₁ ⊢
    omega
  have pl : 98 ≤ p := by omega
  have cp := prefix_coprime xl hp (by omega) b c e
  have cq := (prefix_coprime xl hq (by omega) b c e).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime xl hr (by omega) b c e).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  have gp := (prefix_good (e := e) hx xl xu hb hc).mul h2475 hp.pos (hp.coprime_iff_not_dvd.mp cp) sp i
  have hl := Nat.mul_le_mul hm (pl.trans (Nat.le_self_pow hi.ne' p))
  have qu : q < 7200000 := by
    by_contra! qh
    exact (by decide : ¬240075*98*7200000*7200000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hl (qh.trans (Nat.le_self_pow hj.ne' q)))
        ((qh.trans qr.le).trans (Nat.le_self_pow hk.ne' r))) hn)
  have dm := dvd_mul_of_dvd_left h2475 (p^i)
  have gq := gp.mul dm hq.pos (hq.coprime_iff_not_dvd.mp cq) (by omega) j
  have ml := Nat.mul_le_mul hl ((pl.trans pq.le).trans (Nat.le_self_pow hj.ne' q))
  apply last gq (dvd_mul_of_dvd_left dm _) (by omega) hr cr hk hn hd _ hs ht hu
  intro smallm
  have c1 : c = 1 := by
    by_contra cn
    have cl : 2 ≤ c := by omega
    obtain ⟨⟨x₁,_⟩,p₁⟩ := bound cl
    have cm : 2967525 ≤ core x b c e := by
      have h₁ := Nat.le_of_dvd mp (prefix_dvd hb cl he)
      simp only [core,pow_one] at h₁ ⊢
      omega
    exact (by decide : ¬2967525*127*127 < 47800000000) (lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul cm (p₁.trans (Nat.le_self_pow hi.ne' _)))
        ((p₁.trans pq.le).trans (Nat.le_self_pow hj.ne' _))) smallm)
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i), sigma_prefix hx xl, c1, sig11_1]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (by decide) _) _) _) _

private lemma lower_one {p i : ℕ} (hp : p.Prime) (hi : 0 < i) :
    (p+1) * p^i ≤ sigma 1 (p^i) * p := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [sigma_one_apply_prime_pow hp,sum_range_succ]
  have hl : p^i ≤ ∑ h ∈ range (i+1), p^h :=
    single_le_sum (f := fun h => p^h) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self i))
  rw [pow_succ]
  linarith only [Nat.mul_le_mul_right p hl]

private lemma inverse_bound {A B L p q r i j k t : ℕ}
    (hb : 22 ≤ B) (hs : 2*A*L ≤ (L+1)*B)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : t ≤ 22)
    (h : B * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (A * p^i * q^j * r^k) + t) :
    L * (p*q+p*r+q*r) ≤ p*q*r := by
  have hu : B*(p+1)*(q+1)*(r+1) ≤ 2*A*p*q*r + 22 := by
    have h₁ := Nat.mul_le_mul_left B (Nat.mul_le_mul (Nat.mul_le_mul (lower_one hp hi)
      (lower_one hq hj)) (lower_one hr hk))
    have h₂ := Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow hi.ne' p)
      (Nat.le_self_pow hj.ne' q)) (Nat.le_self_pow hk.ne' r))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < p^i*q^j*r^k by
      have := hp.pos; have := hq.pos; have := hr.pos; positivity)
    linarith only [h₁,h₂,congrArg (fun a => a*(p*q*r)) h]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B by omega)
  linarith only [Nat.mul_le_mul_left L hu, Nat.mul_le_mul_right (p*q*r) hs,
    Nat.mul_le_mul_left L hb, Nat.zero_le (B*L*(p+q+r))]

private lemma pair_lower {L p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 4*L^2 ≤ q*r := by
  have hl : L*(q+r) ≤ q*r := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [h,Nat.zero_le (L*q*r)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
  have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
  linarith only [Nat.mul_le_mul_left (L^2) am,Nat.mul_le_mul hl hl]

/- Applying AM-GM to 1/(3p), 1/(3p), 1/(3p), 1/q, 1/r gives
3125·L⁵ ≤ 27·p³qr. The factorization below avoids real powers. -/
private lemma weighted {L p q r : ℕ} (hl : 117 ≤ L) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : L*(p*q+p*r+q*r) ≤ p*q*r) : 3125 * L^5 ≤ 27 * (p^3*q*r) := by
  have lp : L < p := by
    apply Nat.lt_of_mul_lt_mul_right (show L*(q*r) < p*(q*r) from ?_)
    linarith only [h, show 0 < L*p*q by positivity, Nat.zero_le (L*p*r)]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lp.le
  have dp : 0 < d := by omega
  have he : L*p*(q+r) ≤ d*(q*r) := by
    linarith only [h,congrArg (fun z => z*(q*r)) hd]
  have hl' : 4*L^2*p^2 ≤ d^2*(q*r) := by
    have am : 4*q*r ≤ (q+r)^2 := by zify; nlinarith [sq_nonneg ((q:ℤ) - r)]
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hr)
    linarith only [Nat.mul_le_mul_left (L^2*p^2) am,Nat.mul_le_mul he he]
  have hp' : 3125*L^3*d^2 ≤ 108*p^5 := by
    rw [hd]
    zify
    have hh := mul_nonneg (sq_nonneg (3*(d:ℤ)-2*L))
      (show (0:ℤ) ≤ 27*(L:ℤ)^3 + 216*L^2*d + 76*L*d^2 + 12*d^3 by positivity)
    linarith only [hh]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*p^2 by positivity)
  linarith only [Nat.mul_le_mul_left (3125*L^3) hl', Nat.mul_le_mul_right (q*r) hp']

/- In the two small even excess cases, isolating two odd primes q < r
leaves a·q·r+c = b·(q+1)/2·(r+1)/2. The row starts with the least
solution z to a·z+c ≡ 0 modulo b. Subsequent entries are square-root
bounds for each possible product in this progression, in increasing order.
An empty row certifies the divisibility obstruction. -/
private abbrev nonSquare (a b c z w : ℕ) : Prop :=
  let s := 4 * ((a*z+c)/b) - z - 1
  s*s < 4*z ∨ (w*w+4*z < s*s ∧ s*s < (w+1)*(w+1)+4*z)

private def checkProgression (a b c d : ℕ) : ℕ → List ℕ → Bool
  | z, [] => decide (10^21 ≤ a*z)
  | z, w :: ws => decide (nonSquare a b c z w) && checkProgression a b c d (z+d) ws

private def row (a b c : ℕ) : List ℕ → Bool
  | [] => decide (¬b.gcd a ∣ c)
  | z :: ws =>
    let d := b / b.gcd a
    decide (z < d ∧ (a*z+c) % b = 0) && checkProgression a b c d z ws

private lemma progression_sound {a b c d z t : ℕ} {ws : List ℕ}
    (h : checkProgression a b c d z ws = true) (ht : a*t < 10^21)
    (k : ℕ) (he : t = z + d*k) : ∃ w, nonSquare a b c t w := by
  induction ws generalizing z k with
  | nil =>
    simp only [checkProgression, decide_eq_true_eq] at h
    exact False.elim (ht.not_ge (h.trans (Nat.mul_le_mul_left _ (by omega))))
  | cons w ws ih =>
    simp only [checkProgression, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simp only [Nat.mul_zero, add_zero] at he; exact ⟨w, he.symm ▸ h.1⟩
    | succ k => exact ih h.2 k (by rw [he, Nat.mul_succ]; ac_rfl)

private lemma row_sound {a b c t : ℕ} {ws : List ℕ}
    (h : row a b c ws = true) (hb : 0 < b) (ht : a*t < 10^21)
    (hd : b ∣ a*t+c) : ∃ w, nonSquare a b c t w := by
  cases ws with
  | nil =>
    simp only [row, decide_eq_true_eq] at h
    exact False.elim (h ((Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right b a) t)).mpr ((Nat.gcd_dvd_left b a).trans hd)))
  | cons z ws =>
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
    have h₁ : a*z+c ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero h.1.2)
    have h₂ := Nat.modEq_zero_iff_dvd.mpr hd
    have h₃ : a*z ≡ a*t [MOD b] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl c) (h₁.trans h₂.symm)
    have he : z = t % (b/b.gcd a) :=
      (Nat.mod_eq_of_lt h.1.1).symm.trans (Nat.ModEq.cancel_left_div_gcd hb h₃)
    exact progression_sound h.2 ht (t/(b/b.gcd a)) (by rw [he, Nat.mod_add_div])

private lemma no_square {q r w : ℕ} (qr : q < r)
    (h : (q+r)*(q+r) < 4*(q*r) ∨ (w*w + 4*(q*r) < (q+r)*(q+r) ∧
      (q+r)*(q+r) < (w+1)*(w+1) + 4*(q*r))) : False := by
  have eq : (q+r)*(q+r) = (r-q)*(r-q) + 4*(q*r) := by
    have := Nat.sub_add_cancel qr.le
    nlinarith [congrArg (fun a => a*a) this, congrArg (fun a => q*a) this]
  rw [eq] at h
  rcases h with h | ⟨hl, hu⟩
  · omega
  by_cases le : r-q ≤ w
  · have := Nat.mul_le_mul le le
    omega
  · have lt : w+1 ≤ r-q := by omega
    have := Nat.mul_le_mul lt lt
    omega

private def coeff (A p : ℕ) (square : Bool) :=
  if square then A * (p^2) else A * p

private def modulus (B p : ℕ) (square : Bool) :=
  if square then 2 * B * (1+p+p*p) else 2 * B * (p+1)

private def rows (A B : ℕ) (square : Bool) (c : ℕ) : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, ws :: data => row (coeff A p square) (modulus B p square) c ws && rows A B square c ps data

private lemma rows_sound {A B : ℕ} {square : Bool} {p c : ℕ} {ps : List ℕ} {data : List (List ℕ)}
    (h : rows A B square c ps data = true) (hp : p ∈ ps) :
    ∃ ws, row (coeff A p square) (modulus B p square) c ws = true := by
  induction ps generalizing data with
  | nil => simp at hp
  | cons u us ih =>
    cases data with
    | nil => simp [rows] at h
    | cons w ws =>
      simp only [rows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w, h.1⟩
      · exact ih h.2 hp

private def sieve (n : ℕ) : List ℕ :=
  ((List.range n).map fun i => 127 + 2*i).filter fun p =>
    decide (p.gcd 961380175077106319535 = 1)

private lemma sieve_mem {p n : ℕ} (hp : p.Prime) (ho : Odd p)
    (lo : 127 ≤ p) (hi : p < 127 + 2*n) : p ∈ sieve n := by
  apply List.mem_filter.mpr
  rw [Nat.odd_iff] at ho
  refine ⟨List.mem_map.mpr ⟨(p - 127) / 2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
  apply decide_eq_true
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59
  simp only [hp.dvd_mul]
  intro h
  rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;>
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private def Checked (A B : ℕ) (square : Bool) : Prop :=
  ∀ c, c = 1 ∨ c = 11 → ∃ data, rows A B square c (sieve (if square then 3737 else 187)) data = true

private def Certified (A B : ℕ) : Prop :=
  323460225 ≤ A ∧ 22 ≤ B ∧ B*501^3 ≤ 2*A*500^3 ∧
  (∃ L : ℕ, 117 ≤ L ∧ 2*A*L ≤ (L+1)*B ∧ 27*10^21 ≤ A*3125*L^5) ∧
  Checked A B false ∧ (10^21 ≤ A*127^2*(4*117^2) ∨ Checked A B true)

private lemma obstruction {A B p q r c : ℕ} {square : Bool}
    (hb : 22 ≤ B) (hc₁ : Checked A B square) (hp : p.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r) (qr : q < r)
    (pl : 127 ≤ p) (pu : p < (if square then 7601 else 501)) (hc : c = 1 ∨ c = 11)
    (hn : coeff A p square * (q*r) < 10^21)
    (h : modulus B p square * (q+1)*(r+1) = 4*(coeff A p square * (q*r) + c)) : False := by
  obtain ⟨ws, good⟩ : ∃ ws, row (coeff A p square) (modulus B p square) c ws = true := by
    obtain ⟨data,hd⟩ := hc₁ c hc
    exact rows_sound hd (sieve_mem hp op pl (by cases square <;> simp at pu ⊢ <;> omega))
  let a := coeff A p square
  let b := modulus B p square
  have bp : 0 < b := by unfold b modulus; split <;> positivity
  obtain ⟨u, hq⟩ : ∃ u : ℕ, q+1 = 2*u := ⟨q/2+1, by rw [Nat.odd_iff] at oq; omega⟩
  obtain ⟨v, hr⟩ : ∃ v : ℕ, r+1 = 2*v := ⟨r/2+1, by rw [Nat.odd_iff] at or'; omega⟩
  have hdiv : a*(q*r)+c = b*(u*v) := by
    rw [hq, hr] at h
    change b*(2*u)*(2*v) = 4*(a*(q*r)+c) at h
    linarith only [h]
  obtain ⟨w, hw⟩ := row_sound good bp hn ⟨_, hdiv⟩
  have he : 4 * ((a*(q*r)+c) / b) - q*r - 1 = q+r := by
    rw [hdiv, Nat.mul_div_cancel_left _ bp]
    have hs : 4*(u*v) = (q+1)*(r+1) := by rw [hq, hr]; ring
    rw [hs, show (q+1)*(r+1) = q*r+(q+r)+1 by ring]
    omega
  apply no_square (w := w) qr
  rw [← he]
  exact hw

private lemma single {A B p q r t : ℕ} (cert : Certified A B)
    (hp : p.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (pq : p < q) (qr : q < r) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (hn : A*p*q*r < 10^21)
    (h : B*(p+1)*(q+1)*(r+1) = 2*(A*p*q*r)+t) : False := by
  obtain ⟨_,hb,base,_,ok,_⟩ := cert
  have pu : p < 501 := by
    by_contra! ph
    have uu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul base
      (by omega : 500*(p+1) ≤ 501*p)) (by omega : 500*(q+1) ≤ 501*q))
      (by omega : 500*(r+1) ≤ 501*r)
    linarith only [uu,h,show 0 < t by omega]
  have even : 2 ∣ B*(p+1)*(q+1)*(r+1) :=
    dvd_mul_of_dvd_right (by rw [Nat.odd_iff] at or'; omega) _
  obtain ⟨c,hc,rfl⟩ : ∃ c : ℕ, (c = 1 ∨ c = 11) ∧ t = 2*c := by
    by_cases ht' : t = 2
    · exact ⟨1, Or.inl rfl, ht'⟩
    exact ⟨11, Or.inr rfl, by omega⟩
  apply obstruction hb ok hp op oq or' qr pl pu hc
  · simpa only [coeff, Bool.false_eq_true, if_false, mul_assoc] using hn
  · change 2*B*(p+1)*(q+1)*(r+1) = 4*(A*p*(q*r)+c)
    linarith only [h]

private lemma double {A B p q r t : ℕ} (cert : Certified A B)
    (hp : p.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (qr : q < r) (prod : 4*117^2 ≤ q*r) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (hn : A*p^2*q*r < 10^21)
    (h : B*sigma 1 (p^2)*(q+1)*(r+1) = 2*(A*p^2*q*r)+t) : False := by
  obtain ⟨ha,hb,_,_,_,ok⟩ := cert
  rw [mul_assoc] at hn
  have pu : p < 7601 := by
    by_contra! ph
    exact (by decide : ¬323460225*7601^2*(4*117^2) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul ha (Nat.pow_le_pow_left ph 2)) prod) hn)
  have ok' : Checked A B true := ok.resolve_left (not_le_of_gt (lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.mul_le_mul_left A (Nat.pow_le_pow_left pl 2)) prod) hn))
  have even : 2 ∣ B*sigma 1 (p^2)*(q+1)*(r+1) :=
    dvd_mul_of_dvd_right (by rw [Nat.odd_iff] at or'; omega) _
  obtain ⟨c,hc,rfl⟩ : ∃ c : ℕ, (c = 1 ∨ c = 11) ∧ t = 2*c := by
    by_cases ht' : t = 2
    · exact ⟨1, Or.inl rfl, ht'⟩
    exact ⟨11, Or.inr rfl, by omega⟩
  have hs : sigma 1 (p^2) = 1+p+p*p := by
    rw [sigma_one_apply_prime_pow hp]
    simp [sum_range_succ, pow_two]
  rw [hs] at h
  apply obstruction hb ok' hp op oq or' qr pl pu hc
  · exact hn
  · change 2*B*(1+p+p*p)*(q+1)*(r+1) = 4*(A*p^2*(q*r)+c)
    linarith only [h]

private lemma small_tail {A B p q r i j k t : ℕ} (cert : Certified A B)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (pl : 127 ≤ p) (pq : p < q) (qr : q < r)
    (hn : A * p^i * q^j * r^k < 10^21) (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (h : B * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (A * p^i * q^j * r^k) + t) : False := by
  obtain ⟨L,hl,hs,hw⟩ := cert.2.2.2.1
  have inv := inverse_bound (t := t) cert.2.1 hs hp hq hr hi hj hk (by omega) h
  have su : i+j+k ≤ 4 := by
    by_contra! large
    have hm : p^3*q*r ≤ p^i*q^j*r^k := by
      have ps : p^2 ≤ p^(i-1)*q^(j-1)*r^(k-1) := by
        have he := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ i-1+(j-1)+(k-1))
        rw [pow_add, pow_add] at he
        exact he.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pq.le _))
          (Nat.pow_le_pow_left (pq.trans qr).le _))
      have hi' : p^(i-1)*p = p^i := by rw [← pow_succ,Nat.sub_add_cancel hi]
      have hj' : q^(j-1)*q = q^j := by rw [← pow_succ,Nat.sub_add_cancel hj]
      have hk' : r^(k-1)*r = r^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
      rw [← hi',← hj',← hk']
      linarith only [Nat.mul_le_mul_right (p*q*r) ps]
    have hl' := weighted hl hp.pos hq.pos hr.pos inv
    linarith only [hw, Nat.mul_le_mul_left A hl', Nat.mul_le_mul_left A hm, hn]
  have low : 4*117^2 ≤ 4*L^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
  have prod₁ := low.trans (pair_lower hp.pos hq.pos hr.pos inv)
  have prod₂ := low.trans (pair_lower hq.pos hp.pos hr.pos
    (L := L) (by linarith only [inv]))
  have prod₃ := low.trans (pair_lower hr.pos hp.pos hq.pos
    (L := L) (by linarith only [inv]))
  have opts : i=1 ∧ j=1 ∧ k=1 ∨ i=2 ∧ j=1 ∧ k=1 ∨ i=1 ∧ j=2 ∧ k=1 ∨
      i=1 ∧ j=1 ∧ k=2 := by omega
  rcases opts with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp only [pow_one, sigma_prime hp, sigma_prime hq, sigma_prime hr] at hn h
  · exact single cert hp op oq or' pl pq qr ht hn h
  · exact double cert hp op oq or' pl qr prod₁ ht hn h
  · rw [mul_right_comm _ p] at hn
    rw [mul_right_comm _ p, mul_right_comm _ (p+1)] at h
    exact double cert hq oq op or' (pl.trans pq.le) (pq.trans qr) prod₂ ht hn h
  · rw [mul_right_comm _ q, mul_right_comm _ p] at hn
    rw [mul_right_comm _ q, mul_right_comm _ p, mul_right_comm _ (q+1), mul_right_comm _ (p+1)] at h
    exact double cert hr or' op oq (by omega) pq prod₃ ht hn h

private def x109_2_4_single1 : List (List ℕ) :=
  [[311164262258905], [], [], [], [], [131440714449441], [1544474575610815], [65173438455653], [], [],
    [], [889454198319527], [], [1194665088300955], [], [], [1017331546471029], [3376793194788665], [],
    [], [], [], [], [], [], [], [], [673297480637065], [3507020851135023], [], [1212455381155125], [],
    [], [], [2313710477728927], [], [576349171353077], [323367470603407], [], [], [], [],
    [4982062126008809], [], [], [], [], [5512516521473203], [], [], [], [1493665370472099], [],
    [5040022452819355], [], [], [], [60941064983879], [], [1524546437498377], [], [],
    [955944731764209], [], []]

private def x109_2_4_single11 : List (List ℕ) :=
  [[1467993128324691], [], [], [], [], [1445847858943851], [98407716760137], [716907823012183], [], [],
    [], [1445493751345249], [], [1290257572388217], [], [], [1477666158456351], [2935484403518195], [],
    [], [], [], [], [], [], [], [], [3252293054395779], [366729215444577], [], [325280125848399], [],
    [279753728651695], [], [1473802772662537], [], [1269542703901631], [3557042176637477], [], [], [],
    [], [4221877436057443], [195450964059405], [], [], [], [5933440518499517], [], [], [],
    [3540765868117817], [], [2415923835319369], [], [], [], [670351714822669], [], [2597611077688483],
    [], [], [3062664602661355], [], []]

private lemma x109_2_4_single : Checked 3843030933225 7635991236419 false := by
  rintro c (rfl | rfl)
  · exact ⟨x109_2_4_single1, by decide +kernel⟩
  · exact ⟨x109_2_4_single11, by decide +kernel⟩

private lemma x109_2_4 : Certified 3843030933225 7635991236419 :=
  ⟨by decide, by decide, by decide, ⟨117, by decide, by decide, by decide⟩,
    x109_2_4_single, .inl (by decide)⟩

private def x113_2_2_single1 : List (List ℕ) :=
  [[46213522057], [], [], [], [], [79841986209], [180218549183], [140389138013], [], [], [],
    [3264163711, 4422920], [], [68592244391], [], [], [26689951781], [44352834089], [], [], [], [], [],
    [], [], [], [], [193129433401], [220026819151], [], [160052346637], [], [], [], [284421105719], [],
    [450816379669], [58650028531], [], [], [], [], [233645772697], [], [], [], [], [129913720099], [],
    [], [], [433111940887], [], [40301270811], [], [], [], [260080647195], [], [186441701561], [], [],
    [524536325137], [], []]

private def x113_2_2_single11 : List (List ℕ) :=
  [[154804593123], [], [], [], [], [38594493227], [18576773065], [185345193487], [], [], [],
    [35905800821], [], [218674336709], [], [], [810720783, 1732648], [178530044163], [], [], [], [],
    [], [], [], [], [], [246220473171], [116733911549], [], [191723649583], [], [19846666415], [],
    [93124191777], [], [373954487479], [178361553949], [], [], [], [], [29004925107], [26568628897],
    [], [], [], [329749581225], [], [], [], [101867878173], [], [443313978921], [], [], [],
    [330836799257], [], [128462404243], [], [], [378351296571], [], []]

private lemma x113_2_2_single : Checked 347636025 690515917 false := by
  rintro c (rfl | rfl)
  · exact ⟨x113_2_2_single1, by decide +kernel⟩
  · exact ⟨x113_2_2_single11, by decide +kernel⟩

private def x113_2_2_double1 : List (List ℕ) :=
  [[], [18645423923097], [17638030202105], [], [17665870697775], [], [], [], [107883043901],
    [39583195095989], [33271944061529], [], [38205514715003], [], [15919169458825], [], [], [],
    [52704345373629], [], [48490658716653], [71104609790581], [], [46622672432647], [17659992570289],
    [20544679154263], [83451448175289], [], [], [27845558928827], [], [102374814612591], [],
    [44718546025501], [], [122834525551793], [], [], [25582702048097], [], [30372748801729],
    [36048733506113], [], [], [], [85227500140355], [187701309203665], [], [46820913111839], [],
    [122833599546129], [], [38810804811203], [], [], [157596421064781], [265073023622109], [],
    [197303363400209], [], [227770925461323], [159415317925925], [], [252310705422793], [],
    [64362639708769], [238100741349519], [16073751814377], [], [], [], [87264025914035],
    [298460975346819], [386926890964683], [], [], [424257986579787], [338188074418431],
    [379916645010341], [], [], [], [95510336904503], [], [], [531515209234021], [], [73972944287779],
    [363072442123915], [389650993788913], [], [], [442143434403733], [225775587068981], [],
    [455970371365337], [], [283512576517715], [], [], [], [583494810974071], [], [], [637436850574915],
    [], [287222002856283], [], [142500157496007], [531690564510187], [], [667422988963597], [],
    [307435146719613], [], [716602099438473], [], [302693983046621], [], [364034552099273], [],
    [269338197958119], [], [798109336902765], [], [764453383094775], [], [836775284807671], [],
    [634948183117771], [751538875561431], [956565000706353], [], [1096738086491319], [522721967723835],
    [1151499423196645], [], [], [], [1341995400005595], [714578083631389], [], [1107351039206957], [],
    [], [1229405986106245], [], [341064878631909], [], [], [], [694253788765001], [],
    [793966976087249], [710745597114523], [1099715428845227], [], [], [], [527163585505961], [],
    [728440365800941], [], [1126849681515879], [1118500210292295], [1229828192465591], [], [],
    [627598499580965], [188477194268607], [1338281541022921], [], [], [], [1586065807426005],
    [815123171301157], [], [2026901832457319], [1758447350843907], [], [], [1018700483425453], [],
    [2178415683427465], [2261656742976671], [], [], [507967273660131], [1637763133636587],
    [2507423823292573], [], [], [121621975138901], [], [1094315132230883], [], [1649720937467945],
    [592457203596179], [], [266741733314475], [], [], [], [1275084933929063], [], [2232000102847401],
    [], [1404577172073669], [1219954840867073], [998584494795723], [2053004351069551], [], [], [],
    [962615261238151], [420095485110181], [], [140520688513175], [], [2603118597133253], [],
    [2067541965654031], [2449666391578383], [], [2456398081688899], [1444929941978277], [], [],
    [675828221851065], [], [], [3116504440407193], [], [], [2743086532093493], [], [3586054637983429],
    [1162165561150415], [], [1695486108043467], [], [], [], [], [], [], [1572432740418203], [], [],
    [3263783685046611], [3978494099844619], [], [2986295789285091], [], [], [1597604606589963], [],
    [4818524351119937], [], [296936575538823], [2477029348953059], [4397161815676369],
    [2585043927321631], [2079827750786943], [], [4092922316567887], [], [1546752977406017],
    [252706060467657], [], [], [4469530310160789], [], [40247886975215], [], [], [4382821497995197],
    [], [3301377301306587], [], [2806904269518621], [5253460448358001], [4544155491184735], [],
    [3605966408889911], [], [2499640671850661], [799188179981987], [], [6186368874560801], [], [],
    [4775683893447687], [], [5589850750216983], [], [], [], [5619473373200483], [5005221217730933], [],
    [4736907878538365], [], [3406751491354615], [], [4355695524340527], [], [2653614967911501], [], [],
    [], [4394047955120771], [4508950278855025], [], [1476872447493743], [2143749471452235], [], [],
    [4561380702776257], [3410524797633771], [], [], [469228893342569], [], [], [5025868419109275],
    [1313866235600309], [4599677880710589], [6741288378371791], [4234726387815563], [],
    [6751667849849537], [4945152817832491], [5844427860146287], [], [], [388908441498279], [], [],
    [1857396714119595], [], [4093492933003529], [8934737529373939], [], [], [8531701446594303],
    [7160026879756243], [], [3669439522013355], [], [7967947318968887], [530881137485765], [],
    [2595782294952733], [], [269837825925001], [], [], [], [269687675266229], [], [2626866766743813],
    [8853645581396957], [], [9993216022546511], [], [], [5622619231976757], [], [1683785179877953], [],
    [2240675327671395], [], [1416875587744581], [3685250207820949], [], [], [10832056770571011], [],
    [8549422032456717], [], [455326949129121], [9744199361567345], [], [], [7013402591924427],
    [3968344861849031], [], [5300734998274803], [10209934512762711], [3232449997961539], [],
    [8399408976914861], [6073489648602659], [], [4562343845399471], [6167071575201235],
    [2081476754666221], [], [4569975801899065], [], [8963740995529869], [], [2460835546480741], [],
    [10303140521949077], [], [], [], [], [2142597741853721], [1944420238424173], [],
    [9247958460451331], [], [918060755287441], [], [3960944024773349], [], [], [], [8239285742401689],
    [8440944671163163], [10843524847534167], [], [2550754882091251], [], [13210363451927899], [],
    [257546730236459], [], [], [3567855401610933], [], [], [], [], [4289137932259599],
    [14314988717456047], [], [], [8144176553923203], [11297220940717715], [], [9978002777953495], [],
    [14080728302644951], [], [14552435939627375], [13219354298087887], [], [8500052455623273], [],
    [3709819357606535], [], [2787124728441871], [], [3519937971032055], [], [], [], [8298250440314145],
    [], [3700259701665687], [13640497522518949], [], [], [6901899199597223], [], [],
    [11171623028873165], [], [12376236505141837], [], [], [4354700970085535], [16629673591607725], [],
    [], [], [4857355823501117], [12330470827569781], [], [15326070067364013], [], [],
    [17988539334125723], [], [8222493701600331], [], [], [], [], [8053532003980189],
    [11821460118513517], [], [16514832525739677], [], [1020256978897777], [1008821636195673],
    [2097029329724339], [], [7341548402437037], [], [5964269426081529], [], [443222046365913], [],
    [4623962599523489], [], [], [1925088849620803], [5183649842248617], [], [810382659441983],
    [3505316637079053], [], [], [7134265533709317], [], [12897294565183661], [17125999826831705], [],
    [6750923547662467], [16094374517952093], [13419662661959641], [], [], [5565484764521085], [], [],
    [21165928525893189], [313457510756641], [], [18162676554948847], [], [], [], [7184501641988165],
    [], [21770050971344205], [3555368615162783], [], [21475380408670569], [], [], [],
    [12909743013354717], [19397559489705101], [], [2506639680501267], [], [24803092928007957], [],
    [8146066228428189], [20527041937798191], [], [23814501467765711], [], [11919316598294899],
    [18759727948274011], [], [], [6961848458682165], [17542422738706297], [], [17880415198432905], [],
    [], [6894417184510729], [7295939642528879], [23482813154028427], [5899498068612599],
    [6199780155697931], [], [], [], [5034650797109755], [], [10046948792413763], [6947853671845189],
    [15465833147376923], [], [], [24607238909809013], [], [], [988285780309127], [],
    [10264632916864063], [22817448004899721], [], [], [], [18602707421793977], [], [], [], [],
    [22417667593202985], [], [10249494454123973], [23088681302742513], [], [], [], [16323596072099265],
    [11045219568211449], [12061659422456731], [27135454578314645], [17705523969325617], [], [],
    [30872544270128935], [17636640108913125], [11179848028138501], [], [], [17349893901964823], [],
    [17769238310050863], [20537591216812185], [], [], [9306827584491321], [], [], [],
    [19741746664531839], [10919620187906933], [15748558345892629], [], [], [], [18123107882511323],
    [7636468920921307], [], [13467637518351995], [13619486001877409], [], [], [13074927715375419], [],
    [5122236469703575], [], [], [], [6352184927826149], [4774065697796589], [], [23221876936014735],
    [], [31178918901540231], [], [21079980848715647], [], [34474453838747495], [], [28522366343475273],
    [17207405159593375], [21482985867197755], [], [], [], [], [35016292361690429], [9834801023236283],
    [], [15208677097196925], [], [19229419518878217], [9983006130346479], [], [], [],
    [3155583332700945], [], [22419155620100781], [9560117284312061], [33499244105316681],
    [9407721308846143], [], [], [99251289283719], [6378267076718521], [28116692189999481], [], [],
    [20962874083614571], [], [26228400271041855], [37808486590769593], [5979145378913047],
    [12696165001169529], [28873050412745629], [], [], [24081640922328027], [], [39040398284093001], [],
    [], [19008701552963149], [], [], [36828835233415195], [33252780428675183], [], [38243536043178535],
    [22246665005690485], [], [6854622370495773], [38399470384519375], [], [], [24123615595337233], [],
    [33446983202010551], [], [], [30448341225490499], [], [11486352353823591], [4309685303563849], [],
    [38719463167097431], [], [], [1550711091193809], [], [4122103045498525], [], [20687789860947583],
    [], [], [1895059200778351], [], [494561009646287], [38848560221776829], [], [11634640114307941],
    [], [], [], [], [42245407612460139], [], [40612799787970479], [24924642493815167],
    [31902549105688413], [], [], [], [35083302868502097], [32846537822441145], [], [],
    [43926956355639951], [15552031138719477], [], [16329421601598577], [], [], [2965397217792805],
    [10511832912793365], [], [], [18815492685318573], [29140416603576703], [], [35971373630206689],
    [36739285663308121], [45246440420627837], [], [26673064548912473], [44126788311574583], [], [],
    [45302946652520553], [18563226660130389], [36884841415339811], [], [], [], [16169811083058363], [],
    [19017143097928715], [50709264989831335], [], [37682557969847157], [], [14615822485308175], [],
    [24987739627493289], [], [36886339917389595], [52033978865601095], [], [5092347489337559], [], [],
    [53153896373121207], [], [], [], [2380337026075137], [12882709539093099], [3872637737765697], [],
    [], [], [10821216113794635], [30479417450327093], [], [32476168551146451], [42333794879356965], [],
    [44539478580307675], [30277947929233091], [], [], [16706694978711477], [34561226025738837], [], [],
    [], [], [24625430007062275], [], [], [], [21688797482953845], [], [], [26477704820724401], [],
    [3119196122355039], [52059957865229149], [], [1075091445366097], [16898186250296335], [], [],
    [51687965841918507], [], [50240499591938529], [22442340889404679], [28503564863908055], [], [],
    [49196365488957249], [6957503462944635], [], [], [], [], [21545595414531543], [4085273018466527],
    [], [], [], [35621718011977501], [], [44747317880257929], [], [], [23664489947919635], [],
    [39742829262421913], [8641749708364419], [], [10271448901839607], [44860213568596375], [],
    [21404143399715989], [], [717025559535687], [], [22409557790917163], [], [35895910810628599], [],
    [32892616954609361], [34246136035534225], [42517065713773615], [], [], [34617373502550401], [],
    [12271608499412877], [43968588159152851], [], [], [21651188037307975], [4056174723864819],
    [23744588254784829], [], [40672076213947125], [], [], [15826712028075511], [6297564417984475],
    [1250353789587145], [], [], [20309392237073915], [8774248620112769], [26636481333162945], [],
    [39977215348875957], [], [54676527095873063], [], [], [20919367642979287], [], [45222652288276427],
    [22293347799422397], [37432739703126109], [40989506004494337], [], [32289318783353707], [],
    [44942447876798447], [], [], [9798645563591387], [13111628257888263], [], [45911612238554191], [],
    [], [40919990470740443], [], [], [29869644798626569], [502898524873209], [26780056858178251], [],
    [], [71533773020430913], [], [32041968510658497], [], [58587486231837807], [], [64891357912430269],
    [], [], [25234201121584503], [], [], [], [], [8833291100654765], [32309945720679051],
    [43721972937848351], [], [], [14592001730866587], [52393472828621363], [], [43874184161840353], [],
    [27637855306376969], [], [8894753707111817], [42860398169974719], [], [20880213681370651],
    [21271640046599099], [], [66942203737522179], [], [62162965778849731], [], [56704983115470751],
    [7282694632564441], [34680410215928949], [], []]

private def x113_2_2_double11 : List (List ℕ) :=
  [[], [14042195111171], [11240150025089], [], [9119922545121], [], [], [], [1186713482911],
    [19683133066859], [10005570890307], [], [15088018278777], [], [13501137800561], [], [], [],
    [7923282051215], [], [6311255086909], [69194404425725], [], [76077363779107], [11115762639103],
    [34213104036649], [15214421710893], [], [], [87426936973773], [], [55426933252143], [],
    [89887020434945], [], [98220696259381], [], [], [114640461350729], [], [161522355746877],
    [39564198051255], [], [], [], [125052521856377], [179054916128549], [], [69777094757625], [],
    [135992779111649], [], [169780392655271], [], [], [103724864562819], [125414628927859], [],
    [111382875696545], [], [90806783726249], [165927395659605], [], [106457733771667], [],
    [7769990130775], [109584111105451], [176811269958147], [], [], [], [101435562594309],
    [213408459396355], [224992878834027], [], [], [376782609826215], [314857244477107],
    [208329317742279], [], [], [], [524016600422495], [], [], [163403667342411], [], [234695123538231],
    [455071274621813], [81489363295485], [], [], [426254825239197], [547989102802945], [],
    [258404724770393], [], [258902578267049], [], [], [], [311045075815885], [], [], [605110292360689],
    [], [680615563286007], [], [689155818809239], [418729820409893], [], [817601872478373], [],
    [544772967252729], [], [96244082929811], [], [283186689223717], [], [915151344649237], [],
    [816477938765585], [], [76967575746911], [], [377139461878471], [], [852327950314683], [],
    [863538107346571], [827941653997713], [477550645410347], [], [333196766317131], [471599306522833],
    [643980408644957], [], [], [], [576225176625325], [683267676671509], [], [425595798051231], [], [],
    [1354354690439623], [], [639467278930955], [], [], [], [1055495519742683], [], [416324180580549],
    [1091399897557185], [196605408725039], [], [], [], [305249530402165], [], [534650552865063], [],
    [828296167977897], [618672065587617], [1724903344810729], [], [], [762244031107501],
    [5909389952875], [107436536509833], [], [], [], [2111211937630297], [2204794023380213], [],
    [1820249157781771], [971761459879985], [], [], [1848369450847575], [], [353046127326735],
    [833341307017841], [], [], [467649543972197], [2519744979635229], [1528455076853283], [], [],
    [1337841726527911], [], [780637306714361], [], [1119445835634703], [793588627211421], [],
    [24528003900823], [], [], [], [1901342058691445], [], [106003093537907], [], [48094442281049],
    [998497410414467], [1518976736732187], [144911291956647], [], [], [], [589974483626435],
    [1262324293618797], [], [1545727573644925], [], [931104281301927], [], [1490514076562129],
    [1965675462268447], [], [1852895304916935], [1405653143319631], [], [], [27893586540839], [], [],
    [3561246978466819], [], [], [2317781574771557], [], [3123365996261873], [505496637460939], [],
    [2050217488869409], [], [], [], [], [], [], [4058919549716419], [], [], [4178309774262067],
    [2434155785005391], [], [4566354234395973], [], [], [3062404816493067], [], [4322299041590927], [],
    [3266302330927053], [2280318112037139], [3144112551028217], [3152360287288831], [2269282075132525],
    [], [3032690140322485], [], [878156270540281], [2779766665144227], [], [], [5082219932705975], [],
    [442726756727365], [], [], [2794346247240463], [], [1848233375583213], [], [1473551348592221],
    [4555531376159525], [2117567136173989], [], [3557252265871393], [], [3146240981875535],
    [2633832077045735], [], [5423426511168671], [], [], [1864972792275101], [], [3846759035761935], [],
    [], [], [1245585492136471], [925592624438487], [], [3707934577198949], [], [2718577090653955], [],
    [5308727407792569], [], [636638700327703], [], [], [], [4595810288377453], [5401642065989111], [],
    [1205544309973209], [905001155602563], [], [], [4356255405797615], [6813739197059329], [], [],
    [5161517826768259], [], [], [7814265280273653], [6501098323133165], [2409496697952147],
    [1513606030068359], [6025552939374183], [], [178326541139869], [4760267331109373],
    [5810312436126999], [], [], [4277992856481069], [], [], [2730698173383221], [], [356233864755009],
    [8515720318711989], [], [], [1957329725160193], [4561620428510017], [], [2747339364800929], [],
    [2230094737074679], [5839692512343415], [], [9047063667517987], [], [2968216085175011], [], [], [],
    [2966564427928519], [], [8856919960471019], [6814149410906221], [], [8388698008158401], [], [],
    [115271633282643], [], [8142046156948101], [], [3706116482698661], [], [4931651714574553],
    [8299037682267317], [], [], [10763680585670101], [], [6214646933331455], [], [5008596440420331],
    [6689283937983337], [], [], [9298580197462965], [9299230120500799], [], [335772833173643],
    [7526504028133443], [484855221906047], [], [9542914548134105], [7143246595617879], [],
    [1867306647978029], [7194380078269975], [10718400880312977], [], [569154654770379], [],
    [10927821292369105], [], [1819639600891747], [], [11130202137311991], [], [], [], [],
    [10437761770578449], [8206658575785729], [], [7653081138769163], [], [10098668308161851], [],
    [2002470944497225], [], [], [], [6231711184132887], [7814077102862141], [5471906206363085], [],
    [13725868324746219], [], [13908436420288871], [], [2833014032601049], [], [], [9176648121240995],
    [], [], [], [], [1417321993902783], [4369611401344377], [], [], [12208406387813543],
    [15162823597522907], [], [15568789694537393], [], [12091530725460695], [], [15759641245404283],
    [587062208925359], [], [11335735884908333], [], [7713013018778241], [], [14053457037947043], [],
    [5048178905950841], [], [], [], [5358084665238905], [], [6216771057677393], [11632264273357447],
    [], [], [6008601787729301], [], [], [16599696383983243], [], [11303403914316573], [], [],
    [11756497557946809], [1600340852114955], [], [], [], [16441520378412699], [5321856295414497], [],
    [493013028854601], [], [], [8657338636253933], [], [14022891220663825], [], [], [], [],
    [10428620689616391], [12421393879985459], [], [4115510744512221], [], [11222826767875547],
    [11097037998152403], [2898922924592987], [], [19871248566869461], [], [4148065426167213], [],
    [4875442510025043], [], [9250218603932655], [], [], [46420917945111], [14631290230226711], [],
    [8914209253861813], [17234010508998769], [], [], [13916070435343473], [], [9986304430154827],
    [11481311142320739], [], [7721809105723523], [21316725121189669], [13741430382159527], [], [],
    [15926766691153667], [], [], [3665036010914059], [3448032618323051], [], [14837537896164661], [],
    [], [], [8446678314253801], [], [3509905953892435], [15444437635525139], [], [21391366091461917],
    [], [], [], [19532208626110277], [16854456721707807], [], [2868212366561323], [],
    [24381934538663707], [], [14648755056409053], [288677850723555], [], [9980411275146401], [],
    [4414046505713479], [3071209586347129], [], [], [24758790047300291], [11088418703361201], [],
    [13798585782829417], [], [], [23007207933757015], [354608246675623], [17953315236279155],
    [11189766271820001], [14200167818733357], [], [], [], [648511146478501], [], [755854770475241],
    [21398257197365635], [3705605428797781], [], [], [19713155062680385], [], [], [10871143583400397],
    [], [28134722339519087], [22516706162822227], [], [], [], [1536191662627373], [], [], [], [],
    [8986081909549331], [], [23410628473358017], [15135971020817771], [], [], [], [28739811550142405],
    [531616078124683], [11091255307634913], [23517976337149117], [10040328675878535], [], [],
    [30163676608056465], [6927753589914363], [29204304334687397], [], [], [928034177945425], [],
    [5064482690835921], [3227082199813597], [], [], [6220871088669417], [], [], [],
    [20515363777941177], [21551551072727749], [8151044539044049], [], [], [], [32239108252893783],
    [16828617677920453], [], [13471826121370193], [14814656026907651], [], [], [7510523850735457], [],
    [22183807887370023], [], [], [], [725734370879955], [17857603127635585], [], [11677146511818091],
    [], [27306974980836675], [], [20435642604078505], [], [25135784566457225], [], [28461941864761907],
    [10557590428012435], [20831267813064701], [], [], [], [], [19250566830971339], [34826369319010029],
    [], [19555905130592407], [], [25991150955978977], [35428176614569721], [], [], [],
    [34711416659710395], [], [19308833910645963], [28698023735803827], [22835675996065173],
    [26497599569439745], [], [], [1091764182120909], [31316499392388489], [36756955513509433], [], [],
    [34165917319445371], [], [11657129372586991], [15939034369206903], [25685933364195579],
    [19135817325678633], [35759529920224281], [], [], [21704086508574069], [], [22323502120224871], [],
    [], [4634485756150729], [], [], [33017747070768767], [34299722453628309], [], [5419569251767065],
    [35718294328312825], [], [33510619251833965], [1664469429495585], [], [], [11823100307156591], [],
    [26191171561083885], [], [], [34630080961378775], [], [39994306094125337], [3950312563927845], [],
    [30613551543421475], [], [], [17057822003131899], [], [1140023612872737], [], [5611562177345143],
    [], [], [20845651208561861], [], [5440171106109157], [21023185410700777], [], [36930101327036587],
    [], [], [], [], [2759899492830709], [], [28403292732771351], [41280370511304147],
    [24207007694042389], [], [], [], [8657180733857771], [30531926059777057], [], [],
    [8712885416403241], [28435685974365633], [], [36402953751691805], [], [], [32619369395720855],
    [19368616621330931], [], [], [12878785887418951], [28227145418982089], [], [2772349963131803],
    [8843897090220835], [2608763917926827], [], [43864149566407593], [33529563879649687], [], [],
    [43765352753662041], [1764603839159311], [68511671136369], [], [], [], [24233608934427471], [],
    [3534687802025057], [41642882737890465], [], [51066062577417193], [], [4402880046273239], [],
    [12717100044335069], [], [37311546565477231], [41933153728323665], [], [2869003948743707], [], [],
    [50135998067897857], [], [], [], [26183707286826507], [33350089197147845], [42599015115422667], [],
    [], [], [9841661652535109], [6446865721972219], [], [27157161973967829], [24726983771886311], [],
    [48151538558491609], [1091311804252717], [], [], [16529461931125821], [45053066536323243], [], [],
    [], [], [45353303930949129], [], [], [], [8794889913742159], [], [], [1885751102636901], [],
    [34311157345905429], [47926046445460097], [], [11826005899027067], [9349970828499671], [], [],
    [35075887169736159], [], [18176145319113477], [8888923916037381], [15524068436443335], [], [],
    [2771268696663381], [16383904832423551], [], [], [], [], [53590593766792347], [44938003203131797],
    [], [], [], [21036731269253867], [], [58064523304304905], [], [], [10885754148664169], [],
    [61028538066828415], [31921394985921187], [], [49735982236055139], [49141117051859727], [],
    [44347480778455433], [], [7887281154892557], [], [53375745646565779], [], [7917052878034697], [],
    [37101556647587781], [51421792403931865], [11491177442381787], [], [], [53226536291189721], [],
    [3733480602343523], [23464684603860723], [], [], [40252231272298559], [44617921962513009],
    [61212543884304105], [], [46054151817248811], [], [], [39852530422600537], [2036973576399387],
    [13753891685458595], [], [], [20304617574984559], [28584907209788837], [20808863745549379], [],
    [30063571221204555], [], [53328017685261597], [], [], [22463910674378015], [], [9643885258515203],
    [35814100932915885], [61559720791390489], [29935647304145679], [], [2025370568891767], [],
    [68442365642554993], [], [], [36440779833067319], [1300940678237969], [], [2276724859565847], [],
    [], [17036562319921189], [], [], [38404360633430907], [5531883773605299], [1529133893000433], [],
    [], [49406621839764663], [], [56991091468575379], [], [50608793838793781], [], [42435149592880553],
    [], [], [52322312107656027], [], [], [], [], [20854632395315633], [48683044642787953],
    [20110931959237633], [], [], [5911462994564333], [34358003005474427], [], [16579919951582879], [],
    [69878451883052545], [], [19671672683640785], [1692279103087425], [], [72592125501047197],
    [76647754846441413], [], [26079724840121223], [], [50422555405489105], [], [68677312075915395],
    [687227988645369], [63291954992549743], [], []]

private lemma x113_2_2_double : Checked 347636025 690515917 true := by
  rintro c (rfl | rfl)
  · exact ⟨x113_2_2_double1, by decide +kernel⟩
  · exact ⟨x113_2_2_double11, by decide +kernel⟩

private lemma x113_2_2 : Certified 347636025 690515917 :=
  ⟨by decide, by decide, by decide, ⟨130, by decide, by decide, by decide⟩,
    x113_2_2_single, .inr x113_2_2_double⟩

private def x113_2_4_single1 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def x113_2_4_single11 : List (List ℕ) :=
  [[110425353956419], [], [], [], [], [149355369348923], [248616664583809], [233918111426887], [], [],
    [], [19112743684253], [], [149746360346621], [], [], [296251290920135], [303055243463779], [], [],
    [], [], [], [], [], [], [], [389932250714707], [125992608028437], [], [239460360909375], [], [],
    [], [151369650383057], [], [145007576941639], [204572023186893], [], [], [], [], [570433602856499],
    [], [], [], [], [93820986844173], [], [], [], [465546499355733], [], [33698677263505], [], [], [],
    [364165815380485], [], [319032544107443], [], [], [290011151763147], [], []]

private lemma x113_2_4_single : Checked 4438964403225 8817203854459 false := by
  rintro c (rfl | rfl)
  · exact ⟨x113_2_4_single1, by decide +kernel⟩
  · exact ⟨x113_2_4_single11, by decide +kernel⟩

private lemma x113_2_4 : Certified 4438964403225 8817203854459 :=
  ⟨by decide, by decide, by decide, ⟨117, by decide, by decide, by decide⟩,
    x113_2_4_single, .inl (by decide)⟩

private def x131_2_2_single1 : List (List ℕ) :=
  [[139040443233], [], [], [], [], [214074200009], [222447113191], [147272772629], [], [], [],
    [103601456071], [], [351117486627], [], [], [302380587389], [20661704897], [], [], [], [], [], [],
    [], [], [], [120539847985], [383493858879], [], [503607795525], [], [], [], [523638145671], [],
    [13158449517], [103555619943], [], [], [], [], [588629136209], [], [], [], [], [461470913327], [],
    [], [], [67781681883], [], [358157472583], [], [], [], [753766424855], [], [849987879761], [], [],
    [893883084281], [], []]

private def x131_2_2_single11 : List (List ℕ) :=
  [[105745664811], [], [], [], [], [100625783075], [103746627405], [99904987439], [], [], [],
    [127454859137], [], [265968825737], [], [], [182184037535], [227278753867], [], [], [], [], [], [],
    [], [], [], [317484720219], [95636816533], [], [274964711015], [], [24591286927], [],
    [521251412817], [], [144742944687], [512535864641], [], [], [], [], [335217651931], [8630312745],
    [], [], [], [649365313165], [], [], [], [745598500713], [], [721578774109], [], [], [],
    [650170065697], [], [748350612411], [], [], [786291858771], [], []]

private lemma x131_2_2_single : Checked 467208225 926887507 false := by
  rintro c (rfl | rfl)
  · exact ⟨x131_2_2_single1, by decide +kernel⟩
  · exact ⟨x131_2_2_single11, by decide +kernel⟩

private def x131_2_2_double1 : List (List ℕ) :=
  [[], [26074921134981], [20388123735255], [], [7932762658161], [], [], [], [2193440084863],
    [40119354969223], [1488166072431], [], [55494020764803], [], [59241202786247], [], [], [],
    [281543901551], [], [71013871554617], [98982333472525], [], [36177442092035], [12096717805639],
    [78672220988399], [97067276555441], [], [], [17307216663967], [], [20584545922541], [],
    [90066587150193], [], [4565625317587], [], [], [217026896992461], [], [165598807608027],
    [110234686812493], [], [], [], [83659539746487], [275585460372603], [], [118554292180819], [],
    [314656486003859], [], [251748684306367], [], [], [362752787106519], [295888207989247], [],
    [200212034446479], [], [40876531075371], [255263361513317], [], [273207268112687], [],
    [58296778728523], [413751251553771], [352305696903723], [], [], [], [434236902353229],
    [441190176753427], [422671767362129], [], [], [183281580818363], [626272681772981],
    [90939591097463], [], [], [], [171978957710979], [], [], [566166923203983], [], [704245833198491],
    [287323861735741], [500865105534037], [], [], [4742742344877], [48866333805747], [],
    [687116001917141], [], [768887711851425], [], [], [], [166713354634763], [], [], [426873245026387],
    [], [380005224023337], [], [871097748634539], [267777486288441], [], [826665826765819], [],
    [984064642175117], [], [397755961311673], [], [133989700266075], [], [409375671370909], [],
    [472282653032553], [], [1427969050812953], [], [812532094216639], [], [1469134833400211], [],
    [11417834506893], [346122111669283], [577789715516985], [], [1159785414210953], [1439676559377031],
    [330998561947231], [], [], [], [119532607081879], [1155017324444889], [], [1235540267007485], [],
    [], [1118524607984391], [], [430880215442855], [], [], [], [1180447941824675], [],
    [1863264521418361], [1083945973895851], [571486978555321], [], [], [], [864903380152269], [],
    [2042158085422419], [], [726213735376351], [1747788230990721], [1466916649226521], [], [],
    [303455705682723], [2152860468703663], [428616633144703], [], [], [], [1509124528476501],
    [2913079502616685], [], [956806845314213], [687487436774893], [], [], [977983771903753], [],
    [2352893115821953], [1897646491877321], [], [], [2015967672927673], [2466456778359341],
    [2785307701457147], [], [], [3521845514798217], [], [3137538091743509], [], [303552020891495],
    [411629948574673], [], [16660812983785], [], [], [], [3762086830445961], [], [1345164909584401],
    [], [2131971804007267], [2710834650784231], [4217194311384599], [1865269780122269], [], [], [],
    [1212031976848657], [1705318387793557], [], [3586142956980923], [], [4135388290309639], [],
    [1999958710552843], [4571519245286717], [], [1884635537215357], [4235030619918075], [], [],
    [3033561577097029], [], [], [494799749869697], [], [], [1860144038942647], [], [295606899334711],
    [1375553010611737], [], [4502433103625467], [], [], [], [], [], [], [3683559853931025], [], [],
    [2601105865972689], [4525377186981325], [], [1124643798195805], [], [], [5373206361076909], [],
    [3842155326749697], [], [6046878268555095], [3060754790675347], [5455315140304403],
    [335628851790545], [5799265925686743], [], [2811033242245973], [], [3641946193667781],
    [3064042735407029], [], [], [3233500857109311], [], [5340840644407701], [], [], [5069398739024819],
    [], [3056410790745807], [], [794821773427939], [3502048170223669], [5976966950550405], [],
    [634824097257951], [], [6592557727395149], [5233260625477699], [], [6009879488294681], [], [],
    [6996951293544001], [], [293859492036197], [], [], [], [266099821924039], [657780246954011], [],
    [6932587065894871], [], [7682475620577761], [], [672051316733663], [], [1821325000532259], [], [],
    [], [4605488949205843], [2448540165024729], [], [7801518700777779], [9436930257592361], [], [],
    [281792054125609], [1794369082477501], [], [], [978135917840381], [], [], [158086938358509],
    [3981140355107165], [10251695360223775], [10137465104552413], [788156651661609], [],
    [858325011803817], [7398918163161199], [2783143152223747], [], [], [10449205026163049], [], [],
    [7307395588534415], [], [1823793124739101], [2357374632383385], [], [], [10650090772761163],
    [6985840609665525], [], [2032106775836303], [], [3259138955780431], [6450124559216211], [],
    [11120086054355911], [], [10641405775118275], [], [], [], [333360162863881], [], [54471317180775],
    [9074841680171991], [], [5566594583980225], [], [], [11836321130262607], [], [9875134025439385],
    [], [13692182257191359], [], [13484060737564023], [4873627543152553], [], [], [7999245031046415],
    [], [12747424698315711], [], [8392305811462221], [6117471176763281], [], [], [6967352473202385],
    [7473224455917561], [], [1706577179545447], [12926677224073597], [341418160708299], [],
    [4751998434230347], [14569091194270591], [], [9565657980147909], [9790363612444497],
    [3333507770982073], [], [11074384726911425], [], [15594242955725937], [], [9469237823718819], [],
    [5750178761590007], [], [], [], [], [12151488705186351], [2573913559134433], [],
    [12595749358594237], [], [5511932117899633], [], [12279823018906257], [], [], [],
    [2679777530888149], [18287198941053129], [16423884540512515], [], [18260060768414555], [],
    [18912588580079757], [], [19572749137713931], [], [], [14848331445889863], [], [], [], [],
    [6922185636890767], [6349370784306931], [], [], [11573052563932915], [7529791814242655], [],
    [14647658667118487], [], [4356172175290725], [], [16306942937449337], [19710549540936075], [],
    [11929840782621473], [], [532385861149635], [], [3242420023098513], [], [14129189690073799], [],
    [], [], [22507745182305809], [], [22571105242959831], [20140496990186429], [], [],
    [16230833671811807], [], [], [17625355550669415], [], [10106765370344431], [], [],
    [22303407868965417], [16941507390388591], [], [], [], [2183352915254761], [24082776797476575], [],
    [13522806334565113], [], [], [1371522598080255], [], [11999701801653193], [], [], [], [],
    [14536566235699219], [22861581345380959], [], [17579966248611647], [], [7272806818737113],
    [605145172101629], [25730037382962891], [], [8636233262268223], [], [8529865600832211], [],
    [15448301279035561], [], [614571144547363], [], [], [2523105712742473], [24442575365900975], [],
    [26081304221410567], [1565151217569497], [], [], [6603974867658307], [], [5197267550388941],
    [5158981396796993], [], [11157483677040739], [9250451568120019], [28219483787410397], [], [],
    [3993960163186451], [], [], [23773813206778515], [14081176278448291], [], [27557229183395831], [],
    [], [], [13032467098392927], [], [8573237350503479], [13413467028114123], [], [23302459128682915],
    [], [], [], [8892175871321487], [1757067423186617], [], [24920897623392833], [],
    [23601010616692599], [], [10908540388941807], [15784155261342373], [], [14459264458135461], [],
    [5398462880467439], [3569203217832243], [], [], [8699978646435389], [210065314522241], [],
    [31173249760593645], [], [], [15458170287608655], [15069662415648489], [8094731241048087],
    [27986939317995503], [33115890736246699], [], [], [], [7390956372229205], [], [25857178580079159],
    [3094628223700933], [26262554549913835], [], [], [10734234513432387], [], [], [14250822534130705],
    [], [33811113791937915], [18631879588751649], [], [], [], [5750970494853925], [], [], [], [],
    [28280030729169047], [], [18569451614062025], [2362106914473991], [], [], [], [35169787319122823],
    [3843041806088593], [3068459235852947], [12476467424481787], [7576967804170103], [], [],
    [27823598338105457], [10793429945544041], [39098333996314883], [], [], [17973937127337645], [],
    [18567860864844639], [10922613200429087], [], [], [14430611066023753], [], [], [],
    [43161295194272863], [29858021355007067], [715134611223413], [], [], [], [35801928290976909],
    [11781456629945649], [], [4813326557710319], [15600239604393989], [], [], [24439090362573995], [],
    [41989980823029879], [], [], [], [21512552375689779], [2543025480532911], [], [45443146252780743],
    [], [41843464206078947], [], [15065437037641175], [], [915647365477549], [], [8578612495443199],
    [21634483443827329], [18303691579671809], [], [], [], [], [38790887223862765], [6325260669633135],
    [], [1399661295052123], [], [21230855826498237], [43988810551560551], [], [], [],
    [7320466225894883], [], [29578624846195725], [12582558850995143], [44551987362707795],
    [37078195260898133], [], [], [24329071618159285], [22582337471238289], [30874880417329217], [], [],
    [46809099093708769], [], [36298983960706827], [12206865977422289], [28271959679728579],
    [14471982079756813], [43573449636655195], [], [], [23290725545833535], [], [39339192541889327], [],
    [], [40974527921540099], [], [], [12305404244892643], [29203941311580955], [], [31422727814259339],
    [30363141650898629], [], [12755888086271937], [46784405392501689], [], [], [50409728328954595], [],
    [22369210138296241], [], [], [57543901482566561], [], [22524238405062203], [8072691829193787], [],
    [14607569846151229], [], [], [24681027694725659], [], [56539294154607473], [], [35376488365582797],
    [], [], [28643199093161735], [], [50679888375152007], [57532657433101499], [], [16086332745717373],
    [], [], [], [], [24131525885323975], [], [60351815559636431], [55042742952894343],
    [52445944878789073], [], [], [], [9512413162825095], [63238654657699629], [], [],
    [40827315493289183], [13373891806724511], [], [52638148082204047], [], [], [45579541245519095],
    [7318320928004259], [], [], [52519229981494449], [39573112550163531], [], [1327895414300699],
    [40507762411268533], [60712110138460303], [], [40004717511800375], [10027945316708877], [], [],
    [59716722920993165], [24081480839519983], [42701999280402661], [], [], [], [11141961135740665], [],
    [20502668272632101], [12643410066017015], [], [53272915518063107], [], [50904212005523789], [],
    [8787718393245861], [], [63118904343297011], [19050885683536873], [], [34108298533961315], [], [],
    [31940518074028177], [], [], [], [32803709883851969], [39789523288196785], [20659083838363463], [],
    [], [], [20050492325761673], [218779832721687], [], [64769828668028487], [58508122132977625], [],
    [68709132023523689], [26777432666981751], [], [], [5729485031246987], [45349016341862117], [], [],
    [], [], [33574595031232505], [], [], [], [60702012147926413], [], [], [70802595452204789], [],
    [56642149455186461], [11809965914525323], [], [25233749040213801], [56577728404689145], [], [],
    [67626290977848399], [], [21957490041850151], [54769748275206303], [33144711279368335], [], [],
    [16772223087280205], [69908283106047265], [], [], [], [], [4250522655069183], [64847055420897489],
    [], [], [], [14638932245005071], [], [17283154129817735], [], [], [71683023250006923], [],
    [31861779433870333], [76907894769177905], [], [26546314301113675], [46333967640597913], [],
    [51317357218815827], [], [67331982059372001], [], [10161468942523211], [], [41374048894596739], [],
    [12712751385521463], [20493409995071121], [128235023537955], [], [], [1056949228934143], [],
    [24595274943751069], [6319090646370421], [], [], [10465833603059077], [87223337904675587],
    [72968337916050937], [], [6567860361875329], [], [], [69079902678056087], [61600116943476277],
    [63205215280579893], [], [], [48204409681747829], [30114611502298833], [22752146144425143], [],
    [38661631616684051], [], [14236724857726461], [], [], [23207872527273957], [], [75804222552512697],
    [60289239619440443], [10594145381260999], [24129482286980615], [], [6830204516254773], [],
    [32760613453768801], [], [], [60983947245613523], [89053000090278689], [], [29083308283306339], [],
    [], [403460801431861], [], [], [81679077709076461], [47595589078713563], [8527934532433263], [],
    [], [30684839965128873], [], [73153435664814027], [], [20311599528098051], [], [83862702574733417],
    [], [], [10719546933757247], [], [], [], [], [20623436501997419], [93161933347424735],
    [56528325427563869], [], [], [37747494039532527], [89749645404931347], [], [20015951332031513], [],
    [28700926409880815], [], [71808950993911661], [81952875468880391], [], [26127921362414681],
    [596182692553321], [], [96638565849242563], [], [73555131974624023], [], [48598656955561961],
    [93729413324177433], [58524702395212871], [], []]

private def x131_2_2_double11 : List (List ℕ) :=
  [[], [30365481947975], [13973415949617], [], [4392938563943], [], [], [], [24127840933493],
    [50683579936359], [16369826796741], [], [66566299705457], [], [861412908835], [], [], [],
    [3096982917061], [], [73638961482533], [25461782417235], [], [46181370130759], [10145636008731],
    [93115467590017], [125249310817013], [], [], [43480689869235], [], [66740264116949], [],
    [91345703984813], [], [50221878493457], [], [], [148732773261091], [], [200013874166923],
    [14662872015553], [], [], [], [102334179309291], [219059452609093], [], [108760839661641], [],
    [198929538655109], [], [7956077916421], [], [], [344034969884689], [258313525052005], [],
    [228219559877459], [], [44486336094283], [250566146683123], [], [318348000497425], [],
    [171308500889571], [220253980158015], [346255167013579], [], [], [], [167275919675135],
    [144014012124001], [440732512523981], [], [], [96567121480399], [359206776938771],
    [334086908265479], [], [], [], [478053756294173], [], [], [124867714553237], [], [751830805782019],
    [785526322681505], [671819610689363], [], [], [52170165793647], [537529671863217], [],
    [260290055373015], [], [780452006185403], [], [], [], [809093049668291], [], [], [395715229516809],
    [], [852700007652981], [], [149964152347145], [516028183774703], [], [336014923512435], [],
    [669627725833503], [], [455910576503441], [], [110792958707527], [], [356424910038413], [],
    [873720488747277], [], [1106270896920503], [], [1236965755349719], [], [144404641196381], [],
    [125596179575823], [478864237874917], [1299535911526989], [], [510320855301809],
    [1666082134730557], [54771143185897], [], [], [], [1314858677900669], [1144519401935775], [],
    [1756521106256923], [], [], [52716630156417], [], [562078026671481], [], [], [],
    [1942239861300315], [], [399944908509089], [636576044739451], [1722396047590783], [], [], [],
    [2139881558259933], [], [2387607651428513], [], [225058326035255], [926873853977545],
    [292502087888519], [], [], [590149082832655], [1481352607481557], [1912485035403339], [], [], [],
    [1896773265822641], [1790136536052555], [], [1363298580041677], [1397406834915115], [], [],
    [1337476318322357], [], [528751861171099], [1508676679749727], [], [], [1557777026545031],
    [2864369972462165], [2661167714140281], [], [], [1911519299393647], [], [515031908346217], [],
    [3339072229806445], [686609147536149], [], [183268942821635], [], [], [], [695504004377551], [],
    [2491509221971817], [], [2777065438816927], [641676349348443], [4037181709631969],
    [3307127351065991], [], [], [], [4384687687111063], [724674910434831], [], [2822717537593497], [],
    [3654654032289431], [], [2981274947152305], [2384108684635907], [], [1426645480279479],
    [2826923854153419], [], [], [3544825554279131], [], [], [288270156963869], [], [],
    [4436587390570823], [], [3251675892681821], [4143525033099343], [], [4961671708717561], [], [], [],
    [], [], [], [4980545118798087], [], [], [4279268993633731], [466464663777439], [],
    [6043671237193257], [], [], [669430201354361], [], [3056289189596079], [], [331981489026505],
    [154803300204607], [6047938114430049], [3691917369695995], [1549135967811855], [],
    [2739899731774847], [], [3961892588591381], [4648986312945743], [], [], [5982208299062029], [],
    [6661708051586437], [], [], [2420455822693823], [], [2776957694168461], [], [849604323519867],
    [6764909484521823], [1492673752198439], [], [6983065069837461], [], [7148081097461727],
    [7976276698296317], [], [7263558153158933], [], [], [453370569720113], [], [3232454412398167], [],
    [], [], [2927098041164429], [7235582716494121], [], [2012440072725997], [], [531896612485453], [],
    [7392564484070293], [], [870979298478365], [], [], [], [1734556502143783], [7158644843875871], [],
    [5062958964090593], [2344287964509431], [], [], [3099712595381699], [9435136158018213], [], [],
    [245730392017589], [], [], [1738956321943599], [1099356408653159], [4965458827564905],
    [3171813242623563], [8669723168277699], [], [9441575129841987], [3655978516503003],
    [8187081790535269], [], [], [1156415164222559], [], [], [9101926269115153], [], [8068925272983609],
    [1832227444168607], [], [], [6138814443516347], [2145941318737443], [], [9729910260341459], [],
    [10371269635511377], [6668727694280711], [], [4493592277739339], [], [11846568495146929], [], [],
    [], [3666961791502691], [], [599184488988525], [5260142888811403], [], [6714997093757427], [], [],
    [5901064784442131], [], [11097960070507581], [], [10065176714408129], [], [5315064893923273],
    [10335503250788021], [], [], [696655054294713], [], [7591060015350615], [], [2762381181216243],
    [7337443347308483], [], [], [745631927928425], [5352396725811701], [], [3208967868537819],
    [1542317068415129], [3755599767791289], [], [4609997906058023], [81588474533961], [],
    [7934564168345211], [10011182856723495], [3975665154850735], [], [5069322412894577], [],
    [3415350972556687], [], [2483320817566557], [], [11805688900984711], [], [], [], [],
    [10286876288743507], [10618746250323609], [], [12276003940446069], [], [5886086786676869], [],
    [4884840543504241], [], [], [], [10595606731595217], [10917140324096599], [8802920726000399], [],
    [8474729621381285], [], [12052689850011907], [], [18590482690020261], [], [], [1879691515277981],
    [], [], [], [], [14715575371656011], [8192615020207259], [], [], [2665864165928477],
    [20061255253322083], [], [13621052555811083], [], [5322923138464067], [], [7182073490104323],
    [814495460769205], [], [20937431438277633], [], [5856244472645985], [], [13377650708078845], [],
    [19829608788353657], [], [], [], [16915207811557919], [], [16826798156320921], [12527608791040033],
    [], [], [14312038799685791], [], [], [3649813502123549], [], [15421430181347133], [], [],
    [2746797137286607], [15979324934533707], [], [], [], [24016882067802371], [15023285669304505], [],
    [23398538351410753], [], [], [15086748578882805], [], [3764789995882453], [], [], [], [],
    [2529153904235237], [14664100874164367], [], [8016314274910259], [], [26534270099470047],
    [6656596893117919], [12307647839800981], [], [13270873554755087], [], [11331531185899095], [],
    [3907598278103999], [], [6760282590020993], [], [], [27754162840167203], [12822582773388043], [],
    [1526945829626817], [17216663393264467], [], [], [14869872392574181], [], [27665054162427797],
    [27066144279273881], [], [3645390887384937], [12172125750301523], [10911367516871027], [], [],
    [13534523062947647], [], [], [15428458245502529], [637344839093731], [], [23833554285392143], [],
    [], [], [17031587847591805], [], [30959067313485225], [20486979488569537], [], [32032047046625979],
    [], [], [], [32054109653757833], [19327741655052787], [], [8837303189590011], [],
    [26161037885291935], [], [19376988990009831], [5457346793357233], [], [23758121551430143], [],
    [25369336270189607], [5152125502032319], [], [], [26139108193306275], [2310718459744651], [],
    [27275786652618069], [], [], [28207524597255037], [22764057669858091], [17345415257214761],
    [19502504052057141], [1868030083510869], [], [], [], [7832253749527371], [], [26596390346203663],
    [34040910460710263], [28271615679560571], [], [], [5784845925236451], [], [], [5433117046900563],
    [], [30533868432423387], [13272591365310149], [], [], [], [24315693113699553], [], [], [], [],
    [32004058458256631], [], [4407621489960765], [25983176059213901], [], [], [], [22462899346384075],
    [1680011813631429], [33753051594382417], [14208431600412311], [695853271029369], [], [],
    [15309502515594773], [35023288183685367], [10501815076480733], [], [], [27758050946485303], [],
    [33864947617243021], [34744585092184329], [], [], [29667782824737389], [], [], [],
    [34845388698839673], [19728990988682051], [7866480723457543], [], [], [], [34908404963980127],
    [39429544466300735], [], [7753583469583811], [35693900936204773], [], [], [40110704435114955], [],
    [3345507302080249], [], [], [], [4591668259761659], [27973280285862021], [], [32436656022173353],
    [], [36562514256926731], [], [23807844772086499], [], [10072121020253039], [], [46497220836047187],
    [46056826511971827], [8511664515015443], [], [], [], [], [33747550833453631], [20344266868819603],
    [], [15396274245573353], [], [34305515424534919], [34562266822646275], [], [], [],
    [29789914613108411], [], [20254931935364787], [35770619944161849], [26093799478825567],
    [46166680965888605], [], [], [7502647390681645], [39840355002202851], [26067380706444943], [], [],
    [40304013070147361], [], [27662785648171903], [26902863741099975], [41961002356878379],
    [51339754648159339], [46939378987691833], [], [], [38569933024907693], [], [50192970600619439], [],
    [], [11598723746029713], [], [], [24365361042424309], [43149230820055015], [], [11205565422625797],
    [53458123047104709], [], [27855296394329711], [6353142496968573], [], [], [44019199488541427], [],
    [16710168315862803], [], [], [57128044121035751], [], [15934460922551345], [30467815327075783], [],
    [42768491811602611], [], [], [34657064913072881], [], [28588775880409223], [], [31623461039229363],
    [], [], [14615864081538075], [], [13226932175221719], [26863757473293509], [], [54730929766226059],
    [], [], [], [], [17420044683126837], [], [39937443980714321], [42768792420653591],
    [13040706755860145], [], [], [], [41336629251950143], [61325474369114779], [], [],
    [3267058648402079], [19470919954648025], [], [2279284397635871], [], [], [50048309744745359],
    [15895036963553467], [], [], [56648637499890155], [42923158966825317], [], [14606849557307689],
    [47635396749623051], [3251958577291353], [], [38100084581750953], [42913646986804453], [], [],
    [46713326041245433], [61102294972160567], [61325631596505827], [], [], [], [53819867032474161], [],
    [18490657253889385], [508262213040441], [], [28456352239421361], [], [216125124991263], [],
    [26288033830882309], [], [58446569324717143], [67156427540603407], [], [18493336509360555], [], [],
    [64328953795414419], [], [], [], [70492874493918467], [1327254617274263], [8652970925044591], [],
    [], [], [701460232481809], [2406578159938557], [], [47861415632924199], [51704089021343491], [],
    [14537870009879159], [71750779987596279], [], [], [63024335343716857], [49003161854601043], [], [],
    [], [], [66593813421217739], [], [], [], [50844373428232831], [], [], [1981829444134259], [],
    [76242631310847917], [51647865429808455], [], [41048291175118365], [69452156934746409], [], [],
    [27777067749966111], [], [2390925665042767], [43448897795950099], [44568481458085149], [], [],
    [23897686767580251], [42347255229816389], [], [], [], [], [46755749205761013], [55613939844590987],
    [], [], [], [78072914692039027], [], [23608241792862201], [], [], [35203733048989347], [],
    [13879211434814871], [83230819675578697], [], [37306014718165031], [83661120982888573], [],
    [51464555919068365], [], [54197239156279355], [], [25362886557473723], [], [22288446175168519], [],
    [52665926098456795], [50773603897618607], [1410585258917505], [], [], [11626441518275573], [],
    [6271950850932353], [69509997110074631], [], [], [26571500570311185], [72391875037928477],
    [86831221809171523], [], [72246463980628619], [], [], [39104316862613901], [45837451434584361],
    [62406549917965069], [], [], [75878953886130909], [57703691311866477], [67590082482471905], [],
    [58660622720472953], [], [64636539569363569], [], [], [69466707823122539], [], [85518806693551811],
    [7288346023260755], [22519984928525307], [77076103344001569], [], [75132249678802503], [],
    [74505014179009109], [], [], [459261840328367], [20320370025313559], [], [30695605855903943], [],
    [], [4438068815750471], [], [], [22123089549957689], [35885718093795783], [93807279856765893], [],
    [], [40560946040611209], [], [11460681975778601], [], [24143469961903557], [], [21302292610933561],
    [], [], [17128043861345675], [], [], [], [], [21989995106127765], [98406000494865607],
    [3233103278050771], [], [], [178203171078589], [51898124568775035], [], [11653578495006615], [],
    [1424101745876071], [], [55393183360404077], [60707593203826749], [], [76543107910433247],
    [6558009618086531], [], [3665194793472453], [], [65198975579233179], [], [2380258422261081],
    [71536929524583165], [3101397834748657], [], []]

private lemma x131_2_2_double : Checked 467208225 926887507 true := by
  rintro c (rfl | rfl)
  · exact ⟨x131_2_2_double1, by decide +kernel⟩
  · exact ⟨x131_2_2_double11, by decide +kernel⟩

private lemma x131_2_2 : Certified 467208225 926887507 :=
  ⟨by decide, by decide, by decide, ⟨117, by decide, by decide, by decide⟩,
    x131_2_2_single, .inr x131_2_2_double⟩

private def x137_2_2_single1 : List (List ℕ) :=
  [[201340903321], [], [], [], [], [141635727313], [197155769619], [216657137885], [], [], [],
    [345608871995], [], [133412707095], [], [], [424647990989], [89652742265], [], [], [], [], [], [],
    [], [], [], [158734041705], [508762532659], [], [226256928741], [], [], [], [210036178199], [],
    [521700929861], [627681051891], [], [], [], [], [70822527465], [], [], [], [], [89965789439], [],
    [], [], [577246597835], [], [397027313167], [], [], [], [418114173511], [], [930731775209], [], [],
    [697084046081], [], []]

private def x137_2_2_single11 : List (List ℕ) :=
  [[139314328467], [], [], [], [], [17630635083], [247314094281], [56470628007], [], [], [],
    [112935085425], [], [287946492993], [], [], [374327618559], [78177086387], [], [], [], [], [], [],
    [], [], [], [92211708579], [525352809077], [], [186389838455], [], [31831316903], [],
    [401159344177], [], [355549120055], [53932630121], [], [], [], [], [33188130467],
    [4366117101, 25174547], [], [], [], [182960234601], [], [], [], [362567277141], [], [848788515541],
    [], [], [], [886171891069], [], [833731928259], [], [], [744401033115], [], []]

private lemma x137_2_2_single : Checked 510986025 1013396293 false := by
  rintro c (rfl | rfl)
  · exact ⟨x137_2_2_single1, by decide +kernel⟩
  · exact ⟨x137_2_2_single11, by decide +kernel⟩

private def x137_2_2_double1 : List (List ℕ) :=
  [[], [20388123735255], [17995212800837], [], [41002484459429], [], [], [], [55595065627729],
    [13402891367295], [61064590390033], [], [68333368213267], [], [58916498249691], [], [], [],
    [83232381751245], [], [91600340149867], [44795284915001], [], [44599790650273], [98514260431947],
    [115512492543769], [57502836675129], [], [], [74887164753567], [], [60294513300943], [],
    [48031159828343], [], [87722769208357], [], [], [206681604901071], [], [102092098930891],
    [252187088015691], [], [], [], [281222841994041], [185074702035187], [], [284618789034597], [],
    [75232376885363], [], [206842710855395], [], [], [119689532417731], [132407412908055], [],
    [140166963327221], [], [327443112050421], [457167325373373], [], [26087261215167], [],
    [345683245579075], [26825403377881], [385164432952991], [], [], [], [385613102355277],
    [635807240113709], [313072382446547], [], [], [66802846615769], [91147724220381],
    [109059457670491], [], [], [], [50048211304467], [], [], [452461194208505], [], [429306825909009],
    [47403370417217], [571163734228127], [], [], [359953707089161], [763183969829553], [],
    [670614022888241], [], [725798114276119], [], [], [], [389225385328043], [], [], [375514608951065],
    [], [200162032260371], [], [207948498097289], [422398439228723], [], [1066231651799149], [],
    [377142152812045], [], [1289729801904465], [], [775158663771547], [], [620954888071619], [],
    [799814495581799], [], [868136856062381], [], [1140398205306155], [], [424684013703533], [],
    [352546927933717], [1800780662688661], [1503903902641635], [], [1061248388702113],
    [827713681643099], [617971277350853], [], [], [], [969664684501607], [1142216458581715], [],
    [2009006919993503], [], [], [574921734963889], [], [1700980674712381], [], [], [],
    [354694579191475], [], [757557779436923], [1604506096508293], [1103997480480649], [], [], [],
    [1586584337297959], [], [1802268819269021], [], [2476490344899861], [1111785238769687],
    [977238662791621], [], [], [1195298096627437], [2064464295356921], [1634900857874829], [], [], [],
    [41913503708249], [779298478092091], [], [3123651254105721], [2378731697649753], [], [],
    [3068901977085103], [], [244702780013821], [1032847566827439], [], [], [2294949637070663],
    [1230282302680903], [405872090289923], [], [], [842094842891403], [], [3429967033371303], [],
    [1695915582493401], [788699531257119], [], [2657578300697603], [], [], [], [1130653917190671], [],
    [1148157021038089], [], [969518952137025], [4059920037693469], [2916260023186935],
    [4097592041331221], [], [], [], [2941239423165237], [4589661134103867], [], [280355764889269], [],
    [1206866048697279], [], [3307818984471837], [103638701340509], [], [1146818753739987],
    [950468996633649], [], [], [2852443178518001], [], [], [4412704544819359], [], [],
    [2090210522838437], [], [5511395435433081], [2908820875737579], [], [718120579012227], [], [], [],
    [], [], [], [6038836940160881], [], [], [6408654971505853], [3615526806120277], [],
    [4589715094932035], [], [], [665363521747291], [], [2772885122148307], [], [4909424844504675],
    [5150834718774611], [5542794296954669], [5467036106422271], [6258923901560433], [],
    [6745821210451105], [], [1735173496491405], [890366931924921], [], [], [3883602296832723], [],
    [8023161844690151], [], [], [6524348130866075], [], [7378097903045705], [], [2806588822585523],
    [4811474379638359], [8335815006080565], [], [7814573800742175], [], [5646737138063943],
    [4637115566678657], [], [2116226258664033], [], [], [3365149155192865], [], [943096386159535], [],
    [], [], [7313641726595837], [4159956363982025], [], [6267009204092055], [], [5390466472498743], [],
    [5029321352834399], [], [10310695379216977], [], [], [], [3145770021377387], [1273632101859283],
    [], [2671599327912553], [7384044201070059], [], [], [7297465061458381], [6717102865031807], [], [],
    [8120809486593067], [], [], [11601321948550129], [11303697985134229], [4139380050510795],
    [1209381147050625], [9002521614986975], [], [9562791033951697], [1388668780539907],
    [6038917968892735], [], [], [427053165433543], [], [], [6436081350452417], [], [1269289320571009],
    [4357917711141153], [], [], [6010730441979325], [9465973319313187], [], [4270807395469681], [],
    [11984318545113795], [13049931753911701], [], [3518043763728101], [], [9534852582346979], [], [],
    [], [9055275391290259], [], [7504015645556629], [265025860415833], [], [14587776758197681], [], [],
    [9147427599399339], [], [8608659993546591], [], [11178642645661123], [], [9835783978536071],
    [9775693968559791], [], [], [7055891240805419], [], [10934566055084507], [], [14108550054338645],
    [6725758394535311], [], [], [3043842685705097], [3860025549091295], [], [7409217376942281],
    [7340902296197445], [4705437180623773], [], [8866089607971223], [16285319612990587], [],
    [12658247895750547], [8620824984596373], [6660672300798409], [], [10624302839565169], [],
    [7033807641373861], [], [13588077917056655], [], [2509657278646027], [], [], [], [],
    [8221826361336475], [6149265229994169], [], [1494788311783003], [], [13660287576120589], [],
    [17110096286542321], [], [], [], [6064574526546093], [5996206006659567], [5358330129656573], [],
    [13156080198411393], [], [6705102240957903], [], [19389315488706201], [], [], [14972103957523345],
    [], [], [], [], [4761134126103547], [18520054066345523], [], [], [10917292701766463],
    [5632273102426955], [], [22354287815687673], [], [919627061870375], [], [21567944827423179],
    [22077945471433305], [], [20591495795495145], [], [19675210117054631], [], [22395549129701177], [],
    [19145395723694551], [], [], [], [5135488136330319], [], [20774992417905813], [3170013207717677],
    [], [], [14275691466950443], [], [], [11030942012033033], [], [10628696516327809], [], [],
    [13779437342909143], [11527538108285863], [], [], [], [7034771680754037], [9466160408392477], [],
    [6750608709164337], [], [], [1516362496397087], [], [8348315264091897], [], [], [], [],
    [240170905220585], [13820479181065709], [], [19827029998056503], [], [5108144489897413],
    [18709854397206283], [992493337146379], [], [19326136073693791], [], [20028623933514621], [],
    [16301990525649001], [], [11341965452425607], [], [], [11393252750691283], [22748386594600785], [],
    [30267718285610763], [11988752666420799], [], [], [6417585799639817], [], [4198270718850745],
    [17243359871011413], [], [22638243739564137], [21073765756007121], [21036109388480541], [], [],
    [19004122314776871], [], [], [19422530557758823], [32751225097095683], [], [30316557012478491], [],
    [], [], [5446517075555737], [], [3850539730918117], [449394524618595], [], [18285439173524311], [],
    [], [], [17847152688192519], [1999189941618295], [], [946320152503311], [], [15460979012790281],
    [], [4827518826532653], [23133536169436209], [], [16332221247133713], [], [7932493035204841],
    [33743591681050345], [], [], [19438990599469549], [20644115215578007], [], [14935778640142307], [],
    [], [2869269952993181], [22494001838460967], [7192156257118075], [10378054445288703],
    [36771478483042631], [], [], [], [31477605070205733], [], [6406336263743433], [13762026351206069],
    [39107465307821951], [], [], [31993614985913383], [], [], [33168570742705891], [],
    [9151490839329361], [34901278589335479], [], [], [], [9962850893859265], [], [], [], [],
    [21790122594667181], [], [16131636337924397], [15322146932001075], [], [], [], [24828828808689905],
    [34141932415470935], [22583706651240635], [41895596951193865], [29622412085811523], [], [],
    [11271627091343323], [22528519126725377], [16078770459544757], [], [], [43078113358126635], [],
    [9707990350905003], [22246993678213191], [], [], [43215536746809621], [], [], [],
    [31180009701845317], [19625925841271585], [39257390491189289], [], [], [], [40816870861270059],
    [14040769774579393], [], [13279701601597063], [22140637675179903], [], [], [34364149688771321], [],
    [18128514010365485], [], [], [], [26304568836270833], [10638288084469345], [], [996287338618659],
    [], [4538217092269481], [], [11257163947080687], [], [49355372332869641], [], [41078163416416299],
    [11489566030010225], [37587420178765687], [], [], [], [], [40587636769625403], [15322272796902965],
    [], [7656524210111227], [], [], [32578129946869069], [], [], [], [35054907569455147], [],
    [14073900812578143], [4368378066859925], [45976728666598649], [35262743807865551], [], [],
    [15369597461675131], [48039752793730753], [20790418485648783], [], [], [29448569268707559], [],
    [44768501271253367], [54742931228320793], [48866265544866559], [1857501005792319],
    [40680887337977225], [], [], [32490519661949571], [], [11945941046791723], [], [],
    [4669870166373723], [], [], [31716699490490265], [6983077526081593], [], [49911509855295721],
    [5494890756115115], [], [46033463533051641], [32681011643402849], [], [], [3189278220343409], [],
    [61209379262396777], [], [], [13382238564417035], [], [43634294226298233], [31781458661224401], [],
    [39569775720716107], [], [], [48651717510505175], [], [23798717100944959], [], [32378440428399679],
    [], [], [35717431969689109], [], [51901238479046997], [6810901119209729], [], [24142083224227771],
    [], [], [], [], [23247590179967781], [], [10476483565545721], [4810270020021311],
    [67990703799673087], [], [], [], [9038875246566931], [38305236428836341], [], [],
    [36378082663352083], [7851571787346691], [], [21981617254944317], [], [], [59545503935131549],
    [28813347127858569], [], [], [47364940079081719], [44567460793237451], [], [51960468116696179],
    [41188034030811905], [3886870897444573], [], [28537754554833443], [64970713597514539], [], [],
    [70263260721968305], [18551076012119115], [], [], [], [], [62714201858878281], [],
    [69156725714240009], [56895953892459951], [], [35105058376331291], [], [25767862469157171], [],
    [55716141005238509], [], [7343167174179009], [27730885366647711], [], [69433974845480873], [], [],
    [41297640712304105], [], [], [], [65313614824582255], [48921031760872085], [73699762540183737], [],
    [], [], [3795986770541495], [65644465988467105], [], [34239121200173525], [79690461329104499], [],
    [11282090630165365], [59211121149248241], [], [], [68432167556505689], [71155440080397105], [], [],
    [], [], [27972999285043123], [], [], [], [49624053201425251], [], [], [84170252028800213], [],
    [44772423312879601], [], [], [2011344110607439], [76963098349115215], [], [], [60276081992465043],
    [], [40915949592597817], [30947478706830027], [25545669503742961], [], [], [76084900744161097],
    [44264718770979899], [], [], [], [], [38729693688208207], [46344181599938491], [], [], [],
    [53352666876939247], [], [56564846725457745], [], [], [4749300471966769], [], [69328243742422713],
    [43478306464570227], [], [28168145364160567], [21084721553186199], [], [61620574006003997], [],
    [81859565571351153], [], [78097955127893809], [], [47613881002340455], [], [26633908020675409],
    [37405583090257255], [32473690035050729], [], [], [49365928056150403], [], [72273103710222593],
    [11634893980922967], [], [], [96710645508485837], [51219342582944149], [65741787113043467], [],
    [37149773502188387], [], [], [63801889918822025], [13229345818830389], [25462658805705099], [], [],
    [2897774620819909], [98529802539094939], [7298524596531535], [], [78806303877957725], [],
    [1558297447847747], [], [], [63153275211156259], [], [27081966802364211], [43482422562411993],
    [41235316864258695], [87962997395958655], [], [47314712124111669], [], [102084786483699395], [],
    [], [59571255042215297], [80706969470170161], [], [38493001822043627], [], [], [89223045315780197],
    [], [], [32116878004503603], [57288039166929639], [26604865338192371], [], [],
    [103417186020475759], [], [83137845688877563], [], [33475057362988517], [], [8755981241911307], [],
    [], [], [], [], [], [], [10325034773195021], [28992877081965593], [89786395588110959], [], [],
    [12178932683010859], [69125798111821233], [], [72133287378571527], [], [10237217934248639], [],
    [91383923320742027], [1227263702865087], [], [33416160564016597], [93141076266019339], [],
    [41911748246334433], [], [77047268519329261], [], [58582456097402761], [75273473711978517],
    [93671665109316355], [], []]

private def x137_2_2_double11 : List (List ℕ) :=
  [[], [13973415949617], [6344503691697], [], [43319759246545], [], [], [], [42888526050999],
    [25406730607529], [18657655155303], [], [8381405282157], [], [15608693529785], [], [], [],
    [76350568274879], [], [13042432150235], [27712735962827], [], [105995562826229], [8532576752201],
    [4100811367817], [43699314171355], [], [], [20713187827247], [], [139457665102979], [],
    [135011228117097], [], [147690940424319], [], [], [70753123143363], [], [109916760542529],
    [154610962100341], [], [], [], [112586601926671], [190901342299181], [], [190281272211945], [],
    [114202173585261], [], [11022267618757], [], [], [120617114240747], [227935135606947], [],
    [246819500567317], [], [58116574807415], [368818797450043], [], [286959873366837], [],
    [205787819387499], [295079437156691], [378320618018675], [], [], [], [462096186246635],
    [558144339147419], [157037875862187], [], [], [35269664167457], [288701465553793],
    [471222752174415], [], [], [], [550530324349137], [], [], [806714309451165], [], [473640188856089],
    [521437074589387], [112054717477415], [], [], [238242839892363], [820121485890059], [],
    [395019268132145], [], [639155168045847], [], [], [], [920288976630379], [], [], [604753003019401],
    [], [989146270282523], [], [998379206826077], [661966010098375], [], [786089570064895], [],
    [1372842859309291], [], [1331388493631601], [], [1075171421317507], [], [785530023680057], [],
    [923434494383799], [], [1567418577131181], [], [756897106138739], [], [1169344116100851], [],
    [284825078351131], [1612914973279251], [1801464306133841], [], [196253129900735],
    [1358392484189681], [916298815745449], [], [], [], [256877085191487], [2031332520252535], [],
    [534144880369553], [], [], [1859313643318207], [], [440743978389487], [], [], [],
    [1486974407545647], [], [1009278001650847], [373205299660497], [2164118556356235], [], [], [],
    [1327837451570801], [], [618804957194465], [], [1777811487991089], [797254615682549],
    [2088473755969037], [], [], [1130963711798199], [1471014554992925], [2664691560267089], [], [], [],
    [461048540790739], [1956803883212797], [], [971329967397151], [2574837627112561], [], [],
    [2859211371707711], [], [2691730580152031], [774893047825431], [], [], [2702260240611865],
    [2162452340497727], [641042699322395], [], [], [1209822092859581], [], [558640350057915], [],
    [1995460602623899], [276013740231617], [], [3612437066522485], [], [], [], [3540210049429385], [],
    [3660533625496975], [], [1623012443198879], [3643914006905885], [4295996898270657],
    [2734875345625909], [], [], [], [3005316240457299], [1193845798662277], [], [3083913413781959], [],
    [3111271163679713], [], [5196066599486859], [1140025714745599], [], [2061971565302981],
    [5139325877468473], [], [], [4203595825455501], [], [], [3454851492609733], [], [],
    [5471664678901501], [], [1394545667832631], [1964392050393779], [], [1808768031975019], [], [], [],
    [], [], [], [1668001154709671], [], [], [3985337135421003], [6073817628744757], [],
    [2061118172264171], [], [], [220131358451583], [], [1923904130838969], [], [3351132992761903],
    [5361221671475015], [1973934455794143], [768864385324677], [796094699785881], [],
    [4877676009328181], [], [3299398131261539], [1852209619547425], [], [], [2285042236719443], [],
    [6899062406515481], [], [], [5114614955946009], [], [5283970371170041], [], [4982027902410739],
    [843757468676153], [3880277965038235], [], [6471709708784907], [], [8510702118971457],
    [5826676485576537], [], [4896408361288751], [], [], [9131888460245081], [], [974681942246967], [],
    [], [], [1436652602510991], [6037766008235723], [], [8055409704421593], [], [8287926519657683], [],
    [3218186840696379], [], [8656733182441167], [], [], [], [2508153676903951], [3199465066378587], [],
    [7314917396004727], [3572332499470027], [], [], [1821316505983785], [6300999383236465], [], [],
    [8863615227462351], [], [], [11502776246471439], [7646047637014659], [10173759127055331],
    [1457994519648973], [3795191241969861], [], [8538265036533643], [3134348110104375],
    [5126327005476955], [], [], [4697584819768973], [], [], [5853464355812097], [], [850064757960801],
    [8414937334062825], [], [], [12174374576288151], [8843935278022011], [], [5574603730465313], [],
    [6469638719272683], [2984636913875931], [], [10070818465697307], [], [4233606471521003], [], [],
    [], [11775063351266837], [], [9022848679859929], [2915284464574163], [], [11451030990729111], [],
    [], [10021995509999493], [], [3297173924482833], [], [31780804599409], [], [14379390210426169],
    [12906012989196225], [], [], [13986463599498977], [], [7495163777684315], [], [8327262467508577],
    [8432873273668829], [], [], [290772348333591], [8849894461077633], [], [13437585773120683],
    [12403941713934223], [288249913239725], [], [10676318949110443], [4010239213502997], [],
    [15144981801845703], [5829237769644413], [1778926610144235], [], [7457001697009343], [],
    [3846877951720719], [], [1244602328214741], [], [8856933273566619], [], [], [], [],
    [13357333237548513], [9604644945670521], [], [16442671429613033], [], [10602259263211965], [],
    [5196729269326913], [], [], [], [4777580232545889], [3558918324645183], [17186092410234051], [],
    [18511795309879815], [], [9472832657388159], [], [19720205177439093], [], [], [10237549423165293],
    [], [], [], [], [7597980171281701], [1507216700411299], [], [], [6531493678843083],
    [16205264961478053], [], [15511389238908223], [], [10115897680574125], [], [1915350669420949],
    [6695872619785975], [], [9454278625323621], [], [22147356807776637], [], [2658478577228927], [],
    [12937249156705837], [], [], [], [6050567433048305], [], [773003445044241], [9478364133138701], [],
    [], [3128431351773461], [], [], [17348528804516171], [], [12225800985140307], [], [],
    [18957660743401063], [20357775045499461], [], [], [], [23097115026395555], [22164801307342193], [],
    [19435981559583503], [], [], [16679987460367957], [], [7711381263585669], [], [], [], [],
    [2641879957426435], [8183223527415789], [], [15433582422282191], [], [26961199318617441],
    [562630558750587], [10917426708610169], [], [4091219854463955], [], [9856022783543425], [],
    [28055950290424321], [], [2618642965652885], [], [], [1287427891851561], [1393895369625419], [],
    [20943429837979813], [6693697156864765], [], [], [7427411081958783], [], [13922322134605149],
    [27411913744076753], [], [21167849926843693], [3275802167759665], [2177770681547089], [], [],
    [9627792010439865], [], [], [11859519073886105], [22958147901731453], [], [28118752187792199], [],
    [], [], [25382728450322505], [], [7726517657991009], [4943339770804545], [], [25976237518562911],
    [], [], [], [16575284848810019], [21991089357801245], [], [10409521677536421], [],
    [24220156036111979], [], [16433442579497065], [33832163719379343], [], [31733330379735571], [],
    [12880730664128095], [35546103824142581], [], [], [23696568435538549], [36425831264890567], [],
    [10920892291051433], [], [], [31561969482924991], [12910530210754769], [725460397066621],
    [35341941371625881], [8255143041483761], [], [], [], [24952664206936199], [], [30198734784619861],
    [30243939213718345], [23124277478161481], [], [], [24537207626645629], [], [], [33955142776813585],
    [], [17721724603144855], [6691860971755851], [], [], [], [24431725193289559], [], [], [], [],
    [21746217245846481], [], [2640438792998375], [37098915855853767], [], [], [], [7506722735056807],
    [20504147985408237], [25370495898760095], [12466005971902335], [9569723064561327], [], [],
    [33163175408485597], [19021732412212857], [39244378393327621], [], [], [9315204163832965], [],
    [13646060907645437], [11279057441246171], [], [], [4986658602786811], [], [], [],
    [6288124499560161], [23015545020035027], [44191631349181011], [], [], [], [7523139124791855],
    [6575547121785029], [], [47254741692800689], [45422420876430541], [], [], [27912900921290717], [],
    [49011235764326461], [], [], [], [35646363504911073], [15296080161572143], [], [10959160724805249],
    [], [49920388014964291], [], [20390823592846241], [], [23259075695472671], [], [33178880854668905],
    [21467671702950471], [44515838141174655], [], [], [], [], [16836559340730617], [7058905016290861],
    [], [30016388325901479], [], [], [30859204921404683], [], [], [], [52781214974097629], [],
    [43617364276062569], [48052158735459175], [54826395024420675], [48931971937635625], [], [],
    [55307756228908237], [15366863885180321], [147058573034509], [], [], [35661292575269759], [],
    [28098258830442573], [15202105122186743], [8077163857758131], [20432511063715509],
    [33857456635632173], [], [], [485969290417869], [], [11907804990704941], [], [],
    [51368571830110953], [], [], [45500074229585825], [16003980641591421], [], [538112729600129],
    [60443798317266265], [], [14545685727388835], [50761153356570009], [], [], [35082060423777499], [],
    [46410489213546167], [], [], [21284447623341069], [], [36405346898859517], [30715791942289781], [],
    [48507338766478301], [], [], [17291720285193261], [], [2297198008690941], [], [30424533307969639],
    [], [], [64389786963587209], [], [41981837744888663], [8664453845936117], [], [65124338900898647],
    [], [], [], [], [52341708560278857], [], [47024744356588773], [52912970220234421],
    [62907049645895577], [], [], [], [30219768861935343], [5257273329902835], [], [],
    [51984490395646723], [16589772379121199], [], [31608123589031569], [], [], [20564679762157121],
    [34401287203382587], [], [], [22531192106266695], [61239058128283885], [], [67008651678714003],
    [17976692348340967], [42755579871890303], [], [20937299958040121], [51523802502582275], [], [],
    [31652074532785335], [55518762846538829], [], [], [], [], [13438315728727077], [],
    [6183497759024519], [19846406680919957], [], [5166336535155711], [], [53957264154282387], [],
    [74260297346803133], [], [3529511118700741], [71498467163458515], [], [61792657928905441], [], [],
    [62018106264170565], [], [], [], [4194348565745687], [61047484114258507], [14033505027643447], [],
    [], [], [41755854475956445], [78644078098411867], [], [53680935012047423], [67685797331380469], [],
    [43058345092464357], [1734157610541803], [], [], [16414691171935717], [44979291770867121], [], [],
    [], [], [59467247016538415], [], [], [], [40025178573610445], [], [], [76520956838692763], [],
    [65455785773646721], [], [], [22124785216681829], [69371187330423947], [], [], [54076791588211867],
    [], [14306861420491477], [78482431496903283], [18583408656370673], [], [], [46798370807129885],
    [45543355271353959], [], [], [], [], [67129795860022605], [60355473520566271], [], [], [],
    [42692688990330641], [], [76072531198657047], [], [], [52242305191634459], [], [26578407909261827],
    [14958039550195307], [], [31374031485592031], [45622591718364377], [], [23433134699143721], [],
    [56116703616527721], [], [8771511434707481], [], [50529831191266615], [], [7041357481507793],
    [29551808759194053], [70277375493827521], [], [], [62293751093599423], [], [24493109799832539],
    [31502221612743451], [], [], [95641934930622827], [78484330140871129], [38358534030330923], [],
    [15979623386585753], [], [], [12280229325133349], [46847379373883177], [82398844980736133], [], [],
    [31875520829018999], [86865113772071949], [80283770561846885], [], [65200023861823791], [],
    [17141271926325217], [], [], [85197218013794213], [], [93358890425830685], [68529796113585019],
    [42427155739913173], [40920471931819787], [], [2170909569566069], [], [81126178337029685], [], [],
    [27057266269192255], [48742207977698987], [], [1803683746897745], [], [], [28068428107545313], [],
    [], [33906173275747827], [96987573967885439], [77613366943418925], [], [], [55290783992389329], [],
    [47255273540182489], [], [41399896723035793], [], [96315793661024377], [], [], [], [], [], [], [],
    [1581060643572353], [93846927103341807], [85901030644197333], [], [], [20522916303377451],
    [78619513875667551], [], [109514856894901281], [], [112609397276735029], [], [87441971205241833],
    [13499900731515957], [], [21761005671450533], [100905861719079913], [], [113559714055522685], [],
    [34181686702281345], [], [62529995637484861], [12089796323593441], [96434007045588337], [], []]

private lemma x137_2_2_double : Checked 510986025 1013396293 true := by
  rintro c (rfl | rfl)
  · exact ⟨x137_2_2_double1, by decide +kernel⟩
  · exact ⟨x137_2_2_double11, by decide +kernel⟩

private lemma x137_2_2 : Certified 510986025 1013396293 :=
  ⟨by decide, by decide, by decide, ⟨117, by decide, by decide, by decide⟩,
    x137_2_2_single, .inr x137_2_2_double⟩

private def x137_2_4_single1 : List (List ℕ) :=
  [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def x137_2_4_single11 : List (List ℕ) :=
  [[134899299509411], [], [], [], [], [467621050318939], [169124314834217], [492176366109783], [], [],
    [], [572963250878029], [], [132345620982301], [], [], [115417358449151], [763143791639555], [], [],
    [], [], [], [], [], [], [], [799483801791635], [388498861951857], [], [428408968402423], [], [],
    [], [66005234955389], [], [329924427188599], [90817806515005], [], [], [], [], [679911266450291],
    [], [], [], [], [837422074907721], [], [], [], [1308553818381085], [], [959032783483093], [], [],
    [], [1108157341134065], [], [1421024566801395], [], [], [1128586448671275], [], []]

private lemma x137_2_4_single : Checked 9590696703225 19020442419979 false := by
  rintro c (rfl | rfl)
  · exact ⟨x137_2_4_single1, by decide +kernel⟩
  · exact ⟨x137_2_4_single11, by decide +kernel⟩

private lemma x137_2_4 : Certified 9590696703225 19020442419979 :=
  ⟨by decide, by decide, by decide, ⟨117, by decide, by decide, by decide⟩,
    x137_2_4_single, .inl (by decide)⟩

private def x113_6_2_single1 : List (List ℕ) :=
  [[317611960310745], [], [], [], [], [2188238973629041], [2207719720193363], [2821640327834157], [],
    [], [], [3605770466936275], [], [3165598878526455], [], [], [3013312924270133], [1150704980355001],
    [], [], [], [], [], [], [], [], [], [2061526313123401], [5581719151809323], [], [4343095290072301],
    [], [], [], [3992118865156811], [], [5466739138421], [6754335292324023], [], [], [], [],
    [2019818167649065], [], [], [], [], [7157820469956115], [], [], [], [7863221284730791], [],
    [5731073083631743], [], [], [], [7525227820968851], [], [5581220435700489], [], [],
    [1783056199770705], [], []]

private def x113_6_2_single11 : List (List ℕ) :=
  [[903665795038547], [], [], [], [], [2540707010263627], [1905129892221597], [1171347714547911], [],
    [], [], [2835977492150905], [], [3417040222187773], [], [], [3117867164819919], [3592524594576243],
    [], [], [], [], [], [], [], [], [], [661230413130403], [5145919762907073], [], [1800380802056559],
    [], [483506224621599], [], [5790776988386977], [], [60134130522631], [5903764019289173], [], [],
    [], [], [7325121675956739], [257230856223893], [], [], [], [6254653432518053], [], [], [],
    [1104203330772181], [], [1568211698563465], [], [], [], [8636873410789937], [], [5059494330448035],
    [], [], [9738992455530347], [], []]

private lemma x113_6_2_single : Checked 5089739042025 10117444407733 false := by
  rintro c (rfl | rfl)
  · exact ⟨x113_6_2_single1, by decide +kernel⟩
  · exact ⟨x113_6_2_single11, by decide +kernel⟩

private lemma x113_6_2 : Certified 5089739042025 10117444407733 :=
  ⟨by decide, by decide, by decide, ⟨117, by decide, by decide, by decide⟩,
    x113_6_2_single, .inl (by decide)⟩

private def x131_6_2_single1 : List (List ℕ) :=
  [[692687686961713], [], [], [], [], [1552491930028713], [1445066097841415], [1270896379688813], [],
    [], [], [4911707428826123], [], [4401127152959675], [], [], [4883258876892837], [4631201063961425],
    [], [], [], [], [], [], [], [], [], [6963656020691521], [5295891635378223], [], [5753907304536301],
    [], [], [], [5017403817695487], [], [3608201180060613], [4042055839286559], [], [], [], [],
    [8269450138253121], [], [], [], [], [10419135273465783], [], [], [], [2693882779614587], [],
    [6980751765102579], [], [], [], [5363172268619547], [], [11043349536621153], [], [],
    [2649828317596089], [], []]

private def x131_6_2_single11 : List (List ℕ) :=
  [[666214043097627], [], [], [], [], [563203760797955], [3021164016138001], [616389658480231], [], [],
    [], [4594805410306833], [], [988375258579069], [], [], [1891657100031519], [2269758109207163], [],
    [], [], [], [], [], [], [], [], [2720867021868811], [5398479476525897], [], [1581994542753519], [],
    [83080469409799], [], [4019128059499533], [], [3619707191982935], [7740231832829477], [], [], [],
    [], [1004979252621099], [315527939579949], [], [], [], [6507616743845333], [], [], [],
    [6708383101627073], [], [6059657161811625], [], [], [], [9234980342715065], [], [8050314651670347],
    [], [], [2638462660909843], [], []]

private lemma x131_6_2_single : Checked 6840395622225 13580762721643 false := by
  rintro c (rfl | rfl)
  · exact ⟨x131_6_2_single1, by decide +kernel⟩
  · exact ⟨x131_6_2_single11, by decide +kernel⟩

private lemma x131_6_2 : Certified 6840395622225 13580762721643 :=
  ⟨by decide, by decide, by decide, ⟨117, by decide, by decide, by decide⟩,
    x131_6_2_single, .inl (by decide)⟩

private def x137_6_2_single1 : List (List ℕ) :=
  [[3099740660517609], [], [], [], [], [1477416603738977], [3277653111447443], [403055411388229], [],
    [], [], [4582183915546171], [], [1448563744675235], [], [], [4469449278456613], [3048002351838217],
    [], [], [], [], [], [], [], [], [], [4191306260043961], [5287310972515543], [], [4735954963362029],
    [], [], [], [7356621830313107], [], [654249726642237], [7881869782960575], [], [], [], [],
    [9570901100184537], [], [], [], [], [7356696390528123], [], [], [], [10108850609030519], [],
    [7268344974677147], [], [], [], [6230193699699639], [], [10024764356365881], [], [],
    [10699568678533265], [], []]

private def x137_6_2_single11 : List (List ℕ) :=
  [[3687849131560963], [], [], [], [], [2709942065772763], [3209766514641789], [4433609525270519], [],
    [], [], [1761024688479149], [], [4411928070291353], [], [], [5094217032697567], [267856036012707],
    [], [], [], [], [], [], [], [], [], [5717019776088531], [370875610735129], [], [1492531920652063],
    [], [289363337575783], [], [6325030648149809], [], [7196746993064607], [6401014727122069], [], [],
    [], [], [6924838449444339], [388317144531245], [], [], [], [10008226756445121], [], [], [],
    [10941701913366845], [], [2621899856915761], [], [], [], [526962017824969], [], [38702183793523],
    [], [], [1759806327484859], [], []]

private lemma x137_6_2_single : Checked 7481346392025 14848290104557 false := by
  rintro c (rfl | rfl)
  · exact ⟨x137_6_2_single1, by decide +kernel⟩
  · exact ⟨x137_6_2_single11, by decide +kernel⟩

private lemma x137_6_2 : Certified 7481346392025 14848290104557 :=
  ⟨by decide, by decide, by decide, ⟨117, by decide, by decide, by decide⟩,
    x137_6_2_single, .inl (by decide)⟩

private lemma prime_cases {x e : ℕ} (hx : x.Prime)
    (opt : x = 109 ∨ x = 113 ∨ x = 131 ∨ x = 137) (he : 1 ≤ e) (eu : e ≤ 5)
    (h₃ : ¬3 ∣ sigma 1 (x^e)) (h₅ : ¬5 ∣ sigma 1 (x^e)) :
    (e = 2 ∧ (x = 113 ∨ x = 131 ∨ x = 137)) ∨ (e = 4 ∧ (x = 109 ∨ x = 113 ∨ x = 137)) := by
  rw [sigma_one_apply_prime_pow hx] at h₃ h₅
  have table : ∀ x ∈ [109,113,131,137], ∀ e ∈ [1,2,3,4,5],
      ¬3 ∣ (∑ i ∈ range (e+1), x^i) → ¬5 ∣ (∑ i ∈ range (e+1), x^i) →
      (e = 2 ∧ (x = 113 ∨ x = 131 ∨ x = 137)) ∨
      (e = 4 ∧ (x = 109 ∨ x = 113 ∨ x = 137)) := by decide +kernel
  exact table x (by simpa using opt) e (by simp; omega) h₃ h₅

private lemma power_lower {x b c e d f : ℕ} (xl : 109 ≤ x) (hb : 2 ≤ b) (hc : d ≤ c) (he : f ≤ e)
    (hn : core x b c e * 127 * 127 * 127 < 10^21) : core 109 2 d f * 127 * 127 * 127 < 10^21 := by
  have cmp : core 109 2 d f ≤ core x b c e := by
    apply le_trans _ (Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd hb hc he))
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xl f)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cmp))) hn

private lemma classify {x c e : ℕ} (hx : x.Prime) (xl : 97 ≤ x)
    (opt : x = 109 ∨ x = 113 ∨ x = 131 ∨ x = 137) (hc : 2 ≤ c) (he : 1 ≤ e)
    (hn : core x 2 c e * 127 * 127 * 127 < 10^21)
    (h₃ : ¬3 ∣ sigma 1 (core x 2 c e)) (h₅ : ¬5 ∣ sigma 1 (core x 2 c e)) :
    Certified (core x 2 c e) (sigma 1 (core x 2 c e)) := by
  rw [sigma_prefix hx xl] at h₃ h₅ ⊢
  have lo : 109 ≤ x := by omega
  have eu : e ≤ 5 := by
    by_contra! ge
    exact (by decide : ¬core 109 2 2 6 * 127 * 127 * 127 < 10^21)
      (power_lower lo le_rfl hc ge hn)
  have eh := prime_cases hx opt he eu (fun h => h₃ (dvd_mul_of_dvd_right h _))
    (fun h => h₅ (dvd_mul_of_dvd_right h _))
  have cu : c ≤ 7 := by
    by_contra! ge
    exact (by decide : ¬core 109 2 8 2 * 127 * 127 * 127 < 10^21)
      (power_lower lo le_rfl ge (by omega : 2 ≤ e) hn)
  have ch : c = 2 ∨ c = 6 := by
    have bad : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 7 ∨ c = 2 ∨ c = 6 := by omega
    rcases bad with rfl|rfl|rfl|rfl|hh
    · rw [sig11_3] at h₃
      exact False.elim (h₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _))
    · rw [sig11_4] at h₅
      exact False.elim (h₅ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _))
    · rw [sig11_5] at h₃
      exact False.elim (h₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _))
    · rw [sig11_7] at h₃
      exact False.elim (h₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _))
    · exact hh
  rw [sig5_2, sigma_one_apply_prime_pow hx]
  rcases ch with rfl|rfl
  · rw [sig11_2]
    rcases eh with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl|rfl⟩
    · exact x113_2_2
    · exact x131_2_2
    · exact x137_2_2
    · exact x109_2_4
    · exact x113_2_4
    · exact x137_2_4
  · rw [sig11_6]
    rcases eh with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,_⟩
    · exact x113_6_2
    · exact x131_6_2
    · exact x137_6_2
    · exact False.elim ((by decide : ¬core 109 2 6 4 * 127 * 127 * 127 < 10^21)
        (power_lower lo le_rfl le_rfl le_rfl hn))

private lemma gaps {x b c e p q r i j k t : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (bound : 2 ≤ c → Options x b ∧ 127 ≤ p)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient)
    (hn : core x b c e * p^i * q^j * r^k < 10^21) (hg : t = 2 ∨ t = 7 ∨ t = 22)
    (h : sigma 1 (core x b c e) * sigma 1 (p^i) * sigma 1 (q^j) * sigma 1 (r^k) =
      2 * (core x b c e * p^i * q^j * r^k) + t) : False := by
  have cut {v : ℕ} (hv : v = 3 ∨ v = 5) (hd : v ∣ core x b c e)
      (hs : v ∣ sigma 1 (core x b c e)) : False := by
    have h₁ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs
      (sigma 1 (p^i))) (sigma 1 (q^j))) (sigma 1 (r^k))
    have h₂ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hd (p^i)) (q^j)) (r^k)) 2
    rw [h] at h₁
    have := (Nat.dvd_add_iff_right h₂).mpr h₁
    rcases hv with rfl | rfl <;> omega
  have h₃ : 3 ∣ core x b c e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _
  have h₅ : 5 ∣ core x b c e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : b ≠ 0)) _) _) _
  have bad₃ := cut (Or.inl rfl) h₃
  have bad₅ := cut (Or.inr rfl) h₅
  have hc' : 2 ≤ c := by
    by_contra! h₁
    rw [sigma_prefix hx xl,show c = 1 by omega,sig11_1] at bad₃
    exact bad₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  obtain ⟨⟨opts,bb⟩,pl⟩ := bound hc'
  have hb' : b = 2 := by
    by_cases hl : 127 ≤ x
    · exact bb hl
    by_cases h₄ : 4 ≤ b
    · have h₁ := prefix_bound hx xl hp xp (q := q^j) (r := r^k)
        (lt_of_lt_of_le (by omega) (Nat.le_self_pow hj.ne' _))
        (lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' _)) hi hd h₄ hc' he
      rw [sig5_4,sig11_2,pow_one,sigma_prime hx,core,pow_one] at h₁
      rcases (by omega : x = 109 ∨ x = 113) with rfl|rfl <;> omega
    by_contra h₁
    rw [sigma_prefix hx xl,show b = 3 by omega,sig5_3] at bad₃
    exact bad₃ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _)
  subst b
  have hh := lower_size xl hi hj hk pq qr hn le_rfl le_rfl le_rfl pl
  exact small_tail (classify hx xl opts hc' he hh bad₃ bad₅) hi hj hk hp hq hr op oq or' pl pq qr hn hg h

private lemma exclude {x b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (bound : 2 ≤ c → Options x b ∧ 127 ≤ p)
    (hn : core x b c e * p^i * q^j * r^k < 10^21)
    (hw : (core x b c e * p^i * q^j * r^k).Weird)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cp := prefix_coprime xl hp (by omega) b c e
  have cq := (prefix_coprime xl hq (by omega) b c e).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := ((prefix_coprime xl hr (by omega) b c e).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core x b c e * p^i * q^j
  have ab : m*r^k < ∑ u ∈ (m*r^k).properDivisors, u := hw.1
  obtain ⟨t, ht, hs⟩ : ∃ t, 0 < t ∧ sigma 1 (m*r^k) = 2*(m*r^k)+t := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact ⟨(∑ u ∈ (m*r^k).properDivisors, u) - m*r^k, by omega, by omega⟩
  have eq := hs
  rw [isMultiplicative_sigma.map_mul_of_coprime (cr.symm.pow_right k)] at eq
  have mp : 0 < m := by
    unfold m core
    have := hp.pos
    have := hq.pos
    positivity
  have ms := deficient_bound hd (dvd_mul_right m (r^k))
    (lt_mul_of_one_lt_right mp (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r)))
  have hu : 9*t ≤ 8*(m*r^k) := by
    have upper := Nat.mul_le_mul ms.le (upper_one hr 90 (by omega) k)
    change sigma 1 m * (90 * sigma 1 (r^k)) ≤ 2 * m * (91 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq, upper, Nat.zero_le (m*r^k)]
  rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
    isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i)] at eq
  have hrep : Represents (m*r^k) t := by
    by_cases hl : 23 ≤ t
    · exact cover_large hb hc he hi hj hk hx hp hq hr xl xp pq qr bound hn hd hl hs eq hu
    have hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 22 := by
      by_contra! bad
      exact gaps hb hc he hi hj hk hx hp hq hr op oq or' xl xp pq qr bound hd hn (by omega) eq
    have hm := prefix_dvd (x := x) hb hc (Nat.zero_le e)
    rw [show core x 2 1 0 = 2475 by unfold core; rw [pow_zero]; rfl] at hm
    exact small (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hm _) _) _)
      (by omega) hg
  obtain ⟨s,ds,st⟩ := hrep
  apply represented_excess hw hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩

private lemma first_primes {x : ℕ} (hx : x.Prime) (xl : 85 ≤ x) :
    x = 89 ∨ x = 101 ∨ x = 103 ∨ x = 107 ∨ x = 97 ∨ x = 109 ∨ x = 113 ∨
      x = 127 ∨ x = 131 ∨ x = 137 ∨ 139 ≤ x := by
  by_cases hh : 139 ≤ x
  · omega
  have table : ∀ z : Fin 139, 85 ≤ z.val → z.val.Prime →
      z.val = 89 ∨ z.val = 101 ∨ z.val = 103 ∨ z.val = 107 ∨ z.val = 97 ∨ z.val = 109 ∨
      z.val = 113 ∨ z.val = 127 ∨ z.val = 131 ∨ z.val = 137 ∨ 139 ≤ z.val := by decide +kernel
  exact table ⟨x,by omega⟩ xl hx

private lemma next_prime {x b c e p q r i j k : ℕ}
    (hb : 2 ≤ b) (hc : 2 ≤ c) (he : 1 ≤ e) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (xl : 97 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : ∀ u ∈ (core x b c e * p^i * q^j * r^k).properDivisors, u.Deficient)
    (h : x = 97 ∨ x = 109 ∨ x = 113 ∨ 127 ≤ x) : 127 ≤ p := by
  have h₁ := prefix_bound hx xl hp xp (q := q^j) (r := r^k)
    (lt_of_lt_of_le (by omega) (Nat.le_self_pow hj.ne' _))
    (lt_of_lt_of_le (by omega) (Nat.le_self_pow hk.ne' _)) hi hd hb hc he
  rw [sig5_2,sig11_2,pow_one,sigma_prime hx,core,pow_one] at h₁
  rcases h with rfl|rfl|rfl|h <;> omega

end Cutoff85

open Cutoff85

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro tails xs ys h hpair
  obtain ⟨t89,t101,t103,t107,more,t127,rest,t97⟩ := tails
  obtain ⟨slot,hy,hl⟩ := h
  rcases ys with _ | ⟨⟨x,e⟩,ys⟩
  · simp at hl
  have hlen : ys.length = 3 := by simpa using hl
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,rfl⟩ := List.length_eq_three.mp hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨xl,xl',hx,ox,he,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩ := hy
  obtain ⟨⟨a,u⟩,xs,ha,s₁,rfl⟩ := List.forall₂_cons_left_iff.mp slot
  obtain ⟨⟨f,b⟩,xs,hb,s₂,rfl⟩ := List.forall₂_cons_left_iff.mp s₁
  obtain ⟨⟨g,c⟩,xs,hc,s₃,rfl⟩ := List.forall₂_cons_left_iff.mp s₂
  obtain rfl := List.forall₂_nil_left_iff.mp s₃
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = f := hb.2.1
  obtain rfl : 11 = g := hc.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  have hb' : 2 ≤ b := hb.2.2.1
  have hc' : 1 ≤ c := hc.2.2.1
  intro n hn hw hdef
  rcases first_primes hx xl with rfl|rfl|rfl|rfl|remaining
  · apply t89 [(3,2),(5,b),(11,c),(89,e)] [(p,i),(q,j),(r,k)] _ hpair hn hw hdef
    exact ⟨.cons ha (.cons hb (.cons hc (.cons ⟨hx,rfl,he,by simp⟩ .nil))),
      ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
  · apply t101 [(3,2),(5,b),(11,c),(101,e)] [(p,i),(q,j),(r,k)] _ hpair hn hw hdef
    exact ⟨.cons ha (.cons hb (.cons hc (.cons ⟨hx,rfl,he,by simp⟩ .nil))),
      ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
  · apply t103 [(3,2),(5,b),(11,c),(103,e)] [(p,i),(q,j),(r,k)] _ hpair hn hw hdef
    exact ⟨.cons ha (.cons hb (.cons hc (.cons ⟨hx,rfl,he,by simp⟩ .nil))),
      ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
  · apply t107 [(3,2),(5,b),(11,c),(107,e)] [(p,i),(q,j),(r,k)] _ hpair hn hw hdef
    exact ⟨.cons ha (.cons hb (.cons hc (.cons ⟨hx,rfl,he,by simp⟩ .nil))),
      ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
  have low : 97 ≤ x := by omega
  have hn' : n = core x b c e * p ^ i * q ^ j * r ^ k := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rfl
  have dh := hdef
  rw [hn'] at dh
  have close : (2 ≤ c → Options x b ∧ 127 ≤ p) → False := by
    intro bound
    rw [hn'] at hn hw
    exact exclude hb' hc' he hi hj hk hx hp hq hr op oq or' low (by omega) (by omega)
      (by omega) bound hn hw dh
  by_cases cl : 2 ≤ c
  · have pl := next_prime hb' cl he hi hj hk hx hp low (by omega) (by omega) (by omega) dh
      (by omega)
    by_cases n97 : x = 97
    · subst x
      apply t97 [(3,2),(5,b),(11,c),(97,e)] [(p,i),(q,j),(r,k)] _ hpair hn hw hdef
      exact ⟨.cons ha (.cons hb (.cons ⟨hc.1,rfl,cl,by simp⟩ (.cons ⟨hx,rfl,he,by simp⟩ .nil))),
        ⟨pl,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
    by_cases high : 127 ≤ x
    · by_cases big : 3 ≤ b
      · apply more [(3,2),(5,b),(11,c)] [(x,e),(p,i),(q,j),(r,k)] _ hpair hn hw hdef
        exact ⟨.cons ha (.cons ⟨hb.1,rfl,big,by simp⟩ (.cons ⟨hc.1,rfl,cl,by simp⟩ .nil)),
          ⟨high,xl',hx,ox,he,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
      obtain rfl : b = 2 := by omega
      by_cases n127 : x = 127
      · subst x
        apply t127 [(3,2),(5,2),(11,c),(127,e)] [(p,i),(q,j),(r,k)] _ hpair hn hw hdef
        exact ⟨.cons ha (.cons ⟨hb.1,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨hc.1,rfl,cl,by simp⟩
          (.cons ⟨hx,rfl,he,by simp⟩ .nil))),
          ⟨xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
      by_cases large : 139 ≤ x
      · apply rest [(3,2),(5,2),(11,c)] [(x,e),(p,i),(q,j),(r,k)] _ hpair hn hw hdef
        exact ⟨.cons ha (.cons ⟨hb.1,rfl,le_rfl,fun _ => rfl⟩ (.cons ⟨hc.1,rfl,cl,by simp⟩ .nil)),
          ⟨large,xl',hx,ox,he,xp,pl',hp,op,hi,pq,ql,hq,oq,hj,qr,rl,hr,or',hk,hnil⟩,rfl⟩
      exact close (fun _ => ⟨⟨by omega, fun _ => rfl⟩,pl⟩)
    exact close (fun _ => ⟨⟨by omega,by omega⟩,pl⟩)
  exact close (fun h => False.elim (cl h))
