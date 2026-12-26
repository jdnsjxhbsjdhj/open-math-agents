import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Credit: @para1lel

/-
The divisor sums of 2475 give an interval starting at 23 with only
2, 7 and 22 missing below. At these gaps neither 3 nor 5 can divide
the divisor sum. An abundant proper divisor excludes larger powers
of 5, and AM–GM permits at most one additional square.
For a repeated prime the Euclidean algorithm excludes both even gaps.
For each possible first prime the product of the three others must
lie in a short arithmetic progression, found by expanding the products
of the primes and their successors modulo 72. For each term check
divisibility by the second prime and by its successor.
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

private def core (b c e : ℕ) := 9 * 5^b * 11^c * 97^e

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
  apply (by decide : Nat.Prime 97).coprime_iff_not_dvd.mp
  exact ((show Nat.Coprime 97 9 by decide).mul_right
    ((show Nat.Coprime 97 5 by decide).pow_right b) |>.mul_right
      ((show Nat.Coprime 97 11 by decide).pow_right c))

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

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 97 < p) (b c e : ℕ) :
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
    13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (97^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  exact sigma_mul ((((by decide : Nat.Coprime 9 97).mul_left
    ((by decide : Nat.Coprime 5 97).pow_left b)).mul_left
      ((by decide : Nat.Coprime 11 97).pow_left c)).pow_right e) hc rfl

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

private lemma sigma_min : sigma 1 (core 2 2 1) = 5252702 := by
  rw [sigma_prefix,sig5_2,sig11_2,sigma_one_apply_prime_pow (by decide : Nat.Prime 97)]
  decide

private lemma minimum {b c e : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (h : ¬3 ∣ sigma 1 (core b c e)) (h5 : ¬5 ∣ sigma 1 (core b c e))
    (h4 : core 4 2 1 ∣ core b c e → sigma 1 (core 4 2 1) < 2*core 4 2 1) :
    b=2 ∧ (c=2 ∨ 6 ≤ c) ∧ (e=1 ∨ 3 ≤ e) := by
  rw [sigma_prefix] at h h5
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
  have c₄ : c ≠ 4 := by
    intro hc'
    apply h5
    rw [hc',sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  have c₅ : c ≠ 5 := by
    intro hc'
    apply h
    rw [hc',sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
  have e₂ : e ≠ 2 := by
    intro he'
    apply h
    rw [he',sigma_one_apply_prime_pow (by decide : Nat.Prime 97)]
    exact dvd_mul_of_dvd_right (by decide) _
  have b₄ : b < 4 := by
    by_contra! ge
    have no := h4 (prefix_dvd ge (by omega) he)
    rw [sigma_prefix,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),sig11_2,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 97)] at no
    exact absurd no (by decide)
  omega

private lemma lower {b c e u v w : ℕ} (hb : u ≤ b) (hc : v ≤ c) (he : w ≤ e) :
    core u v w ≤ core b c e := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd hb hc he)

private lemma mean_bound {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 99 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 2 2 1*x*p*q) < 2*(core 2 2 1*x*p*q)) : 181 ≤ x ∧ 543^4 ≤ x*p*q*r := by
  have cx := prefix_coprime hx (by omega) 2 2 1
  have cp := (prefix_coprime hp (by omega) 2 2 1).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 2 2 1).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_min] at hd
  change 5252702*(x+1)*(p+1)*(q+1) < 2*(2640825*x*p*q) at hd
  have h : 181*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 543^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 543 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 542*542*542 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬543^3 ≤ 542*542*542) (ht.trans hl)
  have xl' : 181 ≤ x := Nat.le_of_mul_le_mul_right
    (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (h.trans_eq (by ring : x*p*q=x*(p*q))))
    (Nat.mul_pos hp.pos hq.pos)
  exact ⟨xl',Nat.mul_le_mul ht hr⟩

private lemma force {x p q r b d e f i j k : ℕ}
    (hb : b = 2) (hd : d = 2 ∨ 6 ≤ d) (he : e = 1 ∨ 3 ≤ e)
    (xl : 181 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 543^4 ≤ x*p*q*r) (hn : core b d e*x^f*p^i*q^j*r^k < 10^21) :
    b = 2 ∧ d = 2 ∧ e = 1 ∧ f+i+j+k ≤ 5 := by
  have small : core b d e * 543^4 * 181^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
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
  have dl : 2 ≤ d := by omega
  have el : 1 ≤ e := by omega
  have base : core b d e * 543^4 < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) small
  have hd' : d=2 := by
    rcases hd with h|h
    · exact h
    exfalso
    exact (by decide : ¬core 2 6 1 * 543^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb.ge h el)) base)
  have he' : e=1 := by
    rcases he with h|h
    · exact h
    exfalso
    exact (by decide : ¬core 2 2 3 * 543^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb.ge dl h)) base)
  have hz : f-1+(i-1)+(j-1)+(k-1) < 2 := by
    by_contra! ge
    exact (by decide : ¬core 2 2 1 * 543^4 * 181^2 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (lower hb.ge dl el))
        (Nat.pow_le_pow_right (by decide : 0 < 181) ge)) small)
  omega

private lemma clean {p : ℕ} (hp : p.Prime) (hl : 181 ≤ p) :
    Nat.Coprime p 614889782588491410 := by
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47
  intro h
  have drop (a b : ℕ) (small : b < 181) (pos : 0 < b) (h : p ∣ a*b) : p ∣ a :=
    (hp.dvd_mul.mp h).resolve_right (Nat.not_dvd_of_pos_of_lt pos (small.trans_le hl))
  have h := drop _ 47 (by decide) (by decide) h
  have h := drop _ 43 (by decide) (by decide) h
  have h := drop _ 41 (by decide) (by decide) h
  have h := drop _ 37 (by decide) (by decide) h
  have h := drop _ 31 (by decide) (by decide) h
  have h := drop _ 29 (by decide) (by decide) h
  have h := drop _ 23 (by decide) (by decide) h
  have h := drop _ 19 (by decide) (by decide) h
  have h := drop _ 17 (by decide) (by decide) h
  have h := drop _ 13 (by decide) (by decide) h
  have h := drop _ 11 (by decide) (by decide) h
  have h := drop _ 7 (by decide) (by decide) h
  have h := drop _ 5 (by decide) (by decide) h
  have h := drop _ 3 (by decide) (by decide) h
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h

private def start (i : Fin 706) : ℕ :=
  [15222021979,7452864277,0,0,33399379267,21481992109,0,31183416169,
   0,10201761445,0,0,11017124563,0,726565087,50869402393,
   37565644075,32010362677,0,1768030513,0,0,41620856191,0,
   0,46739706757,53533159831,0,0,7094186461,0,4207648633,
   0,0,0,43324170193,56642589715,0,0,26044483369,
   79137974059,0,51105264871,0,69395811283,12259123645,17584889695,28715913433,
   0,0,0,22075924081,492575299,0,0,0,
   15570424747,52329038053,0,1978701409,100599121219,22216753213,0,0,
   100957261291,0,89388346711,3974677009,0,0,44585488447,70611539689,
   50433200203,0,117566525575,17687698753,0,87979404061,0,42160955929,
   46786900411,76414067221,93072442327,0,5170003555,55585896973,45418127455,0,
   0,0,0,80006146657,21092266963,0,94076071711,43181206777,
   49635961771,0,0,0,9550793491,27327608461,0,0,
   0,40492978501,0,19915689025,0,0,123554089999,0,
   54470257243,0,74733472759,0,86946840451,155950255885,0,1191250441,
   0,170509907653,55640205991,0,5832006163,0,43289391631,79397233081,
   0,98955930037,0,0,0,0,29654331103,116736978793,
   30791599243,167948958277,0,0,146719148131,0,0,0,
   0,193291993717,0,76364381425,0,135530536429,86867579119,179430209737,
   42887919547,0,0,169060485025,129279592723,140096023549,0,34620329209,
   0,0,53702674807,0,0,131781292141,211106813551,0,
   0,133130525029,208156923703,125511427201,69252036163,0,0,0,
   228282477211,81405570037,0,125301156913,0,0,0,0,
   107545314283,189214773733,0,172573712161,0,230879601949,116403786511,43072312249,
   0,0,174860595991,0,0,0,0,257320570345,
   59273327899,0,0,0,139606034755,163921229053,0,237172124569,
   0,0,35839012135,146729839345,89795072179,0,94051459231,133791681097,
   0,163248733861,0,0,0,57394498429,27840943183,0,
   15081679819,23398435093,264287638231,285109935697,0,209541448141,0,263558178985,
   0,0,127328463751,238355055745,261355898899,0,0,0,
   10848911179,0,123304414375,0,0,0,96560599567,264299335945,
   0,214574963269,287202444631,0,0,0,0,149913377977,
   114419841307,196566581845,0,219178256209,121423279843,67812880045,322253703295,0,
   299000628427,0,47707231015,280454290177,0,233597623069,270916879711,0,
   0,0,0,305690891185,220043571187,0,0,0,
   57646949083,209962814437,218603130439,0,0,0,0,75571160185,
   0,281625401653,247800330343,1871366737,166812574723,0,3052604047,19037879593,
   0,0,0,291054519361,0,255130972477,368774615935,0,
   11489965675,270799160725,360794801623,0,0,17538024397,0,136453608073,
   254657029531,0,0,0,0,87911276797,0,269270742841,
   21978863659,0,373772567815,0,365876810419,81517003693,402759333055,60040122601,
   0,0,891688999,235204388161,47556632899,0,0,0,
   0,258315818101,0,276165527665,0,7594985773,0,0,
   316220183515,44234665861,182330170567,0,0,0,161010582463,0,
   252056207131,0,137623288567,149351840593,0,202567884781,0,414394176169,
   181495594363,231894182725,0,0,182833331299,413490431485,114693040687,334575223513,
   0,405367561813,0,146535082417,0,0,216625795903,0,
   47706068491,0,0,324825070561,235206748099,332057431453,382472761183,0,
   0,283851949237,58506878071,413660988049,0,93124444429,0,0,
   126600676219,0,196009405495,0,88606988563,60912060829,0,99481923481,
   386468681947,0,365975068423,0,133461167347,0,0,438476577481,
   0,0,0,392763835489,0,0,0,107896468345,
   287677360459,0,0,0,275618424595,394979438509,278885103967,0,
   500218021627,23109487237,0,0,0,0,162643255711,432552198745,
   491889275707,0,470177853463,99635102257,49736720419,215786378989,0,0,
   0,452796006757,30643516951,0,177845034163,433445583517,124394380975,0,
   0,428187140533,0,289620137617,95077834147,0,0,306372542185,
   442252570891,24283518757,0,260494101121,538104752035,0,241059396847,0,
   456910553611,154941264085,0,0,0,480664316653,202058608015,0,
   0,0,375202006519,0,399792366739,106200346621,0,0,
   63859909675,260642394709,0,0,259984427155,79341459373,0,0,
   0,0,429095470471,473009875777,0,0,0,150017461465,
   0,231411669877,0,329778388465,92767174723,73766223085,0,0,
   577812716491,0,541070966647,539732675425,0,16802955901,0,426965345593,
   403101218539,0,541875069511,347428296721,0,0,0,491574754921,
   164623135867,302288383333,269617219447,0,0,10693345981,294756701839,0,
   0,62518669621,554487224743,0,409613294275,0,225829526287,435123708361,
   618424909867,62746409317,0,286552867681,624271517203,456065661661,22668659551,0,
   0,0,355865104759,533254864273,0,0,44654997823,238791091753,
   0,0,207736069735,348334851649,509773996339,0,0,0,
   0,216999126517,0,0,0,191272722253,0,39073323145,
   0,388362044197,0,0,359761731571,0,30755208319,644843789497,
   347874104299,644787034261,0,649155579601,0,0,0,0,
   0,307201669861,325540810375,0,0,280298565853,606995748703,467098482073,
   450722805451,0,0,0,0,579264100717,0,492418222921,
   0,0,513237625687,0,0,328641939037,463449631423,243656915065,
   0,0,264786997543,137164889233,568654229443,0,504134707087,0,
   498241228075,520017507973,0,0,686071670419,603787938205,0,0,
   138218215819,401444138005,0,303278367793,0,0,687216446815,620902117897,
   509315258971,0,349277998183,0,0,0,0,213746240569,
   720050066539,165870201205,155255856151,0,57415831651,317997390541,120035993407,183670846057,
   0,147647994757,0,241400744833,538728481555,0,553021683871,697363425817,
   705147824539,0,0,0,384367590643,0,480116298223,0,
   0,116332052581,169881249991,477285230689,0,106759866397,0,0,
   225035637403,0,0,315664630609,0,63637681069,0,90242204713,
   544858169707,0,290128594615,0,214563763075,0,480074899951,0,
   0,268339248757,109334117335,337945546033,0,0,359317379167,0,
   370611652459,267914566789,0,0,0,706229051869,611232555487,0,
   689926793131,260228978293][i.val]!

private def primeBlock (i : ℕ) := ((List.range 32).map (fun j => 181 + 6*(32*i+j))).prod

private def screen (x z : ℕ) : Bool :=
  decide (z < x^3 ∨ 10^21 ≤ 2640825*x*z ∨ ¬Nat.Coprime (x*z) 614889782588491410) ||
    (List.range 67).all (fun i =>
      decide (Nat.gcd z (primeBlock i) < 181) ||
        (List.range 32).all (fun j =>
          let p := 181 + 6*(32*i+j)
          !decide (p ∣ z) || !decide (2*5252702*(x+1)*(p+1) ∣ 2640825*x*z+1)))

private def row (x u : ℕ) : Bool :=
  let b := 5252702*(x+1)
  let a := 2640825*x+34*b
  let c := 1+34*b
  let m := 36*b
  !decide (Nat.gcd a m ∣ c) ||
    (decide (Nat.Coprime m a ∧ u < m ∧ m ∣ a*u+c) &&
      (List.range 61).all (fun k => screen x (u+m*k)))

private lemma sieve (i : Fin 706) : row (181+6*i.val) (start i) = true := by
  revert i
  decide +kernel

private lemma split_index {p : ℕ} (pl : 181 ≤ p) (pu : p < 13000) (hp : p%6=1) :
    ∃ j : ℕ, 181+6*j=p ∧ j<2137 := by
  exact ⟨(p-181)/6,by omega,by omega⟩

private lemma expansion {p q r : ℕ} (hp : p % 6 = 1) (hq : q % 6 = 1) (hr : r % 6 = 1) :
    ∃ w : ℕ, (p+1)*(q+1)*(r+1) + 72*w = 4*(p*q*r+1) := by
  obtain ⟨a,rfl⟩ : ∃ a, p = 1+6*a := ⟨p/6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q = 1+6*b := ⟨q/6,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, r = 1+6*c := ⟨r/6,by omega⟩
  refine ⟨a*b+a*c+b*c + 9*a*b*c, ?_⟩
  ring

private lemma residue {x z y w b : ℕ} (he : b*y=2*(2640825*x*z)+2)
    (hw : y + 72*w = 4*(z+1)) : 36*b ∣ (2640825*x+34*b)*z+(1+34*b) := by
  apply (Nat.dvd_add_iff_left (dvd_mul_right (36*b) w)).mpr
  exact ⟨z+1,by linarith only [he, congrArg (fun z => b*z) hw]⟩

private lemma lift_mod {a m c u z : ℕ} (hd : m ∣ a*z+c)
    (h : Nat.Coprime m a ∧ u < m ∧ m ∣ a*u+c) : z=u+m*(z/m) := by
  have he : a*z+c ≡ a*u+c [MOD m] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr h.2.2).symm
  have hz : z % m = u := (show z % m = u % m from Nat.ModEq.cancel_left_of_coprime h.1
    (Nat.ModEq.add_right_cancel' c he)).trans (Nat.mod_eq_of_lt h.2.1)
  exact (Nat.mod_add_div z m).symm.trans (by rw [hz])

private lemma sieve_sound {x p z : ℕ} (xl : 181 ≤ x) (xu : x < 4412) (hx : x % 6 = 1)
    (pl : 181 ≤ p) (pu : p < 13000) (hp : p % 6 = 1) (zl : x^3 ≤ z)
    (hn : 2640825*x*z < 10^21) (cp : Nat.Coprime (x*z) 614889782588491410)
    (dz : p ∣ z) (ds : 2*5252702*(x+1)*(p+1) ∣ 2640825*x*z+1)
    (hd : 36*(5252702*(x+1)) ∣ (2640825*x+34*(5252702*(x+1)))*z+(1+34*(5252702*(x+1)))) :
    False := by
  let i : Fin 706 := ⟨(x-181)/6,by omega⟩
  have xi : 181+6*i.val = x := by unfold i; simp only; omega
  obtain ⟨j,pj,hj⟩ := split_index pl pu hp
  let m₁ := j/32
  let m₂ := j%32
  have hi : m₁ < 67 := by unfold m₁; omega
  have hj' : m₂ < 32 := Nat.mod_lt j (by decide)
  have pj' : 181 + 6*(32*m₁+m₂) = p := by unfold m₁ m₂; omega
  have dvd : p ∣ primeBlock m₁ := by
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨m₂,List.mem_range.mpr hj',pj'⟩
  have cut := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ((pow_pos (by omega : 0 < x) 3).trans_le zl)) (Nat.dvd_gcd dz dvd)
  have h := sieve i
  rw [xi] at h
  let b := 5252702*(x+1)
  let m := 36*b
  let a := 2640825*x+34*b
  let c := 1+34*b
  have dg : Nat.gcd a m ∣ c := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a m) z)).mpr (dvd_trans (Nat.gcd_dvd_right a m) hd)
  simp only [row, Bool.or_eq_true, Bool.not_eq_true',decide_eq_false_iff_not,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨room,all⟩ := h.resolve_left (not_not.mpr dg)
  let k := z/m
  have hz : z = start i + m*k := lift_mod hd room
  have hk : k < 61 := by
    by_contra! ge
    have mm : 36*(5252702*182) ≤ m := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have low : 36*(5252702*182)*61 ≤ z := (Nat.mul_le_mul mm ge).trans
      ((Nat.le_add_left _ (start i)).trans hz.ge)
    exact (by decide : ¬2640825*181*(36*(5252702*182)*61) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ xl) low) hn)
  have ok : screen x z = true := hz.symm ▸ List.all_eq_true.mp all k (List.mem_range.mpr hk)
  rw [screen, Bool.or_eq_true,decide_eq_true_eq] at ok
  have test := ok.resolve_left (fun h => h.elim (not_lt.mpr zl) (fun t => t.elim (not_le.mpr hn) (fun d => d cp)))
  have hit := List.all_eq_true.mp test m₁ (List.mem_range.mpr hi)
  rw [Bool.or_eq_true,decide_eq_true_eq] at hit
  have hh := List.all_eq_true.mp (hit.resolve_left (not_lt.mpr (pl.trans cut))) m₂
    (List.mem_range.mpr hj')
  simp only [pj',dz,ds,decide_true,Bool.not_true,Bool.or_self] at hh
  exact Bool.false_ne_true hh

private lemma six {x : ℕ} (hx : x.Prime) (xl : 99 ≤ x) (h : (x+1)%3=2) : x%6=1 := by
  have := hx.eq_two_or_odd
  omega

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 99 ≤ a) (hh : ¬3 ∣ a+1) :
    (a+1)%3=2 := by
  have ne : ¬3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h)
  omega

private lemma small_gap {n s t : ℕ} (h : s=2*n+t)
    (ht : t=2 ∨ t=7 ∨ t=22) (dn : 3 ∣ n) (ds : 2 ∣ s)
    (sm : s%3=2) : t=2 := by omega

private lemma not_three {n s t : ℕ} (h : s=2*n+t) (ht : t=2 ∨ t=7 ∨ t=22)
    (dn : 3 ∣ n) : ¬3 ∣ s := by omega

private lemma mod_prod {a b c d : ℕ} (ha : a%3=2) (hb : b%3=2) (hc : c%3=2) (hd : d%3=2) :
    (5252702*a*b*c*d)%3=2 := by
  rw [Nat.mul_mod _ d, Nat.mul_mod _ c, Nat.mul_mod _ b, Nat.mul_mod _ a, ha,hb,hc,hd]

private lemma forbidden {x p q r t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 181 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : 2640825*x*p*q*r < 10^21)
    (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (eq : 5252702*(x+1)*(p+1)*(q+1)*(r+1) = 2*(2640825*x*p*q*r)+t) : False := by
  have h₃ : 3 ∣ 2640825*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 2640825) _) _) _) _
  have even : 2 ∣ 5252702*(x+1)*(p+1)*(q+1)*(r+1) := by
    apply dvd_mul_of_dvd_right
    have := hr.eq_two_or_odd
    omega
  have bad : ¬3 ∣ 5252702*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (5252702*(x+1)*(p+1)*(q+1)*(r+1))%3 = 2 :=
    mod_prod mx mp mq mr
  have tt := small_gap eq ht h₃ even sm
  rw [tt] at eq
  have xu : x < 4412 := by
    by_contra! ge
    exact (by decide : ¬2640825*4412*4412*4412*4412 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ge) (by omega)) (by omega)) (by omega)) hn)
  have pu : p < 13000 := by
    by_contra! ge
    exact (by decide : ¬2640825*181*13000*13000*13000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ xl) ge) (by omega)) (by omega)) hn)
  have hp₆ := six hp (by omega) mp
  obtain ⟨w,hw⟩ := expansion hp₆ (six hq (by omega) mq) (six hr (by omega) mr)
  have eq' : (5252702*(x+1))*((p+1)*(q+1)*(r+1)) = 2*(2640825*x*(p*q*r))+2 := by
    simpa only [← mul_assoc] using eq
  have even_q : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
  have even_r : 2 ∣ r+1 := by have := hr.eq_two_or_odd; omega
  have dv : 2*5252702*(x+1)*(p+1) ∣ 2640825*x*(p*q*r)+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [mul_add 2 _ 1, mul_one, ← eq',show 2*(2*5252702*(x+1)*(p+1)) =
      5252702*(x+1)*((p+1)*(2*2)) by ring,mul_assoc (p+1)]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul even_q even_r))
  have cp := (clean hx xl).mul_left (((clean hp (by omega)).mul_left (clean hq (by omega))).mul_left
    (clean hr (by omega)))
  have zl : x^3 ≤ p*q*r := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul xp.le (by omega)) (by omega)
  exact sieve_sound xl xu (six hx (by omega) mx) (by omega) pu hp₆ zl
    (by simpa only [← mul_assoc] using hn) cp (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dv
    (residue eq' hw)

private def smallmod (M L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | fuel+1,u,v,a,b =>
    decide (0 < b ∧ b + v*L < M) ||
      smallmod M L fuel v (u%v) b ((a+M-(u/v*b)%M)%M)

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

private def simple (a b t : ℕ) := smallmod b (10^21/a) 28 b a 0 t

private lemma simple_sound {a b z t : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : a*z < 10^21)
    (hd : b ∣ a*z+t) (h : simple a b t = true) : False := by
  have hz : z ≤ 10^21/a := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hn.le)
  have hu : b ∣ b*z + 0 := by rw [add_zero]; exact dvd_mul_right _ _
  exact smallmod_sound hb hz _ _ _ _ _ hu hd h

private lemma square_sieve : (List.range 1304).all (fun i =>
    let x := 185+6*i
    let a := 2640825*x^2
    let b := 2*5252702*(x*x+x+1)
    decide (5 ∣ x) || (simple a b 1 && simple a b 11)) = true := by
  decide +kernel

private lemma prime_ne_five {x : ℕ} (hx : x.Prime) (xl : 181 ≤ x) : ¬5 ∣ x := by
  intro d
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hx).mp d
  omega

private lemma repeated {x p q r t : ℕ} (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 181 ≤ x) (pl : 181 ≤ p) (ql : 181 ≤ q) (rl : 181 ≤ r)
    (hn : 2640825*x^2*p*q*r < 10^21) (ht : t=2 ∨ t=7 ∨ t=22)
    (he : 5252702*sigma 1 (x^2)*sigma 1 p*sigma 1 q*sigma 1 r = 2*(2640825*x^2*p*q*r)+t) :
    False := by
  rw [sigma_prime hp,sigma_prime hq,sigma_prime hr] at he
  have op : 2 ∣ p+1 := by have := hp.eq_two_or_odd; omega
  have oq : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
  have even := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right op (5252702*sigma 1 (x^2))) (q+1)) (r+1)
  rw [he] at even
  have sx : sigma 1 (x^2) = x*x+x+1 := by
    rw [sigma_one_apply_prime_pow hx]
    simp only [sum_range_succ,range_zero,sum_empty,pow_zero,pow_one]
    ring
  have d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide : 3 ∣ 2640825) (x^2)) p) q) r
  have bad := not_three he ht d
  rw [sx] at he bad
  have xm : x%6=5 := by
    have no3 : ¬3 ∣ x := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hx).mp h
      omega
    have := hx.eq_two_or_odd
    by_contra! ne
    have xm : x%3=1 := by omega
    have ds : 3 ∣ x*x+x+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (x*x),Nat.mul_mod x x,xm]
    exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right ds _) _) _) _)
  have xu : x < 8000 := by
    by_contra! ge
    exact (by decide : ¬2640825*8000^2*181*181*181 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ge _)) pl) ql) rl) hn)
  obtain ⟨j,hj,ex⟩ : ∃ j, j < 1304 ∧ 185+6*j=x := ⟨(x-185)/6,by omega,by omega⟩
  have test := List.all_eq_true.mp square_sieve j (List.mem_range.mpr hj)
  simp only [ex,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at test
  have pass := test.resolve_left (prime_ne_five hx xl)
  have dv := dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (dvd_refl (5252702*(x*x+x+1))) op) oq) (r+1)
  rw [he,show 5252702*(x*x+x+1)*2*2 = 2*(2*5252702*(x*x+x+1)) by ring] at dv
  have hn' : 2640825*x^2*(p*q*r) < 10^21 := by simpa only [← mul_assoc] using hn
  have xt := hx.pos
  rcases (show t=2 ∨ t=22 by omega) with rfl|rfl
  · rw [show 2*(2640825*x^2*p*q*r)+2 = 2*(2640825*x^2*(p*q*r)+1) by ring] at dv
    exact simple_sound (by positivity) (by positivity) hn'
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv) pass.1
  · rw [show 2*(2640825*x^2*p*q*r)+22 = 2*(2640825*x^2*(p*q*r)+11) by ring] at dv
    exact simple_sound (by positivity) (by positivity) hn'
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv) pass.2

private lemma exclude {b d e x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 99 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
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
  have lm : 240075 ≤ core b d e := lower hb hd he
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬240075*99*99*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 5000000000 := by
    by_contra! ge
    exact (by decide : ¬240075*99*99*99*5000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 10000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := ((ge.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
    have rr := (((ge.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬240075*10000*10000*10000*10000 < 10^21)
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
  have ds₅ : 5 ∣ core b d e := dvd_trans (by decide : 5 ∣ 2475) dv
  have test4 (h4 : core 4 2 1 ∣ core b d e) : sigma 1 (core 4 2 1) < 2*core 4 2 1 := by
    have dv₄ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h4 (x^f)) (p^i)) (q^j)) (r^k)
    exact deficient_bound hdef dv₄ (lt_of_lt_of_le (by decide) (Nat.mul_le_mul mq lr))
  obtain ⟨bb,dd,ee⟩ := minimum hb hd he (nd ds (by omega)) (nd ds₅ (by omega)) test4
  have sd : core 2 2 1 ∣ core b d e := prefix_dvd hb (by omega) he
  have sm : core 2 2 1*x*p*q ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul sd (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have dl := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' sm)
      (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  obtain ⟨xl',bound⟩ := mean_bound hx hp hq xl xp pq qr dl
  obtain ⟨rfl,rfl,rfl,deg⟩ := force bb dd ee xl' xp pq qr hf hi hj hk bound hn
  rw [sigma_min] at eq
  change 2640825*x^f*p^i*q^j*r^k < 10^21 at hn
  change 5252702*sigma 1 (x^f)*sigma 1 (p^i)*sigma 1 (q^j)*sigma 1 (r^k) =
    2*(2640825*x^f*p^i*q^j*r^k)+t at eq
  have cases : (f=1 ∧ i=1 ∧ j=1 ∧ k=1) ∨ (f=2 ∧ i=1 ∧ j=1 ∧ k=1) ∨
      (f=1 ∧ i=2 ∧ j=1 ∧ k=1) ∨ (f=1 ∧ i=1 ∧ j=2 ∧ k=1) ∨ (f=1 ∧ i=1 ∧ j=1 ∧ k=2) := by omega
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    simp only [pow_one] at hn eq
  · rw [sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at eq
    exact forbidden hx hp hq hr xl' xp pq qr hn gaps eq
  · exact repeated hx hp hq hr xl' (by omega) (by omega) (by omega) hn gaps eq
  · exact repeated hp hx hq hr (by omega) xl' (by omega) (by omega)
      (by convert hn using 1; ring) gaps (by convert eq using 1 <;> ring)
  · exact repeated hq hx hp hr (by omega) xl' (by omega) (by omega)
      (by convert hn using 1; ring) gaps (by convert eq using 1 <;> ring)
  · exact repeated hr hx hp hq (by omega) xl' (by omega) (by omega)
      (by convert hn using 1; ring) gaps (by convert eq using 1 <;> ring)

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  obtain rfl : 97 = y := hd.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) hn hw hdef
