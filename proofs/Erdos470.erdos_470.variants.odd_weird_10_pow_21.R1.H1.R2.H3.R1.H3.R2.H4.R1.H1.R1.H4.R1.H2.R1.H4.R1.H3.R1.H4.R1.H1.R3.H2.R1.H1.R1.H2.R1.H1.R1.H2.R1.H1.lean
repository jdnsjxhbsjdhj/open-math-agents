import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel

/-
The divisor sums of 2475 give an interval starting at 23 with only
2, 7 and 22 missing below. At these gaps neither 3 nor 5 can divide
the divisor sum. An abundant proper divisor excludes larger powers
of 5, and AM–GM forces all four free primes to occur exactly once.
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

private def core (b c e : ℕ) := 9 * 5^b * 11^c * 73^e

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
  apply (by decide : Nat.Prime 73).coprime_iff_not_dvd.mp
  exact ((show Nat.Coprime 73 9 by decide).mul_right
    ((show Nat.Coprime 73 5 by decide).pow_right b) |>.mul_right
      ((show Nat.Coprime 73 11 by decide).pow_right c))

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

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 73 < p) (b c e : ℕ) :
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
    13 * sigma 1 (5^b) * sigma 1 (11^c) * sigma 1 (73^e) := by
  have hs : sigma 1 9 = 13 :=
    (sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 3)).trans (by decide)
  have hb := sigma_mul ((by decide : Nat.Coprime 9 5).pow_right b) hs rfl
  have hc := sigma_mul (((by decide : Nat.Coprime 9 11).mul_left
    ((by decide : Nat.Coprime 5 11).pow_left b)).pow_right c) hb rfl
  exact sigma_mul ((((by decide : Nat.Coprime 9 73).mul_left
    ((by decide : Nat.Coprime 5 73).pow_left b)).mul_left
      ((by decide : Nat.Coprime 11 73).pow_left c)).pow_right e) hc rfl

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

private lemma sigma_min : sigma 1 (core 2 2 1) = 3966326 := by
  rw [sigma_prefix,sig5_2,sig11_2,sigma_one_apply_prime_pow (by decide : Nat.Prime 73)]
  decide

private lemma minimum {b c e : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e)
    (h : ¬3 ∣ sigma 1 (core b c e)) (h5 : ¬5 ∣ sigma 1 (core b c e))
    (h4 : core 4 2 1 ∣ core b c e → sigma 1 (core 4 2 1) < 2*core 4 2 1) :
    b=2 ∧ (c=2 ∨ 5 ≤ c) ∧ (e=1 ∨ 3 ≤ e) := by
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
  have e₂ : e ≠ 2 := by
    intro he'
    apply h
    rw [he',sigma_one_apply_prime_pow (by decide : Nat.Prime 73)]
    exact dvd_mul_of_dvd_right (by decide) _
  have b₄ : b < 4 := by
    by_contra! ge
    have no := h4 (prefix_dvd ge (by omega) he)
    rw [sigma_prefix,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),sig11_2,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 73)] at no
    exact absurd no (by decide)
  omega

private lemma lower {b c e u v w : ℕ} (hb : u ≤ b) (hc : v ≤ c) (he : w ≤ e) :
    core u v w ≤ core b c e := Nat.le_of_dvd (by unfold core; positivity) (prefix_dvd hb hc he)

private lemma mean_bound {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 75 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 2 2 1*x*p*q) < 2*(core 2 2 1*x*p*q)) : 465 ≤ x ∧ 1395^4 ≤ x*p*q*r := by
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
  change 3966326*(x+1)*(p+1)*(q+1) < 2*(1987425*x*p*q) at hd
  have h : 465*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 1395^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 1395 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 1394*1394*1394 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬1395^3 ≤ 1394*1394*1394) (ht.trans hl)
  have xl' : 465 ≤ x := Nat.le_of_mul_le_mul_right
    (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (h.trans_eq (by ring : x*p*q=x*(p*q))))
    (Nat.mul_pos hp.pos hq.pos)
  exact ⟨xl',Nat.mul_le_mul ht hr⟩

private lemma force {x p q r b d e f i j k : ℕ}
    (hb : b = 2) (hd : d = 2 ∨ 5 ≤ d) (he : e = 1 ∨ 3 ≤ e)
    (xl : 465 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hl : 1395^4 ≤ x*p*q*r) (hn : core b d e*x^f*p^i*q^j*r^k < 10^21) :
    b = 2 ∧ d = 2 ∧ e = 1 ∧ f = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  have small : core b d e * 1395^4 * 465^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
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
  have base : core b d e * 1395^4 < 10^21 := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) small
  have hd' : d=2 := by
    rcases hd with h|h
    · exact h
    exfalso
    exact (by decide : ¬core 2 5 1 * 1395^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb.ge h el)) base)
  have he' : e=1 := by
    rcases he with h|h
    · exact h
    exfalso
    exact (by decide : ¬core 2 2 3 * 1395^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb.ge dl h)) base)
  have hz : f-1+(i-1)+(j-1)+(k-1) = 0 := by
    by_contra! ge
    exact (by decide : ¬core 2 2 1 * 1395^4 * 465 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (lower hb.ge dl el))
        (Nat.le_self_pow ge 465)) small)
  omega

private lemma clean {p : ℕ} (hp : p.Prime) (hl : 465 ≤ p) :
    Nat.Coprime p 614889782588491410 := by
  apply hp.coprime_iff_not_dvd.mpr
  change ¬p ∣ 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47
  intro h
  have drop (a b : ℕ) (small : b < 465) (pos : 0 < b) (h : p ∣ a*b) : p ∣ a :=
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

private def start (i : Fin 712) : ℕ :=
  [0,0,0,67721195593,68684600731,0,0,0,
   62340455491,72663333949,0,9458092537,64705746907,48959689045,0,0,
   24366859555,0,20814288031,0,0,0,6987754759,25589296897,
   19786181347,0,69216132031,31120434073,0,40235002261,0,35942784817,
   92755814947,72296786125,94881872191,0,13905185419,91383691045,3008124583,0,
   0,0,0,90299548345,93719748139,0,18682725703,47757226129,
   38786161555,0,0,0,93097562539,64014222949,0,0,
   0,99522131869,0,97597720537,0,0,38205273751,0,
   43258787347,0,68630186431,0,2325270427,120813265189,0,88358929441,
   0,75268150141,46101479695,0,0,0,131208027607,113684744785,
   0,46837034893,0,0,0,0,570828247,128580683905,
   109026782275,2898715453,0,0,0,0,0,0,
   0,131486687725,0,131563219465,0,100737448261,144827417719,59140890337,
   68844038803,0,0,18245698873,8717820715,3913855573,0,125934728977,
   0,0,158047791247,0,0,145862705125,149734932439,0,
   0,144780523933,58383869119,160006230361,134826439675,0,0,0,
   80881319347,76602435373,0,7472494537,0,0,0,0,
   116796787123,110858338141,0,6579169465,0,151226629525,82989175,152570662225,
   0,0,113874310159,0,165119209051,0,0,76920301057,
   117408717619,0,0,0,60707427931,86811075157,0,64992981169,
   0,0,133838955487,37357078153,138917409451,0,176354820247,62998004833,
   0,206642428285,0,0,0,98665261909,87337564903,0,
   97565481187,189343231885,207590307871,120425656489,0,68921736997,0,166933331137,
   0,0,90125436511,0,114966906811,0,0,0,
   106078847779,0,223704905407,0,0,0,159159274039,222496587553,
   0,7443526717,81702936463,0,0,0,0,145530810577,
   182462582803,196118066509,0,120079776361,2763551563,109328309029,215396706775,0,
   26106110227,0,9909466783,211009824217,0,255423616117,201468958471,0,
   0,0,0,234383204617,26736344731,0,0,0,
   207910588675,54332284093,74503162351,0,0,0,0,7311045265,
   0,19399579789,190170205279,116029134505,60626341147,0,94791805975,111978209857,
   0,0,0,172076773849,0,19730561269,224376474535,0,
   138175640419,76475561677,123630801967,0,0,0,0,119061518497,
   285499367731,0,0,0,0,94118558389,0,88210635601,
   277450759699,0,30298420543,0,31545524971,105386714725,71319285223,192214665217,
   0,0,53645621599,150472165657,213977231179,0,0,0,
   0,108116421997,0,122471121673,0,87475202053,0,0,
   260485394515,105683843197,0,0,0,0,167138257831,0,
   311276004979,0,250161497695,188187054889,0,70013183365,0,0,
   10261063027,26242145437,0,0,140003693563,238953907573,134172041383,181800831217,
   0,23623338061,0,285474730057,0,0,216281777479,0,
   116103935011,0,0,4976212153,251102751307,262221821461,275284810903,0,
   0,120018610669,160673302303,176233824937,0,106449692101,201870014599,0,
   505747843,0,228282960271,0,163039458187,345657842293,0,60149279665,
   268924561699,0,63245868607,0,270881642347,0,0,277732967137,
   0,0,0,126151523065,0,0,0,331661738641,
   65418426547,0,0,0,0,194141198821,93092749927,0,
   315928622083,262367303101,0,0,0,0,265321219063,59388024049,
   0,0,221500835359,356741461513,72596806123,331347920965,0,0,
   0,293388227677,306496560415,0,49752756667,402260837269,354754894327,0,
   0,49899609133,0,126972264361,101398826491,0,0,382928835841,
   307978401475,0,0,305936359705,183887288635,0,37501473799,0,
   306548065987,33526703341,0,0,0,368014663813,415127663863,0,
   0,0,11131201999,0,53275941403,339852162709,0,0,
   231996520963,93966796813,0,0,333386349691,366468525061,0,18647064769,
   0,0,70250274751,70922708377,0,0,0,422955389809,
   0,129355927693,0,108110228809,260866405483,237226288933,0,0,
   160346295955,0,283453131103,361479083257,0,211188921973,0,68706880465,
   92327075683,0,96563771743,109996136233,0,0,0,36196486273,
   144034361347,294471479293,123498753823,0,0,218361489877,224905864711,0,
   0,303598551757,206078592175,0,128153443963,0,389753900839,71786051041,
   312838210339,37847593981,0,428617331449,215887701403,47121276757,7610705863,0,
   0,0,467194854223,262665679657,0,0,253903493911,141203098177,
   0,0,60292590991,89491502809,197361061483,0,0,0,
   0,333169147405,0,0,0,76653933637,0,302584618657,
   0,215111721085,0,0,431422563643,0,102973306855,171197964241,
   64137085651,53658940333,0,286814571625,0,0,0,0,
   204999704467,282310494589,470689238335,0,0,113339937973,44494200151,202461660721,
   434868704995,0,0,0,0,232453037413,0,118735766881,
   0,0,178946415871,0,0,0,197810796439,526120322449,
   0,0,5746891279,6298760617,542699895547,0,142589635063,0,
   261252860035,61245008989,0,0,318579306091,132304323061,0,0,
   250905073555,181511572909,0,429257153161,0,0,500114812231,289917693985,
   151339825555,0,14856294415,0,0,0,0,257056254289,
   356546685955,557059874893,0,0,110514805099,515724973669,181381454599,16107980929,
   0,363399790909,0,0,528417737851,0,334139225383,436876628017,
   90788575795,0,0,0,374757215275,0,138811400935,0,
   0,85545490813,504911032111,127020999289,0,584834664565,0,0,
   287435805859,0,0,448752587113,0,473372196613,0,0,
   311222366899,0,594963439663,0,342882764155,0,212565440023,0,
   0,44887890157,364621843135,137655883849,0,0,527764431127,0,
   503975812051,556475970397,0,0,0,103319792341,365264022727,0,
   596949909091,139133644525,0,577800913129,0,17912947621,51925214311,203363571457,
   453107068051,0,0,573028223449,0,375565500469,0,0,
   0,251491617229,553306298191,0,0,0,0,0,
   0,202233758653,327283446415,368029989241,632209820491,0,0,440603011729,
   0,405880538317,0,0,541610468827,0,350795527879,0,
   593496772003,653131973821,137345238223,0,0,331145919061,0,241279340017,
   0,0,99399012511,0,40897161451,66066726757,0,185612530465][i.val]!

private def screen (x z : ℕ) : Bool :=
  decide (z < x^3 ∨ 10^21 ≤ 1987425*x*z ∨ ¬Nat.Coprime (x*z) 614889782588491410) ||
    (List.range 1675).all (fun j =>
      let p := 469+6*j
      !decide (p ∣ z) || !decide (2*3966326*(x+1)*(p+1) ∣ 1987425*x*z+1))

private def row (x u : ℕ) : Bool :=
  let b := 3966326*(x+1)
  let a := 1987425*x+34*b
  let c := 1+34*b
  let m := 36*b
  !decide (Nat.gcd a m ∣ c) ||
    (decide (Nat.Coprime m a ∧ u < m ∧ m ∣ a*u+c) &&
      (List.range 17).all (fun k => screen x (u+m*k)))

private lemma sieve (i : Fin 712) : row (469+6*i.val) (start i) = true := by
  revert i
  decide +kernel

private lemma split_index {p : ℕ} (pl : 465 ≤ p) (pu : p < 10500) (hp : p%6=1) :
    ∃ j : ℕ, 469+6*j=p ∧ j<1675 := by
  exact ⟨(p-469)/6,by omega,by omega⟩

private lemma expansion {p q r : ℕ} (hp : p % 6 = 1) (hq : q % 6 = 1) (hr : r % 6 = 1) :
    ∃ w : ℕ, (p+1)*(q+1)*(r+1) + 72*w = 4*(p*q*r+1) := by
  obtain ⟨a,rfl⟩ : ∃ a, p = 1+6*a := ⟨p/6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q = 1+6*b := ⟨q/6,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, r = 1+6*c := ⟨r/6,by omega⟩
  refine ⟨a*b+a*c+b*c + 9*a*b*c, ?_⟩
  ring

private lemma residue {x z y w b : ℕ} (he : b*y=2*(1987425*x*z)+2)
    (hw : y + 72*w = 4*(z+1)) : 36*b ∣ (1987425*x+34*b)*z+(1+34*b) := by
  apply (Nat.dvd_add_iff_left (dvd_mul_right (36*b) w)).mpr
  exact ⟨z+1,by linarith only [he, congrArg (fun z => b*z) hw]⟩

private lemma lift_mod {a m c u z : ℕ} (hd : m ∣ a*z+c)
    (h : Nat.Coprime m a ∧ u < m ∧ m ∣ a*u+c) : z=u+m*(z/m) := by
  have he : a*z+c ≡ a*u+c [MOD m] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr h.2.2).symm
  have hz : z % m = u := (show z % m = u % m from Nat.ModEq.cancel_left_of_coprime h.1
    (Nat.ModEq.add_right_cancel' c he)).trans (Nat.mod_eq_of_lt h.2.1)
  exact (Nat.mod_add_div z m).symm.trans (by rw [hz])

private lemma sieve_sound {x p z : ℕ} (xl : 465 ≤ x) (xu : x < 4737) (hx : x % 6 = 1)
    (pl : 465 ≤ p) (pu : p < 10500) (hp : p % 6 = 1) (zl : x^3 ≤ z)
    (hn : 1987425*x*z < 10^21) (cp : Nat.Coprime (x*z) 614889782588491410)
    (dz : p ∣ z) (ds : 2*3966326*(x+1)*(p+1) ∣ 1987425*x*z+1)
    (hd : 36*(3966326*(x+1)) ∣ (1987425*x+34*(3966326*(x+1)))*z+(1+34*(3966326*(x+1)))) :
    False := by
  let i : Fin 712 := ⟨(x-469)/6,by omega⟩
  have xi : 469+6*i.val = x := by unfold i; simp only; omega
  obtain ⟨j,pj,hj⟩ := split_index pl pu hp
  have h := sieve i
  rw [xi] at h
  let b := 3966326*(x+1)
  let m := 36*b
  let a := 1987425*x+34*b
  let c := 1+34*b
  have dg : Nat.gcd a m ∣ c := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a m) z)).mpr (dvd_trans (Nat.gcd_dvd_right a m) hd)
  simp only [row, Bool.or_eq_true, Bool.not_eq_true',decide_eq_false_iff_not,
    Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨room,all⟩ := h.resolve_left (not_not.mpr dg)
  let k := z/m
  have hz : z = start i + m*k := lift_mod hd room
  have hk : k < 17 := by
    by_contra! ge
    have mm : 36*(3966326*466) ≤ m := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have low : 36*(3966326*466)*17 ≤ z := (Nat.mul_le_mul mm ge).trans
      ((Nat.le_add_left _ (start i)).trans hz.ge)
    exact (by decide : ¬1987425*465*(36*(3966326*466)*17) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ xl) low) hn)
  have ok : screen x z = true := hz.symm ▸ List.all_eq_true.mp all k (List.mem_range.mpr hk)
  rw [screen, Bool.or_eq_true,decide_eq_true_eq] at ok
  have test := ok.resolve_left (fun h => h.elim (not_lt.mpr zl) (fun t => t.elim (not_le.mpr hn) (fun d => d cp)))
  have hh := List.all_eq_true.mp test j (List.mem_range.mpr hj)
  simp only [pj,dz,ds,decide_true,Bool.not_true,Bool.or_self] at hh
  exact Bool.false_ne_true hh

private lemma six {x : ℕ} (hx : x.Prime) (xl : 75 ≤ x) (h : (x+1)%3=2) : x%6=1 := by
  have := hx.eq_two_or_odd
  omega

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 75 ≤ a) (hh : ¬3 ∣ a+1) :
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
    (3966326*a*b*c*d)%3=2 := by
  rw [Nat.mul_mod _ d, Nat.mul_mod _ c, Nat.mul_mod _ b, Nat.mul_mod _ a, ha,hb,hc,hd]

private lemma forbidden {x p q r t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 465 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : 1987425*x*p*q*r < 10^21)
    (ht : t = 2 ∨ t = 7 ∨ t = 22)
    (eq : 3966326*(x+1)*(p+1)*(q+1)*(r+1) = 2*(1987425*x*p*q*r)+t) : False := by
  have h₃ : 3 ∣ 1987425*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 1987425) _) _) _) _
  have even : 2 ∣ 3966326*(x+1)*(p+1)*(q+1)*(r+1) := by
    apply dvd_mul_of_dvd_right
    have := hr.eq_two_or_odd
    omega
  have bad : ¬3 ∣ 3966326*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  have sm : (3966326*(x+1)*(p+1)*(q+1)*(r+1))%3 = 2 :=
    mod_prod mx mp mq mr
  have tt := small_gap eq ht h₃ even sm
  rw [tt] at eq
  have xu : x < 4737 := by
    by_contra! ge
    exact (by decide : ¬1987425*4737*4737*4737*4737 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ge) (by omega)) (by omega)) (by omega)) hn)
  have pu : p < 10500 := by
    by_contra! ge
    exact (by decide : ¬1987425*465*10500*10500*10500 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ xl) ge) (by omega)) (by omega)) hn)
  have hp₆ := six hp (by omega) mp
  obtain ⟨w,hw⟩ := expansion hp₆ (six hq (by omega) mq) (six hr (by omega) mr)
  have eq' : (3966326*(x+1))*((p+1)*(q+1)*(r+1)) = 2*(1987425*x*(p*q*r))+2 := by
    simpa only [← mul_assoc] using eq
  have even_q : 2 ∣ q+1 := by have := hq.eq_two_or_odd; omega
  have even_r : 2 ∣ r+1 := by have := hr.eq_two_or_odd; omega
  have dv : 2*3966326*(x+1)*(p+1) ∣ 1987425*x*(p*q*r)+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [mul_add 2 _ 1, mul_one, ← eq',show 2*(2*3966326*(x+1)*(p+1)) =
      3966326*(x+1)*((p+1)*(2*2)) by ring,mul_assoc (p+1)]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul (dvd_refl _) (Nat.mul_dvd_mul even_q even_r))
  have cp := (clean hx xl).mul_left (((clean hp (by omega)).mul_left (clean hq (by omega))).mul_left
    (clean hr (by omega)))
  have zl : x^3 ≤ p*q*r := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul xp.le (by omega)) (by omega)
  exact sieve_sound xl xu (six hx (by omega) mx) (by omega) pu hp₆ zl
    (by simpa only [← mul_assoc] using hn) cp (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) dv
    (residue eq' hw)

private lemma exclude {b d e x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 75 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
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
  have lm : 180675 ≤ core b d e := lower hb hd he
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬180675*75*75*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 14000000000 := by
    by_contra! ge
    exact (by decide : ¬180675*75*75*75*14000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 10000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := ((ge.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
    have rr := (((ge.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬180675*10000*10000*10000*10000 < 10^21)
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
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := force bb dd ee xl' xp pq qr hf hi hj hk bound hn
  rw [pow_one,pow_one,pow_one,pow_one,sigma_min,sigma_prime hx,sigma_prime hp,
    sigma_prime hq,sigma_prime hr] at eq
  simp only [pow_one] at hn
  exact forbidden hx hp hq hr xl' xp pq qr hn gaps eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  obtain rfl : 73 = y := hd.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) hn hw hdef
