import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Credit: @para1lel

/-
After 5175 the only small gaps left in the sums of divisors are 2, 7,
11 and 22. They are all prime to 3 and 37. Thus the exponents at 23 and
47 must be at least two. The size cutoff then forces the exponent at 47
to be at most three. At exponent two, 37 divides the divisor sum, since
47² + 47 + 1 = 37 · 61. At exponent three, 3 divides it.
-/

namespace Prefix47

open Finset ArithmeticFunction

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 104) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [9], [1,9], [], [3,9], [1,3,9], [5,9], [15],
    [1,15], [3,5,9], [3,15], [1,3,15], [5,15], [1,5,15], [], [23], [1,23], [25], [1,25], [1,3,23],
    [3,25], [1,3,25], [5,25], [1,5,25], [9,23], [1,9,23], [9,25], [1,9,25], [1,3,9,23], [3,9,25],
    [15,23], [1,15,23], [15,25], [1,15,25], [1,3,15,23], [3,15,25], [1,3,15,25], [45], [1,45],
    [9,15,23], [3,45], [1,3,45], [5,45], [1,5,45], [1,3,23,25], [3,5,45], [9,45], [1,9,45],
    [3,5,23,25], [3,9,45], [1,3,9,45], [5,9,45], [15,45], [1,15,45], [3,5,9,45], [3,15,45],
    [1,3,15,45], [5,15,45], [1,5,15,45], [1,3,15,23,25], [23,45], [1,23,45], [25,45], [1,25,45],
    [1,3,23,45], [3,25,45], [1,3,25,45], [5,25,45], [1,5,25,45], [9,23,45], [1,9,23,45], [9,25,45],
    [1,9,25,45], [1,3,9,23,45], [3,9,25,45], [15,23,45], [1,15,23,45], [15,25,45], [1,15,25,45],
    [1,3,15,23,45], [3,15,25,45], [1,3,15,25,45], [5,15,25,45], [1,5,15,25,45], [9,15,23,45],
    [23,25,45], [1,23,25,45], [1,9,15,25,45], [3,23,25,45], [1,3,23,25,45], [5,23,25,45],
    [1,5,23,25,45], [1,5,9,15,25,45], [3,5,23,25,45], [9,23,25,45], [1,9,23,25,45]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 5175 ∧ d ≤ 45) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 104, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 5175 ∧ d ≤ 45) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 104 := ⟨t, by omega⟩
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

private lemma base_cover : Covers 5175 1725 := by
  have h : Limited 5175 45 103 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 69 (by decide)
  have h := extend h 75 (by decide)
  have h := extend h 115 (by decide)
  have h := extend h 207 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 345 (by decide)
  have h := extend h 575 (by decide)
  have h := extend h 1035 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 5175 ∣ m) (ht : t ≤ 103) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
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
  ∀ t : ℕ, ∃ d, d ≤ 45 ∧ d % p = t % p ∧ Represents m d

private lemma digits_five : Digits 5 207 := by
  let f : Fin 5 → List ℕ := fun i =>
    [[], [1], [3,9], [3], [1,3]][i.val]!
  have h : ∀ i : Fin 5, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 207) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 5 = i.val := by decide +kernel
  intro t
  let i : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma digits_twenty_three : Digits 23 225 := by
  let f : Fin 23 → List ℕ := fun i =>
    [[], [1], [25], [3], [1,3], [5], [1,5], [5,25], [3,5], [9], [1,9], [9,25], [3,9], [1,3,9], [5,9],
    [15], [1,15], [3,5,9], [3,15], [1,3,15], [5,15], [1,5,15], [45]][i.val]!
  have h : ∀ i : Fin 23, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 45 ∧ (f i).sum % 23 = i.val := by decide +kernel
  intro t
  let i : Fin 23 := ⟨t % 23, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hn,hd,hl,he⟩ := h i
  refine ⟨_,hl,he,(f i).toFinset,fun d hd' => hd d (List.mem_toFinset.mp hd'),?_⟩
  change (f i).toFinset.sum id = _
  rw [List.sum_toFinset id hn, List.map_id]

private lemma scale_initial {m hi p v : ℕ} (h : Covers m hi) (hp : 0 < p)
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 45 ≤ hi) (e : ℕ) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 5175 ∣ m)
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
    have step {w : ℕ} (hw : w ≤ u) (hg : w ≠ 2 ∧ w ≠ 7 ∧ w ≠ 11 ∧ w ≠ 22) :
        Represents (m*p^e) w := by
      by_cases low : 23 ≤ w
      · exact ih w low (hw.trans high)
      exact small (dvd_mul_of_dvd_left hm _) (by omega) hg
    by_cases hg : u ≠ 2 ∧ u ≠ 7 ∧ u ≠ 11 ∧ u ≠ 22
    · rw [← ht]
      exact combine hp (dvd_mul_right _ _) hm' (h d ld (by omega)) (step le_rfl hg)
    · have he : d+p+p*(u-1) = t := by
        rw [Nat.mul_sub, mul_one]
        have : p ≤ p*u := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← he]
      exact combine hp (dvd_mul_right _ _) hm' (h (d+p) (by omega) (by omega))
        (step (Nat.sub_le _ _) (by omega))

private def Good (m : ℕ) := 5175 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 23) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c d e : ℕ) := 9*5^b*23^c*37^d*47^e

private lemma cp37 (b c : ℕ) : Nat.Coprime 37 (9*5^b*23^c) :=
  (((by decide : Nat.Coprime 37 9).mul_right
    ((by decide : Nat.Coprime 37 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 37 23).pow_right c))

private lemma cp47 (b c d : ℕ) : Nat.Coprime 47 (9*5^b*23^c*37^d) :=
  ((((by decide : Nat.Coprime 47 9).mul_right
    ((by decide : Nat.Coprime 47 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 47 23).pow_right c)).mul_right
    ((by decide : Nat.Coprime 47 37).pow_right d))

private lemma prefix_good {b c : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (d e : ℕ) :
    Good (core b c d e) := by
  have h₁ := scale_initial base_cover (by decide : 0 < 5) digits_five (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 23) digits_twenty_three
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*23+45 ≤ 1725) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have hm : 5175 * 5^(b-2) * 23^(c-1) = 9 * 5^b * 23^c := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₂₃ : 23^c = 23^1*23^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    rw [h₅,h₂₃]; ring
  rw [hm] at h₂
  have hd : 5175 ∣ 9*5^b*23^c := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have good : Good (9 * 5^b * 23^c) := ⟨hd,_,h₂,by rw [← hm]; ring⟩
  have hl := Nat.le_of_dvd (by positivity) hd
  have g := good.mul (by decide) (cp37 b c) (by omega) d
  have hl' := Nat.le_of_dvd (by positivity) g.1
  exact g.mul (by decide) (cp47 b c d) (by omega) e

private lemma lower {b c d e u v : ℕ} (hb : 2 ≤ b) (hc : u ≤ c) (hd : 1 ≤ d) (he : v ≤ e) :
    9*5^2*23^u*37*47^v ≤ core b c d e :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hb))
    (Nat.pow_le_pow_right (by decide) hc)) (Nat.le_self_pow (by omega : d ≠ 0) 37))
    (Nat.pow_le_pow_right (by decide) he)

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 47 < p) (b c d e : ℕ) :
    p.Coprime (core b c d e) := by
  apply hp.coprime_iff_not_dvd.mpr
  unfold core
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (hp.dvd_of_dvd_pow h)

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

private lemma exceptional {b c d e : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hn : core b c d e * 103 * 103 * 103 * 103 < 10^21) :
    3 ∣ sigma 1 (core b c d e) ∨ 37 ∣ sigma 1 (core b c d e) := by
  have sig47 : sigma 1 (47^e) ∣ sigma 1 (core b c d e) := by
    unfold core
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp47 b c d).symm.pow_right e)]
    exact dvd_mul_left _ _
  by_cases c1 : c = 1
  · left
    have sm : sigma 1 (23^1) = 24 :=
      (sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 23)).trans (by decide)
    subst c
    have cp : (9*5^b).Coprime (23^1) := ((by decide : Nat.Coprime 9 23).mul_left
      ((by decide : Nat.Coprime 5 23).pow_left b)).pow_right 1
    unfold core
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp47 b 1 d).symm.pow_right e),
      isMultiplicative_sigma.map_mul_of_coprime ((cp37 b 1).symm.pow_right d),
      isMultiplicative_sigma.map_mul_of_coprime cp,sm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _) _
  have eu : e ≤ 3 := by
    by_contra! ge
    have low := lower hb (by omega : 2 ≤ c) hd ge
    linarith only [low,hn]
  rcases (by omega : e=1 ∨ e=2 ∨ e=3) with rfl|rfl|rfl
  · left
    refine dvd_trans ?_ sig47
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 47)]
    decide
  · right
    refine dvd_trans ?_ sig47
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 47)]
    decide
  · left
    refine dvd_trans ?_ sig47
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 47)]
    decide

private lemma exclude {b c d e x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 103 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hn : core b c d e * x^f * p^i * q^j * r^k < 10^21)
    (hw : (core b c d e * x^f * p^i * q^j * r^k).Weird)
    (hdef : ∀ u ∈ (core b c d e * x^f * p^i * q^j * r^k).properDivisors, u.Deficient) : False := by
  have cx := prefix_coprime hx (by omega) b c d e
  have cp := (prefix_coprime hp (by omega) b c d e).mul_right
    (((Nat.coprime_primes hp hx).mpr xp.ne').pow_right f)
  have cq := ((prefix_coprime hq (by omega) b c d e).mul_right
    (((Nat.coprime_primes hq hx).mpr (xp.trans pq).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hq hp).mpr pq.ne').pow_right i)
  have cr := (((prefix_coprime hr (by omega) b c d e).mul_right
    (((Nat.coprime_primes hr hx).mpr (xp.trans (pq.trans qr)).ne').pow_right f)).mul_right
    (((Nat.coprime_primes hr hp).mpr (pq.trans qr).ne').pow_right i)).mul_right
    (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right j)
  let m := core b c d e * x^f * p^i * q^j
  have lx := xl.trans (Nat.le_self_pow hf.ne' x)
  have lp := (xl.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
  have lq := ((xl.trans xp.le).trans pq.le).trans (Nat.le_self_pow hj.ne' q)
  have lr := (((xl.trans xp.le).trans pq.le).trans qr.le).trans (Nat.le_self_pow hk.ne' r)
  have lm : 8999325 ≤ core b c d e := lower hb hc hd he
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬8999325*103*103*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 1000000000 := by
    by_contra! ge
    exact (by decide : ¬8999325*103*103*103*1000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have gx := (prefix_good hb hc d e).mul hx cx (by omega) f
  have gp := gx.mul hp cp (by omega) i
  have gq := gp.mul hq cq (by omega) j
  have gr : Good (m*r^k) := gq.mul hr cr (by omega) k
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
    have upper := Nat.mul_le_mul ms.le (upper_one hr 90 (by omega) k)
    change sigma 1 m * (90 * sigma 1 (r^k)) ≤ 2 * m * (91 * r^k) at upper
    change sigma 1 m * sigma 1 (r^k) = 2*(m*r^k)+t at eq
    linarith only [eq,upper,Nat.zero_le (m*r^k)]
  have hrep : Represents (m*r^k) t := by
    by_cases hl : 23 ≤ t
    · obtain ⟨_,hi',cover,hhi⟩ := gr
      exact cover t hl (by omega)
    have smalln : core b c d e * 103 * 103 * 103 * 103 < 10^21 := lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ lx) lp) lq) lr) hn
    have split := exceptional hb hc hd he smalln
    have hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22 := by
      have dv {z : ℕ} (ha : z ∣ core b c d e) (hsig : z ∣ sigma 1 (core b c d e)) : z ∣ t := by
        have ha' : z ∣ 2*(m*r^k) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _) _) _) _
        apply (Nat.dvd_add_iff_right ha').mpr
        rw [← eq,isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right j),
          isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right i),
          isMultiplicative_sigma.map_mul_of_coprime (cx.symm.pow_right f)]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsig _) _) _) _
      rcases split with h|h
      · have ha : 3 ∣ core b c d e := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _
        have := dv ha h
        omega
      · have ha : 37 ∣ core b c d e := dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self 37 (by omega : d ≠ 0)) _) _
        have := dv ha h
        omega
    exact small gr.1 (by omega) hg
  obtain ⟨s,ds,st⟩ := hrep
  apply represented_excess hw hs _ st
  intro u h
  have ul : u ≤ t := by
    rw [← st]
    exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
  exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩

end Prefix47

open Prefix47

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  obtain ⟨⟨z,e⟩,xs,he,s₅,rfl⟩ := List.forall₂_cons_left_iff.mp s₄
  obtain rfl := List.forall₂_nil_left_iff.mp s₅
  obtain rfl : 3 = a := ha.2.1
  obtain rfl : 5 = v := hb.2.1
  obtain rfl : 23 = w := hc.2.1
  obtain rfl : 37 = y := hd.2.1
  obtain rfl : 47 = z := he.2.1
  obtain rfl : 2 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d e * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 he.2.2.1 hf hi hj hk hx hp hq hr xl
    (by omega) (by omega) (by omega) hn hw hdef
