import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @para1lel

/-
After lifting divisor subset sums the only gaps are 2,7,11,22. These
are prime to 3 and 31, forcing 5⁴ and 41². Deficiency for the minimal
prefix times the first three primes gives xpq ≥ 237³ by AM–GM.
Weighting the x term twice gives 4x²pq ≥ 316⁴, excluding all repeated
free primes. The product of the four free primes lies in a short
arithmetic progression modulo eight times the prefix divisor sum.
-/

namespace FourPrimes

open Finset ArithmeticFunction

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton,
    add_comm]

private def Limited (m cap hi : ℕ) : Prop :=
  ∀ t : ℕ, 23 ≤ t → t ≤ hi →
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ m ∧ d ≤ cap) ∧ ∑ d ∈ s, d = t

private def seed (i : Fin 126) : List ℕ :=
  [[], [1], [], [3], [1,3], [5], [1,5], [], [3,5], [1,3,5], [1,9], [], [3,9], [1,3,9], [5,9], [1,5,9],
    [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [], [3,5,15], [1,3,5,15], [1,9,15], [1,25],
    [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15], [1,5,25], [3,5,9,15], [1,3,5,9,15], [1,3,5,25],
    [1,9,25], [5,31], [3,9,25], [1,3,9,25], [5,9,25], [1,5,9,25], [1,15,25], [3,5,9,25], [1,3,5,9,25],
    [1,3,15,25], [5,15,25], [1,5,15,25], [1,15,31], [3,5,15,25], [1,3,5,15,25], [1,9,15,25], [5,15,31],
    [3,9,15,25], [1,3,9,15,25], [5,9,15,25], [1,5,9,15,25], [1,9,15,31], [3,5,9,15,25],
    [1,3,5,9,15,25], [1,3,9,15,31], [5,9,15,31], [1,5,9,15,31], [1,5,25,31], [3,5,9,15,31],
    [1,3,5,9,15,31], [1,3,5,25,31], [1,9,25,31], [1,25,41], [3,9,25,31], [1,3,9,25,31], [5,9,25,31],
    [1,5,9,25,31], [1,15,25,31], [3,5,9,25,31], [1,3,5,9,25,31], [1,3,15,25,31], [5,15,25,31],
    [1,5,15,25,31], [3,9,25,41], [3,5,15,25,31], [1,3,5,15,25,31], [1,9,15,25,31], [1,15,25,41],
    [3,9,15,25,31], [1,3,9,15,25,31], [5,9,15,25,31], [1,5,9,15,25,31], [1,5,15,25,41],
    [3,5,9,15,25,31], [1,3,5,9,15,25,31], [1,3,5,15,25,41], [1,9,15,25,41], [5,15,31,41],
    [3,9,15,25,41], [1,3,9,15,25,41], [5,9,15,25,41], [1,5,9,15,25,41], [1,9,15,31,41],
    [3,5,9,15,25,41], [1,3,5,9,15,25,41], [1,3,9,15,31,41], [5,9,15,31,41], [1,5,9,15,31,41],
    [1,5,25,31,41], [3,5,9,15,31,41], [1,3,5,9,15,31,41], [1,3,5,25,31,41], [1,9,25,31,41],
    [3,5,9,15,31,45], [3,9,25,31,41], [1,3,9,25,31,41], [5,9,25,31,41], [1,5,9,25,31,41],
    [1,15,25,31,41], [3,5,9,25,31,41], [1,3,5,9,25,31,41], [1,3,15,25,31,41], [5,15,25,31,41],
    [1,5,15,25,31,41], [1,3,5,9,25,31,45], [3,5,15,25,31,41], [1,3,5,15,25,31,41], [1,9,15,25,31,41],
    [3,9,25,41,45], [3,9,15,25,31,41], [1,3,9,15,25,31,41]][i.val]!

private lemma seed_cover (t : ℕ) (ht : t ≤ 125) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
    ∃ s : Finset ℕ, (∀ d ∈ s, d ∣ 285975 ∧ d ≤ 45) ∧ ∑ d ∈ s, d = t := by
  have check : ∀ i : Fin 126, (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 11 ∧ i.val ≠ 22) →
      (seed i).Nodup ∧ (∀ d ∈ seed i, d ∣ 285975 ∧ d ≤ 45) ∧ (seed i).sum = i.val := by
    decide +kernel
  let i : Fin 126 := ⟨t, by omega⟩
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

private lemma base_cover : Covers 285975 95325 := by
  have h : Limited 285975 45 125 := fun t hl hu => seed_cover t hu (by omega)
  have h := extend h 75 (by decide)
  have h := extend h 93 (by decide)
  have h := extend h 123 (by decide)
  have h := extend h 155 (by decide)
  have h := extend h 205 (by decide)
  have h := extend h 225 (by decide)
  have h := extend h 279 (by decide)
  have h := extend h 369 (by decide)
  have h := extend h 465 (by decide)
  have h := extend h 615 (by decide)
  have h := extend h 775 (by decide)
  have h := extend h 1025 (by decide)
  have h := extend h 1271 (by decide)
  have h := extend h 1395 (by decide)
  have h := extend h 1845 (by decide)
  have h := extend h 2325 (by decide)
  have h := extend h 3075 (by decide)
  have h := extend h 3813 (by decide)
  have h := extend h 6355 (by decide)
  have h := extend h 6975 (by decide)
  have h := extend h 9225 (by decide)
  have h := extend h 11439 (by decide)
  have h := extend h 19065 (by decide)
  have h := extend h 31775 (by decide)
  intro t hl hu
  obtain ⟨s, hd, hs⟩ := h t hl (le_trans hu (by decide))
  exact ⟨s, fun d hds => (hd d hds).1, hs⟩

private lemma Represents.lift {m n t : ℕ} (ht : Represents m t) (hd : m ∣ n) :
    Represents n t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, fun d hds => (hs d hds).trans hd, he⟩

private lemma small {m t : ℕ} (hm : 285975 ∣ m) (ht : t ≤ 125) (hg : t ≠ 2 ∧ t ≠ 7 ∧ t ≠ 11 ∧ t ≠ 22) :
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

private lemma digits31 : Digits 31 225 := by
  let f : Fin 31 → List ℕ := fun i =>
    [[], [1], [1,3,5,9,15], [3], [1,3], [5], [1,5], [1,3,9,25], [3,5], [1,3,5], [1,9], [3,5,9,25], [3,9],
    [1,3,9], [5,9], [1,5,9], [1,15], [3,5,9], [1,3,5,9], [1,3,15], [5,15], [1,5,15], [1,3,9,15,25],
    [3,5,15], [1,3,5,15], [1,9,15], [1,25], [3,9,15], [1,3,9,15], [5,9,15], [1,5,9,15]][i.val]!
  have h : ∀ i : Fin 31, (f i).Nodup ∧ (∀ d ∈ f i, d ∣ 225) ∧
      (f i).sum ≤ 77 ∧ (f i).sum % 31 = i.val := by decide +kernel
  intro t
  let i : Fin 31 := ⟨t % 31, Nat.mod_lt _ (by decide)⟩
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
    (hd : Digits p v) (hv : v ∣ m) (hvp : ¬ p ∣ v) (hl : 23*p + 77 ≤ hi) (e : ℕ) :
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

private lemma scale {m hi p : ℕ} (h : Covers m hi) (hm : 285975 ∣ m)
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

private def Good (m : ℕ) := 285975 ∣ m ∧ ∃ hi, Covers m hi ∧ 3 * hi = m

private lemma Good.mul {m p : ℕ} (h : Good m) (hp : p.Prime) (cp : p.Coprime m)
    (hl : 3*(2*p + 23) ≤ m) (e : ℕ) : Good (m*p^e) := by
  obtain ⟨hm,hi,h,he⟩ := h
  refine ⟨dvd_mul_of_dvd_left hm _, hi*p^e,
    scale h hm hp.pos (hp.coprime_iff_not_dvd.mp cp) (by omega) e, ?_⟩
  rw [← mul_assoc, he]

private def core (b c d : ℕ) := 81*5^b*31^c*41^d

private lemma cp41 (b c : ℕ) : Nat.Coprime 41 (81*5^b*31^c) :=
  (((by decide : Nat.Coprime 41 81).mul_right
    ((by decide : Nat.Coprime 41 5).pow_right b)).mul_right
    ((by decide : Nat.Coprime 41 31).pow_right c))

private lemma prefix_good {b c d : ℕ} (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Good (core b c d) := by
  have h₀ := scale_initial base_cover (by decide : 0 < 3) digits3 (by decide)
    (by decide) (by decide) 2
  have h₁ := scale_initial h₀ (by decide : 0 < 5) digits5 (by decide) (by decide)
    (by decide) (b-2)
  have h₂ := scale_initial h₁ (by decide : 0 < 31) digits31
    (dvd_mul_of_dvd_left (by decide) _) (by decide)
    (le_trans (by decide : 23*31+77 ≤ 95325*3^2) (Nat.le_mul_of_pos_right _ (by positivity))) (c-1)
  have h₃ := scale_initial h₂ (by decide : 0 < 41) digits41
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) (by decide)
    (le_trans (by decide : 23*41+77 ≤ 95325*3^2)
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity)))) (d-1)
  have hm : 285975 * 3^2 * 5^(b-2) * 31^(c-1) * 41^(d-1) = core b c d := by
    have h₅ : 5^b = 5^2*5^(b-2) := by rw [← pow_add, Nat.add_sub_of_le hb]
    have h₂₉ : 31^c = 31^1*31^(c-1) := by rw [← pow_add, Nat.add_sub_of_le hc]
    have h₃₁ : 41^d = 41^1*41^(d-1) := by rw [← pow_add, Nat.add_sub_of_le hd]
    rw [core,h₅,h₂₉,h₃₁]; ring
  rw [hm] at h₃
  have div : 285975 ∣ core b c d := by
    rw [← hm]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  exact ⟨div,_,h₃,by rw [← hm]; ring⟩

private lemma prefix_coprime {p : ℕ} (hp : p.Prime) (hl : 41 < p) (b c d : ℕ) :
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
    121*sigma 1 (5^b)*sigma 1 (31^c)*sigma 1 (41^d) := by
  have cp : (81*5^b).Coprime (31^c) := ((by decide : Nat.Coprime 81 31).mul_left
    ((by decide : Nat.Coprime 5 31).pow_left b)).pow_right c
  have sq : sigma 1 81 = 121 :=
    (sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 3)).trans (by decide)
  unfold core
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp41 b c).symm.pow_right d),
    isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime ((by decide : Nat.Coprime 81 5).pow_right b),sq]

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

private lemma pair_mean (a b : ℕ) : 4*(a*b) ≤ (a+b)^2 := by
  rcases le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (d^2)]
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    linarith only [Nat.zero_le (d^2)]

private lemma four_mean (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 16 * ((4*(a*b))*(4*(c*d))) := by ring
    _ ≤ 16 * ((a+b)^2 * (c+d)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair_mean a b) (pair_mean c d))
    _ = (4*((a+b)*(c+d)))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair_mean _ _) _
    _ = _ := by ring

private lemma weighted {x p q : ℕ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q)
    (h : 79*(x*p+x*q+p*q) ≤ x*p*q) : 316^4 ≤ 4*(x*p*q*x) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x^2*(p*q)^3 by positivity)
  linarith only [Nat.pow_le_pow_left h 4,
    Nat.mul_le_mul_left (79^4) (four_mean (p*q) (p*q) (2*x*q) (2*x*p))]

private lemma sigma_min : sigma 1 (core 4 1 2) = 5210407136 := by
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41)]
  decide

private lemma mean_bound {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (xl : 43 ≤ x)
    (xp : x < p) (pq : p < q) (qr : q < r)
    (hd : sigma 1 (core 4 1 2*x*p*q) < 2*(core 4 1 2*x*p*q)) : 
    237^3 ≤ x*p*q ∧ 237 ≤ r ∧ 316^4 ≤ 4*(x*p*q*x) := by
  have cx := prefix_coprime hx (by omega) 4 1 2
  have cp := (prefix_coprime hp (by omega) 4 1 2).mul_right
    ((Nat.coprime_primes hp hx).mpr xp.ne')
  have cq := ((prefix_coprime hq (by omega) 4 1 2).mul_right
    ((Nat.coprime_primes hq hx).mpr (by omega))).mul_right
    ((Nat.coprime_primes hq hp).mpr pq.ne')
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm,
    isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    isMultiplicative_sigma.map_mul_of_coprime cx.symm,
    sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_min] at hd
  change 5210407136*(x+1)*(p+1)*(q+1) < 2*(2638119375*x*p*q) at hd
  have h : 79*(x*p+x*q+p*q) ≤ x*p*q := by
    linarith only [hd,Nat.zero_le (x*p*q),Nat.zero_le x,Nat.zero_le p,Nat.zero_le q]
  have ht : 237^3 ≤ x*p*q := triple_lower hx.pos hp.pos hq.pos h
  have hr : 237 ≤ r := by
    by_contra! ge
    have hl : x*p*q ≤ 236*236*236 := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (by decide : ¬237^3 ≤ 236*236*236) (ht.trans hl)
  exact ⟨ht,hr,weighted hx.pos hp.pos hq.pos h⟩

private lemma force {A x p q r f i j k : ℕ}
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (al : 2638119375 ≤ A)
    (bounds : 237^3 ≤ x*p*q ∧ 237 ≤ r ∧ 316^4 ≤ 4*(x*p*q*x))
    (hn : A*x^f*p^i*q^j*r^k < 10^21) :
    A*237^4 < 10^21 ∧ r < 90527 ∧ f+i+j+k ≤ 4 := by
  obtain ⟨ht,hr,hw⟩ := bounds
  have bound : A*(x*p*q)*r*x^(f-1+(i-1)+(j-1)+(k-1)) < 10^21 := by
    apply lt_of_le_of_lt _ hn
    simp only [pow_add]
    have he : A*x^f*p^i*q^j*r^k = A*(x*p*q)*r*(x^(f-1)*p^(i-1)*q^(j-1)*r^(k-1)) := by
      rw [show x^f = x*x^(f-1) by rw [← pow_succ', Nat.sub_add_cancel hf],
        show p^i = p*p^(i-1) by rw [← pow_succ', Nat.sub_add_cancel hi],
        show q^j = q*q^(j-1) by rw [← pow_succ', Nat.sub_add_cancel hj],
        show r^k = r*r^(k-1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      ring
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_refl _) (Nat.pow_le_pow_left xp.le _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _))
  have xpos : 0 < x := by omega
  have lower := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) bound
  refine ⟨?_,?_,?_⟩
  · rw [show 237^4 = 237^3*237 from by decide, ← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) hr) lower
  · by_contra! ge
    exact (by decide : ¬2638119375*237^3*90527 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al ht) ge) lower)
  · by_contra! ge
    have lo := Nat.le_self_pow (by omega : f-1+(i-1)+(j-1)+(k-1) ≠ 0) x
    have h := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (Nat.mul_le_mul_left _ lo) bound)
      (by decide : 0 < 4)
    rw [show 4*(A*(x*p*q)*r*x) = A*(4*(x*p*q*x))*r by ring] at h
    exact (by decide : ¬2638119375*316^4*237 < 4*10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul al hw) hr) h)

private lemma residues {X : ℕ} (small : 2638119375*X < 10^21) (xm : X%3=1)
    (hd : 41683257088 ∣ 2638119375*X+1) :
    X=70232928721 ∨ X=195282699985 ∨ X=320332471249 := by
  have h := dvd_mul_of_dvd_right hd 13133585455
  rw [show 13133585455*(2638119375*X+1) =
    41683257088*(831220223*X) + (X+13133585455) by ring,
    Nat.dvd_add_right (dvd_mul_right _ _)] at h
  obtain ⟨m,hm⟩ := h
  clear hd
  have hm' : m ≤ 9 := by linarith only [small,hm]
  have mm : m%3=2 := by
    have e := congrArg (fun y : ℕ => y%3) hm
    change (X+13133585455)%3 = (41683257088*m)%3 at e
    rw [Nat.add_mod,Nat.mul_mod,xm] at e
    change (1+1)%3 = (1*(m%3))%3 at e
    rw [one_mul,Nat.mod_mod] at e
    exact e.symm
  clear small xm
  have split : ∀ k : ℕ, k ≤ 9 → k%3=2 → k = 2 ∨ k = 5 ∨ k = 8 := by
    clear hm hm' mm
    omega
  rcases split m hm' mm with rfl | rfl | rfl
  · exact .inl (by linarith only [hm])
  · exact .inr (.inl (by linarith only [hm]))
  · exact .inr (.inr (by linarith only [hm]))

private lemma impossible {X : ℕ} (small : 65952984375*X < 10^21)
    (hd : 1042401657088 ∣ 65952984375*X+1) : False := by
  have h := dvd_mul_of_dvd_right hd 497073807751
  rw [show 497073807751*(65952984375*X+1) =
    1042401657088*(31449970223*X) + (X+497073807751) by ring,
    Nat.dvd_add_right (dvd_mul_right _ _)] at h
  obtain ⟨m,hm⟩ := h
  clear hd
  omega

private lemma prime_excluded {k x p q r : ℕ} (hk : k.Prime)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (ru : r < 90527)
    (hl : k < 43 ∨ 90527 ≤ k) (hd : k ∣ x*p*q*r) : False := by
  simp only [hk.dvd_mul,Nat.prime_dvd_prime_iff_eq hk hx,Nat.prime_dvd_prime_iff_eq hk hp,
    Nat.prime_dvd_prime_iff_eq hk hq,Nat.prime_dvd_prime_iff_eq hk hr] at hd
  omega

private lemma no_product {x p q r : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (ru : r < 90527)
    (sm : 2638119375*(x*p*q*r) < 10^21) (xm : (x*p*q*r)%3=1)
    (hd : 41683257088 ∣ 2638119375*(x*p*q*r)+1) : False := by
  rcases residues sm xm hd with h | h | h
  · exact prime_excluded (by norm_num : Nat.Prime 90527) hx hp hq hr xl xp pq qr ru
      (by decide) (by rw [h]; decide)
  · exact prime_excluded (by decide : Nat.Prime 5) hx hp hq hr xl xp pq qr ru
      (by decide) (by rw [h]; decide)
  · exact prime_excluded (by decide : Nat.Prime 7) hx hp hq hr xl xp pq qr ru
      (by decide) (by rw [h]; decide)

private lemma prefix_cases {b c d : ℕ} (hb : 4 ≤ b) (hc : 1 ≤ c) (hd : 2 ≤ d)
    (sm : core b c d*237^4 < 10^21) (bad : ¬3 ∣ sigma 1 (core b c d)) :
    (core b c d = 2638119375 ∧ sigma 1 (core b c d) = 5210407136) ∨
    (core b c d = 65952984375 ∧ sigma 1 (core b c d) = 130300207136) := by
  have bc : b < 7 := by
    by_contra! ge
    exact (by decide : ¬ core 7 1 2 * 237^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower ge hc hd)) sm)
  have cc : c < 3 := by
    by_contra! ge
    exact (by decide : ¬ core 4 3 2 * 237^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb ge hd)) sm)
  have dc : d < 4 := by
    by_contra! ge
    exact (by decide : ¬ core 4 1 4 * 237^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (lower hb hc ge)) sm)
  have ce : c = 1 := by
    by_contra! ne
    rw [sigma_core,show c = 2 by omega,sigma_one_apply_prime_pow (by decide : Nat.Prime 31)] at bad
    exact bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  have de : d = 2 := by
    by_contra! ne
    rw [sigma_core,show d = 3 by omega,sigma_one_apply_prime_pow (by decide : Nat.Prime 41)] at bad
    exact bad (dvd_mul_of_dvd_right (by decide) _)
  subst c d
  rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 31),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 41)] at bad ⊢
  rcases (show b = 4 ∨ b = 5 ∨ b = 6 by omega) with rfl | rfl | rfl
  · decide
  · exact (bad (by decide)).elim
  · decide

private lemma prime_residue {a : ℕ} (ha : a.Prime) (al : 39 ≤ a) (hh : ¬3 ∣ a+1) :
    (a+1)%3=2 := by
  have ne : ¬3 ∣ a := fun h => (by omega : 3 ≠ a)
    ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ha).mp h)
  omega

private lemma not_three {n s t : ℕ} (h : s=2*n+t) (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22)
    (dn : 3 ∣ n) : ¬3 ∣ s := by omega

private lemma twice {a : ℕ} (o : Odd a) : 2 ∣ a+1 := by
  obtain ⟨k,h⟩ := o
  omega

private lemma mod_products {A a b c d : ℕ} (hm : A%3=2)
    (ha : (a+1)%3=2) (hb : (b+1)%3=2) (hc : (c+1)%3=2) (hd : (d+1)%3=2) :
    (A*(a+1)*(b+1)*(c+1)*(d+1))%3=2 ∧ (a*b*c*d)%3=1 := by
  constructor
  · rw [Nat.mul_mod _ (d+1), Nat.mul_mod _ (c+1), Nat.mul_mod _ (b+1), Nat.mul_mod _ (a+1),
      hm,ha,hb,hc,hd]
  · rw [Nat.mul_mod _ d, Nat.mul_mod _ c, Nat.mul_mod _ b,
      show a%3=1 by omega,show b%3=1 by omega,show c%3=1 by omega,show d%3=1 by omega]

private lemma forbidden {A B x p q r t : ℕ}
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r) (ru : r < 90527)
    (hc : (A=2638119375 ∧ B=5210407136) ∨ (A=65952984375 ∧ B=130300207136))
    (hn : A*x*p*q*r < 10^21) (ht : t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 22)
    (eq : B*(x+1)*(p+1)*(q+1)*(r+1) = 2*(A*x*p*q*r)+t) : False := by
  have da : 3 ∣ A := by omega
  have mb : B%3=2 := by omega
  have h₃ : 3 ∣ A*x*p*q*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _) _) _
  have bad : ¬3 ∣ B*(x+1)*(p+1)*(q+1)*(r+1) := not_three eq ht h₃
  have mx := prime_residue hx (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _))
  have mp := prime_residue hp (by omega) (fun h => bad (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _))
  have mq := prime_residue hq (by omega) (fun h => bad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _))
  have mr := prime_residue hr (by omega) (fun h => bad (dvd_mul_of_dvd_right h _))
  obtain ⟨sm,xm⟩ := mod_products mb mx mp mq mr
  have even : 2 ∣ B*(x+1)*(p+1)*(q+1)*(r+1) := dvd_mul_of_dvd_right (twice or') _
  have tt : t = 2 := by omega
  have hh : B*2*2*2*2 ∣ B*(x+1)*(p+1)*(q+1)*(r+1) := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (twice ox))
      (twice op)) (twice oq)) (twice or')
  rw [eq,tt,show B*2*2*2*2 = 2*(8*B) by ring,
    show 2*(A*x*p*q*r)+2 = 2*(A*(x*p*q*r)+1) by ring] at hh
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hh
  rw [show A*x*p*q*r = A*(x*p*q*r) by ring] at hn
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact no_product hx hp hq hr xl xp pq qr ru hn xm hd
  · exact impossible hn hd

private lemma exclude {b c d x p q r f i j k : ℕ}
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hf : 0 < f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : x.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ox : Odd x) (op : Odd p) (oq : Odd q) (or' : Odd r)
    (xl : 43 ≤ x) (xp : x < p) (pq : p < q) (qr : q < r)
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
  have lm : 2573775 ≤ core b c d := lower hb hc hd
  have mx := Nat.mul_le_mul lm lx
  have mp := Nat.mul_le_mul mx lp
  have mq := Nat.mul_le_mul mp lq
  have qu : q < 1000000 := by
    by_contra! ge
    have qq := ge.trans (Nat.le_self_pow hj.ne' q)
    have rr := (ge.trans qr.le).trans (Nat.le_self_pow hk.ne' r)
    exact (by decide : ¬2573775*43*43*1000000*1000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul mp qq) rr) hn)
  have ru : r < 6000000000 := by
    by_contra! ge
    exact (by decide : ¬2573775*43*43*43*6000000000 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul mq (ge.trans (Nat.le_self_pow hk.ne' _))) hn)
  have xu : x < 300000 := by
    by_contra! ge
    have xx := ge.trans (Nat.le_self_pow hf.ne' x)
    have pp := (ge.trans xp.le).trans (Nat.le_self_pow hi.ne' p)
    have qq := (ge.trans (xp.trans pq).le).trans (Nat.le_self_pow hj.ne' q)
    exact (by decide : ¬2573775*300000*300000*300000*43 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul lm xx) pp) qq) lr) hn)
  have g := prefix_good hb hc hd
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
      by_cases hl : 23 ≤ t
      · obtain ⟨_,hi',cover,hhi⟩ := gr
        exact cover t hl (by omega)
      exact small gr.1 (by omega) exc
    obtain ⟨s,ds,st⟩ := hrep
    apply represented_excess hwrd hs _ st
    intro u h
    have ul : u ≤ t := by
      rw [← st]
      exact single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) h
    exact Nat.mem_properDivisors.mpr ⟨ds u h, lt_of_le_of_lt ul (by omega : t < m*r^k)⟩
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
  have dv : 31 ∣ core b c d := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self 31 (by omega : c ≠ 0)) _) _
  have bad := nd ds (by omega)
  have b4 : 4 ≤ b := by
    by_contra! lt
    rcases (by omega : b=2 ∨ b=3) with rfl|rfl
    · apply nd dv (by omega)
      rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · apply bad
      rw [sigma_core,sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have d2 : 2 ≤ d := by
    by_contra! lt
    apply bad
    rw [sigma_core,show d=1 by omega,pow_one,sigma_prime (by decide : Nat.Prime 41)]
    exact dvd_mul_of_dvd_right (by decide : 3 ∣ 41+1) _
  have sd : core 4 1 2 ∣ core b c d := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 81) (pow_dvd_pow 5 b4))
      (pow_dvd_pow 31 hc)) (pow_dvd_pow 41 d2)
  have sm : core 4 1 2*x*p*q ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul sd (dvd_pow_self _ hf.ne')) (dvd_pow_self _ hi.ne')) (dvd_pow_self _ hj.ne')
  have dl := deficient_bound hdef (dvd_mul_of_dvd_left sm (r^k))
    (lt_of_le_of_lt (Nat.le_of_dvd mp' sm)
      (lt_mul_of_one_lt_right mp' (hr.one_lt.trans_le (Nat.le_self_pow hk.ne' r))))
  have bound := mean_bound hx hp hq xl xp pq qr dl
  obtain ⟨smallA,ru',deg⟩ := force xl xp pq qr hf hi hj hk
    (show 2638119375 ≤ core b c d from lower b4 hc d2) bound hn
  have casesA := prefix_cases b4 hc d2 smallA bad
  rw [show f = 1 by omega,show i = 1 by omega,show j = 1 by omega,show k = 1 by omega] at eq hn
  simp only [pow_one,sigma_prime hx,sigma_prime hp,sigma_prime hq,sigma_prime hr] at eq hn
  exact forbidden hx hp hq hr ox op oq or' xl xp pq qr ru' casesA hn gaps eq

end FourPrimes

open FourPrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  obtain rfl : 31 = w := hc.2.1
  obtain rfl : 41 = y := hd.2.1
  obtain rfl : 4 = u := ha.2.2.2 rfl
  intro n hn hw hdef
  have hn' : n = core b c d * x^f * p^i * q^j * r^k := by
    simp only [n,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
    rfl
  rw [hn'] at hn hw hdef
  exact exclude hb.2.2.1 hc.2.2.1 hd.2.2.1 hf hi hj hk hx hp hq hr ox op oq or' xl
    (by omega) (by omega) (by omega) hn hw hdef
