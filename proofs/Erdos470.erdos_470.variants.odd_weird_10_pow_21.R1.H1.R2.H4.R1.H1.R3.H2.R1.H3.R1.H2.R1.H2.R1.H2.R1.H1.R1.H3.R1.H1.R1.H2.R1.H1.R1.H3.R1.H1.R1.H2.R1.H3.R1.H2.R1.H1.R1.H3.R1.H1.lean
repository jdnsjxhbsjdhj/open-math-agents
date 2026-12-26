import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Tactic

/- The five-prime estimate for 43,53,61 includes 67 and 71 directly.
Scale 28 divisor weights to cover excesses from 37. For smaller excesses,
2 and 22 force 53 squared and at most one extra power of 61. This leaves
a small number of progressions for products of the last five powers.
Their least prime t must divide the product and either t² divides it
or t+1 divides the divisor sum, which never happens within the bound.
See Fang, arXiv:2207.12906. -/

namespace OMA.OddWeirdFive435361
open Finset

/-- All sums in the interval from 37 to `n - 37` occur in `A`. -/
def Covers (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, 37 ≤ z → z + 37 ≤ n → ∃ T ⊆ A, ∑ x ∈ T, x = z

theorem Covers.mono {A B : Finset ℕ} {n : ℕ} (h : Covers A n) (ab : A ⊆ B) : Covers B n := by
  intro z lo hi
  obtain ⟨T, ht, e⟩ := h z lo hi
  exact ⟨T, ht.trans ab, e⟩

theorem Covers.adjoin {A : Finset ℕ} {n d : ℕ} (h : Covers A n) (hd : d ∉ A)
    (gap : d + 73 ≤ n) : Covers (insert d A) (n + d) := by
  intro z lo hi
  by_cases hz : z + 37 ≤ n
  · exact h.mono (subset_insert d A) z lo hz
  obtain ⟨T, ht, e⟩ := h (z-d) (by omega) (by omega)
  exact ⟨insert d T, insert_subset_insert d ht, by
    rw [sum_insert (fun hmem => hd (ht hmem)), e]; omega⟩

/-- Build an interval with a scaled copy of a second interval. The small
    unscaled summands fill in the gaps between consecutive multiples. -/
theorem Covers.scale {A B : Finset ℕ} {n m p : ℕ} (ha : Covers A n) (hb : Covers B m)
    (hm : 74 ≤ m) (hp : 0 < p) (hw : 37 * p + 74 ≤ n)
    (dis : Disjoint A (B.image (· * p))) :
    Covers (A ∪ B.image (· * p)) (n + (m-37) * p) := by
  intro z lo hi
  by_cases hz : z + 37 ≤ n
  · exact ha.mono subset_union_left z lo hz
  let y := min ((z-37)/p) (m-37)
  have yl : 37 ≤ y := le_min ((Nat.le_div_iff_mul_le hp).mpr (by omega)) (by omega)
  have yu : y ≤ m - 37 := min_le_right _ _
  have ylo : y * p ≤ z - 37 := (Nat.le_div_iff_mul_le hp).mp (min_le_left _ _)
  have yhi : z - y * p + 37 ≤ n := by
    unfold y
    rcases le_total ((z-37)/p) (m-37) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_div_mul_add (a := z-37) hp
      omega
    · rw [min_eq_right h]
      omega
  obtain ⟨T, ht, et⟩ := ha (z - y*p) (by omega) yhi
  obtain ⟨U, hu, eu⟩ := hb y yl (by omega)
  refine ⟨T ∪ U.image (· * p), union_subset_union ht (image_mono _ hu), ?_⟩
  rw [sum_union (dis.mono ht (image_mono _ hu)), sum_image, et]
  · rw [← sum_mul, eu]
    omega
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hp e

private def possible : List ℕ → ℕ → Bool
  | [], z => z == 0
  | d :: L, z => possible L z || (decide (d ≤ z) && possible L (z-d))

private theorem possible_sound {L : List ℕ} (hn : L.Nodup) {z : ℕ} (h : possible L z = true) :
    ∃ T ⊆ L.toFinset, ∑ x ∈ T, x = z := by
  induction L generalizing z with
  | nil =>
    simp only [possible, beq_iff_eq] at h
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp hn
    simp only [possible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨le, h⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      exact ⟨T, ht.trans (subset_insert ..), et⟩
    · obtain ⟨T, ht, et⟩ := ih hn h
      refine ⟨insert d T, insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hx => hd (List.mem_toFinset.mp (ht hx))), et]
      omega

private def growth : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 73 ≤ n) && growth (n+d) L

private theorem extend_list {L : List ℕ} {A : Finset ℕ} {n : ℕ} (base : Covers A n)
    (nodup : L.Nodup) (dis : ∀ d ∈ L, d ∉ A) (ok : growth n L = true) :
    Covers (A ∪ L.toFinset) (n + L.sum) := by
  induction L generalizing A n with
  | nil => simpa using base
  | cons d L ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nodup
    simp only [growth, Bool.and_eq_true, decide_eq_true_eq] at ok
    have step := base.adjoin (dis d (by simp)) ok.1
    have hdis : ∀ a ∈ L, a ∉ insert d A := by
      intro a ha ha'
      rcases mem_insert.mp ha' with rfl | h
      · exact hd ha
      · exact dis a (List.mem_cons_of_mem _ ha) h
    simpa [add_assoc] using ih step hn hdis ok.2

private def B : ℕ := 3^2*5^2*43*53*61

private def seed : List ℕ := [1, 3, 5, 9, 15, 25, 43, 45, 53, 61]
private def more : List ℕ :=
  [183, 305, 645, 1075, 2385, 4575, 7869, 16165, 29097, 56975, 118035,
    196725, 417057, 727425, 1251171, 2085285, 3475475, 6255855]

private theorem seed_cover : Covers seed.toFinset 260 := by
  have cert : (List.range 187).all (fun i => possible seed (i+37)) = true := by decide +kernel
  intro z hz hz'
  apply possible_sound (by decide : seed.Nodup)
  have := List.all_eq_true.mp cert (z-37) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hz] using this

private theorem checked :
    (seed ++ more).Nodup ∧ (∀ x ∈ seed ++ more, x ∣ B ∧ x < B) := by decide +kernel

private theorem first : Covers B.properDivisors (11000000+37) := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp checked.1
  have hd : ∀ d ∈ more, d ∉ seed.toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have cov := extend_list seed_cover hm hd (by decide)
  intro z lo hi
  refine (cov.mono ?_) z lo (hi.trans (by decide))
  intro d hd
  rw [← List.toFinset_append] at hd
  exact Nat.mem_properDivisors.mpr (checked.2 d (List.mem_toFinset.mp hd))

private theorem scaled_disjoint {A : Finset ℕ} {a p M : ℕ}
    (ha : ∀ x ∈ A, x ∣ a) (hp : p.Prime) (hc : a.Coprime p) :
    Disjoint A (M.properDivisors.image (· * p)) := by
  refine Finset.disjoint_left.mpr ?_
  intro d hd hm
  obtain ⟨x, _, rfl⟩ := mem_image.mp hm
  exact hp.coprime_iff_not_dvd.mp hc.symm ((dvd_mul_left _ _).trans (ha _ hd))

private theorem extend_scaled {A : Finset ℕ} {a p M : ℕ} (ha : ∀ x ∈ A, x ∣ a) (hm : M ∣ a) :
    ∀ x ∈ A ∪ M.properDivisors.image (· * p), x ∣ a*p := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact (ha x h).trans (dvd_mul_right _ _)
  obtain ⟨d, hd, rfl⟩ := mem_image.mp h
  exact mul_dvd_mul_right (((Nat.mem_properDivisors.mp hd).1).trans hm) _

private theorem multiply_cover {a n p : ℕ} (h : Covers a.properDivisors (n+37))
    (hp : p.Prime) (hc : a.Coprime p) (hn : 37*p+37 ≤ n) :
    Covers (a*p).properDivisors (n*p+37) := by
  have hd : ∀ d ∈ a.properDivisors, d ∣ a := fun _ h => (Nat.mem_properDivisors.mp h).1
  have cov := h.scale h (by omega) hp.pos (by omega) (scaled_disjoint hd hp hc)
  rw [Nat.add_sub_cancel] at cov
  intro z lo hi
  refine (cov.mono ?_) z lo (by omega)
  intro d h'
  refine Nat.mem_properDivisors.mpr ⟨extend_scaled hd (dvd_refl _) d h', ?_⟩
  rcases mem_union.mp h' with h' | h'
  · exact (Nat.mem_properDivisors.mp h').2.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
  exact Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hb).2 hp.pos

private theorem coprime_B {p : ℕ} (hp : p.Prime) (hl : 63 ≤ p) : B.Coprime p := by
  unfold B
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2)]
  repeat' apply And.intro
  all_goals exact (hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide) d; omega)).symm

private theorem step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) : (m*p).Coprime q := by
  refine cm.mul_left (hp.coprime_iff_not_dvd.mpr ?_)
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem blocks {t s r p q : ℕ} (ht : t.Prime) (tl : 63 ≤ t) (tu : t < 16000)
    (hs : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 1688750) :
    Covers (B*t*s*r*p*q).properDivisors (2*(B*t*s*r*p)+37) := by
  have init := multiply_cover first ht (coprime_B ht tl) (by omega)
  have cs := step ht hs (by omega) (coprime_B hs (by omega))
  have cr := step hs hr (by omega) (step ht hr (by omega) (coprime_B hr (by omega)))
  have cp := step hr hp (by omega) (step hs hp (by omega)
    (step ht hp (by omega) (coprime_B hp (by omega))))
  have cq := step hp hq (by omega) (step hr hq (by omega)
    (step hs hq (by omega) (step ht hq (by omega) (coprime_B hq (by omega)))))
  have a := multiply_cover init hs cs (by omega)
  have hs₁ := Nat.le_mul_of_pos_right (11000000*t) hs.pos
  have hs₂ := hs₁.trans (Nat.le_mul_of_pos_right _ hr.pos)
  have hs₃ := hs₂.trans (Nat.le_mul_of_pos_right _ hp.pos)
  have b := multiply_cover a hr cr (le_trans (by omega) hs₁)
  have c := multiply_cover b hp cp (le_trans (by omega) hs₂)
  have d := multiply_cover c hq cq (le_trans (by omega) hs₃)
  have hi := Nat.mul_le_mul_left (t*s*r*p) (by unfold B; omega : 2*B ≤ 11000000*q)
  intro z lo h
  refine d z lo (h.trans ?_)
  apply Nat.add_le_add_right
  convert hi using 1 <;> ring

private def wide : ℕ → List ℕ → Bool
  | _, [] => true
  | n, d :: L => decide (d + 74 ≤ n) && wide (n+d) L

private theorem stop_before {A : Finset ℕ} {L : List ℕ} {k n : ℕ}
    (h : Covers A n) (low : ∀ d ∈ A, d < k) (hl : L.Nodup)
    (hd : ∀ d ∈ L, d ∉ A) (hw : wide n L) (hk : k + 74 ≤ n + L.sum) :
    ∃ F ⊆ A ∪ L.toFinset, (∀ d ∈ F, d < k) ∧ Covers F (k+74) := by
  induction L generalizing A n with
  | nil => exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (hi.trans (by simpa using hk))⟩
  | cons d L ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hl
    simp only [wide, Bool.and_eq_true, decide_eq_true_eq] at hw
    by_cases he : d < k
    · have step := h.adjoin (hd d (by simp)) (by omega)
      have nd : ∀ x ∈ insert d A, x < k := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact he
        · exact low x hx
      have ds : ∀ x ∈ L, x ∉ insert d A := by
        intro x hx hm
        rcases mem_insert.mp hm with rfl|h
        · exact h1 hx
        · exact hd x (List.mem_cons_of_mem _ hx) h
      simpa [add_assoc] using ih step nd h2 ds hw.2 (by simpa [add_assoc] using hk)
    exact ⟨A, subset_union_left, low, fun z lo hi => h z lo (by omega)⟩

private theorem large_residue {k z : ℕ} (ku : k ≤ 23785)
    (kl : 61 < k) (zl : 37 ≤ z) (zu : z < 37+k) :
    ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧ ∑ w ∈ T, w = z := by
  obtain ⟨_,hm,dis⟩ := List.nodup_append.mp checked.1
  have hd : ∀ d ∈ more, d ∉ seed.toFinset := fun d hd hs =>
    dis d (List.mem_toFinset.mp hs) d hd rfl
  have low : ∀ x ∈ seed.toFinset, x < k := fun x hx =>
    lt_of_le_of_lt ((show ∀ x ∈ seed.toFinset, x ≤ 61 by decide) x hx) kl
  obtain ⟨F,hF,km,cov⟩ := stop_before seed_cover low hm hd (by decide)
    ((Nat.add_le_add_right ku 74).trans (by decide))
  obtain ⟨T,hT,e⟩ := cov z zl (by omega)
  rw [← List.toFinset_append] at hF
  have hv : ∀ d ∈ T, d ∣ B := fun d h => (checked.2 d (List.mem_toFinset.mp (hF (hT h)))).1
  refine ⟨T,fun d h => Nat.mem_divisors.mpr ⟨hv d h,by decide⟩,?_,e⟩
  intro d h div
  exact (km d (hT h)).not_ge (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (hv d h) (by decide)) div)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem short_residues : ∀ k ∈ Ico 1 62, ∀ z ∈ range k, ∃ m ∈ range 4,
    possible (seed.filter (fun d => decide (¬k ∣ d))) (z + m*k) = true := by
  decide +kernel

private theorem shift {k z : ℕ} (kp : 0 < k)
    (ku : k ≤ 23785) (hz : 10999963 < z) :
    ∃ j, 37 ≤ j ∧ j*k ≤ z ∧ ∃ T ⊆ B.divisors, (∀ d ∈ T, ¬ k ∣ d) ∧
      ∑ w ∈ T, w = z - j*k := by
  by_cases big : 61 < k
  · let j := (z-37)/k
    have hj := Nat.div_mul_le_self (z-37) k
    have rlo : 37 ≤ z - j*k := by unfold j; omega
    have rhi : z - j*k < 37+k := by have := Nat.lt_div_mul_add (a := z-37) kp; unfold j; omega
    exact ⟨j,(Nat.le_div_iff_mul_le kp).mpr (by omega), hj.trans (Nat.sub_le ..),
      large_residue ku big rlo rhi⟩
  obtain ⟨m,hm,w⟩ := short_residues k (mem_Ico.mpr ⟨kp,by omega⟩) (z%k)
    (mem_range.mpr (Nat.mod_lt z kp))
  have ml := mem_range.mp hm
  have hl : 40 ≤ z/k := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have d := Nat.mod_add_div z k
  rw [mul_comm k] at d
  have mlt : m ≤ z/k := by omega
  have tm : (z/k-m)*k = z/k*k-m*k := Nat.sub_mul ..
  have lt := Nat.mul_le_mul_right k mlt
  obtain ⟨T,ht,et⟩ := possible_sound (List.Nodup.filter _ (by decide : seed.Nodup)) w
  refine ⟨z/k-m,by omega,by omega,T,?_,?_,by omega⟩
  · intro d hd
    have div := (by decide : ∀ a ∈ seed, a ∣ B) d (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).1
    exact Nat.mem_divisors.mpr ⟨div, by decide⟩
  · intro d hd
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (ht hd))).2

private theorem lift_blocks {k t s r p q : ℕ} (ht : t.Prime) (tl : 63 ≤ t) (tu : t < 16000)
    (hs : s.Prime) (ts : t+2 ≤ s)
    (hr : r.Prime) (sr : s+2 ≤ r) (kp : 0 < k)
    (ku : k ≤ 23785) (hp : p.Prime) (hq : q.Prime)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (qu : q ≤ 1688750)
    (z : ℕ) (lo : 37 ≤ z) (hi : z ≤ 2*(B*t*s*r*p)*k) :
    ∃ T ⊆ (B*t*s*r*p*q*k).properDivisors, ∑ x ∈ T, x = z := by
  have hm : B ∣ B*t*s*r*p*q*k := by simp only [mul_assoc]; exact dvd_mul_right ..
  have mlt : B < B*t*s*r*p*q*k :=
    (lt_mul_of_one_lt_right (by decide : 0 < B) ht.one_lt).trans_le
      ((Nat.le_mul_of_pos_right _ hs.pos).trans
      ((Nat.le_mul_of_pos_right _ hr.pos).trans ((Nat.le_mul_of_pos_right _ hp.pos).trans
      ((Nat.le_mul_of_pos_right _ hq.pos).trans (Nat.le_mul_of_pos_right _ kp)))))
  have sub : B.divisors ⊆ (B*t*s*r*p*q*k).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    exact Nat.mem_properDivisors.mpr ⟨hd'.trans hm, (Nat.le_of_dvd (by decide : 0 < B) hd').trans_lt mlt⟩
  by_cases hsmall : z + 37 ≤ 11000000
  · exact (first.mono (Nat.properDivisors_subset_divisors.trans sub)) z lo (by omega)
  obtain ⟨j,yli,jz,T,htsub,hnd,et⟩ := shift kp ku (by omega : 10999963 < z)
  have yhi : j ≤ 2*(B*t*s*r*p) := Nat.le_of_mul_le_mul_right (jz.trans hi) kp
  obtain ⟨U,hu,eu⟩ := blocks ht tl tu hs ts hr sr hp hq rp pq qu j yli (by omega)
  have dis : Disjoint T (U.image (· * k)) := by
    refine disjoint_left.mpr ?_
    intro d hd hm
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    exact hnd _ hd (dvd_mul_left ..)
  refine ⟨T ∪ U.image (· * k), union_subset (htsub.trans sub) ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    obtain ⟨dvd, lt⟩ := Nat.mem_properDivisors.mp (hu hx)
    exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right dvd k, Nat.mul_lt_mul_of_pos_right lt kp⟩
  rw [sum_union dis, sum_image, et]
  · rw [← sum_mul, eu]
    exact Nat.sub_add_cancel jz
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => geom p a + p^(a+1)

private theorem geom_eq {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ∑ x ∈ (p^i).divisors, x = geom p i := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [sum_range_succ, ih, geom]

private theorem sigma_lt {n d : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : ∑ x ∈ d.divisors, x < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega

-- Compare the two proper divisors obtained by reducing the last exponent.
private theorem upper {u q j z : ℕ} (hu : 0 < u) (hq : q.Prime) (hc : u.Coprime q)
    (hd : ∀ x ∈ (u*q^(j+1)).properDivisors, x.Deficient)
    (hz : ∑ i ∈ (u*q^(j+1)).divisors, i = 2*(u*q^(j+1)) + z) : z ≤ 2*u*q^j := by
  have lt := lt_mul_of_one_lt_right hu (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero j))
  have s1 := sigma_lt hd (dvd_mul_right ..) lt
  have sublt : u*q^j < u*q^(j+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hu (pow_pos hq.pos _)) hq.one_lt
  have s2 := sigma_lt hd (mul_dvd_mul_left u (pow_dvd_pow q (Nat.le_succ j))) sublt
  rw [(hc.pow_right j).sum_divisors_mul, geom_eq hq] at s2
  rw [(hc.pow_right (j+1)).sum_divisors_mul, geom_eq hq, geom, mul_add] at hz
  have t := Nat.mul_le_mul_right (q^(j+1)) s1.le
  rw [mul_assoc 2 u] at t
  rw [mul_assoc 2 u]
  omega

private def core (d e f a b t : ℕ) :=
  3^2 * 5^(d+2) * 43^(e+1) * 53^(f+1) * 61^(a+1) * t^(b+1)

private theorem core_pos (d e f a b t : ℕ) (t0 : 0 < t) : 0 < core d e f a b t := by
  unfold core; positivity

private theorem core_coprime {t r : ℕ} (hr : r.Prime) (rl : 63 ≤ r) (tl : 63 ≤ t) (tr : t < r) (d e f a b : ℕ) :
    (core d e f a b t).Coprime r := by
  unfold core
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _)]
  repeat' apply And.intro
  all_goals exact (hr.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by first | decide | omega) h; omega)).symm

private theorem core_sum {d e f a b t : ℕ} (ht : t.Prime) (tl : 63 ≤ t) :
    ∑ x ∈ (core d e f a b t).divisors, x =
      13*geom 5 (d+2)*geom 43 (e+1)*geom 53 (f+1)*geom 61 (a+1)*geom t (b+1) := by
  unfold core
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*43^(e+1)*53^(f+1)*61^(a+1)) (t^(b+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      repeat' apply And.intro
      all_goals exact (ht.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd (by decide) d; omega)).symm)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*43^(e+1)*53^(f+1)) (61^(a+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)*43^(e+1)) (53^(f+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2*5^(d+2)) (43^(e+1)) from by
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide)]
  rw [geom_eq (by decide : Nat.Prime 43), geom_eq (by decide : Nat.Prime 53),
    geom_eq (by decide : Nat.Prime 61)]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime
    (3^2) (5^(d+2)) from by
      simp only [Nat.coprime_pow_left_iff (Nat.succ_pos _),
        Nat.coprime_pow_right_iff (Nat.succ_pos _)]
      decide), geom_eq (by decide : Nat.Prime 5), geom_eq (by decide : Nat.Prime 3), geom_eq ht]
  rfl
private def coeff (u d f : ℕ) := 3^2*5^(d+2)*43^1*53^2*u^(f+1)

private def sig (u d f : ℕ) := 13*geom 5 (d+2)*geom 43 1*geom 53 2*geom u (f+1)

private def inv (d : ℕ) := if d = 0 then 3932940153 else 87865957505

private def term (b m z x : ℕ) :=
  b*x < 10^21 → ∀ t ∈ Ico 63 250,
    t ∣ x → Nat.Prime t → ¬t^2 ∣ x ∧ ¬t+1 ∣ (2*(b*x)+2*z)/m

private instance (b m z x : ℕ) : Decidable (term b m z x) := by
  unfold term; infer_instance

private def sieve (b m z a : ℕ) :=
  (2*m).gcd b = 1 ∧ a < 2*m ∧ (b*a+z)%(2*m) = 0 ∧ 10^21 ≤ b*(a+2*m*96) ∧
  ∀ j ∈ range 96, term b m z (a+2*m*j)

private instance (b m z a : ℕ) : Decidable (sieve b m z a) := by
  unfold sieve; infer_instance

private def valid (u d f : ℕ) :=
  53*5^d*u^f ≤ 23785 → ¬3 ∣ sig u d f → ∀ z ∈ [1,11],
    sieve (coeff u d f) (sig u d f) z ((inv d*z)%(2*sig u d f))

private instance (u d f : ℕ) : Decidable (valid u d f) := by
  unfold valid; infer_instance

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2400000 in
private theorem checked_inv :
    ∀ d ∈ range 4, ∀ f ∈ range 2, valid 61 d f := by decide +kernel

private theorem sieve_sound {b m z a x y t : ℕ} (hc : sieve b m z a) (mp : 0 < m)
    (eq : 2*(b*x)+2*z = m*y) (hy : 4 ∣ y) (hx : b*x < 10^21)
    (ht : t.Prime) (tl : 63 ≤ t) (tu : t < 250)
    (tx : t ∣ x) (ty : t^2 ∣ x ∨ t+1 ∣ y) : False := by
  obtain ⟨cop,ha,ea,cap,test⟩ := hc
  have hm : x ≡ a [MOD 2*m] := by
    obtain ⟨w,rfl⟩ := hy
    have ew : b*x+z = 2*m*w := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [mul_add,eq]; ring
    have h : b*x+z ≡ b*a+z [MOD 2*m] := by
      rw [ew]; unfold Nat.ModEq; rw [ea]; simp
    exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h)
  unfold Nat.ModEq at hm
  rw [Nat.mod_eq_of_lt ha] at hm
  obtain ⟨j,rfl⟩ : ∃ j, x = a+2*m*j := ⟨x/(2*m),by rw [← hm,Nat.mod_add_div]⟩
  have jl : j < 96 := by
    by_contra! h
    exact hx.not_ge (cap.trans (Nat.mul_le_mul_left b (Nat.add_le_add_left (Nat.mul_le_mul_left (2*m) h) a)))
  obtain ⟨h1,h2⟩ := test j (mem_range.mpr jl) hx t (mem_Ico.mpr ⟨tl,tu⟩) tx ht
  rw [eq,Nat.mul_div_cancel_left _ mp] at h2
  exact ty.elim h1 h2

private theorem even_geom {r : ℕ} (hr : r.Prime) (rl : 59 ≤ r) : 2 ∣ geom r (0+1) := by
  obtain ⟨s,es⟩ := hr.odd_of_ne_two (by omega)
  change 2 ∣ 1 + r^1
  rw [pow_one]
  omega

private theorem some_zero {p q r e a b : ℕ} (pp : 1 ≤ p) (pq : 1 ≤ q) (pr : 1 ≤ r)
    (hi : p^e*q^a*r^b ≤ 23785) (lo : 23785 < p*q*r) : e = 0 ∨ a = 0 ∨ b = 0 := by
  by_contra! h
  have hl := Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right pp (by omega : 1 ≤ e)) (Nat.pow_le_pow_right pq (by omega : 1 ≤ a)))
    (Nat.pow_le_pow_right pr (by omega : 1 ≤ b))
  simp only [pow_one] at hl
  omega

private theorem even_three {p q r e a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pl : 59 ≤ p) (ql : 59 ≤ q) (rl : 59 ≤ r) (hi : p^e*q^a*r^b ≤ 23785) :
    2 ∣ geom p (e+1)*geom q (a+1)*geom r (b+1) := by
  have lo := Nat.mul_le_mul (Nat.mul_le_mul pl ql) rl
  rcases some_zero hp.pos hq.pos hr.pos hi (lt_of_lt_of_le (by decide : 23785 < 59*59*59) lo) with h|h|h
  · subst e; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (even_geom hp pl) _) _
  · subst a; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (even_geom hq ql) _) _
  · subst b; exact dvd_mul_of_dvd_right (even_geom hr rl) _

private theorem force {e a d u f T : ℕ} (ul : 59 ≤ u) (tp : 0 < T)
    (ku : 43^e*53^a*5^d*u^f*T ≤ 23785) (hd : ¬3 ∣ geom 43 (e+1)*geom 53 (a+1)) :
    e = 0 ∧ a = 1 ∧ d < 4 ∧ f < 2 ∧ 53*5^d*u^f ≤ 23785 ∧ T ≤ 448 := by
  have up : 0 < u := by omega
  have h0 := (Nat.le_mul_of_pos_right _ tp).trans ku
  have h1 := (Nat.le_mul_of_pos_right _ (pow_pos up _)).trans h0
  have h2 := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 5^d)).trans h1
  have he : e < 3 := by
    by_contra! h
    exact (by decide : ¬43^3 ≤ 23785) ((Nat.pow_le_pow_right (by decide) h).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 53^a)).trans h2))
  have ha : a < 3 := by
    by_contra! h
    exact (by decide : ¬53^3 ≤ 23785) ((Nat.pow_le_pow_right (by decide) h).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 43^e)).trans h2))
  obtain ⟨rfl,rfl⟩ := (show ∀ e ∈ range 3, ∀ a ∈ range 3, 43^e*53^a ≤ 23785 →
    ¬3 ∣ geom 43 (e+1)*geom 53 (a+1) → e = 0 ∧ a = 1 by decide)
      e (mem_range.mpr he) a (mem_range.mpr ha) h2 hd
  change 53*5^d*u^f ≤ 23785 at h0
  change 53*5^d ≤ 23785 at h1
  have d4 : d < 4 := by
    by_contra! h
    exact (by decide : ¬53*5^4 ≤ 23785) ((Nat.mul_le_mul_left 53 (Nat.pow_le_pow_right (by decide) h)).trans h1)
  have h53 := Nat.le_mul_of_pos_right 53 (by positivity : 0 < 5^d)
  have f2 : f < 2 := by
    by_contra! h
    exact (by decide : ¬53*59^2 ≤ 23785) ((Nat.mul_le_mul h53
      ((Nat.pow_le_pow_left ul 2).trans (Nat.pow_le_pow_right up h))).trans h0)
  have l := (Nat.mul_le_mul_right T (h53.trans (Nat.le_mul_of_pos_right _ (pow_pos up f)))).trans ku
  exact ⟨rfl,rfl,d4,f2,h0,by omega⟩

private theorem even_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (pl : 59 ≤ p) (ql : 59 ≤ q)
    (h : p^a*q^b ≤ 448) : 2 ∣ geom p (a+1)*geom q (b+1) := by
  by_cases az : a = 0
  · subst a; exact dvd_mul_of_dvd_left (even_geom hp pl) _
  by_cases bz : b = 0
  · subst b; exact dvd_mul_of_dvd_right (even_geom hq ql) _
  have la := Nat.pow_le_pow_right hp.pos (show 1 ≤ a from Nat.pos_of_ne_zero az)
  have lb := Nat.pow_le_pow_right hq.pos (show 1 ≤ b from Nat.pos_of_ne_zero bz)
  simp only [pow_one] at la lb
  exact False.elim ((by decide : ¬59*59 ≤ 448) ((Nat.mul_le_mul (pl.trans la) (ql.trans lb)).trans h))

private theorem first_bound {t s r p q d f b c h i j : ℕ}
    (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (small : coeff 61 d f*(t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)) < 10^21) : t < 250 := by
  by_contra! hu
  have hl {x n : ℕ} (h : 250 ≤ x) : 250 ≤ x^(n+1) := by
    have h1 := Nat.pow_le_pow_right (by omega : 0 < x) (show 1 ≤ n+1 by omega)
    rw [pow_one] at h1
    exact h.trans h1
  have hc : 1657801575 ≤ coeff 61 d f := by
    unfold coeff
    change 3^2*5^2*43^1*53^2*61^1 ≤ _
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ d+2)))))
      (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ f+1))
  apply small.not_ge
  exact le_trans (by decide : 10^21 ≤ 1657801575*(250*250*250*250*250))
    (Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (hl hu) (hl (by omega))) (hl (by omega))) (hl (by omega))) (hl (by omega))))

private theorem geom_one {p : ℕ} : geom p (0+1) = p+1 := by simp [geom,add_comm]

set_option maxHeartbeats 1100000 in
private theorem no_small {d e f a b c h i j t s r p q n z : ℕ}
    (ht : t.Prime) (tl : 63 ≤ t)
    (hs : s.Prime) (sl : 59 ≤ s) (hr : r.Prime) (rl : 59 ≤ r)
    (hp : p.Prime) (pl : 59 ≤ p) (hq : q.Prime) (ql : 59 ≤ q)
    (ts : t+2 ≤ s) (sr : s+2 ≤ r) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (ku : 43^e*53^a*5^d*(61^f*t^b*s^c)*(r^h*p^i*q^j) ≤ 23785)
    (hn : n < 10^21) (hd : 3 ∣ n) (hz : z = 2 ∨ z = 22)
    (ne : n = 3^2*5^(d+2)*43^(e+1)*53^(a+1)*(61^(f+1)*t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)))
    (he : 2*n+z = 13*geom 5 (d+2)*geom 43 (e+1)*geom 53 (a+1)*
      (geom 61 (f+1)*geom t (b+1)*geom s (c+1))*(geom r (h+1)*geom p (i+1)*geom q (j+1))) : False := by
  have h3 : ¬3 ∣ geom 43 (e+1)*geom 53 (a+1) := by
    intro div
    have h := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right div (13*geom 5 (d+2))) (geom 61 (f+1)*geom t (b+1)*geom s (c+1)))
      (geom r (h+1)*geom p (i+1)*geom q (j+1))
    rw [mul_assoc (13*geom 5 (d+2))] at he
    rw [← he] at h
    omega
  have t0 := ht.pos
  have s0 := hs.pos
  have r0 := hr.pos
  have p0 := hp.pos
  have q0 := hq.pos
  have kb : 43^e*53^a*5^d*61^f*(t^b*s^c*r^h*(p^i*q^j)) ≤ 23785 := by
    simpa only [mul_assoc] using ku
  obtain ⟨rfl,rfl,d4,f2,low,high⟩ := force (by decide : 59 ≤ 61) (by positivity) kb h3
  let X := t^(b+1)*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)
  let Y := geom t (b+1)*geom s (c+1)*geom r (h+1)*(geom p (i+1)*geom q (j+1))
  have ne' : n = coeff 61 d f*X := by simpa only [coeff,X,mul_assoc] using ne
  have he' : 2*n+z = sig 61 d f*Y := by simpa only [sig,Y,mul_assoc] using he
  have ns3 : ¬3 ∣ sig 61 d f := by
    intro h3
    have := dvd_mul_of_dvd_left h3 Y
    rw [← he'] at this; omega
  have mp : 0 < sig 61 d f := Nat.pos_of_ne_zero (fun h => ns3 (h ▸ dvd_zero _))
  have yc : 4 ∣ Y := by
    have h1 := (Nat.le_mul_of_pos_right _ (by positivity : 0 < p^i*q^j)).trans high
    have ht' := (Nat.le_mul_of_pos_right _ (pow_pos r0 _)).trans h1
    have hp' := (Nat.le_mul_of_pos_left _ (by positivity : 0 < t^b*s^c*r^h)).trans high
    exact mul_dvd_mul (dvd_mul_of_dvd_left (even_two ht hs (by omega) sl ht') _) (even_two hp hq pl ql hp')
  rw [ne'] at hn he'
  have tu := first_bound ts sr rp pq hn
  obtain ⟨z',mem,rfl⟩ : ∃ z' ∈ [1,11], z = 2*z' := by
    rcases hz with rfl|rfl
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨11,by decide,rfl⟩
  have check := checked_inv d (mem_range.mpr d4) f (mem_range.mpr f2) low ns3 z' mem
  refine sieve_sound check mp he' yc hn ht tl tu ?_ ?_
  · unfold X; simp only [mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · by_cases bz : b = 0
    · right; unfold Y; rw [bz,geom_one]; simp only [mul_assoc]; exact dvd_mul_right ..
    · left; unfold X; simp only [mul_assoc]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private theorem coprime_step {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p < q)
    (cm : m.Coprime q) (i : ℕ) : (m*p^i).Coprime q := by
  refine cm.mul_left (Nat.Coprime.pow_left i (hp.coprime_iff_not_dvd.mpr ?_))
  exact fun h => (ne_of_lt pq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private theorem bounds {t s r p q k : ℕ} (tl : 63 ≤ t) (ts : t+2 ≤ s) (rl : 67 ≤ r)
    (pl : 69 ≤ p) (ql : 71 ≤ q) (kp : 0 < k) (small : B*t*s*r*p*q*k < 10^21) :
    k ≤ 23785 ∧ q ≤ 1688750 ∧ t < 16000 := by
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B tl)
    (by omega : 65 ≤ s)) rl) pl
  have loq := Nat.mul_le_mul_right q low
  have lowk := Nat.mul_le_mul_right k (Nat.mul_le_mul low ql)
  have baseSmall := (Nat.le_mul_of_pos_right _ kp).trans_lt small
  have tu : t < 16000 := by
    by_cases hu : 16000 ≤ t
    · have hs : 16000 ≤ s := le_trans hu (le_trans (Nat.le_add_right _ 2) ts)
      have bad := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left B hu) hs) rl) pl) ql
      have bot : 10^21 ≤ B*16000*16000*67*69*71 := by decide
      exact False.elim (baseSmall.not_ge (bot.trans bad))
    exact lt_of_not_ge hu
  unfold B at lowk small loq baseSmall
  omega

set_option maxHeartbeats 1200000 in
private theorem not_weird {d e f a b t c s r p q h i j : ℕ}
    (ht : t.Prime) (tl : 63 ≤ t) (hs₀ : s.Prime) (ts : t+2 ≤ s) (hr : r.Prime) (sr : s+2 ≤ r)
    (hp : p.Prime) (hq : q.Prime) (rp : r+2 ≤ p) (pq : p+2 ≤ q)
    (hs : core d e f a b t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1) < 10^21)
    (hw : (core d e f a b t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).Weird)
    (hd : ∀ x ∈ (core d e f a b t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)).properDivisors, x.Deficient) : False := by
  let A := 53^f*43^e*61^a
  let C := r^h*p^i*q^j
  let D := 5^d*t^b*s^c
  let k := A*C*D
  let n := core d e f a b t*s^(c+1)*r^(h+1)*p^(i+1)*q^(j+1)
  have nk : n = B*t*s*r*p*q*k := by unfold n core B k A C D; ring
  have t0 := ht.pos
  have s0 := hs₀.pos
  have r0 := hr.pos
  have p0 := hp.pos
  have q0 := hq.pos
  have ap : 0 < A := by unfold A; positivity
  have cp : 0 < C := by unfold C; positivity
  have dp : 0 < D := by unfold D; positivity
  have kp := Nat.mul_pos (Nat.mul_pos ap cp) dp
  have small : B*t*s*r*p*q*k < 10^21 := nk ▸ (show n < 10^21 from hs)
  have rl : 67 ≤ r := by omega
  obtain ⟨ku,qu,tu⟩ := bounds tl ts rl (by omega) (by omega) kp small
  have cs := core_coprime hs₀ (by omega) tl (by omega) d e f a b
  have cr := coprime_step hs₀ hr (by omega) (core_coprime hr (by omega) tl (by omega) d e f a b) (c+1)
  have pc := coprime_step hr hp (by omega)
    (coprime_step hs₀ hp (by omega) (core_coprime hp (by omega) tl (by omega) d e f a b) (c+1)) (h+1)
  have qc := coprime_step hp hq (by omega) (coprime_step hr hq (by omega)
    (coprime_step hs₀ hq (by omega) (core_coprime hq (by omega) tl (by omega) d e f a b) (c+1)) (h+1)) (i+1)
  have keys : 43^e*53^f*5^d*(61^a*t^b*s^c)*(r^h*p^i*q^j) ≤ 23785 := by
    convert ku using 1; unfold A C D; ring
  have fact : ∑ x ∈ n.divisors, x = 13*geom 5 (d+2)*geom 43 (e+1)*geom 53 (f+1)*
      (geom 61 (a+1)*geom t (b+1)*geom s (c+1))*(geom r (h+1)*geom p (i+1)*geom q (j+1)) := by
    unfold n
    rw [(qc.pow_right (j+1)).sum_divisors_mul, (pc.pow_right (i+1)).sum_divisors_mul,
      (cr.pow_right (h+1)).sum_divisors_mul, (cs.pow_right (c+1)).sum_divisors_mul,
      core_sum ht tl,geom_eq hs₀,geom_eq hr,geom_eq hp,geom_eq hq]
    ac_rfl
  have div4 : 4 ∣ ∑ x ∈ n.divisors, x := by
    rw [fact, mul_assoc (13*geom 5 (d+2)*geom 43 (e+1)*geom 53 (f+1))]
    have aux := (Nat.le_mul_of_pos_right _ cp).trans keys
    have low := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 43^e*53^f*5^d)).trans aux
    have hi := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 43^e*53^f*5^d*(61^a*t^b*s^c))).trans keys
    apply dvd_mul_of_dvd_right
    exact mul_dvd_mul (even_three (by decide : Nat.Prime 61) ht hs₀ (by decide) (by omega) (by omega) low)
      (even_three hr hp hq (by omega) (by omega) (by omega) hi)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_lt hw.1
  have excess : ∑ x ∈ n.divisors, x = 2*n+(z+1) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
    omega
  have high : z+1 ≤ 2*(B*t*s*r*p)*k := by
    have maxex := upper (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (core_pos d e f a b t t0) (pow_pos s0 _))
      (pow_pos r0 _)) (pow_pos p0 _)) hq qc hd excess
    unfold k A C D B
    convert maxex using 1
    unfold core; ring
  obtain ⟨T,hT,eT⟩ : ∃ T ⊆ (B*t*s*r*p*q*k).properDivisors, ∑ w ∈ T, w = z+1 := by
    by_cases hl : 37 ≤ z+1
    · exact lift_blocks ht tl tu hs₀ ts hr sr kp ku hp hq rp pq qu _ hl high
    have odd : Odd n := by
      have hto := ht.odd_of_ne_two (by omega)
      have hso := hs₀.odd_of_ne_two (by omega)
      have hro := hr.odd_of_ne_two (by omega)
      have op := hp.odd_of_ne_two (by omega)
      have oq := hq.odd_of_ne_two (by omega)
      unfold n core
      repeat' first | apply Odd.mul | apply Odd.pow
      all_goals first | assumption | decide
    have three : 3 ∣ n := by
      rw [nk]
      exact dvd_trans (by decide : 3 ∣ B) (by simp only [mul_assoc]; exact dvd_mul_right ..)
    have notiny : ¬ (z+1 = 2 ∨ z+1 = 22) := by
      intro hz₀
      refine no_small ht (by omega) hs₀ (by omega) hr (by omega) hp (by omega) hq
        (by omega) ts sr rp pq keys hs three hz₀ ?_ (excess.symm.trans fact)
      unfold core
      ac_rfl
    have sm : z+1 = 6 ∨ z+1 = 10 ∨ z+1 = 14 ∨ z+1 = 18 ∨ z+1 = 26 ∨ z+1 = 30 ∨ z+1 = 34 := by
      obtain ⟨w,hw⟩ := odd
      omega
    have dv : B ∣ B*t*s*r*p*q*k := by simp only [mul_assoc]; exact dvd_mul_right ..
    have hn : 0 < B*t*s*r*p*q*k := nk ▸ hw.pos
    have sub : ({1,3,5,9,15,25} : Finset ℕ) ⊆ (B*t*s*r*p*q*k).properDivisors := by
      intro x hx
      obtain ⟨xd,xl⟩ := (show ∀ x ∈ ({1,3,5,9,15,25} : Finset ℕ), x ∣ B ∧ x < B by decide) x hx
      exact Nat.mem_properDivisors.mpr ⟨xd.trans dv, xl.trans_le (Nat.le_of_dvd hn dv)⟩
    rcases sm with h|h|h|h|h|h|h
    · exact ⟨{1,5}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{1,9}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{5,9}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{3,15}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{1,25}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{5,25}, subset_trans (by decide) sub, by rw [h]; decide⟩
    · exact ⟨{9,25}, subset_trans (by decide) sub, by rw [h]; decide⟩
  rw [← nk] at hT
  apply hw.2
  refine ⟨hw.pos,n.properDivisors \ T, sdiff_subset, ?_⟩
  have hh := sum_sdiff (f := fun x => x) hT
  change ∑ x ∈ n.properDivisors, x = n+z+1 at hz
  change ∑ x ∈ n.properDivisors \ T, x = n
  omega

private def Fits (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem fixed_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,true) :: L) xs) :
    ∃ ys, xs = (p,t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨ys, by rw [show p = q from hf.2.1, show t = i from hf.2.2.2 rfl], hr⟩

private theorem free_slot {p t : ℕ} {L : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ Fits ((p,t,false) :: L) xs) :
    ∃ e ys, xs = (p,e+t) :: ys ∧ List.Forall₂ Fits L ys := by
  obtain ⟨⟨q,i⟩,ys,hf,hr,rfl⟩ := List.forall₂_cons_left_iff.mp h
  have hi : t ≤ i := hf.2.2.1
  exact ⟨i-t, ys, by rw [show p = q from hf.2.1, Nat.sub_add_cancel hi], hr⟩

private def after (ys : List (ℕ × ℕ)) (cutoff : ℕ) :=
  ys.foldr (fun x rest k =>
    k ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def excludes (zs : List (ℕ × ℕ)) :=
  ((∀ x ∈ zs, x.1.Prime) ∧ zs.Pairwise (fun x y => x.1 < y.1)) →
  let n := (zs.map fun (p,e) => p ^ e).prod
  n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def closes (ss : List (ℕ × ℕ × Bool)) (k a : ℕ) :=
  ∀ xs ys : List (ℕ × ℕ), List.Forall₂ Fits ss xs ∧ after ys k ∧ ys.length = a → excludes (xs ++ ys)

end OMA.OddWeirdFive435361

open OMA.OddWeirdFive435361
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro _
  change closes [(3, 2, true), (5, 2, false), (43, 1, false), (53, 1, false), (61, 1, false)] 63 5
  rintro xs ys ⟨hx,hy,hlen⟩
  obtain ⟨⟨t,b⟩,ys,rfl,len₁⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨⟨s,c⟩,ys,rfl,len₀⟩ := List.length_eq_succ_iff.mp len₁
  obtain ⟨⟨r,h⟩,ys,rfl,len⟩ := List.length_eq_succ_iff.mp len₀
  obtain ⟨⟨p,i⟩,⟨q,j⟩,rfl⟩ := List.length_eq_two.mp len
  simp only [after, List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨tl, _, ht, _, hb, ts, _, hs₀, _, hc, sr, _, hr, _, hh, rp, _, hp, _, hi, pq, _, hq, _, hj, _⟩ := hy
  obtain ⟨_, rfl, hx₁⟩ := fixed_slot hx
  obtain ⟨d, _, rfl, hx₂⟩ := free_slot hx₁
  obtain ⟨e, _, rfl, hx₃⟩ := free_slot hx₂
  obtain ⟨f, _, rfl, hx₄⟩ := free_slot hx₃
  obtain ⟨a, _, rfl, hx₅⟩ := free_slot hx₄
  obtain rfl := List.forall₂_nil_left_iff.mp hx₅
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold excludes
  intro _
  dsimp only
  intro hs hw hd
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc] at hs hw hd
  exact not_weird ht tl hs₀ ts hr sr hp hq rp pq (d:=d) (e:=e) (f:=f) (a:=a) (b:=b)
    (c:=c) (h:=h) (i:=i) (j:=j) hs hw hd
