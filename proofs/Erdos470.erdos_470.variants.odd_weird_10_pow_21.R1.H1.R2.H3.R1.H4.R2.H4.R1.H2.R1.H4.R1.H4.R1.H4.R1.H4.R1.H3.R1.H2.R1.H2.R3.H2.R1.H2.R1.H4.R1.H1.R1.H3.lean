import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H4_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H2.R1.H4.R1.H1.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H2.R1.H4.R1.H1.R1
-- Credit: @Cameron-Lyons (Covered + Wide + Euclidean multiplier search framework)

namespace FourFrom165
open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L16-L17 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L34-L34 (via LTS Wiki)
def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L36-L38 (via LTS Wiki)
def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L40-L63 (via LTS Wiki)
lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L65-L67 (via LTS Wiki)
def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := (1 <<< (b + 1 - a)) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean#L69-L79 (via LTS Wiki)
lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.lean
lemma omit_excess {n d E : ℕ} (hn : 0 < n) (hd : d ∣ n) (hl : E < n)
    (hx : E + 2*n = sigma 1 n) (hs : ∃ s ⊆ d.divisors, ∑ i ∈ s, i = E) :
    n.Pseudoperfect := by
  obtain ⟨s, hsub, hsum⟩ := hs
  have h : s ⊆ n.properDivisors := by
    intro i hi
    have hle : i ≤ ∑ j ∈ s, j := single_le_sum (fun j _ => Nat.zero_le j) hi
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp (hsub hi)).1.trans hd,
      hle.trans_lt (hsum ▸ hl)⟩
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have htotal := sum_sdiff (f := fun i : ℕ => i) h
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hx
  omega

lemma sub_seed {m : ℕ} {ds : List ℕ} (pm : 0 < m) (hd : ∀ x ∈ ds, x ∣ m) :
    ds.toFinset ⊆ m.divisors := by
  intro x hx
  exact Nat.mem_divisors.mpr ⟨hd _ (List.mem_toFinset.mp hx), pm.ne'⟩

def Near (D L k : ℕ) : Prop :=
  ∀ {m x : ℕ}, 0 < m → D ∣ m → x < L →
    ∃ t ⊆ m.divisors, (∑ d ∈ t, d) ≤ x ∧ x ≤ (∑ d ∈ t, d)+k

lemma cover_pow {D L k m q U : ℕ} (good : Near D L k) (hm : 0 < m) (hd : D ∣ m) (hq : q.Prime)
    (hc : q.Coprime m) (hw : (k+1)*q+L ≤ U) (h : Covered m.divisors L U) (e : ℕ) :
    Covered (m*q^e).divisors L (U*q^e) := by
  rw [add_mul, one_mul, mul_comm k q] at hw
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    intro x hl hu
    have pos := hq.pos
    have pm := Nat.mul_pos hm (pow_pos pos e)
    have above := Nat.mul_pos pm pos
    have sub := Nat.divisors_subset_of_dvd above.ne'
      ((dvd_mul_right m (q^e)).trans (dvd_mul_right _ q))
    let b := (x-L) / q
    have up : b ≤ U*q^e := (Nat.div_le_iff_le_mul pos).mpr (by omega)
    obtain ⟨t, ht, tl, tu⟩ :
        ∃ t ⊆ (m*q^e).divisors, (∑ i ∈ t, i) ≤ b ∧ b ≤ (∑ i ∈ t, i)+k := by
      by_cases low : b < L
      · exact good pm (hd.trans (dvd_mul_right m (q^e))) low
      obtain ⟨t, ht, he⟩ := ih b (by omega) up
      exact ⟨t, ht, he.le, by omega⟩
    let a := x-q*(∑ i ∈ t, i)
    have bounds : L ≤ a ∧ a ≤ U ∧ a+q*(∑ i ∈ t, i) = x := by
      have l := Nat.mul_le_mul_left q tl
      have u := Nat.mul_le_mul_left q tu
      rw [mul_add] at u
      have decomp : (x-L)%q + q*b = x-L := Nat.mod_add_div (x-L) q
      have rem := Nat.mod_lt (x-L) pos
      dsimp only [a]
      omega
    obtain ⟨s, hs, se⟩ := h a bounds.1 bounds.2.1
    have disj : Disjoint s (t.image (q*·)) := by
      rw [disjoint_left]
      intro d hd hmem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      exact hq.coprime_iff_not_dvd.mp hc ((dvd_mul_right q i).trans (Nat.mem_divisors.mp (hs hd)).1)
    refine ⟨s ∪ t.image (q*·), union_subset (hs.trans sub) ?_, ?_⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      rw [Nat.mem_divisors, mul_comm q]
      exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ht hi)).1 q, above.ne'⟩
    · rw [sum_union disj, sum_image (mul_right_injective₀ pos.ne').injOn, se, ← mul_sum]
      exact bounds.2.2

lemma widen {m n L U : ℕ} (pn : 0 < n) (dv : m ∣ n) (h : Covered m.divisors L U) :
    Covered n.divisors L U := by
  intro x lo hi
  obtain ⟨v,hv,ev⟩ := h x lo hi
  exact ⟨v, hv.trans (Nat.divisors_subset_of_dvd pn.ne' dv), ev⟩

lemma deficient_part {d n : ℕ} (hd : ∀ x ∈ n.properDivisors, x.Deficient)
    (dvd : d ∣ n) (lt : d < n) : sigma 1 d < 2*d := by
  have h := hd d (Nat.mem_properDivisors.mpr ⟨dvd, lt⟩)
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

lemma pow_dvd {a p : ℕ} (ha : 0 < a) : p ∣ p^a :=
  by simpa only [pow_one] using pow_dvd_pow p (show 1 ≤ a from ha)

lemma pow_lower {p a : ℕ} (pp : 0 < p) (ha : 0 < a) : p ≤ p^a :=
  Nat.le_of_dvd (pow_pos pp _) (pow_dvd ha)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/reductions/oeis-a047802.R1.lean#L111-L116 (via LTS Wiki)
lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (a + 1)) =
      p * ArithmeticFunction.sigma 1 (p ^ a) + 1 := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp [pow_succ', Finset.mul_sum, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55881be5430512849883044015b6021ac5f13eb7/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H2.R1.H3.lean#L128-L158 (via LTS Wiki)
lemma excess_bound_of_prime_pow_dvd {n u p e : ℕ}
    (hp : p.Prime) (hu : 0 < u) (he : 1 ≤ e) (hcop : Nat.Coprime u p)
    (hn : n = u * p ^ e) (hab : 2 * n ≤ sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n + p ≤ sigma 1 u := by
  set m := u * p ^ (e - 1)
  have hm_pos : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hmp : m * p = n := by
    rw [hn]
    dsimp [m]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hm_lt : m < n := by
    rw [← hmp]
    calc m = m * 1 := (mul_one m).symm
      _ < m * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hm_pos
  have hm_def := deficient_part hprim (show m ∣ n from ⟨p, hmp.symm⟩) hm_lt
  have hsig_n : sigma 1 n = sigma 1 u + p * sigma 1 m := by
    rw [hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right e)]
    have step : sigma 1 (p^e) = p*sigma 1 (p^(e-1))+1 := by
      simpa only [Nat.sub_add_cancel he] using sigma_prime_pow_succ hp (e-1)
    unfold m
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_right (e-1)), step]
    ring
  have hp_mul : p * (sigma 1 m + 1) ≤ p * (2 * m) := Nat.mul_le_mul_left p hm_def
  have h2n : p * (2 * m) = 2 * n := by rw [← hmp]; ring
  have hp_mul' : p * sigma 1 m + p ≤ 2 * n := by linarith
  omega

lemma excess_bound {n p e u : ℕ} (hn : n = u*p^e) (hp : p.Prime)
    (hu : 0 < u) (he : 0 < e) (co : p.Coprime u)
    (ab : 2*n < sigma 1 n) (hd : ∀ x ∈ n.properDivisors, x.Deficient) :
    sigma 1 n - 2*n < 2*u := by
  have big : 1 < p^e := hp.one_lt.trans_le (pow_lower hp.pos he)
  have sm : u < n := by rw [hn]; simpa using Nat.mul_lt_mul_of_pos_left big hu
  have h := deficient_part hd (show u ∣ n from ⟨_,hn⟩) sm
  have le := excess_bound_of_prime_pow_dvd hp hu he co.symm hn ab.le hd
  omega

lemma upper {p k : ℕ} (hp : p.Prime) (pos : 1 < k) (lo : k ≤ p) (a : ℕ) :
    (k-1)*sigma 1 (p^a) ≤ k*p^a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, mul_add, Nat.sub_mul k 1 (p^(a+1)), one_mul]
    have step : k*p^a ≤ p^(a+1) := by
      rw [pow_succ, mul_comm (p^a)]
      exact Nat.mul_le_mul_right _ lo
    have hl := Nat.le_mul_of_pos_left (p^(a+1)) (by omega : 0 < k)
    omega

def seed : List ℕ := [1,3,7,9,11,19,21,27,33,57,63,77,99,133,171,189,209,231,297,399,513,627,693,1197,1463,1881,2079,3591,4389,5643,13167]
def gaps : List ℕ := [2,5,6]

lemma seed_dvd : ∀ x ∈ seed, x ∣ 39501 := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma seed_cover : Covered (Nat.divisors 39501) 7 37292 := by
  have c := cover_of_bitIntervalOk (ds := seed) (a := 7) (b := 37292)
    (by decide +kernel) (by decide +kernel)
  intro x lo hi
  obtain ⟨t, ht, he⟩ := c x lo hi
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

lemma seed_near : Near 39501 7 2 := by
  intro m x pm dv low
  have z : ∀ i : Fin 7, ∃ j : Fin 3,
      (subsetBits seed).testBit (i.val-j.val) = true := by decide +kernel
  obtain ⟨y, hy⟩ := z ⟨x,low⟩
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel) hy
  refine ⟨t, ht.trans (sub_seed pm fun i hi => (seed_dvd i hi).trans dv), ?_, ?_⟩ <;>
    change ∑ i ∈ t, i = x-y.val at he <;> omega

lemma seed_low {x : ℕ} (low : x < 7) (ok : x ∉ gaps) :
    ∃ t ⊆ Nat.divisors 39501, ∑ i ∈ t, i = x := by
  have small : ∀ i : Fin 7, i.val ∉ gaps →
      (subsetBits seed).testBit i.val = true := by decide +kernel
  obtain ⟨t, ht, he⟩ := testBit_subsetBits (ds := seed) (by decide +kernel)
    (small ⟨x,low⟩ ok)
  exact ⟨t, ht.trans (sub_seed (by decide) seed_dvd), he⟩

structure Wide (m : ℕ) : Prop where
  pos : 0 < m
  dv : 39501 ∣ m
  cv : ∃ U, 94*m ≤ 100*U ∧ Covered m.divisors 7 U

lemma initial : Wide 39501 :=
  ⟨by decide, dvd_refl _, 37292, by decide, seed_cover⟩

lemma Wide.add {m p : ℕ} (w : Wide m) (hp : p.Prime) (co : p.Coprime m)
    (room : 300*p+700 ≤ 94*m) (e : ℕ) : Wide (m*p^e) := by
  obtain ⟨U, width, hs⟩ := w.cv
  exact ⟨Nat.mul_pos w.pos (pow_pos hp.pos _), w.dv.trans (dvd_mul_right _ _),
    U*p^e, by simpa only [← mul_assoc] using Nat.mul_le_mul_right (p^e) width,
    cover_pow seed_near w.pos w.dv hp co (by omega) hs e⟩

def smallTest (p : ℕ) (ds : List ℕ) : Prop :=
  ds.Nodup ∧ (∀ d ∈ ds, d ∣ 39501 ∧ ¬p ∣ d) ∧
    ∀ i : Fin p, ∃ k : Fin 2, (subsetBits ds).testBit (i.val + p*k.val) = true

instance (p : ℕ) (ds : List ℕ) : Decidable (smallTest p ds) := by
  unfold smallTest
  infer_instance

lemma Wide.lift {m p : ℕ} (w : Wide m) (hp : 0 < p)
    (pl : p ≤ 19) {ds : List ℕ} (ok : smallTest p ds) : Wide (m*p) := by
  obtain ⟨U, width, hs⟩ := w.cv
  have pos := Nat.mul_pos w.pos hp
  have dv := w.dv.trans (dvd_mul_right m p)
  refine ⟨pos, dv, U*p, by simpa only [← mul_assoc] using Nat.mul_le_mul_right p width, ?_⟩
  intro x lo hi
  by_cases low : x ≤ 37292
  · exact widen pos dv seed_cover x lo low
  obtain ⟨k, hit⟩ := ok.2.2 ⟨x%p, Nat.mod_lt _ hp⟩
  obtain ⟨s, js, es⟩ := testBit_subsetBits ok.1 hit
  have hmod := Nat.mod_add_div x p
  have top : x / p ≤ U := (Nat.div_le_iff_le_mul hp).mpr (by omega)
  have bot : 9 ≤ x/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let y := x/p-k.val
  have yl : 7 ≤ y := by unfold y; omega
  have yu : y ≤ U := by unfold y; omega
  have ey : (x%p+p*k.val)+p*y = x := by
    rw [add_assoc, ← mul_add, show k.val+y=x/p by unfold y; omega]
    exact hmod
  obtain ⟨t, jt, et⟩ := hs y yl yu
  have dj : Disjoint s (t.image (p*·)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨u, _, rfl⟩ := mem_image.mp hd'
    exact (ok.2.1 _ (List.mem_toFinset.mp (js hd))).2 (dvd_mul_right _ _)
  refine ⟨s ∪ t.image (p*·), union_subset (js.trans (sub_seed pos ?_)) ?_, ?_⟩
  · exact fun d h => (ok.2.1 d h).1.trans dv
  · intro d hd
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors, mul_comm p]
    exact ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (jt hu)).1 p, pos.ne'⟩
  · rw [sum_union dj, sum_image (mul_right_injective₀ hp.ne').injOn, es, ← mul_sum, et, ey]

lemma base_wide {e0 e1 e2 e3 : ℕ} (h0 : e0 = 3) (h1 : e1 = 1) (h2 : e2 = 1) (h3 : 1 ≤ e3) :
    Wide (3^e0*7^e1*11^e2*19^e3) := by
  subst h0 h1 h2
  induction e3, h3 using Nat.le_induction with
  | base =>
    exact initial
  | succ e3 _ ih =>
    rw [pow_succ 19, ← mul_assoc]
    exact ih.lift (by decide) (by decide) (ds := [1,3,7,9,11,21]) (by decide +kernel)

lemma slot_wide {e0 e1 e2 e3 e4 : ℕ} (h0 : e0 = 3) (h1 : e1 = 1) (h2 : e2 = 1) (h3 : 1 ≤ e3) :
    Wide (3^e0*7^e1*11^e2*19^e3*61^e4) := by
  have w0 := base_wide h0 h1 h2 h3
  have hm0 : 39501 ≤ 3^e0*7^e1*11^e2*19^e3 := by
    exact Nat.le_of_dvd w0.pos w0.dv
  have w1 := w0.add (by decide : Nat.Prime 61) (((((by decide : Nat.Coprime 61 3).pow_right e0).mul_right ((by decide : Nat.Coprime 61 7).pow_right e1)).mul_right ((by decide : Nat.Coprime 61 11).pow_right e2)).mul_right ((by decide : Nat.Coprime 61 19).pow_right e3)) (by omega) e4
  exact w1

lemma base_formula (e0 e1 e2 e3 e4 : ℕ) :
    sigma 1 (3^e0*7^e1*11^e2*19^e3*61^e4) = sigma 1 (3^e0)*sigma 1 (7^e1)*sigma 1 (11^e2)*sigma 1 (19^e3)*sigma 1 (61^e4) := by
  have cp1 := ((by decide : Nat.Coprime 3 7).pow_left e0).pow_right e1
  have cp2 := (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 11).pow_left e0) ((by decide : Nat.Coprime 7 11).pow_left e1)).pow_right e2
  have cp3 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 19).pow_left e0) ((by decide : Nat.Coprime 7 19).pow_left e1)) ((by decide : Nat.Coprime 11 19).pow_left e2)).pow_right e3
  have cp4 := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((by decide : Nat.Coprime 3 61).pow_left e0) ((by decide : Nat.Coprime 7 61).pow_left e1)) ((by decide : Nat.Coprime 11 61).pow_left e2)) ((by decide : Nat.Coprime 19 61).pow_left e3)).pow_right e4
  rw [isMultiplicative_sigma.map_mul_of_coprime cp4, isMultiplicative_sigma.map_mul_of_coprime cp3, isMultiplicative_sigma.map_mul_of_coprime cp2, isMultiplicative_sigma.map_mul_of_coprime cp1]

lemma coprime {p e0 e1 e2 e3 e4 : ℕ} (hp : p.Prime) (lo : 165 ≤ p) :
    p.Coprime (3^e0*7^e1*11^e2*19^e3*61^e4) :=
  ((Nat.coprime_primes hp (by decide : Nat.Prime 3)).mpr (by omega)).pow_right e0
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr (by omega)).pow_right e1)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 11)).mpr (by omega)).pow_right e2)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 19)).mpr (by omega)).pow_right e3)
    |>.mul_right (((Nat.coprime_primes hp (by decide : Nat.Prime 61)).mpr (by omega)).pow_right e4)

structure Factors (m p0 p1 p2 p3 a0 a1 a2 : ℕ) : Prop where
  c0 : p0.Coprime (m)
  c1 : p1.Coprime (m*p0^a0)
  c2 : p2.Coprime (m*p0^a0*p1^a1)
  c3 : p3.Coprime (m*p0^a0*p1^a1*p2^a2)

lemma factors {e0 e1 e2 e3 e4 p0 p1 p2 p3 a0 a1 a2 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (lo : 165 ≤ p0) (o0 : p0 < p1) (o1 : p1 < p2) (o2 : p2 < p3) :
    Factors (3^e0*7^e1*11^e2*19^e3*61^e4) p0 p1 p2 p3 a0 a1 a2 := by
  constructor
  · exact coprime hp0 (by omega)
  · exact coprime hp1 (by omega)
      |>.mul_right (((Nat.coprime_primes hp1 hp0).mpr (by omega)).pow_right a0)
  · exact coprime hp2 (by omega)
      |>.mul_right (((Nat.coprime_primes hp2 hp0).mpr (by omega)).pow_right a0)
      |>.mul_right (((Nat.coprime_primes hp2 hp1).mpr (by omega)).pow_right a1)
  · exact coprime hp3 (by omega)
      |>.mul_right (((Nat.coprime_primes hp3 hp0).mpr (by omega)).pow_right a0)
      |>.mul_right (((Nat.coprime_primes hp3 hp1).mpr (by omega)).pow_right a1)
      |>.mul_right (((Nat.coprime_primes hp3 hp2).mpr (by omega)).pow_right a2)

lemma formula {m p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (g : Factors m p0 p1 p2 p3 a0 a1 a2) :
    sigma 1 (m*p0^a0*p1^a1*p2^a2*p3^a3) = sigma 1 m*sigma 1 (p0^a0)*sigma 1 (p1^a1)*sigma 1 (p2^a2)*sigma 1 (p3^a3) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (g.c3.symm.pow_right a3), isMultiplicative_sigma.map_mul_of_coprime (g.c2.symm.pow_right a2), isMultiplicative_sigma.map_mul_of_coprime (g.c1.symm.pow_right a1), isMultiplicative_sigma.map_mul_of_coprime (g.c0.symm.pow_right a0)]

def Ratio (A B t k : ℕ) : Prop := A*(t-1)^k < B*t^k

lemma start {A B : ℕ} (h : A < B) (t : ℕ) : Ratio A B t 0 := by
  simpa only [Ratio, pow_zero, mul_one] using h

lemma Ratio.remove {A B p e t k : ℕ} (h : Ratio (A*p^e) (B*sigma 1 (p^e)) t k)
    (hp : p.Prime) (pos : 1 < t) (lo : t ≤ p) : Ratio A B t (k+1) := by
  unfold Ratio at *
  apply (Nat.mul_lt_mul_right (pow_pos hp.pos e)).mp
  calc
    _ = A*p^e*(t-1)^k*(t-1) := by rw [pow_succ]; ring
    _ < B*sigma 1 (p^e)*t^k*(t-1) := Nat.mul_lt_mul_of_pos_right h (by omega)
    _ = B*t^k*((t-1)*sigma 1 (p^e)) := by ac_rfl
    _ ≤ B*t^k*(t*p^e) := Nat.mul_le_mul_left _ (upper hp pos lo e)
    _ = _ := by rw [pow_succ]; ring

lemma thin {t : ℕ} (ht : 1 < t) (k : ℕ) : t^k*t ≤ (t-1)^k*t+k*t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right t ih
    have x := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (Nat.sub_le t 1) k)
    have y := congrArg (fun u : ℕ => (t-1)^k*t*u)
      (show t = (t-1)+1 by omega)
    simp only [pow_succ]
    nlinarith only [h,x,y]

lemma Ratio.bound {A B t k : ℕ} (h : Ratio A B t k) (lt : B < A) (pos : 1 < t) :
    t ≤ k*A/(A-B) := by
  have z : A*t < B*t + k*A := by
    apply (Nat.mul_lt_mul_right (pow_pos (by omega : 0 < t) k)).mp
    calc
      _ = A*(t^k*t) := by ac_rfl
      _ ≤ A*((t-1)^k*t+k*t^k) := Nat.mul_le_mul_left _ (thin pos k)
      _ = A*(t-1)^k*t + k*A*t^k := by ring
      _ < B*t^k*t + k*A*t^k := Nat.add_lt_add_right
        (Nat.mul_lt_mul_of_pos_right h (by omega)) _
      _ = _ := by ring
  rw [Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt), Nat.mul_sub, mul_comm t A, mul_comm t B]
  omega

lemma front {m p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (lo : 165 ≤ p0) (o0 : p0 < p1) (o1 : p1 < p2) (o2 : p2 < p3)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hm0 : 2409561 ≤ m)
    (w : Wide m) (g : Factors m p0 p1 p2 p3 a0 a1 a2)
    (size : m*p0^a0*p1^a1*p2^a2*p3^a3 < 10^21) : Wide (m*p0^a0*p1^a1*p2^a2*p3^a3) := by
  have bp0 := pow_lower hp0.pos ha0
  have bp1 := pow_lower hp1.pos ha1
  have bp2 := pow_lower hp2.pos ha2
  have bp3 := pow_lower hp3.pos ha3
  have small := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 bp0) bp1) bp2) bp3).trans_lt size
  have w0 := w
  have lm0 := hm0
  have u0 : p0 < 4514 := by
    by_contra! h
    have bottom := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2409561:ℕ)) (show 4514 ≤ p0 by omega)) (show 4514 ≤ p1 by omega)) (show 4514 ≤ p2 by omega)) (show 4514 ≤ p3 by omega))
    exact absurd (bottom.trans_lt small) (by decide)
  have w1 := w0.add hp0 g.c0 (by omega) a0
  have lm1 : 397577565 ≤ m*p0^a0 :=
    Nat.mul_le_mul lm0 (le_trans (by omega : 165 ≤ p0) bp0)
  have u1 : p1 < 13600 := by
    by_contra! h
    have bottom := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2409561:ℕ)) (show 165 ≤ p0 by omega)) (show 13600 ≤ p1 by omega)) (show 13600 ≤ p2 by omega)) (show 13600 ≤ p3 by omega))
    exact absurd (bottom.trans_lt small) (by decide)
  have w2 := w1.add hp1 g.c1 (by omega) a1
  have lm2 : 65600298225 ≤ m*p0^a0*p1^a1 :=
    Nat.mul_le_mul lm1 (le_trans (by omega : 165 ≤ p1) bp1)
  have u2 : p2 < 123466 := by
    by_contra! h
    have bottom := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2409561:ℕ)) (show 165 ≤ p0 by omega)) (show 165 ≤ p1 by omega)) (show 123466 ≤ p2 by omega)) (show 123466 ≤ p3 by omega))
    exact absurd (bottom.trans_lt small) (by decide)
  have w3 := w2.add hp2 g.c2 (by omega) a2
  have lm3 : 10824049207125 ≤ m*p0^a0*p1^a1*p2^a2 :=
    Nat.mul_le_mul lm2 (le_trans (by omega : 165 ≤ p2) bp2)
  have u3 : p3 < 92386868 := by
    by_contra! h
    have bottom := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2409561:ℕ)) (show 165 ≤ p0 by omega)) (show 165 ≤ p1 by omega)) (show 165 ≤ p2 by omega)) (show 92386868 ≤ p3 by omega))
    exact absurd (bottom.trans_lt small) (by decide)
  have w4 := w3.add hp3 g.c3 (by omega) a3
  exact w4

def limit : ℕ := 2000000000000000000000
def smallFac : ℕ := 2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000
lemma smallFac_eq : smallFac = Nat.factorial 68 := by decide +kernel

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => p*geom p i+1

def powers (A B p k : ℕ) (next : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i =>
    let X := A*p^i
    let Y := B*geom p i
    decide (limit ≤ X*p^k) ||
      ((decide (X ≤ Y) || next X Y) &&
        powers A B p k next n (i+1))

def run (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => f (i+n) && run f n i

def progress (k lo hi : ℕ) (f : ℕ → Bool) :=
  run (fun i => f (k*i+1)) (hi/k+1-lo/k) (lo/k)

def coeff (B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x, _ => x
  | n+1, a, b, x, y =>
    if b = 0 then x else coeff B n b (a%b) y ((x+B-(a/b*y)%B)%B)

def residue (A B E : ℕ) : Prop :=
  let z := coeff B 90 B A 0 1
  0 < z*E%B ∧ z*E%B + z*A%B * (limit/A) < B

instance (A B E : ℕ) : Decidable (residue A B E) := by unfold residue; infer_instance

def blocked (A B : ℕ) : Bool :=
  gaps.all fun E => decide (¬ Nat.gcd (2*A) B ∣ E+A ∨ residue A B E)

def top (k _L A B : ℕ) := min ((k+2)*A/(A-B)) (Nat.nthRoot (k+2) (limit/A))

def search : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, A, B => blocked A B
  | k+1, L, A, B =>
    blocked A B || progress 2 L (top k L A B) fun p =>
      (Nat.gcd p smallFac != 1) ||
        powers A B p (k+1) (search k (p+1)) 7 1

def beginRow (e0 e1 e2 e3 e4 : ℕ) : Bool :=
  let A := 2*(3^e0*7^e1*11^e2*19^e3*61^e4)
  let B := geom 3 e0*geom 7 e1*geom 11 e2*geom 19 e3*geom 61 e4
  decide (limit ≤ A*165^4) || decide (A ≤ B) || search 3 165 A B

lemma geom_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    geom p e = sigma 1 (p^e) := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom, ih, sigma_prime_pow_succ hp]

lemma powers_ok {A B p k n i e : ℕ} {f : ℕ → ℕ → Bool}
    (ok : powers A B p k f n i = true) (hp : p.Prime)
    (lo : i ≤ e) (hi : e < i+n) (size : A*p^e*p^k < limit)
    (v : B*sigma 1 (p^e) < A*p^e) : f (A*p^e) (B*sigma 1 (p^e)) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [powers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      geom_eq hp] at ok
    rcases ok with big | ⟨tested,rest⟩
    · have bad := Nat.mul_le_mul_right (p^k)
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp.pos lo))
      exact False.elim ((not_lt_of_ge (big.trans bad)) size)
    rcases lo.eq_or_lt with rfl | h
    · exact tested.resolve_left v.not_ge
    exact ih rest h (by omega)

lemma run_ok {n i j : ℕ} {f : ℕ → Bool} (h : run f n i = true)
    (lo : i ≤ j) (hi : j < i+n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    rcases (show j ≤ i+n by omega).eq_or_lt with rfl|lt
    · exact h.1
    · exact ih h.2 lt

lemma progress_ok {k l u t : ℕ} {f : ℕ → Bool} (h : progress k l u f = true)
    (ht : t%k = 1) (lo : l ≤ t) (hi : t ≤ u) : f t = true := by
  have eq : k*(t/k)+1 = t := by
    rw [add_comm, ← ht]
    exact Nat.mod_add_div _ _
  have test := run_ok h (Nat.div_le_div_right lo)
    (by have : t/k ≤ u/k := Nat.div_le_div_right hi; omega)
  simpa only [eq] using test

lemma residue_sound {A B E M : ℕ} (check : residue A B E) (pa : 0 < A)
    (size : A*M < limit) (dv : B ∣ E + A*M) : False := by
  let z := coeff B 90 B A 0 1
  obtain ⟨pos, cap⟩ : 0 < z*E%B ∧ z*E%B + z*A%B * (limit/A) < B := check
  have upper : M ≤ limit/A := (Nat.le_div_iff_mul_le pa).mpr (by rw [mul_comm]; exact size.le)
  have lt : z*E%B + z*A%B*M < B :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) _).trans_lt cap
  have eq : z*E%B + z*A%B*M ≡ 0 [MOD B] := by
    apply ((Nat.mod_modEq (z*E) B).add ((Nat.mod_modEq (z*A) B).mul_right M)).trans
    rw [mul_assoc, ← mul_add]
    exact (dv.trans (dvd_mul_left _ z)).modEq_zero_nat
  exact lt.not_ge (Nat.le_of_dvd (by omega) (Nat.modEq_zero_iff_dvd.mp eq))

lemma forced_gcd {A B E M N : ℕ} (h : E+A*M = B*N) : Nat.gcd A B ∣ E := by
  apply (Nat.dvd_add_left ((Nat.gcd_dvd_left A B).trans (dvd_mul_right _ M))).mp
  rw [h]
  exact (Nat.gcd_dvd_right A B).trans (dvd_mul_right _ _)

lemma exp_bound {A t e k : ℕ} (pa : 4819122 ≤ A) (lo : 165 ≤ t) (size : A*t^e*t^k < limit) :
    e < 8 := by
  by_contra! high
  have mono := Nat.mul_le_mul pa ((Nat.pow_le_pow_left lo 8).trans
    (Nat.pow_le_pow_right (by omega) high))
  have bound := (mono.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < t) k))).trans_lt size
  exact absurd bound (by decide)

lemma peel {A p t k e : ℕ} (hp : 0 < p) (he : 0 < e) (lo : t ≤ p)
    (lt : A*p^e*t^k < limit) : A*t^(k+1) < limit := by
  rw [pow_succ', ← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A (lo.trans (pow_lower hp he)))).trans_lt lt

lemma odd_gcd {A B E M N : ℕ} (om : Odd M) (eq : E+A*M = B*N) :
    Nat.gcd (2*A) B ∣ E+A := by
  obtain ⟨m,rfl⟩ := om
  apply forced_gcd (M := m) (N := N)
  rw [← eq]
  ring

structure Prefix (A B E : ℕ) : Prop where
  pos : 4819122 ≤ A
  lt : B < A
  rem : ∃ M N : ℕ, Odd M ∧ A*M < limit ∧ E+A*M = B*N

lemma Prefix.back {A B E x y : ℕ} (h : Prefix (A*x) (B*y) E) (pa : 2*2409561 ≤ A) (lt : B < A)
    (ox : Odd x) :
    Prefix A B E := by
  obtain ⟨M,N,om,small,eq⟩ := h.rem
  refine ⟨pa, lt, x*M, y*N, ox.mul om, ?_, ?_⟩
  · rwa [← mul_assoc]
  · rwa [← mul_assoc, ← mul_assoc]

lemma Prefix.open_branch {A B E : ℕ} (h : Prefix A B E) (bad : E ∈ gaps)
    (chk : blocked A B = true) : False := by
  obtain ⟨M,N,om,small,eq⟩ := h.rem
  have dv := odd_gcd om eq
  have hit : B ∣ E+A*M := ⟨N,eq⟩
  rw [blocked, List.all_eq_true] at chk
  have pass := of_decide_eq_true (chk E bad)
  exact residue_sound (pass.resolve_left (not_not.mpr dv)) (by have := h.pos; omega) small hit

lemma top_ok {k L A B p : ℕ} (_low : 165 ≤ L) (_lo : L ≤ p) (lt : B < A)
    (ratio : Ratio A B p (k+2)) (size : A*p^(k+2) < limit) : p ≤ top k L A B := by
  apply le_min (ratio.bound lt (by omega))
  rw [Nat.le_nthRoot_iff (by omega), Nat.le_div_iff_mul_le (by omega : 0 < A)]
  rw [mul_comm]
  exact size.le

lemma advance {k L A B p e E : ℕ} (hp : p.Prime) (he : 0 < e)
    (low : 165 ≤ L) (lo : L ≤ p)
    (bad : E ∈ gaps) (before : Prefix A B E)
    (after : Prefix (A*p^e) (B*sigma 1 (p^e)) E)
    (ratio : Ratio A B p (k+2))
    (size : A*p^e*p^(k+1) < limit)
    (chk : search (k+1) L A B = true) :
    search k (p+1) (A*p^e) (B*sigma 1 (p^e)) = true := by
  rw [search, Bool.or_eq_true] at chk
  have up := top_ok low lo before.lt ratio (peel hp.pos he le_rfl size)
  have pd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have test := progress_ok (chk.resolve_left (before.open_branch bad)) pd lo up
  have co : Nat.Coprime p smallFac := by
    rw [smallFac_eq, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega
  rw [Bool.or_eq_true, bne_iff_ne] at test
  exact powers_ok (test.resolve_left (not_not.mpr co)) hp he
    (exp_bound before.pos (low.trans lo) size) size after.lt

def checkSlot (e0 e1 e2 e3 e4 : ℕ) : Bool := beginRow e0 e1 e2 e3 e4

set_option maxRecDepth 35000 in
set_option maxHeartbeats 200000000 in
lemma checked : ∀ e0 ∈ List.range' 3 1, ∀ e1 ∈ List.range' 1 1, ∀ e2 ∈ List.range' 1 1, ∀ e3 ∈ List.range' 1 5, ∀ e4 ∈ List.range' 1 4, beginRow e0 e1 e2 e3 e4 = true := by
  rw [show List.range' 3 1 = [3] by decide +kernel, show List.range' 1 1 = [1] by decide +kernel, show List.range' 1 5 = [1,2,3,4,5] by decide +kernel]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

lemma initial_search {A B e0 e1 e2 e3 e4 : ℕ} (h0 : e0 = 3) (h1 : e1 = 1) (h2 : e2 = 1) (h3 : 1 ≤ e3) (h4 : 1 ≤ e4)
    (a0 : A = 2*(3^e0*7^e1*11^e2*19^e3*61^e4))
    (b0 : B = sigma 1 (3^e0)*sigma 1 (7^e1)*sigma 1 (11^e2)*sigma 1 (19^e3)*sigma 1 (61^e4))
    (lt : B < A) (size : A*165^4 < limit) : search 3 165 A B = true := by
  have small := size
  rw [a0] at small
  have u0 : e0 < 4 := by omega
  have u1 : e1 < 2 := by omega
  have u2 : e2 < 2 := by omega
  have u3 : e3 < 6 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (165^4) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) (le_of_eq h0.symm)) (Nat.pow_le_pow_right (by decide : 0 < 7) (le_of_eq h1.symm))) (Nat.pow_le_pow_right (by decide : 0 < 11) (le_of_eq h2.symm))) (Nat.pow_le_pow_right (by decide : 0 < 19) h)) (Nat.pow_le_pow_right (by decide : 0 < 61) h4)))
    exact absurd (low.trans_lt small) (by decide)
  have u4 : e4 < 5 := by
    by_contra! h
    have low := Nat.mul_le_mul_right (165^4) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) (le_of_eq h0.symm)) (Nat.pow_le_pow_right (by decide : 0 < 7) (le_of_eq h1.symm))) (Nat.pow_le_pow_right (by decide : 0 < 11) (le_of_eq h2.symm))) (Nat.pow_le_pow_right (by decide : 0 < 19) h3)) (Nat.pow_le_pow_right (by decide : 0 < 61) h)))
    exact absurd (low.trans_lt small) (by decide)
  have h := checked e0 (List.mem_range'_1.mpr ⟨by omega, u0⟩) e1 (List.mem_range'_1.mpr ⟨by omega, u1⟩) e2 (List.mem_range'_1.mpr ⟨by omega, u2⟩) e3 (List.mem_range'_1.mpr ⟨h3, u3⟩) e4 (List.mem_range'_1.mpr ⟨h4, u4⟩)
  simp only [beginRow, geom_eq (by decide : Nat.Prime 3), geom_eq (by decide : Nat.Prime 7), geom_eq (by decide : Nat.Prime 11), geom_eq (by decide : Nat.Prime 19), geom_eq (by decide : Nat.Prime 61),
    ← a0, ← b0, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left (by omega)

set_option maxHeartbeats 2400000 in
lemma by_prefix {A B E p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (lo : 165 ≤ p0) (o0 : p0 < p1) (o1 : p1 < p2) (o2 : p2 < p3)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (pa0 : 4819122 ≤ A)
    (size : A*p0^a0*p1^a1*p2^a2*p3^a3 < limit)
    (eq : E+A*p0^a0*p1^a1*p2^a2*p3^a3 = B*sigma 1 (p0^a0)*sigma 1 (p1^a1)*sigma 1 (p2^a2)*sigma 1 (p3^a3))
    (bad : E ∈ gaps)
    (init : A*165^4 < limit → search 3 165 A B = true)
    (h0 : B < A)
    (h1 : B*sigma 1 (p0^a0) < A*p0^a0)
    (h2 : B*sigma 1 (p0^a0)*sigma 1 (p1^a1) < A*p0^a0*p1^a1)
    (h3 : B*sigma 1 (p0^a0)*sigma 1 (p1^a1)*sigma 1 (p2^a2) < A*p0^a0*p1^a1*p2^a2)
    : False := by
  have posE : 0 < E := by
    have h : ∀ e ∈ gaps, 0 < e := by decide +kernel
    exact h E bad
  have ab : A*p0^a0*p1^a1*p2^a2*p3^a3 < B*sigma 1 (p0^a0)*sigma 1 (p1^a1)*sigma 1 (p2^a2)*sigma 1 (p3^a3) := by omega
  have pa1 : 4819122 ≤ A*p0^a0 :=
    pa0.trans (Nat.le_mul_of_pos_right _ (pow_pos hp0.pos _))
  have pa2 : 4819122 ≤ A*p0^a0*p1^a1 :=
    pa1.trans (Nat.le_mul_of_pos_right _ (pow_pos hp1.pos _))
  have pa3 : 4819122 ≤ A*p0^a0*p1^a1*p2^a2 :=
    pa2.trans (Nat.le_mul_of_pos_right _ (pow_pos hp2.pos _))
  have pre3 : Prefix (A*p0^a0*p1^a1*p2^a2) (B*sigma 1 (p0^a0)*sigma 1 (p1^a1)*sigma 1 (p2^a2)) E :=
    ⟨pa3, h3, p3^a3, sigma 1 (p3^a3), (hp3.odd_of_ne_two (by omega)).pow, size, eq⟩
  have pre2 := pre3.back pa2 h2 (hp2.odd_of_ne_two (by omega)).pow
  have pre1 := pre2.back pa1 h1 (hp1.odd_of_ne_two (by omega)).pow
  have pre0 := pre1.back pa0 h0 (hp0.odd_of_ne_two (by omega)).pow
  have ratio3 {v : ℕ} (pv : 1 < v) (le : v ≤ p3) :
      Ratio (A*p0^a0*p1^a1*p2^a2) (B*sigma 1 (p0^a0)*sigma 1 (p1^a1)*sigma 1 (p2^a2)) v 1 :=
    (start ab v).remove hp3 pv le
  have sz3 {v : ℕ} (le : v ≤ p3) : A*p0^a0*p1^a1*p2^a2*v^1 < limit :=
    peel (k := 0) hp3.pos ha3 le (by simpa only [pow_zero,mul_one] using size)
  have ratio2 {v : ℕ} (pv : 1 < v) (le : v ≤ p2) :
      Ratio (A*p0^a0*p1^a1) (B*sigma 1 (p0^a0)*sigma 1 (p1^a1)) v 2 :=
    (ratio3 pv (le.trans o2.le)).remove hp2 pv le
  have sz2 {v : ℕ} (le : v ≤ p2) : A*p0^a0*p1^a1*v^2 < limit :=
    peel (k := 1) hp2.pos ha2 le (sz3 (le.trans o2.le))
  have ratio1 {v : ℕ} (pv : 1 < v) (le : v ≤ p1) :
      Ratio (A*p0^a0) (B*sigma 1 (p0^a0)) v 3 :=
    (ratio2 pv (le.trans o1.le)).remove hp1 pv le
  have sz1 {v : ℕ} (le : v ≤ p1) : A*p0^a0*v^3 < limit :=
    peel (k := 2) hp1.pos ha1 le (sz2 (le.trans o1.le))
  have ratio0 {v : ℕ} (pv : 1 < v) (le : v ≤ p0) :
      Ratio (A) (B) v 4 :=
    (ratio1 pv (le.trans o0.le)).remove hp0 pv le
  have test0 := init (peel (k := 3) hp0.pos ha0 lo (sz1 (lo.trans o0.le)))
  have test1 := advance (k := 2) hp0 ha0 le_rfl lo bad pre0 pre1
    (ratio0 hp0.one_lt le_rfl) (sz1 o0.le) test0
  have test2 := advance (k := 1) hp1 ha1 (by omega) o0 bad pre1 pre2
    (ratio1 hp1.one_lt le_rfl) (sz2 o1.le) test1
  have test3 := advance (k := 0) hp2 ha2 (by omega) o1 bad pre2 pre3
    (ratio2 hp2.one_lt le_rfl) (sz3 o2.le) test2
  exact pre3.open_branch bad test3

lemma shorter {X p e : ℕ} (px : 0 < X) (hp : p.Prime) (he : 0 < e)
    (h : ∀ x ∈ (X*p^e).properDivisors, x.Deficient) :
    sigma 1 X < 2*X ∧ ∀ x ∈ X.properDivisors, x.Deficient := by
  have small := Nat.mul_lt_mul_of_pos_left (hp.one_lt.trans_le (pow_lower hp.pos he)) px
  rw [mul_one] at small
  refine ⟨deficient_part h (dvd_mul_right _ _) small, ?_⟩
  intro x hx
  obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp hx
  exact h x (Nat.mem_properDivisors.mpr ⟨dv.trans (dvd_mul_right _ _), lt.trans small⟩)

lemma slot_lower {e0 e1 e2 e3 e4 : ℕ} (h0 : e0 = 3) (h1 : e1 = 1) (h2 : e2 = 1) (h3 : 1 ≤ e3) (h4 : 1 ≤ e4) :
    2409561 ≤ 3^e0*7^e1*11^e2*19^e3*61^e4 := by
  exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) (le_of_eq h0.symm)) (Nat.pow_le_pow_right (by decide : 0 < 7) (le_of_eq h1.symm))) (Nat.pow_le_pow_right (by decide : 0 < 11) (le_of_eq h2.symm))) (Nat.pow_le_pow_right (by decide : 0 < 19) h3)) (Nat.pow_le_pow_right (by decide : 0 < 61) h4))

set_option maxHeartbeats 3000000 in
lemma missing {e0 e1 e2 e3 e4 p0 p1 p2 p3 a0 a1 a2 a3 E : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (lo : 165 ≤ p0) (o0 : p0 < p1) (o1 : p1 < p2) (o2 : p2 < p3)
    (h0 : e0 = 3) (h1 : e1 = 1) (h2 : e2 = 1) (h3 : 1 ≤ e3) (h4 : 1 ≤ e4)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (size : 3^e0*7^e1*11^e2*19^e3*61^e4*p0^a0*p1^a1*p2^a2*p3^a3 < 10^21)
    (defi : ∀ z ∈ (3^e0*7^e1*11^e2*19^e3*61^e4*p0^a0*p1^a1*p2^a2*p3^a3).properDivisors, z.Deficient)
    (eq : E+2*(3^e0*7^e1*11^e2*19^e3*61^e4*p0^a0*p1^a1*p2^a2*p3^a3) = sigma 1 (3^e0*7^e1*11^e2*19^e3*61^e4*p0^a0*p1^a1*p2^a2*p3^a3))
    (bad : E ∈ gaps) : False := by
  let m := 3^e0*7^e1*11^e2*19^e3*61^e4
  have g : Factors m p0 p1 p2 p3 a0 a1 a2 := factors hp0 hp1 hp2 hp3 lo o0 o1 o2
  have pos0 : 0 < m := by unfold m; positivity
  have pos1 := Nat.mul_pos pos0 (pow_pos hp0.pos a0)
  have m1 : sigma 1 (m*p0^a0) = sigma 1 m*sigma 1 (p0^a0) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.c0.symm.pow_right a0)]
  have pos2 := Nat.mul_pos pos1 (pow_pos hp1.pos a1)
  have m2 : sigma 1 (m*p0^a0*p1^a1) = sigma 1 m*sigma 1 (p0^a0)*sigma 1 (p1^a1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.c1.symm.pow_right a1), m1]
  have pos3 := Nat.mul_pos pos2 (pow_pos hp2.pos a2)
  have m3 : sigma 1 (m*p0^a0*p1^a1*p2^a2) = sigma 1 m*sigma 1 (p0^a0)*sigma 1 (p1^a1)*sigma 1 (p2^a2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (g.c2.symm.pow_right a2), m2]
  change ∀ z ∈ (m*p0^a0*p1^a1*p2^a2*p3^a3).properDivisors, z.Deficient at defi
  obtain ⟨hd3, d3⟩ := shorter pos3 hp3 ha3 defi
  rw [m3] at hd3
  obtain ⟨hd2, d2⟩ := shorter pos2 hp2 ha2 d3
  rw [m2] at hd2
  obtain ⟨hd1, d1⟩ := shorter pos1 hp1 ha1 d2
  rw [m1] at hd1
  obtain ⟨hd0, _⟩ := shorter pos0 hp0 ha0 d1
  have small := Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)
  change 2*(m*p0^a0*p1^a1*p2^a2*p3^a3) < limit at small
  change E+2*(m*p0^a0*p1^a1*p2^a2*p3^a3) = sigma 1 (m*p0^a0*p1^a1*p2^a2*p3^a3) at eq
  rw [formula g] at eq
  simp only [← mul_assoc] at hd1 hd2 hd3 small eq
  have hm0 : 2409561 ≤ m := slot_lower h0 h1 h2 h3 h4
  have test := initial_search h0 h1 h2 h3 h4 (show 2*m = 2*(3^e0*7^e1*11^e2*19^e3*61^e4) from rfl)
    (base_formula e0 e1 e2 e3 e4) hd0
  exact by_prefix hp0 hp1 hp2 hp3 lo o0 o1 o2 ha0 ha1 ha2 ha3 (by omega) small eq bad test hd0 hd1 hd2 hd3

lemma exclude {e0 e1 e2 e3 e4 p0 p1 p2 p3 a0 a1 a2 a3 : ℕ}
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (lo : 165 ≤ p0) (o0 : p0 < p1) (o1 : p1 < p2) (o2 : p2 < p3)
    (h0 : e0 = 3) (h1 : e1 = 1) (h2 : e2 = 1) (h3 : 1 ≤ e3) (h4 : 1 ≤ e4)
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (size : 3^e0*7^e1*11^e2*19^e3*61^e4*p0^a0*p1^a1*p2^a2*p3^a3 < 10^21)
    (hw : (3^e0*7^e1*11^e2*19^e3*61^e4*p0^a0*p1^a1*p2^a2*p3^a3).Weird)
    (defi : ∀ z ∈ (3^e0*7^e1*11^e2*19^e3*61^e4*p0^a0*p1^a1*p2^a2*p3^a3).properDivisors, z.Deficient) : False := by
  let m := 3^e0*7^e1*11^e2*19^e3*61^e4
  let T := m*p0^a0*p1^a1*p2^a2
  let n := T*p3^a3
  have g : Factors m p0 p1 p2 p3 a0 a1 a2 := factors hp0 hp1 hp2 hp3 lo o0 o1 o2
  have w : Wide m := slot_wide h0 h1 h2 h3
  have hm0 : 2409561 ≤ m := slot_lower h0 h1 h2 h3 h4
  have ab : 2*n < sigma 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have h : n.Abundant := hw.1
    unfold Nat.Abundant at h
    omega
  have wn : Wide n := front hp0 hp1 hp2 hp3 lo o0 o1 o2 ha0 ha1 ha2 ha3 hm0 w g size
  have pt : 0 < T := Nat.pos_of_dvd_of_pos (dvd_mul_right _ (p3^a3)) wn.pos
  let E := sigma 1 n - 2*n
  have bound : E < 2*T := excess_bound rfl hp3 pt ha3 g.c3 ab defi
  have big : 3*T ≤ n := by
    unfold n
    rw [mul_comm]
    exact Nat.mul_le_mul_left T ((by omega : 3 ≤ p3).trans (pow_lower hp3.pos ha3))
  have eq : E+2*n = sigma 1 n := Nat.sub_add_cancel ab.le
  have below : E < n := by omega
  apply hw.2
  by_cases small : E < 7
  · have avoid := missing hp0 hp1 hp2 hp3 lo o0 o1 o2 h0 h1 h2 h3 h4 ha0 ha1 ha2 ha3 size defi eq
    exact omit_excess wn.pos wn.dv below eq (seed_low small avoid)
  obtain ⟨U,width,cover⟩ := wn.cv
  exact omit_excess wn.pos (dvd_refl _) below eq (cover E (by omega) (by omega))

end FourFrom165

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro xs ys hslots _
  obtain ⟨hx, hy, len⟩ := hslots
  obtain ⟨⟨v0, e0⟩, xs0, hs0, hx0, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨⟨v1, e1⟩, xs1, hs1, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx0
  obtain ⟨⟨v2, e2⟩, xs2, hs2, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨⟨v3, e3⟩, xs3, hs3, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  obtain ⟨⟨v4, e4⟩, xs4, hs4, hx4, rfl⟩ := List.forall₂_cons_left_iff.mp hx3
  obtain rfl := List.forall₂_nil_left_iff.mp hx4
  obtain ⟨⟨p0, a0⟩, ys0, rfl⟩ := List.exists_cons_of_ne_nil (show ys ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨p1, a1⟩, ys1, rfl⟩ := List.exists_cons_of_ne_nil (show ys0 ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨p2, a2⟩, ys2, rfl⟩ := List.exists_cons_of_ne_nil (show ys1 ≠ [] by
    intro h; simp [h] at len)
  obtain ⟨⟨p3, a3⟩, ys3, rfl⟩ := List.exists_cons_of_ne_nil (show ys2 ≠ [] by
    intro h; simp [h] at len)
  have hnil : ys3 = [] := by simpa using len
  subst ys3
  dsimp only at hs0 hs1 hs2 hs3 hs4
  obtain ⟨_, rfl, _, tie0⟩ := hs0
  have h0 : e0 = 3 := (tie0 rfl).symm
  obtain ⟨_, rfl, _, tie1⟩ := hs1
  have h1 : e1 = 1 := (tie1 rfl).symm
  obtain ⟨_, rfl, _, tie2⟩ := hs2
  have h2 : e2 = 1 := (tie2 rfl).symm
  obtain ⟨_, rfl, h3, _⟩ := hs3
  obtain ⟨_, rfl, h4, _⟩ := hs4
  dsimp only [List.foldr] at hy
  obtain ⟨lo, _, hp0, _, ha0, o0, _, hp1, _, ha1, o1, _, hp2, _, ha2, o2, _, hp3, _, ha3, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc]
  exact FourFrom165.exclude hp0 hp1 hp2 hp3 lo (by omega) (by omega) (by omega)
    h0 h1 h2 h3 h4 ha0 ha1 ha2 ha3
