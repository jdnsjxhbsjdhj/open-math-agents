import OMAReductions.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R2

-- Step Erdos897.erdos_897.variants.parts.ii.R1.H1.R2.H2: hypothesis H2 of reduction Erdos897.erdos_897.variants.parts.ii.R1.H1.R2
-- Credit: @istamenkovic

/- Oscillating factorial means for positive completely additive functions.
Use the prime_mean lemma of @erubboli in the parent reduction (#365136).
The estimates below do not require the polylogarithmic hypothesis.
The product of i*L-1 for 1 ≤ i ≤ L divides (L!)^5 times a product of
at most L primes, each at most L². Apply this with L a power of a. -/

open Finset
namespace OscMean

/- A common divisor of two terms divides the distance of their indices. -/
lemma small_gap {L i j d : ℕ} (hL : 2 ≤ L) (hi : 1 ≤ i)
    (h₁ : d ∣ i*L-1) (h₂ : d ∣ j*L-1) : d ∣ j-i := by
  have h := Nat.dvd_sub (dvd_mul_of_dvd_right h₂ i) (dvd_mul_of_dvd_right h₁ j)
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one,
    ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm j i] at h
  have hle : j ≤ i*j*L := by
    exact (Nat.le_mul_of_pos_left j hi).trans (Nat.le_mul_of_pos_right _ (by omega))
  rwa [show i*j*L-i-(i*j*L-j) = j-i by omega] at h

/- If b is the exponent in L!, then p^(b+1) exceeds L. -/
lemma small_peak {L p y : ℕ} (hp : p.Prime) (hle : p ≤ L)
    (hy : 0 < y) (hy₂ : y ≤ L^2) :
    y.factorization p ≤ 3 * L.factorial.factorization p := by
  let b := L.factorial.factorization p
  have hn := (Nat.factorial_pos L).ne'
  have hb : 1 ≤ b := (hp.dvd_iff_one_le_factorization hn).mp (Nat.dvd_factorial hp.pos hle)
  have hpow : L < p^(b+1) := by
    by_contra! h
    have hh : b+1 ≤ b := (hp.pow_dvd_iff_le_factorization hn).mp
      (Nat.dvd_factorial (pow_pos hp.pos _) h)
    omega
  have hmax : y < p^((b+1)*2) := by
    rw [pow_mul]
    exact hy₂.trans_lt (Nat.pow_lt_pow_left hpow (by decide))
  have hlt : y.factorization p < (b+1)*2 := by
    by_contra! h
    exact hmax.not_ge (Nat.le_of_dvd hy ((hp.pow_dvd_iff_le_factorization hy.ne').mpr h))
  change y.factorization p ≤ 3*b
  omega

/- On each side of an index attaining the maximal valuation, charge the
remaining terms to distinct distances in [1,L]. -/
theorem small_val {L p : ℕ} (hL : 2 ≤ L) (hp : p.Prime) (hle : p ≤ L) :
    (∏ i ∈ Icc 1 L, (i*L-1)).factorization p ≤ 5 * L.factorial.factorization p := by
  let S := Icc 1 L
  let v := fun i : ℕ => (i*L-1).factorization p
  have pos (i : ℕ) (hi : i ∈ S) : 0 < i*L-1 := by
    have := Nat.le_mul_of_pos_left L (mem_Icc.mp hi).1
    omega
  have nonempty : S.Nonempty := ⟨1, mem_Icc.mpr (by omega)⟩
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image v nonempty
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have peak : v j ≤ 3 * L.factorial.factorization p := by
    apply small_peak hp hle (pos j hj)
    rw [sq]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right L hj₂)
  have totals : (∑ x ∈ S, x.factorization p) = L.factorial.factorization p := by
    have he : (∏ x ∈ S, x) = L.factorial := by
      have hS : S = Ico 1 (L + 1) := by ext; simp [S]
      rw [hS, prod_Ico_id_eq_factorial]
    have hpos (x : ℕ) (hx : x ∈ S) : x ≠ 0 :=
      ne_of_gt (show 0 < x from (mem_Icc.mp hx).1)
    rw [← Nat.factorization_prod_apply (g := fun x => x) hpos, he]
  have side (T : Finset ℕ) (d : ℕ → ℕ) (hinj : Set.InjOn d (T : Set ℕ))
      (h : ∀ i ∈ T, i ∈ S ∧ d i ∈ S ∧ (d i = j-i ∨ d i = i-j)) :
      ∑ i ∈ T, v i ≤ L.factorial.factorization p := by
    have hsub : T.image d ⊆ S := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (h i hi).2.1
    calc
      _ ≤ ∑ i ∈ T, (d i).factorization p := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiS,hdS,hd⟩ := h i hi
        have hi₁ := (mem_Icc.mp hiS).1
        have hd₁ : 0 < d i := (mem_Icc.mp hdS).1
        have hv : p^(v i) ∣ i*L-1 := (hp.pow_dvd_iff_le_factorization (pos i hiS).ne').mpr le_rfl
        have hw : p^(v i) ∣ j*L-1 := (hp.pow_dvd_iff_le_factorization (pos j hj).ne').mpr
          (hmax i hiS)
        apply (hp.pow_dvd_iff_le_factorization hd₁.ne').mp
        rcases hd with hd | hd
        · rw [hd]; exact small_gap hL hi₁ hv hw
        · rw [hd]; exact small_gap hL hj₁ hw hv
      _ = ∑ x ∈ T.image d, x.factorization p := by rw [sum_image hinj]
      _ ≤ ∑ x ∈ S, x.factorization p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = _ := totals
  have left : (∑ i ∈ (S.erase j).filter (· < j), v i) ≤ L.factorial.factorization p := by
    apply side _ (fun i => j-i)
    · intro i hi k hk he
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hk).2
      dsimp at he
      omega
    · intro i hi
      obtain ⟨hi,hlt⟩ := mem_filter.mp hi
      exact ⟨(mem_erase.mp hi).2, mem_Icc.mpr (by omega), Or.inl rfl⟩
  have right : (∑ i ∈ (S.erase j).filter (fun i => ¬ i < j), v i) ≤ L.factorial.factorization p := by
    apply side _ (fun i => i-j)
    · intro i hi k hk he
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hk).2
      dsimp at he
      omega
    · intro i hi
      obtain ⟨hi,hlt⟩ := mem_filter.mp hi
      obtain ⟨hne,hS⟩ := mem_erase.mp hi
      have := (mem_Icc.mp hS).2
      exact ⟨hS, mem_Icc.mpr (by omega), Or.inr rfl⟩
  rw [Nat.factorization_prod_apply (fun i hi => (pos i hi).ne')]
  change ∑ i ∈ S, v i ≤ _
  rw [← sum_erase_add _ _ hj, ← sum_filter_add_sum_filter_not _ (fun i => i < j)]
  omega

end OscMean

open Finset

namespace OscMean

/-- A factor above the threshold leaves a cofactor below it, so one
prime suffices to retain all the large prime multiplicities. -/
lemma retain_large {L n : ℕ} (hn : 0 < n) (hb : n < L^2) :
    ∃ q : ℕ, (q = 1 ∨ (q.Prime ∧ q ≤ L^2)) ∧
      ∀ p : ℕ, p.Prime → L < p → n.factorization p = q.factorization p := by
  by_cases he : ∃ q : ℕ, q.Prime ∧ L < q ∧ q ∣ n
  · obtain ⟨q,hq,hl,hd⟩ := he
    refine ⟨q, .inr ⟨hq, (Nat.le_of_dvd hn hd).trans hb.le⟩, ?_⟩
    obtain ⟨m,rfl⟩ := hd
    have hm : m < L := by
      by_contra! h
      exact hb.not_ge (by rw [sq]; exact Nat.mul_le_mul hl.le h)
    intro p _ hp
    rw [Nat.factorization_mul hq.ne_zero (right_ne_zero_of_mul hn.ne'),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_lt (hm.trans hp), add_zero]
  · refine ⟨1, .inl rfl, ?_⟩
    intro p hp hl
    have hn' : ¬ p ∣ n := fun hd => he ⟨p,hp,hl,hd⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hn', Nat.factorization_eq_zero_of_lt hp.one_lt]

theorem cover {L : ℕ} (hL : 2 ≤ L)
    (small : ∀ p : ℕ, p.Prime → p ≤ L →
      (∏ i ∈ Icc 1 L, (i*L-1)).factorization p ≤ 5 * L.factorial.factorization p) :
    ∃ r : ℕ → ℕ, (∀ i ∈ Icc 1 L, r i = 1 ∨ ((r i).Prime ∧ r i ≤ L^2)) ∧
      (∏ i ∈ Icc 1 L, (i*L-1)) ∣ L.factorial^5 * ∏ i ∈ Icc 1 L, r i := by
  have pos (i : ℕ) (hi : i ∈ Icc 1 L) : 0 < i*L-1 := by
    have := Nat.le_mul_of_pos_left L (mem_Icc.mp hi).1
    omega
  have pick (i : ℕ) (hi : i ∈ Icc 1 L) :
      ∃ q : ℕ, (q = 1 ∨ (q.Prime ∧ q ≤ L^2)) ∧
        ∀ p : ℕ, p.Prime → L < p → (i*L-1).factorization p = q.factorization p := by
    apply retain_large (pos i hi)
    rw [sq]
    have := Nat.mul_le_mul_right L (mem_Icc.mp hi).2
    have := pos i hi
    omega
  choose! r hr hkeep using pick
  have hn (i : ℕ) (hi : i ∈ Icc 1 L) : i*L-1 ≠ 0 := (pos i hi).ne'
  have hq (i : ℕ) (hi : i ∈ Icc 1 L) : r i ≠ 0 := by
    rcases hr i hi with he | he
    · rw [he]; exact one_ne_zero
    · exact he.1.ne_zero
  have hd : (∏ i ∈ Icc 1 L, (i*L-1)) ≠ 0 := prod_ne_zero_iff.mpr hn
  have hf : L.factorial^5 ≠ 0 := pow_ne_zero _ L.factorial_pos.ne'
  have hr' : (∏ i ∈ Icc 1 L, r i) ≠ 0 := prod_ne_zero_iff.mpr hq
  refine ⟨r,hr,(Nat.factorization_le_iff_dvd hd (mul_ne_zero hf hr')).mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hf hr', Finsupp.add_apply]
    by_cases h : p ≤ L
    · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact (small p hp h).trans (Nat.le_add_right _ _)
    · apply le_trans _ (Nat.le_add_left _ _)
      rw [Nat.factorization_prod_apply hn, Nat.factorization_prod_apply hq]
      exact (sum_congr rfl fun i hi => hkeep i hi p hp (by omega)).le
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OscMean

open Finset Real

namespace OscMean

/- Pack floor(M/t) groups of size t into M. The multinomial divisibility
then transfers a single bound on f(M!) to all the smaller factorials. -/
theorem local_bounds {f : ℕ → ℝ} {B C : ℝ} {N : ℕ}
    (hB : 0 < B) (hC : 1 ≤ C)
    (mon : ∀ {u v : ℕ}, 0 < u → 0 < v → u ∣ v → f u ≤ f v)
    (power : ∀ (u k : ℕ), 0 < u → f (u^k) = (k:ℝ)*f u)
    (pm : ∀ p : ℕ, p.Prime → N+3 ≤ p → ((p-1:ℕ) : ℝ) * f p ≤ 2*C * f (p-1).factorial) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 2 ≤ M → f M.factorial ≤ B * M * log M →
      (∀ t : ℕ, 1 ≤ t → t ≤ M → f t.factorial ≤ D * t * log M) ∧
      (∀ p : ℕ, p.Prime → p ≤ M → f p ≤ D * log M) := by
  let D : ℝ := 2 * B * (2*C + N + 3)
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hc : 0 < C := by linarith
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro M hM hmean
  have hlog : 0 ≤ log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have fact (t : ℕ) (ht : 1 ≤ t) (htM : t ≤ M) :
      f t.factorial ≤ 2 * B * t * log M := by
    let q := M / t
    have hq : 0 < q := Nat.div_pos htM ht
    have hd : t.factorial ^ q ∣ (q*t).factorial := by
      simpa only [prod_const, card_range, sum_const, smul_eq_mul] using
        Nat.prod_factorial_dvd_factorial_sum (range q) (fun _ => t)
    have hdiv : t.factorial ^ q ∣ M.factorial :=
      hd.trans (Nat.factorial_dvd_factorial (Nat.div_mul_le_self M t))
    have hmono := mon (pow_pos (Nat.factorial_pos t) q) (Nat.factorial_pos M) hdiv
    rw [power _ _ (Nat.factorial_pos t)] at hmono
    have hm : M ≤ 2 * (q*t) := by
      have he : M % t + q*t = M := by rw [Nat.mul_comm q]; exact Nat.mod_add_div M t
      have hl : t ≤ q*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ q from hq)
      have hr := Nat.mod_lt M ht
      omega
    have hm' : (M : ℝ) ≤ 2 * ((q:ℝ)*t) := by exact_mod_cast hm
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (q : ℝ))).mp
    calc
      _ ≤ B * M * log M := hmono.trans hmean
      _ ≤ B * (2 * ((q:ℝ)*t)) * log M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hB.le) hlog
      _ = _ := by ring
  constructor
  · intro t ht htM
    have hd : 2*B ≤ D := by
      unfold D
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    exact (fact t ht htM).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) hlog)
  · intro p hp hpM
    by_cases hs : N+3 ≤ p
    · have hp1 : 1 ≤ p-1 := by omega
      have hpos : (0 : ℝ) < (p-1 : ℕ) := by exact_mod_cast (show 0 < p-1 by omega)
      have hd : 2 * B * (2*C) ≤ D :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      apply (mul_le_mul_iff_right₀ hpos).mp
      calc
        _ ≤ 2*C * f (p-1).factorial := pm p hp hs
        _ ≤ 2*C * (2 * B * ((p-1:ℕ):ℝ) * log M) :=
          mul_le_mul_of_nonneg_left (fact (p-1) hp1 (by omega)) (by positivity)
        _ = ((p-1:ℕ):ℝ) * (2 * B * (2*C) * log M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hlog) hpos.le
    · have hsmall : (p : ℝ) ≤ (N : ℝ) + 3 := by exact_mod_cast (show p ≤ N+3 by omega)
      have hd : 2 * B * p ≤ D :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact (mon hp.pos (Nat.factorial_pos p) (Nat.dvd_factorial hp.pos le_rfl)).trans
        ((fact p hp.pos hpM).trans (mul_le_mul_of_nonneg_right hd hlog))

end OscMean

open Finset Real
open OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R2
  (at_one value_pos prime_mean)

namespace OscMean

variable {f : ℕ → ℝ}
variable (ha : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
  (hp : ∀ p : ℕ, p.Prime → 0 < f p)

include ha hp in
lemma mono_dvd {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hd : u ∣ v) : f u ≤ f v := by
  obtain ⟨w, rfl⟩ := hd
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  rw [ha _ _ hu hw]
  apply le_add_of_nonneg_right
  rcases eq_or_lt_of_le (show 1 ≤ w from hw) with h|h
  · rw [← h, at_one ha]
  · exact (value_pos ha hp w h).le

include ha in
lemma pow_value (u k : ℕ) (hu : 0 < u) : f (u^k) = (k:ℝ)*f u := by
  induction k with
  | zero => simp [at_one ha]
  | succ k ih =>
    rw [pow_succ, ha _ _ (by positivity) hu, ih]
    push_cast
    ring

include ha in
lemma prod_value (s : Finset ℕ) (v : ℕ → ℕ) (h : ∀ i ∈ s, 0 < v i) :
    f (∏ i ∈ s, v i) = ∑ i ∈ s, f (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [at_one ha]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 < v j := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, ha _ _ (h i (mem_insert_self ..)) (prod_pos hs), ih hs]

/- Apply the ratio bound just before each positive multiple of L up to L².
The product estimate permits only one extra prime per factor. -/
include ha hp in
lemma window_le {C D : ℝ} {N M L : ℕ}
    (hc : 1 ≤ C) (hD : 0 < D) (ratio : ∀ n : ℕ, N ≤ n → f (n+1) / f n ≤ C)
    (hL : N+3 ≤ L) (hLM : L^2 ≤ M)
    (fact : f L.factorial ≤ D * L * log M)
    (prime : ∀ p : ℕ, p.Prime → p ≤ M → f p ≤ D * log M)
    (packing : ∃ r : ℕ → ℕ,
      (∀ i ∈ Icc 1 L, r i = 1 ∨ ((r i).Prime ∧ r i ≤ L^2)) ∧
      (∏ i ∈ Icc 1 L, (i*L-1)) ∣ L.factorial^5 * ∏ i ∈ Icc 1 L, r i) :
    f L ≤ 6*C*D*log M := by
  obtain ⟨r, hr, hpack⟩ := packing
  have lc : 0 < C := by linarith
  have lp : 0 < L := by omega
  have lM : L ≤ M := (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans hLM
  have llog : 0 ≤ log M := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have rp (i) (h : i ∈ Icc 1 L) : 0 < r i := by
    rcases hr i h with e|e
    · rw [e]; decide
    · exact e.1.pos
  have rb (i) (h : i ∈ Icc 1 L) : f (r i) ≤ D * log M := by
    rcases hr i h with e|e
    · rw [e, at_one ha]; positivity
    · exact prime _ e.1 (e.2.trans hLM)
  have ip (i) (h : i ∈ Icc 1 L) : L ≤ i*L :=
    Nat.le_mul_of_pos_left _ (mem_Icc.mp h).1
  have yp (i) (h : i ∈ Icc 1 L) : 0 < i*L-1 := by have := ip i h; omega
  have single (i) (h : i ∈ Icc 1 L) : f L ≤ C * f (i*L-1) := by
    have big := ip i h
    have hr' := (div_le_iff₀ (value_pos ha hp (i*L-1) (by omega))).mp
      (ratio (i*L-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i*L)] at hr'
    exact (mono_dvd ha hp lp (by omega) (dvd_mul_left L i)).trans hr'
  have sumlo := sum_le_sum single
  have sumhi := sum_le_sum rb
  have sz : (Icc 1 L).card = L := by rw [Nat.card_Icc]; omega
  rw [sum_const, sz, nsmul_eq_mul, ← mul_sum] at sumlo
  rw [sum_const, sz, nsmul_eq_mul] at sumhi
  have upper := mono_dvd ha hp (prod_pos yp)
    (Nat.mul_pos (pow_pos (Nat.factorial_pos L) 5) (prod_pos rp)) hpack
  rw [prod_value ha _ _ yp, ha _ _ (pow_pos (Nat.factorial_pos L) 5) (prod_pos rp),
    pow_value ha _ _ (Nat.factorial_pos L), prod_value ha _ _ rp] at upper
  norm_num only [Nat.cast_ofNat] at upper
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < L)
  refine sumlo.trans ?_
  calc
    _ ≤ C * (5 * (D * L * log M) + L * (D * log M)) := by
      apply mul_le_mul_of_nonneg_left _ lc.le
      linarith only [upper, fact, sumhi]
    _ = _ := by ring

end OscMean

namespace OscMean

open Finset Real
open OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R2 (prime_mean)

/-- The subsequence bound and eventual bounded ratios together force
a single logarithmic majorant at every integer greater than one. -/
theorem rigidity {f : ℕ → ℝ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) = f a + f b)
    (hp : ∀ p : ℕ, p.Prime → 0 < f p)
    {B C : ℝ} {N : ℕ} (hB : 0 < B) (hc : 1 ≤ C)
    (ratio : ∀ n : ℕ, N ≤ n → f (n+1) / f n ≤ C)
    (often : ∀ T : ℕ, ∃ M : ℕ, T ≤ M ∧ f M.factorial ≤ B * M * log M) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℕ, 2 ≤ a → f a ≤ K * log a := by
  have hcp : 0 < C := by linarith
  obtain ⟨D, hD, hlocal⟩ := local_bounds (N := N) (f := f) hB hc
    (mono_dvd ha hp) (pow_value ha) (prime_mean ha hp ratio)
  refine ⟨24*C*D, by positivity, ?_⟩
  intro a ha2
  have ha1 : 1 < a := ha2
  have ha' : 1 < a^2 := Nat.one_lt_pow (by decide) ha1
  obtain ⟨M, hM, hmin⟩ := often ((a^2)^(N+3))
  let k := Nat.log (a^2) M
  have hM1 : 1 < M := (Nat.one_lt_pow (by omega) ha').trans_le hM
  have hk : N+3 ≤ k := Nat.le_log_of_pow_le ha' hM
  let L := a^k
  have hL : N+3 ≤ L := hk.trans (Nat.lt_pow_self ha1).le
  have hL2 : 2 ≤ L := by omega
  have hLM : L^2 ≤ M := by
    dsimp only [L]
    rw [← pow_mul, mul_comm k, pow_mul]
    exact Nat.pow_log_le_self _ (by omega)
  have hlm : L ≤ M := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hLM
  obtain ⟨fact, prime⟩ := hlocal M hM1 hmin
  have pack := cover hL2 (fun _ pp le => small_val hL2 pp le)
  have main := window_le ha hp hc hD ratio hL hLM (fact L (by omega) hlm) prime pack
  change f (a^k) ≤ _ at main
  rw [pow_value ha a k (by omega)] at main
  have top : M < (a^2)^(k+1) := Nat.lt_pow_succ_log_self ha' _
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlog : log M ≤ 4 * k * log a := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < M)
      (show (M:ℝ) ≤ (((a^2)^(k+1) : ℕ) : ℝ) by exact_mod_cast top.le)
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h
    nlinarith only [h, mul_le_mul_of_nonneg_right hk1
      (Real.log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast (show 1 ≤ a by omega)))]
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < k)
  refine main.trans ?_
  calc
    _ ≤ 6*C*D*(4*k*log a) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

end OscMean

open Real in
theorem OMA.solution : OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R2.H2 := by
  intro f ha hp _ hbig hsub c N
  by_contra! h
  obtain ⟨b, hb⟩ := hsub
  have often (T : ℕ) : ∃ M : ℕ, T ≤ M ∧ f M.factorial ≤ max b 1 * M * log M := by
    obtain ⟨M,hM,hbM⟩ := hb (max T 2)
    have hm : 1 ≤ M := by omega
    have hlog := Real.log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ M)
    refine ⟨M,by omega,hbM.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlog
  have ratio (n : ℕ) (hn : N ≤ n) : f (n+1) / f n ≤ max c 1 :=
    (h n hn).trans (le_max_left _ _)
  obtain ⟨K, hK, bound⟩ := OscMean.rigidity ha hp
    (lt_of_lt_of_le zero_lt_one (le_max_right b 1)) (le_max_right c 1) ratio often
  obtain ⟨n, hn, hex⟩ := hbig K
  have hfn : 2 ≤ n.factorial := hn.trans (Nat.self_le_factorial n)
  apply hex.not_ge
  calc
    _ ≤ K * log n.factorial := bound _ hfn
    _ ≤ K * log ((n:ℝ)^n) := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)) hK.le
    _ = _ := by rw [Real.log_pow]; ring
