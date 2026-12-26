import FormalConjectures.ErdosProblems.«291»
import Mathlib

-- Reduction Erdos291.erdos_291.variants.shiu_heuristic_density_zero.R2
-- Credit: @Ethant35

/-
A covering argument on separated prime ranges for the natural density in
https://www.erdosproblems.com/291.

Put u = 2^(floor(log₂ N)/(8 * 32^b)), with integer division in the exponent.
Use primes u² < p ≤ u⁴. If the leading digit k is at least u and p divides
k! H_k, then [k p^e, (k+1) p^e) consists entirely of cancellations.
We keep exponents 1 through u. The weight w counts the intervals covering
each point. There are at most u^9 possible triples (p,k,e).

The first input is a lower bound on the mass in every interval up to an
additive error N/u. The second concerns the integrated square of the
multiplicity within just one prime range. No estimates for correlations
between different ranges are assumed. To see why this works, remove the
coarsest intervals first. The remaining runs have few right endpoints.
When we introduce the next range its u is at least the previous u to the
power 32, so the accumulated interval error is negligible. Cauchy then
forces a loss of order ε² N / K b whenever an ε fraction still survives.
Only a finite number of ranges is needed for any fixed ε.

The arithmetic lemmas numDvd, stein and fact_iff below are from
@joaonevess, PR 133428. The interval and sieve arguments follow them.
-/

namespace OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R2
open Finset Filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/Erdos291.erdos_291.variants.shiu_heuristic_density_zero.R1.H1.lean#L8-L13 (via LTS Wiki)
theorem numDvd {p D S : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D) {r : ℚ}
    (hr : r = (S : ℚ) / D) : (p ∣ S) ↔ (p : ℤ) ∣ r.num := by
  obtain ⟨c, hc, hc'⟩ := Rat.num_den_mk (n := S) (d := D)
    (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p)) (by simpa [Rat.divInt_eq_div] using hr)
  rw [← Int.natCast_dvd_natCast, hc, (Nat.prime_iff_prime_int.mp hp).dvd_mul, or_iff_right]
  exact fun h => hD (by exact_mod_cast (show (p : ℤ) ∣ D from hc'.symm ▸ dvd_mul_of_dvd_left h _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/Erdos291.erdos_291.variants.shiu_heuristic_density_zero.R1.H1.lean#L15-L54 (via LTS Wiki)
theorem stein (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ Nat.gcd (Erdos291.a n) (Erdos291.L n) ↔
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n), (1 : ℚ) / i).num := by
  let e := Nat.log p n
  let b := p ^ e
  let J := Icc 1 (n / b)
  let L := Erdos291.L n
  let D := L / b
  change p ∣ Nat.gcd (Erdos291.a n) L ↔ (p : ℤ) ∣ (∑ j ∈ J, (1 : ℚ) / j).num
  have hb0 : 0 < b := pow_pos hp.pos _
  have hlcm (j : ℕ) (hj : j ∈ Icc 1 n) : j ∣ L := dvd_lcm (f := id) hj
  have hL0 : L ≠ 0 := Nat.lcmUpto_ne_zero n
  have he : L.factorization p = e := Nat.factorization_lcmUpto n hp
  have hD : ¬ p ∣ D := by have := Nat.not_dvd_ordCompl hp hL0; rwa [he] at this
  have hm (j : ℕ) (hj : j ∈ J) : b * j ∈ Icc 1 n := by
    have := mem_Icc.1 hj
    exact mem_Icc.2 ⟨Nat.mul_pos hb0 this.1, (Nat.mul_le_mul_left b this.2).trans (Nat.mul_div_le n b)⟩
  have hdiv (t : ℕ) (ht : t ∈ Icc 1 n \ J.image (b * ·)) : p ∣ L / t := by
    obtain ⟨ht, hB⟩ := mem_sdiff.1 ht
    have h := mem_Icc.1 ht
    have hLt := hlcm t ht
    rw [hp.dvd_iff_one_le_factorization ((Nat.div_pos (Nat.le_of_dvd (by omega) hLt) (by omega)).ne'),
      Nat.factorization_div hLt, Finsupp.coe_tsub, Pi.sub_apply, he]
    by_contra! hc
    obtain ⟨j, rfl⟩ := (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega : e ≤ t.factorization p)
    exact hB (mem_image.2 ⟨j, mem_Icc.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h),
      (Nat.le_div_iff_mul_le hb0).2 (by rw [mul_comm]; exact h.2)⟩, rfl⟩)
  have hrat : (∑ j ∈ J, (1 : ℚ) / j) = ((∑ j ∈ J, D / j : ℕ) : ℚ) / D := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 fun h => hD (h.symm ▸ dvd_zero p) : (D : ℚ) ≠ 0), sum_mul]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_div (Nat.dvd_div_of_mul_dvd (hlcm _ (hm j hj)) : j ∣ D)
      (Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hj).1))]
    ring
  rw [Nat.dvd_gcd_iff, and_iff_left (hlcm p (mem_Icc.2 ⟨hp.pos, hpn⟩)), ← numDvd hp hD hrat]
  change p ∣ ∑ t ∈ Icc 1 n, L / t ↔ _
  rw [← sum_sdiff (image_subset_iff.2 hm), sum_image]
  · simp only [D, Nat.div_div_eq_div_mul]
    exact Nat.dvd_add_right (Finset.dvd_sum hdiv : p ∣ ∑ t ∈ _, L / t)
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hb0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/814710bd0373dbc0282a05453d14a9bfda27df4d/proofs/Erdos291.erdos_291.variants.shiu_heuristic_density_zero.R1.H1.lean#L56-L70 (via LTS Wiki)
theorem fact_iff (p k : ℕ) (hp : p.Prime) (hk : k < p) :
    p ∣ ∑ i ∈ Finset.Icc 1 k, k.factorial / i ↔
      (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num := by
  have hD : ¬ p ∣ k.factorial := by
    rw [hp.dvd_factorial]
    omega
  apply numDvd hp hD
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk0, sum_mul]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Icc.1 hi
  rw [Nat.cast_div (Nat.dvd_factorial hi'.1 hi'.2) (Nat.cast_ne_zero.2 (by omega))]
  have : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- Every point in a selected prime-power interval has cancellation. -/
theorem cancels {n p k e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hk : 1 ≤ k) (hlt : k < p)
    (hd : p ∣ ∑ i ∈ Icc 1 k, k.factorial / i)
    (h : n ∈ Ico (k*p^e) ((k+1)*p^e)) : Nat.gcd (Erdos291.a n) (Erdos291.L n) ≠ 1 := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
  have hpe : 0 < p^e := pow_pos hp.pos _
  have hl : p^e ≤ n := (Nat.le_mul_of_pos_left _ hk).trans h₁
  have hu : n < p^(e+1) := by
    rw [pow_succ']
    exact h₂.trans_le (Nat.mul_le_mul_right _ hlt)
  have hlog := Nat.log_eq_of_pow_le_of_lt_pow hl hu
  have hq : n / p^e = k := by
    have hle := (Nat.le_div_iff_mul_le hpe).mpr h₁
    have hgt := (Nat.div_lt_iff_lt_mul hpe).mpr h₂
    omega
  have hpn : p ≤ n := le_trans (by simpa using Nat.pow_le_pow_right hp.pos he) hl
  have hd' : p ∣ Nat.gcd (Erdos291.a n) (Erdos291.L n) := by
    rw [stein n p hp hpn, hlog, hq]
    exact (fact_iff p k hp hlt).mp hd
  intro hz
  rw [hz] at hd'
  exact hp.one_lt.ne' (Nat.dvd_one.mp hd')

/-- A change from zero coverage to nonzero coverage must use a left endpoint. -/
theorem starts (T : Finset (ℕ × ℕ × ℕ)) :
    let w := fun n : ℕ => (((T.filter fun t =>
      n ∈ Ico (t.2.1 * t.1 ^ t.2.2) ((t.2.1+1) * t.1 ^ t.2.2)).card : ℕ) : ℝ)
    ∃ E : Finset ℕ, E.card ≤ T.card ∧ ∀ n, w n = 0 → w (n+1) ≠ 0 → n ∈ E := by
  intro w
  refine ⟨T.image (fun t => t.2.1 * t.1 ^ t.2.2 - 1),card_image_le,?_⟩
  intro n hn hh
  have hne : (T.filter fun t => n+1 ∈
      Ico (t.2.1 * t.1 ^ t.2.2) ((t.2.1+1) * t.1 ^ t.2.2)).Nonempty := by
    apply card_pos.mp
    apply Nat.pos_of_ne_zero
    exact fun h0 => hh (by dsimp [w]; rw [h0]; simp)
  obtain ⟨t,ht⟩ := hne
  obtain ⟨ht,hi⟩ := mem_filter.mp ht
  obtain ⟨hL,hR⟩ := mem_Ico.mp hi
  have hn' : n < t.2.1 * t.1 ^ t.2.2 := by
    by_contra! hle
    have hmem : t ∈ T.filter (fun t => n ∈
        Ico (t.2.1 * t.1 ^ t.2.2) ((t.2.1+1) * t.1 ^ t.2.2)) :=
      mem_filter.mpr ⟨ht,mem_Ico.mpr ⟨hle,by omega⟩⟩
    have hw : 0 < w n := Nat.cast_pos.mpr (card_pos.mpr ⟨t,hmem⟩)
    exact hw.ne' hn
  exact mem_image.mpr ⟨t,ht,by omega⟩

/-- Only right endpoints of runs in S need to be recorded.
No assumption about gaps between runs enters the estimate. -/
theorem on_runs {N : ℕ} (w : ℕ → ℝ) (c D : ℝ) (hD : 0 ≤ D)
    (h : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N →
      c * ((Icc a b).card : ℝ) ≤ (∑ i ∈ Icc a b, w i) + D)
    (S C : Finset ℕ) (hs : S ⊆ Icc 1 N)
    (hc : ∀ x ∈ S, x+1 ∉ S → x ∈ C) :
    c * (S.card : ℝ) ≤ (∑ i ∈ S, w i) + C.card * D := by
  induction S using Finset.strongInductionOn generalizing C with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | hS
    · subst S; simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) C.card) hD
    let E := S.filter fun x => x+1 ∉ S
    have he : E.Nonempty := by
      refine ⟨S.max' hS, mem_filter.mpr ⟨max'_mem _ _, ?_⟩⟩
      intro hh
      have := S.le_max' _ hh
      omega
    let a := S.min' hS
    let b := E.min' he
    have ha : a ∈ S := min'_mem _ _
    have hb : b ∈ S ∧ b+1 ∉ S := mem_filter.mp (min'_mem E he)
    have hbc := hc b hb.1 hb.2
    have hab : a ≤ b := S.min'_le _ hb.1
    have sub : Icc a b ⊆ S := by
      intro j hj
      obtain ⟨haj,hjb⟩ := mem_Icc.mp hj
      clear hj
      induction j, haj using Nat.le_induction with
      | base => exact ha
      | succ i _ hi =>
        by_contra hx
        have hmem : i ∈ E := mem_filter.mpr ⟨hi (by omega),hx⟩
        have hle : b ≤ i := E.min'_le _ hmem
        omega
    have hsub : S \ Icc a b ⊂ S := by
      refine ⟨sdiff_subset,fun hback => ?_⟩
      exact (mem_sdiff.mp (hback ha)).2 (mem_Icc.mpr ⟨le_rfl,hab⟩)
    have he' : ∀ x ∈ S \ Icc a b, x+1 ∉ S \ Icc a b → x ∈ C.erase b := by
      intro x hx hnext
      obtain ⟨hxS,hout⟩ := mem_sdiff.mp hx
      have hax : a ≤ x := S.min'_le _ hxS
      have hbx : b < x := lt_of_not_ge (fun hxb => hout (mem_Icc.mpr ⟨hax,hxb⟩))
      exact mem_erase.mpr ⟨ne_of_gt hbx,hc _ hxS fun hsucc =>
        hnext (mem_sdiff.mpr ⟨hsucc,fun hhit => by have := (mem_Icc.mp hhit).2; omega⟩)⟩
    have hu := ih _ hsub (C.erase b) (sdiff_subset.trans hs) he'
    have hv := h a b (mem_Icc.mp (hs ha)).1 hab (mem_Icc.mp (hs hb.1)).2
    have hcS : ((S \ Icc a b).card : ℝ) + (Icc a b).card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    have hcC : ((C.erase b).card : ℝ) + 1 = C.card := by
      exact_mod_cast card_erase_add_one hbc
    rw [← hcS, ← hcC, ← sum_sdiff sub]
    linarith only [hu,hv]

theorem absorb {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {N u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hsep : v^32 ≤ u)
    (hlarge : 4 / (c * ε) ≤ v) {C : Finset ℕ} (hC : C.card ≤ 2 * v^9) :
    (C.card : ℝ) * ((N : ℝ) / u) ≤ (c * ε / 2) * N := by
  have huv : v^10 ≤ u := (Nat.pow_le_pow_right hv (by decide : 10 ≤ 32)).trans hsep
  have hu' : (0 : ℝ) < u := by exact_mod_cast (show 0 < u from hu)
  have hmain : 4 ≤ (v : ℝ) * (c * ε) := (div_le_iff₀ (by positivity)).mp hlarge
  have hcut : (C.card : ℝ) ≤ c * ε / 2 * u := by
    calc
      _ ≤ 2 * (v : ℝ)^9 := by exact_mod_cast hC
      _ ≤ c * ε / 2 * (v : ℝ)^10 := by
        linarith only [mul_le_mul_of_nonneg_right hmain (by positivity : 0 ≤ (v : ℝ)^9)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast huv) (by positivity)
  refine (mul_le_mul_of_nonneg_right hcut (by positivity : 0 ≤ (N : ℝ)/u)).trans (le_of_eq ?_)
  field_simp

/-- Second moments are taken in the current band only. -/
theorem many_hits {N : ℕ} (hN : 1 ≤ N) (S : Finset ℕ) (hs : S ⊆ Icc 1 N)
    (w : ℕ → ℝ) {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hl : a * N ≤ ∑ n ∈ S, w n)
    (hu : (∑ n ∈ Icc 1 N, (w n)^2) ≤ K * N) :
    (a^2 / K) * N ≤ ((S.filter (fun n => w n ≠ 0)).card : ℝ) := by
  classical
  let R := S.filter (fun n => w n ≠ 0)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have heq : ∑ n ∈ R, w n = ∑ n ∈ S, w n := by
    exact sum_subset (filter_subset _ _) fun x hx hn' => by
      by_contra h
      exact hn' (mem_filter.mpr ⟨hx,h⟩)
  have hquad : (∑ n ∈ R, (w n)^2) ≤ K * N :=
    (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hs) fun _ _ _ => sq_nonneg _).trans hu
  have hsq : (a * N)^2 ≤ (R.card : ℝ) * (K * N) := by
    calc
      _ ≤ (∑ n ∈ R, w n)^2 := pow_le_pow_left₀ (by positivity) (hl.trans_eq heq.symm) _
      _ ≤ (R.card : ℝ) * ∑ n ∈ R, (w n)^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) w
      _ ≤ _ := mul_le_mul_of_nonneg_left hquad (Nat.cast_nonneg _)
  change (a^2 / K) * N ≤ (R.card : ℝ)
  apply (mul_le_mul_iff_left₀ (mul_pos hK hn)).mp
  refine le_trans (le_of_eq ?_) hsq
  field_simp

/-- Shrink the survivors. A new right endpoint is immediately before
an interval on which the current band has nonzero weight. -/
theorem prune {N u : ℕ} (S C E G : Finset ℕ) (w : ℕ → ℝ)
    (hs : S ⊆ Icc 1 N) (hg : G ⊆ S)
    (hc : ∀ x ∈ S, x+1 ∉ S → x ∈ C)
    (hzero : ∀ x ∈ G, w x = 0)
    (hedge : ∀ x, w x = 0 → w (x+1) ≠ 0 → x ∈ E)
    (hC : C.card ≤ u^9) (hE : E.card ≤ u^9) :
    ∃ S' C' : Finset ℕ, G ⊆ S' ∧ S' ⊆ Icc 1 N ∧ C'.card ≤ 2 * u^9 ∧
      (∀ x ∈ S', x+1 ∉ S' → x ∈ C') ∧
      S'.card + (S.filter fun x => w x ≠ 0).card = S.card := by
  classical
  refine ⟨S.filter (fun x => w x = 0), C ∪ E, ?_, (filter_subset _ _).trans hs,
    (card_union_le _ _).trans (by omega), ?_, ?_⟩
  · exact fun x hx => mem_filter.mpr ⟨hg hx, hzero x hx⟩
  · intro x hx hn
    obtain ⟨hxs,hw⟩ := mem_filter.mp hx
    by_cases h : x+1 ∈ S
    · exact mem_union_right _ (hedge x hw (fun hh => hn (mem_filter.mpr ⟨h,hh⟩)))
    · exact mem_union_left _ (hc x hxs h)
  exact card_filter_add_card_filter_not (fun x => w x = 0)

theorem growth (b : ℕ) (hb : 0 < b) :
    Tendsto (fun N : ℕ => 2 ^ (Nat.log 2 N / b) : ℕ → ℕ) atTop atTop := by
  have hl : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (2^k)] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp
    ((Nat.tendsto_div_const_atTop hb.ne').comp hl)

theorem separated (b N : ℕ) :
    (2 ^ (Nat.log 2 N / (b * 32)) : ℕ)^32 ≤ 2 ^ (Nat.log 2 N / b) := by
  rw [← Nat.div_div_eq_div_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

/-- Construct a cover of the surviving set by runs. Each additional
layer uses a new prime band. If G has relative size at least ε, the
survivors shrink by at least (c ε / 2)^2 / K b in band b. -/
theorem layers (G : ℕ → Finset ℕ) (w : ℕ → ℕ → ℕ → ℝ)
    (hG : ∀ N, G N ⊆ Icc 1 N)
    (hzero : ∀ b N, ∀ n ∈ G N, w b N n = 0)
    (hedge : ∀ b N, ∃ E : Finset ℕ, E.card ≤ (2 ^ (Nat.log 2 N / (8 * 32^b)) : ℕ)^9 ∧
      ∀ n, w b N n = 0 → w b N (n+1) ≠ 0 → n ∈ E)
    (c ε : ℝ) (K : ℕ → ℝ) (hc : 0 < c) (hK : ∀ b, 0 < K b) (hε : 0 < ε)
    (hlo : ∀ b : ℕ, ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ N →
      c * ((Icc i j).card : ℝ) ≤ (∑ n ∈ Icc i j, w b N n) + (N : ℝ) / (2 ^ (Nat.log 2 N / (8 * 32^b)) : ℕ))
    (hhi : ∀ b : ℕ, ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 1 N, w b N n ^ 2) ≤ K b * N)
    (m b : ℕ) :
    ∀ᶠ N : ℕ in atTop, ε * N ≤ (G N).card →
      ∃ S C : Finset ℕ, G N ⊆ S ∧ S ⊆ Icc 1 N ∧
        C.card ≤ 2 * (2 ^ (Nat.log 2 N / (8 * 32^b)) : ℕ)^9 ∧
        (∀ x ∈ S, x+1 ∉ S → x ∈ C) ∧
        (S.card : ℝ) + (∑ i ∈ range m, 1 / K (b+i)) * (c*ε/2)^2 * N ≤ N := by
  induction m generalizing b with
  | zero =>
    refine Eventually.of_forall fun N _ => ?_
    refine ⟨Icc 1 N, {N}, hG N, Subset.rfl, ?_, ?_, ?_⟩
    · rw [card_singleton]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · intro x hx hn
      rw [mem_Icc] at hx hn
      exact mem_singleton.mpr (by omega)
    · simp
  | succ m ih =>
    let r := b + 1
    have hlarge : ∀ᶠ N : ℕ in atTop, 4 / (c * ε) ≤ ((2 ^ (Nat.log 2 N / (8 * 32^r)) : ℕ) : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp (growth (8 * 32^r) (by positivity))).eventually_ge_atTop _
    filter_upwards [ih r, hlo b, hhi b, hlarge, (growth (8 * 32^r) (by positivity)).eventually_ge_atTop 2, eventually_ge_atTop 1]
      with N hprev hloN hhiN hlargeN hv2 hN
    intro hg
    let u : ℕ := 2 ^ (Nat.log 2 N / (8 * 32^b))
    let v : ℕ := 2 ^ (Nat.log 2 N / (8 * 32^r))
    have hu : 1 ≤ u := by dsimp [u]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hv : 1 ≤ v := by dsimp [v]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hvu : v^32 ≤ u := by
      dsimp only [v,u,r]
      rw [pow_succ 32, ← mul_assoc]
      exact separated (8 * 32^b) N
    obtain ⟨S,C,hgs,hs,hC,hend,hsize⟩ := hprev hg
    have hruns := on_runs (N := N) (w b N) c ((N : ℝ) / u)
      (by positivity) hloN S C hs hend
    have herr := absorb (N := N) hε hc hu hv hvu hlargeN hC
    have hcount : ε * N ≤ (S.card : ℝ) := hg.trans (by exact_mod_cast card_le_card hgs)
    have hlower : c * ε / 2 * N ≤ ∑ n ∈ S, w b N n := by
      linarith only [hruns, herr, mul_le_mul_of_nonneg_left hcount hc.le]
    have hh := many_hits hN S hs (w b N) (by positivity : 0 < c * ε / 2) (hK b) hlower hhiN
    obtain ⟨E,hE,he⟩ := hedge b N
    have hC' : C.card ≤ u^9 := by
      have hstep : 2 * v^9 ≤ u := by
        calc
          _ ≤ v * v^9 := Nat.mul_le_mul_right _ hv2
          _ = v^10 := by ring
          _ ≤ _ := (Nat.pow_le_pow_right hv (by decide : 10 ≤ 32)).trans hvu
      exact hC.trans (hstep.trans (by simpa using Nat.pow_le_pow_right hu (show 1 ≤ 9 by decide)))
    obtain ⟨T,F,hgT,hT,hF,hf,hsum⟩ :=
      prune S C E (G N) (w b N) hs hgs hend (hzero b N) he hC' hE
    refine ⟨T,F,hgT,hT,hF,hf,?_⟩
    have hsum' : (T.card : ℝ) + (S.filter (fun n => w b N n ≠ 0)).card = S.card :=
      by exact_mod_cast hsum
    have hsumK : (∑ i ∈ range (m+1), 1 / K (b+i)) =
        (∑ i ∈ range m, 1 / K (r+i)) + 1 / K b := by
      rw [sum_range_succ', Nat.add_zero]
      congr 1
      exact sum_congr rfl fun i _ => by rw [show b+(i+1) = r+i by dsimp [r]; omega]
    rw [hsumK]
    simp only [div_eq_mul_inv] at hh hsize ⊢
    linarith only [hsum',hh,hsize]


theorem density_of_layers (G : ℕ → Finset ℕ) (w : ℕ → ℕ → ℕ → ℝ)
    (hG : ∀ N, G N ⊆ Icc 1 N)
    (hzero : ∀ b N, ∀ n ∈ G N, w b N n = 0)
    (hedge : ∀ b N, ∃ E : Finset ℕ, E.card ≤ (2 ^ (Nat.log 2 N / (8 * 32^b)) : ℕ)^9 ∧
      ∀ n, w b N n = 0 → w b N (n+1) ≠ 0 → n ∈ E)
    (c : ℝ) (K : ℕ → ℝ) (hc : 0 < c) (hK : ∀ b, 0 < K b)
    (hdiv : ∀ A : ℝ, ∃ m : ℕ, A < ∑ b ∈ range m, 1 / K b)
    (hlo : ∀ b : ℕ, ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ N →
      c * ((Icc i j).card : ℝ) ≤ (∑ n ∈ Icc i j, w b N n) +
        (N : ℝ) / (2 ^ (Nat.log 2 N / (8 * 32^b)) : ℕ))
    (hhi : ∀ b : ℕ, ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 1 N, w b N n ^ 2) ≤ K b * N) :
    Tendsto (fun N : ℕ => ((G N).card : ℝ) / N) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < (c * ε / 2)^2 := by positivity
  obtain ⟨m,hm⟩ := hdiv (1 / (c*ε/2)^2)
  have hs : 1 < (∑ b ∈ range m, 1 / K b) * (c*ε/2)^2 := (div_lt_iff₀ hpos).mp hm
  filter_upwards [layers G w hG hzero hedge c ε K hc hK hε hlo hhi m 0, eventually_gt_atTop 0]
    with N h hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hn]
  by_contra! hg
  obtain ⟨S,_,_,_,_,_,hlt⟩ := h hg
  simp only [Nat.zero_add] at hlt
  linarith only [hlt, Nat.cast_nonneg (α := ℝ) S.card, mul_lt_mul_of_pos_right hs hn]

/-- Local first moment. The error allowance N/u is paid once per interval.
Here t = (p,k,e) records a prime, a leading digit and an exponent. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∀ᶠ N : ℕ in atTop,
    let u : ℕ := 2 ^ (Nat.log 2 N / (8 * 32^b))
    let T := ((Icc 1 (u^4)) ×ˢ ((Icc 1 (u^4)) ×ˢ Icc 1 u)).filter fun t =>
      u^2 < t.1 ∧ t.1.Prime ∧ u ≤ t.2.1 ∧ t.2.1 < t.1 ∧
      t.1 ∣ ∑ i ∈ Icc 1 t.2.1, t.2.1.factorial / i
    let w := fun n : ℕ => ((T.filter fun t =>
      n ∈ Ico (t.2.1 * t.1 ^ t.2.2) ((t.2.1+1) * t.1 ^ t.2.2)).card : ℝ)
    ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ N →
      c * ((Icc i j).card : ℝ) ≤ (∑ n ∈ Icc i j, w n) + (N : ℝ) / u

/-- Global second moment within each range. Even bounds K b increasing
linearly with b would suffice since their reciprocals have divergent sum. -/
def H2 : Prop :=
  ∃ K : ℕ → ℝ, (∀ b, 0 < K b) ∧ (∀ A : ℝ, ∃ m : ℕ, A < ∑ b ∈ range m, 1 / K b) ∧
    ∀ b : ℕ, ∀ᶠ N : ℕ in atTop,
    let u : ℕ := 2 ^ (Nat.log 2 N / (8 * 32^b))
    let T := ((Icc 1 (u^4)) ×ˢ ((Icc 1 (u^4)) ×ˢ Icc 1 u)).filter fun t =>
      u^2 < t.1 ∧ t.1.Prime ∧ u ≤ t.2.1 ∧ t.2.1 < t.1 ∧
      t.1 ∣ ∑ i ∈ Icc 1 t.2.1, t.2.1.factorial / i
    let w := fun n : ℕ => ((T.filter fun t =>
      n ∈ Ico (t.2.1 * t.1 ^ t.2.2) ((t.2.1+1) * t.1 ^ t.2.2)).card : ℝ)
    (∑ n ∈ Icc 1 N, w n ^ 2) ≤ K b * N

theorem main : H1 → H2 → type_of% @Erdos291.erdos_291.variants.shiu_heuristic_density_zero := by
  rintro ⟨c,hc,hlo⟩ ⟨K,hK,hdiv,hhi⟩
  let G (N : ℕ) := (Icc 1 N).filter fun n => Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1
  let U (b N : ℕ) := (2 : ℕ) ^ (Nat.log 2 N / (8 * 32^b))
  let T (u : ℕ) := ((Icc 1 (u^4)) ×ˢ ((Icc 1 (u^4)) ×ˢ Icc 1 u)).filter fun t =>
      u^2 < t.1 ∧ t.1.Prime ∧ u ≤ t.2.1 ∧ t.2.1 < t.1 ∧
      t.1 ∣ ∑ i ∈ Icc 1 t.2.1, t.2.1.factorial / i
  let w := fun b N n : ℕ => (((T (U b N)).filter fun t =>
      n ∈ Ico (t.2.1 * t.1 ^ t.2.2) ((t.2.1+1) * t.1 ^ t.2.2)).card : ℝ)
  refine density_of_layers G w (fun _ => filter_subset _ _) ?_ ?_ c K hc hK hdiv hlo hhi
  · intro b N n hn
    have hg := (mem_filter.mp hn).2
    unfold w
    rw [Nat.cast_eq_zero, card_eq_zero]
    ext t
    simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨ht,hi⟩
    obtain ⟨hb,_,hp,_,hlt,hd⟩ := mem_filter.mp ht
    obtain ⟨_,hk,he⟩ := (show t.1 ∈ Icc 1 ((U b N)^4) ∧ t.2.1 ∈ Icc 1 ((U b N)^4) ∧
      t.2.2 ∈ Icc 1 (U b N) by simpa only [mem_product] using hb)
    exact cancels hp (mem_Icc.mp he).1 (mem_Icc.mp hk).1 hlt hd hi hg
  · intro b N
    obtain ⟨E,hE,hs⟩ := starts (T (U b N))
    refine ⟨E,hE.trans ?_,hs⟩
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel, U]
    ring

end OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R2
