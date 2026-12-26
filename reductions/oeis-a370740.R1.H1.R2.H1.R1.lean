import OMAReductions.R_oeis_a370740_R1_H1_R2

/-!
For A370740, write T for the least unused primorial. An odd last term with
prime divisor p forces (p-1)T/p into the history before T is selected. If
large turns adding no odd prime are absent, every sufficiently late output
above T/2 has an odd predecessor. This connects the size of jumps from odd
terms with the distribution of powers of three.

The counting argument below is unconditional. A power 3^e forces a rectangle
of distinct values 3^i 2^j into the history, but each target allows at most
six predecessors to values supported on 2 and 3.
-/

namespace OMA.R_oeis_a370740_R1_H1_R2_H1_R1

open OMA.S_oeis_a370740 PrimorialGreedy Finset

/-- Away from the closing step, the product of consecutive values is eventually
at most T^(3/2) / sqrt 2. -/
def H1 : Prop :=
  let t := fun i : ℕ => sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms i}
  ∃ N : ℕ, ∀ i : ℕ, N ≤ t i → next (terms i) < t i →
    2 * ((terms i).getLastD 1 * next (terms i)) ^ 2 ≤ (t i) ^ 3

/-- In arbitrarily long prefixes, a positive proportion of the target levels
close without any jump from an odd value at most sqrt T into (3T/4, T). -/
def H2 : Prop :=
  let t := fun i : ℕ => sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms i}
  ∃ C : ℕ, ∀ B : ℕ, ∃ n : ℕ, ∃ S : Finset ℕ, B ≤ S.card ∧
    ((range n).image t).card ≤ C * S.card ∧
    ∀ k ∈ S, k < n ∧ B ≤ t k ∧ next (terms k) = t k ∧
      ∀ i < k, t i = t k → ¬ 2 ∣ (terms i).getLastD 1 →
        ((terms i).getLastD 1) ^ 2 ≤ t i → next (terms i) < t i →
        4 * next (terms i) ≤ 3 * t i

section

private theorem last_eq (i : ℕ) : (terms i).getLastD 1 = a (i + 1) := by
  cases i with
  | zero => rfl
  | succ i => rw [a_add_two, terms, List.getLastD_concat]

private theorem last_inj : Function.Injective (fun i => (terms i).getLastD 1) := by
  intro i j h
  dsimp only at h
  rw [last_eq, last_eq] at h
  exact Nat.succ.inj (a_injOn_positive (Nat.le_add_left 1 i) (Nat.le_add_left 1 j) h)

private theorem output_inj : Function.Injective (fun i => next (terms i)) := by
  intro i j h
  dsimp only at h
  rw [← a_add_two, ← a_add_two] at h
  exact Nat.add_right_cancel (a_injOn_positive (by change 1 ≤ i + 2; omega)
    (by change 1 ≤ j + 2; omega) h)

private theorem before {i m : ℕ} (hm : m ∈ terms i) (h : 1 < m) :
    ∃ j < i, next (terms j) = m := by
  obtain ⟨r, hr, hri, he⟩ := exists_index_of_mem hm
  obtain ⟨j, hj⟩ := exists_next_of_a_gt_one hr (by omega)
  have := a_injOn_positive (show 1 ≤ j + 2 by omega) hr ((a_add_two j).trans hj)
  exact ⟨j, by omega, hj.trans he⟩

variable {t : ℕ → ℕ} (ht : ∀ i, t i = sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms i})
include ht

private theorem grows {i j : ℕ} (h : i ≤ j) : t i ∣ t j := by
  rw [ht, ht]
  apply target_dvd_of_subset
  induction j, h using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ j _ ih =>
    intro x hx
    rw [terms]
    exact List.mem_append_left _ (ih hx)

private theorem positive (i : ℕ) : 0 < t i := by
  rw [ht]
  exact target_pos _

private theorem prev_le (i : ℕ) : (terms i).getLastD 1 ≤ t i := by
  cases i with
  | zero => exact positive ht 0
  | succ i =>
    rw [terms, List.getLastD_concat]
    exact (show next (terms i) ≤ t i by rw [ht]; exact next_le_target i).trans
      (Nat.le_of_dvd (positive ht _) (grows ht (Nat.le_succ i)))

private theorem must_use {i m : ℕ} (hm : 0 < m) (hlt : m < next (terms i))
    (hs : ∀ r : ℕ, r.Prime → r ∣ m → r ∣ t i)
    (hc : t i ∣ m * (terms i).getLastD 1) : m ∈ terms i := by
  by_contra fresh
  refine hlt.not_ge (step_le i ⟨hm, fresh, ?_⟩)
  rw [← ht]
  have hprev := term_pos (last_mem_terms i)
  have hpos := Nat.mul_pos hm hprev
  have he : (m * (terms i).getLastD 1).primeFactors = (t i).primeFactors := by
    refine le_antisymm ?_ (Nat.primeFactors_mono hc hpos.ne')
    intro r hr
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, (positive ht i).ne'⟩
    rcases hp.dvd_mul.mp hd with h | h
    · exact hs r hp h
    · rw [ht]
      exact term_prime_dvd (last_mem_terms i) hp h
  unfold rad
  rw [he]
  obtain ⟨b, hb⟩ := (target_spec (terms i)).1
  rw [ht, hb]
  exact Nat.prod_primeFactors_of_squarefree (squarefree_primorial b)

/-- The predecessor supplies p, so each smaller multiplier of T/p is legal. -/
private theorem fraction {i p : ℕ} (hp : p.Prime) (hd : p ∣ (terms i).getLastD 1) :
    ∃ m : ℕ, 0 < m ∧ t i = p * m ∧
      ∀ u : ℕ, 0 < u → u < p → u * m < next (terms i) → u * m ∈ terms i := by
  have hpt : p ∣ t i := by rw [ht]; exact term_prime_dvd (last_mem_terms i) hp hd
  obtain ⟨m, hm⟩ := hpt
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => (positive ht i).ne' (by simp [hm, h])
  refine ⟨m, hm0, hm, fun u hu hup hlt => must_use ht (Nat.mul_pos hu hm0) hlt ?_ ?_⟩
  · intro r hr hru
    rcases hr.dvd_mul.mp hru with h | h
    · obtain ⟨b, hb⟩ := (target_spec (terms i)).1
      have eq := (ht i).trans hb
      have hpb : p ∣ primorial b := eq ▸ (show p ∣ t i by rw [hm]; exact dvd_mul_right _ _)
      rw [eq]
      exact hr.dvd_primorial_iff.mpr ((Nat.le_of_dvd hu h).trans (hup.le.trans
        (hp.dvd_primorial_iff.mp hpb)))
    · rw [hm]
      exact dvd_mul_of_dvd_right h _
  · rw [hm, mul_comm p]
    exact mul_dvd_mul (dvd_mul_left _ _) hd

/-- Replacing the output by a multiple of each of its primes still covers T. -/
private theorem replace_dvd (i u : ℕ) (hu : 0 < u)
    (h : ∀ r : ℕ, r.Prime → r ∣ next (terms i) → r ∣ u) :
    t i ∣ u * (terms i).getLastD 1 := by
  have he := (step_spec i).2.2.trans (ht i).symm
  rw [← he, rad, Nat.prod_primeFactors_dvd_iff (Nat.mul_pos hu (term_pos (last_mem_terms i))).ne']
  intro r hr
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
  refine Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_mul.mpr ?_, (Nat.mul_pos hu (term_pos (last_mem_terms i))).ne'⟩
  exact (hp.dvd_mul.mp hd).imp_left (h r hp)

/-- At most six steps per target can have outputs with all prime divisors in {2,3}.
We count a slightly larger set, without a condition on the output. -/
private theorem capacity (n : ℕ) :
    ((range n).filter fun i => t i ∣ 6 * (terms i).getLastD 1).card ≤
      ((range n).image t).card * 6 := by
  let encode (i : ℕ) := (t i, 6 * (terms i).getLastD 1 / t i)
  let domain := (range n).filter fun i => t i ∣ 6 * (terms i).getLastD 1
  have key (i : ℕ) (hi : i ∈ domain) : (encode i).1 * (encode i).2 = 6 * (terms i).getLastD 1 :=
    Nat.mul_div_cancel' (mem_filter.mp hi).2
  have maps : Set.MapsTo encode (↑domain : Set ℕ)
      (↑(((range n).image t) ×ˢ Icc 1 6) : Set (ℕ × ℕ)) := by
    intro i hi
    have h := key i hi
    have hp := term_pos (last_mem_terms i)
    have hle : t i * (encode i).2 ≤ t i * 6 := by
      change (encode i).1 * (encode i).2 ≤ t i * 6
      rw [h, mul_comm (t i)]
      exact Nat.mul_le_mul_left _ (prev_le ht i)
    refine mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mp hi).1, mem_Icc.mpr ⟨?_,
      Nat.le_of_mul_le_mul_left hle (positive ht i)⟩⟩
    by_contra! h0
    have hz : (encode i).2 = 0 := by omega
    rw [hz, mul_zero] at h
    omega
  have inj : Set.InjOn encode (↑domain : Set ℕ) := by
    intro i hi j hj he
    have h := key i hi
    rw [he, key j hj] at h
    exact last_inj (by dsimp only; omega)
  simpa [domain, Nat.card_Icc] using card_le_card_of_injOn encode maps inj

/-- A large power of 3 forces a rectangle of mixed powers. -/
private theorem rectangle {n k e l : ℕ} (hkn : k < n) (hbig : 2 * l < e)
    (hx : next (terms k) = 3 ^ e) : l * l ≤ ((range n).image t).card * 6 := by
  let f (x : ℕ × ℕ) := 3 ^ (x.1 + 1) * 2 ^ x.2
  let domain := range l ×ˢ range l
  have he : e ≠ 0 := by omega
  have h3 : 3 ∣ t k := by
    rw [← (step_spec k).2.2.trans (ht k).symm]
    exact rad_prime_dvd (Nat.mul_pos (step_spec k).1 (term_pos (last_mem_terms k))).ne'
      Nat.prime_three (dvd_mul_of_dvd_left (by rw [hx]; exact dvd_pow_self _ he) _)
  have h2 : 2 ∣ t k := by
    obtain ⟨b, hb⟩ := (target_spec (terms k)).1
    rw [ht, hb] at h3 ⊢
    exact Nat.prime_two.dvd_primorial_iff.mpr (le_trans (by decide : 2 ≤ 3)
      (Nat.prime_three.dvd_primorial_iff.mp h3))
  have support (x : ℕ × ℕ) (r : ℕ) (hp : r.Prime) (hd : r ∣ f x) : r = 3 ∨ r = 2 := by
    rcases hp.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have occurs (x : ℕ × ℕ) (hx' : x ∈ domain) : f x ∈ terms k := by
    obtain ⟨hi, hj⟩ := mem_product.mp hx'
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hlt : f x < next (terms k) := by
      rw [hx]
      calc
        f x ≤ 3 ^ (x.1 + 1) * 3 ^ x.2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = 3 ^ (x.1 + 1 + x.2) := (pow_add _ _ _).symm
        _ < 3 ^ e := Nat.pow_lt_pow_right (by decide) (by omega)
    have hf : 0 < f x := by unfold f; positivity
    refine must_use ht hf hlt ?_ (replace_dvd ht k (f x) hf ?_)
    · intro r hr hd
      rcases support x r hr hd with rfl | rfl <;> assumption
    · intro r hr hd
      rw [hx] at hd
      have hr3 := hr.dvd_of_dvd_pow hd
      exact dvd_mul_of_dvd_left (hr3.trans (dvd_pow_self _ (Nat.succ_ne_zero _))) _
  let good := (range n).filter fun i => t i ∣ 6 * (terms i).getLastD 1
  have sub : domain.image f ⊆ good.image (fun i => next (terms i)) := by
    intro z hz
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hz
    have h3x : 3 ∣ f x := dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
    have hp : 0 < f x := by unfold f; positivity
    obtain ⟨i, hi, hix⟩ := before (occurs x hx') ((by decide : 1 < 3).trans_le (Nat.le_of_dvd hp h3x))
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (hi.trans hkn),
      replace_dvd ht i 6 (by decide) ?_⟩, hix⟩
    intro r hr hd
    rw [hix] at hd
    rcases support x r hr hd with rfl | rfl <;> decide
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ heq
    change 3 ^ (i + 1) * 2 ^ j = 3 ^ (u + 1) * 2 ^ v at heq
    have hi : i = u := by
      rcases lt_trichotomy i u with h | h | h
      · exact (OMA.R_oeis_a370740_R1_H1_R2.distinct_levels 3 _ _ _ _ Nat.prime_three
          (by decide) (Nat.succ_lt_succ h) heq).elim
      · exact h
      · exact (OMA.R_oeis_a370740_R1_H1_R2.distinct_levels 3 _ _ _ _ Nat.prime_three
          (by decide) (Nat.succ_lt_succ h) heq.symm).elim
    subst u
    have hj := Nat.mul_left_cancel (by positivity) heq
    have := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective hj
    simp [this]
  have hc := (card_le_card sub).trans (card_image_le.trans (capacity ht n))
  simpa [card_image_of_injective _ inj, domain] using hc

private theorem even_target (i : ℕ) : 2 ∣ t i := by
  obtain ⟨b, hb⟩ := (target_spec (terms i)).1
  have h : 2 ≤ b := by
    by_contra! h
    have hne := (target_spec (terms i)).2
    rw [hb] at hne
    interval_cases b <;> simp [primorial] at hne <;> exact hne (one_mem_terms i)
  rw [ht, hb]
  exact Nat.prime_two.dvd_primorial_iff.mpr h

/-- Every element of the history at least half as large as the current target
was produced at that target. A proper earlier level is smaller by an odd factor. -/
private theorem same_level {j i : ℕ} (hj : j ≤ i) (h : t i ≤ 2 * next (terms j)) :
    t j = t i := by
  have hp := positive ht j
  have hu : next (terms j) ≤ t j := by rw [ht]; exact next_le_target j
  obtain ⟨c, hc⟩ := grows ht hj
  have hc2 : c ≤ 2 := Nat.le_of_mul_le_mul_left (by omega : t j * c ≤ t j * 2) hp
  have hv := positive ht i
  interval_cases c
  · simp [hc] at hv
  · simpa using hc.symm
  · obtain ⟨b, hb⟩ := (target_spec (terms i)).1
    have hsq : Squarefree (t i) := by rw [ht, hb]; exact squarefree_primorial _
    exfalso
    apply Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two
    rw [hc]
    exact mul_dvd_mul (even_target ht j) dvd_rfl

/-- If turns introducing at most the prime 2 are bounded, then every high
output at all sufficiently large targets comes from an odd predecessor. -/
private theorem high_odd (B : ℕ) (hB : ∀ i : ℕ, B < next (terms i) →
    ¬ ∀ r : ℕ, r.Prime → r ∣ next (terms i) → r = 2 ∨ r ∣ (terms i).getLastD 1) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ t i → t i < 2 * next (terms i) → ¬ 2 ∣ (terms i).getLastD 1 := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (output_inj.nat_tendsto_atTop.eventually_gt_atTop B)
  refine ⟨t K + 3, fun i hi hbig hd => ?_⟩
  obtain ⟨m, hm, he, use⟩ := fraction ht Nat.prime_two hd
  have hmem : m ∈ terms i := by simpa using use 1 (by decide) (by decide) (by omega)
  obtain ⟨j, hj, hv⟩ := before hmem (by omega)
  have hji := same_level ht hj.le (by omega)
  have hji' : t (j + 1) = t i := le_antisymm
    (Nat.le_of_dvd (positive ht i) (grows ht hj))
    (hji ▸ Nat.le_of_dvd (positive ht (j + 1)) (grows ht (Nat.le_succ j)))
  have hlate : K ≤ j + 1 := by
    by_contra! h
    have := Nat.le_of_dvd (positive ht K) (grows ht h.le)
    omega
  apply hB (j + 1) (hK _ hlate)
  intro r hr hrd
  have hrT : r ∣ t (j + 1) := by
    rw [← (step_spec (j + 1)).2.2.trans (ht _).symm]
    have hpos := Nat.mul_pos (step_spec (j + 1)).1 (term_pos (last_mem_terms (j + 1)))
    exact rad_prime_dvd hpos.ne' hr (dvd_mul_of_dvd_left hrd _)
  rw [hji', he] at hrT
  rw [terms, List.getLastD_concat, hv]
  exact (hr.dvd_mul.mp hrT).imp_left (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp

omit ht in
/-- The product estimate forces any jump above 3T/4 to start at most at sqrt T. -/
private theorem small_source {x y T : ℕ} (hp : 0 < T) (h : 2 * (x * y) ^ 2 ≤ T ^ 3)
    (hy : 3 * T < 4 * y) : x ^ 2 ≤ T := by
  by_contra! hx
  have hsq := Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0)
  have hyp : T ^ 2 < 2 * y ^ 2 := by nlinarith
  have hl := Nat.mul_lt_mul_of_pos_left hyp hp
  have hr := Nat.mul_le_mul_right (2 * y ^ 2) hx.le
  apply (lt_irrefl (T ^ 3))
  calc
    T ^ 3 = T * T ^ 2 := by ring
    _ < T * (2 * y ^ 2) := hl
    _ ≤ x ^ 2 * (2 * y ^ 2) := hr
    _ = 2 * (x * y) ^ 2 := by ring
    _ ≤ T ^ 3 := h

/-- At a closing step preceded by an odd number, a prime p ≥ 5 in that number
forces a jump to (p-1)T/p. Barring such jumps, the predecessor is a power of 3. -/
private theorem closing {k : ℕ} (hk : next (terms k) = t k)
    (hodd : ∀ i : ℕ, t i = t k → t i < 2 * next (terms i) → ¬ 2 ∣ (terms i).getLastD 1)
    (hprod : ∀ i : ℕ, t i = t k → next (terms i) < t i →
      2 * ((terms i).getLastD 1 * next (terms i)) ^ 2 ≤ (t i) ^ 3)
    (hcut : ∀ i < k, t i = t k → ¬ 2 ∣ (terms i).getLastD 1 →
      ((terms i).getLastD 1) ^ 2 ≤ t i → next (terms i) < t i →
      4 * next (terms i) ≤ 3 * t i) :
    ∃ e : ℕ, (terms k).getLastD 1 = 3 ^ e := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (term_pos (last_mem_terms k)).ne' ?_⟩
  intro p hp hd
  have hn : p ≠ 2 := by
    intro h
    subst p
    exact hodd k rfl (by have := positive ht k; omega) hd
  by_contra h3
  have h5 : 5 ≤ p := by
    by_contra! h
    interval_cases p <;> contradiction
  obtain ⟨m, hm, he, use⟩ := fraction ht hp hd
  obtain ⟨d, hd'⟩ : ∃ d, p = d + 5 := ⟨p - 5, by omega⟩
  have hv : t k = (d + 4) * m + m := by rw [he, hd']; ring
  have h4 : 4 * m ≤ (d + 4) * m := Nat.mul_le_mul_right _ (by omega)
  have hlt : (d + 4) * m < next (terms k) := by omega
  obtain ⟨i, hi, hi'⟩ := before (use (d + 4) (by omega) (by omega) hlt) (by omega)
  have eq := same_level ht hi.le (by omega)
  have hl : next (terms i) < t i := by omega
  have hs := small_source (positive ht i) (hprod i eq hl) (by omega)
  have := hcut i hi eq (hodd i eq (by omega)) hs hl
  omega

/-- The number of closings preceded by powers of three is O(sqrt(number of
levels)). In particular these closings have zero density among all levels. -/
private theorem sparse {n l : ℕ} {S : Finset ℕ} (hcard : 2 * l + 1 < S.card)
    (hs : ∀ k ∈ S, k < n ∧ ∃ e : ℕ, (terms k).getLastD 1 = 3 ^ e) :
    l * l ≤ ((range n).image t).card * 6 := by
  by_contra hlt
  have sub : S.image (fun k => (terms k).getLastD 1) ⊆
      (range (2 * l + 1)).image (fun e => 3 ^ e) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    obtain ⟨hkn, e, he⟩ := hs k hk
    refine mem_image.mpr ⟨e, mem_range.mpr ?_, he.symm⟩
    by_contra! h
    have hp : 1 < (terms k).getLastD 1 := by
      rw [he]
      exact one_lt_pow₀ (by decide) (by omega)
    obtain ⟨j, hj, hj'⟩ := before (last_mem_terms k) hp
    exact hlt (rectangle ht (hj.trans hkn) (by omega : 2 * l < e) (hj'.trans he))
  have h := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ last_inj, card_range] at h
  exact hcard.not_ge h

end

theorem main : H1 → H2 → OMA.R_oeis_a370740_R1_H1_R2.H1 := by
  let t := fun i : ℕ => sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms i}
  have ht (i) : t i = sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms i} := rfl
  rintro ⟨N, hN⟩ ⟨C, hC⟩ B
  by_contra no
  obtain ⟨M, hM⟩ := high_odd ht B (fun i hi h => no ⟨i, hi, h⟩)
  obtain ⟨n, S, hS, hlevels, good⟩ := hC (M + N + 90 * C + 12)
  have hw (k) (hk : k ∈ S) : k < n ∧ ∃ e : ℕ, (terms k).getLastD 1 = 3 ^ e := by
    obtain ⟨hkn, hkt, he, hc⟩ := good k hk
    change M + N + 90 * C + 12 ≤ t k at hkt
    refine ⟨hkn, closing ht he ?_ ?_ hc⟩
    · intro i hi
      exact hM i (by omega)
    · intro i hi
      exact hN i (show N ≤ t i by omega)
  let l := S.card / 3
  have hlarge : 30 * C < l := by unfold l; omega
  have hsmall : S.card ≤ 5 * l := by unfold l; omega
  have hbound : ((range n).image t).card ≤ C * S.card := hlevels
  have hl : 0 < l := by omega
  apply (lt_irrefl (l * l))
  calc
    l * l ≤ ((range n).image t).card * 6 := sparse ht (by unfold l; omega) hw
    _ ≤ C * (5 * l) * 6 := Nat.mul_le_mul_right _ (hbound.trans (Nat.mul_le_mul_left C hsmall))
    _ = 30 * C * l := by ring
    _ < l * l := Nat.mul_lt_mul_of_pos_right hlarge hl

end OMA.R_oeis_a370740_R1_H1_R2_H1_R1
