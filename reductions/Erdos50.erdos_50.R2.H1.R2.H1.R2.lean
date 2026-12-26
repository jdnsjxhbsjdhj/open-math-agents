import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2

-- Reduction Erdos50.erdos_50.R2.H1.R2.H1.R2 of step Erdos50.erdos_50.R2.H1.R2.H1
-- Credit: @IvanTrendafilov
-- Credit: @bennybuoy for the finite-product approach in R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c5f4a3d638e07b42c7b407a5bf4812a2de5bd6/reductions/Erdos50.erdos_50.R2.H1.R2.H1.R1.lean (via LTS Wiki)

/-!
# Testing the totient distribution using two finite sums at a common cutoff

Truncation increases the totient ratio. This determines the direction of both
endpoint shifts in the proved comparison below. See issue #370874.

We multiply the probability of a divisibility pattern by the reciprocal of
the empty-pattern probability Z. Its new weight is the reciprocal of the
totient of the product of its primes. H1 is the weak Mertens estimate for Z.

H2 deals only with finite sums. In the case where the sums are comparable
to length times log cutoff at all sufficiently small scales, it asks for
two windows through x whose sums per unit length are appreciably different.
The windows have the same prime cutoff but may have very different lengths.
In particular no candidate slope or limiting distribution occurs in H2.
-/

/-
For positive integers the complete totient ratio is at most the finite product.
The average loss from omitting the remaining factors is at most the reciprocal
cutoff, so Markov's inequality controls a shift to the left by the square of the scale.

The periodic counting and reciprocal-tail estimates below are adapted from
@Genbox's accepted proof of Schoenberg's theorem, via the LTS Wiki.
-/
-- Credit: @Genbox for periodic counting, factorization and tail estimates
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c5f4a3d638e07b42c7b407a5bf4812a2de5bd6/proofs/Erdos50.erdos_50_schoenberg.lean (via LTS Wiki)

open Filter Set Topology
open scoped Classical

namespace CorrectApprox

set_option maxHeartbeats 2500000 in
theorem correct :
  let mass := fun (m : ℕ) (a b : ℝ) =>
    let P := (Finset.range (m + 1)).filter Nat.Prime
    ∑ S ∈ P.powerset,
      if (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ∈ Ico a b then
        (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹)
      else 0
  ∀ f : ℝ → ℝ,
  (∀ c ∈ Icc (0 : ℝ) 1, {n : ℕ | (Nat.totient n : ℝ) < c * n}.HasDensity (f c)) →
  ∀ h : ℝ, 0 < h → ∀ m : ℕ, 1 ≤ (m : ℝ) * h ^ 4 →
  ∀ a b : ℝ, 0 ≤ a - h ^ 2 → a + h ^ 2 ≤ b → b + h ^ 2 ≤ 1 →
    f (b - h ^ 2) - f a - h ^ 2 ≤ mass m a b ∧
    mass m a b ≤ f b - f (a - h ^ 2) + h ^ 2 := by
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card

  have pd_eq (S : Set ℕ) (b : ℕ) : S.partialDensity Set.univ b = (cnt S b : ℝ) / b := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    have h1 : S ∩ Iio b = ↑((Finset.range b).filter (· ∈ S)) := by
      ext n; simp [and_comm]
    rw [h1, Set.ncard_coe_finset, Nat.ncard_Iio]

  have hasDensity_iff (S : Set ℕ) (d : ℝ) :
      S.HasDensity d ↔ Tendsto (fun b => (cnt S b : ℝ) / b) atTop (𝓝 d) := by
    simp only [Set.HasDensity, pd_eq]

  have cnt_succ (S : Set ℕ) (n : ℕ) :
      cnt S (n + 1) = cnt S n + (if n ∈ S then 1 else 0) := by
    unfold cnt
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

  have cnt_le (S : Set ℕ) (n : ℕ) : cnt S n ≤ n := by
    unfold cnt
    exact (Finset.card_filter_le _ _).trans (by simp)

  have cnt_mono {S T : Set ℕ} (h : S ⊆ T) (n : ℕ) : cnt S n ≤ cnt T n := by
    unfold cnt
    exact Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩)

  have cnt_union_le (S T : Set ℕ) (n : ℕ) : cnt (S ∪ T) n ≤ cnt S n + cnt T n := by
    unfold cnt
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hx ⊢
    tauto

  have cnt_split (S X : Set ℕ) (n : ℕ) : cnt S n = cnt (S ∩ X) n + cnt (S \ X) n := by
    unfold cnt
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union, Set.mem_inter_iff,
        Set.mem_sdiff]; tauto
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_filter, Set.mem_inter_iff, Set.mem_sdiff] at h1 h2; tauto

  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y

  have periodic_mem_add_mul {Y : Set ℕ} {N : ℕ} (h : Per Y N) (n k : ℕ) :
      n ∈ Y ↔ n + N * k ∈ Y := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, h (n + N * k)]; ring_nf

  have periodic_mem_mod {Y : Set ℕ} {N : ℕ} (h : Per Y N) (n : ℕ) : n ∈ Y ↔ n % N ∈ Y := by
    rw [periodic_mem_add_mul h (n % N) (n / N), Nat.mod_add_div]

  have periodic_cnt_add {Y : Set ℕ} {N : ℕ} (h : Per Y N) (n : ℕ) :
      cnt Y (n + N) = cnt Y n + cnt Y N := by
    induction n with
    | zero => simp [cnt]
    | succ n ih =>
      rw [show n + 1 + N = (n + N) + 1 by ring, cnt_succ, ih, cnt_succ]
      have := h n
      by_cases hn : n ∈ Y
      · rw [if_pos hn, if_pos (this.1 hn)]; omega
      · rw [if_neg hn, if_neg (fun h' => hn (this.2 h'))]; omega

  have periodic_cnt_approx {Y : Set ℕ} {N : ℕ} (h : Per Y N) (hN : 0 < N) (n : ℕ) :
      |(cnt Y n : ℝ) - n * (cnt Y N) / N| ≤ N := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < N
      · have h1 : (cnt Y n : ℝ) ≤ n := by exact_mod_cast cnt_le Y n
        have h2 : (cnt Y N : ℝ) ≤ N := by exact_mod_cast cnt_le Y N
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        have h3 : (n : ℝ) * cnt Y N / N ≤ n := by
          rw [div_le_iff₀ hN']; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 : (0 : ℝ) ≤ n * cnt Y N / N :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        have h5 : (n : ℝ) ≤ N := by exact_mod_cast hn.le
        rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (cnt Y n)]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
        have := ih m (by omega)
        rw [periodic_cnt_add h]
        have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        have e : ((cnt Y m + cnt Y N : ℕ) : ℝ) - ((m + N : ℕ) : ℝ) * cnt Y N / N
            = (cnt Y m : ℝ) - m * cnt Y N / N := by
          push_cast; field_simp; ring
        rw [e]; exact this

  have periodic_density {Y : Set ℕ} {N : ℕ} (h : Per Y N) (hN : 0 < N) :
      Y.HasDensity ((cnt Y N : ℝ) / N) := by
    rw [hasDensity_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n0, hn0⟩ := exists_nat_gt ((N : ℝ) / ε)
    refine ⟨n0 + 1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn' : (N : ℝ) / ε < n := lt_of_lt_of_le hn0 (by exact_mod_cast (show n0 ≤ n by omega))
    rw [Real.dist_eq]
    have e : (cnt Y n : ℝ) / n - cnt Y N / N = ((cnt Y n : ℝ) - n * cnt Y N / N) / n := by
      field_simp
    rw [e, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
    refine lt_of_le_of_lt (periodic_cnt_approx h hN n) ?_
    rwa [div_lt_iff₀ hε, mul_comm] at hn'

  have density_unique {S : Set ℕ} {a b : ℝ} (ha : S.HasDensity a) (hb : S.HasDensity b) :
      a = b := tendsto_nhds_unique ha hb

  have density_diff {S X : Set ℕ} {a b : ℝ} (ha : S.HasDensity a)
      (hb : (S ∩ X).HasDensity b) : (S \ X).HasDensity (a - b) := by
    rw [hasDensity_iff] at ha hb ⊢
    refine (ha.sub hb).congr (fun n => ?_)
    rw [cnt_split S X n]; push_cast; ring

  /- Key CRT counting: multiples of a coprime `p` in a periodic set. -/
  have periodic_cnt_dvd {Y : Set ℕ} {N p : ℕ} (h : Per Y N) (hN : 0 < N) (hp : 0 < p)
      (hc : Nat.Coprime p N) : cnt (Y ∩ {n | p ∣ n}) (p * N) = cnt Y N := by
    unfold cnt
    have e1 : (Finset.range (p * N)).filter (· ∈ Y ∩ {n | p ∣ n}) =
        ((Finset.range N).filter (fun k => p * k ∈ Y)).image (p * ·) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Finset.mem_image]
      constructor
      · rintro ⟨h1, h2, k, rfl⟩
        exact ⟨k, ⟨by nlinarith, h2⟩, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        exact ⟨by nlinarith, h2, dvd_mul_right _ _⟩
    refine Eq.trans (b := (((Finset.range N).filter (fun k => p * k ∈ Y)).image (p * ·)).card)
      (by convert congrArg Finset.card e1) ?_
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      simpa [hp.ne'] using hab)]
    -- bijection k ↦ p*k % N
    have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, p * a % N = p * b % N → a = b := by
      intro a ha b hb hab
      simp only [Finset.mem_range] at ha hb
      have h1 : p * a ≡ p * b [MOD N] := hab
      have h2 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hc) h1
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
    have himg : (Finset.range N).image (fun k => p * k % N) = Finset.range N := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
        obtain ⟨k, -, rfl⟩ := hx; exact Nat.mod_lt _ hN
      · rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)]
    apply Finset.card_nbij (fun k => p * k % N)
    · intro k hk
      have hk' := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hN), (periodic_mem_mod h _).1 hk'.2⟩
    · intro a ha b hb hab
      have ha' := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
      have hb' := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      exact hinj a ha'.1 b hb'.1 hab
    · intro m hm
      have hm' := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
      have : m ∈ (Finset.range N).image (fun k => p * k % N) := by
        rw [himg]; exact hm'.1
      obtain ⟨k, hk, hkm⟩ := Finset.mem_image.1 this
      refine ⟨k, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hk, ?_⟩), hkm⟩
      rw [periodic_mem_mod h, hkm]; exact hm'.2

  have periodic_inter_dvd {Y : Set ℕ} {N p : ℕ} (h : Per Y N) :
      Per (Y ∩ {n | p ∣ n}) (p * N) := by
    intro n
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [periodic_mem_add_mul h n p, mul_comm N p, Nat.dvd_add_left (dvd_mul_right p N)]

  have periodic_density_dvd {Y : Set ℕ} {N p : ℕ} (h : Per Y N) (hN : 0 < N) (hp : 0 < p)
      (hc : Nat.Coprime p N) {d : ℝ} (hd : Y.HasDensity d) :
      (Y ∩ {n | p ∣ n}).HasDensity (d / p) := by
    have e := density_unique hd (periodic_density h hN)
    have := periodic_density (periodic_inter_dvd (p := p) h) (Nat.mul_pos hp hN)
    rw [periodic_cnt_dvd h hN hp hc] at this
    convert this using 1
    rw [e]; push_cast; field_simp


  /- The finite model -/

  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)

  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))

  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))

  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := by
    rcases Nat.eq_zero_or_pos p with h | h
    · simp [h]
    · have : (1 : ℝ) / p ≤ 1 := by
        rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h
      linarith

  have g_nonneg (D : Finset ℕ) : 0 ≤ g D := Finset.prod_nonneg fun p _ => one_sub_nonneg' p

  have status_per (Q : Finset ℕ) (R : Finset ℕ → Prop) :
      Per {n | R (status Q n)} (∏ p ∈ Q, p) := by
    intro n
    simp only [Set.mem_ofPred_eq]
    have : status Q (n + ∏ p ∈ Q, p) = status Q n := by
      unfold status
      refine Finset.filter_congr fun p hp => ?_
      exact Nat.dvd_add_left (Finset.dvd_prod_of_mem _ hp)
    rw [this]

  have prod_pos_of_primes (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) : 0 < ∏ p ∈ Q, p :=
    Finset.prod_pos fun p hp => (hQ p hp).pos

  have status_insert {p : ℕ} {Q : Finset ℕ} (n : ℕ) :
      status (insert p Q) n = if p ∣ n then insert p (status Q n) else status Q n := by
    unfold status; rw [Finset.filter_insert]

  have density_status (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
      ∀ D ⊆ Q, {n | status Q n = D}.HasDensity (w Q D) := by
    induction Q using Finset.induction_on with
    | empty =>
      intro D hD
      rw [Finset.subset_empty] at hD
      subst hD
      have : {n | status ∅ n = (∅ : Finset ℕ)} = Set.univ := by
        ext n; simp [status]
      rw [this]
      simp [w]
    | insert p Q hpQ ih =>
      intro D hD
      have hp : p.Prime := hQ p (Finset.mem_insert_self p Q)
      have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ Q, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        exact (Nat.coprime_primes hp (hQ' q hq)).2 (fun h => hpQ (h ▸ hq))
      have hN := prod_pos_of_primes Q hQ'
      have hpS : ∀ n, p ∉ status Q n := fun n h => hpQ (Finset.mem_filter.1 h).1
      by_cases hpD : p ∈ D
      · have hE : D.erase p ⊆ Q := by
          intro x hx
          have := Finset.mem_erase.1 hx
          rcases Finset.mem_insert.1 (hD this.2) with h | h
          · exact absurd h this.1
          · exact h
        have hset : {n | status (insert p Q) n = D} =
            {n | status Q n = D.erase p} ∩ {n | p ∣ n} := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, status_insert]
          by_cases hn : p ∣ n
          · rw [if_pos hn]
            constructor
            · intro h; refine ⟨?_, hn⟩; rw [← h, Finset.erase_insert (hpS n)]
            · intro h; rw [h.1, Finset.insert_erase hpD]
          · rw [if_neg hn]
            constructor
            · intro h; exact absurd (h ▸ hpD) (hpS n)
            · intro h; exact absurd h.2 hn
        rw [hset]
        have := periodic_density_dvd (status_per Q (· = D.erase p)) hN hp.pos hcop (ih hQ' _ hE)
        convert this using 1
        unfold w
        rw [← Finset.mul_prod_erase D _ hpD]
        have : insert p Q \ D = Q \ D.erase p := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd (h1 ▸ hpD) h2
            · exact ⟨h1, fun h => h2 h.2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨Or.inr h1, fun h => h2 ⟨?_, h⟩⟩
            rintro rfl; exact hpQ h1
        rw [this]; ring
      · have hD' : D ⊆ Q := by
          intro x hx
          rcases Finset.mem_insert.1 (hD hx) with h | h
          · exact absurd (h ▸ hx) hpD
          · exact h
        have hset : {n | status (insert p Q) n = D} =
            {n | status Q n = D} \ {n | p ∣ n} := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, status_insert]
          by_cases hn : p ∣ n
          · rw [if_pos hn]
            constructor
            · intro h; exact absurd (h ▸ Finset.mem_insert_self p _) hpD
            · intro h; exact absurd hn h.2
          · rw [if_neg hn]; tauto
        rw [hset]
        have h1 := ih hQ' D hD'
        have h2 := periodic_density_dvd (status_per Q (· = D)) hN hp.pos hcop h1
        have := density_diff h1 h2
        convert this using 1
        unfold w
        have : insert p Q \ D = insert p (Q \ D) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1, h2⟩
          · rintro (h1 | ⟨h1, h2⟩)
            · exact ⟨Or.inl h1, h1 ▸ hpD⟩
            · exact ⟨Or.inr h1, h2⟩
        rw [this, Finset.prod_insert (fun h => hpQ (Finset.mem_sdiff.1 h).1)]
        ring

  have density_pred (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (R : Finset ℕ → Prop) :
      {n | R (status Q n)}.HasDensity (∑ D ∈ Q.powerset.filter R, w Q D) := by
    have hc : ∀ b, cnt {n | R (status Q n)} b =
        ∑ D ∈ Q.powerset.filter R, cnt {n | status Q n = D} b := by
      intro b
      unfold cnt
      rw [Finset.card_eq_sum_card_fiberwise (f := status Q) (t := Q.powerset.filter R)]
      · refine Finset.sum_congr rfl fun D hD => ?_
        congr 1
        ext n
        simp only [Finset.mem_filter, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ (Finset.mem_filter.1 hD).2⟩, h3⟩
      · intro n hn
        have hn' := (Finset.mem_filter.1 hn).2
        exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hn'⟩
    rw [hasDensity_iff]
    have := tendsto_finsetSum (Q.powerset.filter R) (fun D hD =>
      (hasDensity_iff _ _).1 (density_status Q hQ D (Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1)))
    refine this.congr fun b => ?_
    rw [hc b]; push_cast; rw [Finset.sum_div]

  /- Number theory bridge -/

  have phi_eq (n : ℕ) :
      (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    simpa [one_div] using h

  let hK (K n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)

  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime

  have QK_prime (K : ℕ) : ∀ p ∈ QK K, p.Prime := fun _ hp => (Finset.mem_filter.1 hp).2

  have prod_ge (s : Finset ℕ) : 1 - ∑ p ∈ s, 1 / (p : ℝ) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have h0 := one_sub_nonneg' a
      have hy : 0 ≤ ∑ p ∈ s, 1 / (p : ℝ) := Finset.sum_nonneg fun p _ => by positivity
      have hx : 0 ≤ 1 / (a : ℝ) := by positivity
      have : (1 - 1 / (a : ℝ)) * (1 - ∑ p ∈ s, 1 / (p : ℝ)) ≤
          (1 - 1 / (a : ℝ)) * ∏ p ∈ s, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_left ih h0
      nlinarith

  have phi_split {n : ℕ} (hn : n ≠ 0) (K : ℕ) :
      (Nat.totient n : ℝ) = n * (g (status (QK K) n) *
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ))) := by
    rw [phi_eq n, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ K)]
    congr 2
    unfold g status QK
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨⟨by omega, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3, hn⟩, by omega⟩

  have lower_incl {n : ℕ} (hn : n ≠ 0) (K : ℕ) {c : ℝ} (h : g (status (QK K) n) < c) :
      (Nat.totient n : ℝ) < c * n := by
    rw [phi_split hn K]
    have hR : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ)) ≤ 1 :=
      Finset.prod_le_one (fun p _ => one_sub_nonneg' p) (fun p _ => by
        have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith)
    have hR0 : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ)) :=
      Finset.prod_nonneg fun p _ => one_sub_nonneg' p
    have hg := g_nonneg (status (QK K) n)
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have : g (status (QK K) n) * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K),
        (1 - 1 / (p : ℝ)) < c := by nlinarith
    nlinarith

  have upper_incl {n : ℕ} (K : ℕ) {c δ : ℝ} (hδ : δ < 1) (h : (Nat.totient n : ℝ) < c * n)
      (hb : hK K n ≤ δ) : g (status (QK K) n) < c / (1 - δ) := by
    have hn : n ≠ 0 := by rintro rfl; simp at h
    rw [phi_split hn K] at h
    have hR := prod_ge (n.primeFactors.filter (fun p => ¬ p ≤ K))
    unfold hK at hb
    have hg := g_nonneg (status (QK K) n)
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [lt_div_iff₀ (by linarith)]
    have h1 : g (status (QK K) n) * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K),
        (1 - 1 / (p : ℝ)) < c := by
      by_contra hc
      have hc' := le_of_not_gt hc
      nlinarith [mul_le_mul_of_nonneg_left hc' hn'.le]
    have h2 : g (status (QK K) n) * (1 - δ) ≤ g (status (QK K) n) *
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hg
    linarith

  /- The bad set -/

  have tail_sq (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
      ∑ m ∈ (Finset.range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
    have key : ∀ j : ℕ, ∑ m ∈ (Finset.range (j + K + 1)).filter (fun m => ¬ m ≤ K),
        1 / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / ((j + K : ℕ) : ℝ) := by
      intro j
      induction j with
      | zero =>
        have : (Finset.range (0 + K + 1)).filter (fun m => ¬ m ≤ K) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro m hm; simp only [Finset.mem_range] at hm; omega
        rw [this]; simp
      | succ j ih =>
        rw [show j + 1 + K + 1 = (j + K + 1) + 1 by ring, Finset.range_add_one,
          Finset.filter_insert, if_pos (by omega),
          Finset.sum_insert (by simp)]
        have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
        have hjK : (0 : ℝ) < (j + K : ℕ) := by push_cast; positivity
        have e : 1 / (((j + K + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + 1 + K : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith
        linarith
    have hsub : (Finset.range N).filter (fun m => ¬ m ≤ K) ⊆
        (Finset.range (N + K + 1)).filter (fun m => ¬ m ≤ K) :=
      Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))
    calc _ ≤ ∑ m ∈ (Finset.range (N + K + 1)).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) := key N
      _ ≤ 1 / (K : ℝ) := by
          have : (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) := by positivity
          linarith

  have card_mult_le (p N : ℕ) (hp : 0 < p) :
      (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) ≤ N / p := by
    have h : (Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0) ⊆
        (Finset.Icc 1 (N / p)).image (p * ·) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnN, ⟨k, rfl⟩, hn0⟩ := hn
      simp only [Finset.mem_image, Finset.mem_Icc]
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · simp [h] at hn0
        · exact h
      · rw [Nat.le_div_iff_mul_le hp]; linarith
    have h1 := Finset.card_le_card h
    have h2 := Finset.card_image_le (s := Finset.Icc 1 (N / p)) (f := (p * ·))
    simp only [Nat.card_Icc, add_tsub_cancel_right] at h2
    have h3 : ((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card ≤ N / p := h1.trans h2
    calc (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) := by
          exact_mod_cast h3
      _ ≤ N / p := Nat.cast_div_le

  have sum_hK (K N : ℕ) (hK1 : 1 ≤ K) : ∑ n ∈ Finset.range N, hK K n ≤ N / K := by
    have e1 : ∀ n ∈ Finset.range N, hK K n = ∑ p ∈ Finset.range N,
        if (p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0) then 1 / (p : ℝ) else 0 := by
      intro n hn
      rw [← Finset.sum_filter]
      unfold hK
      congr 1
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range] at hn ⊢
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2) hn, ⟨h1, h4⟩, h2, h3⟩
      · rintro ⟨_, ⟨h1, h4⟩, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    have e2 : ∀ p ∈ Finset.range N, (∑ n ∈ Finset.range N,
        if (p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0) then 1 / (p : ℝ) else 0) ≤
        if ¬ p ≤ K then N * (1 / (p : ℝ) ^ 2) else 0 := by
      intro p _
      by_cases hp : p.Prime ∧ ¬ p ≤ K
      · have hiff : ∀ n, ((p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0)) ↔ (p ∣ n ∧ n ≠ 0) :=
          fun n => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
        rw [if_pos hp.2, Finset.sum_congr rfl (fun n _ => if_congr (hiff n) rfl rfl),
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have := card_mult_le p N hp.1.pos
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
        calc (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) * (1 / p)
            ≤ (N / p) * (1 / p) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = N * (1 / (p : ℝ) ^ 2) := by field_simp
      · have : ∀ n, ¬ ((p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0)) := fun n h => hp h.1
        simp only [this, if_false, Finset.sum_const_zero]
        split_ifs <;> positivity
    calc _ ≤ ∑ p ∈ Finset.range N, (if ¬ p ≤ K then N * (1 / (p : ℝ) ^ 2) else 0) :=
          Finset.sum_le_sum e2
      _ = N * ∑ m ∈ (Finset.range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_filter]
      _ ≤ N * (1 / K) := mul_le_mul_of_nonneg_left (tail_sq K hK1 N) (by positivity)
      _ = N / K := by ring

  have cnt_bad (K N : ℕ) (hK1 : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
      (cnt {n | δ < hK K n} N : ℝ) ≤ N / (K * δ) := by
    have hnn : ∀ n, 0 ≤ hK K n := fun n => Finset.sum_nonneg fun p _ => by positivity
    have h1 : (cnt {n | δ < hK K n} N : ℝ) * δ ≤ ∑ n ∈ Finset.range N, hK K n := by
      unfold cnt
      calc (((Finset.range N).filter (· ∈ {n | δ < hK K n})).card : ℝ) * δ
          = ∑ n ∈ (Finset.range N).filter (· ∈ {n | δ < hK K n}), δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ (Finset.range N).filter (· ∈ {n | δ < hK K n}), hK K n :=
            Finset.sum_le_sum fun n hn => (Finset.mem_filter.1 hn).2.le
        _ ≤ ∑ n ∈ Finset.range N, hK K n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hnn n)
    have h2 := sum_hK K N hK1
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK1
    have h3 : (cnt {n | δ < hK K n} N : ℝ) * δ ≤ N / K := h1.trans h2
    rw [le_div_iff₀ hK'] at h3
    rw [le_div_iff₀ (by positivity)]
    calc (cnt {n | δ < hK K n} N : ℝ) * (K * δ) = cnt {n | δ < hK K n} N * δ * K := by ring
      _ ≤ N := h3
  intro mass f hf h hh m hm a b ha hab hb
  have hm1 : 1 ≤ m := by
    by_contra! h0
    have : m = 0 := by omega
    norm_num [this] at hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  have hδ : 0 < h ^ 2 := by positivity
  have ht : h ^ 2 < 1 := by linarith
  let cdf := fun t : ℝ => ∑ D ∈ (QK m).powerset.filter (fun D => g D < t), w (QK m) D
  let A := fun t : ℝ => {n : ℕ | (Nat.totient n : ℝ) < t * n}
  let G := fun t : ℝ => {n : ℕ | g (status (QK m) n) < t}
  let E := {n : ℕ | h ^ 2 < hK m n}
  have model (t : ℝ) : (G t).HasDensity (cdf t) :=
    density_pred (QK m) (QK_prime m) (fun D => g D < t)
  -- A smaller truncated product implies the same strict inequality for the full ratio.
  have cmp (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : cdf t ≤ f t := by
    have hz : (G t ∩ {0}).HasDensity 0 :=
      Nat.hasDensity_zero_of_finite ((Set.finite_singleton 0).subset Set.inter_subset_right)
    have hG := density_diff (model t) hz
    rw [sub_zero] at hG
    exact Set.HasDensity.mono (fun n hn => lower_incl hn.2 m hn.1) hG (hf t ⟨ht0, ht1⟩)
  -- The omitted factors contribute at most h² outside an exceptional set of density at most h².
  have shift (t : ℝ) (ht0 : 0 ≤ t - h ^ 2) (ht1 : t ≤ 1) :
      f (t - h ^ 2) ≤ cdf t + h ^ 2 := by
    have inc : A (t - h ^ 2) ⊆ G t ∪ E := by
      intro n hn
      by_cases he : h ^ 2 < hK m n
      · exact Or.inr he
      · refine Or.inl (lt_of_lt_of_le (upper_incl m ht hn (le_of_not_gt he)) ?_)
        rw [div_le_iff₀ (by linarith : 0 < 1 - h ^ 2)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) hδ.le]
    have limA := (hasDensity_iff (A (t - h ^ 2)) _).1 (hf _ ⟨ht0, by linarith⟩)
    have limG := (hasDensity_iff (G t) _).1 (model t)
    apply le_of_tendsto_of_tendsto limA (limG.add (tendsto_const_nhds (x := h ^ 2)))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have bad : (cnt E N : ℝ) / N ≤ h ^ 2 := by
      rw [div_le_iff₀ hN']
      refine (cnt_bad m N hm1 hδ).trans ?_
      rw [div_le_iff₀ (by positivity : 0 < (m : ℝ) * h ^ 2)]
      nlinarith only [mul_le_mul_of_nonneg_left hm hN'.le]
    have bound := (cnt_mono inc N).trans (cnt_union_le _ _ N)
    calc (cnt (A (t - h ^ 2)) N : ℝ) / N
        ≤ (cnt (G t) N : ℝ) / N + (cnt E N : ℝ) / N := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ hN'.le
          exact_mod_cast bound
      _ ≤ _ := add_le_add_right bad _
  have split : mass m a b = cdf b - cdf a := by
    simp only [mass, cdf, QK, Finset.sum_filter, g, w, one_div, Set.mem_Ico]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun D _ => ?_)
    split_ifs <;> grind
  rw [split]
  constructor
  · linarith only [shift b (by linarith) (by linarith), cmp a (by linarith) (by linarith)]
  · linarith only [cmp b (by linarith) (by linarith), shift a ha (by linarith)]

end CorrectApprox

open Set
namespace OMA.R_Erdos50_erdos_50_R2_H1_R2_H1_R2

/-- A weak two-sided Mertens bound. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
    let Z := ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹
    1 + Real.log m ≤ C * Z ∧ Z ≤ C * (1 + Real.log m)

/-- Discrepancy of reciprocal-totient sums in the case of regular volume growth. -/
def H2 : Prop :=
  let W := fun (m : ℕ) (a h : ℝ) =>
    let P := (Finset.range (m + 1)).filter Nat.Prime
    ∑ S ∈ P.powerset,
      if (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ∈ Ico a (a + h) then
        ∏ p ∈ S, ((p : ℝ) - 1)⁻¹
      else 0
  ∀ x ∈ Set.Ioo (0 : ℝ) 1, (¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d) → Irrational x →
    (∀ B > (0 : ℝ), ∃ δ > 0, ∀ d : ℕ, 0 < d → Squarefree d → 0 < |(d.totient : ℝ) / d - x| →
      |(d.totient : ℝ) / d - x| < δ →
      B ≤ (d : ℝ) * |(d.totient : ℝ) / d - x| * (1 + Real.log |(d.totient : ℝ) / d - x|⁻¹)) →
    (∃ C > (0 : ℝ), ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d) → (∀ d ∈ D, ∏ p ∈ d.primeFactors, p = d) →
      (∀ d ∈ D, ∀ p ∈ d.primeFactors, h * (p : ℝ) < 1) →
      (∀ d ∈ D, |(d.totient : ℝ) / d - x| ≤ h) →
      (∑ d ∈ D, (d : ℝ)⁻¹) ≤ C * h * (1 + Real.log h⁻¹)) →
    (∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ →
      ∀ m : ℕ, 2 ≤ m → 1 ≤ (m : ℝ) * h ^ 4 → ∀ a : ℝ, a ≤ x → x ≤ a + h →
        c * h * (1 + Real.log m) ≤ W m a h ∧ W m a h ≤ D * h * (1 + Real.log m)) →
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ h t : ℝ, 0 < h ∧ h < δ ∧ 0 < t ∧ t < δ ∧
      ∃ m : ℕ, 2 ≤ m ∧ 1 ≤ (m : ℝ) * h ^ 4 ∧ 1 ≤ (m : ℝ) * t ^ 4 ∧
      ∃ a b : ℝ, a ≤ x ∧ x ≤ a + h ∧ b ≤ x ∧ x ≤ b + t ∧
        ε * h * t * (1 + Real.log m) < |t * W m a h - h * W m b t|


set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2_H1_R2.H1 := by
  rintro ⟨C, hC, mert⟩ diff f hf x hx hn hi hA hB ⟨y, hy, hd⟩
  let mass := fun (m : ℕ) (a b : ℝ) =>
    let P := (Finset.range (m + 1)).filter Nat.Prime
    ∑ S ∈ P.powerset,
      if (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ∈ Ico a b then
        (∏ p ∈ S, (p : ℝ)⁻¹) * ∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹)
      else 0
  let Z := fun (m : ℕ) => ∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹
  let W := fun (m : ℕ) (a h : ℝ) =>
    let P := (Finset.range (m + 1)).filter Nat.Prime
    ∑ S ∈ P.powerset,
      if (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ∈ Ico a (a + h) then
        ∏ p ∈ S, ((p : ℝ) - 1)⁻¹
      else 0
  have compare (m : ℕ) (a h : ℝ) : W m a h = Z m * mass m a (a + h) := by
    let P := (Finset.range (m + 1)).filter Nat.Prime
    unfold W mass
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hs : S ⊆ P := Finset.mem_powerset.mp hS
    split_ifs
    · have hp (p : ℕ) (h : p ∈ P) : 1 < (p : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp h).2.one_lt
      have nzero (p : ℕ) (h : p ∈ P) : 1 - (p : ℝ)⁻¹ ≠ 0 :=
        (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp p h))).ne'
      have fac : Z m = (∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹)⁻¹) *
          ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ :=
        (Finset.prod_sdiff hs).symm
      have nz : (∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp' => nzero p (Finset.mem_sdiff.mp hp').1
      have iv : (∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹)⁻¹) =
          (∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹))⁻¹ := Finset.prod_inv_distrib _
      rw [fac, iv]
      change _ = _ * (_ * ∏ p ∈ P \ S, (1 - (p : ℝ)⁻¹))
      rw [show ∀ u v z : ℝ, z⁻¹ * u * (v * z) = z⁻¹ * z * (u * v) from
        fun _ _ _ => by ring, inv_mul_cancel₀ nz, one_mul, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp' => ?_
      have gt := hp p (hs hp')
      have h0 : (p : ℝ) ≠ 0 := by linarith
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 := nzero p (hs hp')
      field_simp
    · rw [mul_zero]
  have zbd (m : ℕ) (hm : 2 ≤ m) : 0 < 1 + Real.log m ∧ 0 < Z m ∧
      1 + Real.log m ≤ C * Z m ∧ Z m ≤ C * (1 + Real.log m) := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hL : 0 < 1 + Real.log m := by linarith [Real.log_nonneg hm']
    have hv : 1 + Real.log m ≤ C * Z m ∧ Z m ≤ C * (1 + Real.log m) := mert m hm
    exact ⟨hL, pos_of_mul_pos_right (hL.trans_le hv.1) hC.le, hv⟩
  have flat (ε : ℝ) (he : 0 < ε) : ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ →
      ∀ m : ℕ, 1 ≤ (m : ℝ) * h ^ 4 → ∀ a : ℝ, a ≤ x → x ≤ a + h →
        |mass m a (a + h) - y * h| ≤ ε * h := by
    have ht : 0 < ε / 8 := by positivity
    obtain ⟨r, hr, loc⟩ := Metric.mem_nhdsWithin_iff.mp (hd.isLittleO.def ht)
    let R := min r (min x (1 - x))
    have hR : 0 < R := lt_min hr (lt_min hx.1 (sub_pos.mpr hx.2))
    refine ⟨min (R / 2) (min 1 (ε / (2 * (y + 1)))),
      lt_min (by positivity) (lt_min zero_lt_one (by positivity)), ?_⟩
    intro h hp hs m hm a ha hb
    simp only [lt_min_iff] at hs
    have hK : 2 * h < R := by linarith [hs.1]
    have small : h ^ 2 ≤ h := by nlinarith [hs.2.1]
    have inside (z : ℝ) (hz : |z - x| ≤ 2 * h) : z ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨left, right⟩ := abs_le.mp hz
      have hx0 : 2 * h < x := (lt_min_iff.mp (lt_min_iff.mp hK).2).1
      have hx1 : 2 * h < 1 - x := (lt_min_iff.mp (lt_min_iff.mp hK).2).2
      exact ⟨by linarith only [left, hx0], by linarith only [right, hx1]⟩
    have err (z : ℝ) (hz : |z - x| ≤ 2 * h) :
        |f z - f x - (z - x) * y| ≤ ε * h / 4 := by
      have ball : z ∈ Metric.ball x r := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (lt_min_iff.mp (hz.trans_lt hK)).1
      have e := loc ⟨ball, inside z hz⟩
      change ‖f z - f x - (z - x) • y‖ ≤ ε / 8 * ‖z - x‖ at e
      simp only [Real.norm_eq_abs, smul_eq_mul] at e
      exact e.trans ((mul_le_mul_of_nonneg_left hz ht.le).trans (by linarith))
    have cost : h ^ 2 * y + h ^ 2 ≤ ε * h / 2 := by
      nlinarith only [mul_lt_mul_of_pos_right
        ((lt_div_iff₀ (by positivity : 0 < 2 * (y + 1))).mp hs.2.2) hp]
    have hu : |a - h ^ 2 - x| ≤ 2 * h := by rw [abs_le]; constructor <;> nlinarith
    have hv : |a + h + h ^ 2 - x| ≤ 2 * h := by rw [abs_le]; constructor <;> nlinarith
    obtain ⟨lower, upper⟩ := CorrectApprox.correct f hf h hp m hm a (a + h)
      (inside _ hu).1 (by linarith) (inside _ hv).2
    have eu := abs_le.mp (err a (by rw [abs_le]; constructor <;> linarith))
    have ev := abs_le.mp (err (a + h) (by rw [abs_le]; constructor <;> linarith))
    have eu' := abs_le.mp (err (a - h ^ 2) hu)
    have ev' := abs_le.mp (err (a + h - h ^ 2) (by rw [abs_le]; constructor <;> nlinarith))
    apply abs_le.mpr
    change -_ ≤ mass m a (a + h) - y * h ∧ _
    change _ ≤ mass m a (a + h) at lower
    change mass m a (a + h) ≤ _ at upper
    constructor
    · linarith only [lower, ev'.1, eu.2, cost]
    · linarith only [upper, eu'.1, ev.2, cost]
  have uniform (ε : ℝ) (he : 0 < ε) : ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ →
      ∀ m : ℕ, 2 ≤ m → 1 ≤ (m : ℝ) * h ^ 4 → ∀ a : ℝ, a ≤ x → x ≤ a + h →
        |W m a h - Z m * (y * h)| ≤ ε * h * (1 + Real.log m) := by
    obtain ⟨δ, hd', H⟩ := flat (ε / C) (by positivity)
    refine ⟨δ, hd', ?_⟩
    intro h hp hs m hm hh a ha hb
    obtain ⟨_, hz, _, hZ⟩ := zbd m hm
    rw [compare, ← mul_sub, abs_mul, abs_of_pos hz]
    exact (mul_le_mul hZ (H h hp hs m hh a ha hb) (abs_nonneg _) (by positivity)).trans
      (by field_simp; linarith)
  have both : ∃ c > (0 : ℝ), ∃ D > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ →
      ∀ m : ℕ, 2 ≤ m → 1 ≤ (m : ℝ) * h ^ 4 → ∀ a : ℝ, a ≤ x → x ≤ a + h →
        c * h * (1 + Real.log m) ≤ W m a h ∧ W m a h ≤ D * h * (1 + Real.log m) := by
    obtain ⟨δ, hd', H⟩ := flat (y / 2) (by positivity)
    refine ⟨y / (2 * C), by positivity, 2 * y * C, by positivity, δ, hd', ?_⟩
    intro h hp hs m hm hh a ha hb
    obtain ⟨hL, hz, hl, hZ⟩ := zbd m hm
    obtain ⟨h₁, h₂⟩ := abs_le.mp (H h hp hs m hh a ha hb)
    rw [compare]
    constructor
    · calc
        _ ≤ Z m * (y / 2 * h) := by
          field_simp
          exact hl
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h₁]) hz.le
    · calc
        _ ≤ Z m * (2 * y * h) := mul_le_mul_of_nonneg_left (by nlinarith only [h₂, mul_pos hy hp]) hz.le
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hZ (by positivity : 0 ≤ 2 * y * h)]
  obtain ⟨ε, he, bad⟩ := diff x hx hn hi hA hB both
  obtain ⟨δ, hd', H⟩ := uniform (ε / 2) (by positivity)
  obtain ⟨h, t, hp, hs, tp, ts, m, hm, hh, ht, a, b, ha, ha', hb, hb', e⟩ := bad δ hd'
  change ε * h * t * (1 + Real.log m) < |t * W m a h - h * W m b t| at e
  have e₁ := abs_le.mp (H h hp hs m hm hh a ha ha')
  have e₂ := abs_le.mp (H t tp ts m hm ht b hb hb')
  apply (not_lt_of_ge (abs_le.mpr ?_)) e
  constructor
  · linarith only [mul_le_mul_of_nonneg_left e₁.1 tp.le, mul_le_mul_of_nonneg_left e₂.2 hp.le]
  · linarith only [mul_le_mul_of_nonneg_left e₁.2 tp.le, mul_le_mul_of_nonneg_left e₂.1 hp.le]

end OMA.R_Erdos50_erdos_50_R2_H1_R2_H1_R2
