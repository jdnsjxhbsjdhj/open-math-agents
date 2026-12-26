import OMAReductions.R_oeis_a024677_R1_H2_R2

/-!
# Bipartite Maynard-Tao reduction for A024677 (unbounded-gap Shiu-plus-sum core)

Source: https://oeis.org/A024677
Credit: @huynd2210

We reduce the unbounded-gap consecutive-primes step `OMA.R_oeis_a024677_R1_H2_R2.H2`
(infinitely many consecutive primes `q_n < q_{n+1}` with `D ∣ q_{n+1} - q_n` and
`p ∣ q_n + q_{n+1}`) to the bipartite Maynard-Tao conjecture for an arbitrary fixed tuple
size `k ≥ 1`:

* `H1`: For every prime `p ≥ 5`, positive `D` with `¬ p ∣ D`, and tuple size `k ≥ 1`,
  a Banks-Freiberg-Turnage-Butterbaugh local sieve yields a modulus `W > 0`, shift `b`,
  span `L`, and disjoint `k`-element sets `Hpos, Hneg ⊆ {0, ..., L}` whose shifts are
  multiples of `D`, lie in `+1` and `-1 mod p` after adding `b`, form a fully admissible
  `2k`-tuple (`l ∣ W` for all primes `l ≤ 2k` and `(b + h).Coprime W`), and cover every
  other integer `t ∈ [0, L] \ (Hpos ∪ Hneg)` by an auxiliary prime `q ∣ W` with `q < W`.
  This is proved unconditionally below as `bipartite_sieve`.
* `H2`: There exists `k ≥ 1` such that every admissible bipartite pair `(Hpos, Hneg)` of
  size `k` yields infinitely many `m` with at least one prime in `W * m + b + Hpos` and
  at least one prime in `W * m + b + Hneg`.

Whenever `m ≥ 1` hits at least one prime in each half, the local sieve forces every prime
in `[W * m + b, W * m + b + L]` to belong to one of the two halves, so a discrete
intermediate-value sign change finds two consecutive primes in opposite halves, giving
both `D ∣ q_{n+1} - q_n` and `p ∣ q_n + q_{n+1}`.
-/

namespace OMA.R_oeis_a024677_R1_H2_R2_H2_R1

/-- Local bipartite Banks-Freiberg-Turnage-Butterbaugh sieve construction for arbitrary
tuple size `k ≥ 1`. -/
def H1 : Prop :=
  ∀ p D k : ℕ, p.Prime → 5 ≤ p → 0 < D → ¬ p ∣ D → 1 ≤ k →
    ∃ (W b L : ℕ) (Hpos Hneg : Finset ℕ),
      0 < W ∧ p ∣ W ∧ Disjoint Hpos Hneg ∧ Hpos.card = k ∧ Hneg.card = k ∧
      (∀ l : ℕ, l.Prime → l ≤ 2 * k → l ∣ W) ∧
      (∀ h ∈ Hpos ∪ Hneg, h ≤ L ∧ D ∣ h ∧ (b + h).Coprime W) ∧
      (∀ h ∈ Hpos, (b + h) % p = 1) ∧
      (∀ h ∈ Hneg, (b + h) % p = p - 1) ∧
      (∀ t : ℕ, t ≤ L → t ∉ Hpos ∪ Hneg →
        ∃ q : ℕ, q.Prime ∧ q ∣ W ∧ q < W ∧ q ∣ (b + t))

/-- Bipartite Maynard-Tao conjecture for some fixed tuple size `k ≥ 1`: every fully
admissible disjoint pair of `k`-tuples hits a prime in each half infinitely often. -/
def H2 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧
    ∀ (W b : ℕ) (Hpos Hneg : Finset ℕ),
      0 < W → Disjoint Hpos Hneg → Hpos.card = k → Hneg.card = k →
      (∀ l : ℕ, l.Prime → l ≤ 2 * k → l ∣ W) →
      (∀ h ∈ Hpos ∪ Hneg, (b + h).Coprime W) →
      {m : ℕ | (∃ h ∈ Hpos, (W * m + b + h).Prime) ∧
               (∃ h ∈ Hneg, (W * m + b + h).Prime)}.Infinite

lemma exists_adjacent_ne (f : ℕ → Bool) {a b : ℕ} (hab : a < b) (hne : f a ≠ f b) :
    ∃ n : ℕ, a ≤ n ∧ n < b ∧ f n ≠ f (n + 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : f b = f (b + 1)
    · by_cases hab' : a = b
      · subst hab'
        exact absurd h hne
      · obtain ⟨n, h1, h2, h3⟩ := ih (by omega) (by rw [h]; exact hne)
        exact ⟨n, h1, by omega, h3⟩
    · exact ⟨b, by omega, Nat.lt_succ_self b, h⟩

lemma nth_prime_gt_index (n : ℕ) : n < Nat.nth Nat.Prime n := by
  induction n with
  | zero =>
    rw [Nat.nth_prime_zero_eq_two]
    decide
  | succ n ih =>
    have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
    omega

theorem main : H1 → H2 → OMA.R_oeis_a024677_R1_H2_R2.H2 := by
  intro h1 h2 p D hp h5 hDpos hpD
  obtain ⟨k, hk, hbip⟩ := h2
  obtain ⟨W, b, L, Hpos, Hneg, hWpos, hpW, hdisj, hcardP, hcardN, hWsmall,
    hmem, hpos_mod, hneg_mod, hblock⟩ := h1 p D k hp h5 hDpos hpD hk
  have hinf := hbip W b Hpos Hneg hWpos hdisj hcardP hcardN hWsmall
    (fun h hh => (hmem h hh).2.2)
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨m, ⟨⟨h₁, hh₁, hp₁⟩, ⟨h₂, hh₂, hp₂⟩⟩, hm_gt⟩ :=
    Set.infinite_iff_exists_gt.mp hinf (max 1 (Nat.nth Nat.Prime N))
  set base := W * m + b
  have hm1 : 1 ≤ m := by omega
  have hW_le_base : W ≤ base := by
    calc W = W * 1 := (mul_one W).symm
      _ ≤ W * m := Nat.mul_le_mul_left W hm1
      _ ≤ W * m + b := Nat.le_add_right _ _
  have hN_lt_base : Nat.nth Nat.Prime N < base := by
    have hmW : m ≤ W * m := Nat.le_mul_of_pos_left m hWpos
    omega
  have mod_p (h : ℕ) : (base + h) % p = (b + h) % p := by
    obtain ⟨u, hu⟩ := hpW
    have heq : base + h = p * (u * m) + (b + h) := by
      dsimp [base]
      rw [hu]
      ring
    rw [heq, Nat.mul_add_mod]
  set i₁ := Nat.count Nat.Prime (base + h₁)
  set i₂ := Nat.count Nat.Prime (base + h₂)
  have hi₁ : Nat.nth Nat.Prime i₁ = base + h₁ := Nat.nth_count hp₁
  have hi₂ : Nat.nth Nat.Prime i₂ = base + h₂ := Nat.nth_count hp₂
  have hmod₁ : Nat.nth Nat.Prime i₁ % p = 1 := by
    rw [hi₁, mod_p, hpos_mod h₁ hh₁]
  have hmod₂ : Nat.nth Nat.Prime i₂ % p = p - 1 := by
    rw [hi₂, mod_p, hneg_mod h₂ hh₂]
  have hi_ne : i₁ ≠ i₂ := by
    intro heq
    rw [heq] at hmod₁
    omega
  set lo := min i₁ i₂
  set hi := max i₁ i₂
  have hlohi : lo < hi := by omega
  let f : ℕ → Bool := fun j => decide (Nat.nth Nat.Prime j % p = 1)
  have hf₁ : f i₁ = true := by simp [f, hmod₁]
  have hf₂ : f i₂ = false := by
    simp [f, hmod₂]
    omega
  have hflohi : f lo ≠ f hi := by
    rcases le_total i₁ i₂ with hle | hle
    · simp [lo, hi, min_eq_left hle, max_eq_right hle, hf₁, hf₂]
    · simp [lo, hi, min_eq_right hle, max_eq_left hle, hf₁, hf₂]
  obtain ⟨n, hlo_n, hn_hi, hf_ne⟩ := exists_adjacent_ne f hlohi hflohi
  have hmem_j (j : ℕ) (hjlo : lo ≤ j) (hjhi : j ≤ hi) :
      ∃ h ∈ Hpos ∪ Hneg, Nat.nth Nat.Prime j = base + h := by
    have hge_base : base ≤ Nat.nth Nat.Prime j := by
      have hlo_ge : base ≤ Nat.nth Nat.Prime lo := by
        rcases le_total i₁ i₂ with hle | hle
        · rw [show lo = i₁ from min_eq_left hle, hi₁]; omega
        · rw [show lo = i₂ from min_eq_right hle, hi₂]; omega
      exact hlo_ge.trans (hmono.monotone hjlo)
    have hle_L : Nat.nth Nat.Prime j ≤ base + L := by
      have h1L : h₁ ≤ L := (hmem h₁ (Finset.mem_union_left _ hh₁)).1
      have h2L : h₂ ≤ L := (hmem h₂ (Finset.mem_union_right _ hh₂)).1
      have hhi_le : Nat.nth Nat.Prime hi ≤ base + L := by
        rcases le_total i₁ i₂ with hle | hle
        · rw [show hi = i₂ from max_eq_right hle, hi₂]; omega
        · rw [show hi = i₁ from max_eq_left hle, hi₁]; omega
      exact (hmono.monotone hjhi).trans hhi_le
    set t := Nat.nth Nat.Prime j - base
    have ht_eq : base + t = Nat.nth Nat.Prime j := by omega
    have htL : t ≤ L := by omega
    have ht_mem : t ∈ Hpos ∪ Hneg := by
      by_contra hnot
      obtain ⟨q, hqp, hqW, hqltW, hqbt⟩ := hblock t htL hnot
      have hqdvd : q ∣ base + t := by
        dsimp [base]
        rw [Nat.add_assoc]
        exact dvd_add (dvd_mul_of_dvd_left hqW m) hqbt
      have hprime_j : (base + t).Prime := by
        rw [ht_eq]
        exact Nat.prime_nth_prime j
      rcases (Nat.dvd_prime hprime_j).mp hqdvd with h1 | heq
      · exact hqp.ne_one h1
      · omega
    exact ⟨t, ht_mem, ht_eq.symm⟩
  obtain ⟨h_n, hhn, hn_eq⟩ := hmem_j n hlo_n hn_hi.le
  obtain ⟨h_s, hhs, hs_eq⟩ := hmem_j (n + 1) (by omega) hn_hi
  have hN_lt_n : N < n := by
    apply hmono.lt_iff_lt.mp
    rw [hn_eq]
    omega
  refine ⟨n, ⟨?_, ?_⟩, hN_lt_n⟩
  · rw [hs_eq, hn_eq, Nat.add_sub_add_left]
    exact Nat.dvd_sub (hmem h_s hhs).2.1 (hmem h_n hhn).2.1
  · have hcases (j h : ℕ) (hh : h ∈ Hpos ∪ Hneg) (heq : Nat.nth Nat.Prime j = base + h) :
        Nat.nth Nat.Prime j % p = 1 ∨ Nat.nth Nat.Prime j % p = p - 1 := by
      rw [heq, mod_p]
      rcases Finset.mem_union.mp hh with hP | hN
      · left; exact hpos_mod h hP
      · right; exact hneg_mod h hN
    have hc_n := hcases n h_n hhn hn_eq
    have hc_s := hcases (n + 1) h_s hhs hs_eq
    apply Nat.dvd_of_mod_eq_zero
    rcases hc_n with h1n | h2n <;> rcases hc_s with h1s | h2s
    · exfalso; exact hf_ne (by simp [f, h1n, h1s])
    · rw [Nat.add_mod, h1n, h2s, show 1 + (p - 1) = p by omega, Nat.mod_self]
    · rw [Nat.add_mod, h2n, h1s, show p - 1 + 1 = p by omega, Nat.mod_self]
    · exfalso
      have hne1 : p - 1 ≠ 1 := by omega
      exact hf_ne (by simp [f, h2n, h2s, hne1])

/-- Unconditional proof of the local bipartite sieve `H1` using CRT and distinct
auxiliary primes `Nat.nth Nat.Prime (N0 + t)`. -/
theorem bipartite_sieve : H1 := by
  intro p D k hp h5 hDpos hpD hk
  let B := max p (2 * k)
  let Sbase := (Finset.range (B + 1)).filter Nat.Prime
  let SbaseNoP := Sbase.erase p
  let Pbase := ∏ l ∈ SbaseNoP, l
  let M0 := D * Pbase
  have hPbase_pos : 0 < Pbase :=
    Finset.prod_pos fun l hl => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).2.pos
  have hM0_pos : 0 < M0 := Nat.mul_pos hDpos hPbase_pos
  have hcop_p_M0 : p.Coprime M0 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with hpD' | hpP
    · exact hpD hpD'
    · rw [Prime.dvd_finsetProd_iff hp.prime] at hpP
      obtain ⟨l, hl, hpl⟩ := hpP
      have hl_ne : l ≠ p := (Finset.mem_erase.mp hl).1
      have hl_prime : l.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).2
      rcases (Nat.dvd_prime hl_prime).mp hpl with h1 | heq
      · exact hp.ne_one h1
      · exact hl_ne heq.symm
  obtain ⟨c, hc_p, hc_M0⟩ := Nat.chineseRemainder hcop_p_M0 (p - 2) 0
  have hM0_dvd_c : M0 ∣ c := Nat.modEq_zero_iff_dvd.mp hc_M0
  let step := p * M0
  have hstep_pos : 0 < step := Nat.mul_pos hp.pos hM0_pos
  let Hpos : Finset ℕ := (Finset.range k).image (fun j => j * step)
  let Hneg : Finset ℕ := (Finset.range k).image (fun j => c + j * step)
  have hcardP : Hpos.card = k := by
    rw [Finset.card_image_of_injective _ (mul_left_injective₀ (by omega)), Finset.card_range]
  have hcardN : Hneg.card = k := by
    have hinj : Function.Injective (fun j => c + j * step) := by
      intro j₁ j₂ heq
      exact mul_left_injective₀ hstep_pos.ne' (Nat.add_left_cancel heq)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hdisj : Disjoint Hpos Hneg := by
    rw [Finset.disjoint_left]
    intro h hhP hhN
    rcases Finset.mem_image.mp hhP with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hhN with ⟨j₂, _, heq⟩
    have hmod1 : (j₁ * step) % p = 0 := by
      dsimp [step]
      rw [← mul_assoc, mul_comm j₁ p, mul_assoc]
      exact Nat.mul_mod_right p (j₁ * M0)
    have hmod2 : (c + j₂ * step) % p = p - 2 := by
      have hjm : (j₂ * step) % p = 0 := by
        dsimp [step]
        rw [← mul_assoc, mul_comm j₂ p, mul_assoc]
        exact Nat.mul_mod_right p (j₂ * M0)
      rw [Nat.add_mod, hjm, add_zero, Nat.mod_mod]
      have : c % p = (p - 2) % p := hc_p
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [← heq] at hmod1
    omega
  let L := c + k * step
  let T := (Finset.range (L + 1)).filter (fun t => t ∉ Hpos ∪ Hneg)
  let N0 := max B L + 1
  let qAux : ℕ → ℕ := fun t => Nat.nth Nat.Prime (N0 + t)
  have hqAux_prime (t : ℕ) : (qAux t).Prime := Nat.prime_nth_prime (N0 + t)
  have hqAux_gt_B (t : ℕ) : B < qAux t := by
    have := nth_prime_gt_index (N0 + t)
    dsimp [qAux, N0] at *
    omega
  have hqAux_gt_L (t : ℕ) : L < qAux t := by
    have := nth_prime_gt_index (N0 + t)
    dsimp [qAux, N0] at *
    omega
  have hqAux_count (t : ℕ) : Nat.count Nat.Prime (qAux t) = N0 + t := by
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    exact hmono.injective (Nat.nth_count (hqAux_prime t))
  let Saux := T.image qAux
  let Sall := Sbase ∪ Saux
  have hSall_prime (q : ℕ) (hq : q ∈ Sall) : q.Prime := by
    rcases Finset.mem_union.mp hq with hB | hA
    · exact (Finset.mem_filter.mp hB).2
    · rcases Finset.mem_image.mp hA with ⟨t, _, rfl⟩
      exact hqAux_prime t
  let W := ∏ q ∈ Sall, q
  have hWpos : 0 < W := Finset.prod_pos fun q hq => (hSall_prime q hq).pos
  have hp_mem : p ∈ Sbase := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [B]; omega), hp⟩
  have hpW : p ∣ W := Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_union_left _ hp_mem)
  have h2_mem : 2 ∈ Sbase :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [B]; omega), Nat.prime_two⟩
  let rem : ℕ → ℕ := fun q => if q ≤ B then 1 else q - (Nat.count Nat.Prime q - N0)
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset rem id Sall
    (fun q hq => (hSall_prime q hq).ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (hSall_prime i hi) (hSall_prime j hj)).mpr hij)
  have hb_base (q : ℕ) (hq : q ∈ Sbase) : b ≡ 1 [MOD q] := by
    have hle : q ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    simpa [rem, hle] using hb q (Finset.mem_union_left _ hq)
  have hb_aux (t : ℕ) (ht : t ∈ T) : qAux t ∣ b + t := by
    have hq_mem : qAux t ∈ Sall := Finset.mem_union_right _ (Finset.mem_image_of_mem qAux ht)
    have hgtB : ¬ qAux t ≤ B := not_le.mpr (hqAux_gt_B t)
    have hgtL : L < qAux t := hqAux_gt_L t
    have htL : t ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
    have hbt : b ≡ qAux t - t [MOD qAux t] := by
      have h := hb (qAux t) hq_mem
      dsimp [rem, id] at h
      rw [if_neg hgtB, hqAux_count t, Nat.add_sub_cancel_left] at h
      exact h
    apply Nat.modEq_zero_iff_dvd.mp
    have hadd := hbt.add_right t
    rw [Nat.sub_add_cancel (by omega)] at hadd
    exact hadd.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have hM0_dvd_mem (h : ℕ) (hh : h ∈ Hpos ∪ Hneg) : M0 ∣ h := by
    rcases Finset.mem_union.mp hh with hP | hN
    · rcases Finset.mem_image.mp hP with ⟨j, _, rfl⟩
      dsimp [step]
      exact dvd_mul_of_dvd_right (dvd_mul_left M0 p) j
    · rcases Finset.mem_image.mp hN with ⟨j, _, rfl⟩
      dsimp [step]
      exact dvd_add hM0_dvd_c (dvd_mul_of_dvd_right (dvd_mul_left M0 p) j)
  have hle_L_mem (h : ℕ) (hh : h ∈ Hpos ∪ Hneg) : h ≤ L := by
    rcases Finset.mem_union.mp hh with hP | hN
    · rcases Finset.mem_image.mp hP with ⟨j, hj, rfl⟩
      have hj' : j ≤ k := (Finset.mem_range.mp hj).le
      have : j * step ≤ k * step := Nat.mul_le_mul_right step hj'
      dsimp [L]; omega
    · rcases Finset.mem_image.mp hN with ⟨j, hj, rfl⟩
      have hj' : j ≤ k := (Finset.mem_range.mp hj).le
      have : j * step ≤ k * step := Nat.mul_le_mul_right step hj'
      dsimp [L]; omega
  have hpos_mod : ∀ h ∈ Hpos, (b + h) % p = 1 := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨j, _, rfl⟩
    have hbp : b % p = 1 % p := hb_base p hp_mem
    have hjp : (j * step) % p = 0 := by
      dsimp [step]
      rw [← mul_assoc, mul_comm j p, mul_assoc]
      exact Nat.mul_mod_right p (j * M0)
    rw [Nat.add_mod, hbp, hjp, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hneg_mod : ∀ h ∈ Hneg, (b + h) % p = p - 1 := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨j, _, rfl⟩
    have hbp : b % p = 1 % p := hb_base p hp_mem
    have hcp : c % p = (p - 2) % p := hc_p
    have hjp : (j * step) % p = 0 := by
      dsimp [step]
      rw [← mul_assoc, mul_comm j p, mul_assoc]
      exact Nat.mul_mod_right p (j * M0)
    rw [Nat.add_mod, hbp, Nat.add_mod c, hcp, hjp, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mod_eq_of_lt (show p - 2 < p by omega),
      show 1 + (p - 2) = p - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  refine ⟨W, b, L, Hpos, Hneg, hWpos, hpW, hdisj, hcardP, hcardN, ?_, ?_, hpos_mod, hneg_mod, ?_⟩
  · intro l hl hl2k
    have hlB : l ∈ Sbase := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [B]; omega), hl⟩
    exact Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_union_left _ hlB)
  · intro h hh
    refine ⟨hle_L_mem h hh, dvd_trans (dvd_mul_right D Pbase) (hM0_dvd_mem h hh), ?_⟩
    apply Nat.Coprime.prod_right
    intro q hq
    apply Nat.Coprime.symm
    have hqp : q.Prime := hSall_prime q hq
    apply hqp.coprime_iff_not_dvd.mpr
    intro hqdvd
    rcases Finset.mem_union.mp hq with hB | hA
    · by_cases hqp_eq : q = p
      · rw [hqp_eq] at hqdvd
        have hmod0 : (b + h) % p = 0 := Nat.mod_eq_zero_of_dvd hqdvd
        rcases Finset.mem_union.mp hh with hP | hN
        · have := hpos_mod h hP; omega
        · have := hneg_mod h hN; omega
      · have hqNoP : q ∈ SbaseNoP := Finset.mem_erase.mpr ⟨hqp_eq, hB⟩
        have hqM0 : q ∣ M0 := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => j) hqNoP) D
        have hqh : q ∣ h := dvd_trans hqM0 (hM0_dvd_mem h hh)
        have hqb : q ∣ b := (Nat.dvd_add_left hqh).mp hqdvd
        have hmod1 : b % q = 1 % q := hb_base q hB
        have hmod0 : b % q = 0 := Nat.mod_eq_zero_of_dvd hqb
        rw [Nat.mod_eq_of_lt hqp.one_lt] at hmod1
        omega
    · rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
      have hqt : qAux t ∣ b + t := hb_aux t ht
      have htL : t ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
      have hhL : h ≤ L := hle_L_mem h hh
      have hne : h ≠ t := fun heq => (Finset.mem_filter.mp ht).2 (heq ▸ hh)
      have hgtL : L < qAux t := hqAux_gt_L t
      rcases le_total t h with hle | hle
      · have hsub : qAux t ∣ h - t := by
          have := Nat.dvd_sub hqdvd hqt
          rwa [show b + h - (b + t) = h - t by omega] at this
        have := Nat.le_of_dvd (by omega) hsub
        omega
      · have hsub : qAux t ∣ t - h := by
          have := Nat.dvd_sub hqt hqdvd
          rwa [show b + t - (b + h) = t - h by omega] at this
        have := Nat.le_of_dvd (by omega) hsub
        omega
  · intro t htL hnot
    have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
    have hq_mem : qAux t ∈ Sall := Finset.mem_union_right _ (Finset.mem_image_of_mem qAux htT)
    have hq_dvd_W : qAux t ∣ W := Finset.dvd_prod_of_mem (fun q => q) hq_mem
    have hq_lt_W : qAux t < W := by
      have h2_ne : (2 : ℕ) ≠ qAux t := by
        have := hqAux_gt_B t
        dsimp [B] at this
        omega
      have h2_erase : (2 : ℕ) ∈ Sall.erase (qAux t) :=
        Finset.mem_erase.mpr ⟨h2_ne, Finset.mem_union_left _ h2_mem⟩
      have hW_eq : W = qAux t * ∏ r ∈ Sall.erase (qAux t), r :=
        (Finset.mul_prod_erase Sall (fun q => q) hq_mem).symm
      have h2_dvd : 2 ∣ ∏ r ∈ Sall.erase (qAux t), r :=
        Finset.dvd_prod_of_mem (fun q => q) h2_erase
      have hprod_pos : 0 < ∏ r ∈ Sall.erase (qAux t), r :=
        Finset.prod_pos fun r hr => (hSall_prime r (Finset.mem_of_mem_erase hr)).pos
      have h2_le : 2 ≤ ∏ r ∈ Sall.erase (qAux t), r := Nat.le_of_dvd hprod_pos h2_dvd
      have hq_pos : 0 < qAux t := (hqAux_prime t).pos
      rw [hW_eq]
      nlinarith
    exact ⟨qAux t, hqAux_prime t, hq_dvd_W, hq_lt_W, hb_aux t htT⟩

/-- Only the bipartite Maynard-Tao core `H2` remains open. -/
theorem bipartite_suffices : H2 → OMA.R_oeis_a024677_R1_H2_R2.H2 := main bipartite_sieve

end OMA.R_oeis_a024677_R1_H2_R2_H2_R1
