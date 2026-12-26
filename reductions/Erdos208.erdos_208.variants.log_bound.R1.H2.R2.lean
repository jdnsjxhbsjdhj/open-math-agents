import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R1

/-!
Write a covered integer as a p². Primes up to 8L and cofactors up to L/8
together account for at most L/4 positions, as proved below. In the
remaining range both p and a determine the position uniquely.

Partition the window into blocks of length 16. Except for the last hit in
each block, every remaining hit starts a pair at some distance 1 ≤ d ≤ 15.
Thus only a fixed-shift estimate for b q² - a p² = d is needed.
-/

open Filter Finset

namespace OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R2

/-- Uniform bound for the two ends of the factorization range. -/
def H1 : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ (x : ℕ) (S : Finset ℕ), S ⊆ Ioc x (x + 8 * L) →
    (∀ y ∈ S, ∃ p a : ℕ, p.Prime ∧ L < p ∧ y = a * p ^ 2 ∧
      (p ≤ 8 * L ∨ a ≤ L / 8)) → 4 * S.card ≤ L

/-- Count distinct left cofactors in solutions with a prescribed positive shift.
The starting point may grow exponentially in the window parameter. -/
def H2 : Prop :=
  ∃ r : ℝ, 1 < r ∧ ∀ᶠ L : ℕ in atTop, ∀ x : ℕ, (x : ℝ) ≤ r ^ L →
    ∀ d ∈ Icc 1 15, ∀ A : Finset ℕ,
      (∀ a ∈ A, ∃ b p q : ℕ, L / 8 < a ∧ L / 8 < b ∧ a ≠ b ∧
        p.Prime ∧ q.Prime ∧ 8 * L < p ∧ 8 * L < q ∧ p ≠ q ∧
        x < a * p ^ 2 ∧ a * p ^ 2 + d = b * q ^ 2 ∧ b * q ^ 2 ≤ x + 8 * L) →
      64 * A.card ≤ L

section Proof

private lemma same_prime {x L y z p : ℕ} (hL : 8 ≤ L) (hp : L < p)
    (hy : y ∈ Ioc x (x + 8 * L)) (hz : z ∈ Ioc x (x + 8 * L))
    (dy : p ^ 2 ∣ y) (dz : p ^ 2 ∣ z) : y = z := by
  simp only [mem_Ioc] at hy hz
  have h : 8 * L < p ^ 2 := by nlinarith
  rcases lt_trichotomy y z with hlt | he | hgt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub dz dy)
    omega
  · exact he
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (Nat.dvd_sub dy dz)
    omega

private lemma cofactor_gap {a p q : ℕ} (ha : 0 < a) (hpq : p < q) :
    a * p ^ 2 + p < a * q ^ 2 := by
  have h : p ^ 2 + (p + 1) ≤ q ^ 2 := by nlinarith
  have := Nat.mul_le_mul_left a h
  rw [Nat.mul_add] at this
  have := Nat.le_mul_of_pos_left (p + 1) ha
  omega

private lemma same_cofactor {x L y z a p q : ℕ}
    (hy : y ∈ Ioc x (x + 8 * L)) (hz : z ∈ Ioc x (x + 8 * L))
    (hp : 8 * L < p) (hq : 8 * L < q)
    (ey : y = a * p ^ 2) (ez : z = a * q ^ 2) : y = z := by
  simp only [mem_Ioc] at hy hz
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at ey; omega)
  rcases lt_trichotomy p q with h | h | h
  · have := cofactor_gap ha h
    omega
  · rw [ey, ez, h]
  · have := cofactor_gap ha h
    omega

private lemma few_primes : ∀ᶠ n : ℕ in atTop, 64 * (Nat.primesLE n).card ≤ n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le
      (show (0 : ℝ) < 1 by norm_num)),
      (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (64 * (Real.log 4 + 1))]
    with n hn hl
  change 64 * (Real.log 4 + 1) ≤ Real.log (n : ℝ) at hl
  simp only [Nat.floor_natCast] at hn
  rw [Nat.primesLE_card_eq_primeCounting]
  have hp : 0 < Real.log (n : ℝ) := by linarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
  suffices (64 : ℝ) * (Nat.primeCounting n : ℝ) ≤ n by exact_mod_cast this
  refine (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 64)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]

theorem boundary_bound : H1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp few_primes
  filter_upwards [eventually_ge_atTop (N + 8)] with L hL
  intro x S hS hw
  choose! p a h using hw
  let T := S.filter (fun y => p y ≤ 8 * L)
  have ht : T.card ≤ (Nat.primesLE (8 * L)).card := by
    apply card_le_card_of_injOn p
    · intro y hy
      obtain ⟨hy', hp⟩ := mem_filter.mp hy
      exact Nat.mem_primesLE.mpr ⟨hp, (h y hy').1⟩
    · intro y hy z hz e
      have hy' := (mem_filter.mp hy).1
      have hz' := (mem_filter.mp hz).1
      apply same_prime (by omega) (h y hy').2.1 (hS hy') (hS hz')
      · exact ⟨a y, (h y hy').2.2.1.trans (Nat.mul_comm _ _)⟩
      · rw [e]
        exact ⟨a z, (h z hz').2.2.1.trans (Nat.mul_comm _ _)⟩
  have rest : ∀ y ∈ S \ T, y ∈ S ∧ 8 * L < p y := by
    intro y hy
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hy
    exact ⟨hs, lt_of_not_ge fun he => hn (mem_filter.mpr ⟨hs, he⟩)⟩
  have hr : (S \ T).card ≤ (Ioc 0 (L / 8)).card := by
    apply card_le_card_of_injOn a
    · intro y hy
      obtain ⟨hs, hp⟩ := rest y hy
      refine mem_Ioc.mpr ⟨?_, (h y hs).2.2.2.resolve_left (not_le.mpr hp)⟩
      have he := (h y hs).2.2.1
      have := (mem_Ioc.mp (hS hs)).1
      exact Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul] at he; omega)
    · intro y hy z hz e
      obtain ⟨sy, py⟩ := rest y hy
      obtain ⟨sz, pz⟩ := rest z hz
      exact same_cofactor (hS sy) (hS sz) py pz (h y sy).2.2.1 (by rw [e]; exact (h z sz).2.2.1)
  simp only [Nat.card_Ioc, Nat.sub_zero] at hr
  have := hN (8 * L) (by omega)
  have hc : S.card ≤ (S \ T).card + T.card := card_le_card_sdiff_add_card
  omega

/-- Leave at most one unpaired point per block of sixteen integers. -/
private lemma packing {x L : ℕ} (S : Finset ℕ) (hs : S ⊆ Ioc x (x + 8 * L))
    (hp : ∀ d ∈ Icc 1 15, 64 * (S.filter (fun y => y + d ∈ S)).card ≤ L) :
    S.card ≤ (L + 1) / 2 + 15 * (L / 64) := by
  let D := fun d : ℕ => S.filter (fun y => y + d ∈ S)
  let U := (Icc 1 15).biUnion D
  have hu : U.card ≤ 15 * (L / 64) := by
    calc
      U.card ≤ ∑ d ∈ Icc 1 15, (D d).card := card_biUnion_le
      _ ≤ ∑ _d ∈ Icc 1 15, L / 64 := by
        apply sum_le_sum
        intro d hd
        have : 64 * (D d).card ≤ L := hp d hd
        omega
      _ = 15 * (L / 64) := by simp [Nat.card_Icc]
  have sep : ∀ y ∈ S \ U, ∀ z ∈ S \ U, y < z → y + 16 ≤ z := by
    intro y hy z hz hlt
    by_contra h
    apply (mem_sdiff.mp hy).2
    refine mem_biUnion.mpr ⟨z - y, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact mem_filter.mpr ⟨(mem_sdiff.mp hy).1,
      by rw [Nat.add_sub_of_le hlt.le]; exact (mem_sdiff.mp hz).1⟩
  have hr : (S \ U).card ≤ (range ((L + 1) / 2)).card := by
    apply card_le_card_of_injOn (fun y => (y - (x + 1)) / 16)
    · intro y hy
      have := mem_Ioc.mp (hs (mem_sdiff.mp hy).1)
      exact mem_range.mpr (by dsimp only; omega)
    · intro y hy z hz he
      dsimp only at he
      have := mem_Ioc.mp (hs (mem_sdiff.mp hy).1)
      have := mem_Ioc.mp (hs (mem_sdiff.mp hz).1)
      rcases lt_trichotomy y z with h | h | h
      · have := sep y hy z hz h
        omega
      · exact h
      · have := sep z hz y hy h
        omega
  rw [card_range] at hr
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hr hu)

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_variants_log_bound_R1.H2 := by
  intro h₁ ⟨r, hr, h₂⟩
  have hlog := Real.log_pos hr
  let c := (Real.log r)⁻¹
  have hc : 0 < c := inv_pos.mpr hlog
  refine ⟨c, hc, ?_⟩
  have ht : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun x : ℕ => ⌈c * Real.log (x : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (ht.const_mul_atTop hc)
  filter_upwards [hscale.eventually h₁, hscale.eventually h₂,
    hscale.eventually_ge_atTop 64, eventually_gt_atTop 0] with x hsmall hpairs hL hx
  let L := ⌈c * Real.log (x : ℝ)⌉₊
  change 64 ≤ L at hL
  have hheight : (x : ℝ) ≤ r ^ L := by
    have hr0 : 0 < r := by linarith
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, ← div_le_iff₀ hlog, div_eq_inv_mul]
    exact Nat.le_ceil _
  let B := (Ioc x (x + 8 * L)).filter (fun y =>
    ∃ p ∈ Ioc L (Nat.sqrt (x + 8 * L)), p.Prime ∧ p * p ∣ y)
  change B.card < L
  have hB : B ⊆ Ioc x (x + 8 * L) := filter_subset _ _
  have hw : ∀ y ∈ B, ∃ p a : ℕ, p.Prime ∧ L < p ∧ y = a * p ^ 2 := by
    intro y hy
    obtain ⟨_, p, hp, hpr, a, ha⟩ := mem_filter.mp hy
    exact ⟨p, a, hpr, (mem_Ioc.mp hp).1, by rw [ha, pow_two, Nat.mul_comm a]⟩
  choose! p a h using hw
  let S := B.filter (fun y => 8 * L < p y ∧ L / 8 < a y)
  have hs : S ⊆ Ioc x (x + 8 * L) := (filter_subset _ _).trans hB
  have he : 4 * (B \ S).card ≤ L := by
    apply hsmall x (B \ S) (sdiff_subset.trans hB)
    intro y hy
    obtain ⟨hb, hn⟩ := mem_sdiff.mp hy
    obtain ⟨hpr, hp, ha⟩ := h y hb
    refine ⟨p y, a y, hpr, hp, ha, ?_⟩
    by_contra! hbad
    exact hn (mem_filter.mpr ⟨hb, hbad⟩)
  have fact : ∀ y ∈ S, (p y).Prime ∧ y = a y * p y ^ 2 ∧ 8 * L < p y ∧ L / 8 < a y := by
    intro y hy
    obtain ⟨hb, hrange⟩ := mem_filter.mp hy
    exact ⟨(h y hb).1, (h y hb).2.2, hrange⟩
  have ainj : Set.InjOn a (S : Set ℕ) := by
    intro y hy z hz e
    obtain ⟨_, ey, py, _⟩ := fact y hy
    obtain ⟨_, ez, pz, _⟩ := fact z hz
    exact same_cofactor (hs hy) (hs hz) py pz ey (by rw [e]; exact ez)
  have pinj : Set.InjOn p (S : Set ℕ) := by
    intro y hy z hz e
    obtain ⟨_, ey, py, _⟩ := fact y hy
    obtain ⟨_, ez, _, _⟩ := fact z hz
    apply same_prime (by omega) (show L < p y by omega) (hs hy) (hs hz)
    · exact ⟨a y, ey.trans (Nat.mul_comm _ _)⟩
    · rw [e]
      exact ⟨a z, ez.trans (Nat.mul_comm _ _)⟩
  have bound : S.card ≤ (L + 1) / 2 + 15 * (L / 64) := by
    apply packing S hs
    intro d hd
    let D := S.filter (fun y => y + d ∈ S)
    have hi : Set.InjOn a (D : Set ℕ) := ainj.mono (show D ⊆ S from filter_subset _ _)
    change 64 * D.card ≤ L
    rw [← card_image_of_injOn hi]
    apply hpairs x hheight d hd
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨sy, sz⟩ := mem_filter.mp hy
    obtain ⟨pr, ey, py, ay⟩ := fact y sy
    obtain ⟨qr, ez, pz, az⟩ := fact (y + d) sz
    have hne : y ≠ y + d := by have := (mem_Icc.mp hd).1; omega
    refine ⟨a (y + d), p y, p (y + d), ay, az, fun e => hne (ainj sy sz e),
      pr, qr, py, pz, fun e => hne (pinj sy sz e), ?_, ?_, ?_⟩
    · rw [← ey]; exact (mem_Ioc.mp (hs sy)).1
    · rw [← ey, ← ez]
    · rw [← ez]; exact (mem_Ioc.mp (hs sz)).2
  have : B.card ≤ (B \ S).card + S.card := card_le_card_sdiff_add_card
  omega

end Proof

end OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R2
