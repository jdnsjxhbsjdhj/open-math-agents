import OMAReductions.R_oeis_a219966_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a219966.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a219966.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- Reduction by @YhuiYin, https://github.com/lefttosolve2/open-math-agents/pull/299843
-- H2 := ∀ n : ℕ, 4000000 < n →   3 * ((Finset.Icc 1 n).filter fun j => IsPrimePow j ∧ ¬j.Prime).card ≤ n.sqrt

private def wheelEligible (m : ℕ) : Bool :=
  decide (m % 2 ≠ 0 ∧ m % 3 ≠ 0 ∧ m % 5 ≠ 0 ∧ m % 7 ≠ 0)

private def wheelCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => wheelCount m + if wheelEligible (m + 1) = true then 1 else 0

private theorem wheelEligible_period (m : ℕ) : wheelEligible (m + 210) = wheelEligible m := by
  have h₂ : (m + 210) % 2 = m % 2 := by omega
  have h₃ : (m + 210) % 3 = m % 3 := by omega
  have h₅ : (m + 210) % 5 = m % 5 := by omega
  have h₇ : (m + 210) % 7 = m % 7 := by omega
  simp only [wheelEligible, h₂, h₃, h₅, h₇]

private theorem wheelCount_period (m : ℕ) : wheelCount (m + 210) = wheelCount m + 48 := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [Nat.succ_add, wheelCount, ih, wheelCount]
    have hp : wheelEligible ((m + 210) + 1) = wheelEligible (m + 1) := by
      rw [show m + 210 + 1 = m + 1 + 210 by omega, wheelEligible_period]
    rw [hp]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem wheelCount_small : ∀ i : Fin 210, 4 * wheelCount i ≤ i.val + 3 := by
  decide +kernel

-- 周期210のうち48個が残り、端数部分の上界は1周期分の計算で得られる。
private theorem wheelCount_bound (m : ℕ) : 4 * wheelCount m ≤ m + 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 210
    · exact wheelCount_small ⟨m, hm⟩
    · have hrec := ih (m - 210) (by omega)
      have hp := wheelCount_period (m - 210)
      rw [show m - 210 + 210 = m by omega] at hp
      omega

private theorem wheelCount_card (m : ℕ) :
    ((Finset.range (m + 1)).filter (fun p => wheelEligible p = true)).card = wheelCount m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, wheelCount]
    by_cases h : wheelEligible (m + 1) = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem, ih]
      simp
    · simp [h, ih]

private def primesUpTo (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter Nat.Prime

private theorem primesUpTo_bound (m : ℕ) : 4 * (primesUpTo m).card ≤ m + 19 := by
  have hsub : primesUpTo m ⊆
      ((Finset.range (m + 1)).filter (fun p => wheelEligible p = true)) ∪
        ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp
    obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hsmall : p ≤ 7
    · apply Finset.mem_union_right
      interval_cases p <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime _) hprime)
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      have hnot (d : ℕ) (hd : Nat.Prime d) (hle : d ≤ 7) : p % d ≠ 0 := by
        intro h
        rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h) with he | he
        · exact hd.ne_one he
        · omega
      exact decide_eq_true ⟨hnot 2 (by decide) (by decide), hnot 3 (by decide) (by decide),
        hnot 5 (by decide) (by decide), hnot 7 (by decide) (by decide)⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hs : ({2, 3, 5, 7} : Finset ℕ).card = 4 := by decide
  rw [wheelCount_card, hs] at hc
  have hw := wheelCount_bound m
  omega

private theorem bound_power_root {n y d k b : ℕ} (hx : 2000 ≤ n.sqrt)
    (hy : y ^ (k + 2) ≤ n) (hd : 0 < d) (hsmall : (b - 1) * d ≤ 2000)
    (hpow : d ^ 2 ≤ b ^ k) : y ≤ n.sqrt / d := by
  by_contra h
  have hyx : n.sqrt < y * d := by
    exact lt_of_not_ge (fun hm => h ((Nat.le_div_iff_mul_le hd).mpr hm))
  have hby : b ≤ y := by
    by_contra hb
    have hm := Nat.mul_le_mul_right d (show y ≤ b - 1 by omega)
    omega
  have hd_le : d ^ 2 ≤ y ^ k := hpow.trans (Nat.pow_le_pow_left hby k)
  have hn : n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
  refine (not_lt_of_ge ?_) hn
  calc
    (n.sqrt + 1) ^ 2 ≤ (y * d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ y ^ (k + 2) := by
      rw [mul_pow, pow_add y k 2, Nat.mul_comm (y ^ k)]
      exact Nat.mul_le_mul_left _ hd_le
    _ ≤ n := hy

private theorem prime_pow_minFac {p q : ℕ} (hp : p.Prime) (hq : 0 < q) :
    (p ^ q).minFac = p := by
  have hle : p ≤ p ^ q := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ q by omega)
  have hm := Nat.minFac_prime (show p ^ q ≠ 1 by have := hp.two_le; omega)
  have hd := hm.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ q))
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact (hm.ne_one h).elim
  · exact h

private def smallPowers (bound exponent : ℕ) : Finset ℕ :=
  (primesUpTo bound).image (fun p => p ^ exponent)

private theorem mem_smallPowers {bound exponent p : ℕ} (hp : p.Prime) (hle : p ≤ bound) :
    p ^ exponent ∈ smallPowers bound exponent :=
  Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, rfl⟩

-- 指数を6q+rと分けると、p^qと余りrから元の素数冪を復元できる。
private def highPowers (bound : ℕ) : Finset ℕ :=
  (Finset.Icc 1 bound ×ˢ Finset.range 6).image (fun yr : ℕ × ℕ =>
    yr.1 ^ 6 * yr.1.minFac ^ yr.2)

private theorem mem_highPowers {n p e : ℕ} (hx : 2000 ≤ n.sqrt)
    (hp : p.Prime) (he : 6 ≤ e) (hpow : p ^ e ≤ n) :
    p ^ e ∈ highPowers (n.sqrt / 150) := by
  have hq : 0 < e / 6 := by omega
  have hexp : (e / 6) * 6 + e % 6 = e := by omega
  have hpow6 : (p ^ (e / 6)) ^ 6 ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (by omega)).trans hpow
  have hroot := bound_power_root (d := 150) (k := 4) (b := 14) hx hpow6
    (by decide) (by decide) (by decide)
  refine Finset.mem_image.mpr ⟨(p ^ (e / 6), e % 6), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos hp.pos _), hroot⟩,
      Finset.mem_range.mpr (by omega)⟩
  · change (p ^ (e / 6)) ^ 6 * (p ^ (e / 6)).minFac ^ (e % 6) = p ^ e
    rw [prime_pow_minFac hp hq, ← pow_mul, ← pow_add, hexp]

private theorem highPowers_card (bound : ℕ) : (highPowers bound).card ≤ 6 * bound := by
  calc
    (highPowers bound).card ≤ (Finset.Icc 1 bound ×ˢ Finset.range 6).card :=
      Finset.card_image_le
    _ = 6 * bound := by
      rw [Finset.card_product, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel, Nat.mul_comm]

theorem OMA.solution : OMA.R_oeis_a219966_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn
  let x := n.sqrt
  have hx : 2000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by change 4000000 ≤ n; omega)
  let squares := smallPowers x 2
  let cubes := smallPowers (x / 12) 3
  let fourthPowers := smallPowers (x / 40) 4
  let fifthPowers := smallPowers (x / 90) 5
  let higherPowers := highPowers (x / 150)
  have hsub : ((Finset.Icc 1 n).filter fun j => IsPrimePow j ∧ ¬j.Prime) ⊆
      squares ∪ cubes ∪ fourthPowers ∪ fifthPowers ∪ higherPowers := by
    intro j hj
    obtain ⟨hj, hpp, hnp⟩ := Finset.mem_filter.mp hj
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff j).mp hpp
    have hpow := (Finset.mem_Icc.mp hj).2
    have h₂ : 2 ≤ e := by
      by_contra h
      have : e = 1 := by omega
      exact hnp (by rwa [this, pow_one])
    by_cases he6 : 6 ≤ e
    · exact Finset.mem_union_right _ (mem_highPowers hx hp he6 hpow)
    · apply Finset.mem_union_left
      have helt : e < 6 := lt_of_not_ge he6
      interval_cases e
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (mem_smallPowers hp (Nat.le_sqrt'.mpr hpow))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_smallPowers hp
            (bound_power_root (d := 12) (k := 1) (b := 167) hx hpow
              (by decide) (by decide) (by decide)))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_smallPowers hp
          (bound_power_root (d := 40) (k := 2) (b := 51) hx hpow
            (by decide) (by decide) (by decide))))
      · exact Finset.mem_union_right _ (mem_smallPowers hp
          (bound_power_root (d := 90) (k := 3) (b := 23) hx hpow
            (by decide) (by decide) (by decide)))
  have hcard := Finset.card_le_card hsub
  have hu₂ := Finset.card_union_le squares cubes
  have hu₃ := Finset.card_union_le (squares ∪ cubes) fourthPowers
  have hu₄ := Finset.card_union_le (squares ∪ cubes ∪ fourthPowers) fifthPowers
  have hu₅ := Finset.card_union_le (squares ∪ cubes ∪ fourthPowers ∪ fifthPowers) higherPowers
  have hs : squares.card ≤ (primesUpTo x).card := Finset.card_image_le
  have hc : cubes.card ≤ (primesUpTo (x / 12)).card := Finset.card_image_le
  have hf₄ : fourthPowers.card ≤ (primesUpTo (x / 40)).card := Finset.card_image_le
  have hf₅ : fifthPowers.card ≤ (primesUpTo (x / 90)).card := Finset.card_image_le
  have hh : higherPowers.card ≤ 6 * (x / 150) := highPowers_card _
  have hp₂ := primesUpTo_bound x
  have hp₃ := primesUpTo_bound (x / 12)
  have hp₄ := primesUpTo_bound (x / 40)
  have hp₅ := primesUpTo_bound (x / 90)
  change 2000 ≤ x at hx
  change 3 * _ ≤ x
  omega
