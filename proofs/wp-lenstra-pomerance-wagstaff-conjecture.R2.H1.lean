import OMAReductions.R_wp_lenstra_pomerance_wagstaff_conjecture_R2

-- Credit: @zebramaster
open Asymptotics Filter Topology OMA.S_wp_lenstra_pomerance_wagstaff_conjecture

private def exponents (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => (mersenne p).Prime

-- The ceiling accounts for the strict cutoff, even when x itself is a Mersenne prime.
private lemma count_eq (x : ℝ) (hx : 0 < x) :
    mersennePrimeCount x = (exponents ⌊Real.logb 2 (⌈x⌉₊ : ℝ)⌋₊).card := by
  have hf : ⌊Real.logb 2 (⌈x⌉₊ : ℝ)⌋₊ = Nat.log 2 ⌈x⌉₊ := by
    simpa using Real.natFloor_logb_natCast 2 ⌈x⌉₊
  rw [hf]
  have hlt (p : ℕ) : (mersenne p : ℝ) < x ↔ p ≤ Nat.log 2 ⌈x⌉₊ := by
    rw [← Nat.lt_ceil, Nat.le_log_iff_pow_le (by decide) (Nat.ceil_pos.mpr hx).ne']
    unfold mersenne
    have hp : 0 < (2 : ℕ) ^ p := by positivity
    omega
  let s := exponents (Nat.log 2 ⌈x⌉₊)
  have hset : {m : ℕ | (m : ℝ) < x ∧ m.Prime ∧ ∃ k : ℕ, m = mersenne k} =
      (↑(s.image mersenne) : Set ℕ) := by
    ext m
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, s, exponents,
      Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hltm, hprime, p, rfl⟩
      exact ⟨p, ⟨(hlt p).mp hltm, hprime⟩, rfl⟩
    · rintro ⟨p, ⟨hle, hprime⟩, rfl⟩
      exact ⟨(hlt p).mpr hle, hprime, p, rfl⟩
  unfold mersennePrimeCount
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ strictMono_mersenne.injective]

private lemma logTwo_equiv {f g : ℝ → ℝ} (h : f ~[atTop] g) (hg : Tendsto g atTop atTop) :
    (fun x => Real.logb 2 (f x)) ~[atTop] (fun x => Real.logb 2 (g x)) := by
  have hc : (fun _ : ℝ => Real.log 2) ~[atTop] (fun _ => Real.log 2) := IsEquivalent.refl
  exact (h.log hg).div hc

theorem OMA.solution : OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R2.H1 := by
  intro h
  let C := Real.exp Real.eulerMascheroniConstant
  let L := Real.logb 2
  let y := fun x : ℝ => L (⌈x⌉₊ : ℝ)
  let N := fun x : ℝ => ⌊y x⌋₊
  have hL : Tendsto L atTop atTop := Real.tendsto_logb_atTop (by norm_num)
  have hy : y ~[atTop] L := logTwo_equiv isEquivalent_nat_ceil tendsto_id
  have hyt : Tendsto y atTop atTop := hy.symm.tendsto_atTop hL
  have hn : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp hyt
  have hf : (fun t : ℝ => (⌊t⌋₊ : ℝ)) ~[atTop] (fun t => t) := isEquivalent_nat_floor
  have hNy : (fun x => (N x : ℝ)) ~[atTop] y := hf.comp_tendsto hyt
  have hN : (fun x => (N x : ℝ)) ~[atTop] L := hNy.trans hy
  have hcount : (fun n : ℕ => ((exponents n).card : ℝ)) ~[atTop]
      (fun n => C * L (n : ℝ)) := by
    apply isEquivalent_of_tendsto_one
    change Tendsto (fun n : ℕ => ((exponents n).card : ℝ) / L n) atTop (𝓝 C) at h
    have hh := h.div_const C
    rw [div_self (show C ≠ 0 from (Real.exp_pos _).ne')] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    change ((exponents n).card : ℝ) / L n / C = _ / (C * L n)
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hc : (fun _ : ℝ => C) ~[atTop] (fun _ => C) := IsEquivalent.refl
  have ht := (hcount.comp_tendsto hn).trans (hc.mul (logTwo_equiv hN hL))
  refine ht.congr_left ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change ((exponents (N x)).card : ℝ) = (mersennePrimeCount x : ℝ)
  rw [count_eq x hx]
