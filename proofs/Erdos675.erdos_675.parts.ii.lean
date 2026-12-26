import FormalConjectures.ErdosProblems.«675»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.ZMod.Basic

open Finset Filter Real Asymptotics
open scoped Topology Chebyshev Nat.Prime

namespace OMA.E675P2

private theorem prime_count_bounds :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) / (2 * log x) ≤ (π x : ℝ) ∧ (π x : ℝ) ≤ 5 * (x : ℝ) / log x := by
  have h₂ := log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹) (by norm_num)
  rw [log_inv] at h₂; norm_num at h₂
  let δ := log 2 - 1 / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hl : ∀ᶠ x : ℕ in atTop, log ((x : ℝ) + 1) ≤ δ * (x : ℝ) := by
    have hlim : Tendsto (fun x : ℕ => (x : ℝ) + 1) atTop atTop :=
      tendsto_atTop.2 fun M => (tendsto_atTop.1 tendsto_natCast_atTop_atTop M).mono fun _ h => by linarith
    filter_upwards [hlim.eventually (isLittleO_log_id_atTop.bound (c := δ / 3) (by positivity)), eventually_ge_atTop (1 : ℕ)] with x hx hx1
    have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith : (1 : ℝ) ≤ x + 1)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ x + 1)] at hx
    nlinarith [mul_le_mul_of_nonneg_left (show (x : ℝ) + 1 ≤ 3 * x by linarith) (by positivity : 0 ≤ δ / 3)]
  have hroot : ∀ᶠ x : ℕ in atTop, log (x : ℝ) ≤ √(x : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound (c := 1) (by norm_num)),
      eventually_ge_atTop (1 : ℕ)] with x hx hx1
    have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx1
    simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg h1), abs_of_nonneg (by positivity : 0 ≤ (x : ℝ) ^ (1 / 2 : ℝ)), one_mul] at hx
    rwa [sqrt_eq_rpow]
  filter_upwards [hl, hroot, eventually_ge_atTop (2 : ℕ)] with x hx hroot hx₂
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlog : 0 < log (x : ℝ) := log_pos hx1
  refine ⟨le_trans ?_ (Chebyshev.pi_ge x), ?_⟩
  · rw [show (x : ℝ) / (2 * log x) = ((x : ℝ) / 2) / log x by field_simp]
    exact div_le_div_of_nonneg_right (by dsimp [δ] at hx; linarith) hlog.le
  · have hh := Chebyshev.pi_le_log4_mul_div hx1
    rw [Nat.floor_natCast, log_sqrt (by linarith : (0 : ℝ) ≤ x)] at hh
    refine hh.trans ((le_div_iff₀ hlog).2 ?_)
    have log4 : log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num only [Nat.cast_ofNat]
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hz : √(x : ℝ) * log (x : ℝ) ≤ x := by nlinarith [mul_le_mul_of_nonneg_left hroot (sqrt_nonneg (x : ℝ)), sq_sqrt (Nat.cast_nonneg (α := ℝ) x)]
    rw [add_mul, show (log (4 : ℝ) * (x : ℝ) / (log (x : ℝ) / 2)) * log (x : ℝ) = 2 * log 4 * x by field_simp]
    nlinarith [mul_le_mul_of_nonneg_right log4 (Nat.cast_nonneg (α := ℝ) x)]

private def primorial (Y : ℕ) := ∏ p ∈ Nat.primesLE Y, p
private theorem primorial_pos (Y : ℕ) : 0 < primorial Y := prod_pos fun _ hp => (Nat.prime_of_mem_primesLE hp).pos
private theorem prime_dvd_primorial {p Y : ℕ} (hp : p.Prime) : p ∣ primorial Y ↔ p ≤ Y :=
  ⟨fun hd => let ⟨_, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (S := Nat.primesLE Y) id).1 hd
    (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primesLE hq)).1 hpq ▸ Nat.le_of_mem_primesLE hq,
   fun h => dvd_prod_of_mem id (Nat.mem_primesLE.2 ⟨h, hp⟩)⟩

private def fresh (s Y t : ℕ) : Finset ℕ := ((Icc 1 s).biUnion fun a => (a + t).primeFactors).filter (Y < ·)
private theorem mem_fresh {s Y t p : ℕ} : p ∈ fresh s Y t ↔ Y < p ∧ p.Prime ∧ ∃ a ∈ Icc 1 s, p ∣ a + t := by
  simp only [fresh, mem_filter, mem_biUnion, Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨a, ha, hp, hd, _⟩, hY⟩ => ⟨hY, hp, a, ha, hd⟩, fun ⟨hY, hp, a, ha, hd⟩ => ⟨⟨a, ha, hp, hd, by have := (mem_Icc.1 ha).1; omega⟩, hY⟩⟩

private structure Block (s : ℕ) where
  base : ℕ
  far : ℕ
  cap : ℕ
  period : ℕ
  forced : Finset ℕ
  pattern_le : s ≤ base
  base_le_cap : base ≤ cap
  period_pos : 0 < period
  small_factor : ∀ p : ℕ, p.Prime → p ≤ base → p ∣ period
  fresh_factor : ∀ a ∈ Icc 1 s, ∀ p : ℕ, p.Prime → base < p → p ∣ a + period → p ∈ forced
  forced_spec : ∀ p ∈ forced, p.Prime ∧ far < p ∧ base < p ∧ p ≤ cap
  budget : 8 * forced.card ≤ π far

private theorem block_exists {s : ℕ} (hs : 1 ≤ s) (old : ℕ) : ∃ b : Block s, old < b.base ∧ 8 * old ≤ π b.base := by
  classical
  let k := 100 * s; have hk : 1 ≤ k := by dsimp [k]; omega
  have hmul : Tendsto (fun Y : ℕ => k * Y) atTop atTop := tendsto_atTop_atTop.2 fun n => ⟨n, fun _ hY => hY.trans (le_mul_of_one_le_left (Nat.zero_le _) hk)⟩
  have hsmall : ∀ᶠ Y : ℕ in atTop, log ((s + k : ℕ) : ℝ) + log (Y : ℝ) ≤ (Y : ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (isLittleO_log_id_atTop.bound (c := 1 / 2) (by norm_num)),
      tendsto_atTop.1 tendsto_natCast_atTop_atTop (2 * log ((s + k : ℕ) : ℝ)), eventually_ge_atTop (1 : ℕ)] with Y hB hC hY
    have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    simp only [id, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hY'), abs_of_nonneg (by positivity : (0 : ℝ) ≤ Y)] at hB; linarith
  obtain ⟨Y, hYp, hYπ, hYL, hYs, hYb⟩ := ((hmul.eventually prime_count_bounds).and
    ((tendsto_atTop.1 Nat.tendsto_primeCounting (8 * old)).and
    ((tendsto_atTop.1 (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (5 * (s : ℝ) * (k + 1) + 1)).and
    (hsmall.and (eventually_ge_atTop (max s (max (old + 1) 2))))))).exists
  let Z := k * Y; have hY : 2 ≤ Y := by omega
  have hY' : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  have hYZ : Y ≤ Z := le_mul_of_one_le_left (Nat.zero_le _) hk
  have hZ : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
  have hLgZ : 0 < log (Z : ℝ) := log_pos (hY'.trans_le (by exact_mod_cast hYZ))
  have hLgYL : log (Y : ℝ) ≤ log (Z : ℝ) := log_le_log (by positivity) (by exact_mod_cast hYZ)
  have hS : s * (k + 1) * π Z < Z := by
    have hh := (le_div_iff₀ hLgZ).1 (show (π Z : ℝ) ≤ 5 * Z / log Z from hYp.2)
    have hcoeff : 5 * (s : ℝ) * ((k : ℝ) + 1) < log (Z : ℝ) := by dsimp at hYL; linarith
    have ht : (s : ℝ) * ((k : ℝ) + 1) * (π Z : ℝ) < (Z : ℝ) := lt_of_mul_lt_mul_right (by nlinarith [mul_lt_mul_of_pos_right hcoeff hZ, mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ s * (k + 1))]) hLgZ.le
    exact_mod_cast ht
  have hav : ∃ m ∈ Icc 1 Z, ∀ a ∈ Icc 1 s, ∀ p ∈ Nat.primesLE Z, Y < p → ¬p ∣ a + primorial Y * m := by
    let P := (Nat.primesLE Z).filter (Y < ·); let A := Icc 1 s; let U := Icc 1 Z
    let bad (z : ℕ × ℕ) := U.filter fun m => z.2 ∣ z.1 + primorial Y * m
    have hbad : ∀ z ∈ A ×ˢ P, (bad z).card ≤ k + 1 := fun z hz => by
      obtain ⟨hpL, hpY⟩ := mem_filter.1 (mem_product.1 hz).2; have hp := Nat.prime_of_mem_primesLE hpL
      let _ : Fact z.2.Prime := ⟨hp⟩
      have hM : (primorial Y : ZMod z.2) ≠ 0 := fun h => hpY.not_ge ((prime_dvd_primorial hp).1 ((ZMod.natCast_eq_zero_iff _ _).1 h))
      simpa using card_le_card_of_injOn (· / z.2) (s := bad z) (t := range (k + 1))
        (fun m hm => mem_range.2 ((Nat.div_lt_iff_lt_mul hp.pos).2 ((mem_Icc.1 (mem_filter.1 hm).1).2.trans_lt
          ((Nat.mul_le_mul_left k hpY.le).trans_lt (by rw [Nat.add_mul, one_mul]; exact Nat.lt_add_of_pos_right hp.pos)))))
        fun m hm n hn he => by
          have hm' := (ZMod.natCast_eq_zero_iff _ z.2).2 (mem_filter.1 hm).2
          have hn' := (ZMod.natCast_eq_zero_iff _ z.2).2 (mem_filter.1 hn).2
          push_cast at hm' hn'
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (mul_left_cancel₀ hM (add_left_cancel (hm'.trans hn'.symm)))
          dsimp only at he; rw [← Nat.mod_add_div m z.2, ← Nat.mod_add_div n z.2, hmod, he]
    have hcount : (A ×ˢ P).card ≤ s * π Z := by
      rw [card_product, show A.card = s by simp [A, Nat.card_Icc]]
      exact Nat.mul_le_mul_left s ((card_filter_le _ _).trans_eq (Nat.primesLE_card_eq_primeCounting Z))
    have hcard : ((A ×ˢ P).biUnion bad).card < U.card := by
      have hsum : (∑ z ∈ A ×ˢ P, (bad z).card) ≤ (A ×ˢ P).card * (k + 1) := (sum_le_sum hbad).trans_eq (by simp)
      have he : ((A ×ˢ P).biUnion bad).card ≤ s * (k + 1) * π Z :=
        (card_biUnion_le.trans (hsum.trans (Nat.mul_le_mul_right _ hcount))).trans (by rw [mul_right_comm])
      simpa [U, Nat.card_Icc] using he.trans_lt hS
    obtain ⟨m, hm, hS'⟩ := exists_mem_notMem_of_card_lt_card hcard
    exact ⟨m, hm, fun a ha p hp hpY hd => hS' (mem_biUnion.2 ⟨(a, p), mem_product.2 ⟨ha, mem_filter.2 ⟨hp, hpY⟩⟩, mem_filter.2 ⟨hm, hd⟩⟩)⟩
  obtain ⟨m, hm, hmavo⟩ := hav
  let t := primorial Y * m; let cap := s + primorial Y * Z; let F := fresh s Y t
  have ht : 0 < t := Nat.mul_pos (primorial_pos _) (mem_Icc.1 hm).1
  have htZ : t ≤ primorial Y * Z := Nat.mul_le_mul_left _ (mem_Icc.1 hm).2
  have hF (p : ℕ) (hp : p ∈ F) : p.Prime ∧ Z < p ∧ Y < p ∧ p ≤ cap := by
    obtain ⟨hY', hp, a, ha, hd⟩ := mem_fresh.1 hp
    refine ⟨hp, by by_contra! hle; exact hmavo a ha p (Nat.mem_primesLE.2 ⟨hle, hp⟩) hY' hd, hY',
      (Nat.le_of_dvd (by omega) hd).trans (Nat.add_le_add (mem_Icc.1 ha).2 htZ)⟩
  have hlogP : log (primorial Y : ℝ) ≤ 2 * (Y : ℝ) := by
    rw [show log (primorial Y : ℝ) = θ (Y : ℝ) by rw [Chebyshev.theta_eq_sum_primesLE_log, primorial, Nat.cast_prod, log_prod fun _ hp => by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero]]
    refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num only [Nat.cast_ofNat]; linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : log ((s + t : ℕ) : ℝ) ≤ 3 * (Y : ℝ) := by
    have h₁ : s + t ≤ primorial Y * (s + Z) := by have := le_mul_of_one_le_left (Nat.zero_le s) (primorial_pos Y); nlinarith
    have h₂ : s + Z ≤ (s + k) * Y := by have := le_mul_of_one_le_right (Nat.zero_le s) (by omega : 1 ≤ Y); dsimp [Z]; nlinarith
    have h₃ : log ((s + Z : ℕ) : ℝ) ≤ (Y : ℝ) := by
      have hh := log_le_log (by positivity) (by exact_mod_cast h₂ : ((s + Z : ℕ) : ℝ) ≤ (((s + k) * Y : ℕ) : ℝ))
      rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hh; exact hh.trans hYs
    have hh := log_le_log (by positivity) (by exact_mod_cast h₁ : ((s + t : ℕ) : ℝ) ≤ ((primorial Y * (s + Z) : ℕ) : ℝ))
    rw [Nat.cast_mul, log_mul (by exact_mod_cast (primorial_pos Y).ne') (by positivity)] at hh; linarith
  have hFB : (F.card : ℝ) * log (Z : ℝ) ≤ (s : ℝ) * log ((s + t : ℕ) : ℝ) := by
    let N := ∏ a ∈ Icc 1 s, (a + t)
    have hpos : 0 < N := prod_pos fun a ha => by have := (mem_Icc.1 ha).1; omega
    have hdiv : ∏ p ∈ F, p ∣ N := (prod_dvd_prod_of_subset _ _ id fun p hp => by
      obtain ⟨_, hp', a, ha, hd⟩ := mem_fresh.1 hp; exact Nat.mem_primeFactors.2 ⟨hp', hd.trans (dvd_prod_of_mem _ ha), hpos.ne'⟩).trans (Nat.prod_primeFactors_dvd N)
    have hprod : 0 < ∏ p ∈ F, p := prod_pos fun p hp => (mem_fresh.1 hp).2.1.pos
    have hlg : ∑ p ∈ F, log (p : ℝ) ≤ ∑ a ∈ Icc 1 s, log ((a + t : ℕ) : ℝ) := by
      have h := log_le_log (by positivity : (0 : ℝ) < ↑(∏ p ∈ F, p)) (by exact_mod_cast Nat.le_of_dvd hpos hdiv : (↑(∏ p ∈ F, p) : ℝ) ≤ N)
      rw [Nat.cast_prod, log_prod fun p hp => by exact_mod_cast (mem_fresh.1 hp).2.1.ne_zero,
        show (N : ℝ) = ∏ a ∈ Icc 1 s, ((a + t : ℕ) : ℝ) by simp [N], log_prod fun a ha => by exact_mod_cast (show a + t ≠ 0 by have := (mem_Icc.1 ha).1; omega)] at h; exact h
    have hlo : (∑ _ ∈ F, log (Z : ℝ)) ≤ ∑ p ∈ F, log (p : ℝ) := sum_le_sum fun p hp => log_le_log (by positivity) (by exact_mod_cast (hF p hp).2.1.le)
    have hhi : (∑ a ∈ Icc 1 s, log ((a + t : ℕ) : ℝ)) ≤ ∑ _ ∈ Icc 1 s, log ((s + t : ℕ) : ℝ) :=
      sum_le_sum fun a ha => log_le_log (by have := (mem_Icc.1 ha).1; positivity) (by exact_mod_cast Nat.add_le_add_right (mem_Icc.1 ha).2 t)
    simpa [Nat.card_Icc, nsmul_eq_mul] using hlo.trans (hlg.trans hhi)
  have hB : 8 * F.card ≤ π Z := by
    have h₁ : (F.card : ℝ) * log (Z : ℝ) ≤ 3 * (s : ℝ) * (Y : ℝ) := by linarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ s)]
    have h₂ := (div_le_iff₀ (by positivity : 0 < 2 * log (Z : ℝ))).1 (show (Z : ℝ) / (2 * log Z) ≤ π Z from hYp.1)
    have hZeq : (Z : ℝ) = 100 * (s : ℝ) * (Y : ℝ) := by simp [Z, k, Nat.cast_mul, mul_assoc]
    exact_mod_cast le_of_mul_le_mul_right (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) Y)] : 8 * (F.card : ℝ) * log Z ≤ π Z * log Z) hLgZ
  exact ⟨⟨Y, Z, cap, t, F, (le_max_left _ _).trans hYb,
    hYZ.trans ((le_mul_of_one_le_left (Nat.zero_le _) (primorial_pos Y)).trans (Nat.le_add_left _ _)), ht,
    fun p hp hpY => dvd_mul_of_dvd_left ((prime_dvd_primorial hp).2 hpY) m,
    fun a ha p hp hpY hd => mem_fresh.2 ⟨hpY, hp, a, ha, hd⟩, hF, hB⟩,
    by dsimp only; have := (le_max_left (old + 1) 2).trans ((le_max_right s _).trans hYb); omega, hYπ⟩

private noncomputable def chooseB (n old : ℕ) : Block (n + 1) := Classical.choose (block_exists (by omega : 1 ≤ n + 1) old)
private noncomputable def blocks : (n : ℕ) → Block (n + 1)
  | 0 => chooseB 0 0
  | n + 1 => chooseB (n + 1) (blocks n).cap

private theorem next_base (n : ℕ) : (blocks n).cap < (blocks (n + 1)).base ∧ 8 * (blocks n).cap ≤ π (blocks (n + 1)).base :=
  Classical.choose_spec (block_exists (by omega : 1 ≤ n + 2) (blocks n).cap)
private theorem mono_base : StrictMono (fun n => (blocks n).base) := strictMono_nat_of_lt_succ fun n => (blocks n).base_le_cap.trans_lt (next_base n).1
private theorem mono_cap : StrictMono (fun n => (blocks n).cap) := strictMono_nat_of_lt_succ fun n => (next_base n).1.trans_le (blocks (n + 1)).base_le_cap
private def forcedPrimes : Set ℕ := {p | ∃ i, p ∈ (blocks i).forced}
private def leftPrimes : Set ℕ := forcedPrimes ∪ {p | p.Prime ∧ π' p % 2 = 0}

private theorem parity_bound (x e : ℕ) (he : e ≤ 1) : (π x) / 2 ≤ ((Nat.primesLE x).filter fun p => π' p % 2 = e).card := by
  classical
  let f (j : ℕ) := Nat.nth Nat.Prime (2 * j + e)
  have hf := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  simpa using card_le_card_of_injOn f (s := range ((π x) / 2)) (t := (Nat.primesLE x).filter fun p => π' p % 2 = e)
    (fun j hj => by
      have hel : 2 * j + e < π x := by have := mem_range.1 hj; omega
      exact mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) hel), Nat.prime_nth_prime _⟩,
        by simp only [f, Nat.primeCounting'_nth_eq]; omega⟩)
    (fun _ _ _ _ hh => by have := hf hh; omega)

private theorem both_counts : ∀ᶠ x : ℕ in atTop,
    π x ≤ 8 * ((leftPrimes ∩ Set.Iic x).ncard) ∧ π x ≤ 8 * ((({p : ℕ | p.Prime} \ leftPrimes) ∩ Set.Iic x).ncard) := by
  classical
  have hsp : ∀ᶠ x : ℕ in atTop, 4 * ((Nat.primesLE x).filter fun p => p ∈ forcedPrimes).card ≤ π x := by
    filter_upwards [eventually_ge_atTop (blocks 0).base] with x hx
    have he : ∃ i : ℕ, x < (blocks (i + 1)).base := ⟨x, (by omega : x < x + 1 + 1).trans_le (blocks (x + 1)).pattern_le⟩
    obtain ⟨n, hn, hn'⟩ : ∃ n, (blocks n).base ≤ x ∧ x < (blocks (n + 1)).base :=
      ⟨Nat.find he, by cases h : Nat.find he with | zero => exact hx | succ j => exact le_of_not_gt (Nat.find_min he (by omega)), Nat.find_spec he⟩
    let old := match n with | 0 => 0 | j + 1 => (blocks j).cap
    let S := (Nat.primesLE x).filter (· ∈ forcedPrimes); let T := Icc 1 old; let U := (blocks n).forced.filter (· ≤ x)
    have hOld : 8 * old ≤ π x := by cases n with | zero => simp [old] | succ j => exact (next_base j).2.trans (Nat.monotone_primeCounting hn)
    have hS : S ⊆ T ∪ U := fun p hp => by
      obtain ⟨hpxp, i, hi⟩ := mem_filter.1 hp; have hpx := Nat.le_of_mem_primesLE hpxp; have hPi := (blocks i).forced_spec p hi
      have hi' : i ≤ n := by by_contra! hgt; have := mono_base.monotone (by omega : n + 1 ≤ i); omega
      obtain rfl | hlt := hi'.eq_or_lt
      · exact mem_union_right _ (mem_filter.2 ⟨hi, hpx⟩)
      · cases n with | zero => omega | succ j => exact mem_union_left _ (mem_Icc.2 ⟨hPi.1.one_le, hPi.2.2.2.trans (mono_cap.monotone (by omega : i ≤ j))⟩)
    have hU : 8 * U.card ≤ π x := by
      by_cases hfar : (blocks n).far < x
      · exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans ((blocks n).budget.trans (Nat.monotone_primeCounting hfar.le))
      · dsimp [U]; rw [eq_empty_iff_forall_notMem.2 fun p hp => hfar (((blocks n).forced_spec p (mem_filter.1 hp).1).2.1.trans_le (mem_filter.1 hp).2)]; simp
    have hC := (card_le_card hS).trans (card_union_le T U); rw [show T.card = old by simp [T, Nat.card_Icc]] at hC; change 4 * S.card ≤ π x; omega
  filter_upwards [hsp, tendsto_atTop.1 Nat.tendsto_primeCounting 8] with x hf hx
  let B := Nat.primesLE x; let F := B.filter (· ∈ forcedPrimes); let L := B.filter (· ∈ leftPrimes); let R := B.filter (· ∉ leftPrimes)
  have hL : (π x) / 2 ≤ L.card := (parity_bound x 0 (by decide)).trans (card_le_card fun p hp =>
    let ⟨hp', hE⟩ := mem_filter.1 hp; mem_filter.2 ⟨hp', Or.inr ⟨Nat.prime_of_mem_primesLE hp', hE⟩⟩)
  have hR : (π x) / 2 ≤ R.card + F.card := (parity_bound x 1 (by decide)).trans ((card_le_card (show B.filter (fun p => π' p % 2 = 1) ⊆ R ∪ F from fun p hp => by
    obtain ⟨hp', hO⟩ := mem_filter.1 hp
    by_cases hFp : p ∈ forcedPrimes; exact mem_union_right _ (mem_filter.2 ⟨hp', hFp⟩)
    exact mem_union_left _ (mem_filter.2 ⟨hp', fun hh => hh.elim hFp fun ⟨_, he⟩ => by omega⟩))).trans (card_union_le R F))
  have hLC : (L : Set ℕ) = leftPrimes ∩ Set.Iic x := by
    ext p; exact ⟨fun hp => let ⟨hp', hl⟩ := mem_filter.1 hp; ⟨hl, Nat.le_of_mem_primesLE hp'⟩,
      fun ⟨hl, hx'⟩ => mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hx', hl.elim (fun ⟨i, hi⟩ => ((blocks i).forced_spec p hi).1) And.left⟩, hl⟩⟩
  have hRC : (R : Set ℕ) = ({p : ℕ | p.Prime} \ leftPrimes) ∩ Set.Iic x := by ext p; simp [R, B, Nat.mem_primesLE, and_left_comm, and_comm]
  rw [← hLC, ← hRC, Set.ncard_coe_finset, Set.ncard_coe_finset]; change 4 * F.card ≤ π x at hf; omega

private theorem lower_cnt {S : Set ℕ} (hs : ∀ᶠ x : ℕ in atTop, π x ≤ 8 * (S ∩ Set.Iic x).ncard) :
    (fun x : ℕ => (x : ℝ) / log x) =O[atTop] fun x : ℕ => ((S ∩ Set.Iic x).ncard : ℝ) := by
  refine isBigO_iff.2 ⟨16, ?_⟩
  filter_upwards [hs, prime_count_bounds, eventually_ge_atTop (2 : ℕ)] with x hx hp h2
  have hlog : 0 < log (x : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < x))
  have hc : (π x : ℝ) ≤ 8 * ((S ∩ Set.Iic x).ncard : ℝ) := by exact_mod_cast hx
  change |(x : ℝ) / log x| ≤ 16 * |((S ∩ Set.Iic x).ncard : ℝ)|
  rw [abs_of_nonneg (div_nonneg (by positivity) hlog.le), abs_of_nonneg (by positivity)]
  linarith [hp.1, show (x : ℝ) / log x = 2 * ((x : ℝ) / (2 * log x)) by field_simp]

end OMA.E675P2

open Finset OMA.E675P2 in
theorem OMA.solution : type_of% @Erdos675.erdos_675.parts.ii :=
  ⟨leftPrimes, fun _ hp => hp.elim (fun ⟨_, hi⟩ => ((blocks _).forced_spec _ hi).1) And.left,
    lower_cnt (both_counts.mono fun _ h => h.1), lower_cnt (both_counts.mono fun _ h => h.2), fun n =>
      ⟨(blocks n).period, (blocks n).period_pos, fun a ha ha' =>
        ⟨fun h => ⟨by omega, fun p hprime hp => by
            by_cases hsm : p ≤ (blocks n).base
            · exact h.2 p hprime (by simpa using Nat.dvd_sub hp ((blocks n).small_factor p hprime hsm))
            · exact Or.inl ⟨n, (blocks n).fresh_factor a (mem_Icc.2 ⟨ha, by omega⟩) p hprime (lt_of_not_ge hsm) hp⟩⟩,
         fun h => ⟨by omega, fun p hp hpa => h.2 p hp (dvd_add hpa ((blocks n).small_factor p hp ((Nat.le_of_dvd ha hpa).trans (ha'.trans ((Nat.le_succ _).trans (blocks n).pattern_le)))))⟩⟩⟩⟩
