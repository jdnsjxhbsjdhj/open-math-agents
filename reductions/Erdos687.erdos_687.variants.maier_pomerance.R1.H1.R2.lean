import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R1

/-!
Split off the last tenth of the primes by size. Each such prime can hit
at most one point in each block of length ⌊9x/10⌋ + 1. The prime number
theorem predicts a total capacity asymptotic to y / (9 log x) when
y / x tends to infinity, leaving slack in the quarter threshold below.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R2

open Filter Erdos687 Finset
open scoped Classical

/-- Uniform lower sieve estimate with one forbidden class per small prime. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 10 * x ≤ y →
    (x : ℝ) * Real.log x ^ (2 : ℝ) * Real.log (Real.log x) ^ C < y →
    ∀ a : ℕ → ℕ, (y : ℝ) / (4 * Real.log x) < ((Icc 1 y).filter fun m ↦
      ∀ q ∈ (Icc 1 (9 * x / 10)).filter Nat.Prime, m % q ≠ a q % q).card

/-- A prime counting estimate independent of the choice of residues.
The rounding loss is at most one block per prime. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 10 * x ≤ y →
    (((Ioc (9 * x / 10) x).filter Nat.Prime).card : ℝ) * ((y / (9 * x / 10 + 1) : ℕ) + 1 : ℝ) ≤
      (y : ℝ) / (4 * Real.log x)

lemma capacity (x y : ℕ) (a : ℕ → ℕ)
    (ha : ∀ m ∈ Icc 1 y, ∃ p ≤ x, Nat.Prime p ∧ m ≡ a p [MOD p]) :
    ((Icc 1 y).filter fun m ↦
      ∀ q ∈ (Icc 1 (9 * x / 10)).filter Nat.Prime, m % q ≠ a q % q).card ≤ ((Ioc (9 * x / 10) x).filter Nat.Prime).card * (y / (9 * x / 10 + 1) + 1) := by
  have hit : ∀ m ∈ ((Icc 1 y).filter fun m ↦
      ∀ q ∈ (Icc 1 (9 * x / 10)).filter Nat.Prime, m % q ≠ a q % q), ∃ p ∈ (Ioc (9 * x / 10) x).filter Nat.Prime, m ≡ a p [MOD p] := by
    intro m hm
    simp only [mem_filter] at hm
    obtain ⟨hi, hs⟩ := hm
    obtain ⟨p, hp, hpr, he⟩ := ha m hi
    have hlt : 9 * x / 10 < p := by
      by_contra! h
      exact hs p ⟨mem_Icc.mpr ⟨hpr.pos, h⟩, hpr⟩ he
    exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, hp⟩, hpr⟩, he⟩
  choose! p hp he using hit
  let s := ((Ioc (9 * x / 10) x).filter Nat.Prime) ×ˢ range (y / (9 * x / 10 + 1) + 1)
  have sc : s.card = ((Ioc (9 * x / 10) x).filter Nat.Prime).card * (y / (9 * x / 10 + 1) + 1) := by
    simp [s]
  rw [← sc]
  refine card_le_card_of_injOn (fun m ↦ (p m, m / p m)) ?_ ?_
  · intro m hm
    have hpm := hp m hm
    have hle := (mem_Ioc.mp (mem_filter.mp hpm).1).1
    simp only [Finset.mem_coe, mem_filter] at hm
    have hmy := (mem_Icc.mp hm.1).2
    exact mem_product.mpr ⟨hpm, mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.div_le_div_right hmy).trans (Nat.div_le_div_left hle (by omega))))⟩
  · intro m hm n hn h
    obtain ⟨hpn, hd⟩ := Prod.mk.inj h
    have hmod := he m hm
    rw [hpn] at hmod hd
    have hr : m % p n = n % p n := hmod.trans (he n hn).symm
    have h₁ := Nat.mod_add_div m (p n)
    rw [hr, hd, Nat.mod_add_div] at h₁
    exact h₁.symm

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1.H1 := by
  rintro ⟨C, hc, hs⟩ ht
  refine ⟨C, hc, Asymptotics.IsBigO.of_bound 10 ?_⟩
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs, ht, hl.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1)]
    with x hx htail hlog hll
  change 1 ≤ Real.log x at hlog
  change 1 ≤ Real.log (Real.log x) at hll
  let B := (x : ℝ) * Real.log x ^ (2 : ℝ) * Real.log (Real.log x) ^ C
  have hB : (x : ℝ) ≤ B := by
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg x)
      (Real.one_le_rpow hlog (by norm_num : (0 : ℝ) ≤ 2)))
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hll hc))
  have hpos := (Nat.cast_nonneg (α := ℝ) x).trans hB
  change ‖(Y x : ℝ)‖ ≤ 10 * ‖B‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos]
  have hsup : Y x ≤ ⌊10 * B⌋₊ := by
    apply csSup_le
    · exact ⟨0, fun _ ↦ 0, fun m hm ↦ by simp at hm⟩
    rintro y ⟨a, ha⟩
    apply Nat.le_floor
    by_contra! h
    have hy : 10 * x ≤ y := by
      exact_mod_cast (show (10 : ℝ) * x ≤ y by linarith)
    have hcap := capacity x y a ha
    have hr := (htail y hy).trans_lt (hx y hy (by change B < _; linarith) a)
    exact (not_lt_of_ge hcap) (by exact_mod_cast hr)
  exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R1_H1_R2
