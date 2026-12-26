import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2
import Mathlib

-- Reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1 of step
-- Erdos5.erdos_5.variants.pintz.R2.H2
-- Credit: @bigdegenenergy
-- H2 below is the Erdos-Rankin covering leaf of
-- reductions/Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R2.lean (by @strantalis)
-- with the nine blocks replaced by any number M of blocks.

/-!
Pintz's finite-scale lacunary pattern from a uniform Maynard sieve.

H1 is the uniform Maynard sieve (Maynard, Dense clusters of primes in subsets,
Theorem 3.1; Banks, Freiberg and Maynard, Theorem 4.3 with blocks of size one),
assumed from Bombieri-Vinogradov: for a fixed number M of offsets up to N, an
admissible tuple and residues avoiding the offsets modulo the small primes, some
n in (N, 2N] with those residues has two primes among the shifts n + h a.
The small sieve range epsilon log N may be taken as small as wanted.

H2 is the Erdos-Rankin covering (Banks, Freiberg and Maynard, Lemma 5.2) for M
blocks. With one offset per block, the covering residues force every other
integer n + u with 0 < u <= z to have a small prime factor, so the gaps between
the offsets are free of primes. The common shift epsilon is absorbed into the
approximation error by taking epsilon small.
-/

open Filter Real
open scoped Topology
namespace OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1

/-- Uniform Maynard sieve with one offset in each of M places, given BV. -/
def H1 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) →
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
          Real.log p - x / (Nat.totient q : ℝ)| ≤ C * x / Real.log x ^ A) →
  ∃ M : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ c : ℝ, 0 < c ∧
  ∀ᶠ N : ℕ in atTop, ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log N) ≤ Z)) ∧
    let small := fun p : ℕ => p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log N
    ∀ (h : Fin M → ℕ), Function.Injective h → (∀ a, h a ≤ N) →
      (∀ p : ℕ, p.Prime → ∃ v : ℕ, ∀ a, ¬ Nat.ModEq p (h a) v) →
      (∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ ε * log N) →
      ∀ r : ℕ → ℕ, (∀ a p, small p → ¬ p ∣ r p + h a) →
        ∃ n : ℕ, N < n ∧ n ≤ 2 * N ∧ (∀ p, small p → Nat.ModEq p n (r p)) ∧
          ∃ a b, a < b ∧ (n + h a).Prime ∧ (n + h b).Prime

/-- The Erdős–Rankin covering at y = ε log N for M blocks of K offsets. -/
def H2 : Prop := ∀ (M K : ℕ), 0 < K → ∀ ε c : ℝ, 0 < ε → ε ≤ 1 → 0 < c →
  ∀ β : Fin M → ℝ, (∀ i, 0 ≤ β i) → StrictMono β → ∀ η : ℝ, 0 < η →
    ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log N) ≤ Z)) →
      let small := fun p : ℕ => p.Prime ∧ p ≠ Z ∧ (p : ℝ) ≤ ε * log N
      ∃ (z : ℕ) (h : Fin M × Fin K → ℕ) (r : ℕ → ℕ), z ≤ N ∧
        Function.Injective h ∧ (∀ a, 0 < h a ∧ h a ≤ z) ∧
        (∀ a b, a.1 < b.1 → h a < h b) ∧
        (∀ p : ℕ, p.Prime → ∃ v : ℕ, ∀ a, ¬ Nat.ModEq p (h a) v) ∧
        (∀ a b, h a < h b → ∀ p : ℕ, p.Prime → p ∣ h b - h a → (p : ℝ) ≤ ε * log N) ∧
        (∀ a p, small p → ¬ p ∣ r p + h a) ∧
        (∀ u : ℕ, 0 < u → u ≤ z → (∀ a, h a ≠ u) → ∃ p, small p ∧ p ∣ r p + u) ∧
        ∀ a, |(h a : ℝ) / log N - (β a.1 + ε)| ≤ η

/-- Passing from log N to log n for N < n ≤ 2N costs little once log N is large. -/
lemma approx_scale {x b ε η εt L L' : ℝ} (hx : 0 ≤ x) (hb : b < 1) (_hεt : 0 < εt)
    (hε : ε ≤ εt / 8) (hε1 : ε ≤ 1 / 8) (hη : η ≤ εt / 8) (hη1 : η ≤ 1 / 8)
    (hL : 0 < L) (hεL : 4 < εt * L) (hLL : L ≤ L') (hL1 : L' ≤ L + 1)
    (e : |x / L - (b + ε)| ≤ η) (hε0 : 0 < ε) :
    |x / L' - b| < εt := by
  have e' := abs_le.mp e
  set q := x / L with hq
  have hxq : x = q * L := by rw [hq, div_mul_cancel₀ _ hL.ne']
  have hL' : 0 < L' := lt_of_lt_of_le hL hLL
  have up : x / L' ≤ q := div_le_div_of_nonneg_left hx hL hLL
  have lo1 : x / (L + 1) ≤ x / L' := div_le_div_of_nonneg_left hx hL' hL1
  have qle : q ≤ 5 / 4 := by linarith
  have lo2 : q - εt / 2 ≤ x / (L + 1) := by
    rw [le_div_iff₀ (by linarith), hxq]
    nlinarith
  apply abs_lt.mpr
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_pintz_R2.H2 := by
  intro sieve cover bv
  obtain ⟨M, ε₀, hε₀, sv⟩ := sieve bv
  refine ⟨M, fun β hβ lac εt hεt X => ?_⟩
  have pos : ∀ i, 0 ≤ β i := fun i => (hβ i).1.le
  have mono : StrictMono β := by
    intro i j hij
    have h1 := lac i j hij
    have h2 := (hβ i).1
    linarith
  set ε : ℝ := min ε₀ (min (εt / 8) (1 / 8)) with hεdef
  have hε : 0 < ε := lt_min hε₀ (lt_min (by linarith) (by norm_num))
  have hεle0 : ε ≤ ε₀ := min_le_left _ _
  have hεt8 : ε ≤ εt / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε18 : ε ≤ 1 / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
  set η : ℝ := min (εt / 8) (1 / 8) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hηt : η ≤ εt / 8 := min_le_left _ _
  have hη18 : η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨c, hc, sv2⟩ := sv ε hε hεle0
  have big : ∀ᶠ N : ℕ in atTop, 4 / εt < log (N : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (4 / εt))
  obtain ⟨N, hs, hcov, hNX, hN2, hlog⟩ := (sv2.and
    ((cover M 1 one_pos ε c hε (by linarith) hc β pos mono η hη).and
      ((eventually_ge_atTop X).and ((eventually_ge_atTop 2).and big)))).exists
  obtain ⟨Z, exc, hit⟩ := hs
  obtain ⟨z, h, r, zN, inj, bounds, order, adm, smooth, safe, covers, approx⟩ := hcov Z exc
  have ea : ∀ a : Fin M × Fin 1, ((a.1, (0 : Fin 1)) : Fin M × Fin 1) = a :=
    fun a => Prod.ext rfl (Subsingleton.elim _ _)
  let g : Fin M → ℕ := fun i => h (i, 0)
  have ginj : Function.Injective g := fun i j hij => congrArg Prod.fst (inj hij)
  obtain ⟨n, lt, le, congr, a, b, ab, pa, pb⟩ := hit g ginj
    (fun a => (bounds (a, 0)).2.trans zN)
    (fun p hp => by
      obtain ⟨v, hv⟩ := adm p hp
      exact ⟨v, fun a => hv (a, 0)⟩)
    (fun a b hab p hp hd => smooth (a, 0) (b, 0) hab p hp hd) r
    (fun a p hp => safe (a, 0) p hp)
  refine ⟨n, by omega, g, fun i j hij => order (i, 0) (j, 0) hij, ?_, ?_, ⟨a, b, ab, pa, pb⟩⟩
  · intro i
    have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hL : 0 < log (N : ℝ) := Real.log_pos (by linarith)
    have hεL : 4 < εt * log (N : ℝ) := by
      have := (div_lt_iff₀ hεt).mp hlog
      linarith
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast lt.le
    have hLL : log (N : ℝ) ≤ log (n : ℝ) := Real.log_le_log (by linarith) hnN
    have hL1 : log (n : ℝ) ≤ log (N : ℝ) + 1 := by
      have h2N : (n : ℝ) ≤ 2 * N := by exact_mod_cast le
      have h2 := Real.log_le_log (by linarith) h2N
      rw [Real.log_mul (by norm_num) (by linarith)] at h2
      linarith [Real.log_two_lt_d9]
    exact approx_scale (Nat.cast_nonneg _) (hβ i).2 hεt hεt8 hε18 hηt hη18 hL hεL hLL hL1
      (approx (i, 0)) hε
  · intro i j hij t hi hj hne hp
    have ht0 : 0 < t := by omega
    have htz : t ≤ z := by
      have h1 : g j ≤ z := (bounds (j, 0)).2
      have h2 : t < g j := hj
      omega
    have hne' : ∀ a, h a ≠ t := fun a hat => hne a.1 (by
      show t = h (a.1, 0)
      rw [ea a, hat])
    obtain ⟨p, hp', dv⟩ := covers t ht0 htz hne'
    have dv' := ((congr p hp').add_right t).dvd_iff (dvd_refl p) |>.mpr dv
    have same := (Nat.prime_dvd_prime_iff_eq hp'.1 hp).mp dv'
    have poslog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have small : (p : ℝ) ≤ N :=
      calc (p : ℝ) ≤ ε * log N := hp'.2.2
           _ ≤ log N := mul_le_of_le_one_left poslog (by linarith)
           _ ≤ N := Real.log_le_self (by positivity)
    have bound : p ≤ N := by exact_mod_cast small
    omega

end OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1
