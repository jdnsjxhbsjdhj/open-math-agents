import OMAReductions.R_erdos_970_R1_H1_R1

/-!
Separate the small-prime approximation from the upper estimate on the
sum over least prime factors. Both errors are measured at the final
density V(z). This allows the preliminary cutoff to be an arbitrarily
small fixed power of z without prescribing a numerical saving.

The upper estimate keeps a single translation A throughout the sum.
Taking the maximum separately for every prime would lose this constraint.
-/

namespace OMA.R_erdos_970_R1_H1_R1_H3_R1

open Finset Filter
open scoped Classical

private theorem split_bound (A B w z : ℕ) :
  let sift (a b u : ℕ) := (Ioc a b).filter fun n => ∀ p : ℕ, p.Prime → p ≤ u → ¬ p ∣ n
  (sift A B w).card ≤ (sift A B z).card +
      ∑ p ∈ Ioc w z with p.Prime, (sift (A / p) (B / p) (p - 1)).card := by
  intro sift
  let P := (Ioc w z).filter Nat.Prime
  let pieces (p : ℕ) := (sift (A / p) (B / p) (p - 1)).image (fun b => b * p)
  have cover : sift A B w ⊆ sift A B z ∪ P.biUnion pieces := by
    intro n hn
    obtain ⟨hI, hw⟩ := mem_filter.mp hn
    by_cases hz : ∀ q : ℕ, q.Prime → q ≤ z → ¬ q ∣ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hI, hz⟩)
    push Not at hz
    obtain ⟨q, hq, hqz, hqn⟩ := hz
    obtain ⟨hA, hB⟩ := mem_Ioc.mp hI
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by
      rintro rfl
      exact hq.ne_one (Nat.dvd_one.mp hqn))
    have hd : p ∣ n := Nat.minFac_dvd n
    have hpw : w < p := lt_of_not_ge fun h => hw p hp h hd
    have hpz : p ≤ z := (Nat.minFac_le_of_dvd hq.two_le hqn).trans hqz
    refine mem_union_right _ (mem_biUnion.mpr ⟨p,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpw, hpz⟩, hp⟩, ?_⟩)
    refine mem_image.mpr ⟨n / p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩,
      Nat.div_mul_cancel hd⟩
    · rw [Nat.div_lt_iff_lt_mul hp.pos, Nat.div_mul_cancel hd]
      exact hA
    · exact Nat.div_le_div_right hB
    · intro r hr hrp hrd
      have hrn : r ∣ n := hrd.trans (Nat.div_dvd_of_dvd hd)
      have : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrn
      omega
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)) _))

private theorem translate (z Y : ℕ) (r : ℕ → ℤ) :
  let sift (a b u : ℕ) := (Ioc a b).filter fun n => ∀ p : ℕ, p.Prime → p ≤ u → ¬ p ∣ n
  ∃ A : ℕ, (sift A (A + Y) z).card ≤
      ((range Y).filter fun i : ℕ => ∀ p : ℕ, p.Prime → p ≤ z →
        ¬ (p : ℤ) ∣ (i : ℤ) - r p).card := by
  intro sift
  let P := (Ioc 0 z).filter Nat.Prime
  let a (p : ℕ) := ((-r p - 1) % (p : ℤ)).toNat
  obtain ⟨A, hA⟩ := Nat.chineseRemainderOfFinset a id P
    (fun p hp => (mem_filter.mp hp).2.ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (mem_filter.mp hp).2
      (mem_filter.mp hq).2).mpr hne)
  refine ⟨A, card_le_card_of_injOn (fun n : ℕ => n - (A + 1)) ?_ ?_⟩
  · intro n hn
    obtain ⟨hI, hs⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hI
    refine mem_filter.mpr ⟨mem_range.mpr (by change n - (A + 1) < Y; omega), ?_⟩
    intro p hp hpz hbad
    apply hs p hp hpz
    have hm : (p : ℤ) ∣ (a p : ℤ) - A :=
      Nat.modEq_iff_dvd.mp (hA p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos, hpz⟩, hp⟩))
    have hmod : (p : ℤ) ∣ (-r p - 1) - (a p : ℤ) := by
      unfold a
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))]
      exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ _)
    apply Int.natCast_dvd_natCast.mp
    change (p : ℤ) ∣ ((n - (A + 1) : ℕ) : ℤ) - r p at hbad
    have heq : ((n - (A + 1) : ℕ) : ℤ) - r p -
        ((-r p - 1 - (a p : ℤ)) + ((a p : ℤ) - A)) = (n : ℤ) := by omega
    exact heq ▸ dvd_sub hbad (dvd_add hmod hm)
  · intro n hn m hm h
    have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have h₂ := (mem_Ioc.mp (mem_filter.mp hm).1).1
    change n - (A + 1) = m - (A + 1) at h
    omega

private theorem density_pos (z : ℕ) :
    0 < ∏ p ∈ Ioc 0 z with p.Prime, (1 - (1 : ℝ) / p) := by
  apply prod_pos
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr h)

private theorem budget {k D z : ℕ} (hzk : z = D * k) (hz : 1 < (z : ℝ))
    {δ E : ℝ} (hδ : 0 < δ) (hD : 2040 < (D : ℝ) * (δ * E)) :
  let density (x : ℕ) : ℝ := ∏ p ∈ Ioc 0 x with p.Prime, (1 - (1 : ℝ) / p)
  E < 2 * (Real.log z * density z) →
    (k : ℝ) * (255 * (1 + (z : ℝ) / Real.log z)) <
      (z : ℝ) ^ 2 * (δ / 2 * density z) := by
  intro density hE
  have hl := Real.log_pos hz
  have hz' : (z : ℝ) = (D : ℝ) * k := by exact_mod_cast hzk
  have hk : (0 : ℝ) < k := by
    by_contra! h
    have : (k : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz', this, mul_zero] at hz
    norm_num at hz
  apply lt_of_mul_lt_mul_right _ hl.le
  calc
    _ = (k : ℝ) * 255 * (Real.log z + z) := by field_simp
    _ ≤ (k : ℝ) * 255 * (z + z : ℝ) := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < z)]
    _ < (k : ℝ) * z / 4 * (D * (δ * E)) := by
      nlinarith only [mul_lt_mul_of_pos_left hD (show (0 : ℝ) < (k : ℝ) * z by positivity)]
    _ = (z : ℝ) ^ 2 * δ / 4 * E := by rw [hz']; ring
    _ < (z : ℝ) ^ 2 * δ / 4 * (2 * (Real.log z * density z)) :=
      mul_lt_mul_of_pos_left hE (by positivity)
    _ = _ := by ring

/-- Preliminary sieve at an arbitrarily large fixed sieve parameter. -/
def H1 : Prop :=
  let density (x : ℕ) : ℝ := ∏ p ∈ Ioc 0 x with p.Prime, (1 - (1 : ℝ) / p)
  let sift (a b u : ℕ) := (Ioc a b).filter fun n => ∀ p : ℕ, p.Prime → p ≤ u → ¬ p ∣ n
  ∀ ε : ℝ, 0 < ε → ∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧ ∀ᶠ z : ℕ in atTop,
    ∀ w : ℕ, w ^ d ≤ z → z < (w + 1) ^ d → ∀ A : ℕ,
      (z : ℝ) ^ 2 * (density w - ε * density z) ≤
        ((sift A (A + z ^ 2) w).card : ℝ)

/-- Averaged upper estimate for rough cofactors on the shorter quotient
intervals. The saving is uniform in the preliminary sieve parameter. -/
def H2 : Prop :=
  let density (x : ℕ) : ℝ := ∏ p ∈ Ioc 0 x with p.Prime, (1 - (1 : ℝ) / p)
  let sift (a b u : ℕ) := (Ioc a b).filter fun n => ∀ p : ℕ, p.Prime → p ≤ u → ¬ p ∣ n
  (∃ c : ℝ, 0 < c ∧ Asymptotics.IsBigO atTop (fun x : ℝ => Chebyshev.theta x - x)
    (fun x : ℝ => x * Real.exp (-c * Real.sqrt (Real.log x)))) →
  ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ᶠ z : ℕ in atTop,
    ∃ w : ℕ, w ^ d ≤ z ∧ z < (w + 1) ^ d ∧ ∀ A : ℕ,
      (∑ p ∈ Ioc w z with p.Prime,
        ((sift (A / p) ((A + z ^ 2) / p) (p - 1)).card : ℝ)) ≤
          (z : ℝ) ^ 2 * (density w - δ * density z)

theorem main : H1 → H2 → OMA.R_erdos_970_R1_H1_R1.H3 := by
  intro small large theta productLimit
  obtain ⟨δ, hδ, d₀, loss⟩ := large theta
  obtain ⟨d, hd, initial⟩ := small (δ / 2) (by positivity) (max 2 d₀)
  let density (x : ℕ) : ℝ := ∏ p ∈ Ioc 0 x with p.Prime, (1 - (1 : ℝ) / p)
  let E := Real.exp (-Real.eulerMascheroniConstant)
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨D, hD⟩ := exists_nat_gt (2040 / (δ * E))
  have hDpos : 0 < D := by
    have : (0 : ℝ) < D := lt_trans (by positivity) hD
    exact_mod_cast this
  have hD' := (div_lt_iff₀ (by positivity : 0 < δ * E)).mp hD
  have norm : ∀ᶠ z : ℕ in atTop, E / (Real.log z * density z) < 2 := by
    have h := (productLimit.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
    simpa only [Function.comp_def, Nat.floor_natCast, density, E] using h
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (initial.and ((loss d ((le_max_right _ _).trans hd)).and (norm.and (eventually_gt_atTop 1))))
  refine ⟨(D : ℝ) ^ 2, by positivity, K, ?_⟩
  intro k hk _
  let z := D * k
  obtain ⟨hsmall, ⟨w, hw, hw', hsum⟩, hnorm, hz⟩ :=
    hK z (hk.trans (Nat.le_mul_of_pos_left k hDpos))
  have hzr : 1 < (z : ℝ) := by exact_mod_cast hz
  have hratio : z ^ 2 / (z + 1) + 1 = z := by
    have h : z ^ 2 / (z + 1) = z - 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.sub_mul, one_mul]
        rw [Nat.sub_le_iff_le_add]
        nlinarith
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ z)]
        nlinarith
    omega
  refine ⟨z ^ 2, z, ?_, hratio.le, ?_⟩
  · simp [z, mul_pow]
  intro r
  rw [hratio]
  obtain ⟨A, hA⟩ := translate z (z ^ 2) r
  refine lt_of_lt_of_le (budget (k := k) (D := D) (z := z) rfl hzr hδ hD'
    ((div_lt_iff₀ (mul_pos (Real.log_pos hzr) (density_pos z))).mp hnorm)) ?_
  refine le_trans ?_ (Nat.cast_le.mpr hA)
  have hs := split_bound A (A + z ^ 2) w z
  have hs' := (Nat.cast_le (α := ℝ)).mpr hs
  push_cast at hs'
  linarith only [hs', hsmall w hw hw' A, hsum A]

end OMA.R_erdos_970_R1_H1_R1_H3_R1
