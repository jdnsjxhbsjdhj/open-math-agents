import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1
import Mathlib

/-! Transfer density zero from squarefree twists using square-class invariance. -/
-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1

open EllipticCurveRank Filter Finset
open scoped Topology

private lemma signed_squarefree {d : ℤ} (hd : d ≠ 0) :
    ∃ (a : ℤ) (b : ℕ), a ≠ 0 ∧ 0 < b ∧ (b : ℤ) ^ 2 * a = d ∧ Squarefree a := by
  obtain ⟨a, b, ha, hb, hex, hs⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hd)
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hab : (b : ℤ) ^ 2 * (a : ℤ) = (d.natAbs : ℤ) := by exact_mod_cast hex
  rw [Int.natCast_natAbs] at hab
  by_cases h : 0 ≤ d
  · exact ⟨a, b, ha', hb, by simpa [abs_of_nonneg h] using hab, Int.squarefree_natCast.mpr hs⟩
  · refine ⟨-(a : ℤ), b, neg_ne_zero.mpr ha', hb, ?_, ?_⟩
    · rw [mul_neg, hab, abs_of_neg (lt_of_not_ge h), neg_neg]
    · apply Int.squarefree_natAbs.mp
      simpa using hs

private abbrev boundedTwists (T : ℤ → Prop) (H : ℕ) :=
  {d ∈ RatEllipticCurve.twistIndexLE H | T d}

private lemma index_finite (H : ℕ) : (RatEllipticCurve.twistIndexLE H).Finite :=
  (Set.finite_Icc (-(H : ℤ)) (H : ℤ)).subset fun _ hd ↦ abs_le.mp hd.2

private lemma union_ncard_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ (↑s : Set α), f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma squarefree_cover (T : ℤ → Prop)
    (hs : ∀ (a : ℤ) (b : ℕ), a ≠ 0 → 0 < b → T ((b : ℤ) ^ 2 * a) → T a)
    (H : ℕ) :
    (boundedTwists T H).ncard ≤
      ∑ b ∈ Icc 1 H, (boundedTwists (fun a ↦ Squarefree a ∧ T a) (H / b ^ 2)).ncard := by
  let f (b : ℕ) : Set ℤ :=
    (fun a : ℤ ↦ (b : ℤ) ^ 2 * a) ''
      boundedTwists (fun a ↦ Squarefree a ∧ T a) (H / b ^ 2)
  have hsub : boundedTwists T H ⊆ ⋃ b ∈ (↑(Icc 1 H) : Set ℕ), f b := by
    rintro d ⟨⟨hd0, hdH⟩, hTd⟩
    obtain ⟨a, b, ha0, hbpos, hba, hsq⟩ := signed_squarefree hd0
    have hdabs : d.natAbs ≤ H := by
      rw [← Int.natCast_natAbs] at hdH
      exact_mod_cast hdH
    have heqabs : d.natAbs = b ^ 2 * a.natAbs := by
      rw [← hba, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have haabs : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
    have hbH : b ≤ H := by
      calc
        b ≤ b ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_right b hbpos
        _ ≤ b ^ 2 * a.natAbs := Nat.le_mul_of_pos_right _ haabs
        _ ≤ H := heqabs ▸ hdabs
    have haH : |a| ≤ ((H / b ^ 2 : ℕ) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Nat.le_div_iff_mul_le (pow_pos hbpos 2)).mpr
        (by rw [Nat.mul_comm, ← heqabs]; exact hdabs)
    refine Set.mem_iUnion₂.mpr ⟨b, by exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨hbpos, hbH⟩), ?_⟩
    exact ⟨a, ⟨⟨ha0, haH⟩, hsq, hs a b ha0 hbpos (hba.symm ▸ hTd)⟩, hba⟩
  have hf (b : ℕ) : (f b).Finite :=
    ((index_finite (H / b ^ 2)).subset fun _ h ↦ h.1).image _
  calc
    _ ≤ (⋃ b ∈ (↑(Icc 1 H) : Set ℕ), f b).ncard :=
      Set.ncard_le_ncard hsub ((Icc 1 H).finite_toSet.biUnion fun b _ ↦ hf b)
    _ ≤ ∑ b ∈ Icc 1 H, (f b).ncard := union_ncard_le _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb0 : (b : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by have := (mem_Icc.mp hb).1; omega)
      exact Set.ncard_image_of_injective _ (mul_right_injective₀ hb0)

private noncomputable def density (T : ℤ → Prop) (H : ℕ) : ℝ :=
  ((boundedTwists T H).ncard : ℝ) / (RatEllipticCurve.twistIndexLE H).ncard

private lemma density_saturation {T : ℤ → Prop}
    (hs : ∀ (a : ℤ) (b : ℕ), a ≠ 0 → 0 < b → T ((b : ℤ) ^ 2 * a) → T a)
    (ht : Tendsto (density fun a ↦ Squarefree a ∧ T a) atTop (𝓝 0)) :
    Tendsto (density T) atTop (𝓝 0) := by
  let S (m : ℕ) := (boundedTwists (fun a ↦ Squarefree a ∧ T a) m).ncard
  let u (H b : ℕ) : ℝ := if b = 0 then 0 else (S (H / b ^ 2) : ℝ) / (2 * (H : ℝ))
  have hS (m : ℕ) : S m ≤ 2 * m :=
    (Set.ncard_le_ncard (fun _ hx ↦ hx.1) (index_finite m)).trans_eq
      (RatEllipticCurve.ncard_twistIndexLE m)
  have hu (H b : ℕ) : 0 ≤ u H b := by
    unfold u
    split <;> positivity
  have hbound (H b : ℕ) : ‖u H b‖ ≤ 1 / (b : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu H b)]
    by_cases hb0 : b = 0
    · simp [u, hb0]
    by_cases hH0 : H = 0
    · simp only [u, hH0, Nat.cast_zero, mul_zero, div_zero, ite_self]
      positivity
    have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH0
    have h1 : (S (H / b ^ 2) : ℝ) ≤ 2 * ((H / b ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hS (H / b ^ 2)
    have h2 : ((H / b ^ 2 : ℕ) : ℝ) * (b : ℝ) ^ 2 ≤ (H : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self H (b ^ 2)
    simp only [u, hb0, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * (H : ℝ)) hb2]
    nlinarith
  have hlim (b : ℕ) : Tendsto (fun H ↦ u H b) atTop (𝓝 0) := by
    by_cases hb0 : b = 0
    · simp [u, hb0]
    have hdiv : Tendsto (fun H : ℕ ↦ H / b ^ 2) atTop atTop :=
      Nat.tendsto_div_const_atTop (pow_ne_zero 2 hb0)
    refine squeeze_zero' (Eventually.of_forall fun H ↦ hu H b) ?_ (ht.comp hdiv)
    filter_upwards [hdiv.eventually_ge_atTop 1] with H hH
    have hpos : 0 < H / b ^ 2 := hH
    have hle : H / b ^ 2 ≤ H := Nat.div_le_self _ _
    simp only [Function.comp_apply, density, RatEllipticCurve.ncard_twistIndexLE, Nat.cast_mul,
      Nat.cast_ofNat, u, hb0, ↓reduceIte]
    change (S (H / b ^ 2) : ℝ) / (2 * (H : ℝ)) ≤
      (S (H / b ^ 2) : ℝ) / (2 * ((H / b ^ 2 : ℕ) : ℝ))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      gcongr)
  have hd : Summable (fun b : ℕ ↦ (1 : ℝ) / (b : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hl := tendsto_tsum_of_dominated_convergence hd hlim
    (Eventually.of_forall hbound)
  simp only [tsum_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun H ↦ by unfold density; positivity) ?_ hl
  apply Eventually.of_forall
  intro H
  have hfin : ∑' b : ℕ, u H b = ∑ b ∈ Icc 1 H, u H b := by
    refine tsum_eq_sum fun b hb ↦ ?_
    by_cases hb0 : b = 0
    · simp [u, hb0]
    have hbgt : H < b := by
      simp only [mem_Icc, not_and, not_le] at hb
      exact hb (Nat.pos_of_ne_zero hb0)
    have hdiv0 : H / b ^ 2 = 0 := Nat.div_eq_of_lt (by nlinarith)
    have hS0 : S 0 = 0 := by have := hS 0; omega
    simp [u, hb0, hdiv0, hS0]
  rw [hfin]
  have hsum : (∑ b ∈ Icc 1 H, u H b) =
      (↑(∑ b ∈ Icc 1 H, S (H / b ^ 2)) : ℝ) / (2 * (H : ℝ)) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb0 : b ≠ 0 := by have := (mem_Icc.mp hb).1; omega
    simp [u, hb0]
  rw [hsum, density, RatEllipticCurve.ncard_twistIndexLE, Nat.cast_mul, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast squarefree_cover T hs H) (by positivity)

open private corankAtLeastTwo in
  OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H3

private abbrev largeCorank (E : RatEllipticCurve) (d : ℤ) : Prop :=
  corankAtLeastTwo (E.quadraticTwist d)

/-- The signed squarefree case of the density-zero assertion, normalized by the full interval. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve,
    Tendsto (density fun d ↦ Squarefree d ∧ largeCorank E d) atTop (𝓝 0)

/-- A twist with large Selmer corank has large Selmer corank after removing a square factor. -/
def H2 : Prop :=
  ∀ (E : RatEllipticCurve) (d : ℤ) (b : ℕ), d ≠ 0 → 0 < b →
    largeCorank E ((b : ℤ) ^ 2 * d) → largeCorank E d

theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1.H3 := by
  intro h1 h2 E
  exact density_saturation (h2 E) (h1 E)

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R3_H4_R1_H3_R1
