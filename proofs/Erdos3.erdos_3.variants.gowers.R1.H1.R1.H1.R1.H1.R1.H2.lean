import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Erdos3.erdos_3.variants.gowers.R1.H1.R1.H1.R1.H1.R1.H2
(Boundary-Regular Bucket Discretization).

Given w > 0 and rho > 0 with 4 * rho <= w, set M = floor(w / (2 * rho)) >= 2.
The M shifts alpha_j = 2 * rho * j (j in Fin M) define pairwise disjoint bad sets
Bad_j = {x in S : exists q in Z, |psi x - (alpha_j + q * w)| < rho}.
By pigeonhole, some j satisfies |Bad_j| <= |S| / M <= (4 * rho / w) * |S|.
Bucketizing psi with shift alpha_j and clamping to [-1, 1] gives a w-accurate
piecewise-constant approximation such that every rho-oscillation subset T crossing
a bucket boundary lies entirely inside Bad_j.
-/

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H2

open Finset
open scoped Classical

private lemma bad_disjoint (S : Finset ℕ) (ψ : ℕ → ℝ) (w ρ : ℝ) (M : ℕ)
    (hw : 0 < w) (hρ : 0 < ρ) (hMw : (M : ℝ) * (2 * ρ) ≤ w) :
    ((univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
      (fun j : Fin M => S.filter (fun x =>
        ∃ q : ℤ, |ψ x - ((j.val : ℝ) * (2 * ρ) + (q : ℝ) * w)| < ρ)) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨_, q₁, hq₁⟩ := mem_filter.mp hx₁
  obtain ⟨_, q₂, hq₂⟩ := mem_filter.mp hx₂
  have htri : |((j₁.val : ℝ) - (j₂.val : ℝ)) * (2 * ρ) + ((q₁ - q₂ : ℤ) : ℝ) * w| < 2 * ρ := by
    have heq : ((j₁.val : ℝ) - (j₂.val : ℝ)) * (2 * ρ) + ((q₁ - q₂ : ℤ) : ℝ) * w =
        (ψ x - ((j₂.val : ℝ) * (2 * ρ) + (q₂ : ℝ) * w)) -
        (ψ x - ((j₁.val : ℝ) * (2 * ρ) + (q₁ : ℝ) * w)) := by push_cast; ring
    rw [heq]
    calc |(ψ x - ((j₂.val : ℝ) * (2 * ρ) + (q₂ : ℝ) * w)) -
            (ψ x - ((j₁.val : ℝ) * (2 * ρ) + (q₁ : ℝ) * w))|
        ≤ |ψ x - ((j₂.val : ℝ) * (2 * ρ) + (q₂ : ℝ) * w)| +
          |ψ x - ((j₁.val : ℝ) * (2 * ρ) + (q₁ : ℝ) * w)| := abs_sub _ _
      _ < ρ + ρ := add_lt_add hq₂ hq₁
      _ = 2 * ρ := by ring
  have hd_ne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  by_cases hq : q₁ = q₂
  · rw [hq, sub_self, Int.cast_zero, zero_mul, add_zero, abs_mul,
      abs_of_pos (show 0 < 2 * ρ by positivity)] at htri
    have hge1 : (1 : ℝ) ≤ |(j₁.val : ℝ) - (j₂.val : ℝ)| := by
      rcases lt_or_gt_of_ne hd_ne with h | h
      · have h1 : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  · have hq_abs : (1 : ℝ) ≤ |((q₁ - q₂ : ℤ) : ℝ)| := by
      have hne0 : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hq
      have h1 : (1 : ℤ) ≤ |q₁ - q₂| := Int.one_le_abs hne0
      exact_mod_cast h1
    have hd_lt : |(j₁.val : ℝ) - (j₂.val : ℝ)| ≤ (M : ℝ) - 1 := by
      have h1 : (j₁.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j₁.isLt
      have h2 : (j₂.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j₂.isLt
      have h10 : (0 : ℝ) ≤ j₁.val := Nat.cast_nonneg _
      have h20 : (0 : ℝ) ≤ j₂.val := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hd_mul : |((j₁.val : ℝ) - (j₂.val : ℝ)) * (2 * ρ)| ≤ w - 2 * ρ := by
      rw [abs_mul, abs_of_pos (show 0 < 2 * ρ by positivity)]
      nlinarith
    have hq_mul : w ≤ |((q₁ - q₂ : ℤ) : ℝ) * w| := by
      rw [abs_mul, abs_of_pos hw]; nlinarith
    have hrev := abs_sub_abs_le_abs_sub (((q₁ - q₂ : ℤ) : ℝ) * w)
      (-(((j₁.val : ℝ) - (j₂.val : ℝ)) * (2 * ρ)))
    rw [sub_neg_eq_add, add_comm, abs_neg] at hrev
    linarith

private lemma clamp_closer {x y : ℝ} (hx : |x| ≤ 1) :
    |max (-1) (min 1 y) - x| ≤ |y - x| := by
  have hx1 : -1 ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ 1 := (abs_le.mp hx).2
  by_cases h1 : y ≤ -1
  · have hm : max (-1) (min 1 y) = -1 := by
      rw [min_eq_right (by linarith), max_eq_left h1]
    rw [hm, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · by_cases h2 : 1 ≤ y
    · have hm : max (-1) (min 1 y) = 1 := by
        rw [min_eq_left h2, max_eq_right (by norm_num)]
      rw [hm, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have hm : max (-1) (min 1 y) = y := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [hm]

theorem main : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro S ψ w ρ hψ hw hρ h4ρ
  let M : ℕ := ⌊w / (2 * ρ)⌋₊
  have hdiv2 : (2 : ℝ) ≤ w / (2 * ρ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hM2 : 2 ≤ M := by
    have : ⌊(2 : ℝ)⌋₊ ≤ M := Nat.floor_mono hdiv2
    simpa using this
  have hMpos : 0 < M := by omega
  have hMw : (M : ℝ) * (2 * ρ) ≤ w :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hM_gt : w / (4 * ρ) ≤ (M : ℝ) := by
    have hlt : w / (2 * ρ) < (M : ℝ) + 1 := Nat.lt_floor_add_one (w / (2 * ρ))
    have h2M : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      linarith
    have hlt2 : w / (2 * ρ) ≤ 2 * (M : ℝ) := hlt.le.trans h2M
    rw [div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ (show 0 < 2 * ρ by positivity)).mp hlt2
    linarith
  let badSet (j : Fin M) : Finset ℕ :=
    S.filter (fun x => ∃ q : ℤ, |ψ x - ((j.val : ℝ) * (2 * ρ) + (q : ℝ) * w)| < ρ)
  have hdisj := bad_disjoint S ψ w ρ M hw hρ hMw
  have hsum_le : ∑ j : Fin M, (badSet j).card ≤ S.card := by
    rw [← card_biUnion hdisj]
    exact card_le_card (biUnion_subset.mpr fun j _ => filter_subset _ _)
  have hex : ∃ j : Fin M, M * (badSet j).card ≤ S.card := by
    by_contra hall
    push Not at hall
    have hgt : ∑ _j : Fin M, S.card < ∑ j : Fin M, M * (badSet j).card :=
      sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, hMpos⟩⟩) (fun j _ => hall j)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hgt
    have hmul : M * (∑ j : Fin M, (badSet j).card) ≤ M * S.card :=
      Nat.mul_le_mul_left M hsum_le
    omega
  obtain ⟨j0, hj0⟩ := hex
  let α : ℝ := (j0.val : ℝ) * (2 * ρ)
  let bucket (x : ℕ) : ℤ := ⌊(ψ x - α) / w⌋
  let part (x : ℕ) : ℕ := Equiv.intEquivNat (bucket x)
  let val (x : ℕ) : ℝ := max (-1) (min 1 (α + (bucket x : ℝ) * w))
  refine ⟨part, val, badSet j0, ?_, ?_, filter_subset _ _, ?_, ?_⟩
  · intro x hx
    constructor
    · rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · have hfl : (bucket x : ℝ) ≤ (ψ x - α) / w := Int.floor_le _
      have hlt : (ψ x - α) / w < (bucket x : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (bucket x : ℝ) * w ≤ ψ x - α := (le_div_iff₀ hw).mp hfl
      have h2 : ψ x - α < ((bucket x : ℝ) + 1) * w := (div_lt_iff₀ hw).mp hlt
      have hraw : |(α + (bucket x : ℝ) * w) - ψ x| ≤ w := by
        rw [abs_le]; constructor <;> linarith
      exact (clamp_closer (hψ x hx)).trans hraw
  · intro x _ y _ hxy
    have hb : bucket x = bucket y := Equiv.intEquivNat.injective hxy
    simp only [val, hb]
  · have hj0R : (M : ℝ) * ((badSet j0).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hj0
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    calc ((badSet j0).card : ℝ)
        ≤ (S.card : ℝ) / (M : ℝ) := (le_div_iff₀' hMposR).mpr hj0R
      _ ≤ (S.card : ℝ) / (w / (4 * ρ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hM_gt
      _ = (4 * ρ / w) * (S.card : ℝ) := by field_simp
  · intro T hTS hosc ⟨x0, hx0T, y0, hy0T, hneq⟩
    have hb_ne : bucket x0 ≠ bucket y0 := fun h => hneq (congrArg Equiv.intEquivNat h)
    have hsep : ∃ u ∈ T, ∃ v ∈ T, bucket u + 1 ≤ bucket v := by
      rcases lt_or_gt_of_ne hb_ne with h | h
      · exact ⟨x0, hx0T, y0, hy0T, h⟩
      · exact ⟨y0, hy0T, x0, hx0T, h⟩
    obtain ⟨u, huT, v, hvT, huv⟩ := hsep
    let q : ℤ := bucket u + 1
    have hu_lt : ψ u < α + (q : ℝ) * w := by
      have hlt : (ψ u - α) / w < (bucket u : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hw).mp hlt
      have hqR : (q : ℝ) = (bucket u : ℝ) + 1 := by dsimp [q]; push_cast; ring
      rw [hqR]; linarith
    have hv_ge : α + (q : ℝ) * w ≤ ψ v := by
      have hfl : (bucket v : ℝ) ≤ (ψ v - α) / w := Int.floor_le _
      have h1 := (le_div_iff₀ hw).mp hfl
      have hqv : (q : ℝ) ≤ (bucket v : ℝ) := by exact_mod_cast huv
      nlinarith
    intro z hzT
    refine mem_filter.mpr ⟨hTS hzT, q, ?_⟩
    have hzu : |ψ z - ψ u| < ρ := hosc z hzT u huT
    have hzv : |ψ v - ψ z| < ρ := hosc v hvT z hzT
    rw [abs_lt] at hzu hzv ⊢
    constructor <;> linarith

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H2.main
