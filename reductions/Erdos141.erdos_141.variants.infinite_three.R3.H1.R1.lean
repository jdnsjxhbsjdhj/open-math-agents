import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R3

/-!
Use a dimension-three lower-bound sieve at level of roughness X^(1/100).
At this depth the sieve only needs to count sifted integers. The two
remaining questions concern the fraction of these survivors that are
prime at the endpoints and then at the midpoint. Both fractions are
averaged over steps, with no uniformity in individual shifts required.
-/

namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H1_R1

open Finset
open scoped Classical

/-- Lower sieve bound. Keeping just steps divisible by six should suffice. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ X H : ℕ, M ≤ X → 6 ≤ H → H ≤ X →
  let S := fun d : ℕ => (Icc N X).filter fun p =>
    ∀ q : ℕ, q.Prime → q^100 ≤ X → ¬ q ∣ p * (p+d) * (p+2*d)
  (X : ℝ) * H ≤ (Real.log X)^3 * (∑ d ∈ Icc 1 H, ((S d).card : ℝ))

/-- A positive proportion of sifted triples have prime endpoints. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, ∀ X H : ℕ, M ≤ X → M ≤ H → H ≤ X → Real.log X ≤ (H : ℝ)^2 →
  let S := fun d : ℕ => (Icc N X).filter fun p =>
    ∀ q : ℕ, q.Prime → q^100 ≤ X → ¬ q ∣ p * (p+d) * (p+2*d)
  let E := fun d : ℕ => (S d).filter fun p => p.Prime ∧ (p+2*d).Prime
  (∑ d ∈ Icc 1 H, ((S d).card : ℝ)) ≤ 1000000 * (∑ d ∈ Icc 1 H, ((E d).card : ℝ))

/-- Midpoint density on a sequence with steps sublogarithmic in X. -/
def H3 : Prop :=
  ∀ N M : ℕ, ∀ A : ℝ, 0 < A → ∃ X H : ℕ,
  M ≤ X ∧ M ≤ H ∧ H ≤ X ∧ Real.log X ≤ (H : ℝ)^2 ∧ A * H < Real.log X ∧
  let S := fun d : ℕ => (Icc N X).filter fun p =>
    ∀ q : ℕ, q.Prime → q^100 ≤ X → ¬ q ∣ p * (p+d) * (p+2*d)
  let E := fun d : ℕ => (S d).filter fun p => p.Prime ∧ (p+2*d).Prime
  (∑ d ∈ Icc 1 H, ((E d).card : ℝ)) ≤ 1000 * (∑ d ∈ Icc 1 H, (((E d).filter fun p => (p+d).Prime).card : ℝ))

theorem main : H1 → H2 → H3 → OMA.R_Erdos141_erdos_141_variants_infinite_three_R3.H1 := by
  intro hs he hm C hC N
  obtain ⟨U, hu⟩ := hs N
  obtain ⟨V, hv⟩ := he N
  obtain ⟨X, H, hx, hh, hle, hscale, hlog, hmid⟩ :=
    hm N (N + U + V + 6) (1000000000 * C) (by positivity)
  have hH : 0 < H := by omega
  have hX : 0 < X := by omega
  have hl : 0 < Real.log X := lt_trans (by positivity) hlog
  have hsift := hu X H (by omega) (by omega) hle
  have hend := hv X H (by omega) (by omega) hle hscale
  let S := fun d : ℕ => (Icc N X).filter fun p =>
    ∀ q : ℕ, q.Prime → q^100 ≤ X → ¬ q ∣ p * (p+d) * (p+2*d)
  let E := fun d : ℕ => (S d).filter fun p => p.Prime ∧ (p+2*d).Prime
  let T := fun d : ℕ => (Icc N X).filter fun p =>
    p.Prime ∧ (p+d).Prime ∧ (p+2*d).Prime
  have hsub : (∑ d ∈ Icc 1 H, (((E d).filter fun p => (p+d).Prime).card : ℝ)) ≤
      ∑ d ∈ Icc 1 H, ((T d).card : ℝ) := by
    refine sum_le_sum fun d _ => Nat.cast_le.mpr (card_le_card ?_)
    intro p hp
    obtain ⟨hp, h1⟩ := mem_filter.mp hp
    obtain ⟨hp, h0, h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, h0, h1, h2⟩
  refine ⟨X, H, by omega, hH, ?_⟩
  calc
    C * (X : ℝ) * (H : ℝ)^2 =
        (1000000000 * C * H) * (X * (H : ℝ)) / 1000000000 := by ring
    _ < Real.log X * (X * (H : ℝ)) / 1000000000 := by gcongr
    _ ≤ Real.log X * ((Real.log X)^3 * (∑ d ∈ Icc 1 H, ((S d).card : ℝ))) / 1000000000 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsift hl.le) (by norm_num)
    _ ≤ Real.log X * ((Real.log X)^3 * (1000000 * (1000 *
        (∑ d ∈ Icc 1 H, ((T d).card : ℝ))))) / 1000000000 := by
      have hcount : (∑ d ∈ Icc 1 H, ((S d).card : ℝ)) ≤
          1000000 * (1000 * (∑ d ∈ Icc 1 H, ((T d).card : ℝ))) :=
        hend.trans (mul_le_mul_of_nonneg_left
          (hmid.trans (mul_le_mul_of_nonneg_left hsub (by norm_num))) (by norm_num))
      gcongr
    _ = (Real.log X)^4 * (∑ d ∈ Icc 1 H, ((T d).card : ℝ)) := by ring

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H1_R1
