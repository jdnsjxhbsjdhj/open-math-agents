import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R1

/-!
Truncate the shifted product set by the smaller factor. Comparable factors
can be discarded independently of generation by the multiplication table
theorem (below x both factors are at most √(2x)). For the remaining tail
only products without an alternative small witness need to be counted.
-/

open Set Filter Erdos424
open OMA.R_Erdos424_erdos_424_variants_exact_density_R1

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R3

private def factors (a b n : ℕ) : Prop :=
  a ∈ generatedSet ∧ b ∈ generatedSet ∧ a % 3 = 2 ∧ b % 3 = 2 ∧
    a < b ∧ b < n ∧ n + 1 = a * b

private def small (k : ℕ) : Set ℕ :=
  {n | n = 3 ∨ ∃ a b : ℕ, a ≤ k ∧ factors a b n}

private def tailPairs (k : ℕ) : Set ℕ :=
  {n | n ∉ small k ∧ ∃ a b : ℕ, k < a ∧ 2 * a < b ∧ factors a b n}

private def comparable : Set ℕ :=
  {n | ∃ a b : ℕ, a < b ∧ b ≤ 2 * a ∧ n + 1 = a * b}

/-- For each fixed cutoff this involves only a finite union of affine
images of the generated residue-two class, up to finitely many points. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ d : ℝ, (small k).HasDensity d

/-- New values from unbalanced representations with large smaller factor. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
    (tailPairs k).partialDensity univ n < ε

/-- A generation-independent special case of the multiplication table bound. -/
def H3 : Prop :=
  comparable.HasDensity 0

section Proof

private def targetSet : Set ℕ := generatedSet ∩ {a | a % 3 = 0}

private theorem sandwich (k : ℕ) :
    small k ⊆ targetSet ∧ targetSet ⊆ small k ∪ tailPairs k ∪ comparable := by
  constructor
  · intro n hn
    rcases hn with rfl | ⟨a,b,_,ha,hb,ha2,hb2,hab,hbn,he⟩
    · exact ⟨(generated_iff_smaller_factors 3).mpr (Or.inr (Or.inl rfl)),rfl⟩
    · refine ⟨(generated_iff_smaller_factors n).mpr
        (Or.inr (Or.inr ⟨a,b,ha,hb,hab,hbn,he⟩)), ?_⟩
      change n % 3 = 0
      have h : (n+1)%3 = 1 := by rw [he,Nat.mul_mod,ha2,hb2]
      omega
  · rintro n ⟨hn,hm⟩
    change n % 3 = 0 at hm
    by_cases hs : n ∈ small k
    · exact Or.inl (Or.inl hs)
    rcases (generated_iff_smaller_factors n).mp hn with h|h|⟨a,b,ha,hb,hab,hbn,he⟩
    · omega
    · exact (hs (Or.inl h)).elim
    by_cases hc : b ≤ 2*a
    · exact Or.inr ⟨a,b,hab,hc,he⟩
    have hp : a%3 * (b%3) % 3 = 1 := by rw [← Nat.mul_mod,← he]; omega
    have hA := (generated_constraints ha).2
    have hB := (generated_constraints hb).2
    have ha2 : a%3 = 2 := by
      by_contra h
      rw [show a%3 = 0 by omega,zero_mul] at hp
      contradiction
    have hb2 : b%3 = 2 := by
      by_contra h
      rw [show b%3 = 0 by omega,mul_zero] at hp
      contradiction
    have hf : factors a b n := ⟨ha,hb,ha2,hb2,hab,hbn,he⟩
    exact Or.inl (Or.inr ⟨hs,a,b,lt_of_not_ge (fun h => hs (Or.inr ⟨a,b,h,hf⟩)),
      lt_of_not_ge hc,hf⟩)

private theorem bounds (k n : ℕ) :
    (small k).partialDensity univ n ≤ targetSet.partialDensity univ n ∧
    targetSet.partialDensity univ n ≤ (small k).partialDensity univ n +
      (tailPairs k).partialDensity univ n + comparable.partialDensity univ n := by
  obtain ⟨hl,hu⟩ := sandwich k
  simp only [Set.partialDensity,inter_univ,univ_inter,← add_div]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter hl (Subset.refl (Iio n)))
      ((finite_Iio n).subset inter_subset_right)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have h := Set.ncard_le_ncard (Set.inter_subset_inter hu (Subset.refl (Iio n)))
      ((finite_Iio n).subset inter_subset_right)
    rw [union_inter_distrib_right,union_inter_distrib_right] at h
    exact_mod_cast h.trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _))

theorem main : H1 → H2 → H3 → OMA.R_Erdos424_erdos_424_variants_exact_density_R1.H2 := by
  intro hsmall htail hcomp ε hε
  obtain ⟨k,hk⟩ := htail (ε/4) (by positivity)
  obtain ⟨d,hd⟩ := hsmall k
  unfold H3 Set.HasDensity at hcomp
  unfold Set.HasDensity at hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hk.and
    (hcomp.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity)))).and
    (Metric.tendsto_nhds.mp hd (ε/4) (by positivity)))
  refine ⟨N,?_⟩
  intro m hm n hn
  have aux (i : ℕ) (hi : N ≤ i) :
      d - ε/4 < targetSet.partialDensity univ i ∧
      targetSet.partialDensity univ i < d + 3*(ε/4) := by
    obtain ⟨⟨ht,hc⟩,hs⟩ := hN i hi
    rw [Real.dist_eq,abs_lt] at hs
    obtain ⟨hl,hu⟩ := bounds k i
    constructor <;> linarith
  change |targetSet.partialDensity univ m - targetSet.partialDensity univ n| < ε
  rw [abs_lt]
  constructor <;> linarith [aux m hm,aux n hn]

end Proof

end OMA.R_Erdos424_erdos_424_variants_exact_density_R1_H2_R3
