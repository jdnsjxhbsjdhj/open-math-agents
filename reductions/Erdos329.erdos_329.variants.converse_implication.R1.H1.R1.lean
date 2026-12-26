import OMAReductions.R_Erdos329_erdos_329_variants_converse_implication_R1

namespace OMA.R_Erdos329_erdos_329_variants_converse_implication_R1_H1_R1

open Filter Set Erdos329

/-- A dense finite prefix forces a uniform deficit for long Sidon tails
whose translates by the prefix are pairwise disjoint. -/
def H1 : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∃ M : ℕ, ∀ m ≥ M, ∀ P : Set ℕ, P ⊆ Icc 1 m →
    IsSidon P → c * Real.sqrt m < (P.ncard : ℝ) →
    ∃ L : ℕ, ∀ n ≥ L, ∀ T : Set ℕ, T ⊆ Ioc m n → IsSidon T →
      (∀ p ∈ P, ∀ q ∈ P, ∀ x ∈ T, ∀ y ∈ T, p + x = q + y → p = q) →
      (T.ncard : ℝ) ≤ c * Real.sqrt n

/-- A fixed additive counting error disappears under square-root normalization. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℕ) (K : ℕ) (c : ℝ),
    (∀ᶠ n in atTop, (f n : ℝ) ≤ K + c * Real.sqrt n) →
    limsup (fun n => (f n : ℝ) / Real.sqrt n) atTop ≤ c

theorem fixed_error : H2 := by
  intro f K c h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := (0 : ℝ))
    (fun n => by positivity)) ?_
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (eventually_ge_atTop ((K : ℝ) / ε)),
    eventually_gt_atTop 0] with n hn hk hn0
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).2
  nlinarith [(div_le_iff₀ hε).mp hk]

private theorem restrictSidon (A B : Set ℕ) (h : IsSidon A) (hs : B ⊆ A) : IsSidon B := by
  intro a ha b hb d hd e he
  exact h a (hs ha) b (hs hb) d (hs hd) e (hs he)

theorem main : H1 → H2 → OMA.R_Erdos329_erdos_329_variants_converse_implication_R1.H1 := by
  rintro ⟨c, hc, M, bound⟩ err
  refine ⟨c, hc, ?_⟩
  intro A hA
  let P := fun m : ℕ => A ∩ Icc 1 m
  by_cases dense : ∃ m ≥ M, c * Real.sqrt m < ((P m).ncard : ℝ)
  · obtain ⟨m, hm, hd⟩ := dense
    obtain ⟨L, tail⟩ := bound m hm (P m) inter_subset_right
      (restrictSidon A _ hA inter_subset_left) hd
    apply err (fun n => (P n).ncard) (P m).ncard c
    filter_upwards [eventually_ge_atTop L] with n hn
    let T := A ∩ Ioc m n
    have ht := tail n hn T inter_subset_right (restrictSidon A _ hA inter_subset_left)
    have small : (T.ncard : ℝ) ≤ c * Real.sqrt n := by
      apply ht
      intro p hp q hq x hx y hy he
      rcases hA p hp.1 q hq.1 x hx.1 y hy.1 he with h | h
      · exact h.1
      · exact absurd h.1 (ne_of_lt (lt_of_le_of_lt hp.2.2 hy.2.1))
    have sub : P n ⊆ P m ∪ T := by
      rintro x ⟨ha, h₁, h₂⟩
      rcases le_or_gt x m with h | h
      · exact Or.inl ⟨ha, h₁, h⟩
      · exact Or.inr ⟨ha, h, h₂⟩
    have fin : (P m ∪ T).Finite :=
      ((finite_Icc 1 m).subset inter_subset_right).union
        ((finite_Ioc m n).subset inter_subset_right)
    have cnt := (ncard_le_ncard sub fin).trans (ncard_union_le (P m) T)
    exact le_trans (by exact_mod_cast cnt : ((P n).ncard : ℝ) ≤
      ((P m).ncard : ℝ) + T.ncard) (add_le_add_right small _)
  · apply err (fun n => (P n).ncard) 0 c
    filter_upwards [eventually_ge_atTop M] with n hn
    simpa using le_of_not_gt (fun h => dense ⟨n, hn, h⟩ :
      ¬ c * Real.sqrt n < ((P n).ncard : ℝ))

end OMA.R_Erdos329_erdos_329_variants_converse_implication_R1_H1_R1
