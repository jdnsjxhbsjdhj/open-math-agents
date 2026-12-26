import OMAReductions.R_Erdos1109_erdos_1109_R1

/-! A maximal weak Sidon subset covers the original set by triple differences.
This costs a factor of three in the exponent, so only square divisibility among
sets with unique restricted pair sums remains to be investigated. -/
namespace OMA.R_Erdos1109_erdos_1109_R1_H2_R2
open Filter Asymptotics Erdos1109
open scoped Pointwise

def H1 : Prop := ∀ A : Finset ℕ, ∃ B ⊆ A, (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
    a ≠ b → c ≠ d → a + b = c + d → a = c ∨ a = d) ∧ A.card ≤ B.card ^ 3

/-- Force a square divisor on a weak Sidon set of polynomial size. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
  ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
    a ≠ b → c ≠ d → a + b = c + d → a = c ∨ a = d) →
    (N : ℝ) ^ δ < B.card → ∃ x ∈ B, ∃ y ∈ B, ¬ Squarefree (x + y)

theorem extraction : H1 := by
  classical
  intro A
  let S := A.powerset.filter (fun B => (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
    a ≠ b → c ≠ d → a + b = c + d → a = c ∨ a = d))
  have hn : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨B, hB, hm⟩ := Finset.exists_max_image S Finset.card hn
  obtain ⟨hb, hw⟩ := Finset.mem_filter.mp hB
  have sub := Finset.mem_powerset.mp hb
  refine ⟨B, sub, hw, ?_⟩
  let T := (B ×ˢ B ×ˢ B).image (fun t => t.1 + t.2.1 - t.2.2)
  have cover : A ⊆ T := by
    intro x hx
    by_cases h : x ∈ B
    · exact Finset.mem_image.mpr ⟨(x,x,x), by simp [h], by simp⟩
    by_contra hout
    have avoid : ∀ u ∈ B, ∀ v ∈ B, ∀ w ∈ B, x + w ≠ u + v := by
      intro u hu v hv w hw' he
      exact hout (Finset.mem_image.mpr ⟨(u,v,w), by simp [hu,hv,hw'], by
        change u + v - w = x
        omega⟩)
    have hi : (∀ a ∈ insert x B, ∀ b ∈ insert x B, ∀ c ∈ insert x B, ∀ d ∈ insert x B,
    a ≠ b → c ≠ d → a + b = c + d → a = c ∨ a = d) := by
      intro a ha b hb' c hc d hd hab hcd he
      simp only [Finset.mem_insert] at ha hb' hc hd
      grind
    have hl := hm (insert x B) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx sub), hi⟩)
    simp [Finset.card_insert_of_notMem h] at hl
  refine (Finset.card_le_card cover).trans (Finset.card_image_le.trans ?_)
  simp only [Finset.card_product]
  exact le_of_eq (by ring)

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R1.H2 := by
  intro extract force ε hε _
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [force (ε / 3) (by positivity)] with N hN
  let s := {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ n ∈ A + A, Squarefree n) ∧ A.card = k}
  have ne : s.Nonempty := ⟨0, ∅, by simp⟩
  have bd : BddAbove s := by
    refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro k ⟨A, ha, _, rfl⟩
    exact Finset.card_le_card ha
  have hf : f N ∈ s := Nat.sSup_mem ne bd
  obtain ⟨A, ha, hs, he⟩ := hf
  obtain ⟨B, hb, hw, hc⟩ := extract A
  have small : (B.card : ℝ) ≤ (N : ℝ) ^ (ε / 3) := by
    by_contra! h
    obtain ⟨x, hx, y, hy, bad⟩ := hN B (hb.trans ha) hw h
    exact bad (hs _ (Finset.mem_add.mpr ⟨x, hb hx, y, hb hy, rfl⟩))
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (f N : ℝ)), one_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ ε), ← he]
  calc
    _ ≤ (B.card : ℝ) ^ 3 := by exact_mod_cast hc
    _ ≤ ((N : ℝ) ^ (ε / 3)) ^ 3 := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (N : ℝ))]
      congr 1
      push_cast
      ring

end OMA.R_Erdos1109_erdos_1109_R1_H2_R2
