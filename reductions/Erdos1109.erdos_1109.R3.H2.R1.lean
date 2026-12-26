import OMAReductions.R_Erdos1109_erdos_1109_R3

/-!
It suffices to find a prime square dividing a sum in a large Sidon set.
We write the Sidon condition by sorting the two pairs. In a collision of distinct
pairs their larger entries must differ, so we can arrange that b < d.

Greedy selection in increasing order gives a Sidon subset B with A ⊆ B + B - B.
The resulting cubic loss only multiplies the exponent in the finite problem by three.
-/

namespace OMA.R_Erdos1109_erdos_1109_R3_H2_R1
open Filter Asymptotics Erdos1109
open scoped Pointwise

/-- Extract a Sidon subset with at least the cube root of the original size. -/
def H1 : Prop := ∀ A : Finset ℕ, ∃ B : Finset ℕ, B ⊆ A ∧ A.card ≤ B.card ^ 3 ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a ≤ b → c ≤ d → b < d → a + b ≠ c + d

/-- The remaining prime-square problem, restricted to sets with distinct unordered sums. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ,
    B ⊆ Finset.Icc 1 N →
    (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a ≤ b → c ≤ d → b < d → a + b ≠ c + d) →
    N < B.card ^ k → ∃ a ∈ B, ∃ b ∈ B, ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ a + b

/-- Each skipped element x has a certificate a + b = c + x among earlier choices. -/
lemma greedy_cover (A : Finset ℕ) : ∃ B : Finset ℕ, B ⊆ A ∧
    (∀ x ∈ A, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a + b = c + x) ∧
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a ≤ b → c ≤ d → b < d → a + b ≠ c + d := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp⟩
  | insert x A hx ih =>
    obtain ⟨B, hBA, hcov, hsid⟩ := ih
    by_cases h : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a + b = c + x
    · refine ⟨B, hBA.trans (Finset.subset_insert x A), ?_, hsid⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h
      · exact hcov y hy
    refine ⟨insert x B, Finset.insert_subset_insert x hBA, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨y, by simp, y, by simp, y, by simp, rfl⟩
      · obtain ⟨a, ha, b, hb, c, hc, he⟩ := hcov y hy
        exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb,
          c, Finset.mem_insert_of_mem hc, he⟩
    · intro a ha b hb c hc d hd hab hcd hbd he
      have hdx : d ≤ x := by
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact le_rfl
        · exact (hx d (hBA hd)).le
      have old : ∀ z ∈ insert x B, z < x → z ∈ B := by
        intro z hz hzlt
        exact (Finset.mem_insert.mp hz).resolve_left hzlt.ne
      have ha' := old a ha (by omega)
      have hb' := old b hb (by omega)
      have hc' := old c hc (by omega)
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact h ⟨a, ha', b, hb', c, hc', he⟩
      · exact hsid a ha' b hb' c hc' d hd hab hcd hbd he

theorem sidon_extraction : H1 := by
  intro A
  obtain ⟨B, hBA, hcov, hsid⟩ := greedy_cover A
  refine ⟨B, hBA, ?_, hsid⟩
  let g : ℕ × ℕ × ℕ → ℕ := fun t => t.1 + t.2.1 - t.2.2
  have hsub : A ⊆ (B ×ˢ (B ×ˢ B)).image g := by
    intro x hx
    obtain ⟨a, ha, b, hb, c, hc, he⟩ := hcov x hx
    refine Finset.mem_image.mpr ⟨(a, b, c), by simp [ha, hb, hc], ?_⟩
    change a + b - c = x
    omega
  calc
    A.card ≤ ((B ×ˢ (B ×ˢ B)).image g).card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ (B ×ˢ B)).card := Finset.card_image_le
    _ = B.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R3.H2 := by
  intro h₁ h₂ ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmε : 1 < ε * (m : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε.1).mp hm
  have hmpos : 0 < m := by
    exact_mod_cast (lt_trans (one_div_pos.mpr hε.1) hm)
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [h₂ (3 * m) (by omega), eventually_ge_atTop 1] with N hN hNpos
  simp only [Real.norm_eq_abs, Nat.abs_cast, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ε)]
  have hmemb : f N ∈ {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ n ∈ A + A, Squarefree n) ∧ A.card = k} := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, by simp⟩
    · refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro k ⟨A, ha, _, rfl⟩
      exact Finset.card_le_card ha
  obtain ⟨A, ha, hs, hk⟩ := hmemb
  obtain ⟨B, hBA, hcard, hsid⟩ := h₁ A
  have hB : B.card ^ (3 * m) ≤ N := by
    by_contra! h
    obtain ⟨a, ha', b, hb', p, hp, hd⟩ := hN B (hBA.trans ha) hsid h
    have hsf := hs (a + b) (Finset.add_mem_add (hBA ha') (hBA hb'))
    exact Nat.squarefree_iff_prime_squarefree.mp hsf p hp (by simpa [pow_two] using hd)
  have hf : (f N) ^ m ≤ N := by
    rw [← hk]
    rw [pow_mul] at hB
    exact (Nat.pow_le_pow_left hcard m).trans hB
  apply le_of_pow_le_pow_left₀ hmpos.ne' (Real.rpow_nonneg (Nat.cast_nonneg N) ε)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  calc
    (f N : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast hf
    _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hNpos) hmε.le

end OMA.R_Erdos1109_erdos_1109_R3_H2_R1
