import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1

namespace OMA.R_Erdos44_erdos_44_R1_H2_R1_H2_R1
open Finset

/-- Each positive difference up to t has at most one lower endpoint. -/
def H1 : Prop := ∀ (S : Finset ℕ) (t : ℕ), IsSidon (S : Set ℕ) →
  ∃ D : Finset ℕ, D.card ≤ t ∧ ∀ a ∈ S, ∀ c ∈ S, a < c → c ≤ a + t → a ∈ D

/-- Sparse restricted sumset intersection on the tail above t. -/
def H2 : Prop := ∀ (A : Finset ℕ) (t : ℕ), 0 ∉ A → 3 ≤ A.card →
  (∀ a ∈ A, a < t) → IsSidon ((insert t A : Finset ℕ) : Set ℕ) →
  (∀ δ : ℝ, 0 < δ → ∀ L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
    S ⊆ Icc 1 M ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧ (1 - δ) * Real.sqrt M ≤ S.card) →
  ∀ n : ℕ, 1 ≤ n → ∀ K : ℕ, ∃ k ≥ K, ∃ S E : Finset ℕ,
    S ⊆ Icc 1 (k^2) ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧
    n * k ≤ n * S.card + k ∧ n * E.card ≤ k ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t < b → t < c → t + a = b + c → a ∈ E

theorem main : H1 → H2 → OMA.R_Erdos44_erdos_44_R1_H2_R1.H2 := by
  intro h₁ h₂ A t hz hc hlt hi he m hm L
  obtain ⟨k, hk, S, E, hs, ha, hsid, hd, hec, hex⟩ :=
    h₂ A t hz hc hlt hi he (4*m) (by omega) (L + 4*m*(3*t+1))
  obtain ⟨D, hD, hdiff⟩ := h₁ S t hsid
  let B := range (2*t+1) ∪ D ∪ E
  let T := S \ (B \ A)
  have sub : T ⊆ S := sdiff_subset
  have keep : A ⊆ T := fun a h => mem_sdiff.mpr ⟨ha h, fun h' => (mem_sdiff.mp h').2 h⟩
  have clean : ∀ a ∈ T, a ∉ A → a ∉ B :=
    fun a h hn hb => (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨hb, hn⟩)
  have tail : ∀ a ∈ T, a ∉ A → 2*t < a := by
    intro a h hn
    by_contra! hle
    exact clean a h hn (mem_union.mpr (.inl (mem_union.mpr (.inl (mem_range.mpr (by omega))))))
  refine ⟨k^2, le_trans (show L ≤ k by omega) (Nat.le_self_pow (by decide : 2 ≠ 0) k), T, sub.trans hs, keep, ?_, ?_, ?_⟩
  · intro a h b h' c h'' d h'''
    exact hsid a (sub h) b (sub h') c (sub h'') d (sub h''')
  · have hb : B.card ≤ 3*t+1 + E.card := by
      have hu := card_union_le (range (2*t+1)) D
      rw [card_range] at hu
      exact (card_union_le _ _).trans (by omega)
    have count : S.card ≤ T.card + (3*t+1 + E.card) := by
      have h : S.card ≤ T.card + (B \ A).card := card_le_card_sdiff_add_card
      exact h.trans (Nat.add_le_add_left ((card_le_card sdiff_subset).trans hb) _)
    have bound : (m-1)*k ≤ m*T.card := by
      rw [Nat.sub_mul, one_mul, Nat.sub_le_iff_le_add]
      have hmul := Nat.mul_le_mul_left (4*m) count
      simp only [Nat.mul_add] at hmul
      have hcost : 4*m*(3*t+1) ≤ k := by omega
      rw [Nat.mul_add] at hcost
      nlinarith only [hmul, hd, hec, hcost]
    rw [← mul_pow]
    exact Nat.pow_le_pow_left bound _
  · intro a xa b xb c xc eq
    by_cases aa : a ∈ A
    · have al := hlt a aa
      by_cases ab : b ∈ A
      · by_cases ac : c ∈ A
        · have h := hi t (mem_insert_self t A) b (mem_insert_of_mem ab)
            a (mem_insert_of_mem aa) c (mem_insert_of_mem ac) eq
          have := hlt b ab
          have := hlt c ac
          rcases h with h | h <;> omega
        · have := tail c xc ac
          omega
      · have := tail b xb ab
        omega
    · have out := clean a xa aa
      have nd : a ∉ D := fun h => out (mem_union.mpr (.inl (mem_union.mpr (.inr h))))
      have bl : t < b := by
        by_cases h : b ∈ A
        · have := hlt b h
          exact (nd (hdiff a (sub xa) c (sub xc) (by omega) (by omega))).elim
        have := tail b xb h; omega
      have cl : t < c := by
        by_cases h : c ∈ A
        · have := hlt c h
          exact (nd (hdiff a (sub xa) b (sub xb) (by omega) (by omega))).elim
        have := tail c xc h; omega
      exact out (mem_union.mpr (.inr (hex a (sub xa) b (sub xb) c (sub xc) bl cl eq)))

end OMA.R_Erdos44_erdos_44_R1_H2_R1_H2_R1
