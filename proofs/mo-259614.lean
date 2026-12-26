import OMAStatements.S_mo_259614
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_259614

lemma genus (d : ℕ) : 2 * fermatGenus d = (d - 1) * (d - 2) := by
  unfold fermatGenus
  apply Nat.mul_div_cancel'
  rcases d with _ | _ | n
  · simp
  · simp
  · have h := (Nat.even_mul_succ_self n).two_dvd
    simpa [mul_comm] using h

lemma memT (d a b c : ℕ) : (a, b, c) ∈ fermatTriples d ↔
    (0 < a ∧ a < d) ∧ (0 < b ∧ b < d) ∧ (0 < c ∧ c < d) ∧
      (a + b + c = d ∨ a + b + c = 2 * d) := by
  simp only [fermatTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨ha, hb, hc⟩, k, hk⟩
    refine ⟨ha, hb, hc, ?_⟩
    have h1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    have h2 : k < 3 := by
      by_contra h
      have : d * 3 ≤ d * k := Nat.mul_le_mul_left d (by omega)
      omega
    interval_cases k <;> omega
  · rintro ⟨ha, hb, hc, h | h⟩
    · exact ⟨⟨ha, hb, hc⟩, by rw [h]⟩
    · exact ⟨⟨ha, hb, hc⟩, by rw [h]; exact Dvd.intro_left 2 rfl⟩

lemma mem10 (d a b c : ℕ) : (a, b, c) ∈ fermatH10 d ↔
    (a, b, c) ∈ fermatTriples d ∧ a + b + c = d := by
  simp [fermatH10]

lemma mem01 (d a b c : ℕ) : (a, b, c) ∈ fermatH01 d ↔
    (a, b, c) ∈ fermatTriples d ∧ a + b + c = 2 * d := by
  simp [fermatH01]

lemma cardT (d : ℕ) : (fermatTriples d).card = (d - 1) * (d - 2) := by
  have h : (fermatTriples d).card = (Finset.Ioo 0 d).offDiag.card := by
    refine Finset.card_bij' (fun t _ => (t.1, d - t.2.1))
      (fun p _ => (p.1, d - p.2, if p.1 < p.2 then p.2 - p.1 else d + p.2 - p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ h
      rw [memT] at h
      simp only [Finset.mem_offDiag, Finset.mem_Ioo]
      omega
    · rintro ⟨a, e⟩ h
      simp only [Finset.mem_offDiag, Finset.mem_Ioo] at h
      rw [memT]
      dsimp only
      split_ifs <;> omega
    · rintro ⟨a, b, c⟩ h
      rw [memT] at h
      simp only [Prod.mk.injEq, true_and]
      split_ifs <;> omega
    · rintro ⟨a, e⟩ h
      simp only [Finset.mem_offDiag, Finset.mem_Ioo] at h
      simp only [Prod.mk.injEq, true_and]
      omega
  rw [h, Finset.offDiag_card, Nat.card_Ioo, Nat.sub_zero, ← Nat.mul_sub_one]
  rfl

lemma disj (d : ℕ) (hd : 1 ≤ d) : Disjoint (fermatH10 d) (fermatH01 d) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b, c⟩ h h'
  rw [mem10] at h
  rw [mem01] at h'
  omega

lemma union (d : ℕ) : fermatH10 d ∪ fermatH01 d = fermatTriples d := by
  ext ⟨a, b, c⟩
  rw [Finset.mem_union, mem10, mem01, memT]
  tauto

lemma cardEq (d : ℕ) : (fermatH10 d).card = (fermatH01 d).card := by
  refine Finset.card_bij' (fun t _ => (d - t.1, d - t.2.1, d - t.2.2))
    (fun t _ => (d - t.1, d - t.2.1, d - t.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    rw [mem10, memT] at h
    rw [mem01, memT]
    dsimp only
    omega
  · rintro ⟨a, b, c⟩ h
    rw [mem01, memT] at h
    rw [mem10, memT]
    dsimp only
    omega
  · rintro ⟨a, b, c⟩ h
    rw [mem10, memT] at h
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨a, b, c⟩ h
    rw [mem01, memT] at h
    simp only [Prod.mk.injEq]
    omega

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_259614.main := by
  refine ⟨fun d hd => ⟨genus d, ?_⟩, by decide, fun d hd =>
    ⟨cardT d, disj d hd, union d, cardEq d, ?_⟩, ?_⟩
  · have h := genus d
    rcases d with _ | _ | n
    · omega
    · norm_num at h ⊢
      simp [h]
    · have h' : 2 * (OMA.S_mo_259614.fermatGenus (n + 1 + 1) : ℤ) = (n + 1) * n := by
        exact_mod_cast h
      rw [h']
      push_cast
      ring
  · have h1 := Finset.card_union_of_disjoint (disj d hd)
    rw [union, cardT, ← cardEq] at h1
    have h2 := genus d
    omega
  · intro d u v x y z hu hv h
    rw [mul_pow, mul_pow, hu, hv, one_mul, one_mul, h]
