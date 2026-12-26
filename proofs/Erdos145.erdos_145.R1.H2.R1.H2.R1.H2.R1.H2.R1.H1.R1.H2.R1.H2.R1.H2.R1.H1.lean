import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Congruence bound for dyadic coprime solutions to a * u^2 = b * v^2 + h:
for each fixed coprime pair (u, v), all solutions a lie in a single residue
class modulo v^2 inside [1, X / U^2], giving at most 1 + X / (U^2 * V^2)
solutions per pair (u, v). -/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1
open Finset
open scoped BigOperators

private lemma card_congr_Icc_le {A m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ}
    (hsub : S ⊆ Icc 1 A)
    (hdvd : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≤ a₂ → m ∣ a₂ - a₁) :
    S.card ≤ A / m + 1 := by
  by_cases hne : S.Nonempty
  · set a₀ := S.min' hne
    have ha₀_mem : a₀ ∈ S := Finset.min'_mem S hne
    let f : ℕ → ℕ := fun a => (a - a₀) / m
    have hinj : Set.InjOn f S := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hle₁ : a₀ ≤ a₁ := Finset.min'_le S a₁ ha₁
      have hle₂ : a₀ ≤ a₂ := Finset.min'_le S a₂ ha₂
      have hd₁ : m ∣ a₁ - a₀ := hdvd a₀ ha₀_mem a₁ ha₁ hle₁
      have hd₂ : m ∣ a₂ - a₀ := hdvd a₀ ha₀_mem a₂ ha₂ hle₂
      have h1 : a₁ - a₀ = m * f a₁ := (Nat.mul_div_cancel' hd₁).symm
      have h2 : a₂ - a₀ = m * f a₂ := (Nat.mul_div_cancel' hd₂).symm
      rw [heq] at h1
      omega
    have himg : S.image f ⊆ Icc 0 (A / m) := by
      intro y hy
      rcases mem_image.mp hy with ⟨a, ha, rfl⟩
      have ha_le : a ≤ A := (mem_Icc.mp (hsub ha)).2
      exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
    calc
      S.card = (S.image f).card := (card_image_iff.mpr hinj).symm
      _ ≤ (Icc 0 (A / m)).card := card_le_card himg
      _ = A / m + 1 := by rw [Nat.card_Icc, Nat.sub_zero]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty]
    exact Nat.zero_le _

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open Finset OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro X U V h hX hU hV hh
  dsimp only
  set UVbox := (Ico U (2 * U)) ×ˢ (Ico V (2 * V))
  set S := (((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ UVbox).filter fun t =>
    Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h
  have hpart : S.card = ∑ p ∈ UVbox, (S.filter fun t => t.2 = p).card := by
    rw [← card_biUnion]
    · congr 1
      ext t
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro ht
        have hmem := (mem_product.mp (mem_filter.mp ht).1).2
        exact ⟨t.2, hmem, ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩
        exact ht
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h₁ h₂
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hfib : ∀ p ∈ UVbox,
      ((S.filter fun t => t.2 = p).card : ℝ) ≤ 1 + (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2) := by
    intro p hp
    set F := S.filter fun t => t.2 = p
    set Aset := F.image fun t => t.1.1
    have hp_u : U ≤ p.1 := (mem_Ico.mp (mem_product.mp hp).1).1
    have hp_v : V ≤ p.2 := (mem_Ico.mp (mem_product.mp hp).2).1
    have hv_pos : 1 ≤ p.2 := le_trans hV hp_v
    have hv2_pos : 1 ≤ p.2 ^ 2 := by nlinarith
    have hinj : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.1.1) F := by
      intro t₁ ht₁ t₂ ht₂ haeq
      have hf₁ := mem_filter.mp ht₁
      have hf₂ := mem_filter.mp ht₂
      have hs₁ := (mem_filter.mp hf₁.1).2
      have hs₂ := (mem_filter.mp hf₂.1).2
      have h2eq : t₁.2 = t₂.2 := hf₁.2.trans hf₂.2.symm
      have heq₁ : t₁.1.1 * p.1 ^ 2 = t₁.1.2 * p.2 ^ 2 + h := by
        have := hs₁.2; rwa [hf₁.2] at this
      have heq₂ : t₂.1.1 * p.1 ^ 2 = t₂.1.2 * p.2 ^ 2 + h := by
        have := hs₂.2; rwa [hf₂.2] at this
      have hb_mul : t₁.1.2 * p.2 ^ 2 = t₂.1.2 * p.2 ^ 2 := by
        dsimp only at haeq
        rw [haeq] at heq₁; omega
      have hbeq : t₁.1.2 = t₂.1.2 := Nat.eq_of_mul_eq_mul_right (by omega) hb_mul
      rcases t₁ with ⟨⟨a₁, b₁⟩, q₁⟩
      rcases t₂ with ⟨⟨a₂, b₂⟩, q₂⟩
      simp only [Prod.mk.injEq] at haeq hbeq h2eq ⊢
      exact ⟨⟨haeq, hbeq⟩, h2eq⟩
    have hAsub : Aset ⊆ Icc 1 (X / U ^ 2) := by
      intro a ha
      rcases mem_image.mp ha with ⟨t, ht, rfl⟩
      have hmem := (mem_filter.mp (mem_filter.mp ht).1).1
      exact (mem_product.mp (mem_product.mp hmem).1).1
    have hAdvd : ∀ a₁ ∈ Aset, ∀ a₂ ∈ Aset, a₁ ≤ a₂ → p.2 ^ 2 ∣ a₂ - a₁ := by
      intro a₁ ha₁ a₂ ha₂ hle
      rcases mem_image.mp ha₁ with ⟨t₁, ht₁, rfl⟩
      rcases mem_image.mp ha₂ with ⟨t₂, ht₂, rfl⟩
      have hf₁ := mem_filter.mp ht₁
      have hf₂ := mem_filter.mp ht₂
      have hs₁ := (mem_filter.mp hf₁.1).2
      have hs₂ := (mem_filter.mp hf₂.1).2
      have hcop : Nat.Coprime p.1 p.2 := by have := hs₁.1; rwa [hf₁.2] at this
      have heq₁ : t₁.1.1 * p.1 ^ 2 = t₁.1.2 * p.2 ^ 2 + h := by
        have := hs₁.2; rwa [hf₁.2] at this
      have heq₂ : t₂.1.1 * p.1 ^ 2 = t₂.1.2 * p.2 ^ 2 + h := by
        have := hs₂.2; rwa [hf₂.2] at this
      have hsub_mul : (t₂.1.1 - t₁.1.1) * p.1 ^ 2 = (t₂.1.2 - t₁.1.2) * p.2 ^ 2 := by
        have h1 : t₁.1.1 * p.1 ^ 2 ≤ t₂.1.1 * p.1 ^ 2 := Nat.mul_le_mul_right _ hle
        have h2 : t₁.1.2 * p.2 ^ 2 ≤ t₂.1.2 * p.2 ^ 2 := by omega
        have h3 : t₁.1.2 ≤ t₂.1.2 := Nat.le_of_mul_le_mul_right h2 (by omega)
        rw [Nat.sub_mul, Nat.sub_mul]
        omega
      have hdvd_mul : p.2 ^ 2 ∣ (t₂.1.1 - t₁.1.1) * p.1 ^ 2 := by
        rw [hsub_mul]; exact dvd_mul_left _ _
      exact (hcop.symm.pow 2 2).dvd_of_dvd_mul_right hdvd_mul
    have hcard_nat : F.card ≤ (X / U ^ 2) / p.2 ^ 2 + 1 := by
      rw [← card_image_iff.mpr hinj]
      exact card_congr_Icc_le hv2_pos hAsub hAdvd
    have hdiv_nat : ((X / U ^ 2) / p.2 ^ 2) * (U ^ 2 * V ^ 2) ≤ X := by
      calc
        ((X / U ^ 2) / p.2 ^ 2) * (U ^ 2 * V ^ 2)
          ≤ ((X / U ^ 2) / p.2 ^ 2) * (U ^ 2 * p.2 ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_v 2))
        _ = (((X / U ^ 2) / p.2 ^ 2) * p.2 ^ 2) * U ^ 2 := by ring
        _ ≤ (X / U ^ 2) * U ^ 2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ X := Nat.div_mul_le_self X (U ^ 2)
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
    have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
    have hdiv_real : (((X / U ^ 2) / p.2 ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hdiv_nat
    have hcast : (F.card : ℝ) ≤ (((X / U ^ 2) / p.2 ^ 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_nat
    linarith
  have hUVcard : (UVbox.card : ℝ) = (U : ℝ) * V := by
    have hnat : UVbox.card = U * V := by
      dsimp [UVbox]
      rw [card_product, Nat.card_Ico, Nat.card_Ico,
        show 2 * U - U = U by omega, show 2 * V - V = V by omega]
    exact_mod_cast hnat
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  change (S.card : ℝ) ≤ (U : ℝ) * V + (X : ℝ) / ((U : ℝ) * V)
  calc
    (S.card : ℝ) = ∑ p ∈ UVbox, ((S.filter fun t => t.2 = p).card : ℝ) := by
      rw [hpart, Nat.cast_sum]
    _ ≤ ∑ _p ∈ UVbox, (1 + (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2)) := sum_le_sum hfib
    _ = (UVbox.card : ℝ) * (1 + (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2)) := by
      rw [sum_const, nsmul_eq_mul]
    _ = (U : ℝ) * V * (1 + (X : ℝ) / ((U : ℝ) ^ 2 * (V : ℝ) ^ 2)) := by rw [hUVcard]
    _ = (U : ℝ) * V + (X : ℝ) / ((U : ℝ) * V) := by
      field_simp [hUpos.ne', hVpos.ne']
