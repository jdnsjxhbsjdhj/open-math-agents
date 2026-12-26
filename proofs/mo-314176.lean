import OMAStatements.S_mo_314176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314176.main := by
  constructor
  · intro α β hfinβ f B hfib
    classical
    let _ : Fintype β := Fintype.ofFinite β
    let e : α ≃ Σ b : β, {a : α // f a = b} :=
      { toFun := fun a ↦ ⟨f a, ⟨a, rfl⟩⟩
        invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨b, ⟨a, ha⟩⟩ ↦ by subst ha; rfl }
    have : ∀ b : β, Finite {a : α // f a = b} := fun b ↦ (hfib b).1
    have hfinα : Finite α := Finite.of_equiv _ e.symm
    refine ⟨hfinα, ?_⟩
    let _ : ∀ b : β, Fintype {a : α // f a = b} := fun b ↦ Fintype.ofFinite _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
      Nat.card_eq_fintype_card]
    calc ∑ b : β, Fintype.card {a : α // f a = b}
        ≤ ∑ _b : β, B := Finset.sum_le_sum fun b _ ↦ by
            rw [← Nat.card_eq_fintype_card]; exact (hfib b).2
      _ = Fintype.card β * B := by simp
      _ = B * Fintype.card β := mul_comm _ _
  · intro g g' d r e hg hd he hrh
    have hram_nn : 0 ≤ ∑ i : Fin r, ((e i : ℤ) - 1) :=
      Finset.sum_nonneg fun i _ ↦ by have := he i; omega
    have hbase : 2 * (g : ℤ) - 2 ≤ (d : ℤ) * (2 * (g : ℤ) - 2) := by
      have : (1 : ℤ) ≤ d := by exact_mod_cast hd
      have : 0 ≤ 2 * (g : ℤ) - 2 := by omega
      nlinarith
    refine ⟨by omega, fun hstrict ↦ ?_⟩
    rcases hstrict with hd2 | ⟨i₀, hi₀⟩
    · have : (2 : ℤ) ≤ d := by exact_mod_cast hd2
      have : 2 ≤ 2 * (g : ℤ) - 2 := by omega
      nlinarith
    · have h1 : (1 : ℤ) ≤ (e i₀ : ℤ) - 1 := by omega
      have hpos : (1 : ℤ) ≤ ∑ i : Fin r, ((e i : ℤ) - 1) := by
        calc (1 : ℤ) ≤ (e i₀ : ℤ) - 1 := h1
          _ ≤ ∑ i : Fin r, ((e i : ℤ) - 1) :=
              Finset.single_le_sum (f := fun i : Fin r ↦ (e i : ℤ) - 1) (fun i _ ↦ by have := he i; omega) (Finset.mem_univ i₀)
      omega
