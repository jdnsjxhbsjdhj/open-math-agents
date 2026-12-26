import OMAStatements.S_mo_496956
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_496956

noncomputable def F (c n1 n2 : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.range (n2 + 1).toNat).sigma
    (fun j : ℕ => Finset.range (n1 + c * (j : ℤ) + 1).toNat)).image
    (fun p => ((p.2 : ℤ), (p.1 : ℤ)))

lemma mem_F (c n1 n2 : ℤ) (m : ℤ × ℤ) :
    m ∈ F c n1 n2 ↔ 0 ≤ m.1 ∧ 0 ≤ m.2 ∧ m.1 ≤ n1 + c * m.2 ∧ m.2 ≤ n2 := by
  obtain ⟨a, b⟩ := m
  simp only [F, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j, i⟩, ⟨h1, h2⟩, rfl, rfl⟩
    dsimp only at *
    refine ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    lift a to ℕ using h1
    lift b to ℕ using h2
    refine ⟨⟨b, a⟩, ⟨?_, ?_⟩, rfl, rfl⟩
    · dsimp only at *; omega
    · dsimp only at *; omega

lemma card_F (c n1 n2 : ℤ) :
    (F c n1 n2).card = ∑ j ∈ Finset.range (n2 + 1).toNat, (n1 + c * (j : ℤ) + 1).toNat := by
  rw [F, Finset.card_image_of_injective, Finset.card_sigma]
  · simp
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

lemma H0_eq (k : Type) [Field k] (c n1 n2 : ℤ) :
    H0 k c n1 n2 = Finsupp.supported k k (F c n1 n2 : Set (ℤ × ℤ)) := by
  rw [H0, ← Finsupp.supported_inter, ← Finsupp.supported_inter, ← Finsupp.supported_inter]
  congr 1
  ext m
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_coe, mem_F]
  tauto

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_496956.main := by
  intro k _ c n1 n2 hc
  rw [H0_eq]
  constructor
  · rw [(Finsupp.supportedEquivFinsupp (M := k) (R := k)
      (F c n1 n2 : Set (ℤ × ℤ))).finrank_eq, Module.finrank_finsupp_self, ← card_F]
    simp
  · rw [Submodule.ne_bot_iff]
    constructor
    · rintro ⟨x, hx, hx0⟩
      obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hx0
      have h := (mem_F c n1 n2 m).mp ((Finsupp.mem_supported k x).mp hx hm)
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨by omega, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Finsupp.single (0, n2) 1, ?_, by simp⟩
      apply Finsupp.single_mem_supported
      exact (mem_F c n1 n2 (0, n2)).mpr ⟨le_refl _, h1, h2, le_refl _⟩
