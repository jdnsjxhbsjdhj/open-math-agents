import OMAStatements.S_mo_83686
import Mathlib

open OMA.S_mo_83686

theorem OMA.solution : type_of% @OMA.S_mo_83686.main := by
  constructor
  · intro k G V W _ _ _ _ _ _ _ _ _ _ _ f hfeq
    refine ⟨?_, ?_, ?_⟩
    · intro g v hv
      change f (g • v) = 0
      rw [hfeq g v, show f v = 0 from hv, smul_zero]
    · rintro g _ ⟨v, rfl⟩
      exact ⟨g • v, hfeq g v⟩
    · intro hcard
      have hmem : ∀ v : V, reynolds k G V v ∈ invSub k G V := by
        intro v h
        unfold reynolds
        rw [smul_comm, Finset.smul_sum]
        congr 1
        calc ∑ g : G, h • (g • v)
            = ∑ g : G, (h * g) • v := Finset.sum_congr rfl fun g _ => (mul_smul h g v).symm
          _ = ∑ g : G, g • v := Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • v)
      have hfix : ∀ v : V, v ∈ invSub k G V → reynolds k G V v = v := by
        intro v hv
        unfold reynolds
        have hsum : ∑ g : G, g • v = ∑ _ : G, v := Finset.sum_congr rfl fun g _ => hv g
        rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
          smul_smul, inv_mul_cancel₀ hcard, one_smul]
      have hcomm : ∀ v : V, f (reynolds k G V v) = reynolds k G W (f v) := by
        intro v
        unfold reynolds
        rw [map_smul, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun g _ => hfeq g v
      refine ⟨hmem, hfix, fun v => hfix _ (hmem v), hcomm, fun hsurj w hw => ?_⟩
      obtain ⟨v0, rfl⟩ := hsurj w
      refine ⟨reynolds k G V v0, hmem v0, ?_⟩
      rw [hcomm v0]
      have hfixW : reynolds k G W (f v0) = f v0 := by
        unfold reynolds
        have hsum : ∑ g : G, g • f v0 = ∑ _ : G, f v0 := Finset.sum_congr rfl fun g _ => hw g
        rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
          smul_smul, inv_mul_cancel₀ hcard, one_smul]
      exact hfixW
  · refine ⟨?_, ?_, ?_⟩
    · intro g p
      by_cases hg : g = 1
      · simp [swapAct, hg]
      · simp [swapAct, zmod2Sum, hg, add_comm]
    · intro w
      exact ⟨(w, 0), by simp [zmod2Sum]⟩
    · intro h
      obtain ⟨⟨a, b⟩, hfix, hsum⟩ := h 1
      have hsw := hfix (Multiplicative.ofAdd (1 : ZMod 2))
      have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      simp only [swapAct, hne, ↓reduceIte] at hsw
      have hab : b = a := congrArg Prod.fst hsw
      change a + b = 1 at hsum
      rw [hab] at hsum
      have haa : a + a = 0 := CharTwo.add_self_eq_zero a
      rw [haa] at hsum
      exact zero_ne_one hsum
