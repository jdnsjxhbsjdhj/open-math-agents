import Mathlib

namespace OMA.S_mo_339599

/-- Normalized integral 2-cocycles on the standard n-simplex. -/
def K (n : ℕ) : AddSubgroup (Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ) where
  carrier := {c | (∀ i j k, ¬(i < j ∧ j < k) → c i j k = 0) ∧
    ∀ i j k l, i < j → j < k → k < l → c j k l - c i k l + c i j l - c i j k = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i j k h => by simp [ha.1 i j k h, hb.1 i j k h], fun i j k l h1 h2 h3 => ?_⟩
    have x := ha.2 i j k l h1 h2 h3
    have y := hb.2 i j k l h1 h2 h3
    simp only [Pi.add_apply]; omega
  neg_mem' := by
    intro a ha
    refine ⟨fun i j k h => by simp [ha.1 i j k h], fun i j k l h1 h2 h3 => ?_⟩
    have x := ha.2 i j k l h1 h2 h3
    simp only [Pi.neg_apply]; omega

/-- The simplicial operator induced by a monotone map of simplices. -/
def pull {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (c : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ) :
    Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℤ :=
  fun i j k => if i < j ∧ j < k then c (θ i) (θ j) (θ k) else 0

/-- The i-th face map. -/
def face {m : ℕ} (i : Fin (m + 2)) : Fin (m + 1) →o Fin (m + 2) :=
  (Fin.succAboveOrderEmb i).toOrderHom

theorem main : (∀ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)), ∀ c ∈ K n, pull θ c ∈ K m) ∧
    (∀ n, ∀ c ∈ K n, pull OrderHom.id c = c) ∧
    (∀ (l m n : ℕ) (η : Fin (l + 1) →o Fin (m + 1)) (θ : Fin (m + 1) →o Fin (n + 1)), ∀ c ∈ K n,
      pull (θ.comp η) c = pull η (pull θ c)) ∧
    (∀ n, Nonempty (K n ≃+ ({p : Fin n × Fin n // p.1 < p.2} → ℤ))) ∧
    (∀ m, m + 1 ≠ 2 → ∀ c ∈ K (m + 1), (∀ i : Fin (m + 2), i ≠ 0 → pull (face i) c = 0) → c = 0) ∧
    (∀ c ∈ K 2, ∀ i : Fin 3, pull (face i) c = 0) ∧
    Nonempty (K 2 ≃+ ℤ) := by
  sorry

end OMA.S_mo_339599
