import OMAStatements.S_arxiv_2105_11704
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2105_11704

lemma mem_basis (a b : ℤ) (h0 : 0 ≤ a) (h1 : a ≤ 2 * b) (h2 : b ≤ 2) :
    ((a, b, 1) : ℤ × ℤ × ℤ) ∈ hilbertBasis := by
  have hb : 0 ≤ b := by omega
  have ha : a ≤ 4 := by omega
  interval_cases b <;> interval_cases a <;> first | omega | simp [hilbertBasis]

lemma basis_sub {v : ℤ × ℤ × ℤ} (h : v ∈ hilbertBasis) : v ∈ conePoints ∧ v.2.2 = 1 := by
  simp only [hilbertBasis, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [conePoints]

lemma gen (n : ℕ) : ∀ a b : ℤ, 0 ≤ a → a ≤ 2 * b → b ≤ 2 * (n : ℤ) →
    ((a, b, (n : ℤ)) : ℤ × ℤ × ℤ) ∈ AddSubmonoid.closure hilbertBasis := by
  induction n with
  | zero =>
    intro a b h0 h1 h2
    have hb : b = 0 := by push_cast at h2; omega
    have ha : a = 0 := by omega
    subst hb; subst ha
    exact AddSubmonoid.zero_mem _
  | succ n ih =>
    intro a b h0 h1 h2
    push_cast at h2
    have e : ((a, b, ((n + 1 : ℕ) : ℤ)) : ℤ × ℤ × ℤ) =
        (a - min a (2 * min b 2), b - min b 2, (n : ℤ)) + (min a (2 * min b 2), min b 2, 1) := by
      ext <;> simp
    rw [e]
    exact AddSubmonoid.add_mem _ (ih _ _ (by omega) (by omega) (by omega))
      (AddSubmonoid.subset_closure (mem_basis _ _ (by omega) (by omega) (by omega)))

lemma zero_of {v : ℤ × ℤ × ℤ} (h : v ∈ conePoints) (h0 : v.2.2 = 0) : v = 0 := by
  obtain ⟨a, b, c⟩ := v
  simp only [conePoints, Set.mem_setOf_eq] at h h0
  ext <;> simp <;> omega

lemma cone_add {x y : ℤ × ℤ × ℤ} (hx : x ∈ conePoints) (hy : y ∈ conePoints) :
    x + y ∈ conePoints := by
  simp only [conePoints, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at *
  omega

lemma ind {S : Set (ℤ × ℤ × ℤ)} (hS : S ⊆ conePoints) {v : ℤ × ℤ × ℤ}
    (hv : v ∈ AddSubmonoid.closure S) : v ∈ conePoints ∧ (v.2.2 = 1 → v ∈ S) := by
  induction hv using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨hS hx, fun _ => hx⟩
  | zero => simp [conePoints]
  | add x y _ _ hx hy =>
    refine ⟨cone_add hx.1 hy.1, fun h => ?_⟩
    have h1 := hx.1
    have h2 := hy.1
    simp only [conePoints, Set.mem_setOf_eq] at h1 h2
    simp only [Prod.snd_add] at h
    rcases (by omega : x.2.2 = 0 ∨ y.2.2 = 0) with h0 | h0
    · rw [zero_of hx.1 h0, zero_add]
      exact hy.2 (by omega)
    · rw [zero_of hy.1 h0, add_zero]
      exact hx.2 (by omega)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_11704.main := by
  refine ⟨Set.Subset.antisymm (fun v hv => (ind (fun x hx => (basis_sub hx).1) hv).1) ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2
    lift c to ℕ using (by omega)
    exact gen c a b h0 h1 h2
  · intro S hS h x hx
    have hc := basis_sub hx
    rw [← h] at hc
    exact (ind hS hc.1).2 hc.2
