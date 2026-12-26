import OMAStatements.S_e_dyn_matching

-- Four structural bounds from the statement by @kent234535.
-- These bounds by themselves do not supply an update-time algorithm.
open OMA.S_e_dyn_matching

namespace MatchingBounds

theorem size (m : List Edge) : (coveredVertices m).length = 2 * m.length := by
  induction m with
  | nil => rfl
  | cons e es ih =>
    change (e.1 :: e.2 :: coveredVertices es).length = _
    simp only [List.length_cons, ih]
    omega

theorem included {e : Edge} {es : List Edge} (h : e ∈ es) :
    e.1 ∈ coveredVertices es ∧ e.2 ∈ coveredVertices es := by
  constructor
  · exact List.mem_flatMap.mpr ⟨e, h, by simp⟩
  · exact List.mem_flatMap.mpr ⟨e, h, by simp⟩

-- Charge a covered endpoint to the first edge. Disjointness allows us
-- to remove it from the available list without losing any later edge.
theorem charge (es : List Edge) (vs : List Nat) (hd : isDisjointPairs es)
    (hh : ∀ e ∈ es, e.1 ∈ vs ∨ e.2 ∈ vs) : es.length ≤ vs.length := by
  induction es generalizing vs with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    obtain ⟨_, h₁, h₂, ht⟩ := hd
    obtain ⟨v, hv, hn⟩ : ∃ v ∈ vs, v ∉ coveredVertices es := by
      rcases hh e (by simp) with h | h
      · exact ⟨_, h, h₁⟩
      · exact ⟨_, h, h₂⟩
    have hle := ih (vs.erase v) ht (by
      intro f hf
      have h := included hf
      have h₃ : f.1 ≠ v := fun he => hn (he ▸ h.1)
      have h₄ : f.2 ≠ v := fun he => hn (he ▸ h.2)
      rw [List.mem_erase_of_ne h₃, List.mem_erase_of_ne h₄]
      exact hh f (List.mem_cons_of_mem _ hf))
    rw [List.length_erase_of_mem hv] at hle
    have hp : 0 < vs.length := List.length_pos_of_mem hv
    rw [List.length_cons]
    omega

theorem components (k : Nat) (cs : List (Nat × Nat))
    (h : ∀ p ∈ cs, k * p.2 ≤ (k + 1) * p.1) :
    k * sumSnd cs ≤ (k + 1) * sumFst cs := by
  induction cs with
  | nil => simp [sumFst, sumSnd]
  | cons p ps ih =>
    change k * (p.2 + sumSnd ps) ≤ (k + 1) * (p.1 + sumFst ps)
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (h p (by simp)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

end MatchingBounds

theorem OMA.solution : type_of% @OMA.S_e_dyn_matching.main := by
  refine ⟨MatchingBounds.size, ?_, MatchingBounds.components, ?_⟩
  · intro m ms hd hh
    rw [← MatchingBounds.size m]
    exact MatchingBounds.charge ms (coveredVertices m) hd hh
  · intro num den m ms δ m' ms' h h₁ h₂
    have h₃ := Nat.mul_le_mul_left den h₁
    have h₄ := Nat.mul_le_mul_left num h₂
    rw [Nat.mul_add] at h₃ h₄
    rw [Nat.add_mul]
    omega
