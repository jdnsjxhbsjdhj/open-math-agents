import OMAReductions.R_oeis_a397903_R1_H1_R1

-- Credit: @qwe75983

/-!
# Prime triples up to 300

Filter the bounded range once, then certify one set per remaining prime.
-/

namespace PrimeTriples

set_option maxRecDepth 2048 in
theorem filtered :
    ∀ p : Fin 301, p.val.Prime → 23 < p.val → p.val % 3 = 1 → ¬ (p.val - 2).Prime →
      p.val ∈ ([37,67,79,97,127,157,163,211,223,277] : List ℕ) := by
  decide +kernel

theorem triple (p : ℕ) (hle : p ≤ 300) (hp : p.Prime) (h : 23 < p)
    (hr : p % 3 = 1) (hc : ¬ (p-2).Prime) :
    ∃ s : Finset ℕ, s.card=3 ∧ s.sum id=p ∧
      ∀ q ∈ s, (q.Prime ∧ q ≠ 11 ∧ q ≠ 13 ∧ q ≠ 23) ∧ 2 < q := by
  have hm : p ∈ ([37,67,79,97,127,157,163,211,223,277] : List ℕ) :=
    filtered ⟨p,by omega⟩ hp h hr hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨{3,5,29}, by decide +kernel⟩
  · exact ⟨{3,5,59}, by decide +kernel⟩
  · exact ⟨{3,5,71}, by decide +kernel⟩
  · exact ⟨{3,5,89}, by decide +kernel⟩
  · exact ⟨{3,17,107}, by decide +kernel⟩
  · exact ⟨{3,5,149}, by decide +kernel⟩
  · exact ⟨{3,29,131}, by decide +kernel⟩
  · exact ⟨{3,17,191}, by decide +kernel⟩
  · exact ⟨{3,29,191}, by decide +kernel⟩
  · exact ⟨{3,5,269}, by decide +kernel⟩

end PrimeTriples

theorem OMA.solution : OMA.R_oeis_a397903_R1_H1_R1.H1 :=
  PrimeTriples.triple
