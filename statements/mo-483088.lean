import Mathlib

namespace OMA.S_mo_483088

/- Rank-dependent uniformization for closed sections in Baire space. A deterministic least-digit recursion produces one selector on ranks, including a default for empty sections. Closedness is expressed by finite prefix approximation. This special case does not settle arbitrary sections under determinacy. Lean uses classical logic. -/
abbrev SeqN := ℕ → ℕ

def ExtendsTo (P : SeqN → Prop) (s : SeqN) (n : ℕ) :=
  ∃ y, P y ∧ ∀ i < n, y i = s i

noncomputable def advance (P : SeqN → Prop) (n : ℕ) (s : SeqN) : SeqN := by
  classical
  let Q := fun d : ℕ => ExtendsTo P (Function.update s n d) (n+1)
  exact Function.update s n (if h : ∃ d, Q d then Nat.find h else 0)

theorem main : ∀ (I : Type) (rank : SeqN → I) (A : I → SeqN → Prop),
    (∀ r y, (∀ n, ExtendsTo (A r) y n) → A r y) →
    ∃ f : I → SeqN, ∀ x, (∃ y, A (rank x) y) → A (rank x) (f (rank x)) := by sorry

end OMA.S_mo_483088
