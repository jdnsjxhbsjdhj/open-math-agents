import Mathlib

/- Two-open descent for compatible sections in a tower of sets. Levelwise unique gluing and naturality yield unique gluing on the inverse limit. This handles the equalizer step only, without identifying formal K-theory with a limit or treating higher descent. -/
namespace OMA.S_mo_383526

theorem main :
    ∀ (A B C : ℕ → Type) (r : ∀ n, A n → B n) (s : ∀ n, A n → C n)
      (u : ∀ n, A (n+1) → A n) (v : ∀ n, B (n+1) → B n)
      (w : ∀ n, C (n+1) → C n),
      (∀ n a, r n (u n a) = v n (r (n+1) a)) →
      (∀ n a, s n (u n a) = w n (s (n+1) a)) →
      ∀ (b : ∀ n, B n) (c : ∀ n, C n),
      (∀ n, v n (b (n+1)) = b n) → (∀ n, w n (c (n+1)) = c n) →
      (∀ n, ∃! a, r n a = b n ∧ s n a = c n) →
      ∃! a : ∀ n, A n, ∀ n, u n (a (n+1)) = a n ∧ r n (a n) = b n ∧ s n (a n) = c n := by
  sorry

end OMA.S_mo_383526
