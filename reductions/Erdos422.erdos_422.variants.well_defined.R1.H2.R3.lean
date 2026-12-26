import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1

/-!
A positive endpoint forces every preceding guard to have succeeded.
For the second reference b = n - q (n - 2), the preceding step already
contains q (b - 1). Only when b exceeds q (n - 1) do we need to control
the upward jump at b by the other summand of that preceding step.
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R3

def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 →
    (∀ k : ℕ, 2 < k → 0 < q k → 0 < q (k - 1) ∧ q (k - 1) < k) →
    ∀ n : ℕ, 0 < q n → ∀ i : ℕ, 0 < i → i < n → 0 < q i ∧ q i ≤ i

def H2 : Prop :=
  ∀ q : ℕ → ℕ, q 1 = 1 → q 2 = 1 →
    ∀ n : ℕ, 512 ≤ n →
    (∀ i : ℕ, 0 < i → i < n → 0 < q i ∧ q i ≤ i) →
    (∀ k : ℕ, 2 < k → k < n →
      q k = q (k - q (k - 1)) + q (k - q (k - 2))) →
    ∀ b : ℕ, b = n - q (n - 2) → q (n - 1) < b →
      q b - q (b - 1) ≤ q (n - 1 - q (n - 3))

section Proof

theorem prefix_bound : H1 := by
  intro q h1 step n
  induction n with
  | zero => intro hn i hi hin; omega
  | succ m ih =>
    intro hn i hi hin
    by_cases he : i = 1
    · subst i
      simp [h1]
    have hm : 0 < q m ∧ q m < m + 1 := step (m + 1) (by omega) hn
    by_cases h : i = m
    · subst i
      omega
    exact ih hm.1 i hi (by omega)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R1.H2 := by
  intro hp hj q h1 h2 recq n hn
  by_cases hz : 0 < q n
  · have pref := hp q h1 (by
      intro k hk hpos
      rw [recq k hk] at hpos
      split at hpos
      · rename_i hv
        exact ⟨hv.1, hv.2.1⟩
      · omega) n hz
    have eqn (k : ℕ) (hk : 2 < k) (hle : k ≤ n) :
        q k = q (k - q (k - 1)) + q (k - q (k - 2)) := by
      obtain ⟨ha, ha'⟩ := pref (k - 1) (by omega) (by omega)
      obtain ⟨hb, hb'⟩ := pref (k - 2) (by omega) (by omega)
      rw [recq k hk, if_pos ⟨ha, by omega, hb, by omega⟩]
    obtain ⟨hx, hx'⟩ := pref (n - 1) (by omega) (by omega)
    obtain ⟨hy, hy'⟩ := pref (n - 2) (by omega) (by omega)
    have ha := (pref (n - q (n - 1)) (by omega) (by omega)).2
    let b := n - q (n - 2)
    have hb := (pref b (by unfold b; omega) (by unfold b; omega)).2
    have bound : q b ≤ q (n - 1) := by
      by_cases h : q (n - 1) < b
      · have jump := hj q h1 h2 n hn pref (fun k hk lt => eqn k hk lt.le) b rfl h
        have prev := eqn (n - 1) (by omega) (by omega)
        rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
          show n - 1 - q (n - 2) = b - 1 by unfold b; omega] at prev
        omega
      · omega
    rw [eqn n (by omega) le_rfl]
    exact (Nat.add_le_add ha bound).trans (by omega)
  · omega

end Proof

end OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R3
