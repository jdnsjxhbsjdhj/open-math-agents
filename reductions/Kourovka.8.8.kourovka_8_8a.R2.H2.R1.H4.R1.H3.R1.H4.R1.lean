import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
import Mathlib

/-! Isolate the relative Greendlinger overlap from the algebraic shortening. -/

open private word area Letters SignedWord tripleLetter presentation cyclicWords
  RelativeQuasigeodesic SmallCancellation ShorteningFor
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1

/-- Every subword has length at most twice its distance in the base group. -/
private def HalfGeodesic {G A : Type} [Group G] (eval : SignedWord A → G)
    (l : SignedWord A) : Prop :=
  ∀ pre front rest q, l = pre ++ front ++ rest → eval front = eval q →
    front.length ≤ 2 * q.length

/-- A cyclic shift of the boundary shares a long arc with a cyclic shift
of the relator, with short paths at its two ends. -/
private def HasOverlap {G A : Type} [Group G] (eval : SignedWord A → G)
    (ε : ℕ) (r l : SignedWord A) : Prop :=
  ∃ (pre suffix front rest s arc rem a b : SignedWord A),
    pre ++ suffix = l ∧ suffix ++ pre = front ++ rest ∧
    s ∈ cyclicWords r ∧ s = arc ++ rem ∧
    10 * rem.length ≤ s.length ∧ a.length ≤ ε ∧ b.length ≤ ε ∧
    eval front = eval a * eval arc * eval b

/-- The geometric overlap for half-geodesic boundaries, from the relative
Greendlinger lemma of Osin, Lemma 4.4. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G) (m : ℕ) (X : Fin m → G),
    let p := presentation H x y X
    let a := tripleLetter m H x y
    area p a →
    ∃ k ε ρ : ℕ, ∀ (r : SignedWord (Letters m H x y)),
      SmallCancellation (fun w => p (word a w)) k ε ρ r →
      ∀ l, HalfGeodesic (fun w => p (word a w)) l →
        p (word a l) ≠ 1 →
        p (word a l) ∈ Subgroup.normalClosure {p (word a r)} →
        HasOverlap (fun w => p (word a w)) ε r l

/-- The length estimate and relator factorization turn an overlap into
a shortening step. A boundary that fails the half-geodesic test can be
shortened with the old relators. -/
def H2 : Prop :=
  ∀ (W G A : Type) [Group W] [Group G] (p : W →* G) (a : A → W)
    (r : SignedWord A) (ε : ℕ),
    area p a → 100 * (ε + 1) ≤ r.length →
    RelativeQuasigeodesic (fun w => p (word a w)) r →
    (∀ l, HalfGeodesic (fun w => p (word a w)) l →
      p (word a l) ≠ 1 →
      p (word a l) ∈ Subgroup.normalClosure {p (word a r)} →
      HasOverlap (fun w => p (word a w)) ε r l) →
    ShorteningFor p a (p (word a r))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1.H4 := by
  intro h₁ h₂ G instG H x y m X
  dsimp only
  intro harea
  obtain ⟨k, ε, ρ, h⟩ := h₁ G H x y m X harea
  refine ⟨k, ε, max ρ (100 * (ε + 1)), fun r hsmall => ?_⟩
  have hlen := hsmall.1 r ⟨[], r, Or.inl rfl, (List.append_nil r).symm⟩
  refine h₂ _ G _ _ _ r ε harea
    ((le_max_right _ _).trans hlen) hsmall.2.1 ?_
  exact h r ⟨fun s hs => (le_max_left _ _).trans (hsmall.1 s hs), hsmall.2⟩

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1
