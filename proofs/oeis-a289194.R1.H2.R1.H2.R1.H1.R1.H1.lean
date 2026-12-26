import OMAReductions.R_oeis_a289194_R1_H2_R1_H2_R1_H1_R1

/-!
# A289194. A sharp bound for simultaneous binary words

OEIS entry by Rémy Sigrist, https://oeis.org/A289194. Formal statement by
Sudharsan Rajendiran. The reductions are due to advancedsuperintelligence (PR 123318),
joce (PR 296176), William7743 (https://lefttosolve.com/r/105888) and
walterreade (https://lefttosolve.com/r/141564). William7743 reported
numerical checks of signed words through 17 digits in board note 2802349.

For the entire class d ≡ 1 mod 4 through 300 the least uniform bound
on t is 627. There is no need to reconstruct the signed digits. The
lower bound already occurs at d = 189 = 4 * (64 - 17) + 1, corresponding
to a = 8 and b = 5. We use the neighbouring-bit idea from ilpoli's
good_bitwise (PR 231484) in both directions.
-/

namespace SimultaneousWords300

open OMA.S_oeis_a289194

private def covered (x : ℕ) : Bool :=
  (x &&& ((x >>> 1) ||| (x <<< 1))) == x

private theorem covered_iff (x : ℕ) : covered x = true ↔ NoIsolatedOne x := by
  rw [covered, beq_iff_eq, Nat.eq_iff_testBit_eq]
  apply forall_congr'
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.add_comm 1 i]
  cases h : x.testBit i <;> simp [show 1 ≤ i ↔ 0 < i by omega]

private def accepts (d t : ℕ) : Bool :=
  covered (d*t) && (covered t || covered (5*t))

private theorem accepts_iff (d t : ℕ) : accepts d t = true ↔
    NoIsolatedOne (d*t) ∧ (NoIsolatedOne t ∨ NoIsolatedOne (5*t)) := by
  simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, covered_iff]

/-- Entry i works for d = 4i+1. -/
private def witness (i : ℕ) : ℕ :=
  ([3, 3, 3, 15, 3, 3, 31, 15, 3, 3, 3, 11, 39, 15, 7,
   27, 3, 3, 3, 3, 3, 3, 23, 11, 39, 31, 39, 15, 63, 7,
   27, 51, 3, 3, 3, 7, 3, 3, 23, 23, 3, 3, 3, 11, 11,
   11, 11, 627, 159, 39, 127, 15, 15, 15, 231, 15, 31, 31, 31, 7,
   15, 51, 7, 111, 3, 3, 3, 15, 3, 3, 51, 11, 3, 3, 3] : List ℕ).getD i 0

set_option maxRecDepth 3000 in
private theorem checked : ∀ i : Fin 75, 0 < witness i.val ∧ witness i.val ≤ 627 ∧
    accepts (4*i.val+1) (witness i.val) = true := by
  decide +kernel

set_option maxRecDepth 3000 in
private theorem obstruction : ∀ t : Fin 627, 0 < t.val → accepts 189 t.val = false := by
  decide +kernel

theorem optimal : IsLeast {B : ℕ | ∀ d : ℕ, d ≤ 300 → d % 4 = 1 →
    ∃ t : ℕ, 0 < t ∧ t ≤ B ∧ NoIsolatedOne (d*t) ∧
      (NoIsolatedOne t ∨ NoIsolatedOne (5*t))} 627 := by
  constructor
  · intro d hd hr
    obtain ⟨hp, hb, ha⟩ := checked ⟨d / 4, by omega⟩
    change accepts (4 * (d / 4) + 1) (witness (d / 4)) = true at ha
    rw [show 4 * (d / 4) + 1 = d by omega] at ha
    exact ⟨_, hp, hb, (accepts_iff _ _).mp ha⟩
  · intro B h
    obtain ⟨t, hp, hb, ha⟩ := h 189 (by decide) (by decide)
    by_contra hn
    have hf : accepts 189 t = false := obstruction ⟨t, by omega⟩ hp
    rw [(accepts_iff _ _).mpr ha] at hf
    contradiction

end SimultaneousWords300

theorem OMA.solution : OMA.R_oeis_a289194_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro d hd ⟨a, b, _, _, _, rfl⟩ _
  obtain ⟨t, hp, _, ha⟩ := SimultaneousWords300.optimal.1 _ hd (by omega)
  exact ⟨t, hp, ha⟩
