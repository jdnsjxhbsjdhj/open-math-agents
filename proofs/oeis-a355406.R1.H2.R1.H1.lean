import OMAReductions.R_oeis_a355406_R1_H2_R1

/-!
Frank M Jackson, OEIS A355406, https://oeis.org/A355406.
Statement by @gaudinfrederic. Reductions by @dogaozden and @MacChan1203.
See also @ilpoli's separate comparison of densities in upstream PR 233062.

The OEIS entry observes closure under doubling. We need both directions.
For a non-power, doubling adds one step before the original trajectory.
If there is no power in that trajectory, neither orbit can return 16 at
its designated time, irrespective of the default value for an empty infimum.
-/

open OMA.S_oeis_a355406

private def exceptional : Set ℕ :=
  {m | (¬ ∃ e : ℕ, m = 2 ^ e) ∧ maxPow2 m ≠ 16}

private lemma double_mem (x : ℕ) : 2 * x ∈ exceptional ↔ x ∈ exceptional := by
  have powers : (∃ e : ℕ, 2 * x = 2 ^ e) ↔ ∃ e : ℕ, x = 2 ^ e := by
    constructor
    · rintro ⟨_ | e, h⟩
      · rw [pow_zero] at h
        omega
      · rw [pow_succ] at h
        exact ⟨e, by omega⟩
    · rintro ⟨e, rfl⟩
      exact ⟨e + 1, by rw [pow_succ, mul_comm]⟩
  simp only [exceptional, Set.mem_ofPred_eq, powers]
  by_cases hp : ∃ e : ℕ, x = 2 ^ e
  · simp [hp]
  have np := mt powers.mp hp
  have shift (t : ℕ) : collatz^[t + 1] (2 * x) = collatz^[t] x := by
    rw [Function.iterate_succ_apply, show collatz (2 * x) = x by simp [collatz]]
  let hits (y : ℕ) := {t : ℕ | ∃ e : ℕ, collatz^[t] y = 2 ^ e}
  have drop (t : ℕ) (ht : t ∈ hits (2 * x)) : ∃ s ∈ hits x, t = s + 1 := by
    cases t with
    | zero => exact (np ht).elim
    | succ s =>
      obtain ⟨e, he⟩ := ht
      exact ⟨s, ⟨e, (shift s).symm.trans he⟩, rfl⟩
  by_cases h : (hits x).Nonempty
  · have first : powHit x ∈ hits x := Nat.sInf_mem h
    obtain ⟨e, he⟩ := first
    have nextHit : powHit x + 1 ∈ hits (2 * x) :=
      ⟨e, (shift _).trans he⟩
    have eq : powHit (2 * x) = powHit x + 1 := by
      apply le_antisymm (Nat.sInf_le nextHit)
      have hd : powHit (2 * x) ∈ hits (2 * x) := Nat.sInf_mem ⟨_, nextHit⟩
      obtain ⟨s, hs, htime⟩ := drop _ hd
      change powHit x + 1 ≤ powHit (2 * x)
      rw [htime]
      exact Nat.succ_le_succ (Nat.sInf_le hs)
    rw [maxPow2, eq, shift, maxPow2]
  · have hx : maxPow2 x ≠ 16 := fun he => h ⟨powHit x, 4, he⟩
    have hd : maxPow2 (2 * x) ≠ 16 := by
      intro he
      obtain ⟨s, hs, _⟩ := drop (powHit (2 * x)) ⟨4, he⟩
      exact h ⟨s, hs⟩
    simp [hx, hd]

theorem OMA.solution : OMA.R_oeis_a355406_R1_H2_R1.H1 := by
  intro n
  let A := Set.Icc 1 (n / 2) ∩ exceptional
  let B := Set.Icc 1 n ∩ {m : ℕ | m ∈ exceptional ∧ m % 2 = 1}
  let d : ℕ → ℕ := fun x => 2 * x
  have split : Set.Icc 1 n ∩ exceptional = (d '' A) ∪ B := by
    ext m
    constructor
    · rintro ⟨⟨h1, hn⟩, hm⟩
      rcases Nat.mod_two_eq_zero_or_one m with even | odd
      · left
        have e : 2 * (m / 2) = m := by omega
        exact ⟨m / 2, ⟨⟨by omega, by omega⟩, (double_mem _).mp (e.symm ▸ hm)⟩, e⟩
      · exact Or.inr ⟨⟨h1, hn⟩, hm, odd⟩
    · rintro (⟨x, ⟨⟨h1, hn⟩, hx⟩, rfl⟩ | ⟨h, hm, _⟩)
      · exact ⟨⟨by dsimp [d]; omega, by dsimp [d]; omega⟩, (double_mem x).mpr hx⟩
      · exact ⟨h, hm⟩
  have dis : Disjoint (d '' A) B := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, _, rfl⟩ h
    have : (2 * x) % 2 = 1 := h.2.2
    omega
  have inj : Function.Injective d := by
    intro x y h
    dsimp [d] at h
    omega
  have fa : A.Finite := (Set.finite_Icc _ _).inter_of_left _
  have fb : B.Finite := (Set.finite_Icc _ _).inter_of_left _
  change ((Set.Icc 1 n ∩ exceptional).ncard : ℤ) = (A.ncard : ℤ) + (B.ncard : ℤ)
  rw [split, Set.ncard_union_eq dis (fa.image d) fb, Set.ncard_image_of_injective A inj,
    Nat.cast_add]
