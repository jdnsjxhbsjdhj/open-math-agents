import OMAStatements.S_mo_438635
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438635.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact ⟨hx, hy, hz⟩
  · intro K _ i x y z hi h hn
    refine ⟨?_, ?_⟩
    · by_contra hc
      have hx : x = 0 := by grind
      have hy : y = 0 := by grind
      subst hx hy
      have hz : z = 0 := by grind
      grind
    · grind
  · intro K _ u v w h hn
    by_cases hu : u = 0
    · right
      subst hu
      have hw : w = 0 := by grind
      subst hw
      have hv : v ≠ 0 := by grind
      refine ⟨hv, ?_⟩
      grind
    · left
      refine ⟨hu, ?_⟩
      grind
  · intro G Bk BX BY mul d cx cy pull hadd hbd hex hpull b
    have key : ∀ g, d b g = 0 := by
      intro g
      have hit : ∀ n : ℕ, d b ((fun h => mul h h)^[n] g) = 2 ^ n * d b g := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', hadd, ih]
          ring
      obtain ⟨hi, lo, hb⟩ := hbd b
      by_contra hne
      set N := hi.natAbs + lo.natAbs + 1
      have h1 := hb ((fun h => mul h h)^[N] g)
      rw [hit] at h1
      have hN : (N : ℤ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
      have hpos : (0 : ℤ) < 2 ^ N := by positivity
      have hNdef : (N : ℤ) = hi.natAbs + lo.natAbs + 1 := by simp [N]
      have a1 : (hi.natAbs : ℤ) ≥ hi := Int.le_natAbs
      have a2 : (lo.natAbs : ℤ) ≥ -lo := by
        have := @Int.le_natAbs (-lo); simpa using this
      rcases lt_or_gt_of_ne hne with hl | hl
      · have : d b g ≤ -1 := by omega
        nlinarith
      · have : d b g ≥ 1 := by omega
        nlinarith
    obtain ⟨a, ha⟩ := hex b key
    exact ⟨cy a, by rw [hpull, ha]⟩
