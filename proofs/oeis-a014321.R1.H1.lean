import OMAReductions.R_oeis_a014321_R1

/-!
# Prime gaps `2d` for `51 ≤ d ≤ 100`

For each `d` the list holds the smallest prime `p` followed by the prime `p + 2d` (first occurrences
of the gap, A000230), largest `d` first. Primality and compositeness are decided through `20000!`:
a number `q` with `20000 < q < 20001²` is prime iff it is coprime to `20000!` (`coprime_factorial_iff`
and `minFac_sq_le_self` one way, `Prime.coprime_factorial_of_lt` the other).
-/

open Nat in
theorem OMA.solution : OMA.R_oeis_a014321_R1.H1 := by
  intro d h1 h2
  obtain ⟨p, -, a, b, c, e, f⟩ := (by decide +kernel : ∀ d, 51 ≤ d → d ≤ 100 → ∃ p ∈ [378043979,
    46006769, 70396393, 166726367, 123454691, 142414669, 134065829, 147684137, 79167733, 36271601,
    17051707, 39389989, 38089277, 52721113, 38394127, 27915737, 37305713, 83751121, 20285099,
    39175217, 33803689, 49269581, 17983717, 4652353, 8421251, 13626257, 2010733, 6034247, 11981443,
    10343761, 7621259, 3826019, 6371401, 6958667, 1357201, 5518687, 3851459, 1671781, 6752623,
    3117299, 1895359, 1349533, 5845193, 492113, 370261, 1468277, 2238823, 1098847, 1388483, 1444309],
    20000 < p ∧ p < 4 * 10 ^ 8 ∧ Coprime p 20000 ! ∧ Coprime (p + 2 * d) 20000 ! ∧
      ∀ k < 2 * d, 0 < k → ¬Coprime (p + k) 20000 !) d h1 h2
  have pr : ∀ j ≤ 2 * d, Coprime (p + j) 20000 ! → (p + j).Prime := fun j h c => by
    by_contra hn
    nlinarith [(coprime_factorial_iff (by omega)).1 c, minFac_sq_le_self (by omega) hn]
  exact ⟨p, pr 0 (by omega) c, pr _ le_rfl e,
    fun k h h' hp => f k h' h (hp.coprime_factorial_of_lt (by omega))⟩
