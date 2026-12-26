import OMAReductions.R_oeis_a001013_R3_H1_R1

-- Credit: @remuonageru

namespace ShortCompositeBlocks

/- The search list need not be proved exhaustive. Each use of a proposed
witness checks its primality, size and divisibility properties directly. -/
private def pool : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293]

private def floorPrime (k : ℕ) :=
  (pool.reverse.find? fun p => decide (p ≤ k)).getD 0

private def missing (n : ℕ) :=
  (pool.find? fun p => decide (n % p ≠ 0)).getD 0

private def present (n : ℕ) :=
  (pool.reverse.find? fun p => decide (n % p = 0)).getD 0

private def values : List ℕ :=
  ([72, 90, 210, 240, 420, 600, 720, 1260, 3360, 6480, 9240, 15750,
        50400, 117600, 147840, 166320, 194040, 291060, 510510, 970200,
        2942940, 4324320, 5762400, 9147600, 17297280, 19136250, 43243200,
        85765680, 96049800, 153153000, 15178363200, 37822664880,
        401392571580] : List ℕ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma short_gap : ∀ k : Fin 301, 4 ≤ k.val →
    (floorPrime k.val).Prime ∧ floorPrime k.val ≤ k.val ∧ k.val - floorPrime k.val ≤ 13 := by
  decide +kernel

/- Every unlisted product has a larger prime divisor and a smaller prime
which does not divide it. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma check_blocks : ∀ k : Fin 301, ∀ g : Fin 14,
    2 ≤ g.val → g.val ≤ k.val - floorPrime k.val →
    let n := k.val.descFactorial g.val
    n ∈ values ∨ ((missing n).Prime ∧ (present n).Prime ∧ missing n < present n ∧
      n % missing n ≠ 0 ∧ n % present n = 0) := by
  decide +kernel

theorem classify (k g : ℕ) (hk : k ≤ 300) (hg : 2 ≤ g) (hu : g ≤ k-2)
    (hblock : ∀ p : ℕ, k-g < p → p ≤ k → ¬p.Prime)
    (hcut : ∃ A : ℕ, ∀ p : ℕ, p.Prime → (p ∣ k.descFactorial g ↔ p ≤ A)) :
    k.descFactorial g ∈ values := by
  obtain ⟨hp, hle, hd⟩ : (floorPrime k).Prime ∧ floorPrime k ≤ k ∧ k-floorPrime k ≤ 13 :=
    short_gap ⟨k, by omega⟩ (by change 4 ≤ k; omega)
  have hprev : floorPrime k ≤ k-g :=
    le_of_not_gt fun h => hblock _ h hle hp
  have hgap : g ≤ k - floorPrime k := by omega
  have htest := check_blocks ⟨k, by omega⟩ ⟨g, by omega⟩ hg hgap
  rcases htest with h | ⟨hp',hq,hlt,hno,hyes⟩
  · exact h
  obtain ⟨A, hA⟩ := hcut
  have hqA := (hA _ hq).mp (Nat.dvd_of_mod_eq_zero hyes)
  exact (hno (Nat.mod_eq_zero_of_dvd ((hA _ hp').mpr (hlt.le.trans hqA)))).elim

end ShortCompositeBlocks

theorem OMA.solution : OMA.R_oeis_a001013_R3_H1_R1.H1 := by
  intro k g hk hg hu hb hc _
  exact ShortCompositeBlocks.classify k g hk hg hu hb hc
