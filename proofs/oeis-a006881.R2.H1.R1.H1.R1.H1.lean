import OMAReductions.R_oeis_a006881_R2_H1_R1_H1_R1

-- Step oeis-a006881.R2.H1.R1.H1.R1.H1
-- Credit: @sturdy4days
-- Source: H1 of https://lefttosolve.com/r/136232 (R2 of OEIS A006881).

/-!
For the multiples of six in (100000, 101000] surviving the ten exclusions,
the first prime in the ordered pair can be chosen among 43, 61, 73 and 79.
The upper bound 79 is best possible at 100272.

The interval is H1 of reduction 136232. The ordered residues here are (1, 5).
For the separate residue class with pair (5, 5), see PR 326268.
Oliveira e Silva, Herzog and Pardi verified ordinary Goldbach up to
4 × 10^18 (Math. Comp. 83, 2014). Here we prove the ordered residue
condition and the sharp bound directly in Lean.
-/

namespace OrderedGoldbach

def offsets : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def Bound (b : ℕ) : Prop :=
  ∀ m : ℕ, 100000 < m → m ≤ 101000 → m % 6 = 0 →
    (∀ d ∈ offsets, ¬ (m - d).Prime) →
    ∃ q r : ℕ, q ≤ b ∧ q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ m = q + r

/-- Since 318 squared exceeds the interval, one gcd suffices for a large candidate. -/
theorem prime_of_test {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 101000)
    (hc : n.Coprime (Nat.factorial 317)) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hle hdvd
  have hs : n.sqrt < 318 := Nat.sqrt_lt.mpr (by omega)
  have hfac : d ∣ Nat.factorial 317 := Nat.dvd_factorial (by omega) (by omega)
  have := Nat.eq_one_of_dvd_coprimes hc hdvd hfac
  omega

theorem offset_le {d : ℕ} (hd : d ∈ offsets) : d ≤ 41 := by
  exact (by decide : ∀ j ∈ offsets, j ≤ 41) d hd

theorem least_bound : IsLeast {b | Bound b} 79 := by
  constructor
  · have table : ∀ i : Fin 167,
        let m := 100002 + 6 * i.val
        (∀ d ∈ offsets, ¬ Nat.Coprime (m - d) (Nat.factorial 317)) →
        ∃ q ∈ [43, 61, 73, 79], Nat.Coprime (m - q) (Nat.factorial 317) := by
      decide +kernel
    intro m lo hi hm he
    let i : Fin 167 := ⟨(m - 100002) / 6, by omega⟩
    have eq : 100002 + 6 * i.val = m := by dsimp [i]; omega
    have row := table i
    dsimp only at row
    rw [eq] at row
    obtain ⟨q, hq, hc⟩ := row (fun d hd test =>
      he d hd (prime_of_test (by have := offset_le hd; omega) (by omega) test))
    have choices : ∀ a ∈ [43, 61, 73, 79], a ≤ 79 ∧ Nat.Prime a ∧ a % 6 = 1 := by
      decide +kernel
    obtain ⟨hb, hp, hres⟩ := choices q hq
    exact ⟨q, m - q, hb, hp, prime_of_test (by omega) (by omega) hc,
      hres, by omega, by omega⟩
  · intro b hb
    change Bound b at hb
    have survives : ∀ d ∈ offsets, ¬ Nat.Coprime (100272 - d) (Nat.factorial 317) := by
      decide +kernel
    have minimal : ∀ q : Fin 79, q.val % 6 = 1 → q.val.Prime →
        ¬ Nat.Coprime (100272 - q.val) (Nat.factorial 317) := by
      decide +kernel
    obtain ⟨q, r, hqb, hp, hr, hres, _, hsum⟩ :=
      hb 100272 (by decide) (by decide) (by decide) (fun d hd h =>
        survives d hd (h.coprime_factorial_of_lt (by have := offset_le hd; omega)))
    by_contra h
    have hq : q < 79 := by omega
    apply minimal ⟨q, hq⟩ hres hp
    change Nat.Coprime (100272 - q) _
    rw [show 100272 - q = r by omega]
    exact hr.coprime_factorial_of_lt (by omega)

end OrderedGoldbach

theorem OMA.solution : OMA.R_oeis_a006881_R2_H1_R1_H1_R1.H1 := by
  intro m lo hi hm h7 h11 h13 h17 h19 h23 h29 h31 h37 h41
  have h : OrderedGoldbach.Bound 79 := OrderedGoldbach.least_bound.1
  obtain ⟨q, r, _, pair⟩ := h m lo hi hm (by
    simp [OrderedGoldbach.offsets, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41])
  exact ⟨q, r, pair⟩
