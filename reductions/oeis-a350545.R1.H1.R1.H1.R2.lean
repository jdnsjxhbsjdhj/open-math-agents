import OMAReductions.R_oeis_a350545_R1_H1_R1

-- Reduction oeis-a350545.R1.H1.R1.H1.R2 of step oeis-a350545.R1.H1.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a350545_R1_H1_R1_H1_R2

open OMA.S_oeis_a350545

/-!
We settle indices 6 through 22 in this step (excluding 9) by kernel
computations. For all larger indices, we remove the infimum from the
remaining tests and replace the previous exponential cutoff by the
explicit witness ((F_p+1)/2)^2 + 1 + F_(p-1). If a smaller witness exists
within the quadratic window, no tail calculation is needed.
-/

/-- Quadratic window. All conditions on the period are replaced by
explicit denominator tests. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 83 ≤ p →
    let hit := fun k : ℕ =>
      ¬ IsSquare k ∧ (cfState k 1).2 ≠ 1 ∧ (cfState k p).2 = 1
    ∀ k : ℕ, k ≤ p*p → k % 4 = 2 → Squarefree k → hit k →
      ∃ j < k, hit j

/-- Only primes for which the whole quadratic window misses can enter
this test. Both the new search and the desired witness are bounded
by the all-ones construction. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 83 ≤ p →
    let hit := fun k : ℕ =>
      ¬ IsSquare k ∧ (cfState k 1).2 ≠ 1 ∧ (cfState k p).2 = 1
    let r := (Nat.fib p + 1)/2
    (∀ j ≤ p*p, ¬ hit j) →
    ∀ k : ℕ, p*p < k → k ≤ r*r + (1 + Nat.fib (p-1)) →
      k % 4 = 2 → Squarefree k → hit k →
      ∃ j < k, p*p < j ∧ hit j

-- Adapted from the Pell tail argument for partial quotient two.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a350545.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @tczyzycki
/-- All internal partial quotients are one. Doubling the two numerator
constraints keeps the half-integral parametrization in natural numbers. -/
lemma fibTail (l : ℕ) :
    let u := Nat.fib l
    let v := Nat.fib (l+1)
    ∀ (k i x y m : ℕ), 0 < y → x ≤ y →
      2 * Nat.sqrt k = 1 + x*u + y*v →
      2*m + x*u = 1 + y*v →
      k = m*m + (1 + y*u)*(1 + x*v) →
      cfState k i = (m, 1 + y*u) →
      (cfState k (i+l)).2 = 1 ∧
        ∀ j : ℕ, j < l → (cfState k (i+j)).2 ≠ 1 := by
  induction l with
  | zero =>
    intro u v k i x y m _ _ _ _ _ hs
    simp [hs,u]
  | succ l ih =>
    let w := Nat.fib l
    let u := Nat.fib (l+1)
    have hu : 0 < u := Nat.fib_pos.mpr (by omega)
    have hw : w ≤ u := Nat.fib_mono (by omega)
    rw [Nat.fib_add_two, add_comm (Nat.fib l)]
    intro _ _ k i x y m hy hxy hr hm hk hs
    change 2 * Nat.sqrt k = 1 + x*u + y*(u+w) at hr
    change 2*m + x*u = 1 + y*(u+w) at hm
    change k = m*m + (1 + y*u)*(1 + x*(u+w)) at hk
    let d := 1 + y*u
    let z := y+x
    have hd : 0 < d := by unfold d; omega
    have hw' : y*w ≤ y*u := Nat.mul_le_mul_left y hw
    have hsum : Nat.sqrt k + m = d + y*w := by
      unfold d
      linarith
    have hdiv : (Nat.sqrt k + m) / d = 1 := by
      unfold d at hsum ⊢
      apply Nat.div_eq_of_lt_le <;> omega
    have hle : m ≤ d := by unfold d; linarith [Nat.zero_le (x*u)]
    let b := d - m
    have hb : b + m = d := Nat.sub_add_cancel hle
    have hb' : 2*b + y*w = 1 + z*u := by
      unfold z
      unfold d at hb
      linear_combination 2 * hb - hm
    have he : k = b*b + d*(1 + z*w) := by
      have hmb : m + x*u = b + y*w := by
        unfold z at hb'
        linarith
      have hid : m*m + d*(1+x*(u+w)) = b*b + d*(1+z*w) := by
        unfold z
        unfold d at hb ⊢
        linear_combination m * hb - b * hb + (1+y*u) * hmb
      exact hk.trans hid
    have hs' : cfState k (i+1) = (b, 1+z*w) := by
      rw [cfState, hs]
      change (d * ((Nat.sqrt k + m) / d) - m,
        (k - (d * ((Nat.sqrt k + m) / d) - m) * (d * ((Nat.sqrt k + m) / d) - m)) / d) = _
      rw [hdiv, mul_one]
      change (b, (k - b*b) / d) = _
      have hsub : k - b*b = d*(1+z*w) := by omega
      rw [hsub, Nat.mul_div_cancel_left _ hd]
    have hr' : 2 * Nat.sqrt k = 1 + y*w + z*u := by
      unfold z
      linear_combination hr
    obtain ⟨hl, hprev⟩ := ih k (i+1) y z b (by unfold z; omega)
      (by unfold z; omega) hr' hb' (by rw [mul_comm d] at he; exact he) hs'
    constructor
    · rwa [show i + (l+1) = i+1+l by omega]
    · rintro (_ | j) hj
      · simp only [Nat.add_zero, hs]
        change 1 + y*u ≠ 1
        have : 0 < y*u := by positivity
        omega
      · rw [show i + (j+1) = i+1+j by omega]
        exact hprev j (by omega)

/-- The all-ones construction gives a much smaller cut than the all-twos
tail. It works for every positive period not divisible by three. -/
theorem fibonacci_witness (p : ℕ) (hp : 0 < p) (h3 : ¬ 3 ∣ p) :
    let r := (Nat.fib p + 1) / 2
    let k := r*r + (1 + Nat.fib (p-1))
    ¬ IsSquare k ∧ period k = p := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have cop := Nat.prime_three.coprime_iff_not_dvd.mpr h3
  have parity : ¬ 2 ∣ Nat.fib (l+1) := by
    have h : Nat.Coprime (Nat.fib 3) (Nat.fib (l+1)) := by
      rw [Nat.Coprime, ← Nat.fib_gcd, cop.gcd_eq_one, Nat.fib_one]
    exact Nat.prime_two.coprime_iff_not_dvd.mp (show Nat.Coprime 2 _ from h)
  intro r k
  have hr : 2*r = 1 + Nat.fib (l+1) := by change 2 * ((Nat.fib (l+1) + 1)/2) = _; omega
  have sq : Nat.sqrt k = r := by
    have hu : Nat.fib l ≤ Nat.fib (l+1) := Nat.fib_mono (by omega)
    exact Nat.sqrt_add_eq r (a := 1 + Nat.fib l) (by omega)
  have hd : k - r*r = 1 + Nat.fib l := Nat.add_sub_cancel_left _ _
  have hs : cfState k 1 = (r, 1 + Nat.fib l) := by simp [cfState,sq,hd]
  obtain ⟨last,first⟩ := fibTail l k 1 0 1 r (by decide) (by decide)
    (by simp [sq,hr]) (by simp [hr]) (by simp [k]) (by simpa using hs)
  constructor
  · rintro ⟨b, hb⟩
    have h : b = r := by rw [hb, Nat.sqrt_eq] at sq; exact sq
    rw [h] at hb
    omega
  · let S := {j : ℕ | 0 < j ∧ (cfState k j).2 = 1}
    have mem : l+1 ∈ S := ⟨by omega, by rwa [Nat.add_comm]⟩
    change sInf S = l+1
    apply le_antisymm (Nat.sInf_le mem)
    obtain ⟨hpos, ret⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, mem⟩)
    by_contra! lt
    exact first (sInf S - 1) (by omega) (by rwa [show 1 + (sInf S - 1) = sInf S by omega])

/-- Even when the other coordinate differs, a denominator of one
restarts the recurrence from exactly the same next state. -/
lemma reset (k i : ℕ) (hi : (cfState k i).2 = 1) (n : ℕ) :
    (cfState k (i+n)).2 = (cfState k n).2 := by
  have aux (m : ℕ) : cfState k (i+m+1) = cfState k (m+1) := by
    induction m with
    | zero => simp [cfState,hi]
    | succ m ih =>
      rw [← Nat.add_assoc]
      conv => lhs; rw [cfState, ih]
      conv => rhs; rw [cfState]
  cases n with
  | zero => simpa [cfState] using hi
  | succ n => rw [← Nat.add_assoc, aux]

/-- A prime period needs only two denominator probes. -/
lemma prime_test (k p : ℕ) (hp : p.Prime) :
    period k = p ↔ (cfState k 1).2 ≠ 1 ∧ (cfState k p).2 = 1 := by
  let S := {j : ℕ | 0 < j ∧ (cfState k j).2 = 1}
  change sInf S = p ↔ _
  constructor
  · intro e
    have ne : S.Nonempty := by
      by_contra! h
      rw [h, Nat.sInf_empty] at e
      exact hp.ne_zero e.symm
    have ret := Nat.sInf_mem ne
    rw [e] at ret
    refine ⟨fun h => hp.one_lt.not_ge ?_, ret.2⟩
    rw [← e]
    exact Nat.sInf_le (show 1 ∈ S from ⟨by decide,h⟩)
  · rintro ⟨h1,hp'⟩
    have ne : S.Nonempty := ⟨p, hp.pos, hp'⟩
    let t := sInf S
    obtain ⟨ht,hr⟩ := Nat.sInf_mem ne
    have many (m n : ℕ) : (cfState k (t*m+n)).2 = (cfState k n).2 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show t*m.succ+n = t+(t*m+n) by rw [Nat.mul_succ]; omega, reset k t hr, ih]
    have rem := many (p/t) (p%t)
    rw [Nat.add_comm, Nat.mod_add_div, hp'] at rem
    have dv : t ∣ p := by
      apply Nat.dvd_of_mod_eq_zero
      by_contra h
      have le : t ≤ p%t := Nat.sInf_le (show p%t ∈ S from ⟨Nat.pos_of_ne_zero h, rem.symm⟩)
      exact (Nat.mod_lt p ht).not_ge le
    exact (hp.eq_one_or_self_of_dvd t dv).resolve_left (fun e => h1 (by have hh : (cfState k t).2 = 1 := hr; rwa [e] at hh))


/-- For each small index a single witness and the exclusions in the residue
class 2 mod 4 suffice. Candidate witnesses come from https://oeis.org/A350545 .
The search does not assume that the tabulated values are minimal. -/
lemma small_case (n p w B : ℕ)
    (prime : p.Prime) (count : Nat.count Nat.Prime p = n-1)
    (ns : ¬ IsSquare w) (good : (cfState w 1).2 ≠ 1 ∧ (cfState w p).2 = 1)
    (bound : w ≤ 4*B+1)
    (exclude : ∀ u : Fin B, let k := 4*u.val+2
                            (cfState k 1).2 = 1 ∨ (cfState k p).2 ≠ 1) :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (n-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k := by
  intro k hk he
  rw [← count, Nat.nth_count prime] at he
  refine ⟨w, ?_, ns, ((prime_test w p prime).mpr good).trans he.symm⟩
  by_contra! le
  have bad := exclude ⟨k/4, by omega⟩
  change (cfState (4*(k/4)+2) 1).2 = 1 ∨ (cfState (4*(k/4)+2) p).2 ≠ 1 at bad
  rw [show 4*(k/4)+2 = k by omega] at bad
  obtain ⟨h1,h2⟩ := (prime_test k p prime).mp he
  exact bad.elim h1 (fun h => h h2)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case6 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (6-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 6 13 193 48 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case7 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (7-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 7 17 157 39 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case8 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (8-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 8 19 337 84 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case10 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (10-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 10 29 821 205 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case11 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (11-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 11 31 601 150 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case12 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (12-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 12 37 421 105 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case13 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (13-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 13 41 1117 279 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case14 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (14-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 14 43 1153 288 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case15 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (15-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 15 47 1069 267 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case16 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (16-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 16 53 1669 417 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case17 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (17-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 17 59 2137 534 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case18 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (18-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 18 61 2053 513 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case19 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (19-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 19 67 1381 345 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case20 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (20-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 20 71 3733 933 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case21 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (21-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 21 73 3541 885 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma case22 :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (22-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k :=
  small_case 22 79 1621 405 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

theorem prefix_cases (n : ℕ) (hn : 6 ≤ n) (hm : n ≤ 22) (hn9 : n ≠ 9) :
    ∀ k : ℕ, k % 4 = 2 → period k = Nat.nth Nat.Prime (n-1) →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k := by
  interval_cases n
  · exact case6
  · exact case7
  · exact case8
  · exact (hn9 rfl).elim
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22

theorem main : H1 → H2 → OMA.R_oeis_a350545_R1_H1_R1.H1 := by
  intro inner outer n hn hn9 k even free ns per _
  have h4 : ¬ 4 ∣ k := fun h => (by decide : (2:ℕ) ≠ 1) (Nat.isUnit_iff.mp (free 2 h))
  have res : k % 4 = 2 := by omega
  by_cases small : n ≤ 22
  · exact prefix_cases n hn small hn9 k res per
  let p := Nat.nth Nat.Prime (n-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have low : 83 ≤ p := by
    have e : Nat.nth Nat.Prime 22 = 83 := by
      rw [← show Nat.count Nat.Prime 83 = 22 by decide +kernel, Nat.nth_count (by decide : Nat.Prime 83)]
    rw [← e]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h'|h' <;> omega
  let hit := fun j : ℕ => ¬ IsSquare j ∧ (cfState j 1).2 ≠ 1 ∧ (cfState j p).2 = 1
  have hk : hit k := ⟨ns,(prime_test k p hp).mp per⟩
  have descent : ∃ j < k, hit j := by
    by_cases le : k ≤ p*p
    · exact inner p hp low k le res free hk
    by_cases found : ∃ j ≤ p*p, hit j
    · obtain ⟨j, hj, hj'⟩ := found
      exact ⟨j, by omega, hj'⟩
    push Not at found
    let r := (Nat.fib p + 1) / 2
    let w := r*r + (1 + Nat.fib (p-1))
    by_cases upper : w < k
    · obtain ⟨hw, hw'⟩ := fibonacci_witness p hp.pos h3
      exact ⟨w, upper, hw, (prime_test w p hp).mp hw'⟩
    obtain ⟨j, hj, _, good⟩ := outer p hp low found k (by omega) (le_of_not_gt upper) res free hk
    exact ⟨j, hj, good⟩
  obtain ⟨j, hj, hjns, test⟩ := descent
  exact ⟨j, hj, hjns, ((prime_test j p hp).mpr test).trans per.symm⟩

end OMA.R_oeis_a350545_R1_H1_R1_H1_R2
