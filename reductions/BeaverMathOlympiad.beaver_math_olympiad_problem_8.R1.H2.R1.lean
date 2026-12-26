import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1

-- Reduction BeaverMathOlympiad.beaver_math_olympiad_problem_8.R1.H2.R1 of step BeaverMathOlympiad.beaver_math_olympiad_problem_8.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1_H2_R1

/- Write X = 2a+5 and S = a+b. In the branch a ≤ b/2, X triples and
S increases by five. Hence the length of a run of this branch can
be read off from a single inequality in its initial state. -/
def H1 : Prop :=
  let F : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  ∀ (z : ℤ × ℤ) (r : ℕ), -2 ≤ z.1 → 0 ≤ z.2 → 190 ≤ z.1 + z.2 →
    ((∀ j < r, (F^[j] z).1 ≤ (F^[j] z).2 / 2) ↔
      (3:ℤ)^r * (2*z.1+5) ≤ 2*(z.1+z.2) + 10*(r:ℤ) + 5)

/- A record in the branch itinerary. For some run length r, the very
first r consecutive triplings occur early enough to exceed the strict
threshold below. No target state or coordinate equality is prescribed. -/
def H2 : Prop :=
  let F : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  let z := fun n : ℕ => F^[n] (88,102)
  let run := fun (n r : ℕ) => ∀ j < r, (z (n+j)).1 ≤ (z (n+j)).2 / 2
  ∃ n r : ℕ, 0 < r ∧ IsLeast {i | run i r} n ∧
    2*((z n).1+(z n).2) + 10*(r:ℤ) + 5 < (3:ℤ)^(r+1)

theorem run_formula : H1 := by
  let F : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  change ∀ (z : ℤ × ℤ) (r : ℕ), -2 ≤ z.1 → 0 ≤ z.2 → 190 ≤ z.1 + z.2 →
    ((∀ j < r, (F^[j] z).1 ≤ (F^[j] z).2 / 2) ↔
      (3:ℤ)^r * (2*z.1+5) ≤ 2*(z.1+z.2) + 10*(r:ℤ) + 5)
  intro z r
  induction r generalizing z with
  | zero =>
    intro _ hb _
    simpa using hb
  | succ r ih =>
    intro ha hb hs
    have split : (∀ j < r+1, (F^[j] z).1 ≤ (F^[j] z).2 / 2) ↔
        z.1 ≤ z.2 / 2 ∧ (∀ j < r, (F^[j] (F z)).1 ≤ (F^[j] (F z)).2 / 2) := by
      constructor
      · intro h
        exact ⟨h 0 (by omega), fun j hj => h (j+1) (by omega)⟩
      · rintro ⟨h,h'⟩ (_|j) hj
        · exact h
        · exact h' j (by omega)
    rw [split]
    by_cases h : z.1 ≤ z.2 / 2
    · have hF : F z = (3*z.1+5,z.2-2*z.1) := by
        unfold F
        rw [if_neg (by omega)]
      rw [and_iff_right h, ih (F z) (by rw [hF]; dsimp; omega)
        (by rw [hF]; dsimp; omega) (by rw [hF]; dsimp; omega), hF]
      dsimp only
      push_cast
      rw [pow_succ]
      ring_nf
    · refine iff_of_false (fun he => h he.1) ?_
      have hbad : 2*(z.1+z.2) + 10*((r+1:ℕ):ℤ) + 5 < (3:ℤ)^(r+1) * (2*z.1+5) := by
        clear ih split
        induction r with
        | zero => norm_num; omega
        | succ r ih =>
          rw [pow_succ _ (r+1), mul_right_comm _ 3]
          omega
      exact hbad.not_ge


theorem orbit_bounds :
    let F : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
    let z := fun n : ℕ => F^[n] (88,102)
    ∀ n : ℕ, -2 ≤ (z n).1 ∧ 0 ≤ (z n).2 ∧
      190 + 3*(n:ℤ) ≤ (z n).1 + (z n).2 ∧
      (z n).1 + (z n).2 ≤ 190 + 5*(n:ℤ) ∧
      (z n).1 + (z n).2 + 3 ≤ (z (n+1)).1 + (z (n+1)).2 := by
  intro F z
  have drift (p : ℤ × ℤ) (ha : -2 ≤ p.1) (hb : 0 ≤ p.2) :
      -2 ≤ (F p).1 ∧ 0 ≤ (F p).2 ∧ p.1+p.2+3 ≤ (F p).1+(F p).2 ∧
        (F p).1+(F p).2 ≤ p.1+p.2+5 := by
    unfold F
    split_ifs <;> dsimp only <;> omega
  have succ (n : ℕ) : z (n+1) = F (z n) := Function.iterate_succ_apply' F _ _
  intro n
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    obtain ⟨ha,hb,hlo,hhi,_⟩ := ih
    obtain ⟨ha',hb',hd,hD⟩ := drift _ ha hb
    refine ⟨?_,?_,?_,?_,?_⟩
    · rwa [succ]
    · rwa [succ]
    · rw [succ]; omega
    · rw [succ]; omega
    · rw [succ (n+1),succ n]
      exact (drift _ ha' hb').2.2.1


theorem sharp_length (s : ℤ) (hs : 190 ≤ s) :
    ∃ r : ℕ, (3:ℤ)^r ≤ 2*s + 10*(r:ℤ) + 5 ∧
      2*s + 10*(r:ℤ) + 5 < (3:ℤ)^(r+1) := by
  have grow (t : ℕ) : 20*(t:ℤ) + 100 ≤ (3:ℤ)^(t+5) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t.succ+5 = t+5+1 by omega, pow_succ]
      omega
  have fail : ∃ t : ℕ, 2*s + 10*(t:ℤ) + 5 < (3:ℤ)^t := by
    refine ⟨s.toNat + 5, ?_⟩
    have := grow s.toNat
    omega
  have hf := Nat.find_spec fail
  have hp : 0 < Nat.find fail := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hf
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hm := Nat.find_min fail (show r < Nat.find fail by omega)
  rw [hr] at hf
  exact ⟨r, le_of_not_gt hm, by omega⟩


theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1.H2 := by
  intro formula record
  let F : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  let z := fun n : ℕ => F^[n] (88,102)
  obtain ⟨n,r,_,hr,hbig⟩ := record
  obtain ⟨ha,hb,hs,_⟩ := orbit_bounds n
  have hrun : ∀ j < r, (F^[j] (z n)).1 ≤ (F^[j] (z n)).2 / 2 := by
    intro j hj
    have hh : (z (n+j)).1 ≤ (z (n+j)).2 / 2 := hr.1 j hj
    rw [add_comm n j] at hh
    unfold z at hh
    rw [Function.iterate_add_apply] at hh
    exact hh
  change 190 + 3*(n:ℤ) ≤ (z n).1+(z n).2 at hs
  have hbound := (formula (z n) r ha hb (by omega)).mp hrun
  change 2*((z n).1+(z n).2) + 10*(r:ℤ)+5 < (3:ℤ)^(r+1) at hbig
  have hsmall : (z n).1 = -2 := by
    have hx : (3:ℤ)^r * (2*(z n).1+5) < 3^r * 3 := by
      rw [← pow_succ]
      exact hbound.trans_lt hbig
    have hv := lt_of_mul_lt_mul_left hx (by positivity)
    change -2 ≤ (z n).1 at ha
    omega
  cases n with
  | zero => change (88:ℤ) = -2 at hsmall; omega
  | succ k =>
    refine ⟨k,?_⟩
    change (z k).1 = (z k).2 / 2 + 1
    have hz : z (k+1) = F (z k) := Function.iterate_succ_apply' F _ _
    rw [hz] at hsmall
    have ha' : -2 ≤ (z k).1 := (orbit_bounds k).1
    unfold F at hsmall
    split_ifs at hsmall <;> dsimp only at hsmall <;> omega

/- Necessity is also exact. A hit makes X=1 at the following state.
Take the longest r with 3^r ≤ 2S+10r+5. The first run of this length
can only improve the comparison because S is strictly increasing. -/
theorem record_of_hit (hit : OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1.H2) :
    H2 := by
  classical
  let F : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  let z := fun n : ℕ => F^[n] (88,102)
  obtain ⟨k,hk⟩ := hit
  change (z k).1 = (z k).2 / 2 + 1 at hk
  have hz : z (k+1) = F (z k) := Function.iterate_succ_apply' F _ _
  have hx : (z (k+1)).1 = -2 := by
    rw [hz]
    unfold F
    rw [if_pos (by omega)]
    dsimp only
    omega
  let S := fun n => (z n).1 + (z n).2
  have mono : StrictMono S := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h : S i + 3 ≤ S (i+1) := (orbit_bounds i).2.2.2.2
    omega
  have hs : 190 ≤ S (k+1) := by
    have h : 190 + 3*((k+1:ℕ):ℤ) ≤ S (k+1) := (orbit_bounds _).2.2.1
    omega
  obtain ⟨r,hlo,hhi⟩ := sharp_length _ hs
  have hpos : 0 < r := by
    by_contra! h
    rw [show r=0 by omega] at hhi
    norm_num at hhi
    omega
  let P := fun i : ℕ => ∀ j < r, (z (i+j)).1 ≤ (z (i+j)).2 / 2
  have hrun : P (k+1) := by
    have ok := (run_formula (z (k+1)) r (orbit_bounds _).1 (orbit_bounds _).2.1 hs).mpr
    have hfit : ∀ j < r, (F^[j] (z (k+1))).1 ≤ (F^[j] (z (k+1))).2 / 2 := by
      apply ok
      nth_rw 1 [hx]
      norm_num
      exact hlo
    intro j hj
    rw [add_comm (k+1) j]
    unfold z
    rw [Function.iterate_add_apply]
    exact hfit j hj
  have hex : ∃ n, P n := ⟨_,hrun⟩
  refine ⟨Nat.find hex,r,hpos,⟨Nat.find_spec hex,?_⟩,?_⟩
  · intro j hj
    exact Nat.find_min' hex hj
  · have hm := mono.monotone (Nat.find_min' hex hrun)
    change 2*S (Nat.find hex) + 10*(r:ℤ)+5 < _
    omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1_H2_R1
