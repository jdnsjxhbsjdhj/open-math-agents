import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1_H1_R1

-- Step wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @sturdy4days
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/315397

/-!
The target is the class d ≡ 7 (mod 9) in @lee-pedri's PR #315397.
The advance identity comes from that reduction. The companion class
d ≡ 8 (mod 9) is treated in @sdphadke's PR #367161. The final steps
use the greedy-step lemmas of @ordinarybob in PR #170991.
Here a single finite transition relation treats the two classes together.
It keeps *every* possible successor modulo m, including when n is not
invertible there. The six moduli never exceed 27.
-/

open OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1

private def nextDen (x n : ℕ) := x * ((x + (n + 1)) / n)

private def reach (m : ℕ) (s : List ℕ) : ℕ → List ℕ
  | 0 => s
  | n + 1 =>
    if n < 2 then s else
      let prev := reach m s n
      (List.range m).filter fun b =>
        prev.any fun a => n * (b + 1) % m == (a + 1) * (a + n) % m

private def Track (d n x : ℕ) : Prop :=
  ∀ (m : ℕ) (s : List ℕ), 0 < m → d % m ∈ s → x % m ∈ reach m s n

private lemma advance {d n x : ℕ} (hx : Track d n x) (hn : 2 ≤ n)
    (hd : n ∣ x + 1) : Track d (n + 1) (nextDen x n) := by
  have equation : n * (nextDen x n + 1) = (x + 1) * (x + n) := by
    have hdiv : n ∣ x + (n + 1) := by
      rw [show x + (n + 1) = (x + 1) + n by omega]
      exact dvd_add hd (dvd_refl _)
    unfold nextDen
    rw [Nat.mul_add, mul_left_comm n x, Nat.mul_div_cancel' hdiv]
    ring
  intro m s hm hs
  rw [reach, if_neg (by omega : ¬ n < 2)]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ hm), List.any_eq_true.mpr ?_⟩
  refine ⟨x % m, hx m s hm hs, beq_iff_eq.mpr ?_⟩
  have ha : x % m ≡ x [MOD m] := Nat.mod_mod _ _
  have hb : nextDen x n % m ≡ nextDen x n [MOD m] := Nat.mod_mod _ _
  apply ((hb.add_right 1).mul_left n).trans
  rw [equation]
  exact ((ha.add_right 1).mul (ha.add_right n)).symm

private def allows (k : ℕ) (allowZero : Bool) (a : ℕ) : Bool :=
  ((a + 1) % k == 0) || (allowZero && (a % k == 0))

private lemma certify {x m n k : ℕ} {s : List ℕ} {allowZero : Bool}
    (ord : k ∣ m) (h : x % m ∈ reach m s n)
    (test : (reach m s n).all (allows k allowZero) = true)
    (nz : allowZero = true → ¬ k ∣ x) : k ∣ x + 1 := by
  have pass := List.all_eq_true.mp test (x % m) h
  simp only [allows, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at pass
  have same : x % m ≡ x [MOD k] :=
    (show x % m ≡ x [MOD m] from Nat.mod_mod _ _).of_dvd ord
  rcases pass with h1 | ⟨yes, h0⟩
  · exact Nat.dvd_of_mod_eq_zero (Eq.trans (same.add_right 1).symm h1)
  · exact (nz yes (Nat.dvd_of_mod_eq_zero (Eq.trans same.symm h0))).elim

private lemma forced {x m n k : ℕ} {s : List ℕ} (ord : k ∣ m)
    (h : x % m ∈ reach m s n) (test : (reach m s n).all (allows k false) = true) :
    k ∣ x + 1 :=
  certify ord h test (by simp)

/- A common certificate up to the fifteenth denominator, for both
initial classes 7 and 8 mod 9. We only need the four exclusion tests. -/
private lemma invariant (d : ℕ) (h4 : d % 4 = 3) (h9 : d % 9 = 7 ∨ d % 9 = 8)
    (h5 : d % 5 = 1 ∨ d % 5 = 3 ∨ d % 5 = 4)
    (h7 : d % 7 = 1 ∨ d % 7 = 3 ∨ d % 7 = 5 ∨ d % 7 = 6) :
    let x3 := nextDen d 2
    let x4 := nextDen x3 3
    let x5 := nextDen x4 4
    let x6 := nextDen x5 5
    let x7 := nextDen x6 6
    let x8 := nextDen x7 7
    let x9 := nextDen x8 8
    let x10 := nextDen x9 9
    let x11 := nextDen x10 10
    let x12 := nextDen x11 11
    let x13 := nextDen x12 12
    let x14 := nextDen x13 13
    let x15 := nextDen x14 14
    ¬ 5 ∣ x10 → ¬ 11 ∣ x11 → ¬ 13 ∣ x13 → ¬ 7 ∣ x14 → 6 ∣ x15 + 1 := by
  have d16 : d % 16 ∈ [3, 7, 11, 15] := by
    clear h9 h7 h5
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  have d27 : d % 27 ∈ [7, 8, 16, 17, 25, 26] := by
    clear h4 d16 h7 h5
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  have d5 : d % 5 ∈ [1, 3, 4] := by simpa using h5
  have d7 : d % 7 ∈ [1, 3, 5, 6] := by simpa using h7
  have hd2 : 2 ∣ d + 1 := by
    clear d5 d7 d16 d27 h5 h7 h9
    omega
  intro x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 f5 f11 f13 f7
  have evenTrack {n x : ℕ} (t : Track d n x) := t 16 _ (by decide) d16
  have threeTrack {n x : ℕ} (t : Track d n x) := t 27 _ (by decide) d27
  have t2 : Track d 2 d := fun _ _ _ h => h
  have t3 : Track d 3 x3 := advance t2 (by decide) hd2
  have t4 : Track d 4 x4 := advance t3 (by decide)
    (forced (by decide : 3 ∣ 27) (threeTrack t3) (by decide +kernel))
  have t5 : Track d 5 x5 := advance t4 (by decide)
    (forced (by decide : 4 ∣ 16) (evenTrack t4) (by decide +kernel))
  have t6 : Track d 6 x6 := advance t5 (by decide)
    (forced (by decide : 5 ∣ 5) (t5 5 _ (by decide) d5) (by decide +kernel))
  have t7 : Track d 7 x7 := advance t6 (by decide)
    ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      (forced (by decide : 2 ∣ 16) (evenTrack t6) (by decide +kernel))
      (forced (by decide : 3 ∣ 27) (threeTrack t6) (by decide +kernel)))
  have t8 : Track d 8 x8 := advance t7 (by decide)
    (forced (by decide : 7 ∣ 7) (t7 7 _ (by decide) d7) (by decide +kernel))
  have t9 : Track d 9 x9 := advance t8 (by decide)
    (forced (by decide : 8 ∣ 16) (evenTrack t8) (by decide +kernel))
  have t10 : Track d 10 x10 := advance t9 (by decide)
    (forced (by decide : 9 ∣ 27) (threeTrack t9) (by decide +kernel))
  have t11 : Track d 11 x11 := advance t10 (by decide)
    ((show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd
      (forced (by decide : 2 ∣ 16) (evenTrack t10) (by decide +kernel))
      (certify (allowZero := true) (by decide : 5 ∣ 5) (t10 5 _ (by decide) d5)
        (by decide +kernel) (fun _ => f5)))
  have t12 : Track d 12 x12 := advance t11 (by decide)
    (certify (allowZero := true) (by decide : 11 ∣ 11)
      (t11 11 (List.range 11) (by decide) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      (by decide +kernel) (fun _ => f11))
  have t13 : Track d 13 x13 := advance t12 (by decide)
    ((show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd
      (forced (by decide : 4 ∣ 16) (evenTrack t12) (by decide +kernel))
      (forced (by decide : 3 ∣ 27) (threeTrack t12) (by decide +kernel)))
  have t14 : Track d 14 x14 := advance t13 (by decide)
    (certify (allowZero := true) (by decide : 13 ∣ 13)
      (t13 13 (List.range 13) (by decide) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      (by decide +kernel) (fun _ => f13))
  have t15 : Track d 15 x15 := advance t14 (by decide)
    ((show Nat.Coprime 2 7 by decide).mul_dvd_of_dvd_of_dvd
      (forced (by decide : 2 ∣ 16) (evenTrack t14) (by decide +kernel))
      (certify (allowZero := true) (by decide : 7 ∣ 7) (t14 7 _ (by decide) d7)
        (by decide +kernel) (fun _ => f7)))
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (forced (by decide : 2 ∣ 16) (evenTrack t15) (by decide +kernel))
    (forced (by decide : 3 ∣ 27) (threeTrack t15) (by decide +kernel))

/-- For y ≡ 1 (mod 6), the next two unreduced numerators starting at 3/y
are 2 and 1. The first new denominator y(y+2)/3 is always 1 modulo 4. -/
private lemma finish (z : ℕ) (hz : 6 ∣ z + 1) (h5 : 5 ∣ z) :
    ∃ index : ℕ, (((fun v : ℚ => v - 1 / ((sInf {c : ℕ | Odd c ∧ 1 / (c : ℚ) ≤ v} :
      ℕ) : ℚ))^[index]) ((3 : ℚ) / (z / 5 : ℕ))).num.natAbs < 2 := by
  let step := fun v : ℚ => v - 1 / ((sInf {c : ℕ | Odd c ∧ 1 / (c : ℚ) ≤ v} : ℕ) : ℚ)
  let y := z / 5
  have hy : y % 6 = 1 := by unfold y; omega
  let w := y * ((y + 2) / 3)
  have hw : w % 4 = 1 := by
    have h : 3 * w = y * (y + 2) := by
      unfold w
      rw [mul_left_comm, Nat.mul_div_cancel' (by omega : 3 ∣ y + 2)]
    have hp : 4 ∣ (y + 1) * (y + 1) :=
      mul_dvd_mul (by omega : 2 ∣ y + 1) (by omega : 2 ∣ y + 1)
    rw [show (y + 1) * (y + 1) = 3 * w + 1 by rw [h]; ring] at hp
    omega
  apply prepend (step := step) (class_edge 3 y 2 1 (by omega) (by decide) hy (by decide) (by decide))
  apply prepend (step := step) (class_edge 2 w 1 1 (by omega) (by decide) hw (by decide) (by decide))
  exact reached_unit step 1 _ (Nat.mul_pos (by omega : 0 < w) (by omega : 0 < (w + 1) / 2)) (one_dvd _)

theorem OMA.solution :
    OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro d _ h4 h9 h5 h7 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 f5 f11 f13 f7 g
  exact finish x15 (invariant d h4 (Or.inl h9) h5 h7 f5 f11 f13 f7) g
