import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H3.R1.H4.R1
-- Credit: @para1lel
-- H1 := ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,     (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →     (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →     ∀ W ∈ ({{5,11,19,23,31,43,47,61,71},       {5,11,19,23,31,43,47,61,113}} : Finset (Finset ℕ)), T.filter (· ≤ 127) ≠ W

-- For a support known through 127, the unfinished prime factors are the ones
-- which divide none of the shifts r + 1 yet. The two windows leave ternary
-- costs 6 and 5, hence at most zero and one further units below 2^88.
-- The bounded checkpoint argument is adapted from @astandrik.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.lean#L321-L327 (via LTS Wiki)
open Finset
open private SharpCheck.Inv SharpCheck.tablesOf FastSharp.runOf BalanceProfile.Data from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private abbrev ProfileState := ℕ × ℕ × List ℕ × ℕ × ℕ

private def ClosedAt (st : ProfileState) : Prop :=
  ∀ T : Finset ℕ, BalanceProfile.Data 12 8 (2^88) T →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

private theorem ofChecked {st : ProfileState} {frontier : List ProfileState}
    (done : ∀ s ∈ frontier, ClosedAt s)
    (cert : FastSharp.runOf 12 8 88 (SharpCheck.tablesOf 8 88) frontier
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : ClosedAt st := by
  intro T c inv
  have cut := BalanceProfile.sharp_cuts (s := 12) (v := 8) (bits := 88) c (by decide)
  refine SharpCheck.run_sound c (by decide) cut frontier
    (fun s mem represented => done s mem T c represented)
    96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ?_ inv
  rw [← FastSharp.runOf_eq 12 8 88 (SharpCheck.tablesOf 8 88)]
  exact cert

private theorem finished : ∀ st ∈ ([] : List ProfileState), ClosedAt st := by
  simp

private theorem prepend {st : ProfileState} {tail : List ProfileState}
    (h : ClosedAt st) (hs : ∀ y ∈ tail, ClosedAt y) :
    ∀ y ∈ st :: tail, ClosedAt y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact h
  · exact hs y hmem

private def profile000 : ProfileState :=
  (821772509925628276899840, 513067803935218522636085,
    [15823, 8191, 607, 71, 61, 47], 15823, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed000 : ClosedAt profile000 :=
  ofChecked (st := profile000)
    finished (by decide +kernel)

private def profile001 : ProfileState :=
  (634194002225213126737920, 395947099402954773425345,
    [12211, 8191, 607, 61, 47, 23], 12211, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed001 : ClosedAt profile001 :=
  ofChecked (st := profile001)
    finished (by decide +kernel)

private def profile002 : ProfileState :=
  (51932034247069532160, 32425444222664382395,
    [8191, 607, 71, 61, 47, 43, 23], 8191, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed002 : ClosedAt profile002 :=
  ofChecked (st := profile002)
    (prepend closed001 (prepend closed000 finished)) (by decide +kernel)

private def profile003 : ProfileState :=
  (10426578370560, 6521692495835,
    [71, 61, 47, 43, 23, 19], 127, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed003 : ClosedAt profile003 :=
  ofChecked (st := profile003)
    (prepend closed002 finished) (by decide +kernel)

private def profile004 : ProfileState :=
  (3573978825644027412480, 2233677354334911203455,
    [1531, 367, 113, 61, 47, 43], 1531, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed004 : ClosedAt profile004 :=
  ofChecked (st := profile004)
    finished (by decide +kernel)

private def profile005 : ProfileState :=
  (2332884350942576640, 1458966266711241805,
    [383, 367, 113, 61, 47, 43], 383, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed005 : ClosedAt profile005 :=
  ofChecked (st := profile005)
    (prepend closed004 finished) (by decide +kernel)

private def profile006 : ProfileState :=
  (18848174287654210158974730240, 11769561159960420105514989115,
    [5503, 1471, 751, 487, 383, 113], 5503, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed006 : ClosedAt profile006 :=
  ofChecked (st := profile006)
    finished (by decide +kernel)

private def profile007 : ProfileState :=
  (6339359649300480, 3975384922918915,
    [383, 113, 61, 47, 43, 23], 383, 6)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed007 : ClosedAt profile007 :=
  ofChecked (st := profile007)
    (prepend closed006 finished) (by decide +kernel)

private def profile008 : ProfileState :=
  (6075219663912960, 3809311401334835,
    [367, 113, 61, 47, 43], 367, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed008 : ClosedAt profile008 :=
  ofChecked (st := profile008)
    (prepend closed005 finished) (by decide +kernel)

private def profile009 : ProfileState :=
  (16508749086720, 10379595099005,
    [113, 61, 47, 43, 23], 127, 5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem closed009 : ClosedAt profile009 :=
  ofChecked (st := profile009)
    (prepend closed008 (prepend closed007 finished)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1.H1 := by
  intro p hp h400 hmod hlarge T hT hbalance W listed equal
  have normBalance : (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-12)*3^8*(∏ r ∈ T, r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using hbalance
  have c := BalanceProfile.extract (s := 12) (v := 8) (B := 2^88)
    hp h400 hmod (by omega) (by omega) hT normBalance
  simp only [Finset.mem_insert, Finset.mem_singleton] at listed
  rcases listed with rfl | rfl
  · apply closed003 T c
    unfold profile003 SharpCheck.Inv
    dsimp only
    rw [equal]
    decide +kernel
  · apply closed009 T c
    unfold profile009 SharpCheck.Inv
    dsimp only
    rw [equal]
    decide +kernel

