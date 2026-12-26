import OMAReductions.R_oeis_a284026_R1

-- Reduction oeis-a284026.R1.H2.R3 of step oeis-a284026.R1.H2
-- Credit: @ipt01titus

/-!
# A two-state test on the seventh diagonal for Rule 782

Read the three sites (6,1), (5,2), (4,3) at times t = 25 + 4k and t+2.
Of the 64 six-bit words, 20 always destroy the required phase (H1 excludes
these), 36 work unconditionally and 8 require a particular incoming state
(H2 tests just these eight). The state is determined solely by earlier words.
While the test succeeds it agrees with the cell (3,3) at the start of each block.
The converse theorem shows that excluding these failures loses no solutions.

The problem is due to Chai Wah Wu. Axis lemmas adapted from @adammcarter,
PR 222424, building on @NOELOO6, @bobcy2015, @RoaringRagnar, @qu1r0ra,
@thehalvo and @gabrielmontufar.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284026.R1.H2.R1.lean
-/

namespace OMA.R_oeis_a284026_R1_H2_R3
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R1.Rule782

namespace Axis
open OMA.R_oeis_a284026_R1 OMA.R_oeis_a284026_R1.Rule782

private lemma axis3 (t : ℕ) (ht : 22 ≤ t) : cell 782 t 3 0 = false :=
  (good safeAxis t ht).2 3 (by decide) (by omega)

private lemma swap01 (t : ℕ) : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
private lemma swap12 (t : ℕ) : cell 782 t 1 2 = cell 782 t 2 1 := cell_swap t 2 1
private lemma swap23 (t : ℕ) : cell 782 t 2 3 = cell 782 t 3 2 := cell_swap t 3 2
private lemma down1 (t : ℕ) : cell 782 t 1 (-1) = cell 782 t 1 1 := cell_neg_j t 1 1
private lemma down2 (t : ℕ) : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1

/-- An active axial cell forces the support cell to be active. -/
private lemma axis_forces_support (t : ℕ) (ht : 22 ≤ t)
    (hx : cell 782 t 1 0 = true) : cell 782 t 2 1 = true := by
  have hnext := (safeAxis (t + 1) (by omega)).2
  rw [cell_succ] at hnext
  norm_num only at hnext
  simp only [(safeAxis t ht).2, axis3 t ht, hx, down2] at hnext
  cases hz : cell 782 t 2 1
  · rw [hz] at hnext
    contradiction
  · rfl

/-- The axial cell is the negation of the diagonal cell one generation earlier. -/
private lemma axis_next (t : ℕ) (ht : 22 ≤ t) : cell 782 (t + 1) 1 0 = !cell 782 t 1 1 := by
  have hsafe := safeAxis t ht
  rw [cell_succ]
  norm_num only
  simp only [hsafe.1, hsafe.2, down1]
  cases cell 782 t 1 0 <;> cases cell 782 t 1 1 <;> rfl

private lemma diag_next (t : ℕ) (hz : cell 782 t 2 1 = true) :
    cell 782 (t + 1) 1 1 = cell 782 t 1 0 := by
  rw [cell_succ]
  norm_num only
  simp only [hz, swap01, swap12]
  cases cell 782 t 1 0 <;> cases cell 782 t 1 1 <;> rfl

private lemma diag_next_off (t : ℕ) (hx : cell 782 t 1 0 = false) :
    cell 782 (t + 1) 1 1 = (if cell 782 t 2 1 = true then false else cell 782 t 1 1) := by
  rw [cell_succ]
  norm_num only
  simp only [hx, swap01, swap12]
  cases cell 782 t 2 1 <;> cases cell 782 t 1 1 <;> rfl

/-- A firing is never repeated two generations later. -/
private lemma quiet (t : ℕ) (ht : 22 ≤ t) (hx : cell 782 t 1 0 = true) :
    cell 782 (t + 2) 1 0 = false := by
  rw [show t + 2 = (t + 1) + 1 by omega, axis_next (t + 1) (by omega),
    diag_next t (axis_forces_support t ht hx), hx]
  rfl

/-- A silent axial cell with an active support cell fires two generations later. -/
private lemma fire (t : ℕ) (ht : 22 ≤ t) (hx : cell 782 t 1 0 = false)
    (hz : cell 782 t 2 1 = true) : cell 782 (t + 2) 1 0 = true := by
  rw [show t + 2 = (t + 1) + 1 by omega, axis_next (t + 1) (by omega), diag_next t hz, hx]
  rfl

/-- Conversely, a silent odd generation followed by a firing needs the support cell. -/
private lemma support_of_fire (t : ℕ) (ht : 22 ≤ t) (odd : t % 2 = 1)
    (hx : cell 782 t 1 0 = false) (hf : cell 782 (t + 2) 1 0 = true) :
    cell 782 t 2 1 = true := by
  have c11 : cell 782 t 1 1 = true := by
    have e := axis_next t ht
    rw [Rule782Core.paired t 1 0 (by omega), hx] at e
    cases hc : cell 782 t 1 1
    · rw [hc] at e
      exact absurd e (by decide)
    · rfl
  rw [show t + 2 = (t + 1) + 1 by omega, axis_next (t + 1) (by omega),
    diag_next_off t hx, c11] at hf
  cases hz : cell 782 t 2 1
  · rw [hz] at hf
    exact absurd hf (by decide)
  · rfl

/-- The four-generation test: the fate of the support cell over two generations. -/
private lemma support_next (t : ℕ) (ht : 22 ≤ t) (odd : t % 2 = 1)
    (live : cell 782 t 2 1 = true) :
    cell 782 (t + 2) 2 1 = (!cell 782 t 1 0 || (!cell 782 t 3 2 && cell 782 t 4 1)) := by
  have upper : cell 782 (t + 1) 2 2 = cell 782 t 3 2 := by
    rw [cell_succ]
    norm_num only
    simp only [live, swap12, swap23]
    cases cell 782 t 2 2 <;> cases cell 782 t 3 2 <;> rfl
  have right : cell 782 (t + 1) 3 1 = (!cell 782 t 3 2 && !cell 782 t 4 1) := by
    rw [cell_succ]
    norm_num only
    simp only [live, axis3 t ht]
    cases cell 782 t 3 1 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl
  rw [show t + 2 = (t + 1) + 1 by omega, cell_succ]
  norm_num only
  simp only [right, diag_next t live, upper,
    (safeAxis (t + 1) (by omega)).2, Rule782Core.paired t 2 1 (by omega), live]
  cases cell 782 t 1 0 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl

private lemma support23 : cell 782 23 2 1 = true := by
  rw [show 23 = 22 + 1 by decide, cell_succ]
  norm_num only
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

private lemma half (t : ℕ) (ht : 22 ≤ t) (odd : t % 2 = 1)
    (a : cell 782 t 2 1 = true) (b : cell 782 t 1 0 = false) :
    cell 782 (t + 2) 2 1 = true ∧ cell 782 (t + 2) 1 0 = true := by
  refine ⟨?_, fire t ht b a⟩
  rw [support_next t ht odd a, b]
  rfl

/-- The parent step alone already fixes the support cell and the clock at odd times. -/
private lemma orbit_of_step (h : OMA.R_oeis_a284026_R1.H2) (k : ℕ) :
    (cell 782 (23 + 4 * k) 2 1 = true ∧ cell 782 (23 + 4 * k) 1 0 = false) ∧
    (cell 782 (25 + 4 * k) 2 1 = true ∧ cell 782 (25 + 4 * k) 1 0 = true) := by
  induction k with
  | zero => exact ⟨⟨support23, site23⟩, half 23 (by decide) (by decide) support23 site23⟩
  | succ k ih =>
    obtain ⟨_, _, b⟩ := ih
    have d : cell 782 (23 + 4 * (k + 1)) 1 0 = false := by
      have e := quiet (25 + 4 * k) (by omega) b
      rwa [show 25 + 4 * k + 2 = 23 + 4 * (k + 1) by ring] at e
    have c : cell 782 (23 + 4 * (k + 1)) 2 1 = true :=
      support_of_fire _ (by omega) (by omega) d (h _ (by omega) (by omega) d)
    refine ⟨⟨c, d⟩, ?_⟩
    have e := half _ (by omega) (by omega) c d
    rwa [show 23 + 4 * (k + 1) + 2 = 25 + 4 * (k + 1) by ring] at e

private lemma start (h : OMA.R_oeis_a284026_R1.H2) (k : ℕ) :
    cell 782 (25 + 4*k) 2 1 = true ∧ cell 782 (25 + 4*k + 2) 2 1 = true ∧
    cell 782 (25 + 4*k) 3 2 = false ∧ cell 782 (25 + 4*k) 4 1 = true := by
  obtain ⟨a, b⟩ := (orbit_of_step h k).2
  have c := (orbit_of_step h (k + 1)).1.1
  rw [show 23 + 4 * (k + 1) = 25 + 4*k + 2 by ring] at c
  refine ⟨a, c, ?_⟩
  have e := support_next (25 + 4*k) (by omega) (by omega) a
  rw [c, b] at e
  cases x : cell 782 (25 + 4*k) 3 2 <;> cases y : cell 782 (25 + 4*k) 4 1 <;>
    rw [x, y] at e <;> first | exact ⟨rfl, rfl⟩ | exact absurd e (by decide)

end Axis

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma seed : cell 782 25 3 2 = false ∧ cell 782 25 4 1 = true ∧
    cell 782 25 3 3 = true := by
  rw [show 25 = 22+1+1+1 by decide]
  simp only [cell_succ (22+1+1), cell_succ (22+1), cell_succ 22, cell_eq_gridVal 22 le_rfl]
  decide +kernel

/-- When (2,1) is live, two generations use just three inputs from diagonal seven. -/
private lemma layer (t : ℕ) (ht : 25 ≤ t) (odd : t % 2 = 1) (live : cell 782 t 2 1 = true) :
    let F := fun c e w n s : Bool =>
      (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
    let i := cell 782 t 3 2
    let j := cell 782 t 4 1
    let z := cell 782 t 6 1
    let y := cell 782 t 5 2
    let x := cell 782 t 4 3
    let a := F (cell 782 t 3 3) x i x i
    let b := F (cell 782 t 4 2) y i x j
    let c := F (cell 782 t 5 1) z j y false
    let d := !i && !j
    cell 782 (t+2) 3 2 = F i b i a d ∧ cell 782 (t+2) 4 1 = F j c d b false ∧
    cell 782 (t+2) 3 3 = a ∧ cell 782 (t+2) 4 2 = b ∧ cell 782 (t+2) 5 1 = c := by
  have upper : cell 782 (t+1) 2 2 = cell 782 t 3 2 := by
    rw [cell_succ]
    norm_num only
    simp only [live, Axis.swap12, Axis.swap23]
    cases cell 782 t 2 2 <;> cases cell 782 t 3 2 <;> rfl
  have right : cell 782 (t+1) 3 1 = (!cell 782 t 3 2 && !cell 782 t 4 1) := by
    rw [cell_succ]
    norm_num only
    simp only [live, Axis.axis3 t (by omega)]
    cases cell 782 t 3 1 <;> cases cell 782 t 3 2 <;> cases cell 782 t 4 1 <;> rfl
  have ax4 : cell 782 (t+1) 4 0 = false := (good safeAxis (t+1) (by omega)).2 4 (by decide) (by omega)
  have ax5 : cell 782 t 5 0 = false := (good safeAxis t (by omega)).2 5 (by decide) (by omega)
  dsimp only
  rw [show t+2 = t+1+1 by omega, Rule782Core.paired (t+1) 3 3 (by omega),
    Rule782Core.paired (t+1) 4 2 (by omega), Rule782Core.paired (t+1) 5 1 (by omega),
    Rule782Core.evolve (t+1) 3 2, Rule782Core.evolve (t+1) 4 1]
  norm_num only
  rw [ax4, upper, right, Rule782Core.paired t 3 2 (by omega), Rule782Core.paired t 4 1 (by omega),
    Rule782Core.evolve t 3 3, Rule782Core.evolve t 4 2, Rule782Core.evolve t 5 1]
  norm_num only
  rw [ax5, cell_swap t 4 3, Axis.swap23]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- Two applications of the layer formula. The old bits at (4,2) and (5,1) drop out
because (4,1) starts live. The only inner bit that has to be remembered is (3,3). -/
private lemma block (t : ℕ) (ht : 25 ≤ t) (odd : t % 2 = 1)
    (s : cell 782 t 2 1 = true) (s' : cell 782 (t+2) 2 1 = true)
    (p : cell 782 t 3 2 = false) (q : cell 782 t 4 1 = true) :
    let z := cell 782 t 6 1
    let y := cell 782 t 5 2
    let x := cell 782 t 4 3
    let u := cell 782 (t+2) 6 1
    let v := cell 782 (t+2) 5 2
    let w := cell 782 (t+2) 4 3
    let a := cell 782 t 3 3
    let ok := cell 782 (t+4) 3 2 = false ∧ cell 782 (t+4) 4 1 = true
    (ok ↔ ((w || (v && (x || y)) || (z && !y && !x && u && !v)) &&
      !(!z && !y && !x && u && v && w)) = true ∧
      (((!x && y && v && !w) || (!z && !y && !x && w && !(u && v))) = true → a = false) ∧
      ((z && !y && !x && u && !v && !w) = true → a = true)) ∧
    (ok → cell 782 (t+4) 3 3 = if x then false else if y then a else if w then !a else true) := by
  obtain ⟨i,j,e,g,h⟩ := layer t ht odd s
  obtain ⟨i',j',e',_,_⟩ := layer (t+2) (by omega) (by omega) s'
  simp only [p,q] at i j e g h
  simp only [i,j,e,g,h] at i' j' e'
  dsimp only
  rw [show t+4 = t+2+2 by omega, i', j', e']
  generalize cell 782 t 3 3 = a, cell 782 t 4 2 = r, cell 782 t 5 1 = l,
    cell 782 t 6 1 = z, cell 782 t 5 2 = y, cell 782 t 4 3 = x,
    cell 782 (t+2) 6 1 = u, cell 782 (t+2) 5 2 = v, cell 782 (t+2) 4 3 = w
  revert a r l z y x u v w
  decide +kernel

/-- Each word allows some incoming state. This test has no dependence on earlier blocks. -/
def H1 : Prop := ∀ k : ℕ,
  let t := 25 + 4*k
  let z := cell 782 t 6 1
  let y := cell 782 t 5 2
  let x := cell 782 t 4 3
  let u := cell 782 (t+2) 6 1
  let v := cell 782 (t+2) 5 2
  let w := cell 782 (t+2) 4 3
  ((w || (v && (x || y)) || (z && !y && !x && u && !v)) &&
    !(!z && !y && !x && u && v && w)) = true

/-- A state driven only by (4,3) and (5,2) meets the two requirements at sensitive words.
The recurrence fixes the entire state sequence, including at words excluded by H1. -/
def H2 : Prop := ∃ b : ℕ → Bool, b 0 = true ∧
  (∀ k : ℕ, let t := 25 + 4*k
            b (k+1) = if cell 782 t 4 3 then false else if cell 782 t 5 2 then b k
              else if cell 782 (t+2) 4 3 then !b k else true) ∧
  ∀ k : ℕ,
    let t := 25 + 4*k
    let z := cell 782 t 6 1
    let y := cell 782 t 5 2
    let x := cell 782 t 4 3
    let u := cell 782 (t+2) 6 1
    let v := cell 782 (t+2) 5 2
    let w := cell 782 (t+2) 4 3
    (((!x && y && v && !w) || (!z && !y && !x && w && !(u && v))) = true → b k = false) ∧
    ((z && !y && !x && u && !v && !w) = true → b k = true)

/-- Under the parent assertion the real diagonal bit supplies the unique required trace. -/
theorem necessary (h : OMA.R_oeis_a284026_R1.H2) : H1 ∧ H2 := by
  have works (k : ℕ) :
      let t := 25 + 4*k
      cell 782 (t+4) 3 2 = false ∧ cell 782 (t+4) 4 1 = true := by
    dsimp only
    rw [show 25 + 4*k + 4 = 25 + 4*(k+1) by ring]
    exact (Axis.start h (k+1)).2.2
  have tests (k : ℕ) := by
    obtain ⟨s,r,p,q⟩ := Axis.start h k
    exact (block _ (by omega) (by omega) s r p q).1.mp (works k)
  refine ⟨fun k => (tests k).1, fun k => cell 782 (25 + 4*k) 3 3, seed.2.2, ?_,
    fun k => (tests k).2⟩
  intro k
  obtain ⟨s,r,p,q⟩ := Axis.start h k
  dsimp only
  rw [show 25 + 4*(k+1) = 25 + 4*k + 4 by ring]
  exact (block _ (by omega) (by omega) s r p q).2 (works k)

/-- Induct on whole words, carrying the two phase cells and synchronizing the memory. -/
theorem main : H1 → H2 → OMA.R_oeis_a284026_R1.H2 := by
  rintro h1 ⟨b, b0, step, test⟩
  have run (k : ℕ) :
      let t := 25 + 4*k
      cell 782 t 2 1 = true ∧ cell 782 t 1 0 = true ∧
      cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true ∧ cell 782 t 3 3 = b k := by
    induction k with
    | zero =>
      have f := Axis.half 23 (by decide) (by decide) Axis.support23 site23
      rw [b0]
      exact ⟨f.1, f.2, seed⟩
    | succ k ih =>
      obtain ⟨s,a,p,q,m⟩ := ih
      have s' := Axis.support_next (25 + 4*k) (by omega) (by omega) s
      rw [a,p,q] at s'
      have r := Axis.half _ (by omega) (by omega) s' (Axis.quiet _ (by omega) a)
      have B := block _ (by omega) (by omega) s s' p q
      dsimp only at B
      rw [m] at B
      have ok := B.1.mpr ⟨h1 k, test k⟩
      dsimp only
      rw [show 25 + 4*(k+1) = 25 + 4*k + 4 by ring, step k]
      exact ⟨r.1, r.2, ok.1, ok.2, B.2 ok⟩
  intro t ht odd off
  by_cases ht' : t % 4 = 1
  · obtain ⟨k,rfl⟩ : ∃ k, t = 25 + 4*k := ⟨(t-25)/4, by omega⟩
    exact absurd ((run k).2.1.symm.trans off) (by decide)
  · obtain ⟨k,hk⟩ : ∃ k, t+2 = 25 + 4*k := ⟨(t-23)/4, by omega⟩
    rw [hk]
    exact (run k).2.1

theorem step_iff : OMA.R_oeis_a284026_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => main h.1 h.2⟩

end OMA.R_oeis_a284026_R1_H2_R3
