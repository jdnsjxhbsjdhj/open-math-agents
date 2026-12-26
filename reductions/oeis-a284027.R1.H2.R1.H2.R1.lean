import OMAReductions.R_oeis_a284027_R1_H2_R1

-- Reduction oeis-a284027.R1.H2.R1.H2.R1 of step oeis-a284027.R1.H2.R1.H2
-- Credit: @ipt01titus

/-!
# Rule 782. Two possible failures of the axial rhythm

Read the first axial site at odd generations starting at 23. No two
consecutive readings can be live. Starting from a live reading, the next
one is dark. If the second one is also dark, the third one either completes
three dark readings or gives a return after six generations.

The two hypotheses separate these cases. Neither prescribes the phase of
any reading or refers to the diagonal implication. The proof also gives
the converse. The six-site certificate below drops (3,2) and (3,3) from
the patch of @thehalvo, allowing arbitrary input at (3,2) and (4,1).
-/

namespace OMA.R_oeis_a284027_R1_H2_R1_H2_R1
open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R1

/-- No two live odd readings are six generations apart. -/
def H1 : Prop := ∀ t : ℕ, 23 ≤ t → t % 2 = 1 →
    cell 782 t 1 0 = true → cell 782 (t+6) 1 0 = false

/-- Each block of three successive odd readings contains a live site. -/
def H2 : Prop := ∀ t : ℕ, 23 ≤ t → t % 2 = 1 →
    cell 782 t 1 0 = true ∨ cell 782 (t+2) 1 0 = true ∨ cell 782 (t+4) 1 0 = true

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a284027.R1.H1.lean (via LTS Wiki)
lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [cell_succ, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega)]
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    rw [cell_succ (t+1), ih (i+1) j (by omega), ih (i-1) j (by omega),
      ih i (j+1) (by omega), ih i (j-1) (by omega), cell_succ t i j]
    generalize cell 782 t i j = c
    generalize cell 782 t (i+1) j = e
    generalize cell 782 t (i-1) j = w
    generalize cell 782 t i (j+1) = n
    generalize cell 782 t i (j-1) = s
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a284027.R1.H1.lean (via LTS Wiki)
lemma origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cell_succ]
    norm_num only
    rw [ih, cell_neg_i t 1 0, cell_neg_j t 0 1, cell_swap t 1 0]
    cases cell 782 t 1 0 <;> rfl

/- The second axis site is always dark from 22. Track it separately.
The other five bits, in order, are (1,0), (1,1), (2,1), (2,2), (3,1). -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
lemma barrier : OMA.R_oeis_a284027_R1.H1 := by
  let ok (odd b d f x y : Bool) : Bool :=
    let codes : List ℕ := if odd then [5,6,10,13,18,21,26]
      else [2,4,7,10,12,15,18,20,23,26]
    codes.contains (b.toNat + 2*d.toNat + 4*f.toNat + 8*x.toNat + 16*y.toNat)
  let r (c e w n s : Bool) : Bool :=
    (782 : ℕ).testBit (c.toNat + 2*(e.toNat + w.toNat + n.toNat + s.toNat))
  have transition (t : ℕ) (i j : ℤ) :
      cell 782 (t+1) i j = r (cell 782 t i j) (cell 782 t (i+1) j)
        (cell 782 t (i-1) j) (cell 782 t i (j+1)) (cell 782 t i (j-1)) := rfl
  have oddToEven : ∀ b d f x y u v : Bool, ok true b d f x y = true →
      r false false b f f = false ∧
      ok false b (r d f b f b) f (r x u f u f) (r y v f u false) = true := by
    unfold ok r
    decide
  have evenToOdd : ∀ b d f x y : Bool, ok false b d f x y = true →
      ok true (r b false true d d) d (r f y d x false) x y = true := by
    unfold ok r
    decide
  let patch (t : ℕ) : Prop :=
    cell 782 t 2 0 = false ∧
    ok (decide (t%2=1)) (cell 782 t 1 0) (cell 782 t 1 1)
      (cell 782 t 2 1) (cell 782 t 2 2) (cell 782 t 3 1) = true
  have next (t : ℕ) (p : patch t) (h3 : cell 782 t 3 0 = false) : patch (t+1) := by
    obtain ⟨h2,hp⟩ := p
    unfold patch
    by_cases h : t%2=1
    · have hn : (t+1)%2≠1 := by omega
      simp only [h, decide_true, hn, decide_false] at hp ⊢
      rw [transition t 2 0, paired t 1 0 (by omega), transition t 1 1,
          paired t 2 1 (by omega), transition t 2 2, transition t 3 1]
      norm_num only
      rw [h2, h3, cell_neg_j t 2 1, cell_swap t 1 0, cell_swap t 2 1, cell_swap t 3 2]
      exact oddToEven _ _ _ _ _ _ _ hp
    · have hn : (t+1)%2=1 := by omega
      simp only [h, decide_false, hn, decide_true] at hp ⊢
      rw [paired t 2 0 (by omega), transition t 1 0, paired t 1 1 (by omega),
          transition t 2 1, paired t 2 2 (by omega), paired t 3 1 (by omega)]
      norm_num only
      rw [h2, origin, cell_neg_j t 1 1]
      exact ⟨rfl, evenToOdd _ _ _ _ _ hp⟩
  have initial : patch 22 := by
    unfold patch ok
    simp only [cell_eq_gridVal 22 le_rfl]
    decide
  have orbit (t : ℕ) (ht : 22 ≤ t) :
      patch t ∧ ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨initial,mid_base⟩
    | succ t ht ih =>
      refine ⟨next t ih.1 (ih.2 3 (by decide) (by omega)), mid_step t ?_ ih.2 ih.1.1⟩
      clear ih
      induction t, ht using Nat.le_induction with
      | base => exact inv_base
      | succ t ht prev => exact inv_step t ht prev
  intro t ht
  exact ⟨origin t,(orbit t ht).1.1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284027.R1.H2.R3.lean (via LTS Wiki)
/-- Two readings separated by two steps cannot both be live. -/
lemma noRepeat (t : ℕ) (ht : 22 ≤ t) (lit : cell 782 t 1 0 = true) :
    cell 782 (t+2) 1 0 = false := by
  have f := OMA.R_oeis_a284027_R1_H2_R1.axial_exclusion barrier t ht lit
  have d : cell 782 (t+1) 1 1 = true := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 1 0, f, lit]
    cases cell 782 t 1 1 <;> rfl
  rw [show t+2=(t+1)+1 by omega, cell_succ]
  norm_num only
  rw [cell_neg_j (t+1) 1 1, d, (barrier (t+1) (by omega)).2, origin]
  cases cell 782 (t+1) 1 0 <;> rfl

lemma at22 : cell 782 22 1 0 = true := by
  rw [cell_eq_gridVal 22 le_rfl]
  decide

lemma at25 : cell 782 25 1 0 = true := by
  have h23 : cell 782 23 1 0 = false := by
    rw [show 23=22+1 by decide, cell_succ]
    norm_num only
    simp only [cell_eq_gridVal 22 le_rfl]
    decide
  have f23 : cell 782 23 2 1 = true := by
    rw [show 23=22+1 by decide, cell_succ]
    norm_num only
    simp only [cell_eq_gridVal 22 le_rfl]
    decide
  have d24 : cell 782 24 1 1 = false := by
    rw [show 24=23+1 by decide, cell_succ]
    norm_num only
    rw [cell_swap 23 2 1, cell_swap 23 1 0, f23, h23]
    cases cell 782 23 1 1 <;> rfl
  rw [show 25=24+1 by decide, cell_succ]
  norm_num only
  rw [origin, (barrier 24 (by decide)).2, cell_neg_j 24 1 1, d24]
  cases cell 782 24 1 0 <;> rfl

/-- At a live reading the distance-two and distance-six sites are dark.
The coverage assumption therefore fixes the intervening reading. -/
lemma nextLive (h₁ : H1) (h₂ : H2) (t : ℕ) (ht : 23 ≤ t)
    (ho : t % 2 = 1) (lit : cell 782 t 1 0 = true) : cell 782 (t+4) 1 0 = true := by
  have h := h₂ (t+2) (by omega) (by omega)
  rw [noRepeat t (by omega) lit, show t+2+2=t+4 by omega,
      show t+2+4=t+6 by omega, h₁ t ht ho lit] at h
  simpa using h

lemma axial (h₁ : H1) (h₂ : H2) : OMA.R_oeis_a284027_R1.H2 := by
  have lit (k : ℕ) : cell 782 (25+4*k) 1 0 = true := by
    induction k with
    | zero => exact at25
    | succ k ih =>
      rw [show 25+4*(k+1)=25+4*k+4 by omega]
      exact nextLive h₁ h₂ _ (by omega) (by omega) ih
  have high (t : ℕ) (ht : 22 ≤ t) (phase : t%4=1 ∨ t%4=2) :
      cell 782 t 1 0 = true := by
    by_cases base : t=22
    · exact base.symm ▸ at22
    rcases phase with p | p
    · rw [show t=25+4*((t-25)/4) by omega]
      exact lit _
    · rw [show t=25+4*((t-25)/4)+1 by omega, paired _ _ _ (by omega)]
      exact lit _
  intro t ht
  by_cases h : t%4=1 ∨ t%4=2
  · exact (high t ht h).trans (decide_eq_true h).symm
  rw [decide_eq_false h]
  by_cases early : t=23
  · subst t
    exact (paired 23 1 0 (by decide)).symm.trans (noRepeat 22 le_rfl at22)
  rw [show t=t-2+2 by omega]
  exact noRepeat (t-2) (by omega) (high _ (by omega) (by omega))

/-- Both tests are necessary as well as sufficient for the step. -/
lemma criterion : OMA.R_oeis_a284027_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have clock := OMA.R_oeis_a284027_R1_H2_R1.main
      (OMA.R_oeis_a284027_R1_H2_R1.axial_exclusion barrier) h
    constructor
    · intro t ht ho hl
      rw [clock t (by omega), decide_eq_true_eq] at hl
      rw [clock _ (by omega), decide_eq_false_iff_not]
      omega
    · intro t ht ho
      rw [clock t (by omega), clock (t+2) (by omega), clock (t+4) (by omega)]
      simp only [decide_eq_true_eq]
      omega
  · rintro ⟨h₁,h₂⟩
    exact OMA.R_oeis_a284027_R1_H2_R1.diagonal_exclusion barrier (axial h₁ h₂)

theorem main : H1 → H2 → OMA.R_oeis_a284027_R1_H2_R1.H2 := by
  exact fun h₁ h₂ => criterion.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a284027_R1_H2_R1_H2_R1
