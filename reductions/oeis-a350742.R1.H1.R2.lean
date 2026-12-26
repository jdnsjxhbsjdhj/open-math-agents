import OMAReductions.R_oeis_a350742_R1
import Mathlib

-- Reduction oeis-a350742.R1.H1.R2 of step oeis-a350742.R1.H1
-- Credit: @Genbox

/-
The two consecutive additions k², (k+1)² at even k produce a peak x.
The invariant x ≤ U(k) = 4k² - 12k + 42 is preserved even if the
peak is only halved once. For k ≥ 4, U(k) is strictly less than
twice the sum of those two squares, so x is the largest dyadic lift
of its odd part below or at U(k). This gives a deterministic inverse.

Starting with any proposed odd minimum, undo the pairs in decreasing
order down to k = 4. Every actual minimum must give the seed 7.
H1 and H2 ask for eventual failure of this arithmetic test, separately
for a return to 1 and for fixed larger odd minima.
-/

namespace OMA.R_oeis_a350742_R1_H1_R2

open OMA.S_oeis_a350742 OMA.R_oeis_a350742_R1



private lemma peak_bound {x k : ℕ} (h : x + 12*k ≤ 4*k^2 + 42)
    (hy : ordCompl[2] x ≤ x / 2) :
    ordCompl[2] x + (k+2)^2 + (k+3)^2 + 12*(k+2) ≤ 4*(k+2)^2 + 42 := by
  have hh : 2 * ordCompl[2] x ≤ x := by omega
  linarith only [h, hh]

private lemma half_le {x : ℕ} (hp : 0 < x) (h : x % 2 = 0) : ordCompl[2] x ≤ x / 2 := by
  rw [← Nat.ordCompl_div_of_dvd Nat.prime_two (Nat.dvd_of_mod_eq_zero h)]
  exact Nat.le_of_dvd (by omega) (Nat.ordCompl_dvd _ _)

private lemma odd_part_odd {x : ℕ} (hp : 0 < x) : ordCompl[2] x % 2 = 1 := by
  have nd := Nat.not_dvd_ordCompl Nat.prime_two hp.ne'
  omega


private lemma recover_peak {x f U : ℕ} (h0 : 0 < x) (h1 : f < x) (h2 : x ≤ U)
    (h3 : U < 2 * f) :
    let y := ordCompl[2] x
    y * 2 ^ Nat.log 2 (U / y) = x := by
  intro y
  have hy : 0 < y := Nat.ordCompl_pos 2 h0.ne'
  have hx : 2 ^ x.factorization 2 * y = x := Nat.ordProj_mul_ordCompl_eq_self x 2
  have hlog : Nat.log 2 (U / y) = x.factorization 2 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rwa [Nat.le_div_iff_mul_le hy, hx]
    · rw [Nat.div_lt_iff_lt_mul hy, pow_succ', mul_assoc, hx]
      omega
  rw [hlog, mul_comm, hx]


private lemma backward (t : ℕ) (j : ℕ)
    (hj : (step^[t] (1, 0)).2 = 2*j) (lo : 2 ≤ j) :
    let undo := fun y i : ℕ =>
      let k := 2*(i+2)
      if y % 2 = 1 then
        y * 2 ^ Nat.log 2 ((4*k^2 + 42 - 12*k) / y) - (k^2 + (k+1)^2)
      else 0
    let z := ordCompl[2] ((step^[t] (1, 0)).1 + (2*j+1)^2)
    z % 2 = 1 ∧ (List.range (j-1)).reverse.foldl undo z = 7 := by
  intro undo
  let Q : ℕ → ℕ → Prop := fun r y =>
    y % 2 = 1 ∧
    y + (2*r)^2 + (2*r+1)^2 + 12*(2*r) ≤ 4*(2*r)^2 + 42 ∧
    (r = 0 → y = 1) ∧ (r = 1 → y = 1) ∧
    (2 ≤ r → (List.range (r-2)).reverse.foldl undo y = 7)
  have square (r : ℕ) : (2*r)^2 % 2 = 0 := by
    rw [Nat.pow_mod, show 2*r % 2 = 0 by omega]
  have update (r y : ℕ) (h : Q r y) :
      Q (r+1) (ordCompl[2] (y + (2*r)^2 + (2*r+1)^2)) := by
    obtain ⟨oy, upper, seed0, seed1, prev⟩ := h
    let x := y + (2*r)^2 + (2*r+1)^2
    have xpos : 0 < x := by unfold x; omega
    have even : x % 2 = 0 := by
      unfold x
      have e : (2*r+1)^2 % 2 = 1 := by
        rw [Nat.pow_mod, show (2*r+1) % 2 = 1 by omega]
      have := square r
      omega
    have oz := odd_part_odd xpos
    refine ⟨oz, ?_, by omega, ?_, ?_⟩
    · rw [show 2*(r+1) = 2*r+2 by ring, show 2*r+2+1 = 2*r+3 by ring]
      exact peak_bound upper (half_le xpos even)
    · intro e
      have : r = 0 := by omega
      subst r
      rw [seed0 rfl]
      change ordCompl[2] 2 = 1
      rw [halve 2 (by decide) (by decide), stop _ (by decide)]
    · intro e
      by_cases small : r = 1
      · subst r
        rw [seed1 rfl]
        change ordCompl[2] 14 = 7
        rw [halve 14 (by decide) (by decide), stop _ (by decide)]
      have hr : 2 ≤ r := by omega
      let f := (2*r)^2 + (2*r+1)^2
      let U := 4*(2*r)^2 + 42 - 12*(2*r)
      have left : f < x := by unfold f x; omega
      have right : x ≤ U := by unfold U x; omega
      have tight : U < 2*f := by
        have nz : 12*(2*r) ≤ 4*(2*r)^2 + 42 := by omega
        unfold U f
        have sub := Nat.sub_add_cancel nz
        nlinarith
      have recovered := recover_peak xpos left right tight
      have one : undo (ordCompl[2] x) (r-2) = y := by
        unfold undo
        dsimp only
        rw [if_pos oz, Nat.sub_add_cancel hr]
        change ordCompl[2] x * 2 ^ Nat.log 2 (U / ordCompl[2] x) - f = y
        rw [recovered]
        unfold x f
        omega
      rw [show r+1-2 = (r-2)+1 by omega, List.range_succ, List.reverse_append]
      change (List.range (r-2)).reverse.foldl undo (undo (ordCompl[2] x) (r-2)) = 7
      rw [one]
      exact prev hr
  have inv (u : ℕ) : let s := step^[u] (1, 0)
      (∃ r y : ℕ, s = (y+(2*r)^2, 2*r) ∧ Q r y) ∨
      (∃ r : ℕ, s.2 = 2*r+1 ∧ Q (r+1) (ordCompl[2] s.1)) := by
    induction u with
    | zero =>
      left
      refine ⟨0, 1, rfl, ?_⟩
      simp [Q]
    | succ u ih =>
      rw [state_succ]
      rcases ih with ⟨r,y,eq,h⟩ | ⟨r,eq,h⟩
      · rw [eq]
        have ne : (y+(2*r)^2) % 2 ≠ 0 := by
          have oy := h.1
          have := square r
          omega
        right
        refine ⟨r, ?_⟩
        simp only [step, if_neg ne]
        exact ⟨trivial, update r y h⟩
      · dsimp only
        rw [step]
        split
        next he =>
          right
          refine ⟨r, eq, ?_⟩
          rwa [← halve _ (pos u) he]
        next he =>
          left
          rw [stop _ he] at h
          refine ⟨r+1, (step^[u] (1,0)).1, ?_, h⟩
          rw [eq, show 2*r+1+1 = 2*(r+1) by ring]
  rcases inv t with ⟨r,y,eq,h⟩ | ⟨r,eq,_⟩
  · rw [eq] at hj ⊢
    change 2*r = 2*j at hj
    have : r = j := by omega
    subst r
    have z := update j y h
    exact ⟨z.1, by rw [show j-1 = j+1-2 by omega]; exact z.2.2.2.2 (by omega)⟩
  · omega

private lemma strip {y : ℕ} (h : y % 2 = 1) (e : ℕ) :
    ordCompl[2] (y * 2^e) = y := by
  induction e with
  | zero => rw [pow_zero, mul_one, stop _ (by omega)]
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    have pos : 0 < y := by omega
    rw [halve _ (by positivity) (by omega), Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact ih

/-- Each nonzero output of the inverse has at most one preimage.
Thus the seed test is exact, with no reference to a halving schedule. -/
theorem exact_test (t j : ℕ) (hj : (step^[t] (1, 0)).2 = 2*j) (lo : 2 ≤ j) :
    let undo := fun y i : ℕ =>
      let k := 2*(i+2)
      if y % 2 = 1 then
        y * 2 ^ Nat.log 2 ((4*k^2 + 42 - 12*k) / y) - (k^2 + (k+1)^2)
      else 0
    ∀ m : ℕ, (List.range (j-1)).reverse.foldl undo m = 7 ↔
      m = ordCompl[2] ((step^[t] (1, 0)).1 + (2*j+1)^2) := by
  intro undo
  have right (m i : ℕ) (good : undo m i ≠ 0) :
      let k := 2*(i+2)
      ordCompl[2] (undo m i + (k^2 + (k+1)^2)) = m := by
    intro k
    unfold undo at good ⊢
    dsimp only at good ⊢
    split at good
    next odd =>
      rw [if_pos odd, Nat.sub_add_cancel (Nat.le_of_not_gt (fun h => good (Nat.sub_eq_zero_of_le h.le)))]
      exact strip odd _
    next => contradiction
  have zero (l : List ℕ) : l.foldl undo 0 = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons, show undo 0 i = 0 by simp [undo]]
      exact ih
  have unique (l : List ℕ) (m n : ℕ) (hm : l.foldl undo m = 7)
      (hn : l.foldl undo n = 7) : m = n := by
    induction l generalizing m n with
    | nil => exact hm.trans hn.symm
    | cons i l ih =>
      rw [List.foldl_cons] at hm hn
      have eq := ih _ _ hm hn
      have ne : undo m i ≠ 0 := by
        intro e
        rw [e, zero] at hm
        contradiction
      have ne' : undo n i ≠ 0 := eq ▸ ne
      have h := right m i ne
      dsimp only at h
      rw [eq] at h
      exact h.symm.trans (right n i ne')
  intro m
  have ok := (backward t j hj lo).2
  exact ⟨fun h => unique _ _ _ h ok, fun e => e.symm ▸ ok⟩

def H1 : Prop :=
  let undo := fun y i : ℕ =>
    let k := 2*(i+2)
    if y % 2 = 1 then
      y * 2 ^ Nat.log 2 ((4*k^2 + 42 - 12*k) / y) - (k^2 + (k+1)^2)
    else 0
  ∃ J : ℕ, ∀ j ≥ J, j % 2 = 0 →
    (List.range (j-1)).reverse.foldl undo 1 ≠ 7

def H2 : Prop :=
  let undo := fun y i : ℕ =>
    let k := 2*(i+2)
    if y % 2 = 1 then
      y * 2 ^ Nat.log 2 ((4*k^2 + 42 - 12*k) / y) - (k^2 + (k+1)^2)
    else 0
  ∀ m : ℕ, 1 < m → m % 2 = 1 → ∃ J : ℕ, ∀ j ≥ J, j % 2 = 0 →
    (List.range (j-1)).reverse.foldl undo m ≠ 7

theorem main : H1 → H2 → OMA.R_oeis_a350742_R1.H1 := by
  intro one larger B
  let undo := fun y i : ℕ =>
    let k := 2*(i+2)
    if y % 2 = 1 then
      y * 2 ^ Nat.log 2 ((4*k^2 + 42 - 12*k) / y) - (k^2 + (k+1)^2)
    else 0
  have uniform (b : ℕ) : ∃ J : ℕ, ∀ j ≥ J, j % 2 = 0 →
      ∀ m < b, m % 2 = 1 → (List.range (j-1)).reverse.foldl undo m ≠ 7 := by
    induction b with
    | zero => exact ⟨0, by intros; omega⟩
    | succ b ih =>
      obtain ⟨J, good⟩ := ih
      by_cases ob : b % 2 = 1
      · have hb : ∃ L : ℕ, ∀ j ≥ L, j % 2 = 0 →
            (List.range (j-1)).reverse.foldl undo b ≠ 7 := by
          by_cases h : b = 1
          · subst b; exact one
          · exact larger b (by omega) ob
        obtain ⟨L, avoid⟩ := hb
        refine ⟨max J L, ?_⟩
        intro j hj even m hm om
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with l | rfl
        · exact good j (by omega) even m l om
        · exact avoid j (by omega) even
      · refine ⟨J, ?_⟩
        intro j hj even m hm om
        exact good j hj even m (by omega) om
  obtain ⟨J,hJ⟩ := uniform B
  refine ⟨2*J+4, ?_⟩
  intro t s lo _ r
  let j := s.2 / 2
  have eq : s.2 = 2*j := by unfold j; omega
  let m := ordCompl[2] (s.1 + (2*j+1)^2)
  have odd : m % 2 = 1 := odd_part_odd (by positivity)
  have hit := (exact_test t j eq (by omega) m).mpr rfl
  rw [eq]
  change B ≤ m
  by_contra small
  exact hJ j (by omega) (by omega) m (by omega) odd hit

end OMA.R_oeis_a350742_R1_H1_R2
