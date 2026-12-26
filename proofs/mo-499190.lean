import OMAStatements.S_mo_499190
open OMA.S_mo_499190
namespace EightGrid

def bit (n : ℤ) : Bool :=
  if n = 0 then false
  else if n % 8 = 0 then bit (n / 8)
  else decide (n % 8 = 3)
termination_by n.natAbs
decreasing_by omega

@[simp] lemma zero : bit 0 = false := by rw [bit]; rfl

lemma reduce (x : ℤ) : bit (8*x) = bit x := by
  by_cases h : x = 0
  · simp [h]
  rw [bit, if_neg (by omega), if_pos (by omega), show 8*x/8 = x by omega]

lemma off (x : ℤ) (h : x % 8 ≠ 0) : bit x = decide (x % 8 = 3) := by
  rw [bit, if_neg (by omega), if_neg h]

lemma inflate (i d : ℤ) (h : -4 ≤ d) (h' : d ≤ 4) :
    bit (8*i+d) = child (bit i) d := by
  by_cases hd : d = 0
  · simp [hd, child, reduce]
  rw [off _ (by omega), child, if_neg hd]
  simp only [show ((8*i + d) % 8 = 3) = (d = 3) by apply propext; omega]

lemma inside (i : ℤ) (b : Bool) : ∃ d : ℤ, -4 < d ∧ d < 4 ∧ bit (8*i+d) = b := by
  cases b
  · exact ⟨1, by decide, by decide, inflate i 1 (by decide) (by decide)⟩
  · exact ⟨3, by decide, by decide, inflate i 3 (by decide) (by decide)⟩

lemma around (i d : ℤ) (h : d = -4 ∨ d = 4 ∨ d = -1 ∨ d = 1) :
    bit (8*i+d) = false := by
  rw [inflate _ _ (by omega) (by omega), child, if_neg (by omega), decide_eq_false (by omega)]

lemma period (k : ℤ) (h : ∀ i, bit (i+k) = bit i) : k = 0 := by
  by_cases hk : k = 0
  · exact hk
  have hd : k % 8 = 0 := by
    by_contra hn
    have h3 : bit 3 = true := off 3 (by decide)
    by_cases e : (3+k) % 8 = 0
    · have a := h (3-k)
      rw [sub_add_cancel, h3, off _ (by omega), decide_eq_false (by omega)] at a
      contradiction
    · have a := h 3
      rw [off (3+k) e, decide_eq_false (by omega), h3] at a
      contradiction
  have r : k / 8 = 0 := period (k / 8) (by
    intro i
    rw [← reduce (i+k/8), show 8 * (i+k/8) = 8*i+k by omega, h, reduce])
  omega
termination_by k.natAbs
decreasing_by omega

lemma repeat_window (R : ℕ) : ∃ L : ℤ, 0 < L ∧ ∀ m i : ℤ, -(R:ℤ) ≤ i → i ≤ R →
    bit (i + (8*m+1)*L) = bit i := by
  induction R with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro m i h h'
    rw [show i = 0 by omega, zero, off _ (by omega), decide_eq_false (by omega)]
  | succ R ih =>
    obtain ⟨L, hL, hw⟩ := ih
    refine ⟨8*L, by omega, ?_⟩
    intro m i h h'
    rw [show i+(8*m+1)*(8*L) = i+8*((8*m+1)*L) by ring]
    by_cases hd : i % 8 = 0
    · have hi : i = 8*(i/8) := by omega
      rw [show i + 8*((8*m+1)*L) = 8*(i/8+(8*m+1)*L) by omega, reduce, hw m _ (by omega) (by omega)]
      exact (reduce (i/8)).symm.trans (congrArg bit hi.symm)
    · rw [off _ (by omega), off i hd, show (i+8*((8*m+1)*L)) % 8 = i % 8 by omega]
end EightGrid

open EightGrid

theorem OMA.solution : type_of% @OMA.S_mo_499190.main := by
  refine ⟨?_, ?_, ?_, bit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨⌊(x+4)/8⌋, ?_, ?_⟩
    · linarith [Int.floor_le ((x+4)/8)]
    · linarith [Int.lt_floor_add_one ((x+4)/8)]
  · intro x i j hi hi' hj hj'
    rcases lt_trichotomy i j with h | h | h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith
    · exact h
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
      linarith
  · intro n
    exact ⟨(n+4)/8, n-8*((n+4)/8), by omega, by omega, by omega⟩
  · simp [mark, blank]
  · intro i j d e hd hd' he he'
    exact Prod.ext (inflate i d hd hd') (inflate j e he he')
  · rintro i j ⟨u,v⟩
    obtain ⟨d,hd,hd',hu⟩ := inside i u
    obtain ⟨e,he,he',hv⟩ := inside j v
    exact ⟨d,e,hd,hd',he,he',Prod.ext hu hv⟩
  · intro i j d e hd he
    exact Prod.ext (around i d hd) (around j e he)
  · intro r s h
    simp only [mark, blank, Prod.mk.injEq] at h
    have hrs := (h 0 0).mpr ⟨EightGrid.zero,EightGrid.zero⟩
    simp only [zero_add] at hrs
    constructor
    · apply period
      intro i
      have hi := h i 0
      cases a : bit (i+r) <;> cases b : bit i <;>
        simp [a, b, hrs.2] at hi ⊢
    · apply period
      intro j
      have hj := h 0 j
      cases a : bit (j+s) <;> cases b : bit j <;>
        simp [a, b, hrs.1] at hj ⊢
  · intro R
    obtain ⟨L,hL,hw⟩ := repeat_window R
    exact ⟨L,hL,fun m n i j hi hi' hj hj' => Prod.ext (hw m i hi hi') (hw n j hj hj')⟩

