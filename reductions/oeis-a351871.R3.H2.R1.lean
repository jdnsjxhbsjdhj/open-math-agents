import OMAReductions.R_oeis_a351871_R3

/-!
# Return to two even terms in A351871

Mixed parity costs at most two shifts; the diagonal even case costs one.
Then a uniform bound on the even-even trajectory itself supplies the
positive finite-prefix weights of the parent reduction.
-/

namespace OMA.R_oeis_a351871_R3_H2_R1
open OMA.S_oeis_a351871 OMA.R_oeis_a351871_R3

/-- Boundedness from strictly increasing, positive even starting pairs. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → x < y → Even x → Even y → ∃ B, ∀ i, term x y i ≤ B

/-- Boundedness from strictly decreasing, positive even starting pairs. -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < y → y < x → Even x → Even y → ∃ B, ∀ i, term x y i ≤ B

section Assembly

private theorem even_step {x y : ℕ} (h : Odd (x+y)) : Even (term x y 2) := by
  let g := x.gcd y
  let q := (x+y)/g
  have hm : q*g = x+y := Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
  have ho : Odd (q*g) := hm ▸ h
  obtain ⟨hq,hg⟩ := Nat.odd_mul.mp ho
  exact hg.add_odd hq

private theorem prepend {x y : ℕ}
    (h : ∃ B, ∀ i, term y (term x y 2) i ≤ B) : ∃ B, ∀ i, term x y i ≤ B := by
  obtain ⟨B,hB⟩ := h
  refine ⟨max x B, ?_⟩
  intro i
  cases i with
  | zero => exact le_max_left _ _
  | succ i =>
    have eq := congrArg Prod.fst (rebase x y 1 i)
    change term y (term x y 2) i = term x y (1+i) at eq
    rw [Nat.add_comm] at eq
    rw [← eq]
    exact (hB i).trans (le_max_right _ _)

private theorem bound_even (ha : H1) (hd : H2) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (ex : Even x) (ey : Even y) :
    ∃ B, ∀ i, term x y i ≤ B := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact ha x y hx h ex ey
  · have hstep : term x x 2 = x+2 := by
      change x.gcd x + (x+x)/x.gcd x = x+2
      rw [Nat.gcd_self,← two_mul,Nat.mul_div_cancel _ hx]
    apply prepend
    rw [hstep]
    exact ha x (x+2) hx (by omega) ex (ex.add (by decide))
  · exact hd x y hy h ex ey

private theorem bound_odd_even (ha : H1) (hd : H2) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (ox : Odd x) (ey : Even y) :
    ∃ B, ∀ i, term x y i ≤ B := by
  apply prepend
  exact bound_even ha hd hy (term_pos hx hy 2) ey (even_step (ox.add_even ey))

theorem main : H1 → H2 → OMA.R_oeis_a351871_R3.H2 := by
  intro ha hd x y hx hy hm
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hb : ∃ B, ∀ i, term x y i ≤ B := by
    rcases Nat.even_or_odd x with ex | ox <;> rcases Nat.even_or_odd y with ey | oy
    · exact bound_even ha hd hx' hy' ex ey
    · apply prepend
      have hsum : Odd (x+y) := by rw [add_comm]; exact oy.add_even ex
      exact bound_odd_even ha hd hy' (term_pos hx' hy' 2) oy (even_step hsum)
    · exact bound_odd_even ha hd hx' hy' ox ey
    · exact (hm ⟨ox,oy⟩).elim
  obtain ⟨B,hB⟩ := hb
  obtain ⟨hpos,hstep,_⟩ := trajectory hx' hy'
  refine ⟨B,fun L => ⟨term x y,?_⟩⟩
  intro i hi
  refine ⟨term_pos hx' hy' i,hB i,fun _ => ?_⟩
  rw [hstep]
  let d := min ((term x y i).gcd (term x y (i+1)))
    ((term x y i + term x y (i+1)) / (term x y i).gcd (term x y (i+1)))
  have hm : d*1 ≤ d*d := Nat.mul_le_mul_left d (hpos i)
  have hd2 : d ≤ d^2 := by simpa only [mul_one,pow_two] using hm
  exact Nat.add_le_add_left hd2 _

end Assembly

end OMA.R_oeis_a351871_R3_H2_R1
