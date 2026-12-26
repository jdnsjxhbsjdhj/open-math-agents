import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1

-- Credit: @GTXFerrari

/-!
# Odd first crossings of A262922 via exact integer intervals

The small cases through n = 65536 are proved here. The remaining two
estimates use only the projected C orbit and its running coefficients S,D.
Starting with S=0, D=1, add D to S on addition and multiply D by the gcd
on division. Across such a window, D * A(end) = A(start) + n*S.

A positive multiplier b with n*(b*S % D + 6*b) < D excludes this whole
window. In fact b*A(start) + n*(b*S % D) is then a positive multiple of
D strictly below D. For fixed R and starting C the estimate concerns
only one deterministic sequence. There is no quantification over an
auxiliary scaled increment, a parity condition or a denominator history.

The two open bounds use the two possible starting points from #369974.
For small R it is helpful to discard the initial segment ending at 2048,
since many different initial C values give the same new starting value.
-/

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Bounded R. Restart the coefficient accumulation at index 2048. -/
def H1 : Prop :=
  let run := fun (R start x len : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
      (fun j z =>
        let i := start + j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  ∀ R x N : ℕ, 4 ≤ R → R ≤ 125 → 0 < x → x ≤ 6*(504+R)+1 → 2^180 ≤ N →
    let y := (run R 504 x 1544).1
    ∃ len : ℕ, 2048+len ≤ N ∧
      let z := run R 2048 y len
      ∃ b : ℕ, 0 < b ∧ N*(z.2.1*b % z.2.2 + 6*b) < z.2.2

/-- Large R. Here the initial C value is fixed, independently of R. -/
def H2 : Prop :=
  let run := fun (R start x len : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
      (fun j z =>
        let i := start + j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  ∀ R N : ℕ, 126 ≤ R → R ≤ N+7 → 65536 < N →
    ∃ len : ℕ, 1+len ≤ N ∧
      let z := run R 1 1 len
      ∃ b : ℕ, 0 < b ∧ N*(z.2.1*b % z.2.2 + 6*b) < z.2.2

lemma reject {n x y S D b : ℕ} (hx : 0 < x) (cap : x ≤ 6*n)
    (e : D*y = x + n*S) (hb : 0 < b)
    (gap : n*(S*b % D + 6*b) < D) : False := by
  have eq : x*b+n*(S*b % D)+D*(n*(S*b/D)) = D*(y*b) := by
    calc
      _ = x*b+n*(S*b % D + D*(S*b/D)) := by ring
      _ = (x+n*S)*b := by rw [Nat.mod_add_div]; ring
      _ = D*(y*b) := by rw [← e, Nat.mul_assoc]
  have hdiv : D ∣ x*b+n*(S*b % D) := by
    have t : D ∣ x*b+n*(S*b % D)+D*(n*(S*b/D)) := ⟨y*b, eq⟩
    exact (Nat.dvd_add_iff_left (dvd_mul_right D (n*(S*b/D)))).mpr t
  have le := Nat.le_of_dvd (show 0 < x*b+n*(S*b % D) by positivity) hdiv
  apply gap.not_ge
  calc
    D ≤ x*b+n*(S*b % D) := le
    _ ≤ 6*n*b+n*(S*b % D) := Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _
    _ = n*(S*b % D + 6*b) := by ring

lemma transport {R L n : ℕ} {C A : ℕ → ℕ}
    (step : ∀ i, L ≤ i → i < n →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ A (i+1)=A i+n) ∨
      (1<g ∧ C (i+1)*g=C i ∧ A (i+1)*g=A i))
    {start : ℕ} (low : L ≤ start) :
    let run := fun (R start x len : ℕ) =>
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
        (fun j z =>
          let i := start + j
          let g := z.1.gcd i
          if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
          else (z.1/g, z.2.1, g*z.2.2)) len
    ∀ m : ℕ, start+m ≤ n →
      let z := run R start (C start) m
      z.1 = C (start+m) ∧ z.2.2 * A (start+m) = A start + n*z.2.1 := by
  intro run m
  induction m with
  | zero => simp [run]
  | succ m ih =>
    intro bound
    obtain ⟨hc,ha⟩ := ih (by omega)
    let z := run R start (C start) m
    change z.1 = C (start+m) at hc
    change z.2.2 * A (start+m) = A start + n*z.2.1 at ha
    let g := (C (start+m)).gcd (start+m)
    let w := if z.1.gcd (start+m) = 1 then
      (z.1+(start+m)+R,z.2.1+z.2.2,z.2.2) else
      (z.1/(z.1.gcd (start+m)),z.2.1,z.1.gcd (start+m)*z.2.2)
    change w.1 = C (start+m+1) ∧ w.2.2 * A (start+m+1) = A start+n*w.2.1
    rcases step (start+m) (by omega) (by omega) with ⟨hu,ec,ea⟩ | ⟨hu,ec,ea⟩
    · dsimp only [w]
      rw [hc, if_pos hu]
      exact ⟨ec.symm, by dsimp only; rw [ea, mul_add, ha]; ring⟩
    · dsimp only [w]
      rw [hc, if_neg (by omega : (C (start+m)).gcd (start+m) ≠ 1)]
      have hg : 0 < g := by unfold g; omega
      refine ⟨?_,?_⟩
      · exact (Nat.div_eq_of_eq_mul_left hg ec.symm)
      · change g*z.2.2*A (start+m+1) = _
        calc
          _ = z.2.2 * (A (start+m+1)*g) := by ring
          _ = _ := by rw [show A (start+m+1)*g = A (start+m) from ea, ha]

/- Check the early window by computing a candidate multiplier with
nineteen Euclidean steps, then checking the actual inequality. -/
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 16384 in
theorem early :
    let run := fun (R start x len : ℕ) =>
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
        (fun j z =>
          let i := start + j
          let g := z.1.gcd i
          if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
          else (z.1/g, z.2.1, g*z.2.2)) len
    ∀ R : ℕ, 126 ≤ R → R ≤ 65543 →
      let z := run R 1 1 119
      ∃ b : ℕ, 0 < b ∧ 65536 * (z.2.1*b % z.2.2 + 6*b) < z.2.2 := by
  intro run
  let seek := fun (S D : ℕ) =>
    let r := S % D
    (Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (r,D-r,1,1)
      (fun _ z =>
        let u := z.1
        let v := z.2.1
        let b := z.2.2.1
        let d := z.2.2.2
        if 65536*(u+6*b) < D then z
        else if v ≤ u then (u%v,v,b+(u/v)*d,d)
        else (u,v-((v-1)/u)*u,b,d+((v-1)/u)*b)) 19).2.2.1
  let check := fun R : ℕ =>
    let z := run R 1 1 119
    let b := seek z.2.1 z.2.2
    decide (0 < b ∧ 65536 * (z.2.1*b % z.2.2 + 6*b) < z.2.2)
  have blocks : ∀ j < 128, ∀ k < 512, check (126+j*512+k) = true := by
    intro j hj
    interval_cases j <;> unfold check run seek <;> decide +kernel
  intro R lo hi
  have ok := blocks ((R-126)/512) (by omega) ((R-126)%512) (by omega)
  rw [show 126 + (R - 126) / 512 * 512 + (R-126)%512 = R by omega] at ok
  exact ⟨_,of_decide_eq_true ok⟩

/-- The small-crossing exclusion makes no parity assumption. -/
lemma initial_range {R n : ℕ} {C A : ℕ → ℕ} (hr : 126 ≤ R)
    (hrn : R ≤ n+7) (hc : C 1 = 1) (ha : 0 < A 1) (cap : A 1 ≤ 6*n)
    (start : (R-7)*A 1 < n)
    (step : ∀ i, 1 ≤ i → i < n →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ A (i+1)=A i+n) ∨
      (1<g ∧ C (i+1)*g=C i ∧ A (i+1)*g=A i)) :
    65536 < n := by
  by_contra! hn
  have small : 1+119 ≤ n := by
    have h := Nat.mul_le_mul_left (R-7) ha
    omega
  obtain ⟨b,hb,hw⟩ := early R hr (by omega)
  have e := (transport step (le_refl 1) 119 small).2
  rw [hc] at e
  exact reject ha cap e hb (lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) hw)

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro short long R L n C A hr _ _ hn lim _ init point _ _ step
  rcases init with ⟨rfl, hc, hR, first, _⟩ | ⟨rfl,hR,big⟩
  · obtain ⟨_,ha,cap,_⟩ := point 1 le_rfl (by omega)
    have bound := initial_range hR lim hc ha cap first step
    obtain ⟨len,hlen,b,hb,wit⟩ := long R n hR lim bound
    have move := (transport step (le_refl 1) len hlen).2
    rw [hc] at move
    exact reject ha cap move hb wit
  · have far : 2048 ≤ n := by omega
    obtain ⟨pos,_,cap,le,_⟩ := point 504 le_rfl (by omega)
    have upper : C 504 ≤ 6*(504+R)+1 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
      calc
        n*C 504 ≤ (504+R)*A 504+n := le
        _ ≤ (504+R)*(6*n)+n := Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _
        _ = _ := by ring
    obtain ⟨len,hlen,b,hb,wit⟩ := short R (C 504) n hr hR pos upper big
    have start := (transport step (le_refl 504) 1544 (by omega)).1
    change _ = C 2048 at start
    have move := (transport step (show 504 ≤ 2048 by decide) len hlen).2
    rw [← start] at move
    obtain ⟨_,ha,hcap,_⟩ := point 2048 (by decide) far
    exact reject ha hcap move hb wit

end OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1_H2_R1
