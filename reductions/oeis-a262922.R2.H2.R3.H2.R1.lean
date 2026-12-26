import OMAReductions.R_oeis_a262922_R2_H2_R3
import Mathlib

-- Reduction of oeis-a262922.R2.H2.R3.H2
-- Credit: @gaogentleman-beep
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @GTXFerrari for the prefix coefficients, residue criterion and Euclidean search.

/-!
# A262922. Dyadic certificates for a late reset

If an integer window ends at J then 2^R ≤ 384 J. The estimate follows by
bounding (i+R) W_i − J C_i up to the last addition. Each remaining division
reduces W by a factor of at least two.

The three coordinates of run are the value C and the prefix coefficients S,D.
After len operations, D W_{2+len} = W_2 + S J. For J < 122 the endpoint
determines W_2 exactly. Otherwise a positive b with U (S b mod D + 6 b) < D
rules out every window ending between 2+len and U. The kernel verifies the
short cases and two certificates per input, covering every J through 2^256.

Above that bound we ask for one uniform certificate per dyadic block, start
and offset R. At most 8k+16 operations need to be inspected at bit length k.
The two remaining estimates have no auxiliary W, terminal equality, or
quantification over the possible J in the block. They are sufficient
conditions. No assertion of their truth is needed for this reduction.
-/

namespace A262922.Late

-- If every step from 2 to J were a division, the initial budget would fail.
lemma latePowLarge (J : ℕ) (hJ : 18 ≤ J) :
    6 * (J : ℤ) < (2 : ℤ) ^ (J - 2) := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 2 = n - 2 + 1 by omega, pow_succ]
    omega

-- In a division step the difference (i+R) W - C J is divided by g
-- and then increased by the new W.
lemma lateBoundDiv (i R J C W c w g : ℤ)
    (hJ : 0 ≤ J) (hg : 2 ≤ g) (hW : W ≤ 6 * J)
    (hc : c * g = C) (hw : w * g = W)
    (hb : (i + R) * W < C * J + 6 * W + 6 * J) :
    (i + 1 + R) * w < c * J + 6 * w + 6 * J := by
  have hs := mul_le_mul_of_nonneg_left hg (show 0 ≤ 6 * J by omega)
  have he : (i + 1 + R) * w * g < (c * J + 6 * w + 6 * J) * g := by
    linear_combination hb + hW + hs + (i + R - 5) * hw - J * hc
  by_contra! hn
  exact (not_le.mpr he) (mul_le_mul_of_nonneg_right hn (by omega))

-- At an addition followed by a suffix of divisions, the output satisfies
-- c = w. Hence its remaining distance to J is at least R - 6.
lemma lateBoundAdd (i R J : ℕ) (C W : ℤ)
    (hb : ((i : ℤ) + R) * W < C * J + 6 * W + 6 * J)
    (he : C + i + R = W + J)
    (hp : 0 < W + J)
    (hm : (2 : ℤ) ^ (J - (i + 1)) ≤ 6 * (J : ℤ)) :
    2 ^ R ≤ 384 * J := by
  have hs : ((i : ℤ) + 1 + R - J) * (W + J) < 7 * (W + J) := by
    linear_combination hb + (J : ℤ) * he
  have hk : (i : ℤ) + 1 + R - J < 7 := by
    by_contra! hn
    exact (not_le.mpr hs) (mul_le_mul_of_nonneg_right hn hp.le)
  have hR : R ≤ J - (i + 1) + 6 := by omega
  have hN : (2 : ℕ) ^ (J - (i + 1)) ≤ 6 * J := by exact_mod_cast hm
  calc
    2 ^ R ≤ 2 ^ (J - (i + 1) + 6) := Nat.pow_le_pow_right (by decide) hR
    _ = 2 ^ (J - (i + 1)) * 64 := by rw [pow_add]; rfl
    _ ≤ 384 * J := by omega

theorem capR (R J : ℕ) (hR : 4 ≤ R) (hJ : 18 ≤ J) (C W : ℕ → ℤ)
    (hseed : C 2 = R ∨ C 2 = (R:ℤ)+2 ∨ C 2 = 2*(R:ℤ) ∨ C 2 = 2*(R:ℤ)+2)
    (hEnd : W J = C J)
    (hstep : ∀ i : ℕ, 2 ≤ i → i < J →
      let g := (C i).gcd (i:ℤ)
      if g = 1 then C (i+1) = C i + i + R ∧ W (i+1) = W i + J
      else C (i+1) * (g:ℤ) = C i ∧ W (i+1) * (g:ℤ) = W i)
    (hlo : (J:ℤ) ≤ W 2) (hhi : W 2 ≤ 6*(J:ℤ))
    (hbox : ∀ i, 2 ≤ i → i ≤ J → 0 ≤ W i ∧ W i ≤ 6*(J:ℤ))
    (hinit : ((R:ℤ)-4)*W 2 < (C 2+6)*J) :
    2 ^ R ≤ 384 * J := by
  -- The last implication propagates backwards through every division.
  have pref : ∀ i : ℕ, 2 ≤ i → i ≤ J →
      0 < C i ∧ 0 < W i ∧
      ((i : ℤ) + R) * W i < C i * J + 6 * W i + 6 * J ∧
      (C i = W i → (2 : ℤ) ^ (J - i) ≤ W i → 2 ^ R ≤ 384 * J) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      refine ⟨by omega, by omega, ?_, ?_⟩
      · push_cast
        linarith only [hinit]
      · intro _ hp
        exact False.elim ((not_le.mpr (latePowLarge J hJ)) (hp.trans hhi))
    | succ i hi ih =>
      intro hij
      have hiJ : i < J := by omega
      obtain ⟨hc, hw, hb, hu⟩ := ih hiJ.le
      have hs := hstep i hi hiJ
      dsimp only at hs
      by_cases hg : (C i).gcd (i : ℤ) = 1
      · rw [if_pos hg] at hs
        obtain ⟨hc', hw'⟩ := hs
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [hc', hw']
          push_cast
          have htop := (hbox (i+1) (by omega) hij).2
          rw [hw'] at htop
          linarith only [hb, htop]
        · intro he hp
          rw [hc', hw'] at he
          exact lateBoundAdd i R J (C i) (W i) hb he (by omega)
            (hp.trans (hbox (i+1) (by omega) hij).2)
      · rw [if_neg hg] at hs
        obtain ⟨hc', hw'⟩ := hs
        let g := (C i).gcd (i : ℤ)
        change g ≠ 1 at hg
        change C (i+1) * (g : ℤ) = C i at hc'
        change W (i+1) * (g : ℤ) = W i at hw'
        have hg0 : g ≠ 0 := by
          intro hz
          rw [hz] at hw'
          norm_num at hw'
          omega
        have hg2 : 2 ≤ (g : ℤ) := by omega
        have hc1 : 0 < C (i+1) := by
          by_contra! hn
          have := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ (g : ℤ) by omega)
          omega
        have hw1 : 0 < W (i+1) := by
          by_contra! hn
          have := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ (g : ℤ) by omega)
          omega
        refine ⟨hc1, hw1, ?_, ?_⟩
        · push_cast
          exact lateBoundDiv i R J (C i) (W i) (C (i+1)) (W (i+1)) g
            (by omega) hg2 (hbox i hi hiJ.le).2 hc' hw' hb
        · intro he hp
          apply hu
          · rw [← hc', ← hw', he]
          · rw [show J - i = J - (i + 1) + 1 by omega, pow_succ, ← hw']
            exact mul_le_mul hp hg2 (by norm_num) hw1.le
  have h := pref J (by omega) le_rfl
  exact h.2.2.2 hEnd.symm (by rw [Nat.sub_self, pow_zero]; have := h.2.1; omega)

end A262922.Late

namespace A262922.Late

-- Credit: @GTXFerrari (coefficient recurrence and natural-number transport)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @gaogentleman-beep (integer-valued projection starting at index two)

/-- Starting at index two, the first coordinate of the natural-number
recurrence is the actual projected value. Its other two coordinates encode
the effect of these same operations on the integer trajectory W. -/
theorem transport (R J : ℕ) (C W : ℕ → ℤ) (x : ℕ) (hx : C 2 = (x : ℤ))
    (hstep : ∀ i : ℕ, 2 ≤ i → i < J →
      let g := (C i).gcd (i:ℤ)
      if g = 1 then C (i+1) = C i + i + R ∧ W (i+1) = W i + J
      else C (i+1) * (g:ℤ) = C i ∧ W (i+1) * (g:ℤ) = W i)
    (len : ℕ) (hle : 2+len ≤ J) :
    let run := fun (R x len : ℕ) =>
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
        (fun j z =>
          let i := 2+j
          let g := z.1.gcd i
          if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
          else (z.1/g, z.2.1, g*z.2.2)) len
    let z := run R x len
    C (2+len) = (z.1 : ℤ) ∧ (z.2.2 : ℤ) * W (2+len) = W 2 + (z.2.1 : ℤ)*J := by
  intro run
  induction len with
  | zero => simp [run, hx]
  | succ m ih =>
    obtain ⟨hc, hw⟩ := ih (by omega)
    let z := run R x m
    change C (2+m) = (z.1 : ℤ) at hc
    change (z.2.2 : ℤ) * W (2+m) = W 2 + (z.2.1 : ℤ)*J at hw
    let w := if z.1.gcd (2+m) = 1 then
      (z.1+(2+m)+R, z.2.1+z.2.2, z.2.2) else
      (z.1/(z.1.gcd (2+m)), z.2.1, z.1.gcd (2+m)*z.2.2)
    change C (2+m+1) = (w.1 : ℤ) ∧ (w.2.2 : ℤ) * W (2+m+1) = W 2 + (w.2.1 : ℤ)*J
    have st := hstep (2+m) (by omega) (by omega)
    simp only [hc, Int.gcd_natCast_natCast] at st
    dsimp only [w]
    by_cases hu : z.1.gcd (2+m) = 1
    · rw [if_pos hu] at st ⊢
      constructor
      · simpa only [Nat.cast_add] using st.1
      · dsimp only
        rw [st.2, mul_add, hw, Nat.cast_add]
        ring
    · rw [if_neg hu] at st ⊢
      have hg := Nat.gcd_pos_of_pos_right z.1 (show 0 < 2+m by omega)
      constructor
      · dsimp only
        apply mul_right_cancel₀ (show (z.1.gcd (2+m) : ℤ) ≠ 0 by exact_mod_cast hg.ne')
        rw [st.1, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left z.1 (2+m))]
      · dsimp only
        rw [Nat.cast_mul]
        calc
          _ = (z.2.2 : ℤ) * (W (2+m+1) * (z.1.gcd (2+m) : ℤ)) := by ring
          _ = _ := by rw [st.2, hw]

end A262922.Late

namespace A262922.Late

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
theorem short :
    let run := fun (R x len : Nat) =>
      Nat.rec (motive := fun _ => Nat × Nat × Nat) (x,0,1)
        (fun j z =>
          let i := 2+j
          let g := z.1.gcd i
          if g=1 then (z.1+i+R,z.2.1+z.2.2,z.2.2)
          else (z.1/g,z.2.1,g*z.2.2)) len
    ∀ R x J : Nat, 4 ≤ R → R ≤ 264 →
      (x = R ∨ x = R+2 ∨ x = 2*R ∨ x = 2*R+2) → 18 ≤ J → J < 122 →
      let z := run R x (J-2)
      ¬ (J+J*z.2.1 ≤ z.2.2*z.1 ∧ z.2.2*z.1 ≤ 6*J+J*z.2.1) := by
  intro run
  let block := fun (R : Nat) =>
    [R,R+2,2*R,2*R+2].all fun x =>
      (List.range 104).all fun k =>
        let J := k+18
        let z := run R x (J-2)
        !(Nat.ble (J+J*z.2.1) (z.2.2*z.1) && Nat.ble (z.2.2*z.1) (6*J+J*z.2.1))
  let passed := fun n => ∀ R : Nat, 4 ≤ R → R < n+4 → block R = true
  have extend {n : Nat} (last : block (n+4) = true) (prior : passed n) : passed (n+1) := by
    intro R lo hi
    by_cases eq : R = n+4
    · exact eq.symm ▸ last
    · exact prior R lo (by omega)
  have full : passed 261 := by
    repeat (apply extend; · decide +kernel)
    intro R lo hi
    omega
  intro R x J hR hr hx hJ hj
  have q := full R hR (by omega)
  unfold block at q
  rw [List.all_eq_true] at q
  have h := q x (by simpa using hx)
  rw [List.all_eq_true] at h
  have e := h (J-18) (List.mem_range.mpr (by omega))
  rw [show J-18+18=J by omega] at e
  intro z hbad
  have no : ∀ b : Bool, (!b) = true → ¬ b = true := by decide
  exact no _ e (by simpa only [z, Bool.and_eq_true, Nat.ble_eq] using hbad)

end A262922.Late

namespace A262922.Late

private theorem extendMultipliers (test : Nat → Bool) {n : Nat}
    (last : test (n+4) = true) (prior : ∀ j < n, test (j+4) = true) :
    ∀ j < n+1, test (j+4) = true := by
  intro j hj
  by_cases eq : j = n
  · exact eq.symm ▸ last
  · exact prior j (by omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
/-- Two positive multipliers exclude both ranges of possible terminal indices. -/
theorem multipliers :
  let run := fun (R x len : Nat) =>
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (x,0,1)
      (fun j z =>
        let i := 2+j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  ∀ R x : Nat, 4 ≤ R → R ≤ 264 →
    (x = R ∨ x = R+2 ∨ x = 2*R ∨ x = 2*R+2) →
    (∃ len : ℕ, len ≤ 120 ∧
     let z := run R x len
     ∃ b : Nat, 0 < b ∧ 65536 * (z.2.1*b % z.2.2 + 6*b) < z.2.2) ∧
    (∃ len : ℕ, len ≤ 766 ∧
     let z := run R x len
     ∃ b : Nat, 0 < b ∧ 2^256 * (z.2.1*b % z.2.2 + 6*b) < z.2.2) := by
  intro run
  let seek := fun (U fuel S D : Nat) =>
    let r := S % D
    (Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat) (r,D-r,1,1)
      (fun _ z =>
        let u := z.1
        let v := z.2.1
        let b := z.2.2.1
        let d := z.2.2.2
        if U*(u+6*b) < D then z
        else if v ≤ u then (u%v,v,b+(u/v)*d,d)
        else (u,v-((v-1)/u)*u,b,d+((v-1)/u)*b)) fuel).2.2.1
  let check := fun (R x : Nat) =>
    let z := run R x 120
    let b := seek 65536 18 z.2.1 z.2.2
    let w := run R x 766
    let d := seek (2^256) 176 w.2.1 w.2.2
    decide (0 < b ∧ 65536*(z.2.1*b % z.2.2 + 6*b) < z.2.2) &&
      decide (0 < d ∧ 2^256*(w.2.1*d % w.2.2 + 6*d) < w.2.2)
  let test := fun R : Nat => [R,R+2,2*R,2*R+2].all (check R)
  have blocks : ∀ j < 261, test (j+4) = true := by
    repeat (apply extendMultipliers test; · unfold test check seek run; decide +kernel)
    intro j hj
    omega
  intro R x lo hi hx
  have ok := blocks (R-4) (by omega)
  rw [show R-4+4 = R by omega] at ok
  have mem : x ∈ [R,R+2,2*R,2*R+2] := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hx
  have both := List.all_eq_true.mp ok x mem
  unfold check at both
  rw [Bool.and_eq_true] at both
  obtain ⟨h₁, h₂⟩ := both
  exact ⟨⟨120, le_rfl, _, of_decide_eq_true h₁⟩, ⟨766, le_rfl, _, of_decide_eq_true h₂⟩⟩

end A262922.Late

-- Credit: @GTXFerrari for the coefficient recurrence, reject and Euclidean certificates.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @gaogentleman-beep for the dyadic window and integer estimates.
namespace A262922.Late

lemma residue_reject {n x y S D b : ℕ} (hx : 0 < x) (cap : x ≤ 6*n)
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

/-- In a dyadic block J ≤ 2^k, only the offsets up to k+8 are possible. -/
lemma bound_exponent {R J k : ℕ} (h : 2^R ≤ 384 * J) (hj : J ≤ 2^k) : R ≤ k+8 := by
  by_contra! hR
  have h' : 2^(k+9) ≤ (2:ℕ)^R :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add, show (2:ℕ)^9=512 by decide] at h'
  have hpos : 0 < (2:ℕ)^k := by positivity
  omega

lemma prefix_fits (k : ℕ) (hk : 10 ≤ k) : 2 + (8*(k+1)+16) ≤ (2:ℕ)^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ]
    omega

lemma exclude_window {J D S U : ℕ} {X Y : ℤ}
    (hj : 0 < J) (lo : (J:ℤ) ≤ X) (hi : X ≤ 6*(J:ℤ)) (hy : 0 ≤ Y)
    (eq : (D:ℤ)*Y = X + (S:ℤ)*J) (hu : J ≤ U)
    (cert : ∃ b : ℕ, 0 < b ∧ U*(S*b % D + 6*b) < D) : False := by
  obtain ⟨b,hb,hw⟩ := cert
  have hp : 0 < X := by omega
  have et : (D:ℤ)*(Y.toNat:ℤ) = (X.toNat:ℤ) + (J:ℤ)*S := by
    rw [Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hp.le, eq, mul_comm (S:ℤ)]
  have en : D*Y.toNat = X.toNat + J*S := by exact_mod_cast et
  exact residue_reject (by omega) (by omega) en hb
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) hw)

/-- At the terminal index the coefficient window determines W 2 exactly. -/
lemma short_necessary {J D S c : ℕ} {x : ℤ}
    (lo : (J:ℤ) ≤ x) (hi : x ≤ 6*(J:ℤ))
    (e : (D:ℤ)*c = x + (S:ℤ)*J) :
    J + J*S ≤ D*c ∧ D*c ≤ 6*J+J*S := by
  rw [mul_comm (S:ℤ)] at e
  have h : (J:ℤ) + J*(S:ℤ) ≤ D*(c:ℤ) ∧ D*(c:ℤ) ≤ 6*J+J*(S:ℤ) := by omega
  exact_mod_cast h

end A262922.Late

namespace OMA.R_oeis_a262922_R2_H2_R3_H2_R1

/-- The dyadic estimate for even offsets R. -/
def H1 : Prop :=
  let run := fun (R x len : Nat) =>
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (x,0,1)
      (fun j z =>
        let i := 2+j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  ∀ k R x : ℕ, 257 ≤ k → 4 ≤ R → R ≤ k+8 → Even R →
    (x = R ∨ x = R+2 ∨ x = 2*R ∨ x = 2*R+2) →
    ∃ len : ℕ, len ≤ 8*k+16 ∧
      let z := run R x len
      ∃ b : ℕ, 0 < b ∧ 2^k * (z.2.1*b % z.2.2 + 6*b) < z.2.2

/-- The dyadic estimate for odd offsets R. -/
def H2 : Prop :=
  let run := fun (R x len : Nat) =>
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (x,0,1)
      (fun j z =>
        let i := 2+j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  ∀ k R x : ℕ, 257 ≤ k → 4 ≤ R → R ≤ k+8 → Odd R →
    (x = R ∨ x = R+2 ∨ x = 2*R ∨ x = 2*R+2) →
    ∃ len : ℕ, len ≤ 8*k+16 ∧
      let z := run R x len
      ∃ b : ℕ, 0 < b ∧ 2^k * (z.2.1*b % z.2.2 + 6*b) < z.2.2

open A262922.Late

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a262922_R2_H2_R3.H2 := by
  intro evenCase oddCase R J hr hj C W seed last step lo hi box initial
  have cap := capR R J hr hj C W seed last step lo hi box initial
  obtain ⟨x,hx,hseed⟩ : ∃ x : ℕ, C 2 = (x:ℤ) ∧
      (x = R ∨ x = R+2 ∨ x = 2*R ∨ x = 2*R+2) := by
    exact ⟨(C 2).toNat, by omega, by omega⟩
  let run := fun (R x len : Nat) =>
    Nat.rec (motive := fun _ => Nat × Nat × Nat) (x,0,1)
      (fun j z =>
        let i := 2+j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  have forbid (len U : ℕ) (hl : 2+len ≤ J) (hu : J ≤ U)
      (cert : let z := run R x len
              ∃ b : ℕ, 0 < b ∧ U * (z.2.1*b % z.2.2 + 6*b) < z.2.2) : False := by
    let z := run R x len
    have eq : (z.2.2:ℤ) * W (2+len) = W 2 + (z.2.1:ℤ)*J :=
      (transport R J C W x hx step len hl).2
    exact exclude_window (by omega) lo hi (box (2+len) (by omega) hl).1 eq hu cert
  by_cases small : J ≤ 2^256
  · have hr' : R ≤ 264 := bound_exponent cap small
    by_cases h : J < 122
    · let z := run R x (J-2)
      have eq : C (2+(J-2)) = (z.1:ℤ) ∧
          (z.2.2:ℤ)*W (2+(J-2)) = W 2 + (z.2.1:ℤ)*J :=
        transport R J C W x hx step (J-2) (by omega)
      rw [show 2+(J-2)=J by omega, last] at eq
      obtain ⟨hc, e⟩ := eq
      rw [hc] at e
      exact short R x J hr hr' hseed hj h (short_necessary lo hi e)
    obtain ⟨⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩ := multipliers R x hr hr' hseed
    by_cases mid : J ≤ 65536
    · exact forbid p 65536 (by omega) mid ha
    · exact forbid q (2^256) (by omega) small hb
  · let k := Nat.log 2 J + 1
    have hk : 257 ≤ k := by
      have h : 256 ≤ Nat.log 2 J := Nat.le_log_of_pow_le (by decide) (by omega)
      omega
    have hu : J ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) J).le
    have hl : 2 + (8*k + 16) ≤ J :=
      (prefix_fits (Nat.log 2 J) (by omega)).trans (Nat.pow_log_le_self _ (by omega))
    have hr' := bound_exponent cap hu
    rcases Nat.even_or_odd R with he | ho
    · obtain ⟨len,hw,cert⟩ := evenCase k R x hk hr hr' he hseed
      exact forbid len (2^k) (by omega) hu cert
    · obtain ⟨len,hw,cert⟩ := oddCase k R x hk hr hr' ho hseed
      exact forbid len (2^k) (by omega) hu cert

end OMA.R_oeis_a262922_R2_H2_R3_H2_R1
