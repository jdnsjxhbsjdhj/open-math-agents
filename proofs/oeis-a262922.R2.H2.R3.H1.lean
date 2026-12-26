import OMAReductions.R_oeis_a262922_R2_H2_R3
import Mathlib

-- Proof of oeis-a262922.R2.H2.R3.H1
-- Credit: @gaogentleman-beep
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @GTXFerrari for the initial crossing, stable half and odd parity arguments.

/-!
# Unbounded projected denominators for early resets

A kernel check finds a starting index L for each input. The rational denominator
there exceeds 2L and is divisible by 4 or 30, according to the parity of R.
The first subsequent return to a denominator at most the index would give a
constant denominator n throughout the last half. Every ordinary gcd there is
coprime to n. A power of two (odd R) or an odd 3,5-smooth number (even R)
forces an addition inconsistent with parity at a neighboring even index.
-/

namespace A262922.ShiftH1

/-- Search the first few states, writing the rational slope as a/b. -/
def seek (R : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, C, a, b =>
    if (2*m < b && 8 ≤ b && b % (if R%2 = 0 then 30 else 4) == 0) then true
    else if C*b == a*m then seek R fuel (m+1) a 0 1
    else
      let g := C.gcd m
      if g == 1 then seek R fuel (m+1) (C+m+R) (a+b) b
      else
        let e := a.gcd g
        seek R fuel (m+1) (C/g) (a/e) (b*(g/e))

/-- Use direct natural number operations when reducing the closed test in the kernel. -/
private def fastStep (R : Nat) (run : Nat → Nat → Nat → Nat → Bool) (m C a b : Nat) : Bool :=
  bif Nat.beq (Nat.mod b (bif Nat.beq (Nat.mod R 2) 0 then 30 else 4)) 0 &&
      Nat.ble 8 b && Nat.ble (Nat.succ (Nat.add m m)) b then true
  else
    let n := Nat.succ m
    bif Nat.beq (Nat.mul C b) (Nat.mul a m) then run n a 0 1
    else
      let g := Nat.gcd C m
      bif Nat.beq g 1 then run n (Nat.add (Nat.add C m) R) (Nat.add a b) b
      else
        let e := Nat.gcd a g
        run n (Nat.div C g) (Nat.div a e) (Nat.mul b (Nat.div g e))

private def fast (R f : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ _ => false) (fun _ => fastStep R) f

private theorem fast_eq (R f : Nat) : fast R f = seek R f := by
  induction f with
  | zero => rfl
  | succ k ih =>
    rw [show fast R (k+1) = fastStep R (fast R k) from rfl, ih]
    funext m C a b
    rw [fastStep, seek]
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
      Nat.beq_eq_true_eq, decide_eq_true_eq, Nat.two_mul, Nat.lt_iff_add_one_le,
      and_assoc, and_comm]
    rfl

private def block (R : Nat) : Bool :=
  (List.range 17).all fun i =>
    (List.range (6*(i+1))).all fun y => fast R 286 (i+2) (y+1) 0 1

/-- Accumulate the checks in separate kernel reductions, one value of R at a time. -/
private def Passed (n : Nat) : Prop :=
  ∀ R : Nat, 4 ≤ R → R < n+4 → block R = true

private theorem extend {n : Nat} (last : block (n+4) = true) (prior : Passed n) :
    Passed (n+1) := by
  intro R lo hi
  by_cases eq : R = n+4
  · exact eq.symm ▸ last
  · exact prior R lo (by omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
private theorem allChecked : Passed 104 := by
  repeat (apply extend; · decide +kernel)
  intro R lo hi
  omega

theorem checked (R j x : Nat) (hr : 4 ≤ R) (hr' : R ≤ 107)
    (hj : 1 ≤ j) (hj' : j ≤ 17) (hx : 1 ≤ x) (hx' : x ≤ 6*j) :
    seek R 286 (j+1) x 0 1 = true := by
  have h := allChecked R hr (by omega)
  rw [block, List.all_eq_true] at h
  have t := h (j-1) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at t
  have u := t (x-1) (List.mem_range.mpr (by omega))
  rw [fast_eq, show j-1+2 = j+1 by omega, show x-1+1 = x by omega] at u
  exact u

end A262922.ShiftH1

namespace A262922.ShiftH1

/-- A positive divisor of the slope cancels against its numerator before the
remaining cofactor is multiplied into the denominator. -/
private theorem seek_division {a b g : ℕ} {v w : ℚ}
    (hb : 0 < b) (hg : 0 < g) (hc : a.Coprime b)
    (hv : v * (b : ℚ) = (a : ℚ)) (hw : w * (g : ℚ) = v) :
    let e := a.gcd g
    0 < b * (g/e) ∧ (a/e).Coprime (b * (g/e)) ∧
      w * ((b * (g/e) : ℕ) : ℚ) = ((a/e : ℕ) : ℚ) := by
  let e := a.gcd g
  have he : 0 < e := Nat.gcd_pos_of_pos_right _ hg
  have eg : e ∣ g := Nat.gcd_dvd_right _ _
  have ea : e ∣ a := Nat.gcd_dvd_left _ _
  refine ⟨Nat.mul_pos hb (Nat.div_pos (Nat.le_of_dvd hg eg) he), ?_, ?_⟩
  · exact (hc.coprime_dvd_left (Nat.div_dvd_of_dvd ea)).mul_right
      (Nat.coprime_div_gcd_div_gcd he)
  · have h₁ : ((g/e : ℕ) : ℚ) * (e : ℚ) = (g : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel eg
    have h₂ : ((a/e : ℕ) : ℚ) * (e : ℚ) = (a : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel ea
    apply mul_right_cancel₀ (show (e : ℚ) ≠ 0 by exact_mod_cast he.ne')
    rw [h₂, Nat.cast_mul, mul_assoc, mul_assoc, h₁, mul_comm (b : ℚ) (g : ℚ),
      ← mul_assoc, hw, hv]

/-- The natural-number test follows the given integer/rational trajectory.
The numerator and denominator carried by the test stay in lowest terms. -/
private theorem seek_sound {R j : ℕ} {C : ℕ → ℤ} {s : ℕ → ℚ}
    (hstep : ∀ m : ℕ, j < m →
      let g := (C m).gcd (m:ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g:ℤ) = C m ∧ s (m+1)*(g:ℚ) = s m)
    (fuel m x a b : ℕ) (hm : j < m) (hc : C m = (x : ℤ))
    (hb : 0 < b) (hcop : a.Coprime b) (hs : s m * (b : ℚ) = (a : ℚ))
    (h : seek R fuel m x a b = true) :
    ∃ L : ℕ, j < L ∧ 2 * L < (s L).den ∧ 8 ≤ (s L).den ∧
      (if R % 2 = 0 then 30 else 4) ∣ (s L).den := by
  induction fuel generalizing m x a b with
  | zero => simp [seek] at h
  | succ fuel ih =>
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hsrat : s m = (a : ℚ) / b := (eq_div_iff hbq).mpr hs
    have hbi : (0 : ℤ) < b := by exact_mod_cast hb
    have hci : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa using hcop
    rw [seek] at h
    by_cases ok : (2*m < b && 8 ≤ b && b % (if R%2 = 0 then 30 else 4) == 0) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      have hden : (s m).den = b := by
        apply Int.ofNat_inj.mp
        rw [hsrat]
        simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime hbi hci
      refine ⟨m, hm, ?_⟩
      rw [hden]
      exact ⟨ok.1.1, ok.1.2, Nat.dvd_of_mod_eq_zero ok.2⟩
    · rw [if_neg ok] at h
      have hreset : (C m : ℚ) = s m * m ↔ x*b = a*m := by
        rw [hc, Int.cast_natCast, hsrat, div_mul_eq_mul_div, eq_div_iff hbq]
        norm_cast
      have hgcd : (C m).gcd (m : ℤ) = x.gcd m := by rw [hc, Int.gcd_natCast_natCast]
      have st := hstep m hm
      simp only [hgcd, hreset] at st
      simp only [beq_iff_eq] at h
      have hn : j < m+1 := Nat.lt_succ_of_lt hm
      by_cases hr : x*b = a*m
      · rw [if_pos hr] at st h
        have hnum : (s m).num = (a : ℤ) := by
          rw [hsrat]
          simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime hbi hci
        exact ih (m+1) a 0 1 hn (st.1.trans hnum) Nat.one_pos (by decide)
          (by simp [st.2]) h
      · rw [if_neg hr] at st h
        by_cases hu : x.gcd m = 1
        · rw [if_pos hu] at st h
          refine ih (m+1) (x+m+R) (a+b) b hn ?_ hb (Nat.coprime_add_self_left.mpr hcop) ?_ h
          · rw [st.1, hc, Nat.cast_add, Nat.cast_add]
          · rw [st.2, add_mul, hs, one_mul, Nat.cast_add]
        · rw [if_neg hu] at st h
          have hg := Nat.gcd_pos_of_pos_right x (show 0 < m by omega)
          obtain ⟨hb', hcop', hs'⟩ := seek_division hb hg hcop hs st.2
          refine ih (m+1) (x / x.gcd m) _ _ hn ?_ hb' hcop' hs' h
          apply mul_right_cancel₀ (show (x.gcd m : ℤ) ≠ 0 by exact_mod_cast hg.ne')
          rw [st.1, hc, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left x m)]

theorem prefix_of_checked (R j : ℕ) (z : ℤ)
    (hR : 4 ≤ R) (hR' : R ≤ 107) (hj : 1 ≤ j) (hj' : j < 18)
    (hz : 0 < z) (hz' : z ≤ 6*(j:ℤ))
    (C : ℕ → ℤ) (s : ℕ → ℚ)
    (hC : C (j+1) = ((z:ℚ)/j).num) (hs : s (j+1) = 0)
    (hstep : ∀ m : ℕ, j < m →
      let g := (C m).gcd (m:ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g:ℤ) = C m ∧ s (m+1)*(g:ℚ) = s m) :
    ∃ L : ℕ, j < L ∧ 2 * L < (s L).den ∧ 8 ≤ (s L).den ∧
      (if R % 2 = 0 then 30 else 4) ∣ (s L).den := by
  have hp : 0 < C (j+1) := by
    rw [hC, Rat.num_pos]
    positivity
  obtain ⟨k,hk,_⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den z
    (d := (j : ℤ)) (by omega)
  rw [Int.cast_natCast, ← hC] at hk
  have hkp : 0 < k := pos_of_mul_pos_left (hk ▸ hz : 0 < k * C (j+1)) hp.le
  have hle : C (j+1) ≤ z := by
    rw [hk]
    exact le_mul_of_one_le_left hp.le (show 1 ≤ k by omega)
  obtain ⟨x,hx⟩ := Int.eq_ofNat_of_zero_le hp.le
  have ok := checked R j x hR hR' hj (by omega) (by omega) (by omega)
  exact seek_sound hstep 286 (j+1) x 0 1 (by omega) hx Nat.one_pos (by decide)
    (by simp [hs]) ok

end A262922.ShiftH1

/-!
First denominator crossing for the rational projection of A262922.

The first crossing and final half argument adapts @GTXFerrari's
initial_hit and stable_half to the rational slope in @CleitinBala's R3.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R1.H2.R1.lean
Rational-denominator adaptation and coprime-window argument: @gaogentleman-beep.
-/

namespace A262922.ShiftH1

/-- On a stable final half, each gcd is coprime to the crossing index. -/
def Stable (R n : ℕ) (C : ℕ → ℤ) : Prop :=
  ∀ i : ℕ, n ≤ 2*i → i < n →
    let g := (C i).gcd (i:ℤ)
    g.Coprime n ∧
      (if g = 1 then C (i+1) = C i + i + R else C (i+1) * (g:ℤ) = C i)

private theorem reset_den_dvd {q : ℚ} {i : ℕ} {c : ℤ}
    (h : (c : ℚ) = q * i) : q.den ∣ i := by
  have e := Rat.den_mul_den_eq_den_mul_gcd q (i : ℚ)
  rw [← h] at e
  simp only [Rat.den_natCast, Rat.num_natCast, Rat.den_intCast, Nat.mul_one,
    Nat.one_mul, Int.natAbs_mul, Int.natAbs_natCast] at e
  apply q.reduced.symm.dvd_of_dvd_mul_left
  exact e.symm ▸ Nat.gcd_dvd_left (q.num.natAbs * i) q.den

private theorem same_den_coprime {q r : ℚ} {g : ℕ}
    (h : r * (g : ℚ) = q) (hd : r.den = q.den) : g.Coprime q.den := by
  have e := Rat.den_mul_den_eq_den_mul_gcd r (g : ℚ)
  rw [h, hd] at e
  simp only [Rat.den_natCast, Rat.num_natCast, Nat.mul_one,
    Int.natAbs_mul, Int.natAbs_natCast] at e
  have cop : (r.num.natAbs * g).Coprime q.den := by
    change Nat.gcd (r.num.natAbs * g) q.den = 1
    apply Nat.eq_of_mul_eq_mul_left q.den_pos
    rw [Nat.mul_one]
    exact e.symm
  exact cop.coprime_mul_left

/-- A denominator that ever falls back to the index produces a stable
window ending exactly at the first such index. -/
theorem crossing {R j L : ℕ} {C : ℕ → ℤ} {s : ℕ → ℚ}
    (hL : j < L) (hd : 2*L < (s L).den)
    (hstep : ∀ m : ℕ, j < m →
      let g := (C m).gcd (m:ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g:ℤ) = C m ∧ s (m+1)*(g:ℚ) = s m)
    (hit : ∃ n : ℕ, L ≤ n ∧ (s n).den ≤ n) :
    ∃ n : ℕ, (s L).den ∣ n ∧ (s L).den ≤ n ∧ Stable R n C := by
  classical
  let n := Nat.find hit
  have hn : L ≤ n ∧ (s n).den ≤ n := Nat.find_spec hit
  have hln : L < n := by
    by_contra! h
    have e : L = n := by omega
    rw [e] at hd
    omega
  have hmin (i : ℕ) (hl : L ≤ i) (hi : i < n) : i < (s i).den := by
    by_contra! h
    exact Nat.find_min hit hi ⟨hl,h⟩
  have ordinary (i : ℕ) (hl : L ≤ i) (hi : i < n) :
      let g := (C i).gcd (i:ℤ)
      if g = 1 then C (i+1) = C i + i + R ∧ s (i+1) = s i+1
      else C (i+1) * (g:ℤ) = C i ∧ s (i+1)*(g:ℚ) = s i := by
    have ne : (C i : ℚ) ≠ s i * i := by
      intro heq
      exact (not_le_of_gt (hmin i hl hi))
        (Nat.le_of_dvd (by omega : 0 < i) (reset_den_dvd heq))
    simpa only [if_neg ne] using hstep i (by omega)
  have grow (i : ℕ) (hl : L ≤ i) (hi : i < n) :
      (s i).den ∣ (s (i+1)).den := by
    have h := ordinary i hl hi
    dsimp only at h
    split at h
    · simp [h.2]
    · simpa only [h.2, Rat.den_natCast, Nat.mul_one] using
        Rat.mul_den_dvd (s (i+1)) (((C i).gcd (i:ℤ)) : ℚ)
  have last : (s n).den = n := by
    have low := hmin (n-1) (by omega) (by omega)
    have div := grow (n-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at div
    have := Nat.le_of_dvd (s n).den_pos div
    omega
  have allDiv (i : ℕ) (hl : L ≤ i) (hi : i ≤ n) : (s i).den ∣ n := by
    suffices h : ∀ k : ℕ, i ≤ k → k ≤ n → (s i).den ∣ (s k).den by
      exact last ▸ h n hi le_rfl
    intro k hk
    induction hk with
    | refl => exact fun _ => dvd_refl _
    | step hk ih =>
      intro hkn
      exact (ih (by omega)).trans (grow _ (hl.trans hk) (by omega))
  have init := allDiv L le_rfl hn.1
  have bound := Nat.le_of_dvd (by omega : 0 < n) init
  refine ⟨n,init,bound,?_⟩
  have constant (i : ℕ) (hh : n ≤ 2*i) (hi : i ≤ n) : (s i).den = n := by
    rcases hi.eq_or_lt with e|lt
    · rw [e,last]
    have big := hmin i (by omega) lt
    obtain ⟨k,hk⟩ := allDiv i (by omega) hi
    have small : k < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left (s i).den h
      omega
    rcases (by omega : k=0 ∨ k=1) with e|e
    · rw [e,Nat.mul_zero] at hk
      omega
    · rw [e,Nat.mul_one] at hk
      exact hk.symm
  intro i hh hi
  have h := ordinary i (by omega) hi
  dsimp only at h ⊢
  split at h
  · rename_i hg
    exact ⟨hg.symm ▸ Nat.coprime_one_left _,by rw [if_pos hg]; exact h.1⟩
  · rename_i hg
    have d := constant i hh hi.le
    have same := (constant (i+1) (by omega) (by omega)).trans d.symm
    have cop := same_den_coprime h.2 same
    rw [d] at cop
    exact ⟨cop,by rw [if_neg hg]; exact h.1⟩

theorem escape {R j L : ℕ} {C : ℕ → ℤ} {s : ℕ → ℚ}
    (hL : j < L) (hd : 2*L < (s L).den) (h8 : 8 ≤ (s L).den)
    (ho : Odd R → 4 ∣ (s L).den) (he : Even R → 30 ∣ (s L).den)
    (hstep : ∀ m : ℕ, j < m →
      let g := (C m).gcd (m:ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g:ℤ) = C m ∧ s (m+1)*(g:ℚ) = s m)
    (bad : ∀ {r n : ℕ} {c : ℕ → ℤ}, 8 ≤ n → (Odd r → 4 ∣ n) →
      (Even r → 30 ∣ n) → Stable r n c → False) :
    ∀ B : ℕ, ∃ m > j, B < (s m).den := by
  intro B
  refine ⟨max B L,by omega,?_⟩
  by_contra! h
  obtain ⟨n,hdiv,hbound,hs⟩ := crossing hL hd hstep
    ⟨max B L, by omega, by omega⟩
  exact bad (h8.trans hbound) (fun h => (ho h).trans hdiv)
    (fun h => (he h).trans hdiv) hs

theorem escape_of_prefix {R j : ℕ} {C : ℕ → ℤ} {s : ℕ → ℚ}
    (prefix_ok : ∃ L : ℕ, j < L ∧ 2 * L < (s L).den ∧ 8 ≤ (s L).den ∧
      (if R % 2 = 0 then 30 else 4) ∣ (s L).den)
    (hstep : ∀ m : ℕ, j < m →
      let g := (C m).gcd (m:ℤ)
      if (C m : ℚ) = s m * m then C (m+1) = (s m).num ∧ s (m+1) = 0
      else if g = 1 then C (m+1) = C m + m + R ∧ s (m+1) = s m+1
      else C (m+1) * (g:ℤ) = C m ∧ s (m+1)*(g:ℚ) = s m)
    (bad : ∀ {r n : ℕ} {c : ℕ → ℤ}, 8 ≤ n → (Odd r → 4 ∣ n) →
      (Even r → 30 ∣ n) → Stable r n c → False) :
    ∀ B : ℕ, ∃ m > j, B < (s m).den := by
  obtain ⟨L,hL,hd,h8,hdiv⟩ := prefix_ok
  refine escape hL hd h8 ?_ ?_ hstep bad
  · rintro ⟨k,hk⟩
    rwa [if_neg (show R % 2 ≠ 0 by omega)] at hdiv
  · rintro ⟨k,hk⟩
    rwa [if_pos (show R % 2 = 0 by omega)] at hdiv

end A262922.ShiftH1

/-!
The power-of-two argument for odd R and the use of a stable final half
adapt @GTXFerrari's odd_power_obstruction and stable_half.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R1.H2.R1.lean
The signed parity argument and the 3,5 construction for even R are
by @gaogentleman-beep.
-/

namespace A262922.ShiftH1

/-- An even index has odd input. Every division preserves parity. -/
private theorem stable_step {R n i : ℕ} {C : ℕ → ℤ}
    (hs : Stable R n C) (hn : 2 ∣ n) (hi : n ≤ 2*i) (hin : i < n) :
    (2 ∣ i → C i % 2 = 1) ∧
    ((∀ g : ℕ, g.Coprime n → g.Coprime i) → C (i+1) = C i + i + R) ∧
    (C (i+1) = C i + i + R ∨ C (i+1) % 2 = C i % 2) := by
  let g := (C i).gcd (i:ℤ)
  have h : g.Coprime n ∧
      (if g = 1 then C (i+1) = C i + i + R else C (i+1) * (g:ℤ) = C i) :=
    hs i hi hin
  obtain ⟨hcop, hstep⟩ := h
  have hg : ¬ 2 ∣ g := fun hd => Nat.not_coprime_of_dvd_of_dvd (by decide) hd hn hcop
  refine ⟨?_, ?_, ?_⟩
  · intro he
    by_contra hc
    apply hg
    exact Int.dvd_gcd (by omega) (by omega)
  · intro hall
    have hd : g ∣ i := Int.gcd_dvd_natAbs_right (C i) (i:ℤ)
    have h1 := (hall g hcop).eq_one_of_dvd hd
    rw [if_pos h1] at hstep
    exact hstep
  · split at hstep
    · exact Or.inl hstep
    · right
      have hodd : (g:ℤ) % 2 = 1 := by omega
      rw [← hstep, Int.mul_emod, hodd, Int.mul_one, Int.emod_emod]

/-- Between consecutive even indices, the step whose increment is odd
cannot be an addition. -/
private theorem stable_pair {R n i : ℕ} {C : ℕ → ℤ}
    (hs : Stable R n C) (hn : 2 ∣ n) (hi : n ≤ 2*i) (hin : i+2 < n) (he : 2 ∣ i)
    (forced : (Odd R ∧ ∀ g : ℕ, g.Coprime n → g.Coprime i) ∨
      (Even R ∧ ∀ g : ℕ, g.Coprime n → g.Coprime (i+1))) : False := by
  obtain ⟨h0, ha, hstep⟩ := stable_step hs hn hi (by omega)
  obtain ⟨_, hb, hnext⟩ := stable_step (i := i+1) hs hn (by omega) (by omega)
  have hc := h0 he
  have hf := (stable_step (i := i+2) hs hn (by omega) hin).1 (by omega)
  change C (i+1+1) % 2 = 1 at hf
  have hi0 : (i:ℤ) % 2 = 0 := by omega
  have hi1 : ((i+1:ℕ):ℤ) % 2 = 1 := by omega
  have add_mod (x y z : ℤ) :
      (x+y+z) % 2 = ((x%2+y%2)%2+z%2)%2 := by
    rw [Int.add_emod, Int.add_emod x]
  rcases forced with ⟨⟨k, hk⟩, h⟩ | ⟨⟨k, hk⟩, h⟩
  · have hr : (R:ℤ) % 2 = 1 := by omega
    have hfirst : C (i+1) % 2 = 0 := by
      rw [ha h, add_mod, hc, hi0, hr]
      decide
    rcases hnext with h' | h'
    · rw [h', add_mod, hfirst, hi1, hr] at hf
      exact (by decide : (0:ℤ) ≠ 1) hf
    · rw [h', hfirst] at hf
      exact (by decide : (0:ℤ) ≠ 1) hf
  · have hr : (R:ℤ) % 2 = 0 := by omega
    have hfirst : C (i+1) % 2 = 1 := by
      rcases hstep with h' | h'
      · rw [h', add_mod, hc, hi0, hr]
        decide
      · exact h'.trans hc
    rw [hb h, add_mod, hfirst, hi1, hr] at hf
    exact (by decide : (0:ℤ) ≠ 1) hf

/-- For odd R a power of two forces the first addition in a pair.
For even R a power of three or five times a power of three forces the second. -/
theorem stable_false {R n : ℕ} {C : ℕ → ℤ} (hn : 8 ≤ n)
    (ho : Odd R → 4 ∣ n) (he : Even R → 30 ∣ n) (hs : Stable R n C) : False := by
  rcases Nat.even_or_odd R with hR | hR
  · have h30 := he hR
    have hn30 := Nat.le_of_dvd (by omega : 0 < n) h30
    let d := Nat.log 3 (n-1)
    let a := d-1
    let p := 3^a
    have hd : 2 ≤ d := Nat.le_log_of_pow_le (by decide) (by omega)
    have hd' : d = a+1 := by unfold a; omega
    have hp : 3*p < n := by
      have h : 3^d ≤ n-1 := Nat.pow_log_le_self _ (by omega)
      rw [hd', pow_succ] at h
      unfold p
      omega
    have hnp : n ≤ 9*p := by
      have h : n-1 < 3^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [hd', pow_succ, pow_succ] at h
      unfold p
      omega
    have hp3 : 3 ∣ p := pow_dvd_pow 3 (show 1 ≤ a by omega)
    have hpodd : Odd p := (show Odd (3:ℕ) from ⟨1, rfl⟩).pow
    obtain ⟨b, hb⟩ := hpodd
    have use_index (k : ℕ) (hk : n < 2*k) (hkn : k < n)
        (hodd : k % 2 = 1) (h3 : 3 ∣ k)
        (hc : ∀ g : ℕ, g.Coprime n → g.Coprime k) : False := by
      obtain ⟨m, hm⟩ := Nat.odd_iff.mpr hodd
      subst k
      exact stable_pair (i := 2*m) hs (by omega) (by omega) (by omega)
        (by omega) (Or.inr ⟨hR, hc⟩)
    by_cases h : n < 2*(3*p)
    · apply use_index (3*p) h hp (by omega) (by omega)
      intro g hg
      have h3 : g.Coprime 3 := hg.coprime_dvd_right (by omega)
      exact h3.mul_right (h3.pow_right a)
    · apply use_index (5*p) (by omega) (by omega) (by omega) (by omega)
      intro g hg
      have h3 : g.Coprime 3 := hg.coprime_dvd_right (by omega)
      have h5 : g.Coprime 5 := hg.coprime_dvd_right (by omega)
      exact h5.mul_right (h3.pow_right a)
  · have h4 := ho hR
    let k := Nat.log 2 (n-1)
    let p := 2^k
    have hp : p < n := by
      have h : p ≤ n-1 := Nat.pow_log_le_self _ (by omega)
      omega
    have hnp : n ≤ 2*p := by
      have h : n-1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
      rw [pow_succ] at h
      unfold p
      omega
    have hp4 : 4 ∣ p := by
      have h : 2 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
      exact pow_dvd_pow 2 h
    apply stable_pair (i := p) hs (by omega) hnp (by omega) (by omega)
    left
    refine ⟨hR, ?_⟩
    intro g hg
    exact (hg.coprime_dvd_right (show 2 ∣ n by omega)).pow_right k

end A262922.ShiftH1

open A262922.ShiftH1

theorem OMA.solution : OMA.R_oeis_a262922_R2_H2_R3.H1 := by
  intro R j z hr hr' hj hj' hz hz' C s hC hs step
  exact escape_of_prefix (prefix_of_checked R j z hr hr' hj hj' hz hz' C s hC hs step)
    step stable_false
