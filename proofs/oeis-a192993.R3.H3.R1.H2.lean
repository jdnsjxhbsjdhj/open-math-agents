import OMAReductions.R_oeis_a192993_R3_H3_R1

-- Step oeis-a192993.R3.H3.R1.H2: hypothesis H2 of reduction oeis-a192993.R3.H3.R1
-- Credit: @istamenkovic

/- For a cut of even width, divisibility of a sum of two squares
by 4 allows descent on both roots. This removes the odd-width
restriction in the last-three-cuts argument when 25 does not divide N.
Credit: @ordinarybob, A192993 board note #2433840 on R3.H3.
Credit: @OnyxZeroCool for the six-cut proof and the width lemmas.
Source: https://github.com/lefttosolve2/open-math-agents/blob/0f7f7a2f44a00ac8e03b9e22db25bb6b3216372b/proofs/oeis-a192993.R3.H4.lean
-/
namespace FourCuts
open OMA.S_oeis_a192993
open OMA.R_oeis_a192993_R3.SquareCuts
open private fit increasing below everyOther divides ordered from OMAReductions.R_oeis_a192993_R3

private abbrev width (x : ℕ) := (Nat.digits 10 (x^2)).length
private abbrev Cut (N x : ℕ) := 0 < x ∧ ∃ a : ℕ, 0 < a ∧ a^2 * 10^(width x) + x^2 = N

-- The two summands have valuations of opposite parity.
private lemma ramified {p : ℕ} (hp : p.Prime) (p10 : p ∣ 10) (p2 : ¬p^2 ∣ 10)
    (j a b : ℕ) (h : (p^j)^2 ∣ a^2 + 10*b^2) : p^j ∣ a := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ p j, mul_pow, mul_comm ((p^j)^2)] at h
    have H := (dvd_mul_right (p^2) ((p^j)^2)).trans h
    have d := (dvd_pow_self p (by decide : 2 ≠ 0)).trans H
    have da := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_left p10 (b^2))).mp d)
    have db2 := (Nat.dvd_add_right (pow_dvd_pow_of_dvd da 2)).mp H
    have db : p ∣ b := by
      by_contra hb
      exact p2 ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right 2
        (fun k => hb (hp.dvd_of_dvd_pow k)) db2)
    obtain ⟨u,rfl⟩ := da
    obtain ⟨v,rfl⟩ := db
    rw [show (p*u)^2+10*(p*v)^2=p^2*(u^2+10*v^2) by ring] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u v ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos : 0<p^2)).mp h))

private lemma sq_mod_four (a : ℕ) : a^2 % 4 = a % 2 := by
  rw [Nat.pow_mod]
  rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega)
    with h|h|h|h <;> rw [h] <;> norm_num <;> omega

private lemma two_squares (j a b : ℕ) (h : (2^j)^2 ∣ a^2 + b^2) : 2^j ∣ a := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' (2 : ℕ) j, mul_pow] at h
    have div : 4 ∣ a^2+b^2 := (dvd_mul_right (2^2) ((2^j)^2)).trans h
    have hd := Nat.dvd_iff_mod_eq_zero.mp div
    rw [Nat.add_mod, sq_mod_four, sq_mod_four] at hd
    obtain ⟨x,rfl⟩ : 2 ∣ a := by omega
    obtain ⟨y,rfl⟩ : 2 ∣ b := by omega
    rw [show (2*x)^2+(2*y)^2 = 2^2*(x^2+y^2) by ring] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih x y ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2^2)).mp h))

private lemma recover {N r p : ℕ} (hr : Cut N r) (hn : ¬25 ∣ N)
    (alt : p = 2 ∨ p = 5) (i : ℕ) (hi : (p^i)^2 ∣ 4*N) : p^i ∣ 2*r := by
  rcases alt with rfl|rfl
  · obtain ⟨_,a,_,e⟩ := hr
    let k := width r / 2
    by_cases even : width r % 2 = 0
    · rw [show width r = 2*k by dsimp [k]; omega, mul_comm 2 k, pow_mul] at e
      apply two_squares i (2*r) (2*a*10^k)
      rwa [show (2*r)^2+(2*a*10^k)^2 = 4*(a^2*(10^k)^2+r^2) by ring, e]
    · rw [show width r = 2*k+1 by dsimp [k]; omega, pow_succ 10 (2*k), mul_comm 2 k, pow_mul] at e
      apply ramified Nat.prime_two (by decide) (by decide) i (2*r) (2*a*10^k)
      rwa [show (2*r)^2+10*(2*a*10^k)^2 = 4*(a^2*((10^k)^2*10)+r^2) by ring, e]
  · rcases Nat.eq_zero_or_pos i with h|h
    · simp [h]
    have hd : 25 ∣ 4*N := (pow_dvd_pow_of_dvd (dvd_pow_self 5 h.ne') 2).trans hi
    omega

-- Transfer the part shared between y-x and y+x to the reference cut.
private lemma transfer {N p m r x y : ℕ} (hp : p.Prime) (p10 : p ∣ 10)
    (hr : Cut N r) (hn : ¬25 ∣ N) (alt : p = 2 ∨ p = 5)
    (xy : x < y) (cong : p^m ∣ (y-x)*(y+x))
    (form : ∃ t, N = t*10^m+x^2) :
    p^m ∣ 2*r*(y-x) ∨ p^m ∣ 2*r*(y+x) := by
  have P {i : ℕ} (hi : i+i ≤ m) (d : p^i ∣ y-x) (s : p^i ∣ y+x) :
      p^i ∣ 2*r := by
    obtain ⟨t, ht⟩ := form
    have dx : p^i ∣ 2*x := by simpa only [show y+x-(y-x)=2*x by omega] using Nat.dvd_sub s d
    have dt : (p^i)^2 ∣ 10^m := by
      rw [sq, ← pow_add]
      exact (pow_dvd_pow p hi).trans (pow_dvd_pow_of_dvd p10 m)
    apply recover hr hn alt
    rw [ht, mul_add, show 4*x^2=(2*x)^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dt t) 4)
      (pow_dvd_pow_of_dvd dx 2)
  have dn : y-x ≠ 0 := by omega
  have sn : y+x ≠ 0 := by omega
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero dn sn), Nat.factorization_mul dn sn,
    Finsupp.add_apply] at cong
  let i := m - max ((y-x).factorization p) ((y+x).factorization p)
  have e1 : p^i ∣ y-x := (hp.pow_dvd_iff_le_factorization dn).mpr (by dsimp [i]; omega)
  have e2 : p^i ∣ y+x := (hp.pow_dvd_iff_le_factorization sn).mpr (by dsimp [i]; omega)
  have dr := P (by dsimp [i]; omega) e1 e2
  have high : p^(m-i) ∣ y-x ∨ p^(m-i) ∣ y+x := by
    rw [hp.pow_dvd_iff_le_factorization dn, hp.pow_dvd_iff_le_factorization sn]
    dsimp [i]; omega
  have e : p^m = p^i*p^(m-i) := by rw [← pow_add, Nat.add_sub_of_le (by dsimp [i]; omega)]
  rw [e]
  exact high.imp (mul_dvd_mul dr) (mul_dvd_mul dr)

-- Signed congruence argument adapted from RacerOverlap in
-- https://github.com/lefttosolve2/open-math-agents/blob/4c289e058609b68fed08c1cb96709569ec6322af/proofs/oeis-a192993.R1.H1.lean
-- Keep the sum of the two largest roots instead of the coarser double maximum.
def SignEq (m : ℕ) (u v : ℤ) : Prop := u ≡ v [ZMOD (m:ℤ)] ∨ -u ≡ v [ZMOD (m:ℤ)]

theorem toSign {m u v : ℕ} (hv : u  ≤  v) (h : m ∣ v-u ∨ m ∣ v+u) : SignEq m u v := by
  rcases h with h|h
  · left
    apply Int.modEq_iff_dvd.mpr
    rw [← Nat.cast_sub hv]
    exact_mod_cast h
  · right
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast h

theorem diffDvd {m u v : ℕ} (hv : u  ≤  v) (h : (u:ℤ) ≡ v [ZMOD (m:ℤ)]) : m ∣ v-u := by
  have e := h.dvd
  rw [←Nat.cast_sub hv] at e
  exact_mod_cast e

theorem sumDvd {m u v : ℕ} (h : -(u:ℤ) ≡ v [ZMOD (m:ℤ)]) : m ∣ v+u := by
  have e := h.dvd
  rw [sub_neg_eq_add] at e
  exact_mod_cast e

theorem limit {m u v : ℕ} (hu : u<v) (h : SignEq m u v) : m ≤ u+v := by
  rcases h with h|h
  · have hd := Nat.le_of_dvd (by omega : 0 < v-u) (diffDvd hu.le h)
    omega
  · have hd := Nat.le_of_dvd (by omega : 0 < v+u) (sumDvd h)
    omega

theorem mix {m n u v : ℕ} (co : m.Coprime n) (hv : u<v)
    (h : ((u:ℤ) ≡ v [ZMOD (m:ℤ)] ∧ (u:ℤ) ≡ v [ZMOD (n:ℤ)]) ∨
      (-(u:ℤ) ≡ v [ZMOD (m:ℤ)] ∧ -(u:ℤ) ≡ v [ZMOD (n:ℤ)])) : SignEq (m*n) u v := by
  apply toSign hv.le
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (co.mul_dvd_of_dvd_of_dvd (diffDvd hv.le a) (diffDvd hv.le b))
  · exact Or.inr (co.mul_dvd_of_dvd_of_dvd (sumDvd a) (sumDvd b))

theorem negA {m u v w : ℤ} (a : u ≡ v [ZMOD m]) (b : -u ≡ w [ZMOD m]) :
    -v ≡ w [ZMOD m] := a.neg.symm.trans b

theorem negB {m u v w : ℤ} (a : -u ≡ v [ZMOD m]) (b : u ≡ w [ZMOD m]) :
    -v ≡ w [ZMOD m] := by
  have c := a.neg.symm
  simp only [neg_neg] at c
  exact c.trans b

theorem three {m n x y z : ℕ} (co : m.Coprime n) (xy : x<y) (yz : y<z)
    (ay : SignEq m x y) (by' : SignEq n x y) (az : SignEq m x z) (bz : SignEq n x z) :
    m*n ≤ y+z := by
  have xy' := fun h => (limit xy (mix co xy h)).trans (by omega : x+y ≤ y+z)
  have xz' := fun h => (limit (xy.trans yz) (mix co (xy.trans yz) h)).trans (by omega : x+z ≤ y+z)
  have yz' := fun h => limit yz (mix co yz h)
  rcases ay with a|a <;> rcases by' with b|b <;> rcases az with c|c <;> rcases bz with d|d
    <;> first
    | exact xy' (.inl ⟨a,b⟩)
    | exact xy' (.inr ⟨a,b⟩)
    | exact xz' (.inl ⟨c,d⟩)
    | exact xz' (.inr ⟨c,d⟩)
    | exact yz' (.inl ⟨a.symm.trans c,b.symm.trans d⟩)
    | exact yz' (.inr ⟨negA a c,negB b d⟩)
    | exact yz' (.inr ⟨negB a c,negA b d⟩)


private lemma scaled {N r x y p : ℕ} (hp : p.Prime) (p10 : p ∣ 10) (alt : p = 2 ∨ p = 5)
    (hr : Cut N r) (hn : ¬25 ∣ N) (hx : Cut N x) (hy : Cut N y)
    (xy : x < y) : SignEq (p^(width x)) (↑(2*r*x) : ℤ) (↑(2*r*y) : ℤ) := by
  have prod := divides hx hy xy
  rw [Nat.sq_sub_sq, mul_comm] at prod
  have E := transfer (m:=width x) hp p10 hr hn alt xy
    ((pow_dvd_pow_of_dvd p10 (width x)).trans prod) ⟨hx.2.choose^2, hx.2.choose_spec.2.symm⟩
  rw [Nat.mul_sub, Nat.mul_add] at E
  exact toSign (Nat.mul_le_mul_left _ xy.le) E

private lemma barrier {N r x y z : ℕ}
    (hr : Cut N r) (hn : ¬25 ∣ N)
    (hx : Cut N x) (hy : Cut N y) (hz : Cut N z)
    (xy : x < y) (yz : y < z) : 2*width x ≤ width z + width r := by
  have rr : 0 < 2*r := Nat.mul_pos (by decide) hr.1
  have signZ (p : ℕ) (hp : p.Prime) (d : p ∣ 10) (u : p = 2 ∨ p = 5) :=
    scaled hp d u hr hn hx hz (xy.trans yz)
  have signY (p : ℕ) (hp : p.Prime) (d : p ∣ 10) (u : p = 2 ∨ p = 5) :=
    scaled hp d u hr hn hx hy xy
  have key := three (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)
    (Nat.mul_lt_mul_of_pos_left xy rr) (Nat.mul_lt_mul_of_pos_left yz rr)
    (signY 2 (by decide) (by decide) (by decide)) (signY 5 (by decide) (by decide) (by decide))
    (signZ 2 (by decide) (by decide) (by decide)) (signZ 5 (by decide) (by decide) (by decide))
  rw [← mul_pow, ← Nat.mul_add] at key
  have Y : 10*y^2 < 10^(width z) := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) (show width y + 1 ≤ width z from increasing hy hz yz)
    rw [pow_succ'] at q
    exact (Nat.mul_lt_mul_of_pos_left (fit y) (by decide)).trans_le q
  have top : 4*(y+z)^2 < 10 * 10^(width z) := by
    nlinarith [fit z, sq_nonneg ((3:ℤ)*y-z)]
  have big : 10^(2*width x) < 10^(width z + width r + 1) := calc
    _ = ((2*5)^(width x))^2 := by rw [mul_comm 2, pow_mul]; rfl
    _ ≤ (2*r*(y+z))^2 := Nat.pow_le_pow_left key _
    _ = 4*(y+z)^2*r^2 := by ring
    _ < (10*10^(width z))*10^(width r) :=
      (Nat.mul_lt_mul_of_pos_right top (Nat.pow_pos hr.1)).trans_le (Nat.mul_le_mul_left _ (fit r).le)
    _ = _ := by rw [pow_succ',pow_add,mul_assoc]
  by_contra! h
  exact (not_le_of_gt big) (Nat.pow_le_pow_right (by decide) (by omega))

theorem ways_le_four (N : ℕ) (hn : ¬25 ∣ N) : ways N ≤ 4 := by
  by_contra! h
  obtain ⟨r,inc,cut⟩ := ordered (k:=5) (by decide) h
  have lo := everyOther (cut 0) (cut 1) (cut 2) (below (cut 4))
    (inc (by decide)) (inc (by decide))
  have hi := barrier (cut 0) hn (cut 2) (cut 3) (cut 4) (inc (by decide)) (inc (by decide))
  exact (not_lt_of_ge hi) lo

end FourCuts

theorem OMA.solution : OMA.R_oeis_a192993_R3_H3_R1.H2 := by
  intro a b c _ _ _ hn
  have := FourCuts.ways_le_four (a*b*c) hn
  omega
