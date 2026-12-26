import OMAReductions.R_oeis_a281789_R1

-- Credit: @AvPrince26
-- Reduction oeis-a281789.R1.H4.R1 of oeis-a281789.R1.H4 by @dzako.
-- Source: https://oeis.org/A281789

/-!
For n = 9u^4 put m = 3u^2. The signed sum k divides

  n^3 - 1 = (m-1)(m+1)(m+1-3u)(m+1+3u)(m^2+m+1).

A product of whole factors can only give the three expected sums.
This includes an exclusion by consecutive squares when k = m-1.

Independently, every further k must lie outside three explicit
intervals. Compare the discriminant r^2 at the new k with the square
of the trial value 2x-k, for each known first base x. They have the
same parity, so distinct values of r and 2x-k differ by at least two.

The three open exclusions below concern a proper nontrivial divisor
of the first factor, of the last factor, or of a middle factor when
both end factors are taken whole or omitted. We retain the premise
at v from H4. No coprimality assumption is needed.
-/

namespace OMA.R_oeis_a281789_R1_H4_R1
open OMA.S_oeis_a281789

/-- A proper part of the first factor. -/
def H1 : Prop := ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u := 10*v
    ∀ a b c d e : ℕ, a ∣ 3*u^2-1 → b ∣ 3*u^2+1 → c ∣ 3*u^2+1-3*u →
    d ∣ 3*u^2+1+3*u → e ∣ 9*u^4+3*u^2+1 →
    1 < a → a < 3*u^2-1 →
    let k := a*b*c*d*e
    let w : ℤ := u
    0 < k → 50*w^8 < |(k:ℤ)-(9*w^4-1)| ^ 3 →
    4*w^2 < 5*|(k:ℤ)-(9*w^4-3*w-(1-9*w^3))| →
    4*w^2 < 5*|(k:ℤ)-(9*w^4+3*w-(1+9*w^3))| →
    ∀ r : ℕ, k%2=r%2 → k*(k^2+3*r^2)+4 ≠ 4*(9*u^4)^3

/-- A proper part of the last factor when the first is whole or omitted. -/
def H2 : Prop := ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u := 10*v
    ∀ a b c d e : ℕ, a ∣ 3*u^2-1 → b ∣ 3*u^2+1 → c ∣ 3*u^2+1-3*u →
    d ∣ 3*u^2+1+3*u → e ∣ 9*u^4+3*u^2+1 →
    (a=1 ∨ a+1=3*u^2) → 1 < e → e < 9*u^4+3*u^2+1 →
    let k := a*b*c*d*e
    let w : ℤ := u
    0 < k → 50*w^8 < |(k:ℤ)-(9*w^4-1)| ^ 3 →
    4*w^2 < 5*|(k:ℤ)-(9*w^4-3*w-(1-9*w^3))| →
    4*w^2 < 5*|(k:ℤ)-(9*w^4+3*w-(1+9*w^3))| →
    ∀ r : ℕ, k%2=r%2 → k*(k^2+3*r^2)+4 ≠ 4*(9*u^4)^3

/-- An interior split with both end factors whole or omitted. -/
def H3 : Prop := ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u := 10*v
    ∀ a b c d e : ℕ, a ∣ 3*u^2-1 → b ∣ 3*u^2+1 → c ∣ 3*u^2+1-3*u →
    d ∣ 3*u^2+1+3*u → e ∣ 9*u^4+3*u^2+1 →
    (a=1 ∨ a+1=3*u^2) → (e=1 ∨ e=9*u^4+3*u^2+1) →
    ((1 < b ∧ b < 3*u^2+1) ∨ (1 < c ∧ c < 3*u^2+1-3*u) ∨
      (1 < d ∧ d < 3*u^2+1+3*u)) →
    let k := a*b*c*d*e
    let w : ℤ := u
    0 < k → 50*w^8 < |(k:ℤ)-(9*w^4-1)| ^ 3 →
    4*w^2 < 5*|(k:ℤ)-(9*w^4-3*w-(1-9*w^3))| →
    4*w^2 < 5*|(k:ℤ)-(9*w^4+3*w-(1+9*w^3))| →
    ∀ r : ℕ, k%2=r%2 → k*(k^2+3*r^2)+4 ≠ 4*(9*u^4)^3

/-- For the short factor alone, the forced square lies strictly
between consecutive squares. -/
theorem no_short (u k r : ℕ) (hu : 2 ≤ u) (ha : k + 1 = 3*u^2)
    (eq : k * (k^2 + 3*r^2) + 4 = 4*(9*u^4)^3) : False := by
  have hp : 0 < u := by omega
  have h2 : 0 < u^2 := by positivity
  have hk : 0 < k := by omega
  have he : k * (k^2 + 3*r^2) + 4 =
      k * (4 * ((k+1)+1) * ((k+1)^4 + (k+1)^2 + 1)) + 4 := by
    rw [eq, show 9*u^4 = (k+1)^2 by rw [ha]; ring]
    ring
  have h := Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel he)
  rw [ha] at h
  have hk2 : k^2 + 6*u^2 = 9*u^4 + 1 := by
    nlinarith only [ha, congrArg (fun x : ℕ => x^2) ha]
  let F := 72*u^5 + 12*u^3 + 3*u
  let R := 72*u^4 + 87*u^2 + 16
  have identity : (4*r)^2 = F^2 + R := by
    unfold F R
    nlinarith only [h, hk2]
  have h4 : 0 < u^4 := by positivity
  have h24 : u^2 ≤ u^4 := by
    nlinarith only [Nat.mul_le_mul_right (u^2) (show 1 ≤ u^2 by omega)]
  have rem : R < 2*F+1 := by
    unfold F R
    nlinarith only [h4, h24, Nat.mul_le_mul_right (u^4) hu]
  have lower : F^2 < (4*r)^2 := by
    rw [identity]
    unfold R
    omega
  have upper : (4*r)^2 < (F+1)^2 := by
    nlinarith only [identity, rem]
  rcases le_or_gt (4*r) F with hle | hgt
  · exact (not_lt_of_ge (Nat.pow_le_pow_left hle 2)) lower
  · exact (not_lt_of_ge (Nat.pow_le_pow_left (show F+1 ≤ 4*r by omega) 2)) upper

/-- Equal parity cancels the factor of four in the signed-cube equation.
The remaining integer factors into five positive pieces. A divisor can be
split among them without assuming pairwise coprimality. -/
theorem split_five (u k r : ℕ) (hu : 2 ≤ u) (parity : k % 2 = r % 2)
    (eq : k * (k^2 + 3*r^2) + 4 = 4*(9*u^4)^3) :
    ∃ a b c d e : ℕ, a ∣ 3*u^2-1 ∧ b ∣ 3*u^2+1 ∧ c ∣ 3*u^2+1-3*u ∧
      d ∣ 3*u^2+1+3*u ∧ e ∣ 9*u^4+3*u^2+1 ∧ k=a*b*c*d*e := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, k^2 + 3*r^2 = 4*t := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · refine ⟨(k/2)^2 + 3*(r/2)^2, ?_⟩
      have hk : k = 2*(k/2) := by omega
      have hr : r = 2*(r/2) := by omega
      conv_lhs => rw [hk, hr]
      ring
    · refine ⟨(k/2)^2 + k/2 + 3*((r/2)^2+r/2) + 1, ?_⟩
      have hk : k = 2*(k/2)+1 := by omega
      have hr : r = 2*(r/2)+1 := by omega
      conv_lhs => rw [hk, hr]
      ring
  let z := (3*u^2-1)*(3*u^2+1)*(3*u^2+1-3*u)*(3*u^2+1+3*u)*(9*u^4+3*u^2+1)
  have fact : z+1 = (9*u^4)^3 := by
    have h1 : 1 ≤ 3*u^2 := by nlinarith
    have h2 : 3*u ≤ 3*u^2+1 := by nlinarith
    unfold z
    zify [h1,h2]
    ring
  have div : k ∣ z := by
    refine ⟨t, ?_⟩
    rw [ht, ← fact] at eq
    nlinarith only [eq]
  unfold z at div
  obtain ⟨abcd,e,habcd,he,hk⟩ := Nat.dvd_mul.mp div
  obtain ⟨abc,d,habc,hd,h4⟩ := Nat.dvd_mul.mp habcd
  obtain ⟨ab,c,hab,hc,h3⟩ := Nat.dvd_mul.mp habc
  obtain ⟨a,b,ha,hb,h2⟩ := Nat.dvd_mul.mp hab
  exact ⟨a,b,c,d,e,ha,hb,hc,hd,he, by rw [h2,h3,h4,hk]⟩

/-- Taking only whole factors leaves three possible values once the
    singleton factor 3u²−1 has been ruled out. -/
theorem whole (u k r : ℕ) (hu : 2 ≤ u)
    (eq : k * (k^2 + 3*r^2) + 4 = 4*(9*u^4)^3)
    (ha : k + 1 ≠ 3*u^2)
    (h : ∃ a b c d e : ℕ, (a=1 ∨ a+1=3*u^2) ∧ (b=1 ∨ b=3*u^2+1) ∧
      (c=1 ∨ c+3*u=3*u^2+1) ∧ (d=1 ∨ d=3*u^2+1+3*u) ∧
      (e=1 ∨ e=9*u^4+3*u^2+1) ∧ k=a*b*c*d*e) :
    k+1=9*u^4 ∨ k+3*u+1=9*u^4+9*u^3 ∨ k+9*u^3+1=9*u^4+3*u := by
  have residue : k % 3 = 2 := by
    have t := congrArg (fun x : ℕ => x % 3) eq
    change (k * (k^2 + 3*r^2) + 4) % 3 = 4*(9*u^4)^3 % 3 at t
    rw [Nat.add_mod, Nat.mul_mod k, Nat.add_mod (k^2), Nat.pow_mod k,
      Nat.mul_mod 3, Nat.mul_mod 4, Nat.pow_mod (9*u^4), Nat.mul_mod 9] at t
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with z | z | z
    · norm_num [z] at t
    · norm_num [z] at t
    · exact z
  have small : k < 2*(9*u^4) := by
    by_contra! le
    have cubes : (2*(9*u^4))^3 ≤ k^3 := by gcongr
    nlinarith only [eq,cubes,Nat.zero_le (k*r^2),Nat.zero_le (u^12)]
  obtain ⟨a,b,c,d,e,pa,pb,pc,pd,pe,p⟩ := h
  have mul1 {x y : ℕ} (hx : x%3=1) (hy : y%3=1) : x*y%3=1 := by
    rw [Nat.mul_mod,hx,hy]
  have first : a+1=3*u^2 := by
    rcases pa with one | full
    · have wrong : k%3=1 := by
        rw [p,one,one_mul]
        exact mul1 (mul1 (mul1 (by omega) (by omega)) (by omega)) (by omega)
      omega
    · exact full
  have sq : 4 ≤ u^2 := by nlinarith
  have usq : u ≤ u^2 := by nlinarith
  have fourth : u^2 ≤ u^4 := by nlinarith [Nat.mul_le_mul_left (u^2) sq]
  have al : 2*u^2 ≤ a := by omega
  have bl : 1 ≤ b := by omega
  have cl : 1 ≤ c := by omega
  have dl : 1 ≤ d := by omega
  -- After removing the first factor, the remaining product is below 9u².
  have rest : b*c*d*e < 9*u^2 := by
    by_contra! lo
    have big := Nat.mul_le_mul al lo
    nlinarith only [small,p,big]
  have last : e=1 := by
    rcases pe with one | full
    · exact one
    · have lo : 9*u^2 ≤ e := by omega
      have big := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bl cl) dl) lo
      simp only [one_mul] at big
      omega
  subst e
  rw [mul_one] at p rest
  by_cases low : b=1
  · subst b
    rw [mul_one] at p
    rw [one_mul] at rest
    rcases pd with one | full
    · subst d
      rw [mul_one] at p
      rcases pc with one | full
      · rw [one,mul_one] at p
        omega
      · right
        right
        nlinarith only [p,full,congrArg (fun x : ℕ => x*c) first,
          congrArg (fun x : ℕ => 3*u^2*x) full]
    · have lone : c=1 := by
        by_contra ne
        have big := Nat.mul_le_mul (show 3 ≤ c by omega) (show 3*u^2 ≤ d by omega)
        omega
      rw [lone,mul_one,full] at p
      right
      left
      nlinarith only [p,congrArg (fun x : ℕ => x*(3*u^2+1+3*u)) first]
  · have big : 3*u^2 ≤ b := by omega
    have lone : c*d < 3 := by
      by_contra! many
      have both := Nat.mul_le_mul big many
      rw [← mul_assoc] at both
      omega
    have csmall : c ≤ c*d := by simpa using Nat.mul_le_mul_left c dl
    have dsmall : d ≤ c*d := by simpa using Nat.mul_le_mul_right d cl
    have c1 : c=1 := by omega
    have d1 : d=1 := by omega
    rw [c1,d1,mul_one,mul_one,pb.resolve_left low] at p
    left
    nlinarith only [p,congrArg (fun x : ℕ => x*(3*u^2+1)) first]

/-- Two distinct integers of the same parity are at least two apart. -/
private theorem square_jump (r R : ℤ) (hr : 0 ≤ r) (hR : 0 < R)
    (par : r%2 = R%2) (ne : R ≠ r) :
    4*(R-1) ≤ |R^2-r^2| := by
  rcases le_or_gt R r with h|h
  · have le : R+2 ≤ r := by omega
    have := mul_self_le_mul_self (show 0 ≤ R+2 by omega) le
    nlinarith only [this,neg_le_abs (R^2-r^2)]
  · have le : r ≤ R-2 := by omega
    have := mul_self_le_mul_self hr le
    nlinarith only [this,le_abs_self (R^2-r^2)]

/-- Distance from a known signed pair. Keep k fixed and try x as
the first base. This gives a trial r of the correct parity. The gap
between squares forces a gap between admissible signed sums. -/
theorem exclusion (n k r x y : ℤ) (hk : 0 < k) (hr : 0 ≤ r)
    (par : k%2=r%2) (eq : k*(k^2+3*r^2)+4=4*n^3)
    (sol : x^3-y^3+1=n^3) (pos : k < 2*x) (ne : k ≠ x-y) :
    k*(2*x-k-1) ≤ |k-(x-y)| * (|y| + |k-(x-y)|)^2 := by
  let R := 2*x-k
  let z := x-k
  let B := |y| + |k-(x-y)|
  have ident : 3*k*(R^2-r^2)=4*(y^3-z^3) := by
    unfold R z
    linear_combination 4*sol - eq
  have diff : R ≠ r := by
    intro same
    have cubes : y^3=z^3 := by rw [same] at ident; linarith
    have nz : 0 < (y-z)^2 := sq_pos_of_ne_zero (by unfold z; omega)
    have pq : 0 < y^2+y*z+z^2 := by nlinarith only [nz,sq_nonneg (y+z)]
    have factor : (y-z)*(y^2+y*z+z^2) = 0 := by linear_combination cubes
    rcases mul_eq_zero.mp factor with h|h
    · unfold z at h; omega
    · exact pq.ne' h
  have gap := square_jump r R hr (by unfold R; omega) (by unfold R; omega) diff
  have hy : |y| ≤ B := le_add_of_nonneg_right (abs_nonneg _)
  have hz : |z| ≤ B := by
    rw [show z = y-(k-(x-y)) by unfold z; ring]
    exact abs_sub _ _
  have bound : |y^2+y*z+z^2| ≤ 3*B^2 := by
    have yy := mul_self_le_mul_self (abs_nonneg _) hy
    have zz := mul_self_le_mul_self (abs_nonneg _) hz
    rw [← sq, sq_abs] at yy zz
    apply abs_le.mpr
    constructor <;> nlinarith only [yy,zz,sq_nonneg (y-z),sq_nonneg (y+z),sq_nonneg B]
  have cost := congrArg (fun t : ℤ => |t|) ident
  change |3*k*(R^2-r^2)| = |4*(y^3-z^3)| at cost
  rw [show y^3-z^3 = (k-(x-y))*(y^2+y*z+z^2) by unfold z; ring,
    abs_mul, abs_mul (4:ℤ), abs_mul (k-(x-y)), abs_of_pos (show (0:ℤ)<3*k by omega),
    abs_of_pos (by decide : (0:ℤ)<4)] at cost
  change k*(R-1) ≤ |k-(x-y)| * B^2
  linarith only [cost, mul_le_mul_of_nonneg_left gap hk.le,
    mul_le_mul_of_nonneg_left bound (abs_nonneg (k-(x-y)))]

/-- The separation inequality forces a cubic gap around the central sum. -/
theorem central_bound (u k : ℤ) (hu : 10 ≤ u)
    (cost : k*(2*(9*u^4)-k-1) ≤ |k-(9*u^4-1)| * (|(1:ℤ)| + |k-(9*u^4-1)|)^2) :
    50*u^8 < |k-(9*u^4-1)| ^ 3 := by
  let d := |k-(9*u^4-1)|
  have hd : 0 ≤ d := abs_nonneg _
  rw [abs_one] at cost
  change k*(2*(9*u^4)-k-1) ≤ d*(1+d)^2 at cost
  change 50*u^8 < d^3
  by_contra! small
  have hp : 0 < u := by omega
  have h3 : 0 < u^3 := by positivity
  have h6 : 0 < u^6 := by positivity
  have h8 : 0 < u^8 := by positivity
  have near : d ≤ 4*u^3 := by
    by_contra! far
    have nonneg : 0 ≤ 4*u^3 := by positivity
    have cube := pow_le_pow_left₀ nonneg far.le 3
    nlinarith only [cube, small, h8, mul_le_mul_of_nonneg_right hu h8.le]
  have left : -(k-(9*u^4-1)) ≤ d := neg_le_abs _
  have right : k-(9*u^4-1) ≤ d := le_abs_self _
  have h4 : 10*u^3 ≤ u^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu h3.le]
  have lo : 8*u^4 ≤ k := by omega
  have hi : 8*u^4 ≤ 2*(9*u^4)-k-1 := by omega
  have nonneg : 0 ≤ 8*u^4 := by positivity
  have lower := mul_le_mul lo hi nonneg (nonneg.trans lo)
  have h2 : 100 ≤ u^2 := by
    nlinarith only [mul_le_mul hu hu (by decide : (0:ℤ) ≤ 10) hp.le]
  have h36 : u^3 ≤ u^6 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ u^3 by omega) h3.le]
  have upper : d*(1+d)^2 < 60*u^8 := by
    nlinarith only [small, near, pow_le_pow_left₀ hd near 2, h36, h8,
      mul_le_mul_of_nonneg_right h2 h6.le]
  nlinarith only [cost, lower, upper, h8]

/-- In the outer range the cost inequality forces separation by
    strictly more than four fifths of u². -/
theorem outer_bound (u k x y : ℤ) (hu : 10 ≤ u) (hx : 9*u^4-3*u ≤ x)
    (hy : |y| ≤ 9*u^3+1)
    (cost : k*(2*x-k-1) ≤ |k-(x-y)| * (|y| + |k-(x-y)| )^2) :
    4*u^2 < 5*|k-(x-y)| := by
  let d := |k-(x-y)|
  let a := |y| + d
  have up : 0 < u := by omega
  have dp : 0 ≤ d := abs_nonneg _
  have ap : 0 ≤ a := add_nonneg (abs_nonneg _) dp
  have u2 : 10*u ≤ u^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu up.le]
  have u3 : 10*u^2 ≤ u^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
  have u4 : 10*u^3 ≤ u^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ u^3 by positivity)]
  by_contra! close
  change 5*d ≤ 4*u^2 at close
  change k*(2*x-k-1) ≤ d*a^2 at cost
  have a3 : 2*a ≤ 19*u^3 := by
    unfold a
    linarith only [close,hy,u3,u2,hu]
  have a4 : a ≤ u^4 := by linarith only [a3,u4,ap]
  have dist : -a ≤ k-x ∧ k-x ≤ a := by
    have hd := abs_le.mp (show |k-(x-y)| ≤ d from le_rfl)
    have yy := abs_le.mp (le_refl |y| )
    unfold a
    constructor <;> linarith only [hd.1,hd.2,yy.1,yy.2]
  have sq : (k-x)^2 ≤ u^8 := by
    have lo : 0 ≤ u^4 + (k-x) := by linarith only [a4,dist.1]
    have hi : 0 ≤ u^4 - (k-x) := by linarith only [a4,dist.2]
    nlinarith only [mul_nonneg lo hi]
  have xlo : 89*u^4 ≤ 10*(x-1) := by linarith only [hx,u4,u3,u2,hu]
  have xhi : 89*u^4 ≤ 10*x := by linarith only [xlo]
  have xp : 0 ≤ 89*u^4 := by positivity
  have xprod := mul_le_mul xlo xhi xp (xp.trans xlo)
  have big : u^4 ≤ u^8 := by
    have one : 1 ≤ u^4 := by linarith only [hu,u2,u3,u4]
    nlinarith only [mul_le_mul_of_nonneg_right one (show 0 ≤ u^4 by positivity)]
  have floorCost : 75*u^8 ≤ k*(2*x-k-1) := by
    nlinarith only [xprod,sq,dist.2,a4,big,show 0 ≤ u^8 by positivity]
  have cap : 4*a^2 ≤ 361*u^6 := by
    nlinarith only [mul_self_le_mul_self (show 0 ≤ 2*a by positivity) a3]
  have ceilingCost := mul_le_mul close cap (by positivity) (by positivity)
  nlinarith only [floorCost,cost,ceilingCost,show 0 < u^8 by positivity]

/-- Every further signed sum avoids three explicit intervals. -/
theorem apart (u k r : ℤ) (hu : 10 ≤ u) (hk : 0 < k) (hr : 0 ≤ r)
    (par : k%2=r%2) (eq : k*(k^2+3*r^2)+4=4*(9*u^4)^3)
    (no : ¬ (k+1=9*u^4 ∨ k+3*u+1=9*u^4+9*u^3 ∨ k+9*u^3+1=9*u^4+3*u)) :
    50*u^8 < |k-(9*u^4-1)| ^ 3 ∧
    4*u^2 < 5*|k-(9*u^4-3*u-(1-9*u^3))| ∧
    4*u^2 < 5*|k-(9*u^4+3*u-(1+9*u^3))| := by
  have up : 0 < u := by omega
  have le : 4*k < 7*(9*u^4) := by
    by_contra! h
    have big : (7*(9*u^4))^3 ≤ (4*k)^3 := by gcongr
    nlinarith only [big, eq, mul_nonneg hk.le (sq_nonneg r),
      show (0:ℤ) ≤ u^12 by positivity]
  have low : 10*u ≤ u^4 := by
    have f : 10 ≤ u^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u),show 100 ≤ u^2 by nlinarith]
    nlinarith only [mul_le_mul_of_nonneg_right f up.le]
  refine ⟨central_bound u k hu ?_, outer_bound u k (9*u^4-3*u) (1-9*u^3) hu le_rfl ?_ ?_,
    outer_bound u k (9*u^4+3*u) (1+9*u^3) hu (by omega) ?_ ?_⟩
  · exact exclusion (9*u^4) k r (9*u^4) 1 hk hr par eq (by ring) (by omega) (by omega)
  · have p : 0 < u^3 := by positivity
    apply abs_le.mpr
    omega
  · exact exclusion (9*u^4) k r (9*u^4-3*u) (1-9*u^3) hk hr par eq
      (by ring) (by omega) (by omega)
  · exact le_of_eq ((abs_of_pos (by positivity : 0 < 1+9*u^3)).trans (add_comm _ _))
  · exact exclusion (9*u^4) k r (9*u^4+3*u) (1+9*u^3) hk hr par eq
      (by ring) (by omega) (by omega)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281789_R1.H4 := by
  intro h₁ h₂ h₃ v hv term u n k r hk par eq
  have hu : 10 ≤ u := by unfold u; omega
  change k*(k^2+3*r^2)+4 = 4*(9*u^4)^3 at eq
  change k+1=9*u^4 ∨ k+3*u+1=9*u^4+9*u^3 ∨ k+9*u^3+1=9*u^4+3*u
  by_contra no
  have cond : ¬ ((k:ℤ)+1=9*(u:ℤ)^4 ∨ (k:ℤ)+3*u+1=9*(u:ℤ)^4+9*(u:ℤ)^3 ∨
      (k:ℤ)+9*(u:ℤ)^3+1=9*(u:ℤ)^4+3*u) := by exact_mod_cast no
  have intEq : (k:ℤ)*((k:ℤ)^2+3*(r:ℤ)^2)+4=4*(9*(u:ℤ)^4)^3 := by exact_mod_cast eq
  obtain ⟨mid,top,bot⟩ := apart u k r (by omega) (by omega) (by omega)
    (by omega) intEq cond
  have ha0 : k+1 ≠ 3*u^2 := fun h => no_short u k r (by omega) h eq
  obtain ⟨a,b,c,d,e,pa,pb,pc,pd,pe,p⟩ := split_five u k r (by omega) par eq
  subst k
  have range {j x : ℕ} (dv : j ∣ x) (pos : 0 < x) : 1 ≤ j ∧ j ≤ x :=
    ⟨Nat.pos_of_dvd_of_pos dv pos,Nat.le_of_dvd pos dv⟩
  have ha := range pa (Nat.sub_pos_of_lt (by nlinarith))
  have he := range pe (by positivity)
  have hb := range pb (by positivity)
  have hc := range pc (Nat.sub_pos_of_lt (by nlinarith))
  have hd := range pd (by positivity)
  by_cases first : a=1 ∨ a+1=3*u^2
  · by_cases last : e=1 ∨ e=9*u^4+3*u^2+1
    · by_cases interior : (1 < b ∧ b < 3*u^2+1) ∨ (1 < c ∧ c < 3*u^2+1-3*u) ∨
          (1 < d ∧ d < 3*u^2+1+3*u)
      · exact h₃ v hv term a b c d e pa pb pc pd pe first last interior hk mid top bot r par eq
      · exact no (whole u _ r (by omega) eq ha0
          ⟨a,b,c,d,e,first,by omega,by omega,by omega,last,rfl⟩)
    · exact h₂ v hv term a b c d e pa pb pc pd pe first (by omega) (show e < 9*u^4+3*u^2+1 by omega) hk mid top bot r par eq
  · exact h₁ v hv term a b c d e pa pb pc pd pe (by omega) (show a < 3*u^2-1 by omega) hk mid top bot r par eq

end OMA.R_oeis_a281789_R1_H4_R1
