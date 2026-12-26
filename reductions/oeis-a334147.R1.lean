import OMAStatements.S_oeis_a334147
import Mathlib

-- Reduction oeis-a334147.R1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A334147

/-!
# Two fourth-power shifts and a binary quadratic form

Completing the squares gives
  24 n + 5 = 24 x^4 + 3 (4 y + 1)^2 + 2 (6 z + 1)^2.
The signs needed to recover y and z are forced up to congruence by this equation.

For the tail we ask only for congruence witnesses after removing a square.
For d = 5 mod 24, a square root of -6 mod d gives two points in an
integer rectangle in the same residue class. The norm of their difference
is a positive multiple of d strictly below 5d. Reduction modulo 3 leaves
only 2d and 3d. Either case produces a representation by 3a^2+2b^2.

H1 and H2 are sufficient conditions. This does not require an assertion
about a fourth-power term being unique whenever the whole triple is.
-/

namespace OMA.R_oeis_a334147_R1

/- A rectangle with one more point than a complete residue system.
The two squared side lengths have respective budgets 2d and d/2. -/
private theorem rect_size (d : ℕ) :
    d < ((2*d).sqrt+1) * ((d/2).sqrt+1) := by
  let a := (2*d).sqrt
  let b := (d/2).sqrt
  have ha : a^2 ≤ 2*d := Nat.sqrt_le' _
  have hb : d/2 < (b+1)^2 := Nat.lt_succ_sqrt' _
  have ha' : 2*d < (a+1)^2 := Nat.lt_succ_sqrt' _
  have side : a+1 ≤ 2*(b+1) := by
    by_contra! h
    have l := Nat.pow_le_pow_left (show 2*(b+1) ≤ a by omega) 2
    rw [mul_pow] at l
    norm_num at l
    omega
  have bound := Nat.mul_le_mul_left (a+1) side
  change d < (a+1)*(b+1)
  nlinarith only [ha',bound]

private theorem square_diff {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    ((x : ℤ) - y)^2 ≤ (m : ℤ)^2 := by
  have b : (0:ℤ) ≤ m - ((x:ℤ)-y) := by omega
  have c : (0:ℤ) ≤ m + ((x:ℤ)-y) := by omega
  nlinarith only [mul_nonneg b c]

private theorem small_multiple (d w : ℕ) (hd : 0<d) (hodd : d%2=1) (hw : d ∣ w^2+6) :
    ∃ X Y : ℤ, 0 < X^2+6*Y^2 ∧ X^2+6*Y^2 < 5*d ∧ (d:ℤ) ∣ X^2+6*Y^2 := by
  let a := (2*d).sqrt
  let b := (d/2).sqrt
  let F : Fin (a+1) × Fin (b+1) → Fin d :=
    fun ij => ⟨(ij.1.val+w*ij.2.val)%d,Nat.mod_lt _ hd⟩
  have more : Fintype.card (Fin d) < Fintype.card (Fin (a+1) × Fin (b+1)) := by
    simp only [Fintype.card_fin,Fintype.card_prod]
    exact rect_size d
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F more
  let X := (i.val : ℤ)-k.val
  let Y := (j.val : ℤ)-l.val
  refine ⟨X,Y,?_,?_,?_⟩
  · have nxy : X ≠ 0 ∨ Y ≠ 0 := by
      by_contra! z
      apply ne
      exact Prod.ext (Fin.ext (show i.val=k.val by dsimp [X] at z;omega))
        (Fin.ext (show j.val=l.val by dsimp [Y] at z;omega))
    rcases nxy with q|q
    · nlinarith only [sq_pos_of_ne_zero q, sq_nonneg Y]
    · nlinarith only [sq_pos_of_ne_zero q, sq_nonneg X]
  · have xx : X^2 ≤ (a:ℤ)^2 := square_diff (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ k.isLt)
    have yy : Y^2 ≤ (b:ℤ)^2 := square_diff (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ l.isLt)
    have ha : (a:ℤ)^2 ≤ 2*d := by exact_mod_cast (Nat.sqrt_le' (2*d))
    have hb : (b:ℤ)^2 ≤ ((d/2:ℕ):ℤ) := by exact_mod_cast (Nat.sqrt_le' (d/2))
    omega
  · have hm : (i.val+w*j.val)%d=(k.val+w*l.val)%d := congrArg Fin.val eq
    have hn : i.val+w*j.val+d*((k.val+w*l.val)/d) =
        k.val+w*l.val+d*((i.val+w*j.val)/d) := by
      have hleft := Nat.mod_add_div (i.val+w*j.val) d
      have := Nat.mod_add_div (k.val+w*l.val) d
      omega
    have hz : (i.val:ℤ)+w*j.val+d*((((k.val+w*l.val)/d):ℕ):ℤ) =
        k.val+(w:ℤ)*l.val+d*((((i.val+w*j.val)/d):ℕ):ℤ) := by exact_mod_cast hn
    have dv : (d:ℤ) ∣ X + w*Y := by
      refine ⟨((i.val+w*j.val)/d:ℕ)-(((k.val+w*l.val)/d:ℕ):ℤ),?_⟩
      rw [mul_sub, mul_sub]
      omega
    have dv' : (d:ℤ) ∣ (w:ℤ)^2+6 := by exact_mod_cast hw
    rw [show X^2+6*Y^2=(X+w*Y)*(X-w*Y)+((w:ℤ)^2+6)*Y^2 by ring]
    obtain ⟨s,hs⟩ := dv
    obtain ⟨r,hr⟩ := dv'
    refine ⟨s*(X-w*Y)+r*Y^2,?_⟩
    rw [hs,hr]
    ring

private theorem mod3 (x : ℤ) : x^2%3=0 ∧ x%3=0 ∨ x^2%3=1 ∧ x%3≠0 := by
  rw [pow_two,Int.mul_emod]
  have tr : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases tr with h|h|h <;> rw [h] <;> decide

private theorem mod4 (x : ℤ) : x^2%4=0 ∧ x%2=0 ∨ x^2%4=1 ∧ x%2=1 := by
  rw [pow_two,Int.mul_emod]
  have tr : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases tr with h|h|h|h <;> rw [h] <;> norm_num <;> omega

/-- A root of -6 modulo d yields a representation of d in the class 5 mod 24.
The rectangle bound leaves four possible multipliers, of which two
are excluded by the square residues modulo three. -/
theorem form_of_root (d w : ℕ) (hd : d%24=5) (hw : d ∣ w^2+6) :
    ∃ a b : ℤ, 3*a^2+2*b^2=d := by
  obtain ⟨x,y,pos,le,k,eq⟩ := small_multiple d w (by omega) (by omega) hw
  have dp : (0:ℤ)<d := by omega
  have kl : 0<k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos dp.le h
    nlinarith only [eq,pos,this]
  have ku : k<5 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h dp.le
    nlinarith only [eq,le,this]
  have xx := mod3 x
  have ch : k=2 ∨ k=3 := by
    have zz : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases zz with h|h|h|h <;> rw [h] at eq <;> omega
  rcases ch with h|h
  · rw [h] at eq
    have := mod4 x
    have ex : 2*(x/2)=x := by omega
    refine ⟨y,x/2,?_⟩
    rw [← ex] at eq
    nlinarith only [eq]
  · rw [h] at eq
    have ex : 3*(x/3)=x := by omega
    refine ⟨x/3,y,?_⟩
    rw [← ex] at eq
    nlinarith only [eq]

/-- The residues force a choice of signs giving the two integer variables. -/
theorem from_form {n x : ℕ} {a b : ℤ}
    (h : 24*(x:ℤ)^4+3*a^2+2*b^2 = 24*n+5) :
    ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^4+y*(2*y+1)+z*(3*z+1) := by
  have a4 := mod4 a
  have b4 := mod4 b
  have b3 := mod3 b
  have ea : ∃ y : ℤ, (4*y+1)^2=a^2 := by
    by_cases h1 : a%4=1
    · refine ⟨(a-1)/4,?_⟩
      rw [show 4*((a-1)/4)+1 = a by omega]
    · refine ⟨(-a-1)/4,?_⟩
      rw [show 4*((-a-1)/4)+1 = -a by omega];ring
  have eb : ∃ z : ℤ, (6*z+1)^2=b^2 := by
    have nb : b%3≠0 := by omega
    have odd : b%2=1 := by omega
    have two : (b%6)%2=1 := by rw [Int.emod_emod_of_dvd b (by decide : (2:ℤ) ∣ 6)];exact odd
    have three : (b%6)%3≠0 := by rw [Int.emod_emod_of_dvd b (by decide : (3:ℤ) ∣ 6)];exact nb
    have orders : b%6=1 ∨ b%6=5 := by
      have r : b%6=0 ∨ b%6=1 ∨ b%6=2 ∨ b%6=3 ∨ b%6=4 ∨ b%6=5 := by omega
      rcases r with h|h|h|h|h|h <;> rw [h] at two three ⊢ <;> first | contradiction | decide
    by_cases h1 : b%6=1
    · refine ⟨(b-1)/6,?_⟩
      rw [show 6*((b-1)/6)+1 = b by omega]
    · refine ⟨(-b-1)/6,?_⟩
      rw [show 6*((-b-1)/6)+1 = -b by omega];ring
  obtain ⟨y,hy⟩ := ea
  obtain ⟨z,hz⟩ := eb
  refine ⟨y,z,?_⟩
  rw [←hy,←hz] at h
  nlinarith only [h]

theorem from_residue {n x : ℕ}
    (h : ∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ 24*x^4+g^2*d=24*n+5) :
    ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^4+y*(2*y+1)+z*(3*z+1) := by
  obtain ⟨g,d,w,hd,hw,e⟩ := h
  obtain ⟨a,b,r⟩ := form_of_root d w hd hw
  have hz : 24*(x:ℤ)^4+(g:ℤ)^2*d=24*n+5 := by exact_mod_cast e
  apply from_form (a:=g*a) (b:=g*b)
  rw [← hz,← r]
  ring

/-- Two distinct fourth-power coordinates in a finite interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 1277405 < n → n < 8388608 →
    ∃ x u : ℕ, x ≠ u ∧
      (∃ y z : ℤ, (n:ℤ) = (x:ℤ)^4+y*(2*y+1)+z*(3*z+1)) ∧
      ∃ y z : ℤ, (n:ℤ) = (u:ℤ)^4+y*(2*y+1)+z*(3*z+1)

/-- For the tail, two shifts for which removing a square leaves a modulus
in the class 5 mod 24 admitting a square root of -6. -/
def H2 : Prop :=
  ∀ n : ℕ, 8388608 ≤ n →
    ∃ x u : ℕ, x ≠ u ∧
      (∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ 24*x^4+g^2*d=24*n+5) ∧
      ∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ 24*u^4+g^2*d=24*n+5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334147.main := by
  intro first tail n hn
  by_contra! big
  have two : ∃ x u : ℕ, x ≠ u ∧
      (∃ y z : ℤ, (n:ℤ) = (x:ℤ)^4+y*(2*y+1)+z*(3*z+1)) ∧
      ∃ y z : ℤ, (n:ℤ) = (u:ℤ)^4+y*(2*y+1)+z*(3*z+1) := by
    rcases lt_or_ge n 8388608 with lo|hi
    · exact first n big lo
    obtain ⟨x,u,hx,p,q⟩ := tail n hi
    exact ⟨x,u,hx,from_residue p,from_residue q⟩
  obtain ⟨x,u,ne,⟨y,z,hx⟩,v,w,hu⟩ := two
  obtain ⟨t,_,only⟩ := hn
  have same : (x,y,z) = (u,v,w) := (only (x,y,z) hx).trans (only (u,v,w) hu).symm
  exact ne (congrArg Prod.fst same)

end OMA.R_oeis_a334147_R1
