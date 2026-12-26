import OMAReductions.R_oeis_a395008_R1_H2_R1_H1_R1
import Mathlib

/- A positive semidefinite integral ternary form with an integral Gram
matrix of determinant one represents only sums of three squares. We use
Selling reduction on the six scalar products of a superbase. -/

namespace PolygonalSums.Selling

structure Conorm where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def Conorm.value (p : Conorm) (x y z : ℤ) : ℤ :=
  p.a*x^2 + p.b*y^2 + p.c*z^2 + p.d*(x-y)^2 + p.e*(x-z)^2 + p.f*(y-z)^2

def Conorm.weight (p : Conorm) : ℤ := p.a+p.b+p.c+p.d+p.e+p.f

/-- The sixteen spanning trees of the four superbase vectors. -/
def Conorm.det (p : Conorm) : ℤ :=
  p.a*p.b*p.c + p.a*p.b*p.e + p.a*p.b*p.f + p.a*p.c*p.d +
  p.a*p.c*p.f + p.a*p.d*p.e + p.a*p.d*p.f + p.a*p.e*p.f +
  p.b*p.c*p.d + p.b*p.c*p.e + p.b*p.d*p.e + p.b*p.d*p.f +
  p.b*p.e*p.f + p.c*p.d*p.e + p.c*p.d*p.f + p.c*p.e*p.f
  
def Squares (n : ℤ) : Prop := ∃ x y z : ℤ, n=x^2+y^2+z^2

private theorem factors_of_one {u v w : ℤ} (hu : 0≤u) (_hv : 0≤v)
    (hw : 0≤w) (h : u*v*w=1) : u=1 ∧ v=1 ∧ w=1 := by
  have h₁ : u*v=1 ∧ w=1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with hh|hh
    · exact hh
    · omega
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h₁.1 with hh|hh
  · exact ⟨hh.1,hh.2,h₁.2⟩
  · omega

/-- In a nonnegative conorm system of determinant one, the positive
edges form a tree with three unit weights. -/
private theorem reduced_values (a b c d e f : ℤ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e) (hf : 0≤f)
    (hdet : (Conorm.mk a b c d e f).det=1) (x y z : ℤ) :
    Squares ((Conorm.mk a b c d e f).value x y z) := by
  simp only [Conorm.det] at hdet
  have habc : 0≤a*b*c := by positivity
  have habe : 0≤a*b*e := by positivity
  have habf : 0≤a*b*f := by positivity
  have hacd : 0≤a*c*d := by positivity
  have hacf : 0≤a*c*f := by positivity
  have hade : 0≤a*d*e := by positivity
  have hadf : 0≤a*d*f := by positivity
  have haef : 0≤a*e*f := by positivity
  have hbcd : 0≤b*c*d := by positivity
  have hbce : 0≤b*c*e := by positivity
  have hbde : 0≤b*d*e := by positivity
  have hbdf : 0≤b*d*f := by positivity
  have hbef : 0≤b*e*f := by positivity
  have hcde : 0≤c*d*e := by positivity
  have hcdf : 0≤c*d*f := by positivity
  have hcef : 0≤c*e*f := by positivity
  have trees : a*b*c=1 ∨
      a*b*e=1 ∨
      a*b*f=1 ∨
      a*c*d=1 ∨
      a*c*f=1 ∨
      a*d*e=1 ∨
      a*d*f=1 ∨
      a*e*f=1 ∨
      b*c*d=1 ∨
      b*c*e=1 ∨
      b*d*e=1 ∨
      b*d*f=1 ∨
      b*e*f=1 ∨
      c*d*e=1 ∨
      c*d*f=1 ∨
      c*e*f=1 := by omega
  rcases trees with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one ha hb hc h
    simp only [one_mul, mul_one] at *
    have ⟨hd0,he0,hf0⟩ : d=0 ∧ e=0 ∧ f=0 := by omega
    exact ⟨x,y,z,by simp [Conorm.value,hd0,he0,hf0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one ha hb he h
    simp only [one_mul, mul_one] at *
    have ⟨hc0,hd0,hf0⟩ : c=0 ∧ d=0 ∧ f=0 := by omega
    exact ⟨x,y,(x-z),by simp [Conorm.value,hc0,hd0,hf0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one ha hb hf h
    simp only [one_mul, mul_one] at *
    have ⟨hc0,hd0,he0⟩ : c=0 ∧ d=0 ∧ e=0 := by omega
    exact ⟨x,y,(y-z),by simp [Conorm.value,hc0,hd0,he0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one ha hc hd h
    simp only [one_mul, mul_one] at *
    have ⟨hb0,he0,hf0⟩ : b=0 ∧ e=0 ∧ f=0 := by omega
    exact ⟨x,z,(x-y),by simp [Conorm.value,hb0,he0,hf0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one ha hc hf h
    simp only [one_mul, mul_one] at *
    have ⟨hb0,hd0,he0⟩ : b=0 ∧ d=0 ∧ e=0 := by omega
    exact ⟨x,z,(y-z),by simp [Conorm.value,hb0,hd0,he0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one ha hd he h
    simp only [one_mul, mul_one] at *
    have ⟨hb0,hc0,hf0⟩ : b=0 ∧ c=0 ∧ f=0 := by omega
    exact ⟨x,(x-y),(x-z),by simp [Conorm.value,hb0,hc0,hf0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one ha hd hf h
    simp only [one_mul, mul_one] at *
    have ⟨hb0,hc0,he0⟩ : b=0 ∧ c=0 ∧ e=0 := by omega
    exact ⟨x,(x-y),(y-z),by simp [Conorm.value,hb0,hc0,he0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one ha he hf h
    simp only [one_mul, mul_one] at *
    have ⟨hb0,hc0,hd0⟩ : b=0 ∧ c=0 ∧ d=0 := by omega
    exact ⟨x,(x-z),(y-z),by simp [Conorm.value,hb0,hc0,hd0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one hb hc hd h
    simp only [one_mul, mul_one] at *
    have ⟨ha0,he0,hf0⟩ : a=0 ∧ e=0 ∧ f=0 := by omega
    exact ⟨y,z,(x-y),by simp [Conorm.value,ha0,he0,hf0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one hb hc he h
    simp only [one_mul, mul_one] at *
    have ⟨ha0,hd0,hf0⟩ : a=0 ∧ d=0 ∧ f=0 := by omega
    exact ⟨y,z,(x-z),by simp [Conorm.value,ha0,hd0,hf0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one hb hd he h
    simp only [one_mul, mul_one] at *
    have ⟨ha0,hc0,hf0⟩ : a=0 ∧ c=0 ∧ f=0 := by omega
    exact ⟨y,(x-y),(x-z),by simp [Conorm.value,ha0,hc0,hf0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one hb hd hf h
    simp only [one_mul, mul_one] at *
    have ⟨ha0,hc0,he0⟩ : a=0 ∧ c=0 ∧ e=0 := by omega
    exact ⟨y,(x-y),(y-z),by simp [Conorm.value,ha0,hc0,he0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one hb he hf h
    simp only [one_mul, mul_one] at *
    have ⟨ha0,hc0,hd0⟩ : a=0 ∧ c=0 ∧ d=0 := by omega
    exact ⟨y,(x-z),(y-z),by simp [Conorm.value,ha0,hc0,hd0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one hc hd he h
    simp only [one_mul, mul_one] at *
    have ⟨ha0,hb0,hf0⟩ : a=0 ∧ b=0 ∧ f=0 := by omega
    exact ⟨z,(x-y),(x-z),by simp [Conorm.value,ha0,hb0,hf0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one hc hd hf h
    simp only [one_mul, mul_one] at *
    have ⟨ha0,hb0,he0⟩ : a=0 ∧ b=0 ∧ e=0 := by omega
    exact ⟨z,(x-y),(y-z),by simp [Conorm.value,ha0,hb0,he0]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := factors_of_one hc he hf h
    simp only [one_mul, mul_one] at *
    have ⟨ha0,hb0,hd0⟩ : a=0 ∧ b=0 ∧ d=0 := by omega
    exact ⟨z,(x-z),(y-z),by simp [Conorm.value,ha0,hb0,hd0]⟩

/-- Total Selling weight is half the sum of the norms of the four
superbase vectors. -/
private theorem weight_nonneg {p : Conorm} (hp : ∀ x y z, 0≤p.value x y z) :
    0≤p.weight := by
  have h₀ := hp (-1) (-1) (-1)
  have h₁ := hp 1 0 0
  have h₂ := hp 0 1 0
  have h₃ := hp 0 0 1
  simp [Conorm.value,Conorm.weight] at *
  omega

/-- A negative conorm gives an integral involution decreasing the total
weight and preserving every represented integer and the determinant. -/
private theorem reduce_step (p : Conorm)
    (h : ¬(0≤p.a ∧ 0≤p.b ∧ 0≤p.c ∧ 0≤p.d ∧ 0≤p.e ∧ 0≤p.f)) :
    ∃ r : Conorm, r.weight < p.weight ∧ r.det = p.det ∧
      (∀ n, (∃ x y z, r.value x y z=n) ↔ ∃ x y z, p.value x y z=n) := by
  by_cases ha : p.a<0
  · let r : Conorm := ⟨-p.a,p.a+p.b,p.a+p.c,p.a+p.e,p.a+p.d,-p.a+p.f⟩
    refine ⟨r,?_,?_,?_⟩
    · dsimp [r,Conorm.weight]
      omega
    · dsimp [r,Conorm.det]
      ring
    · intro n
      constructor <;> rintro ⟨x,y,z,hv⟩
      · refine ⟨(-x+y+z),y,z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
      · refine ⟨(-x+y+z),y,z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
  by_cases hb : p.b<0
  · let r : Conorm := ⟨p.a+p.b,-p.b,p.b+p.c,p.b+p.f,-p.b+p.e,p.b+p.d⟩
    refine ⟨r,?_,?_,?_⟩
    · dsimp [r,Conorm.weight]
      omega
    · dsimp [r,Conorm.det]
      ring
    · intro n
      constructor <;> rintro ⟨x,y,z,hv⟩
      · refine ⟨x,(-y+x+z),z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
      · refine ⟨x,(-y+x+z),z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
  by_cases hc : p.c<0
  · let r : Conorm := ⟨p.a+p.c,p.b+p.c,-p.c,-p.c+p.d,p.c+p.f,p.c+p.e⟩
    refine ⟨r,?_,?_,?_⟩
    · dsimp [r,Conorm.weight]
      omega
    · dsimp [r,Conorm.det]
      ring
    · intro n
      constructor <;> rintro ⟨x,y,z,hv⟩
      · refine ⟨x,y,(-z+x+y),?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
      · refine ⟨x,y,(-z+x+y),?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
  by_cases hd : p.d<0
  · let r : Conorm := ⟨p.d+p.e,p.b+p.d,p.c-p.d,-p.d,p.a+p.d,p.d+p.f⟩
    refine ⟨r,?_,?_,?_⟩
    · dsimp [r,Conorm.weight]
      omega
    · dsimp [r,Conorm.det]
      ring
    · intro n
      constructor <;> rintro ⟨x,y,z,hv⟩
      · refine ⟨(-x+z),y,z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
      · refine ⟨(-x+z),y,z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
  by_cases he : p.e<0
  · let r : Conorm := ⟨p.d+p.e,p.b-p.e,p.c+p.e,p.a+p.e,-p.e,p.e+p.f⟩
    refine ⟨r,?_,?_,?_⟩
    · dsimp [r,Conorm.weight]
      omega
    · dsimp [r,Conorm.det]
      ring
    · intro n
      constructor <;> rintro ⟨x,y,z,hv⟩
      · refine ⟨(-x+y),y,z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
      · refine ⟨(-x+y),y,z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
  by_cases hf : p.f<0
  · let r : Conorm := ⟨p.a-p.f,p.d+p.f,p.c+p.f,p.b+p.f,p.e+p.f,-p.f⟩
    refine ⟨r,?_,?_,?_⟩
    · dsimp [r,Conorm.weight]
      omega
    · dsimp [r,Conorm.det]
      ring
    · intro n
      constructor <;> rintro ⟨x,y,z,hv⟩
      · refine ⟨x,(-y+x),z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
      · refine ⟨x,(-y+x),z,?_⟩
        rw [← hv]
        dsimp [r,Conorm.value]
        ring
  omega

/-- Every value of a positive semidefinite integral Gram form of
determinant one in three variables is a sum of three integral squares. -/
theorem squares_of_det_one (p : Conorm) (hdet : p.det=1)
    (hp : ∀ x y z, 0≤p.value x y z) (x y z : ℤ) : Squares (p.value x y z) := by
  generalize hw : p.weight.toNat = w
  induction w using Nat.strong_induction_on generalizing p x y z with
  | h w ih =>
    by_cases h : 0≤p.a ∧ 0≤p.b ∧ 0≤p.c ∧ 0≤p.d ∧ 0≤p.e ∧ 0≤p.f
    · obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
      exact reduced_values _ _ _ _ _ _ ha hb hc hd he hf hdet x y z
    · obtain ⟨r,hr,hrd,equiv⟩ := reduce_step p h
      have hrp : ∀ a b c, 0≤r.value a b c := by
        intro a b c
        obtain ⟨i,j,k,he⟩ := (equiv _).mp ⟨a,b,c,rfl⟩
        rw [← he]
        exact hp _ _ _
      obtain ⟨a,b,c,he⟩ := (equiv _).mpr ⟨x,y,z,rfl⟩
      have hn := weight_nonneg hrp
      have hlt : r.weight.toNat < w := by omega
      rw [← he]
      exact ih _ hlt r (hrd.trans hdet) hrp a b c rfl

end PolygonalSums.Selling

/- Dirichlet's integral unimodular ternary form, expressed in Selling
conorms. A modular square root supplies the arithmetic certificate. -/

namespace PolygonalSums.Selling

theorem squares_of_certificate {n p d x y : ℤ} (hn : 0<n) (hp : 0<p)
    (hd : d*n=p+1) (hy : p*y=x^2+d) : Squares n := by
  let C : Conorm := ⟨y+x+1,p+x,n+1,-x,-1,0⟩
  have hdet : C.det=1 := by
    dsimp [C,Conorm.det]
    linear_combination n*hy+hd
  have hpos : ∀ a b c : ℤ, 0≤C.value a b c := by
    intro a b c
    have hi : n*p*C.value a b c =
        n*(p*b+x*a)^2 + p*(n*c+a)^2 + a^2 := by
      dsimp [C,Conorm.value]
      linear_combination n*a^2*hy + a^2*hd
    have hprod : 0≤n*p*C.value a b c := hi.symm ▸ by positivity
    exact nonneg_of_mul_nonneg_right hprod (by positivity)
  have ht := squares_of_det_one C hdet hpos 0 0 1
  convert ht using 1
  simp [C,Conorm.value]

end PolygonalSums.Selling

/- The descent by four in Legendre's three-square theorem and the
conversion to Gauss's theorem on three triangular numbers. -/

namespace PolygonalSums

open Selling

def Excluded (n : ℕ) : Prop := ∃ a b : ℕ, n=4^a*(8*b+7)

private theorem square_residues (x : ℤ) :
    (x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4) ∧ (x^2%8=1 ↔ x%2=1) := by
  have hp : x^2%8 = ((x%8)*(x%8))%8 := by
    simpa only [pow_two] using Int.mul_emod x x 8
  have h0 := Int.emod_nonneg x (by decide : (8:ℤ)≠0)
  have h8 := Int.emod_lt_of_pos x (by decide : (0:ℤ)<8)
  interval_cases hx : x%8 <;> norm_num [hx] at hp <;> omega

private theorem divide_four {x y z : ℤ} {n : ℕ}
    (h : 4*(n:ℤ)=x^2+y^2+z^2) : Squares (n : ℤ) := by
  obtain ⟨hx,hxp⟩ := square_residues x
  obtain ⟨hy,hyp⟩ := square_residues y
  obtain ⟨hz,hzp⟩ := square_residues z
  have px : 2*(x/2)=x := by omega
  have py : 2*(y/2)=y := by omega
  have pz : 2*(z/2)=z := by omega
  refine ⟨x/2,y/2,z/2,?_⟩
  nth_rw 1 [← px, ← py, ← pz] at h
  nlinarith only [h]

private theorem excluded_not_squares (a b : ℕ) : ¬ Squares ((4^a*(8*b+7):ℕ):ℤ) := by
  induction a with
  | zero =>
    rintro ⟨x,y,z,h⟩
    push_cast at h
    norm_num at h
    obtain ⟨hx,_⟩ := square_residues x
    obtain ⟨hy,_⟩ := square_residues y
    obtain ⟨hz,_⟩ := square_residues z
    omega
  | succ a ih =>
    rintro ⟨x,y,z,h⟩
    apply ih
    apply divide_four (x:=x) (y:=y) (z:=z)
    simpa only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using h

/-- The residue classes requiring an arithmetic construction. -/
def ResidueTheorem : Prop := ∀ n : ℕ, (n%4=1 ∨ n%4=2 ∨ n%8=3) → Squares (n:ℤ)

theorem three_squares_iff_of_residues (residues : ResidueTheorem) (n : ℕ) :
    Squares (n:ℤ) ↔ ¬ Excluded n := by
  constructor
  · rintro hs ⟨a,b,rfl⟩
    exact excluded_not_squares a b hs
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz : n=0
      · subst n
        exact ⟨0,0,0,by norm_num⟩
      by_cases h4 : n%4=0
      · let k := n/4
        have he : n=4*k := by dsimp [k]; omega
        have hne : ¬ Excluded k := by
          rintro ⟨a,b,hab⟩
          apply hn
          exact ⟨a+1,b,by rw [he,hab,pow_succ]; ring⟩
        obtain ⟨x,y,z,hs⟩ := ih k (by dsimp [k]; omega) hne
        refine ⟨2*x,2*y,2*z,?_⟩
        rw [he, Nat.cast_mul]
        norm_num
        nlinarith only [hs]
      · apply residues
        have h7 : n%8≠7 := by
          intro hh
          exact hn ⟨0,n/8,by simp; omega⟩
        omega

private theorem odd_square_index {x : ℤ} (hx : x%2=1) :
    ∃ i : ℕ, x^2=(8:ℤ)*((i*(i+1)/2:ℕ):ℤ)+1 := by
  have hmod : x.natAbs%2=1 := by
    cases x with
    | ofNat t =>
      change (t:ℤ)%2=1 at hx
      change t%2=1
      omega
    | negSucc t => simp at hx ⊢; omega
  let i := x.natAbs/2
  have hi : x.natAbs=2*i+1 := by dsimp [i]; omega
  have hd : 2 ∣ i*(i+1) := by
    rcases (show 2∣i ∨ 2∣i+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  have hd' := Nat.div_mul_cancel hd
  have hs : x.natAbs^2 = 8*(i*(i+1)/2)+1 := by
    rw [hi]
    nlinarith only [hd']
  refine ⟨i,?_⟩
  have hc : ((x.natAbs:ℤ)^2)=x^2 := by simp
  rw [← hc]
  exact_mod_cast hs

theorem three_triangular_of_residues (residues : ResidueTheorem) (q : ℕ) :
    ∃ i j k : ℕ, q=i*(i+1)/2+j*(j+1)/2+k*(k+1)/2 := by
  obtain ⟨x,y,z,hs⟩ := residues (8*q+3) (Or.inr (Or.inr (by omega)))
  push_cast at hs
  obtain ⟨hx,hxp⟩ := square_residues x
  obtain ⟨hy,hyp⟩ := square_residues y
  obtain ⟨hz,hzp⟩ := square_residues z
  obtain ⟨i,hi⟩ := odd_square_index (x:=x) (by omega)
  obtain ⟨j,hj⟩ := odd_square_index (x:=y) (by omega)
  obtain ⟨k,hk⟩ := odd_square_index (x:=z) (by omega)
  exact ⟨i,j,k,by omega⟩

end PolygonalSums

/-
# Odd residue certificates for the three-square construction

This file constructs the auxiliary integral certificate used by the
conorm proof in the two odd residue classes not excluded by Legendre's
three-square theorem.
-/

namespace PolygonalSums

open scoped NumberTheorySymbols

/-- The certificate required by the conorm construction. -/
def OddThreeSquareCertificate (n : ℕ) : Prop :=
  ∃ p d x y : ℤ, 0 < p ∧ d * (n : ℤ) = p + 1 ∧ p * y = x ^ 2 + d

private theorem certificate_of_square {n p d : ℕ} (hp : 0 < p)
    (hnd : d * n = p + 1) (hsq : IsSquare (-(d : ZMod p))) :
    OddThreeSquareCertificate n := by
  letI : NeZero p := ⟨hp.ne'⟩
  obtain ⟨r, hr⟩ := hsq
  let x : ℤ := r.val
  have hx : ((x ^ 2 + (d : ℤ) : ℤ) : ZMod p) = 0 := by
    dsimp [x]
    push_cast
    change (r.val : ZMod p) ^ 2 + (d : ZMod p) = 0
    rw [ZMod.natCast_zmod_val]
    rw [pow_two, ← hr]
    ring
  have hdvd : (p : ℤ) ∣ x ^ 2 + d :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + d) p).mp hx
  obtain ⟨y, hy⟩ := hdvd
  refine ⟨p, d, x, y, by exact_mod_cast hp, ?_, ?_⟩
  · exact_mod_cast hnd
  · simpa [mul_comm] using hy.symm

private theorem certificate_of_square_twice {n d ell : ℕ} (hell : ell.Prime)
    (hellodd : Odd ell) (hdodd : Odd d) (hnd : d * n = 2 * ell + 1)
    (hsq : IsSquare (-(d : ZMod ell))) : OddThreeSquareCertificate n := by
  letI : NeZero ell := ⟨hell.ne_zero⟩
  obtain ⟨r, hr⟩ := hsq
  let x : ℕ := if Odd r.val then r.val else r.val + ell
  have hxcast : (x : ZMod ell) = r := by
    by_cases ho : Odd r.val
    · simp [x, ho, ZMod.natCast_zmod_val]
    · simp [x, ho, ZMod.natCast_zmod_val]
  have hxodd : Odd x := by
    by_cases ho : Odd r.val
    · simpa [x, ho]
    · have heven : Even r.val := Nat.not_odd_iff_even.mp ho
      simpa [x, ho] using heven.add_odd hellodd
  have hzero : ((x ^ 2 + d : ℕ) : ZMod ell) = 0 := by
    push_cast
    rw [hxcast, pow_two, ← hr]
    ring
  have helldvd : ell ∣ x ^ 2 + d :=
    (ZMod.natCast_eq_zero_iff (x ^ 2 + d) ell).mp hzero
  have htwodvd : 2 ∣ x ^ 2 + d := by
    exact (hxodd.pow.add_odd hdodd).two_dvd
  have hprod : 2 * ell ∣ x ^ 2 + d :=
    hellodd.coprime_two_left.mul_dvd_of_dvd_of_dvd htwodvd helldvd
  obtain ⟨y, hy⟩ := hprod
  refine ⟨2 * ell, d, x, y, by exact_mod_cast (mul_pos (by norm_num : 0 < 2) hell.pos), ?_, ?_⟩
  · exact_mod_cast hnd
  · exact_mod_cast hy.symm

/-- The Dirichlet progression used when `n = 1 (mod 4)`. -/
private theorem auxiliary_one_mod_four (n : ℕ) (hn : n % 4 = 1) (hn1 : 1 < n) :
    ∃ d p : ℕ, d % 4 = 2 ∧ p.Prime ∧ p = d * n - 1 ∧ p % 4 = 1 := by
  have hnpos : 0 < n := by omega
  have hnod : Odd n := Nat.odd_iff.mpr (by omega)
  have ha4 : (2 * n - 1).Coprime 4 := by
    have ho : Odd (2 * n - 1) := by
      rw [Nat.odd_iff]
      omega
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using ho.coprime_two_right.pow_right 2
  have han : (2 * n - 1).Coprime n := by
    rw [show 2 * n - 1 = (n - 1) + n by omega, Nat.coprime_add_self_left]
    rw [Nat.coprime_self_sub_left (by omega : 1 ≤ n)]
    simp
  have hc : (2 * n - 1).Coprime (4 * n) := ha4.mul_right han
  obtain ⟨p, hpgt, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * n - 1) (q := 4 * n) (a := 2 * n - 1)
      (by positivity) hc
  have hale : 2 * n - 1 ≤ p := hpgt.le
  have hdvd : 4 * n ∣ p - (2 * n - 1) :=
    (Nat.modEq_iff_dvd' hale).mp hpmod.symm
  obtain ⟨j, hj⟩ := hdvd
  have hpform : p = (4 * n) * j + (2 * n - 1) :=
    (Nat.sub_eq_iff_eq_add hale).mp hj
  have hring : (4 * n) * j + 2 * n = (4 * j + 2) * n := by ring
  refine ⟨4 * j + 2, p, by omega, hp, ?_, ?_⟩
  · omega
  · calc
      p % 4 = (2 * n - 1) % 4 :=
        by simpa [Nat.ModEq] using (hpmod.of_dvd (by exact dvd_mul_right 4 n))
      _ = 1 := by omega

private theorem certificate_one_mod_four (n : ℕ) (hn : n % 4 = 1) :
    OddThreeSquareCertificate n := by
  by_cases hn1 : n = 1
  · subst n
    refine ⟨1, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
  have hnlt : 1 < n := by omega
  obtain ⟨d, p, hd4, hp, hpeq, hp4⟩ := auxiliary_one_mod_four n hn hnlt
  have hdpos : 0 < d := by omega
  have hnd : d * n = p + 1 := by omega
  have hnodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hpmodn : p % n = n - 1 := by
    have hm : p + 1 ≡ (n - 1) + 1 [MOD n] := by
      rw [← hnd, show n - 1 + 1 = n by omega]
      simp [Nat.ModEq]
    have hm' := hm.add_right_cancel' 1
    change p % n = (n - 1) % n at hm'
    simpa [Nat.mod_eq_of_lt (by omega : n - 1 < n)] using hm'
  letI : Fact p.Prime := ⟨hp⟩
  have hJ : J(-(n : ℤ) | p) = 1 := by
    calc
      J(-(n : ℤ) | p) = ZMod.χ₄ p * J((n : ℤ) | p) := jacobiSym.neg (n : ℤ) hpodd
      _ = J((n : ℤ) | p) := by rw [ZMod.χ₄_nat_one_mod_four hp4, one_mul]
      _ = J((p : ℕ) | n) := jacobiSym.quadratic_reciprocity_one_mod_four hn hpodd
      _ = J(-1 | n) := jacobiSym.mod_left' (by
        rw [← Int.natCast_emod, hpmodn]
        have hndiv : ¬ (n : ℤ) ∣ 1 := by
          intro h
          have hnat : n ∣ 1 := by exact_mod_cast h
          exact hn1 (Nat.eq_one_of_dvd_one hnat)
        have hone : (1 : ℤ) % n = 1 :=
          Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hnlt)
        rw [Int.neg_emod]
        simp [hndiv, hone]
        omega)
      _ = ZMod.χ₄ n := jacobiSym.at_neg_one hnodd
      _ = 1 := ZMod.χ₄_nat_one_mod_four hn
  have hsquare_n : IsSquare (-(n : ZMod p)) := by
    simpa using ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsquare_n
  have hndz : (n : ZMod p) * (d : ZMod p) = 1 := by
    rw [← Nat.cast_mul, mul_comm n d, hnd]
    push_cast
    simp
  have hsquare_d : IsSquare (-(d : ZMod p)) := by
    refine ⟨r * (d : ZMod p), ?_⟩
    calc
      -(d : ZMod p) = -(d : ZMod p) * ((n : ZMod p) * (d : ZMod p)) := by
        rw [hndz, mul_one]
      _ = (-(n : ZMod p)) * (d : ZMod p) ^ 2 := by ring
      _ = (r * r) * (d : ZMod p) ^ 2 := by rw [hr]
      _ = r * (d : ZMod p) * (r * (d : ZMod p)) := by ring
  exact certificate_of_square (by exact hp.pos) hnd hsquare_d

/-- The Dirichlet progression used when `n = 3 (mod 8)`. -/
private theorem auxiliary_three_mod_eight (n : ℕ) (hn : n % 8 = 3) :
    ∃ d ell : ℕ, d % 8 = 1 ∧ ell.Prime ∧ 2 * ell = d * n - 1 ∧ ell % 4 = 1 := by
  have hnpos : 0 < n := by omega
  have hnodd : Odd n := Nat.odd_iff.mpr (by omega)
  let a := (n - 1) / 2
  have haeq : 2 * a = n - 1 := by
    dsimp [a]
    omega
  have ha4mod : a % 4 = 1 := by
    dsimp [a]
    omega
  have hac4 : a.Coprime 4 := by
    have haodd : Odd a := Nat.odd_iff.mpr (by omega)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using haodd.coprime_two_right.pow_right 2
  have hacn : a.Coprime n := by
    have htwoa : (2 * a).Coprime n := by
      rw [haeq]
      rw [Nat.coprime_self_sub_left (by omega : 1 ≤ n)]
      simp
    exact (Nat.coprime_mul_iff_left.mp htwoa).2
  have hc : a.Coprime (4 * n) := hac4.mul_right hacn
  obtain ⟨ell, _hellgt, hell, hellmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (q := 4 * n) (a := a)
      (by positivity) hc
  have hale : a ≤ ell := by omega
  have hdvd : 4 * n ∣ ell - a := (Nat.modEq_iff_dvd' hale).mp hellmod.symm
  obtain ⟨j, hj⟩ := hdvd
  have hellform : ell = (4 * n) * j + a :=
    (Nat.sub_eq_iff_eq_add hale).mp hj
  have hring : 2 * ((4 * n) * j) = (8 * j) * n := by ring
  have hring' : (8 * j + 1) * n = (8 * j) * n + n := by ring
  refine ⟨8 * j + 1, ell, by omega, hell, ?_, ?_⟩
  · omega
  · calc
      ell % 4 = a % 4 :=
        by simpa [Nat.ModEq] using (hellmod.of_dvd (by exact dvd_mul_right 4 n))
      _ = 1 := ha4mod

private theorem certificate_three_mod_eight (n : ℕ) (hn : n % 8 = 3) :
    OddThreeSquareCertificate n := by
  obtain ⟨d, ell, hd8, hell, htwoeq, hell4⟩ := auxiliary_three_mod_eight n hn
  have hnlt : 1 < n := by omega
  have hnd : d * n = 2 * ell + 1 := by omega
  have hnodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hellodd : Odd ell := Nat.odd_iff.mpr (by omega)
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have htwomodn : (2 * ell) % n = n - 1 := by
    have hm : 2 * ell + 1 ≡ (n - 1) + 1 [MOD n] := by
      rw [← hnd, show n - 1 + 1 = n by omega]
      simp [Nat.ModEq]
    have hm' := hm.add_right_cancel' 1
    change (2 * ell) % n = (n - 1) % n at hm'
    simpa [Nat.mod_eq_of_lt (by omega : n - 1 < n)] using hm'
  letI : Fact ell.Prime := ⟨hell⟩
  have hJell : J((ell : ℕ) | n) = 1 := by
    have hmul : J((2 * ell : ℕ) | n) = J(-1 | n) := jacobiSym.mod_left' (by
      rw [← Int.natCast_emod, htwomodn]
      have hndiv : ¬ (n : ℤ) ∣ 1 := by
        intro h
        have hnat : n ∣ 1 := by exact_mod_cast h
        exact (by omega : n ≠ 1) (Nat.eq_one_of_dvd_one hnat)
      have hone : (1 : ℤ) % n = 1 :=
        Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hnlt)
      rw [Int.neg_emod]
      simp [hndiv, hone]
      omega)
    rw [Nat.cast_mul, jacobiSym.mul_left] at hmul
    change J((2 : ℤ) | n) * J((ell : ℤ) | n) = J(-1 | n) at hmul
    rw [jacobiSym.at_two hnodd,
      ZMod.χ₈_nat_eq_if_mod_eight, hn] at hmul
    have hn4 : n % 4 = 3 := by omega
    rw [jacobiSym.at_neg_one hnodd, ZMod.χ₄_nat_three_mod_four hn4] at hmul
    have hn2 : n % 2 = 1 := Nat.odd_iff.mp hnodd
    simp [hn2] at hmul
    omega
  have hJ : J(-(n : ℤ) | ell) = 1 := by
    calc
      J(-(n : ℤ) | ell) = ZMod.χ₄ ell * J((n : ℤ) | ell) :=
        jacobiSym.neg (n : ℤ) hellodd
      _ = J((n : ℤ) | ell) := by rw [ZMod.χ₄_nat_one_mod_four hell4, one_mul]
      _ = J((ell : ℕ) | n) :=
        jacobiSym.quadratic_reciprocity_one_mod_four' hnodd hell4
      _ = 1 := hJell
  have hsquare_n : IsSquare (-(n : ZMod ell)) := by
    simpa using ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsquare_n
  have hndz : (n : ZMod ell) * (d : ZMod ell) = 1 := by
    rw [← Nat.cast_mul, mul_comm n d, hnd]
    push_cast
    simp
  have hsquare_d : IsSquare (-(d : ZMod ell)) := by
    refine ⟨r * (d : ZMod ell), ?_⟩
    calc
      -(d : ZMod ell) = -(d : ZMod ell) * ((n : ZMod ell) * (d : ZMod ell)) := by
        rw [hndz, mul_one]
      _ = (-(n : ZMod ell)) * (d : ZMod ell) ^ 2 := by ring
      _ = (r * r) * (d : ZMod ell) ^ 2 := by rw [hr]
      _ = r * (d : ZMod ell) * (r * (d : ZMod ell)) := by ring
  exact certificate_of_square_twice hell hellodd hdodd hnd hsquare_d

/-- Odd-residue complement of the conorm certificate construction. -/
theorem odd_three_square_certificate (n : ℕ) (h : n % 4 = 1 ∨ n % 8 = 3) :
    ∃ p d x y : ℤ, 0 < p ∧ d * (n : ℤ) = p + 1 ∧ p * y = x ^ 2 + d := by
  rcases h with h | h
  · exact certificate_one_mod_four n h
  · exact certificate_three_mod_eight n h

end PolygonalSums

/-
# An auxiliary prime for the three-square construction

For `n ≡ 2 (mod 4)`, Dirichlet supplies a prime `p ≡ n-1 (mod 4n)`.
Writing `p = d*n-1` then forces `d ≡ 1 (mod 4)`.  This is the arithmetic
shape used in the unimodular Gram-matrix proof.
-/

namespace PolygonalSums

open scoped NumberTheorySymbols

/-- Dirichlet's theorem in the precise progression needed by the
three-square construction. -/
theorem exists_auxiliary_prime (n : ℕ) (hn : n % 4 = 2) :
    ∃ d p : ℕ, d % 4 = 1 ∧ p.Prime ∧ p > n ∧ p = d * n - 1 := by
  have hn2 : 2 ≤ n := by omega
  have hnodd : Odd (n - 1) := by
    rw [Nat.odd_iff]
    omega
  have hc_two : (n - 1).Coprime 2 := hnodd.coprime_two_right
  have hc_four : (n - 1).Coprime 4 := by
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hc_two.pow_right 2
  have hc_n : (n - 1).Coprime n := by
    rw [Nat.coprime_self_sub_left (show 1 ≤ n by omega)]
    simp
  have hc : (n - 1).Coprime (4 * n) := hc_four.mul_right hc_n
  obtain ⟨p, hpn, hp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (q := 4 * n) (a := n - 1)
      (by positivity) hc
  have hle : n - 1 ≤ p := by omega
  have hdvd : 4 * n ∣ p - (n - 1) :=
    (Nat.modEq_iff_dvd' hle).mp hpmod.symm
  obtain ⟨j, hj⟩ := hdvd
  refine ⟨4 * j + 1, p, ?_, hp, hpn, ?_⟩
  · omega
  · have hmul : 4 * n * j = (4 * j) * n := by ring
    rw [hmul] at hj
    have htmp : p + 1 = n + (4 * j) * n := by omega
    have hprod : p + 1 = (4 * j + 1) * n := by
      rw [htmp]
      ring
    omega

/-- For an auxiliary prime of the required shape, `-d` is a quadratic residue
modulo `p`. -/
theorem neg_d_isSquare {n d p : ℕ} (hn : n % 4 = 2) (hd : d % 4 = 1)
    (hp : p.Prime) (hshape : p = d * n - 1) :
    IsSquare (-(d : ℤ) : ZMod p) := by
  have hdpos : 0 < d := by omega
  have hnpos : 0 < n := by omega
  have hdnpos : 0 < d * n := Nat.mul_pos hdpos hnpos
  have hprod : p + 1 = d * n := by
    rw [hshape, Nat.sub_add_cancel hdnpos]
  have hdmod : d ≡ 1 [MOD 4] := by simpa [Nat.ModEq] using hd
  have hnmod : n ≡ 2 [MOD 4] := by simpa [Nat.ModEq] using hn
  have hpadd : p + 1 ≡ 1 + 1 [MOD 4] := by
    rw [hprod]
    simpa using hdmod.mul hnmod
  have hpmod : p % 4 = 1 := by
    exact Nat.ModEq.add_right_cancel' 1 hpadd
  have hpodd : Odd p := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hpmod)
  have hdodd : Odd d := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hd)
  have hpmodd : p % d = d - 1 := by
    have hz : p + 1 ≡ (d - 1) + 1 [MOD d] := by
      rw [hprod, Nat.sub_add_cancel hdpos]
      exact (dvd_mul_right d n).modEq_zero_nat.trans (dvd_refl d).modEq_zero_nat.symm
    exact Nat.mod_eq_of_modEq (Nat.ModEq.add_right_cancel' 1 hz) (by omega)
  have hjpd : J((p : ℤ) | d) = J(-1 | d) := by
    apply jacobiSym.mod_left'
    have hprodZ : (p : ℤ) + 1 = (d : ℤ) * n := by exact_mod_cast hprod
    have hcong : (p : ℤ) ≡ -1 [ZMOD d] := by
      rw [Int.modEq_iff_dvd]
      use -n
      linear_combination -hprodZ
    exact hcong
  have hjdp : J((d : ℤ) | p) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hd hpodd, hjpd,
      jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four hd]
  letI : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare ((-(d : ℤ) : ℤ) : ZMod p) :=
    ZMod.isSquare_of_jacobiSym_eq_one (a := -(d : ℤ)) (by
      rw [jacobiSym.neg (d : ℤ) hpodd, ZMod.χ₄_nat_one_mod_four hpmod, hjdp, one_mul])
  simpa using hsq

/-- Integral parameters for the positive unimodular Gram matrix used in the
three-square argument.  The relation `p*y = x^2+d` is obtained by choosing a
least nonnegative representative of a square root of `-d` modulo `p`. -/
theorem exists_three_square_parameters (n : ℕ) (hn : n % 4 = 2) :
    ∃ d p x y : ℕ,
      d % 4 = 1 ∧ p.Prime ∧ p > n ∧ p = d * n - 1 ∧
      0 < d ∧ 0 < p ∧ 0 < y ∧ p * y = x * x + d := by
  obtain ⟨d, p, hd, hp, hpn, hshape⟩ := exists_auxiliary_prime n hn
  have hdpos : 0 < d := by omega
  have hppos : 0 < p := hp.pos
  obtain ⟨z, hz⟩ := neg_d_isSquare hn hd hp hshape
  letI : NeZero p := ⟨hp.ne_zero⟩
  let x := z.val
  have hz0 : ((x * x + d : ℕ) : ZMod p) = 0 := by
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [show (x : ZMod p) = z by exact ZMod.natCast_zmod_val z]
    rw [← hz]
    simp
  have hpdiv : p ∣ x * x + d := (ZMod.natCast_eq_zero_iff _ _).mp hz0
  obtain ⟨y, hy⟩ := hpdiv
  have hypos : 0 < y := by
    by_contra h
    have : y = 0 := Nat.eq_zero_of_not_pos h
    subst y
    simp at hy
    omega
  exact ⟨d, p, x, y, hd, hp, hpn, hshape, hdpos, hppos, hypos, hy.symm⟩

/-- The two nontrivial leading principal minors of the Gram matrix
`[[y,x,1],[x,p,0],[1,0,n]]`, together with its determinant.  This is phrased
elementarily over `ℤ` to keep the interface independent of a matrix encoding. -/
theorem gram_principal_minors {n d p x y : ℕ}
    (hd : 0 < d) (hy : 0 < y) (hpn : p + 1 = d * n)
    (hpy : p * y = x * x + d) :
    (0 : ℤ) < y ∧
      (0 : ℤ) < (y : ℤ) * p - x * x ∧
      (y : ℤ) * p * n - x * x * n - p = 1 := by
  have hpnZ : (p : ℤ) + 1 = d * n := by exact_mod_cast hpn
  have hpyZ : (p : ℤ) * y = x * x + d := by exact_mod_cast hpy
  constructor
  · exact_mod_cast hy
  constructor
  · nlinarith
  · linear_combination (n : ℤ) * hpyZ - hpnZ

end PolygonalSums

/- The case of Legendre's theorem needed for Sun's signed identity. -/

namespace PolygonalSums

theorem three_squares_two_mod_four (n : ℕ) (hn : n%4=2) : Selling.Squares (n:ℤ) := by
  obtain ⟨d,p,x,y,_,_,_,he,hd,hp,_,hy⟩ := exists_three_square_parameters n hn
  have hnpos : 0<n := by omega
  have hdn : 0<d*n := Nat.mul_pos hd hnpos
  have hl : d*n=p+1 := by omega
  apply Selling.squares_of_certificate (p:=(p:ℤ)) (d:=(d:ℤ)) (x:=(x:ℤ)) (y:=(y:ℤ))
  · exact_mod_cast hnpos
  · exact_mod_cast hp
  · exact_mod_cast hl
  · exact_mod_cast (by simpa [pow_two] using hy : p*y=x^2+d)

end PolygonalSums

/- The Gauss–Legendre three-square theorem and Gauss's theorem on
three triangular numbers, via Selling reduction and quadratic reciprocity. -/

namespace PolygonalSums

theorem residue_three_squares : ResidueTheorem := by
  intro n h
  by_cases he : n%4=2
  · exact three_squares_two_mod_four n he
  obtain ⟨p,d,x,y,hp,hd,hy⟩ := odd_three_square_certificate n (by omega)
  exact Selling.squares_of_certificate (by exact_mod_cast (show 0<n by omega)) hp hd hy

theorem legendre_three_squares (n : ℕ) :
    (∃ x y z : ℤ, (n:ℤ)=x^2+y^2+z^2) ↔ ¬∃ a b : ℕ, n=4^a*(8*b+7) :=
  three_squares_iff_of_residues residue_three_squares n

theorem gauss_three_triangular (q : ℕ) :
    ∃ i j k : ℕ, q=i*(i+1)/2+j*(j+1)/2+k*(k+1)/2 :=
  three_triangular_of_residues residue_three_squares q


end PolygonalSums

namespace SquarefreeDescent

theorem sorted_three_squares (n : ℕ) (hs : Squarefree n) (h₈ : n%8≠7) :
    ∃ x y z : ℕ, z≤y ∧ y≤x ∧ n=x^2+y^2+z^2 := by
  have rep : ∃ a b c : ℤ, (n:ℤ)=a^2+b^2+c^2 := by
    apply (PolygonalSums.legendre_three_squares n).mpr
    rintro ⟨j,k,hn⟩
    cases j with
    | zero => simp at hn; omega
    | succ j =>
      have hd : 2*2 ∣ n := ⟨4^j*(8*k+7),by rw [hn,pow_succ];ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two) hd
  obtain ⟨a,b,c,eqn⟩ := rep
  let x := a.natAbs
  let y := b.natAbs
  let z := c.natAbs
  have e : n=x^2+y^2+z^2 := by
    exact_mod_cast (by simpa [x,y,z,Int.natAbs_sq] using eqn :
      (n:ℤ)=(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2)
  rcases le_total x y with h|h <;> rcases le_total y z with k|k <;>
    rcases le_total x z with l|l <;> first
    | exact ⟨x,y,z,by omega,by omega,by omega⟩
    | exact ⟨x,z,y,by omega,by omega,by omega⟩
    | exact ⟨y,x,z,by omega,by omega,by omega⟩
    | exact ⟨y,z,x,by omega,by omega,by omega⟩
    | exact ⟨z,x,y,by omega,by omega,by omega⟩
    | exact ⟨z,y,x,by omega,by omega,by omega⟩

end SquarefreeDescent

theorem OMA.solution : OMA.R_oeis_a395008_R1_H2_R1_H1_R1.H1 := by
  intro n _ hs h₈
  exact SquarefreeDescent.sorted_three_squares n hs h₈
