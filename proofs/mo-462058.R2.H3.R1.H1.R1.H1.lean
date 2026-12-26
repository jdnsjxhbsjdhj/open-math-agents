import OMAReductions.R_mo_462058_R2_H3_R1_H1_R1

-- Credit: @MonMothma1ABY
-- Source: https://www.fq.math.ca/Scanned/40-1/luca.pdf
-- Source: https://real.mtak.hu/142351/1/AAPASM_30_from173to177.pdf

/-!
# Three consecutive binomial coefficients in the quarter-plane walk problem

This is the arithmetic step of #366341. The underlying classifications
are due to Florian Luca (Fibonacci Quarterly 40, 2002, 76–78) and
László Szalay (Acta Acad. Paed. Agriensis 30, 2003, 173–177).
In the notation of their theorems the row is m+n-1 and the first
column is m-1. Reflection is already removed by the inequality n ≥ m+3.

Cancel the common factor g of m+1 and n, writing m+1=gA and n=gB.
The two divisibilities give m=BD and n-1=AE. Now g+D=kA, g+E=kB
with DE+k=g² and k coprime to g. The first weighted pattern is
impossible by factoring k. In each remaining pattern k=1, leaving
one Fibonacci and one Pell equation. The exceptional rows are 62
and 14 respectively. Only the first is in the stated range.
-/

namespace GDivide

theorem normalize (m n : ℕ) (hm : 1 ≤ m) (hn : m + 3 ≤ n)
    (u : n ∣ m * (m + 1)) (v : m + 1 ∣ n * (n - 1)) :
    ∃ A B D E g : ℕ, 0 < A ∧ 0 < B ∧ 0 < D ∧ 0 < E ∧ 0 < g ∧ A.Coprime B ∧
      m + 1 = g * A ∧ n = g * B ∧ m = B * D ∧ n - 1 = A * E := by
  obtain ⟨g, A, B, gp, ab, ma, nb⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left n (Nat.succ_pos m))
  have ua : B ∣ m * A := by
    apply (mul_dvd_mul_iff_right gp.ne').mp
    rw [← nb, mul_assoc, ← ma]
    exact u
  have vb : A ∣ B * (n - 1) := by
    apply (mul_dvd_mul_iff_right gp.ne').mp
    rw [← ma, mul_right_comm B, ← nb]
    exact v
  obtain ⟨D, md⟩ := ab.symm.dvd_of_dvd_mul_right ua
  obtain ⟨E, ne⟩ := ab.dvd_of_dvd_mul_left vb
  have ap : 0 < A := Nat.pos_of_mul_pos_right (by rw [← ma]; omega : 0 < A * g)
  have bp : 0 < B := Nat.pos_of_mul_pos_right (by rw [← nb]; omega : 0 < B * g)
  have dp : 0 < D := Nat.pos_of_mul_pos_left (by rw [← md]; omega : 0 < B * D)
  have ep : 0 < E := Nat.pos_of_mul_pos_left (by rw [← ne]; omega : 0 < A * E)
  exact ⟨A, B, D, E, g, ap, bp, dp, ep, gp, ab, ma.trans (mul_comm _ _),
    nb.trans (mul_comm _ _), md, ne⟩

end GDivide

namespace GDet

/-- After cancelling the common scale, both ratios have the same
    positive integral parameter k. Their determinant is exactly k. -/
theorem ratios (A B D E g : ℕ) (a : 0 < A) (_b : 0 < B) (h : 0 < g)
    (ab : A.Coprime B) (u : B*D+1 = g*A) (v : A*E+1 = g*B) :
    ∃ k : ℕ, 0 < k ∧ g+D = k*A ∧ g+E = k*B ∧ D*E+k = g^2 ∧ k.Coprime g := by
  have cross : B*(g+D) = A*(g+E) := by
    nlinarith only [u,v]
  have ad : A ∣ g+D :=
    ab.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := ad
  rw [mul_comm A k] at hk
  have kp : 0 < k := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, zero_mul] at hk
    omega
  have hk' : g+E = k*B := by
    apply Nat.eq_of_mul_eq_mul_left a
    rw [← cross,hk]
    ring
  have det : D*E+k = g^2 := by
    apply Nat.eq_of_mul_eq_mul_left a
    linear_combination D*v + g*u - hk
  have eq : g*(A+B) = k*(A*B)+1 := by
    linear_combination B*hk - u
  have cop : k.Coprime g := by
    apply Nat.coprime_of_dvd'
    intro p _ pk pg
    have dv : p ∣ k*(A*B)+1 := eq ▸ (dvd_mul_of_dvd_left pg (A+B))
    have one : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left pk _)).mp dv
    exact one
  exact ⟨k,kp,hk,hk',det,cop⟩

theorem divides (A B D E g k s : ℕ)
    (ha : g+D=k*A) (hb : g+E=k*B) (cop : k.Coprime g)
    (eq : E^2 = s*g^2+D^2) : k ∣ s := by
  have de : D ≡ E [MOD k] := by
    apply Nat.ModEq.add_left_cancel' g
    rw [ha,hb]
    simp [Nat.ModEq]
  have h := de.pow 2
  rw [eq, add_comm (s*g^2)] at h
  have z : 0 ≡ s*g^2 [MOD k] := Nat.ModEq.add_left_cancel' (D^2) (by simpa using h)
  exact (cop.pow_right 2).dvd_of_dvd_mul_right (Nat.modEq_zero_iff_dvd.mp z.symm)

theorem noDouble (A D E g k : ℕ) (a : 0 < A) (d : 0 < D)
    (kp : 0 < k) (ha : g+D = k*A) (det : D*E+k=g^2)
    (eq : E^2 = g^2+2*D^2) : False := by
  have le : k ≤ g+D := ha.symm ▸ Nat.le_mul_of_pos_right k a
  have gt : 2*D < E := by
    by_contra! near
    nlinarith only [det, eq, kp, Nat.mul_le_mul_right (E+D) near]
  have eg : g < E := by nlinarith
  have big := Nat.mul_le_mul_right (E+D) (show 2*D+1 ≤ E from gt)
  nlinarith only [eg, big, det, eq, le]

theorem notTwo (D E g : ℕ) (h : D*E+2 = g^2) (e : E^2 = 2*g^2+D^2) : False := by
  have test : ∀ d e w : ZMod 4, d*e+2 = w^2 → e^2 = 2*w^2+d^2 → False := by
    decide
  exact test D E g (by simpa using congrArg (Nat.cast : ℕ → ZMod 4) h)
    (by simpa using congrArg (Nat.cast : ℕ → ZMod 4) e)

end GDet

namespace GDet

theorem cancel (m n A B D E g : ℕ) (x y z : ℤ)
    (pa : 0 < A) (pb : 0 < B) (pg : 0 < g)
    (ma : m+1=g*A) (nb : n=g*B) (md : m=B*D) (ne : n-1=A*E)
    (hn : 1 ≤ n)
    (eq : x * ((m:ℤ) * (m+1))^2 + y * ((n:ℤ) * (m+1))^2 +
      z * ((n:ℤ) * (n-1))^2 = 0) :
    x * (D:ℤ)^2 + y * (g:ℤ)^2 + z * (E:ℤ)^2 = 0 := by
  have h₁ : (m:ℤ)+1=g*(A:ℤ) := by exact_mod_cast ma
  have h₂ : (n:ℤ)-1=A*(E:ℤ) := by
    simpa [Nat.cast_sub hn] using congrArg (Nat.cast : ℕ → ℤ) ne
  rw [h₁,h₂,md,nb] at eq
  push_cast at eq
  apply (mul_eq_zero.mp (show ((A:ℤ)*B*g)^2 *
    (x * (D:ℤ)^2 + y * (g:ℤ)^2 + z * (E:ℤ)^2) = 0 by
      linear_combination eq)).resolve_left
  positivity

theorem forms (D E g : ℕ) (x y z : ℤ) (nz : z ≠ 0)
    (signs : (x = -z ∧ y = -z) ∨ (x = -z ∧ y = -2*z) ∨ (x = -2*z ∧ y = -z))
    (eq : x * (D:ℤ)^2 + y * (g:ℤ)^2 + z * (E:ℤ)^2 = 0) :
    (E^2 = g^2+D^2 ∧ x=y ∧ z= -x) ∨ E^2 = 2*g^2+D^2 ∨ E^2=g^2+2*D^2 := by
  rcases signs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine .inl ⟨?_, rfl, by simp⟩
    have h : (E:ℤ)^2 = (g:ℤ)^2 + (D:ℤ)^2 := by
      apply mul_left_cancel₀ nz
      linear_combination eq
    exact_mod_cast h
  · refine .inr (.inl ?_)
    have h : (E:ℤ)^2 = 2*(g:ℤ)^2 + (D:ℤ)^2 := by
      apply mul_left_cancel₀ nz
      linear_combination eq
    exact_mod_cast h
  · refine .inr (.inr ?_)
    have h : (E:ℤ)^2 = (g:ℤ)^2 + 2*(D:ℤ)^2 := by
      apply mul_left_cancel₀ nz
      linear_combination eq
    exact_mod_cast h

end GDet

theorem GDet.finish
    (fib : ∀ D E g : ℕ, 0 < D → 0 < E → 0 < g → D*E+1=g^2 →
      E^2=g^2+D^2 → D=3 ∧ E=5 ∧ g=4)
    (pell : ∀ D E g : ℕ, 0 < D → 0 < E → 0 < g → D*E+1=g^2 →
      E^2=2*g^2+D^2 → D=1 ∧ E=3 ∧ g=2) :
    OMA.R_mo_462058_R2_H3_R1_H1_R1.H1 := by
  intro m n x y z hm hn large u v _ _ _ _ nz signs eq
  obtain ⟨A,B,D,E,g,pa,pb,pd,pe,pg,ab,ma,nb,md,ne⟩ := GDivide.normalize m n hm hn u v
  have basic := GDet.cancel m n A B D E g x y z pa pb pg ma nb md ne (by omega) eq
  obtain ⟨k,kp,ka,kb,det,cop⟩ := GDet.ratios A B D E g pa pb pg ab
    (by rw [← md,ma]) (by rw [← ne,← nb]; omega)
  rcases GDet.forms D E g x y z nz signs basic with ⟨first,xy,zx⟩ | second | third
  · have one := Nat.eq_one_of_dvd_one (GDet.divides A B D E g k 1 ka kb cop (by simpa using first))
    subst k
    obtain ⟨rfl,rfl,rfl⟩ := fib D E g pd pe pg det first
    exact ⟨by omega, by omega, xy, zx⟩
  · have le := Nat.le_of_dvd (by decide : 0 < 2) (GDet.divides A B D E g k 2 ka kb cop second)
    have one : k = 1 := by
      by_contra h
      have two : k=2 := by omega
      subst k
      exact GDet.notTwo D E g det second
    subst k
    obtain ⟨rfl,rfl,rfl⟩ := pell D E g pd pe pg det second
    omega
  · exact (GDet.noDouble A D E g k pa pd kp ka det third).elim

namespace GDet

/-- The two factors of the square g² have gcd one or two.
    Use the determinant to avoid a separate parity analysis. -/
theorem split (D E g : ℕ) (_hg : 0 < g)
    (h₁ : D*E+1=g^2) (h₂ : E^2=g^2+D^2) :
    (∃ a : ℕ, E-D=a^2) ∨ (∃ a : ℕ, E-D=2*a^2) := by
  have lt : D < E := by nlinarith
  have pos := Nat.sub_pos_of_lt lt
  obtain ⟨r,u,v,hr,cp,hu,hv⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (E+D) pos)
  have sub : E-D + D = E := Nat.sub_add_cancel lt.le
  have rd : r ∣ 2*D := by
    apply (Nat.dvd_add_right (show r ∣ E-D by rw [hu]; exact dvd_mul_left _ _)).mp
    rw [show E-D+2*D = E+D by omega, hv]
    exact dvd_mul_left _ _
  have re : r ∣ 2*E := by
    rw [show 2*E = E-D+(E+D) by omega, hu,hv]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  have two : r ∣ 2 := by
    have eq : 2*E*E = 2*D*(E+D)+2 := by nlinarith only [h₁,h₂]
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left rd (E+D))).mp
    rw [← eq]
    exact dvd_mul_of_dvd_left re E
  have prod : r^2*(u*v) = g^2 := by
    calc
      _ = (u*r)*(v*r) := by ring
      _ = (E-D)*(E+D) := by rw [hu,hv]
      _ = g^2 := by nlinarith only [h₂, congrArg (fun t => t * (E+D)) sub]
  have rg : r ∣ g := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨u*v, prod.symm⟩
  obtain ⟨q,rq⟩ := rg
  rw [rq,mul_pow] at prod
  have sq := Nat.eq_of_mul_eq_mul_left (pow_pos hr 2) prod
  have unit : IsUnit (gcd u v) := by
    change IsUnit (Nat.gcd u v)
    rw [cp.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow unit sq
  have le := Nat.le_of_dvd (by decide : 0 < 2) two
  rcases (by omega : r=1 ∨ r=2) with rfl|rfl
  · exact .inl ⟨a,by rw [hu,ha,mul_one]⟩
  · exact .inr ⟨a,by rw [hu,ha,mul_comm]⟩

end GDet

namespace GArea

-- Fermat's square-area descent, using Mathlib's PythagoreanTriple
-- classification. The coprime square extraction follows the approach
-- in Paul van Wamelen's Mathlib.NumberTheory.FLT.Four.

private lemma factor_sq {x y w : ℤ} (hx : 0 < x) (h : IsCoprime x y)
    (sq : x * y = w ^ 2) : ∃ z : ℤ, x = z ^ 2 := by
  obtain ⟨z, hz⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) sq
  exact ⟨z, hz.resolve_right (by nlinarith [sq_nonneg z])⟩

private lemma primitive {x y z : ℤ} (tri : PythagoreanTriple x y z)
    (cop : x.gcd y = 1) (odd : x % 2 = 1) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ m n : ℤ, 0 < n ∧ n < m ∧ z = m^2+n^2 ∧ IsCoprime m n ∧
      IsCoprime (m^2-n^2) (2*m*n) ∧ x*y = 2*((m^2-n^2)*(m*n)) := by
  obtain ⟨m,n,ex,ey,ez,cm,_,mp⟩ := tri.coprime_classification' cop odd hz
  have np : 0 < n := pos_of_mul_pos_right (ey ▸ hy : 0 < 2*m*n) (by positivity)
  have nm : n < m := by nlinarith
  refine ⟨m,n,np,nm,ez,Int.isCoprime_iff_gcd_eq_one.mpr cm,?_,?_⟩
  · rw [← ex, ← ey]
    exact Int.isCoprime_iff_gcd_eq_one.mpr cop
  · rw [ex, ey]
    ring

-- Divide the two legs by their gcd, putting the odd leg first.
private lemma params {x y z : ℤ} (tri : PythagoreanTriple x y z)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ∃ m n g : ℤ, 0 < n ∧ n < m ∧ 0 < g ∧ m^2+n^2 ≤ z ∧ IsCoprime m n ∧
      IsCoprime (m^2-n^2) (2*m*n) ∧ x*y = 2*g^2*((m^2-n^2)*(m*n)) := by
  let g : ℤ := (x.gcd y : ℤ)
  have gp : 0 < x.gcd y := Int.gcd_pos_of_ne_zero_left y hx.ne'
  have pos : 0 < g := by unfold g; exact_mod_cast gp
  have ex : g * (x / g) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)
  have ey : g * (y / g) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)
  have ez : g * (z / g) = z := Int.mul_ediv_cancel' tri.gcd_dvd
  have xp : 0 < x / g := pos_of_mul_pos_right (ex.symm ▸ hx) pos.le
  have yp : 0 < y / g := pos_of_mul_pos_right (ey.symm ▸ hy) pos.le
  have zp : 0 < z / g := pos_of_mul_pos_right (ez.symm ▸ hz) pos.le
  have cop : (x / g).gcd (y / g) = 1 := Int.gcd_div_gcd_div_gcd gp
  have T : PythagoreanTriple (x / g) (y / g) (z / g) := tri.normalize
  have P : ∃ m n : ℤ, 0 < n ∧ n < m ∧ z / g = m^2+n^2 ∧ IsCoprime m n ∧
      IsCoprime (m^2-n^2) (2*m*n) ∧ (x/g)*(y/g) = 2*((m^2-n^2)*(m*n)) := by
    rcases T.even_odd_of_coprime cop with ⟨_, odd⟩ | ⟨odd, _⟩
    · rw [Int.gcd_comm] at cop
      rw [mul_comm (x/g) (y/g)]
      exact primitive T.symm cop odd yp xp zp
    · exact primitive T cop odd xp yp zp
  obtain ⟨m,n,np,nm,eq,co,legs,area⟩ := P
  refine ⟨m,n,g,np,nm,pos,?_,co,legs,?_⟩
  · rw [← eq]
    nlinarith
  · calc
      x*y = g^2*((x/g)*(y/g)) := by
        rw [show g^2*((x/g)*(y/g)) = (g*(x/g))*(g*(y/g)) by ring, ex, ey]
      _ = _ := by rw [area]; ring

-- The coprime factors m,n,m+n,m-n each have to be squares.
private lemma lower {u v a b : ℤ} (hv : 0 < v) (ha : 0 < a) (hu : 0 < u) (hb : 0 < b)
    (hm : u^2 = a^2+v^2) (hp : b^2 = u^2+v^2) :
    ∃ r s t d : ℤ, 0 < r ∧ r < u ∧ 0 < s ∧ 0 < t ∧ 0 < d ∧
      r^2 = t^2+s^2 ∧ d^2 = r^2+s^2 := by
  have tri : PythagoreanTriple (b+a) (b-a) (2*u) := by
    unfold PythagoreanTriple
    linear_combination 2*hp - 2*hm
  have area : (b+a)*(b-a) = 2*v^2 := by linear_combination hp + hm
  obtain ⟨m,n,g,np,nm,gp,le,co,legs,eq⟩ :=
    params tri (by omega) (by nlinarith) (by omega)
  have vp : v^2 = g^2*((m^2-n^2)*(m*n)) := by linarith
  have gd : g ∣ v := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, vp⟩
  obtain ⟨w, wg⟩ := gd
  have total : (m^2-n^2)*(m*n) = w^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 gp.ne')
    rw [← vp, wg, mul_pow]
  have cop : IsCoprime (m^2-n^2) (m*n) := by
    rw [mul_assoc] at legs
    exact legs.of_mul_right_right
  have addsub : IsCoprime (m+n) (m-n) := by
    rw [sq_sub_sq, mul_right_comm 2] at legs
    have h : IsCoprime (m+n) (2*n) := legs.of_mul_left_left.of_mul_right_left
    rw [show m-n = -(2*n) + 1*(m+n) by ring]
    exact h.neg_right.add_mul_right_right 1
  obtain ⟨c,hc⟩ := factor_sq (by nlinarith) cop total
  obtain ⟨e,he⟩ := factor_sq (mul_pos (by omega) np) cop.symm ((mul_comm _ _).trans total)
  obtain ⟨r,hr⟩ := factor_sq (by omega) co he
  obtain ⟨s,hs⟩ := factor_sq np co.symm ((mul_comm _ _).trans he)
  rw [sq_sub_sq] at hc
  obtain ⟨d,hd⟩ := factor_sq (by omega) addsub hc
  obtain ⟨t,ht⟩ := factor_sq (by omega) addsub.symm
    ((mul_comm _ _).trans hc)
  have mlt : m < u := by nlinarith [show 2 ≤ m by omega]
  refine ⟨|r|, |s|, |t|, |d|, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact abs_pos.mpr (by intro h; rw [h] at hr; norm_num at hr; omega)
  · rw [← Int.natCast_natAbs]
    exact (Int.natAbs_le_self_sq r).trans_lt (hr ▸ mlt)
  · exact abs_pos.mpr (by intro h; rw [h] at hs; norm_num at hs; omega)
  · exact abs_pos.mpr (by intro h; rw [h] at ht; norm_num at ht; omega)
  · exact abs_pos.mpr (by intro h; rw [h] at hd; norm_num at hd; omega)
  · rw [sq_abs, sq_abs, sq_abs, ← hr, ← ht, ← hs]
    ring
  · rw [sq_abs, sq_abs, sq_abs, ← hd, ← hr, ← hs]

lemma no_square {u v a b : ℕ} (hv : 0 < v) (ha : 0 < a)
    (hm : u^2 = a^2+v^2) (hp : b^2 = u^2+v^2) : False := by
  have descend (N : ℕ) (x y t d : ℤ) (nx : (N:ℤ) = x) (hy : 0 < y) (ht : 0 < t)
      (hd : 0 < d) (minus : x^2 = t^2+y^2) (plus : d^2 = x^2+y^2) : False := by
    induction N using Nat.strong_induction_on generalizing x y t d with
    | h N ih =>
      have hx : 0 < x := by nlinarith [show 0 ≤ (N:ℤ) by positivity]
      obtain ⟨r,s,c,e,pr,lt,ps,pc,pe,h1,h2⟩ := lower hy ht hx hd minus plus
      exact ih r.toNat (by omega) r s c e (by omega) ps pc pe h1 h2
  have hb : 0 < b := by nlinarith
  exact descend u u v a b rfl (by exact_mod_cast hv) (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by exact_mod_cast hm) (by exact_mod_cast hp)

end GArea

namespace GPell

/- László Szalay, A note on binomial coefficients and equations of Pythagorean
   type (2003), Theorem 1, eqs. (9)–(11). We only need the twice-square case,
   reduced below to Fermat's right-triangle theorem. -/

lemma factor {a b c k : ℕ} (h : a.Coprime b) (e : a*b=c^k) : ∃ d : ℕ, a=d^k := by
  refine exists_eq_pow_of_mul_eq_pow ?_ e
  change IsUnit (Nat.gcd a b)
  rw [h.gcd_eq_one]
  exact isUnit_one

lemma halves {a : ℕ} (h : a^2 % 2 = 0) : ∃ t, a = 2*t := by
  obtain ⟨t,ht⟩ := (Nat.even_pow.mp (Nat.even_iff.mpr h)).1
  exact ⟨t, by omega⟩

lemma plus {A B : ℕ} (hb : 0 < B) (eq : A^4 = 2*B^4+1) : False := by
  have ha : Odd A := by
    have h4 : Odd (A^2*A^2) := Nat.odd_iff.mpr (by rw [← pow_add]; norm_num; omega)
    have h2 := (Nat.odd_mul.mp h4).1
    rw [sq] at h2
    exact (Nat.odd_mul.mp h2).1
  obtain ⟨r,hr⟩ := ha
  let s := r^2+r
  have e : A^2 = 4*s+1 := by rw [hr]; unfold s; ring
  have prod : 4*s*(2*s+1) = B^4 := by
    have q := congrArg (fun t : ℕ => t^2) e
    nlinarith only [eq,q]
  have hc : Nat.Coprime (4*s) (2*s+1) := by
    rw [show 4*s = 2*(2*s) by ring]
    exact (Nat.coprime_two_left.mpr ⟨s,rfl⟩).mul_left (by simp)
  obtain ⟨y,hy⟩ := factor hc prod
  have gap : A^2 = (y^2)^2+1 := by rw [e,hy,←pow_mul]
  have lt : y^2 < A := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have yp : 0 < y := by
    by_contra! bad
    rw [show y=0 by omega] at hy
    have : 0 < B^4 := by positivity
    rw [hy] at prod
    norm_num at prod
    omega
  nlinarith only [gap,yp, Nat.pow_le_pow_left (show y^2+1 ≤ A by omega) 2]

lemma consecutive {x v : ℕ} (hx : 0 < x) (prod : x*(x+1)=2*v^4) :
    x=1 := by
  rcases Nat.even_or_odd x with ⟨t,ht⟩ | ⟨t,ht⟩
  · have hp : t*(x+1)=v^4 := by nlinarith only [prod,congrArg (fun n => n*(x+1)) ht]
    have co : t.Coprime (x+1) :=
      Nat.Coprime.of_dvd_left (show t ∣ x from ⟨2,by omega⟩) (by simp)
    obtain ⟨A,hA⟩ := factor co.symm ((mul_comm _ _).trans hp)
    obtain ⟨B,hB⟩ := factor co hp
    have bp : 0 < B := by
      by_contra! bad
      rw [show B=0 by omega] at hB
      omega
    exact (plus bp (A:=A) (by omega)).elim
  · have hp : x*(t+1)=v^4 := by nlinarith only [prod,congrArg (fun n => x*n) ht]
    have co : x.Coprime (t+1) :=
      Nat.Coprime.of_dvd_right (show t+1 ∣ x+1 from ⟨2,by omega⟩) (by simp)
    obtain ⟨A,hA⟩ := factor co hp
    obtain ⟨B,hB⟩ := factor co.symm ((mul_comm _ _).trans hp)
    have odd : Odd (A^2) := by
      have h4 : Odd (A^2*A^2) := Nat.odd_iff.mpr (by rw [← pow_add]; norm_num; omega)
      exact (Nat.odd_mul.mp h4).1
    obtain ⟨s,hs⟩ := odd
    have e : x = (2*s+1)^2 := by rw [← hs, ← pow_mul, hA]
    by_contra bad
    apply GArea.no_square (u:=s+1) (v:=s) (a:=A) (b:=B^2)
    · by_contra! bad'
      rw [show s=0 by omega] at e
      omega
    · by_contra! bad'
      rw [show A=0 by omega] at hA
      omega
    · nlinarith only [hs]
    · nlinarith only [e, ht, hB]

theorem classify (D E g : ℕ) (hd : 0 < D) (he : 0 < E) (hg : 0 < g)
    (h1 : D*E+1=g^2) (h2 : E^2=2*g^2+D^2) :
    D=1 ∧ E=3 ∧ g=2 := by
  have de : D ≤ E := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le de
  have ej : j^2 = 2*(D^2+1) := by rw [hj] at h1 h2; nlinarith only [h1,h2]
  obtain ⟨w,hw⟩ := halves (a:=j) (by omega)
  let z := D+w
  have dw : D^2+1 = 2*w^2 := by rw [hw] at ej; nlinarith only [ej]
  have ez : E^2 = 2*z^2+1 := by rw [hj,hw]; unfold z; nlinarith only [dw]
  have gz : g^2 = 2*z*w := by rw [hj,hw] at h1; unfold z; nlinarith only [dw,h1]
  obtain ⟨x,hx⟩ := (show Odd E by
    have h : Odd (E*E) := Nat.odd_iff.mpr (by rw [← sq]; omega)
    exact (Nat.odd_mul.mp h).1)
  have zz : z^2 = 2*x*(x+1) := by rw [hx] at ez; nlinarith only [ez]
  obtain ⟨y,hy⟩ := halves (a:=z) (by rw [zz]; ring_nf; omega)
  obtain ⟨k,hk⟩ := halves (a:=g) (by rw [gz]; ring_nf; omega)
  have gp : y*w=k^2 := by rw [hk,hy] at gz; nlinarith only [gz]
  have co : y.Coprime w := by
    apply Nat.coprime_of_dvd'
    intro m _ my mw
    have mz : m ∣ z := by rw [hy]; exact dvd_mul_of_dvd_right my 2
    have md : m ∣ D := (Nat.dvd_add_iff_left mw).mpr mz
    apply (Nat.dvd_add_iff_right (dvd_pow md (by decide : 2 ≠ 0))).mpr
    rw [dw]
    exact dvd_mul_of_dvd_right (dvd_pow mw (by decide : 2 ≠ 0)) 2
  obtain ⟨v,hv⟩ := factor co gp
  have xx : x*(x+1)=2*v^4 := by rw [hy,hv] at zz; nlinarith only [zz]
  have xp : 0 < x := by
    by_contra! bad
    rw [show x=0 by omega] at hx
    rw [hx] at h2
    nlinarith only [h2,hg,hd]
  have eq := consecutive xp xx
  have e3 : E=3 := by omega
  rw [e3] at h1 h2
  have d1 : D=1 := by nlinarith only [h1,h2,hd]
  exact ⟨d1,e3,by nlinarith only [h1,d1,hg]⟩

end GPell

/- See F. Luca, "Consecutive Binomial Coefficients in Pythagorean Triples
and Squares in the Fibonacci Sequence", Fibonacci Quarterly 40 (2002),
76–78. We use the Lucas-number modular method of J. H. E. Cohn,
"On Square Fibonacci Numbers", J. London Math. Soc. 39 (1964), 537–540.
The only terms needed are the odd-index Fibonacci numbers, for which
the same sign change handles squares and twice-squares at once. -/

namespace GFib

private lemma prime_three (n : ℕ) (hm : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p % 4 = 3
    · exact ⟨p,hp,hpn,h⟩
    obtain ⟨a,ha⟩ := hpn
    have am : a % 4 = 3 := by
      rw [ha,Nat.mul_mod] at hm
      have : p%4=0 ∨ p%4=1 ∨ p%4=2 := by omega
      rcases this with h|h|h <;> rw [h] at hm <;> omega
    have an : a < n := by
      rw [ha]
      exact lt_mul_of_one_lt_left (by omega) hp.one_lt
    obtain ⟨q,hq,qa,qm⟩ := ih a an am
    exact ⟨q,hq,ha.symm ▸ dvd_mul_of_dvd_right qa p,qm⟩

/-- The Lucas traces at successive doublings are all 3 modulo 4. -/
private lemma doubling (s : ℕ → ℤ)
    (rec : ∀ n, s (n+2) + s n = 3*s (n+1)) (k : ℕ) :
    ∃ t : ℕ, t % 4 = 3 ∧
      ∀ n, s (n+2*2^k) + s n = (t:ℤ)*s (n+2^k) := by
  induction k with
  | zero => exact ⟨3,rfl,by simpa using rec⟩
  | succ k ih =>
    obtain ⟨t,tm,r⟩ := ih
    have tp : 3 ≤ t := by omega
    have ts : 2 ≤ t*t := by nlinarith
    refine ⟨t*t-2,?_,?_⟩
    · have tt : t*t % 4 = 1 := by rw [Nat.mul_mod,tm]
      omega
    intro n
    rw [Nat.cast_sub ts,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    have h := r (n+2^k)
    have i := r (n+2*2^k)
    rw [show n+2^k+2*2^k=n+3*2^k by ring,
        show n+2^k+2^k=n+2*2^k by ring] at h
    rw [show n+2*2^k+2*2^k=n+2*(2^k*2) by ring,
        show n+2*2^k+2^k=n+3*2^k by ring] at i
    rw [show n+2^k*2=n+2*2^k by ring]
    linear_combination i + r n + (t:ℤ)*h

/-- For a nonzero even shift, at least one prime 3 modulo 4
negates all terms of the sequence. -/
private lemma flip (s : ℕ → ℤ)
    (rec : ∀ n, s (n+2) + s n = 3*s (n+1)) (i j : ℕ) (ij : j < i)
    (par : i%2=j%2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (s i : ZMod p) = -(s j : ZMod p) := by
  obtain ⟨k,w,odd,hw⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show (i-j)/2 ≠ 0 by omega) 2 (by decide)
  obtain ⟨t,tm,rel⟩ := doubling s rec k
  obtain ⟨p,hp,dvd,mod⟩ := prime_three t tm
  refine ⟨p,hp,mod,?_⟩
  let h := 2*2^k
  have a (n : ℕ) : (s (n+h) : ZMod p) = -(s n : ZMod p) := by
    have q := congrArg (Int.cast : ℤ → ZMod p) (rel n)
    push_cast at q
    rw [(ZMod.natCast_eq_zero_iff t p).mpr dvd,zero_mul] at q
    exact eq_neg_of_add_eq_zero_left q
  have b (m : ℕ) : (s (j+h*(2*m+1)) : ZMod p) = -(s j : ZMod p) := by
    induction m with
    | zero => simpa using a j
    | succ m ih =>
      rw [show j+h*(2*(m+1)+1) = j+h*(2*m+1)+h+h by ring,a,a,neg_neg,ih]
  obtain ⟨m,hm⟩ : Odd w := Nat.odd_iff.mpr (by omega)
  have id : i=j+h*(2*m+1) := by
    rw [←hm]
    unfold h
    rw [mul_assoc,←hw]
    omega
  rw [id]
  exact b m

private lemma exclude_ratio (s : ℕ → ℤ)
    (rec : ∀ n, s (n+2) + s n = 3*s (n+1)) (i j a : ℕ)
    (ij : j < i) (par : i%2=j%2) (sj : s j=1 ∨ s j=2)
    (sq : s i=s j*(a:ℤ)^2) : False := by
  obtain ⟨p,hp,pm,rel⟩ := flip s rec i j ij par
  let _ : Fact p.Prime := ⟨hp⟩
  have ne : (s j : ZMod p) ≠ 0 := by
    rcases sj with h|h
    · rw [h,Int.cast_one]; exact one_ne_zero
    · rw [h,Int.cast_ofNat]
      have nd : ¬ p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0<2) d; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  rw [sq] at rel
  push_cast at rel
  have bad : (a : ZMod p)^2 = -1 := mul_left_cancel₀ ne (by simpa using rel)
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one bad pm

/-- Descend by the inverse of the two-step Fibonacci matrix. The
adjoining terms s 0 = 2, s 1 = 1 avoid negative indices. -/
private lemma descent (s : ℕ → ℤ) (s1 : s 1 = 1) (s2 : s 2 = 1)
    (rec : ∀ n, s (n+2) + s n = 3*s (n+1)) (D E : ℕ)
    (e : E^2 = D*E+D^2+1) :
    ∃ i, 1 ≤ i ∧ s i = (E:ℤ)-D ∧ s (i+1) = E := by
  induction D using Nat.strong_induction_on generalizing E with
  | h D ih =>
    by_cases z : D=0
    · rw [z] at e ⊢
      have h : E=1 := by nlinarith
      exact ⟨1,le_rfl,by simp [s1,h],by simpa [h] using s2⟩
    have lt : D < E := by nlinarith
    have le : E ≤ 2*D := by
      by_contra! high
      have h : (2*D+1)*E ≤ E*E := Nat.mul_le_mul_right E high
      have l : D*D ≤ D*E := Nat.mul_le_mul_left D lt.le
      nlinarith [show 1 < E by omega]
    have back : (E-D)^2 = (2*D-E)*(E-D)+(2*D-E)^2+1 := by
      zify [le,lt.le] at e ⊢
      linear_combination e
    obtain ⟨i,hi,a,b⟩ := ih (2*D-E) (by omega) (E-D) back
    have c := rec i
    exact ⟨i+1,by omega,by omega,show s (i+2) = E by omega⟩

theorem finish (D E g : ℕ) (hd : 0 < D) (he : 0 < E) (hg : 0 < g)
    (h1 : D*E+1=g^2) (h2 : E^2=g^2+D^2)
    (sq : (∃ a : ℕ, E-D=a^2) ∨ (∃ a : ℕ, E-D=2*a^2)) :
    D=3 ∧ E=5 ∧ g=4 := by
  let P := Nat.rec (motive:=fun _ => ℤ × ℤ) (2,1)
    (fun _ p => (p.2, 3*p.2-p.1))
  let s (n : ℕ) := (P n).1
  have recur (n : ℕ) : s (n+2) + s n = 3*s (n+1) := by
    change 3*(P n).2 - (P n).1 + (P n).1 = 3*(P n).2
    ring
  have s0 : s 0=2 := by rfl
  have s1 : s 1=1 := by rfl
  have s2 : s 2=1 := by rfl
  have s3 : s 3=2 := by rfl
  have s4 : s 4=5 := by rfl
  have e : E^2 = D*E+D^2+1 := by omega
  have lt : D < E := by nlinarith
  obtain ⟨i,hi,a,b⟩ := descent s s1 s2 recur D E e
  have small : i ≤ 3 := by
    by_contra! big
    rcases sq with ⟨t,sq⟩|⟨t,sq⟩
    · zify [lt.le] at sq
      by_cases even : i%2=0
      · apply exclude_ratio s recur i 2 t (by omega) (by omega) (Or.inl s2)
        rw [s2,one_mul,a,sq]
      · apply exclude_ratio s recur i 1 t (by omega) (by omega) (Or.inl s1)
        rw [s1,one_mul,a,sq]
    · zify [lt.le] at sq
      by_cases even : i%2=0
      · apply exclude_ratio s recur i 0 t (by omega) (by omega) (Or.inr s0)
        rw [s0,a,sq]
      · apply exclude_ratio s recur i 3 t (by omega) (by omega) (Or.inr s3)
        rw [s3,a,sq]
  interval_cases i
  · change s 2 = E at b
    omega
  · change s 3 = E at b
    have de : D=1 ∧ E=2 := by omega
    rw [de.1,de.2] at h1
    rcases le_or_gt g 1 with h|h
    · nlinarith
    · nlinarith [show 2 ≤ g by omega]
  · change s 4 = E at b
    have de : D=3 ∧ E=5 := by omega
    rw [de.1,de.2] at h1
    refine ⟨de.1,de.2,?_⟩
    have gp : 0 < (g:ℤ) := by exact_mod_cast hg
    zify at h1 ⊢
    nlinarith

end GFib

theorem OMA.solution : OMA.R_mo_462058_R2_H3_R1_H1_R1.H1 :=
  GDet.finish (fun D E g hd he hg h₁ h₂ =>
    GFib.finish D E g hd he hg h₁ h₂ (GDet.split D E g hg h₁ h₂)) GPell.classify
