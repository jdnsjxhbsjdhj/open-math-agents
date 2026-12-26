import OMAReductions.R_oeis_a066023_R4

/-!
Second descent for the large inverse-square divisor in R4.H1.
Writes a,b for A,L. The new modulus E divides a second binary
cyclotomic value with arguments H,B. Clearing the residual congruence
by E eliminates n,D,k from both children.
-/
namespace OMA.R_oeis_a066023_R4_H1_R2

private lemma reduce_frac {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    ∃ B u : ℤ, 0 < B ∧ 0 < u ∧ IsCoprime u B ∧ y*B = u*x := by
  lift x to ℕ using hx.le
  lift y to ℕ using hy.le
  let g := Nat.gcd y x
  have h1 : 0 < y := by exact_mod_cast hy
  have h2 : 0 < x := by exact_mod_cast hx
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ h1
  let v := x/g
  let w := y/g
  have hxv : g*v=x := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hyw : g*w=y := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd h2 (Nat.gcd_dvd_right ..)) hg
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd h1 (Nat.gcd_dvd_left ..)) hg
  have hp : Nat.Coprime w v := Nat.coprime_div_gcd_div_gcd hg
  refine ⟨v, w, by exact_mod_cast hv, by exact_mod_cast hw, hp.isCoprime, ?_⟩
  have he : y*v=w*x := by rw [← hyw, ← hxv]; ring
  exact_mod_cast he

private lemma order_parameters {n a b k : ℤ}
    (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b) (hab : IsCoprime a b)
    (han : a < n) (hna : n < a^2) (hk : k*(a*n^2+b)+a=b*n^5)
    (hi : k < n^3) : b < a := by
  have hn0 : 0 < n := by omega
  have hs : 0 < a*n^2+b := by positivity
  have hbnd := mul_lt_mul_of_pos_right hi hs
  have hba : b ≤ a := by
    by_contra! hh
    have hn2 : n+1 ≤ n^2 := by nlinarith only [hn]
    have h35 : n^3 ≤ n^5 := pow_le_pow_right₀ (by omega) (by decide)
    have h1 := mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega)
      (sub_nonneg.mpr h35)
    have h2 := mul_le_mul_of_nonneg_right (show a+1 ≤ n by omega)
      (pow_nonneg hn0.le 3)
    have h3 := mul_le_mul_of_nonneg_right hn2 (pow_nonneg hn0.le 3)
    have h13 : n ≤ n^3 := by
      simpa using (pow_le_pow_right₀ (by omega : 1 ≤ n) (by decide : 1 ≤ 3))
    nlinarith only [hbnd,hk,h1,h2,h3,h13,han]
  rcases hba.eq_or_lt with he|he
  · subst b
    obtain ⟨x,y,hxy⟩ := hab
    have hle : a ≤ 1 := Int.le_of_dvd (by decide : (0:ℤ)<1)
      ⟨x+y,by linear_combination -hxy⟩
    have : a=1 := by omega
    rw [this] at hna
    omega
  · exact he

private lemma carry {n a b : ℤ} (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (han : a<n) (hl : n*a<b^3) (hv : a*n^2+b ∣ n^7+1) :
    ∃ c : ℤ, 0<c ∧ c*(a*n^2+b)=n*b^3-a^3 := by
  obtain ⟨c,hc⟩ := OMA.R_oeis_a066023_R4.complementary_linear hv
  have h1 := mul_lt_mul_of_pos_left hl hn
  have h2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ han ha.le (by decide : 2≠0)) ha
  have hpos : 0 < (a*n^2+b)*c := by nlinarith only [hc,h1,h2]
  refine ⟨c,(mul_pos_iff_of_pos_left (by positivity)).mp hpos,?_⟩
  linear_combination -hc

private lemma transfer {n a b c u B : ℤ}
    (hn : 0<n) (ha : 0<a) (hb : 0<b) (hba : b<a)
    (hu : 0<u) (hB : 0<B) (hab : IsCoprime a b) (huB : IsCoprime u B)
    (hS : c*(a*n^2+b)=n*b^3-a^3)
    (hr : (n+1)*B=u*(a^2-a*b+b^2+c)) :
    let C := a^2-a*b+b^2
    let H := B-u*c
    let E := B*b^3-a*(B-H)*C
    0 < H ∧ n*B < u*a^2 ∧ u ∣ a+b ∧ a ∣ B-u*b^2 ∧ IsCoprime E a ∧
    u*E = a*H^2+b*B^2 ∧
    (a*n^2+b)*E = u*(a^6-a^5*b+a^4*b^2-a^3*b^3+a^2*b^4-a*b^5+b^6) := by
  let C := a^2-a*b+b^2
  let H := B-u*c
  let E := B*b^3-a*(B-H)*C
  have hC : 0<C := by
    unfold C
    nlinarith only [mul_pos ha (sub_pos.mpr hba), sq_nonneg b]
  have hCl : C < a^2 := by unfold C; nlinarith only [mul_pos hb (sub_pos.mpr hba)]
  have hnb : n*B = u*C-H := by unfold C H; linear_combination hr
  have hrel : (a+b)*B=u*(b^3-a*c*(n-1)) := by
    apply mul_left_cancel₀ (show n+1 ≠ 0 by omega)
    linear_combination (a+b)*hr + u*hS
  have hue : u*E=a*H^2+b*B^2 := by
    dsimp only [E,H,C]
    linear_combination -B*hrel + a*u*c*hr
  have hE : 0<E := (mul_pos_iff_of_pos_left hu).mp (by rw [hue]; positivity)
  have hH : 0<H := by
    have hz : b^3 < a*C := by
      unfold C
      nlinarith only [mul_pos (sub_pos.mpr hba) (show 0<a^2+b^2 by positivity)]
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show B ≤ B-H by omega)
      (mul_nonneg ha.le hC.le)
    unfold E at hE
    nlinarith only [hE,hh,mul_lt_mul_of_pos_left hz hB]
  have hnB : n*B < u*a^2 := by
    linarith only [hnb,hH,mul_lt_mul_of_pos_left hCl hu]
  have hus : u ∣ a+b := huB.dvd_of_dvd_mul_right ⟨_,hrel⟩
  have hau : IsCoprime a u := by
    have hp : IsCoprime a (a+b) := by simpa [add_comm] using hab.add_mul_left_right 1
    exact hp.of_isCoprime_of_dvd_right hus
  have had : a ∣ B-u*b^2 := hab.dvd_of_dvd_mul_left
    ⟨-B-u*c*(n-1),by linear_combination hrel⟩
  have haB : IsCoprime a B := by
    obtain ⟨t,ht⟩ := had
    rw [show B=u*b^2+a*t by linarith only [ht]]
    exact (hau.mul_right (hab.pow_right (n:=2))).add_mul_left_right t
  have haE : IsCoprime E a := by
    rw [show E=B*b^3+a*(-(B-H)*C) by unfold E; ring]
    exact ((haB.mul_right (hab.pow_right (n:=3))).add_mul_left_right _).symm
  refine ⟨hH,hnB,hus,had,haE,hue,?_⟩
  apply mul_left_cancel₀ (show n+1≠0 by omega)
  linear_combination (a*n^2+b)*b^3*hr + u*(b^3-a*(n+1)*(a^2-a*b+b^2))*hS

lemma Fdvd {a b u H B E : ℤ}
    (he : E = B*b^3-a*(B-H)*(a^2-a*b+b^2)) (he' : u*E = a*H^2+b*B^2)
    (hc : IsCoprime E a) :
    E ∣ B^6-B^5*H+B^4*H^2-B^3*H^3+B^2*H^4-B*H^5+H^6 := by
  apply (hc.pow_right (n := 3)).dvd_of_dvd_mul_left
  let T := (b*B^2)^2-b*B^2*(a*H^2)+(a*H^2)^2+a^2*(B-H)*B^3
      -a*(B-H)*B*(b*B^2-a*H^2)
  refine ⟨u*T-B^5, ?_⟩
  dsimp only [T]
  linear_combination B^5*he - ((b*B^2)^2-b*B^2*(a*H^2)+(a*H^2)^2
      +a^2*(B-H)*B^3-a*(B-H)*B*(b*B^2-a*H^2))*he'

lemma bound {a b u H B E : ℤ} (ha : 0<a) (hb : 0<b) (hu : 0<u)
    (hH : 0<H) (hHB : H<B) (hba : b<a)
    (he : E = B*b^3-a*(B-H)*(a^2-a*b+b^2)) (he' : u*E = a*H^2+b*B^2)
    (hd : E ∣ B^6-B^5*H+B^4*H^2-B^3*H^3+B^2*H^4-B*H^5+H^6) :
    a < u*B^4 := by
  have hB := hH.trans hHB
  have hx := sub_pos.mpr hHB
  have hy := sub_pos.mpr hba
  have hE : 0<E := by
    have h : 0<u*E := he'.symm ▸ (by positivity : 0<a*H^2+b*B^2)
    exact (mul_pos_iff_of_pos_left hu).mp h
  have hg : a*(B-H) < b*B := by
    apply lt_of_mul_lt_mul_right (a := b^2) _ (sq_nonneg b)
    nlinarith only [he,hE,show 0<a^2*(B-H)*(a-b) by positivity]
  let F := B^6-B^5*H+B^4*H^2-B^3*H^3+B^2*H^4-B*H^5+H^6
  have hp : 0<F := by
    have hh : 0<(B^5+B^3*H^2+B*H^4)*(B-H)+H^6 := by positivity
    dsimp only [F]
    nlinarith only [hh]
  have hle := Int.le_of_dvd hp hd
  let J := B*(B-H)+H^2
  have hJ : 0<J := by dsimp only [J]; positivity
  have hf : F ≤ B^4*J := by
    dsimp only [F,J]
    nlinarith only [show 0≤(B^2*H^3+H^5)*(B-H) by positivity]
  apply lt_of_mul_lt_mul_right (a := J) _ hJ.le
  calc
    a*J < u*E := by
      dsimp only [J]
      nlinarith only [mul_lt_mul_of_pos_right hg hB,he']
    _ ≤ u*(B^4*J) := mul_le_mul_of_nonneg_left (hle.trans hf) hu.le
    _ = u*B^4*J := by ring

lemma nbound {a u B n : ℤ} (ha : 0<a) (hu : 0<u) (hB : 0<B) (hn : 0<n)
    (h : a < u*B^4) (h' : n*B<u*a^2) : n^4 < u^5*a^7 := by
  apply lt_of_mul_lt_mul_right (a := a) _ ha.le
  calc
    n^4*a < n^4*(u*B^4) := mul_lt_mul_of_pos_left h (by positivity)
    _ = u*(n*B)^4 := by ring
    _ < u*(u*a^2)^4 := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ h' (by positivity) (by decide : 4≠0)) hu
    _ = u^5*a^7*a := by ring

private lemma residualShift {s x z y : ℤ} (h : x ≡ z*y [ZMOD s]) :
    let residualForm := fun x y : ℤ => x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6
    s ∣ residualForm z 1 → s ∣ residualForm x y := by
  intro residualForm hz
  have H : residualForm x y ≡ residualForm (z*y) y [ZMOD s] := by
    dsimp only [residualForm]
    have r : y ≡ y [ZMOD s] := Int.ModEq.refl _
    have e1 := (h.pow 6).sub ((h.pow 5).mul r)
    have e2 := e1.add ((h.pow 4).mul (r.pow 2))
    have e3 := e2.sub ((h.pow 3).mul (r.pow 3))
    have e4 := e3.add ((h.pow 2).mul (r.pow 4))
    exact (e4.sub (h.mul (r.pow 5))).add (r.pow 6)
  have he : residualForm (z*y) y = residualForm z 1 * y^6 := by
    dsimp only [residualForm]
    ring
  rw [he] at H
  exact Int.modEq_zero_iff_dvd.mp
    (H.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hz _)))

-- Uses note #1029659 on the R4.H1 step.
-- The linear factor of (n²k)⁷+1 accounts for D, leaving the full sextic modulo S.
lemma residual {n k a b c D : ℤ} (hc : c*(a*n^2+b) = n*b^3-a^3)
    (hn : 0<n) (ha : 0<a) (hb : 0<b) (hab : IsCoprime a b)
    (hd : n^7+1=D*(a*n^2+b)) (hk : k*(a*n^2+b)+a=b*n^5)
    (hr : n^7+1 ∣ k^7+1) :
    let x := 2*a^3-c*b
    let y := a^3
    a*n^2+b ∣ x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6 := by
  have hs : a*n^2+b ≠ 0 := by positivity
  have hD : D ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    exact (by positivity : n^7+1 ≠ 0) hd
  have hnb : IsCoprime (n^2) b :=
    ⟨D*a-n^5,D,by linear_combination -hd⟩
  have hsb : IsCoprime (a*n^2+b) b := by
    simpa only [mul_one] using (hab.mul_left hnb).add_mul_left_left 1
  have hlin : n^2*k+1=b*D := by
    apply mul_right_cancel₀ hs
    linear_combination n^2*hk+b*hd
  let residualForm := fun x y : ℤ => x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6
  have hz : a*n^2+b ∣ residualForm (n^2*k) 1 := by
    apply hsb.dvd_of_dvd_mul_left
    obtain ⟨w,hw⟩ := hr
    refine ⟨n^14*w-(n^7-1), ?_⟩
    apply mul_left_cancel₀ hD
    calc
      D*(b * residualForm (n^2*k) 1) = (n^2*k+1)*residualForm (n^2*k) 1 := by
        rw [hlin]; ring
      _ = (n^2*k)^7+1 := by dsimp only [residualForm]; ring
      _ = (n^7+1)*(n^14*w-(n^7-1)) := by linear_combination n^14*hw
      _ = D*((a*n^2+b)*(n^14*w-(n^7-1))) := by rw [hd]; ring
  have he : a^3*D=n*((a*n^2)^2-a*n^2*b+b^2)-c := by
    apply mul_right_cancel₀ hs
    linear_combination hc-a^3*hd
  have h : 2*a^3-c*b ≡ (n^2*k)*a^3 [ZMOD a*n^2+b] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨n*b*(a*n^2-2*b)+3*c,?_⟩
    linear_combination a^3*hlin+b*he-3*hc
  exact residualShift h hz

/-- Modulo u the second sextic reduces to B⁶. -/
lemma primitive_Eu {B H c u E : ℤ} (hcop : IsCoprime u B)
    (hsub : B-H=u*c) (hF : E ∣ B^6-B^5*H+B^4*H^2-B^3*H^3+B^2*H^4-B*H^5+H^6) :
    IsCoprime E u := by
  have he : B^6-B^5*H+B^4*H^2-B^3*H^3+B^2*H^4-B*H^5+H^6 =
      B^6+u*(-c*(B^4*H+B^2*H^3+H^5)) := by
    linear_combination -(B^4*H+B^2*H^3+H^5)*hsub
  rw [he] at hF
  exact ((hcop.symm.pow_left (m:=6)).add_mul_left_left _).of_isCoprime_of_dvd_left hF

/-- The first sextic reduces to a⁶ modulo the quadratic C.
Both E and uC are combinations of B and H. -/
lemma primitive_BH {a b n u B H E : ℤ} (ha : IsCoprime E a) (hu : IsCoprime E u)
    (he : E = B*b^3-a*(B-H)*(a^2-a*b+b^2))
    (ht : u*(a^2-a*b+b^2)=H+n*B)
    (hs : (a*n^2+b)*E = u*(a^6-a^5*b+a^4*b^2-a^3*b^3+a^2*b^4-a*b^5+b^6)) :
    IsCoprime B H := by
  obtain ⟨r,s,hrs⟩ := hu.mul_right (ha.pow_right (n:=6))
  let p := r+s*(a*n^2+b)
  let q := s*(a^3*b-b^4)
  have h : p*E+q*(u*(a^2-a*b+b^2))=1 := by
    dsimp only [p,q]
    linear_combination hrs+s*hs
  refine ⟨p*(b^3-a*(a^2-a*b+b^2))+q*n, p*a*(a^2-a*b+b^2)+q,?_⟩
  linear_combination h-p*he-q*ht

/-- The divisor u is exactly the positive reduced denominator of
(k+1)/(n+1) when the parameters are positive. -/
lemma exact_denominator {n k a b c u B : ℤ}
    (hn : 0<n) (ha : 0<a) (hb : 0<b)
    (hab : IsCoprime a b) (hcop : IsCoprime u B)
    (hc : c*(a*n^2+b)=n*b^3-a^3) (hk : k*(a*n^2+b)+a=b*n^5)
    (hr : (n+1)*B=u*(a^2-a*b+b^2+c)) (q : ℤ) :
    n+1 ∣ q*(k+1) ↔ u ∣ q := by
  have hs : a*n^2+b ≠ 0 := by positivity
  have hkc : a^2*k=a*b*n^3-b^2*n+c := by
    apply mul_right_cancel₀ hs
    linear_combination a^2*hk-hc
  let T := a*b*(n^2-n+1)-b^2
  have h : (n+1)*(B+u*T)=u*a^2*(k+1) := by
    dsimp only [T]
    linear_combination hr-u*hkc
  constructor
  · rintro ⟨t,ht⟩
    apply hcop.dvd_of_dvd_mul_right
    refine ⟨a^2*t-q*T,?_⟩
    apply mul_left_cancel₀ (show n+1 ≠ 0 by omega)
    linear_combination q*h+u*a^2*ht
  · rintro ⟨t,rfl⟩
    have hcp : IsCoprime (a^2) (a*n^2+b) := (hab.mul_add_left_right (n^2)).pow_left
    obtain ⟨r,s,hrs⟩ := hcp
    refine ⟨r*t*(B+u*T)+s*u*t*(b*(n^4-n^3+n^2-n+1)+a*(n-1)),?_⟩
    linear_combination -r*t*h+s*u*t*hk-u*t*(k+1)*hrs

lemma overlap {n a b c u E : ℤ} (ha : 0<a) (hb : 0<b)
    (hc : c*(a*n^2+b) = n*b^3-a^3)
    (hu : u ∣ a+b) (hp : IsCoprime E a)
    (hf : (a*n^2+b)*E = u*(a^6-a^5*b+a^4*b^2-a^3*b^3+a^2*b^4-a*b^5+b^6))
    (hr : let x := 2*a^3-c*b
          let y := a^3
          a*n^2+b ∣ x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6) :
    ∀ d : ℤ, d ∣ E → d ∣ a*n^2+b → d ∣ 11179 := by
  let s := a*n^2+b
  let Y := b^3-a*c*n
  let Q := Y^2+a*b*c^2
  have hs : s ≠ 0 := by dsimp only [s]; positivity
  have hQ : s*Q = a^7+b^7 := by
    dsimp only [s,Q,Y]
    linear_combination -a*(n*b^3-c*(a*n^2+b)+a^3)*hc
  have hQE : E ∣ Q := by
    obtain ⟨w,hw⟩ := hu
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ hs
    rw [hQ]
    dsimp only [s]
    linear_combination (a^6-a^5*b+a^4*b^2-a^3*b^3+a^2*b^4-a*b^5+b^6)*hw-w*hf
  intro d hde hds
  have hp' := hp.of_isCoprime_of_dvd_left hde
  have hlin : d ∣ a^3+2*c*b := by
    apply (hp'.pow_right (n:=3)).dvd_of_dvd_mul_left
    have ht : a^3*(a^3+2*c*b) = n^2*Q - (a*n^2+b)*b*c^2 := by
      dsimp only [Q,Y]
      linear_combination (n*(b^3-a*c*n)+a^3+c*b)*hc
    rw [ht]
    exact dvd_sub (dvd_mul_of_dvd_right (hde.trans hQE) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hds _) _)
  let x := 2*a^3-c*b
  let y := a^3
  have hxy : d ∣ 5*y - 2*x := by
    rw [show 5*y-2*x = a^3+2*c*b by dsimp only [x,y]; ring]
    exact hlin
  let f := x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6
  have hdf : d ∣ f := hds.trans hr
  apply (hp'.pow_right (n:=18)).dvd_of_dvd_mul_left
  rw [show a^18*11179 = 64*f+(5*y-2*x)*
    ((2*x)^5+3*(2*x)^4*y+19*(2*x)^3*y^2+87*(2*x)^2*y^3+451*(2*x)*y^4+2223*y^5)
    by dsimp only [f,y]; ring]
  exact dvd_add (dvd_mul_of_dvd_right hdf _) (dvd_mul_of_dvd_left hxy _)

lemma overlap' {n a b c u E : ℤ} (ha : 0<a) (hb : 0<b)
    (hc : c*(a*n^2+b) = n*b^3-a^3)
    (hu : u ∣ a+b) (hp : IsCoprime E a) (hpu : IsCoprime E u)
    (hf : (a*n^2+b)*E = u*(a^6-a^5*b+a^4*b^2-a^3*b^3+a^2*b^4-a*b^5+b^6))
    (hr : let x := 2*a^3-c*b
          let y := a^3
          a*n^2+b ∣ x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6) :
    ∀ d : ℤ, d ∣ E → d ∣ a*n^2+b → d ∣ 1597 := by
  intro d hde hds
  have h7 : Prime (7:ℤ) := by norm_num
  have hnd : ¬ (7:ℤ) ∣ d := by
    intro h
    have hE := h.trans hde
    have hS := h.trans hds
    have hpa := hp.of_isCoprime_of_dvd_left hE
    have hqu := hpu.of_isCoprime_of_dvd_left hE
    let F := a^6-a^5*b+a^4*b^2-a^3*b^3+a^2*b^4-a*b^5+b^6
    have hf49 : (7:ℤ)*7 ∣ F := by
      apply (hqu.mul_left hqu).dvd_of_dvd_mul_left
      dsimp only [F]
      rw [←hf]
      exact mul_dvd_mul hS hE
    have hf7 : (7:ℤ) ∣ F := (dvd_mul_right 7 7).trans hf49
    have hs7 : (7:ℤ) ∣ (a+b)^6 := by
      rw [show (a+b)^6 = F+7*(a*b*(a^2+a*b+b^2)^2) by dsimp only [F]; ring]
      exact dvd_add hf7 (dvd_mul_right _ _)
    obtain ⟨t,ht⟩ := h7.dvd_of_dvd_pow hs7
    have hz : (7:ℤ)*7 ∣ F-7*a^6 := by
      refine ⟨-3*a^5*t+35*a^4*t^2-245*a^3*t^3+1029*a^2*t^4
        -2401*a*t^5+2401*t^6,?_⟩
      dsimp only [F]
      rw [show b=7*t-a by linarith only [ht]]
      ring
    have ha7 : (7:ℤ) ∣ a^6 := by
      obtain ⟨w,hw⟩ := dvd_sub hf49 hz
      exact ⟨w,by linarith only [hw]⟩
    exact h7.coprime_iff_not_dvd.mp hpa (h7.dvd_of_dvd_pow ha7)
  apply (h7.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left
  simpa only [show (7:ℤ)*1597=11179 by decide] using overlap ha hb hc hu hp hf hr d hde hds

/-- For integral shifted ratios the second descent improves the exponent on
the large divisor from 9/2 to 31/7. -/
theorem integral_gap {n k a b c D : ℤ} (hn : 0<n) (hk0 : 0<k)
    (ha : 0<a) (hb : 0<b) (hba : b<a) (hc : 0<c) (hab : IsCoprime a b)
    (hS : c*(a*n^2+b)=n*b^3-a^3) (hk : k*(a*n^2+b)+a=b*n^5)
    (hD : n^7+1=D*(a*n^2+b)) (hint : n+1 ∣ k+1) :
    n^4<a^7 ∧ D^7<n^31 := by
  have hs : 0<a*n^2+b := by positivity
  have hkc : a^2*k=a*b*n^3-b^2*n+c := by
    apply mul_right_cancel₀ hs.ne'
    linear_combination a^2*hk-hS
  obtain ⟨t,ht⟩ := hint
  let B := a^2*t-a*b*(n^2-n+1)+b^2
  have hr : (n+1)*B=1*(a^2-a*b+b^2+c) := by
    dsimp [B]
    linear_combination hkc-a^2*ht
  have hB : 0<B := (mul_pos_iff_of_pos_left (by omega : 0<n+1)).mp (by
    rw [hr]
    nlinarith only [hc,sq_nonneg b,mul_pos ha (sub_pos.mpr hba)])
  obtain ⟨hH,hnB,_,_,hcop,hue,_⟩ := transfer hn ha hb hba (by decide : (0:ℤ)<1)
    hB hab (show IsCoprime (1:ℤ) B from ⟨1,0,by ring⟩) hS hr
  have hF := Fdvd rfl hue hcop
  have hbound := bound ha hb (by decide : (0:ℤ)<1) hH (by omega : B-1*c<B) hba rfl hue hF
  have hnb : n^4<a^7 := by
    simpa using nbound ha (by decide : (0:ℤ)<1) hB hn hbound hnB
  have hD0 : 0<D := (mul_pos_iff_of_pos_right hs).mp (by rw [← hD]; positivity)
  have hkD : k+D*a=n^5 := by
    apply mul_right_cancel₀ hs.ne'
    linear_combination hk-a*hD
  have hlt : D*a < n^5 := by linarith only [hk0,hkD]
  refine ⟨hnb,lt_of_mul_lt_mul_right (a:=n^4) ?_ (by positivity)⟩
  calc
    D^7*n^4 < D^7*a^7 := mul_lt_mul_of_pos_left hnb (by positivity)
    _ = (D*a)^7 := by ring
    _ < (n^5)^7 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 7≠0)
    _ = n^31*n^4 := by ring

/-- Two input integers suffice in the denominator-one branch.
Both B and H are uniquely determined by Euclidean remainders. -/
def H1 : Prop :=
  let F := fun x y : ℤ => x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6
  ∀ a b : ℤ, 0<b → b<a → IsCoprime a b →
    let C := a^2-a*b+b^2
    let B := b^2 % a
    let H := C % B
    let E := B*b^3-a*(B-H)*C
    0<H → H<B → a<B^4 → a*B<C-H →
    IsCoprime B H → E=a*H^2+b*B^2 → E ∣ F B H → E ∣ F a b →
    (∀ d : ℤ, d ∣ E → d ∣ F a b / E → d ∣ 1597) →
    ¬ (F a b ∣ E*F (2*a^3-(B-H)*b) (a^3))

/-- In the other branch try divisors u of a+b and at most u possible B
per divisor. E must divide a second cyclotomic value in both branches. -/
def H2 : Prop :=
  let F := fun x y : ℤ => x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6
  ∀ a b u B : ℤ, 0<b → b<a → IsCoprime a b → 1<u → u ∣ a+b →
    IsCoprime u B → 0<B → B<u*a → a ∣ B-u*b^2 →
    let C := a^2-a*b+b^2
    let H := (u*C) % B
    let E := B*b^3-a*(B-H)*C
    0<H → H<B → u ∣ B-H → a<u*B^4 → a*B<u*C-H →
    IsCoprime B H → IsCoprime E u → u*E=a*H^2+b*B^2 → E ∣ F B H → E ∣ F a b →
    (∀ d : ℤ, d ∣ E → d ∣ F a b / E → d ∣ 1597) →
    ¬ (u*F a b ∣ E*F (2*a^3-((B-H)/u)*b) (a^3))

lemma exclude (h1 : H1) (h2 : H2) {a b c n k D : ℤ}
    (ha : 0<a) (hb : 0<b) (hba : b<a) (han : a<n) (hab : IsCoprime a b)
    (hc : 0<c) (hS : c*(a*n^2+b)=n*b^3-a^3) (hd : n^7+1=D*(a*n^2+b))
    (hk : k*(a*n^2+b)+a=b*n^5) (hroot : n^7+1 ∣ k^7+1) : False := by
  have hn : 0<n := ha.trans han
  let F := fun x y : ℤ => x^6-x^5*y+x^4*y^2-x^3*y^3+x^2*y^4-x*y^5+y^6
  let C := a^2-a*b+b^2
  have hC : 0<C+c := by unfold C; nlinarith only [hc,sq_nonneg b,mul_pos ha (sub_pos.mpr hba)]
  obtain ⟨B,u,hB,hu,hcop,hr⟩ := reduce_frac hC (show 0<n+1 by omega)
  let H := B-u*c
  let E := B*b^3-a*(B-H)*C
  have hT : 0<H ∧ n*B<u*a^2 ∧ u ∣ a+b ∧ a ∣ B-u*b^2 ∧ IsCoprime E a ∧
      u*E=a*H^2+b*B^2 ∧ (a*n^2+b)*E=u*F a b :=
    transfer hn ha hb hba hu hB hab hcop hS hr
  obtain ⟨hH,hnB,hus,hres,hcopE,hue,hsE⟩ := hT
  have hsub : B-H=u*c := by unfold H; ring
  have hHB : H<B := by linarith only [hsub,mul_pos hu hc]
  have he : E=B*b^3-a*(B-H)*(a^2-a*b+b^2) := rfl
  have hF : E ∣ F B H := Fdvd he hue hcopE
  have hsize := bound ha hb hu hH hHB hba he hue hF
  have hrange : B < u*a := by
    apply lt_of_mul_lt_mul_left (a:=a) _ ha.le
    nlinarith only [hnB,mul_lt_mul_of_pos_right han hB]
  have ht : u*C = H+n*B := by linear_combination -hr+hsub
  have hEu := primitive_Eu hcop hsub hF
  have hBH := primitive_BH hcopE hEu he ht hsE
  have habF : E ∣ F a b := hEu.dvd_of_dvd_mul_left ⟨a*n^2+b,by rw [← hsE]; ring⟩
  have hs : a*n^2+b ∣ F (2*a^3-c*b) (a^3) := residual hS hn ha hb hab hd hk hroot
  have hover : ∀ d : ℤ, d ∣ E → d ∣ F a b / E → d ∣ 1597 := by
    have hEn : E ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hue
      exact (by positivity : a*H^2+b*B^2 ≠ 0) hue.symm
    have heq : a*n^2+b=u*(F a b / E) := by
      apply mul_right_cancel₀ hEn
      rw [mul_assoc,Int.ediv_mul_cancel habF,hsE]
    intro d de df
    exact overlap' ha hb hS hus hcopE hEu hsE hs d de (by rw [heq]; exact dvd_mul_of_dvd_right df u)
  have hlarge : a*B<u*C-H := by linarith only [ht,mul_lt_mul_of_pos_right han hB]
  have hrem : (u*C)%B=H := by rw [ht]; simp [Int.emod_eq_of_lt hH.le hHB]
  have hdvd : u*F a b ∣ E*F (2*a^3-c*b) (a^3) := by
    obtain ⟨z,hz⟩ := hs
    exact ⟨z,by rw [hz,←hsE]; ring⟩
  by_cases hone : u=1
  · have hrB : b^2%a=B := by
      have hlt : B<a := by simpa [hone] using hrange
      have h : b^2 ≡ B [ZMOD a] := Int.modEq_iff_dvd.mpr (by simpa [hone] using hres)
      exact (show b^2%a=B%a from h).trans (Int.emod_eq_of_lt hB.le hlt)
    have hrH : C%B=H := by simpa [hone] using hrem
    have hdiff : B-H=c := by simpa [hone] using hsub
    have hit := h1 a b hb hba hab
    dsimp only at hit
    rw [hrB,show (a^2-a*b+b^2)%B=H from hrH] at hit
    apply hit hH hHB (by simpa [hone] using hsize) (by simpa [hone] using hlarge)
      hBH (by simpa only [hone,one_mul] using hue) hF habF hover
    change F a b ∣ E*F (2*a^3-(B-H)*b) (a^3)
    rw [hdiff]
    simpa only [hone,one_mul] using hdvd
  · have hit := h2 a b u B hb hba hab (by omega) hus hcop hB hrange hres
    dsimp only at hit
    rw [show (u*(a^2-a*b+b^2))%B=H from hrem] at hit
    apply hit hH hHB ⟨c,hsub⟩ hsize hlarge hBH hEu hue hF habF hover
    change u*F a b ∣ E*F (2*a^3-((B-H)/u)*b) (a^3)
    have hcdiv : (B-H)/u=c := by rw [hsub]; simp [hu.ne']
    rw [hcdiv]
    exact hdvd

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4.H1 := by
  intro h1 h2 n a b D hn ha hb hab han hna hl S hd _ _ k hk _ hi root
  dsimp only [S] at hd hk
  have hn' : (2:ℤ) ≤ n := by exact_mod_cast hn
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have han' : (a:ℤ) < n := by exact_mod_cast han
  have hna' : (n:ℤ) < (a:ℤ)^2 := by exact_mod_cast hna
  have hlt : (n:ℤ)*a < (b:ℤ)^3 := by exact_mod_cast hl
  have hd' : (n:ℤ)^7+1=(D:ℤ)*((a:ℤ)*(n:ℤ)^2+b) := by exact_mod_cast hd
  have hk' : (k:ℤ)*((a:ℤ)*(n:ℤ)^2+b)+a=(b:ℤ)*(n:ℤ)^5 := by exact_mod_cast hk
  have hi' : (k:ℤ)<(n:ℤ)^3 := by exact_mod_cast hi
  have root' : (n:ℤ)^7+1 ∣ (k:ℤ)^7+1 := by exact_mod_cast root
  have hba := order_parameters hn' ha' hb' hab.isCoprime han' hna' hk' hi'
  obtain ⟨c,hc,hS⟩ := carry (by omega : (0:ℤ)<n) ha' hb' han' hlt
    ⟨D,by linear_combination hd'⟩
  exact exclude h1 h2 ha' hb' hba han' hab.isCoprime hc hS hd' hk' root'

end OMA.R_oeis_a066023_R4_H1_R2
