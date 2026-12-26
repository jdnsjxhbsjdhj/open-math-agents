import OMAStatements.S_mo_347464

/-!
# A bound on the common divisor in MO 347464

Credit: @NIGHTPURI. Statement by @jarrettbranch after Fan Zheng.
See also #113478 for a reduction by absolute size and the R2 divisor
test in #180486. The two tests below are on normalized indices.

Write the four indices in the order gA < gC ≤ gD < gB, with the
extremes on the same side. Let G = g², X = A² and let r, s, t be
the differences of the three other normalized squares from X.
Put P = rs and H = (GX−1)²−G²P.

* For any even common divisor g, `extract` gives t−r−s = Gm and
  m+2P = Gℓ for positive integers m, ℓ. In fact 8 ∣ P and 8 ∣ ℓ.
  The unconditional theorem `common_bound` gives g³ < (gA)² and
  `strong_common_bound` improves this to 2g³ < (gA)(gA+g).
* Take g to be the full common power of two. `small_indices` excludes
  A ≤ 16 by a bounded kernel calculation even with no a priori bound
  on the other original indices.
* H1 and H2 are the two outstanding nonsquare tests for A ≥ 17.
  For fixed A both are finite, since P < A⁴ bounds C,D and G < A⁴.
  On the diagonal the normalized indices are odd. The quotient in `diagonal_gain`
  is at least 192 by a square residue test. In the strict case
  H must divide P(s−r)², which no longer contains the scale g.
* `recover` and `necessary` check the other direction. Any square that
  passes one of the two tests gives an actual nontrivial even solution.
-/

namespace OMA.R_mo_347464_R3

/-- A scale g gives G = g². Divide the indices by g and write X for the
    least resulting square and r, s, t for the three differences from X. -/
lemma denominators (G X r s t : ℤ) (hG : 4 ≤ G) (hX : 1 ≤ X)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (he : ((G*X-1)+(G*(X+t)-1)) * (G*(X+r)-1) * (G*(X+s)-1) =
      ((G*(X+r)-1)+(G*(X+s)-1)) * (G*X-1) * (G*(X+t)-1)) :
    let H := (G*X-1)^2-G^2*r*s
    0 < H ∧ r*s < X^2 ∧ G*(X^2-r*s) ≥ 2*X ∧
      0 < t-r-s ∧ (t-r-s)*H = G*(r*s)*(G*(2*X+r+s)-2) := by
  intro H
  have hGp : 0 < G := by omega
  have hx : 0 < G*X-1 := by nlinarith
  have hp := mul_pos hr hs
  have hp' : 0 < G*(2*X+r+s)-2 := by
    nlinarith [mul_pos hGp (show 0 < r+s by omega)]
  have eq : (t-r-s)*H = G*(r*s)*(G*(2*X+r+s)-2) := by
    apply mul_left_cancel₀ hGp.ne'
    dsimp [H]
    linear_combination -he
  have hy : 0 < H := by
    have e' : t*H = (r+s)*(G*X-1)^2 + 2*G*(r*s)*(G*X-1) := by
      dsimp [H] at eq ⊢
      linear_combination eq
    have h₁ : 0 < t*H := e'.symm ▸ add_pos
      (mul_pos (add_pos hr hs) (sq_pos_of_pos hx))
      (mul_pos (mul_pos (by omega) hp) hx)
    exact pos_of_mul_pos_right h₁ ht.le
  have ht' := pos_of_mul_pos_left (show 0 < (t-r-s)*H by
    rw [eq]; exact mul_pos (mul_pos hGp hp) hp') hy.le
  have hd : 0 ≤ G*(X^2-r*s)-2*X := by
    apply nonneg_of_mul_nonneg_right _ hGp
    have e : G*(G*(X^2-r*s)-2*X) = H-1 := by dsimp [H]; ring
    omega
  have hlt : 0 < X^2-r*s := pos_of_mul_pos_right (by omega : 0 < G*(X^2-r*s)) hGp.le
  exact ⟨hy,by omega,by omega,ht',eq⟩

lemma square_mod (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rcases show x%2 = 0 ∨ x%2 = 1 by omega with h|h
  · have e : x = 2*(x/2) := by omega
    have : x^2 = 4*(x/2)^2 := by
      conv => lhs; rw [e]
      ring
    left
    omega
  · have e : x = 2*(x/2)+1 := by omega
    have : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv => lhs; rw [e]
      ring
    right
    omega

/-- The excess t-r-s is divisible by the scale. Dividing a second
    time shifts the excess by the product of the two smaller gaps. -/
lemma extract (G X r s t H : ℤ) (hp : 0 < r*s) (hG : 4 ≤ G)
    (dh : H = G*(G*(X^2-r*s)-2*X)+1)
    (h : 0 < t-r-s)
    (e : (t-r-s)*H = G*(r*s)*(G*(2*X+r+s)-2)) :
    ∃ m l : ℤ, 0 < m ∧ 0 < l ∧ t-r-s = G*m ∧
      m*H = r*s*(G*(2*X+r+s)-2) ∧
      m+2*r*s = G*l ∧ l = r*s*(2*X+r+s)-m*(G*(X^2-r*s)-2*X) := by
  let m := r*s*(G*(2*X+r+s)-2)-(t-r-s)*(G*(X^2-r*s)-2*X)
  let l := r*s*(2*X+r+s)-m*(G*(X^2-r*s)-2*X)
  have hg : 0 < G := by omega
  have en : t-r-s = G*m := by
    dsimp [m]
    rw [dh] at e
    linear_combination e
  have hm : 0 < m := pos_of_mul_pos_right (en ▸ h : 0 < G*m) hg.le
  have em : m*H = r*s*(G*(2*X+r+s)-2) := by
    apply mul_left_cancel₀ hg.ne'
    linear_combination e - H * en
  have el : m+2*r*s = G*l := by
    dsimp [l]
    rw [dh] at em
    linear_combination em
  have hl := pos_of_mul_pos_right (by nlinarith only [hm,hp,el] : 0 < G*l) hg.le
  exact ⟨m,l,hm,hl,en,em,el,rfl⟩

lemma parity_allocation (A B C D G m : ℤ) (hG : 4 ∣ G)
    (e : B^2-A^2-(C^2-A^2)-(D^2-A^2) = G*m) :
    4 ∣ C^2-A^2 ∨ 4 ∣ D^2-A^2 := by
  have hp : 4 ∣ B^2-A^2-(C^2-A^2)-(D^2-A^2) := e.symm ▸ dvd_mul_of_dvd_left hG m
  have := square_mod A
  have hb := square_mod B
  have hc := square_mod C
  have hd := square_mod D
  omega

lemma multiplicity (G X r s m l : ℤ) (hG : 4 ∣ G) (hp : 4 ∣ r*s)
    (h₁ : m+2*r*s = G*l)
    (h₂ : l = r*s*(2*X+r+s)-m*(G*(X^2-r*s)-2*X)) : 4 ∣ l := by
  have hm : 4 ∣ m := by
    have h : 4 ∣ m+2*r*s := h₁.symm ▸ dvd_mul_of_dvd_left hG l
    rw [mul_assoc] at h
    omega
  rw [h₂]
  exact Int.dvd_sub (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hm _)

/-- A nontrivial solution cannot have its normalized least index
    below three, since the product of the gaps is strictly smaller
    than the square of the least square. -/
lemma least_square (A C : ℤ) (ha : 0 < A) (hc : A < C)
    (h : C^2-A^2 < A^2) : 9 ≤ A^2 := by
  have e : A+1 ≤ C := by omega
  have he := mul_nonneg (show 0 ≤ C-A-1 by omega) (show 0 ≤ C+A+1 by omega)
  by_cases hh : 3 ≤ A
  · nlinarith
  rcases show A = 1 ∨ A = 2 by omega with rfl|rfl <;> nlinarith

/-- X is the least square, P the product of the two gaps,
    and R the sum of those gaps. -/
lemma ceiling (G X P R m l : ℤ)
    (hx : 9 ≤ X) (hp : 0 < P) (hp' : P < X^2) (hr : R ≤ P+1)
    (hg : 4 ≤ G) (hl : 4 ≤ l)
    (e : m + 2*P = G*l)
    (f : l = P*(2*X+R)-m*(G*(X^2-P)-2*X)) : G < X^2 := by
  by_contra! h
  have hm : 2*X^2 < m := by
    have hx' := mul_nonneg (show 0 ≤ G by omega) (show 0 ≤ l-4 by omega)
    nlinarith only [hp',h,e,hx']
  have hw : X^2-2*X ≤ G*(X^2-P)-2*X := by
    have hw' := mul_nonneg (show 0 ≤ G by omega) (show 0 ≤ X^2-P-1 by omega)
    nlinarith only [hw',h]
  have he : 2*X+R < 2*(X^2-2*X) := by nlinarith
  have hz : 0 < X^2-2*X := by nlinarith
  have hm' : 2*P < m := by omega
  have h₁ := mul_lt_mul_of_pos_left he hp
  have h₂ := mul_lt_mul_of_pos_right hm' hz
  have h₃ := mul_le_mul_of_nonneg_left hw (by omega : 0 ≤ m)
  nlinarith only [f,h₁,h₂,h₃,hl]

/-- The two extra congruences force the scale to be smaller than
    the fourth power of the normalized least index. -/
theorem scale_bound {A B C D G : ℤ} (hG : 4 ≤ G) (hG' : 4 ∣ G)
    (ha : 0 < A) (hab : A < B) (hac : A < C) (hcd : C ≤ D)
    (he : ((G*A^2-1)+(G*B^2-1)) * (G*C^2-1) * (G*D^2-1) =
      ((G*C^2-1)+(G*D^2-1)) * (G*A^2-1) * (G*B^2-1)) :
    let X := A^2
    let r := C^2-X
    let s := D^2-X
    let t := B^2-X
    let H := (G*X-1)^2-G^2*r*s
    9 ≤ X ∧ r < X ∧ r*s < X^2 ∧ G < X^2 ∧
    0 < H ∧ 4 ∣ r*s ∧ G*(X^2-r*s) ≥ 2*X ∧
    ∃ m l : ℤ, 0 < m ∧ 0 < l ∧ 4 ∣ l ∧ t-r-s = G*m ∧
      m*H = r*s*(G*(2*X+r+s)-2) ∧
      m+2*r*s = G*l ∧ l = r*s*(2*X+r+s)-m*(G*(X^2-r*s)-2*X) := by
  intro X r s t H
  have hx : 1 ≤ X := by dsimp [X]; nlinarith
  have hr : 0 < r := by dsimp [r,X]; nlinarith
  have hrs : r ≤ s := by dsimp [r,s]; nlinarith
  have hs : 0 < s := hr.trans_le hrs
  have ht : 0 < t := by dsimp [t,X]; nlinarith
  have hp := mul_pos hr hs
  obtain ⟨hh,hu,hc,hp',eq⟩ := denominators G X r s t hG hx hr hs ht (by
    dsimp [t,s,r,X]
    simpa only [add_sub_cancel] using he)
  have hxr : r < X := by nlinarith
  have hk : 9 ≤ X := least_square A C ha hac hxr
  obtain ⟨m,l,hm,hl,en,em,el,ef⟩ :=
    extract G X r s t H hp hG (by dsimp [H]; ring) hp' eq
  have h4 : 4 ∣ r*s := by
    rcases parity_allocation A B C D G m hG' en with h|h
    · exact dvd_mul_of_dvd_left h s
    · exact dvd_mul_of_dvd_right h r
  have h4l := multiplicity G X r s m l hG' h4 el ef
  have h4' : 4 ≤ l := Int.le_of_dvd hl h4l
  have hsum : r+s ≤ r*s+1 := by
    nlinarith [mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ s-1 by omega)]
  have hb := ceiling G X (r*s) (r+s) m l hk hp hu hsum hG h4'
    (by rw [← mul_assoc]; exact el) (by rw [← add_assoc]; exact ef)
  exact ⟨hk,hxr,hu,hb,hh,h4,hc,m,l,hm,hl,h4l,en,em,el,ef⟩

lemma rational_step (g A B C D : ℤ) (hg : 2 ≤ g) (ha : 1 ≤ A)
    (hb : 1 ≤ B) (hc : 1 ≤ C) (hd : 1 ≤ D) :
    ((1 : ℚ) / (((g*A : ℤ) : ℚ)^2-1) + 1 / (((g*B : ℤ) : ℚ)^2-1) =
      1 / (((g*C : ℤ) : ℚ)^2-1) + 1 / (((g*D : ℤ) : ℚ)^2-1)) ↔
    (g^2*A^2-1+(g^2*B^2-1)) * (g^2*C^2-1) * (g^2*D^2-1) =
      (g^2*C^2-1+(g^2*D^2-1)) * (g^2*A^2-1) * (g^2*B^2-1) := by
  have dn (z : ℤ) (hz : 1 ≤ z) : (((g*z : ℤ) : ℚ)^2-1) ≠ 0 := by
    have hm : (2 : ℚ) ≤ ((g*z : ℤ) : ℚ) := by exact_mod_cast (by nlinarith : 2 ≤ g*z)
    nlinarith
  have ea := dn A ha
  have eb := dn B hb
  have ec := dn C hc
  have ed := dn D hd
  have fix (z : ℤ) : g^2*z^2-1 = (g*z)^2-1 := by ring
  rw [fix A, fix B, fix C, fix D]
  constructor
  · intro h
    field_simp [ea,eb,ec,ed] at h
    have he : (((g*A : ℤ) : ℚ)^2-1+(((g*B : ℤ) : ℚ)^2-1)) *
        (((g*C : ℤ) : ℚ)^2-1) * (((g*D : ℤ) : ℚ)^2-1) =
        (((g*C : ℤ) : ℚ)^2-1+(((g*D : ℤ) : ℚ)^2-1)) *
        (((g*A : ℤ) : ℚ)^2-1) * (((g*B : ℤ) : ℚ)^2-1) := by
      linear_combination h
    exact_mod_cast he
  · intro h
    have he := congrArg (fun x : ℤ => (x : ℚ)) h
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_sub, Int.cast_one] at he
    field_simp [ea,eb,ec,ed]
    simp only [Int.cast_mul]
    linear_combination he

lemma even_scale {g : ℤ} (hg : 2 ≤ g) (eg : Even g) : 4 ≤ g^2 ∧ 4 ∣ g^2 := by
  constructor
  · nlinarith
  · obtain ⟨q,hq⟩ := eg
    exact ⟨q^2,by rw [hq]; ring⟩

/-- Large common divisors are excluded uniformly. The indices are
    ordered as gA < gC ≤ gD < gB, with the two extremes on one side. -/
theorem common_bound (g A B C D : ℤ) (hg : 2 ≤ g) (eg : Even g)
    (ha : 1 ≤ A) (hac : A < C) (hcd : C ≤ D) (hdb : D < B)
    (he : (1 : ℚ) / (((g*A : ℤ) : ℚ)^2-1) + 1 / (((g*B : ℤ) : ℚ)^2-1) =
      1 / (((g*C : ℤ) : ℚ)^2-1) + 1 / (((g*D : ℤ) : ℚ)^2-1)) :
    g^3 < (g*A)^2 := by
  obtain ⟨hG,hd⟩ := even_scale hg eg
  have h := (rational_step g A B C D hg ha (by omega) (by omega) (by omega)).mp he
  have hu : g^2 < (A^2)^2 :=
    (scale_bound hG hd (by omega) (by omega) hac hcd h).2.2.2.1
  have hlt : g < A^2 := by nlinarith
  have hpos := mul_pos (sq_pos_of_pos (by omega : 0 < g)) (sub_pos.mpr hlt)
  nlinarith only [hpos]

/-- Eliminating G gives a divisor independent of the common multiplier.
    This is informative only when the middle two values are distinct. -/
lemma divisor {X G r s m l H : ℤ}
    (eH : H = G*(G*(X^2-r*s)-2*X)+1)
    (em : m*H = r*s*(G*(2*X+r+s)-2))
    (el : m+2*r*s = G*l) (hg : 0 < G) :
    H ∣ (r*s)*(s-r)^2 := by
  let W := X^2-r*s
  let U := G*W-X
  have hl : l*H = r*s*(2*U+r+s) := by
    apply mul_left_cancel₀ hg.ne'
    dsimp [U,W]
    linear_combination em - H*el + 2*r*s*eH
  have ee : U^2 = W*H+r*s := by dsimp [U,W]; rw [eH]; ring
  refine ⟨l*(r+s-2*U)+4*W*(r*s), ?_⟩
  linear_combination -(r+s-2*U)*hl + 4*r*s*ee

/-- When r = s one of the factors cancels, so the residual divisor
    divides the square of a single difference. -/
lemma repeated {X G r m H : ℤ} (hG : 4 ≤ G) (hr : 0 < r)
    (hxr : r < X) (h2 : 2 ∣ G)
    (eH : H = G*(G*(X^2-r*r)-2*X)+1)
    (em : m*H = r*r*(G*(2*X+r+r)-2)) :
    let V := G*(X-r)-1
    0 < V ∧ V ∣ r^2 ∧ m = 2*(r^2 / V) := by
  intro V
  have hp : 0 < V := by
    dsimp [V]
    nlinarith [mul_nonneg (by omega : 0 ≤ G) (show 0 ≤ X-r-1 by omega)]
  have hv : 0 < G*(X+r)-1 := by nlinarith [mul_pos (by omega : 0 < G) hr]
  have ex : m*V = 2*r^2 := by
    apply mul_right_cancel₀ hv.ne'
    dsimp [V]
    rw [eH] at em
    linear_combination em
  have hd : 2 ∣ m := by
    have h' : 2 ∣ m*G*(X-r) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 m) _
    have ef : m*G*(X-r)-m = 2*r^2 := by dsimp [V] at ex; linear_combination ex
    omega
  obtain ⟨q,hq⟩ := hd
  have e : r^2 = V*q := by nlinarith only [ex,congrArg (fun z : ℤ => z*V) hq]
  refine ⟨hp,⟨q,e⟩,?_⟩
  rw [e, Int.mul_ediv_cancel_left _ hp.ne', hq]

lemma odd_square (x : ℤ) (h : ¬ 2 ∣ x) : x^2 % 8 = 1 := by
  obtain ⟨q,hq⟩ : ∃ q, x = 2*q+1 := ⟨x/2,by omega⟩
  have e : x^2 = 4*q*(q+1)+1 := by rw [hq]; ring
  have ev : 2 ∣ q*(q+1) := by
    rcases show 2 ∣ q ∨ 2 ∣ q+1 by omega with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  rw [mul_assoc] at e
  omega

/-- Extract the maximal power of two from the four indices at once. -/
lemma strip_aux (k : ℕ) (a b c d : ℤ) (ha : 0 < a) (hb : a ≤ k) :
    ∃ i : ℕ, ∃ A B C D : ℤ,
      a = 2^i*A ∧ b = 2^i*B ∧ c = 2^i*C ∧ d = 2^i*D ∧
      ¬ (2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ D) := by
  induction k generalizing a b c d with
  | zero => omega
  | succ k ih =>
    by_cases e : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d
    · obtain ⟨⟨a',ea⟩,⟨b',eb⟩,⟨c',ec⟩,⟨d',ed⟩⟩ := e
      obtain ⟨i,A,B,C,D,h₁,h₂,h₃,h₄,h₅⟩ := ih a' b' c' d' (by omega) (by omega)
      refine ⟨i+1,A,B,C,D,?_,?_,?_,?_,h₅⟩
      · rw [ea,h₁,pow_succ]; ring
      · rw [eb,h₂,pow_succ]; ring
      · rw [ec,h₃,pow_succ]; ring
      · rw [ed,h₄,pow_succ]; ring
    · exact ⟨0,a,b,c,d,by simp,by simp,by simp,by simp,e⟩

lemma strip (a b c d : ℤ) (ha : 0 < a) (ea : Even a) (eb : Even b) (ec : Even c) (ed : Even d) :
    ∃ i : ℕ, ∃ A B C D : ℤ,
      a = 2^(i+1)*A ∧ b = 2^(i+1)*B ∧ c = 2^(i+1)*C ∧ d = 2^(i+1)*D ∧
      ¬ (2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ D) := by
  obtain ⟨i,A,B,C,D,e₁,e₂,e₃,e₄,e₅⟩ := strip_aux a.toNat a b c d ha (by omega)
  cases i with
  | zero =>
    simp only [pow_zero,one_mul] at e₁ e₂ e₃ e₄
    rw [← e₁,← e₂,← e₃,← e₄] at e₅
    exact (e₅ ⟨even_iff_two_dvd.mp ea, even_iff_two_dvd.mp eb,
      even_iff_two_dvd.mp ec, even_iff_two_dvd.mp ed⟩).elim
  | succ i => exact ⟨i,A,B,C,D,e₁,e₂,e₃,e₄,e₅⟩

lemma odd_left (z : ℤ) : 2 ∣ z ↔ 4 ∣ z^2 := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u^2,by rw [hu]; ring⟩
  · intro h
    by_contra hn
    have := odd_square z hn
    omega

lemma middle_parity (A B C D : ℤ) (h : ¬ (2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ D))
    (ht : 4 ∣ B^2-A^2-(C^2-A^2)-(D^2-A^2)) :
    ¬ (2 ∣ A ∧ 2 ∣ C ∧ 2 ∣ D) := by
  rintro ⟨ha,hc,hd⟩
  refine h ⟨ha,(odd_left B).mpr ?_,hc,hd⟩
  rw [odd_left] at ha hc hd
  omega

lemma both_odd (A B C : ℤ) (h : ¬ (2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ C))
    (ht : 4 ∣ B^2-A^2-(C^2-A^2)-(C^2-A^2)) :
    ¬ 2 ∣ A ∧ ¬ 2 ∣ C := by
  have he := middle_parity _ _ _ _ h ht
  rw [odd_left A, odd_left C] at he ⊢
  have ha := square_mod A
  have hb := square_mod B
  have hc := square_mod C
  omega

lemma two_scale (i : ℕ) :
    2 ≤ (2 : ℤ)^(i+1) ∧ Even ((2 : ℤ)^(i+1)) ∧ ((2 : ℤ)^(i+1))^2 = 4^(i+1) := by
  have hp : 0 < (2 : ℤ)^i := pow_pos (by decide) _
  refine ⟨by rw [pow_succ]; omega, ⟨2^i,by rw [pow_succ]; ring⟩, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  rfl

/-- Taking the scale to be even forces the two sums to agree modulo
    eight. Either one gap is divisible by eight, or both are even. -/
lemma gap_eight (A B C D G m l : ℤ) (hG : 4 ∣ G)
    (e : B^2-A^2-(C^2-A^2)-(D^2-A^2) = G*m)
    (f : m+2*(C^2-A^2)*(D^2-A^2) = G*l) :
    8 ∣ (C^2-A^2)*(D^2-A^2) := by
  have hm : 2 ∣ m := by
    have h : 4 ∣ m+2*(C^2-A^2)*(D^2-A^2) := f.symm ▸ dvd_mul_of_dvd_left hG l
    rw [mul_assoc 2] at h
    omega
  have hd : 8 ∣ B^2-A^2-(C^2-A^2)-(D^2-A^2) := by
    rw [e]
    exact mul_dvd_mul hG hm
  have sq (x : ℤ) : x^2%8=1 ∨ x^2%4=0 := by
    by_cases h : 2 ∣ x
    · exact Or.inr (Int.emod_eq_zero_of_dvd ((odd_left x).mp h))
    · exact Or.inl (odd_square x h)
  have a := sq A
  have b := sq B
  have c := sq C
  have d := sq D
  rcases show 8 ∣ C^2-A^2 ∨ 8 ∣ D^2-A^2 ∨
      (4 ∣ C^2-A^2 ∧ 4 ∣ D^2-A^2) by omega with h|h|⟨h,k⟩
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right h _
  · exact dvd_trans (by decide : (8 : ℤ) ∣ 4*4) (mul_dvd_mul h k)

lemma quotient_eight (G X r s m l : ℤ) (hG : 4 ∣ G) (hp : 8 ∣ r*s)
    (h₁ : m+2*r*s = G*l)
    (h₂ : l = r*s*(2*X+r+s)-m*(G*(X^2-r*s)-2*X)) : 8 ∣ l := by
  have hl := multiplicity G X r s m l hG (by omega) h₁ h₂
  have hm : 8 ∣ m := by
    have hh : 4*4 ∣ G*l := mul_dvd_mul hG hl
    rw [← h₁, mul_assoc 2] at hh
    omega
  rw [h₂]
  exact Int.dvd_sub (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hm _)

/-- Sector estimate for the sum of the two square gaps. -/
lemma sector_bound (A r s : ℤ) (ha : 4 ≤ A) (hr : 2*A+1 ≤ r)
    (hs : 2*A+1 ≤ s) (hp : r*s < (A^2)^2) :
    4*(2*A^2+r+s) < (4*A+2)*(A^2+2*A-7) := by
  have hc := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)
  have hu : 4*(2*A^2+r+s)*(2*A+1) <
      4*(2*A^2*(2*A+1)+A^4+(2*A+1)^2) := by nlinarith only [hc,hp]
  have hv : 4*(2*A^2*(2*A+1)+A^4+(2*A+1)^2) ≤
      (4*A+2)*(A^2+2*A-7)*(2*A+1) := by
    obtain ⟨k,hk,rfl⟩ : ∃ k : ℤ, 0 ≤ k ∧ A = k+4 := ⟨A-4,by omega,by omega⟩
    nlinarith only [hk,sq_nonneg k,pow_nonneg hk 3,pow_nonneg hk 4]
  exact lt_of_mul_lt_mul_right (hu.trans_le hv) (by omega)

lemma strict_ceiling (G A r s m l : ℤ) (ha : 4 ≤ A)
    (hr : 2*A+1 ≤ r) (hs : 2*A+1 ≤ s) (hp : r*s < (A^2)^2)
    (hg : 4 ≤ G) (hl : 8 ≤ l) (e : m+2*r*s = G*l)
    (f : l = r*s*(2*A^2+r+s)-m*(G*((A^2)^2-r*s)-2*A^2)) :
    4*G < (A*(A+1))^2 := by
  by_contra! h
  have hex := sector_bound A r s ha hr hs hp
  have hm : (4*A+2)*A^2 < m := by
    have z := mul_nonneg (show 0 ≤ G by omega) (show 0 ≤ l-8 by omega)
    nlinarith only [z,hp,e,h]
  have hw : A^2*(A^2+2*A-7) ≤ 4*(G*((A^2)^2-r*s)-2*A^2) := by
    have z := mul_nonneg (show 0 ≤ G by omega) (show 0 ≤ (A^2)^2-r*s-1 by omega)
    nlinarith only [z,h]
  have hz : 0 < A^2+2*A-7 := by nlinarith
  have h₁ := mul_lt_mul_of_pos_right hp (show 0 < 4*(2*A^2+r+s) by nlinarith)
  have h₂ := mul_lt_mul_of_pos_left hex (show 0 < (A^2)^2 by nlinarith [sq_pos_of_pos (show 0 < A by omega)])
  have h₃ := mul_lt_mul_of_pos_right hm (mul_pos (sq_pos_of_pos (show 0 < A by omega)) hz)
  have h₄ := mul_le_mul_of_nonneg_left hw (show 0 ≤ m from le_trans
    (mul_nonneg (by omega) (sq_nonneg _)) hm.le)
  nlinarith only [f,h₁,h₂,h₃,h₄,hl]

lemma at_least_four (A C D : ℤ) (ha : 0 < A) (hc : A < C) (hd : C ≤ D)
    (hx : 9 ≤ A^2) (hp : (C^2-A^2)*(D^2-A^2) < (A^2)^2)
    (h8 : 8 ∣ (C^2-A^2)*(D^2-A^2)) : 4 ≤ A := by
  by_contra! h
  have : A = 3 := by nlinarith
  subst A
  by_cases e : D ≤ 4
  · have a : C = 4 := by omega
    have b : D = 4 := by omega
    subst C D
    revert h8
    decide
  have a : 7 ≤ C^2-3^2 := by nlinarith
  have b : 16 ≤ D^2-3^2 := by nlinarith
  have := mul_le_mul a b (by decide) (by omega)
  nlinarith

/-- Improve the abstract ceiling using the minimum size of a gap
    between two positive squares. -/
theorem sharper {A B C D G : ℤ} (hG : 4 ≤ G) (hG' : 4 ∣ G)
    (ha : 0 < A) (hab : A < B) (hac : A < C) (hcd : C ≤ D)
    (he : ((G*A^2-1)+(G*B^2-1)) * (G*C^2-1) * (G*D^2-1) =
      ((G*C^2-1)+(G*D^2-1)) * (G*A^2-1) * (G*B^2-1)) :
    4*G < (A*(A+1))^2 := by
  obtain ⟨hk,_,hp,_,_,_,_,m,l,_,hl,_,en,_,el,ef⟩ :=
    scale_bound hG hG' ha hab hac hcd he
  have h8 := gap_eight A B C D G m l hG' en el
  have hl8 := quotient_eight _ _ _ _ _ _ hG' h8 el ef
  have ha4 := at_least_four A C D ha hac hcd hk hp h8
  have hr : 2*A+1 ≤ C^2-A^2 := by nlinarith
  have hs : 2*A+1 ≤ D^2-A^2 := by nlinarith
  exact strict_ceiling G A _ _ m l ha4 hr hs hp hG (Int.le_of_dvd hl hl8) el ef

/-- Every even common divisor g of a nontrivial solution satisfies
    2g³ < a(a+g), where a is the smallest index. -/
theorem strong_common_bound (g A B C D : ℤ) (hg : 2 ≤ g) (eg : Even g)
    (ha : 1 ≤ A) (hac : A < C) (hcd : C ≤ D) (hdb : D < B)
    (he : (1 : ℚ) / (((g*A : ℤ) : ℚ)^2-1) + 1 / (((g*B : ℤ) : ℚ)^2-1) =
      1 / (((g*C : ℤ) : ℚ)^2-1) + 1 / (((g*D : ℤ) : ℚ)^2-1)) :
    2*g^3 < (g*A)*(g*A+g) := by
  obtain ⟨hG,hd⟩ := even_scale hg eg
  have h := (rational_step g A B C D hg ha (by omega) (by omega) (by omega)).mp he
  have hu : 4*g^2 < (A*(A+1))^2 := sharper hG hd (by omega) (by omega) hac hcd h
  have hlt : 2*g < A*(A+1) := by
    by_contra! he'
    nlinarith only [hu,pow_le_pow_left₀ (show 0 ≤ A*(A+1) by nlinarith) he' 2]
  have hpos := mul_pos (sq_pos_of_pos (show 0 < g by omega)) (sub_pos.mpr hlt)
  nlinarith only [hpos]

/-- If 8 divides the gap, dividing its square by a number congruent
    to 3 modulo 4 leaves at least 192. -/
lemma diagonal_gain (r V : ℤ) (hr : 0 < r) (hv : 0 < V)
    (h8 : 8 ∣ r) (h4 : 4 ∣ V+1) (hd : V ∣ r^2) : 192*V ≤ r^2 := by
  have q := Int.ediv_mul_cancel hd
  obtain ⟨a,ha⟩ := h8
  obtain ⟨j,hj⟩ := h4
  have hdiv : 64 ∣ r^2/V := by
    refine ⟨r^2/V*j^3-a^2*(V^2+3*V+3), ?_⟩
    have he : (V+1)^3 = 64*j^3 := by rw [hj]; ring
    have hsq : r^2 = 64*a^2 := by rw [ha]; ring
    linear_combination (r^2/V)*he - (V^2+3*V+3)*(q+hsq)
  obtain ⟨k,hk⟩ := hdiv
  have hk' : 0 < k := by
    have : 0 < r^2/V := pos_of_mul_pos_left (by rw [q]; exact sq_pos_of_pos hr :
      0 < r^2/V*V) hv.le
    omega
  have hrel : a^2 = k*V := by
    rw [hk,ha] at q
    nlinarith only [q]
  have hm : 4 ∣ a^2+k := by
    refine ⟨k*j,?_⟩
    rw [hrel]
    linear_combination k*hj
  have hu : 192 ≤ r^2/V := by
    have := square_mod a
    omega
  exact (mul_le_mul_of_nonneg_right hu hv.le).trans q.le

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8192 in
lemma check_small : ∀ a : Fin 17, let A : ℤ := a.val
    3 ≤ A → ∀ c : Fin 23, let C : ℤ := c.val
    A < C → C^2 < 2*A^2 →
    ∀ d : Fin 48, let D : ℤ := d.val
    C ≤ D → ¬ (2 ∣ A ∧ 2 ∣ C ∧ 2 ∣ D) →
    let P := (C^2-A^2)*(D^2-A^2)
    P < (A^2)^2 → 4 ∣ P →
    ∀ j : Fin 7, let G : ℤ := 4^(j.val+1)
    let H := (G*A^2-1)^2-G^2*P
    let T := P*(G*(C^2+D^2)-2)
    G < (A^2)^2 → 0 < H → H ∣ T →
    let u := (C^2+D^2-A^2+G*(T/H)).toNat
    u.sqrt^2 ≠ u := by
  decide +kernel

/-- The small certificate uses the normalized indices. No bound on the
    original maximum or on the common power of two is assumed. -/
theorem small_indices {A B C D : ℤ} {i : ℕ} (ha : 1 ≤ A) (ha' : A ≤ 16)
    (hac : A < C) (hcd : C ≤ D) (hdb : D < B)
    (ho : ¬ (2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ D))
    (he : let G : ℤ := 4^(i+1)
      (G*A^2-1+(G*B^2-1)) * (G*C^2-1) * (G*D^2-1) =
        (G*C^2-1+(G*D^2-1)) * (G*A^2-1) * (G*B^2-1)) : False := by
  obtain ⟨hg,eg,eq⟩ := two_scale i
  obtain ⟨hG,ed⟩ := even_scale hg eg
  rw [eq] at hG ed
  let G : ℤ := 4^(i+1)
  let r := C^2-A^2
  let s := D^2-A^2
  let H := (G*A^2-1)^2-G^2*(r*s)
  let T := r*s*(G*(C^2+D^2)-2)
  obtain ⟨hk,hxr,hp,hb,hh,h4,_,m,l,_,_,_,en,em,_⟩ :=
    scale_bound hG ed (by omega) (by omega) hac hcd he
  have hdiv : 4 ∣ B^2-A^2-r-s := en.symm ▸ dvd_mul_of_dvd_left ed m
  have hm := middle_parity _ _ _ _ ho hdiv
  have hpos : 0 < H := by dsimp [H]; rw [← mul_assoc (G^2) r s]; exact hh
  have et : m*H = T := by
    dsimp [H,T,r,s,G]
    linear_combination em
  have dt : H ∣ T := ⟨m,et.symm.trans (mul_comm _ _)⟩
  have eqm : T/H = m := by rw [← et,Int.mul_ediv_cancel _ hpos.ne']
  have hAa : 3 ≤ A := by nlinarith only [ha,hk]
  have hA : A^2 ≤ 256 := by nlinarith only [ha,ha']
  have hC : C < 23 := by nlinarith only [hA,hxr]
  have hd₁ : 2*A ≤ r := by dsimp [r]; nlinarith only [mul_nonneg (show 0 ≤ C-A-1 by omega) (show 0 ≤ C+A+1 by omega)]
  have hs : 0 < s := by dsimp [s]; nlinarith only [ha,hac,hcd]
  have hs' : 2*s < A*(A^2) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ A by omega)
    have hlu := mul_le_mul_of_nonneg_right hd₁ hs.le
    change r*s < (A^2)^2 at hp
    nlinarith only [hlu,hp]
  have hD : D < 48 := by
    have es : 2*s < 4096 := by nlinarith only [hs',mul_le_mul_of_nonneg_left hA (show 0 ≤ A by omega),ha']
    dsimp [s] at es
    nlinarith only [es,hA]
  have hi : i < 7 := by
    by_contra! h
    have e : (4 : ℤ)^8 ≤ 4^(i+1) :=
      pow_le_pow_right₀ (by decide) (by omega)
    nlinarith only [e,hb,hA,sq_nonneg A]
  have cert := check_small ⟨A.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ A)] at cert
  specialize cert hAa ⟨C.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ C)] at cert
  specialize cert hac (by omega) ⟨D.toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (by omega : 0 ≤ D)] at cert
  specialize cert hcd hm hp h4 ⟨i,hi⟩ hb hpos dt
  have e : C^2+D^2-A^2+G*(T/H) = B^2 := by rw [eqm]; linear_combination -en
  change ((C^2+D^2-A^2+G*(T/H)).toNat).sqrt^2 ≠
    (C^2+D^2-A^2+G*(T/H)).toNat at cert
  rw [e] at cert
  have ez : (B^2).toNat = B.toNat^2 := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (sq_nonneg _),Int.natCast_pow,
      Int.toNat_of_nonneg (by omega : 0 ≤ B)]
  rw [ez,Nat.sqrt_eq'] at cert
  exact cert rfl

/-- The normalized diagonal test. For each least odd index A, the larger
    odd index C lies below √2 A. There are finitely many scales to test. -/
def H1 : Prop := ∀ A C : ℤ, 17 ≤ A → A < C → C^2 < 2*A^2 →
  ¬ 2 ∣ A → ¬ 2 ∣ C →
  ∀ i : ℕ, let G : ℤ := 4^(i+1)
  let V := G*(2*A^2-C^2)-1
  let r := C^2-A^2
  G < (A^2)^2 → 192*V ≤ r^2 → V ∣ r^2 →
  ¬ IsSquare (2*C^2-A^2+2*G*(r^2/V))

/-- The strict test. First test divisibility by a positive H with
    explicitly known dividend, independent of the common scale.
    The last surviving index is recovered by one square test. -/
def H2 : Prop := ∀ A C D : ℤ, 17 ≤ A → A < C → C < D → C^2 < 2*A^2 →
  ¬ (2 ∣ A ∧ 2 ∣ C ∧ 2 ∣ D) →
  let P := (C^2-A^2)*(D^2-A^2)
  8 ∣ P → P < (A^2)^2 →
  ∀ i : ℕ, let G : ℤ := 4^(i+1)
  let H := (G*A^2-1)^2-G^2*P
  let T := P*(G*(C^2+D^2)-2)
  4*G < (A*(A+1))^2 → 0 < H → H ∣ P*(D^2-C^2)^2 → H ∣ T →
  8*G ∣ T/H+2*P → ¬ IsSquare (C^2+D^2-A^2+G*(T/H))

theorem diagonal_test (h : H1) {A B C : ℤ} {i : ℕ} (ha : 17 ≤ A) (hac : A < C)
    (hcb : C < B) (ho : ¬ (2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ C))
    (he : let G : ℤ := 4^(i+1)
      (G*A^2-1+(G*B^2-1)) * (G*C^2-1) * (G*C^2-1) =
        (G*C^2-1+(G*C^2-1)) * (G*A^2-1) * (G*B^2-1)) : False := by
  obtain ⟨hg,eg,eq⟩ := two_scale i
  obtain ⟨hG,ed⟩ := even_scale hg eg
  rw [eq] at hG ed
  let G : ℤ := 4^(i+1)
  let r := C^2-A^2
  let V := G*(2*A^2-C^2)-1
  have hA : 0 < A := by omega
  obtain ⟨hk,hxr,_,hb,_,_,_,m,l,_,_,_,en,em,_⟩ :=
    scale_bound hG ed hA (lt_trans hac hcb) hac le_rfl he
  have hp : 4 ∣ B^2-A^2-r-r := en.symm ▸ dvd_mul_of_dvd_left ed m
  obtain ⟨oa,oc⟩ := both_odd A B C ho hp
  have hr : 0 < r := by dsimp [r]; nlinarith
  obtain ⟨hv,hd,me⟩ := repeated hG hr hxr (show 2 ∣ G by dsimp [G]; omega)
    (H := (G*A^2-1)^2-G^2*r*r) (m := m) (by ring) em
  have eV : G*(A^2-r)-1 = V := by dsimp [V,r]; ring
  rw [eV] at hv hd me
  have he8 : 8 ∣ r := by
    dsimp [r]
    have ha8 := odd_square A oa
    have := odd_square C oc
    omega
  have hd4 : 4 ∣ V+1 := by
    dsimp [V]
    rw [sub_add_cancel]
    exact dvd_mul_of_dvd_left ed _
  have hg192 := diagonal_gain r V hr hv he8 hd4 hd
  apply h A C ha hac (by omega) oa oc i hb hg192 hd
  refine ⟨B,?_⟩
  change 2*C^2-A^2+2*G*(r^2/V) = B*B
  change B^2-A^2-r-r = G*m at en
  rw [me] at en
  dsimp [r] at en ⊢
  linear_combination -en

theorem strict_test (h : H2) {A B C D : ℤ} {i : ℕ} (ha : 17 ≤ A) (hac : A < C)
    (hcd : C < D) (hdb : D < B) (ho : ¬ (2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ D))
    (he : let G : ℤ := 4^(i+1)
      (G*A^2-1+(G*B^2-1)) * (G*C^2-1) * (G*D^2-1) =
        (G*C^2-1+(G*D^2-1)) * (G*A^2-1) * (G*B^2-1)) : False := by
  obtain ⟨hg,eg,eq⟩ := two_scale i
  obtain ⟨hG,ed⟩ := even_scale hg eg
  rw [eq] at hG ed
  let G : ℤ := 4^(i+1)
  let r := C^2-A^2
  let s := D^2-A^2
  let H := (G*A^2-1)^2-G^2*(r*s)
  let T := r*s*(G*(C^2+D^2)-2)
  obtain ⟨_,hxr,hp,_,hh,_,_,m,l,_,_,_,en,em,el,ef⟩ :=
    scale_bound hG ed (by omega) (by omega) hac hcd.le he
  have h8 := gap_eight A B C D G m l ed en el
  have hl8 := quotient_eight _ _ _ _ _ _ ed h8 el ef
  have hstrong : 4*G < (A*(A+1))^2 := sharper hG ed (by omega) (by omega) hac hcd.le he
  have hdiv : 4 ∣ B^2-A^2-r-s := en.symm ▸ dvd_mul_of_dvd_left ed m
  have hm := middle_parity _ _ _ _ ho hdiv
  have eH : H = G*(G*((A^2)^2-r*s)-2*A^2)+1 := by dsimp [H]; ring
  have hpos : 0 < H := by dsimp [H]; rw [← mul_assoc (G^2) r s]; exact hh
  have et : m*H = T := by
    dsimp [H,T,r,s,G]
    linear_combination em
  have hds : H ∣ r*s*(D^2-C^2)^2 := by
    have e' : m*H = r*s*(G*(2*A^2+r+s)-2) := by
      dsimp [H]
      rw [← mul_assoc (G^2) r s]
      exact em
    rw [show D^2-C^2 = s-r by dsimp [s,r]; ring]
    exact divisor eH e' el (by dsimp [G]; omega)
  have dt : H ∣ T := ⟨m,et.symm.trans (mul_comm _ _)⟩
  have eqm : T/H = m := by rw [← et,Int.mul_ediv_cancel _ hpos.ne']
  have hm8 : 8*G ∣ T/H+2*(r*s) := by
    rw [eqm,← mul_assoc]
    obtain ⟨k,hk⟩ := hl8
    refine ⟨k,?_⟩
    change m+2*r*s = G*l at el
    rw [el,hk]
    ring
  apply h A C D ha hac hcd (by omega) hm h8 hp i hstrong hpos hds dt hm8
  refine ⟨B,?_⟩
  change C^2+D^2-A^2+G*(T/H) = B*B
  rw [eqm]
  linear_combination -en

theorem ordered (h₁ : H1) (h₂ : H2) {a b c d : ℤ}
    (ha : 2 ≤ a) (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (ea : Even a) (eb : Even b) (ec : Even c) (ed : Even d)
    (he : (1 : ℚ)/((a : ℚ)^2-1) + 1/((b : ℚ)^2-1) =
      1/((c : ℚ)^2-1) + 1/((d : ℚ)^2-1)) : False := by
  obtain ⟨i,A,B,C,D,ha',hb',hc',hd',ho⟩ := strip a b c d (by omega) ea eb ec ed
  obtain ⟨hg,ek,eq⟩ := two_scale i
  rw [ha'] at ha
  rw [ha',hc'] at hac
  rw [hc',hd'] at hcd
  rw [hd',hb'] at hdb
  rw [ha',hb',hc',hd'] at he
  have ht : 0 < (2 : ℤ)^(i+1) := by omega
  have hA : 1 ≤ A := pos_of_mul_pos_right (by omega : 0 < (2 : ℤ)^(i+1)*A) ht.le
  have hAC : A < C := lt_of_mul_lt_mul_left hac ht.le
  have hCD : C ≤ D := le_of_mul_le_mul_left hcd ht
  have hDB : D < B := lt_of_mul_lt_mul_left hdb ht.le
  have heq := (rational_step _ A B C D hg hA (by omega) (by omega) (by omega)).mp he
  rw [eq] at heq
  by_cases hs : A ≤ 16
  · exact small_indices (i := i) hA hs hAC hCD hDB ho heq
  have ha17 : 17 ≤ A := by omega
  rcases hCD.eq_or_lt with rfl|h
  · exact diagonal_test h₁ (i := i) ha17 hAC hDB ho heq
  · exact strict_test h₂ (i := i) ha17 hAC h hDB ho heq

lemma reordering (p : ℤ → Prop) (f : ℤ → ℚ)
    (lt : ∀ x y, p x → p y → x < y → f y < f x)
    (impossible : ∀ a b c d : ℤ, p a → p b → p c → p d →
      a < c → c ≤ d → d < b → f a + f b = f c + f d → False)
    (a b c d : ℤ) (ha : p a) (hb : p b) (hc : p c) (hd : p d)
    (he : f a + f b = f c + f d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have before (x y z w : ℤ) (px : p x) (py : p y) (pz : p z) (pw : p w)
      (xz : x < z) (zw : z ≤ w) (e : f x + f y = f z + f w) : False := by
    have hlt := lt x z px pz xz
    have wy : w < y := by
      by_contra! h
      rcases h.eq_or_lt with rfl|h
      · linarith
      · linarith [lt y w py pw h]
    exact impossible x y z w px py pz pw xz zw wy e
  have same (x y z w : ℤ) (px : p x) (py : p y) (pz : p z) (pw : p w)
      (xy : x ≤ y) (zw : z ≤ w) (e : f x + f y = f z + f w) : x = z ∧ y = w := by
    rcases lt_trichotomy x z with h|rfl|h
    · exact (before x y z w px py pz pw h zw e).elim
    · refine ⟨rfl,?_⟩
      rcases lt_trichotomy y w with h|rfl|h
      · linarith [lt y w py pw h]
      · rfl
      · linarith [lt w y pw py h]
    · exact (before z w x y pz pw px py h xy e.symm).elim
  rcases le_total a b with hab|hab <;> rcases le_total c d with hcd|hcd
  · exact Or.inl (same a b c d ha hb hc hd hab hcd he)
  · exact Or.inr (same a b d c ha hb hd hc hab hcd (he.trans (add_comm _ _)))
  · exact Or.inr (same b a c d hb ha hc hd hab hcd ((add_comm _ _).trans he)).symm
  · exact Or.inl (same b a d c hb ha hd hc hab hcd
      ((add_comm _ _).trans (he.trans (add_comm _ _)))).symm

/-- A square that passes the test gives an equality with distinct
    extremes. This argument works in both branches. -/
lemma recover (i : ℕ) (A C D m : ℤ)
    (ha : 17 ≤ A) (hac : A < C) (hcd : C ≤ D) (hm : 0 < m)
    (ht : let G : ℤ := 4^(i+1)
      let P := (C^2-A^2)*(D^2-A^2)
      m*((G*A^2-1)^2-G^2*P) = P*(G*(C^2+D^2)-2))
    (hs : IsSquare (C^2+D^2-A^2+4^(i+1)*m)) :
    ∃ a b c d : ℤ, 2 ≤ a ∧ a < c ∧ c ≤ d ∧ d < b ∧
      Even a ∧ Even b ∧ Even c ∧ Even d ∧
      (1 : ℚ)/((a : ℚ)^2-1) + 1/((b : ℚ)^2-1) =
      1/((c : ℚ)^2-1) + 1/((d : ℚ)^2-1) := by
  let g : ℤ := 2^(i+1)
  let G : ℤ := 4^(i+1)
  obtain ⟨hg,eg,eq⟩ := two_scale i
  have hgp : 0 < g := by dsimp [g]; omega
  have hG : 0 < G := pow_pos (by decide) _
  obtain ⟨z,hz⟩ := hs
  let B := |z|
  have hb : B^2 = C^2+D^2-A^2+G*m := by
    dsimp [B,G]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h,hz,pow_two]
    · rw [abs_of_nonpos h,hz]; ring
  have hdb : D < B := by
    have hnn : 0 ≤ B := abs_nonneg _
    have hlt : D^2 < B^2 := by nlinarith [mul_pos hG hm]
    nlinarith
  refine ⟨g*A, g*B, g*C, g*D, by nlinarith,
    mul_lt_mul_of_pos_left hac hgp, mul_le_mul_of_nonneg_left hcd hgp.le,
    mul_lt_mul_of_pos_left hdb hgp, eg.mul_right A, eg.mul_right B, eg.mul_right C,
    eg.mul_right D, ?_⟩
  apply (rational_step g A B C D hg (by omega) (by omega) (by omega) (by omega)).mpr
  change g^2 = G at eq
  rw [eq,hb]
  change m*((G*A^2-1)^2-G^2*((C^2-A^2)*(D^2-A^2))) =
    (C^2-A^2)*(D^2-A^2)*(G*(C^2+D^2)-2) at ht
  linear_combination -G^2*ht

/-- Neither test introduces false positives. -/
theorem necessary (h : ∀ a b c d : ℤ, 2 ≤ a → a < c → c ≤ d → d < b →
    Even a → Even b → Even c → Even d →
    (1 : ℚ)/((a : ℚ)^2-1) + 1/((b : ℚ)^2-1) =
      1/((c : ℚ)^2-1) + 1/((d : ℚ)^2-1) → False) : H1 ∧ H2 := by
  constructor
  · intro A C ha hc hc' _ _ i G V r _ _ hd hs
    have hr : 0 < r := by dsimp [r]; nlinarith
    have hG : 4 ≤ G := by
      dsimp [G]
      rw [pow_succ]
      have : (0 : ℤ) < 4^i := pow_pos (by decide) _
      omega
    have hv : 0 < V := by
      dsimp [V]
      nlinarith [mul_nonneg (by omega : 0 ≤ G) (show 0 ≤ 2*A^2-C^2-1 by omega)]
    have he := Int.ediv_mul_cancel hd
    have hm : 0 < r^2/V := pos_of_mul_pos_left (he.symm ▸ sq_pos_of_pos hr :
      0 < r^2/V*V) hv.le
    have hs' : IsSquare (C^2+C^2-A^2+4^(i+1)*(2*(r^2/V))) := by
      rw [show C^2+C^2-A^2+4^(i+1)*(2*(r^2/V)) =
        2*C^2-A^2+2*G*(r^2/V) by dsimp [G]; ring]
      exact hs
    obtain ⟨a,b,c,d,ha,hb,hc,hd,ea,eb,ec,ed,e⟩ :=
      recover i A C C (2*(r^2/V)) ha hc le_rfl (by omega) (by
        intro G' P
        change 2*(r^2/V)*((G*A^2-1)^2-G^2*(r*r)) = r*r*(G*(C^2+C^2)-2)
        generalize hq : r^2/V = q at he ⊢
        dsimp [V,r] at he ⊢
        linear_combination 2*(G*C^2-1)*he) hs'
    exact h a b c d ha hb hc hd ea eb ec ed e
  · intro A C D ha hac hcd _ _ P _ _ i G H T _ hh _ hd _ hs
    have hp : 0 < P := by dsimp [P]; exact mul_pos (by nlinarith) (by nlinarith)
    have hg : 0 < G := pow_pos (by decide) _
    have ht : 0 < T := by
      dsimp [T]
      refine mul_pos hp ?_
      have he : 3 ≤ C^2+D^2 := by nlinarith
      nlinarith [mul_nonneg (show 0 ≤ G-1 by omega) (show 0 ≤ C^2+D^2 by nlinarith)]
    have he := Int.ediv_mul_cancel hd
    have hm : 0 < T/H := pos_of_mul_pos_left (he.symm ▸ ht : 0 < T/H*H) hh.le
    obtain ⟨a,b,c,d,ha,hb,hc,hd,ea,eb,ec,ed,e⟩ := recover i A C D (T/H)
      ha hac hcd.le hm he hs
    exact h a b c d ha hb hc hd ea eb ec ed e

theorem main : H1 → H2 → type_of% @OMA.S_mo_347464.main := by
  intro h₁ h₂ a b c d ha hb hc hd ea eb ec ed he
  let p (x : ℤ) := 2 ≤ x ∧ Even x
  let f (x : ℤ) := (1 : ℚ)/((x : ℚ)^2-1)
  have anti (x y : ℤ) (hx : p x) (hy : p y) (hxy : x < y) : f y < f x := by
    have xh : 2 ≤ (x : ℚ) := by exact_mod_cast hx.1
    have xy : (x : ℚ) < (y : ℚ) := by exact_mod_cast hxy
    have ex : 0 < (x : ℚ)^2-1 := by nlinarith
    have ey : 0 < (y : ℚ)^2-1 := by nlinarith
    unfold f
    field_simp
    nlinarith
  have no (a b c d : ℤ) (pa : p a) (pb : p b) (pc : p c) (pd : p d)
      (h : a < c) (h' : c ≤ d) (h'' : d < b) (e : f a + f b = f c + f d) : False :=
    ordered h₁ h₂ pa.1 h h' h'' pa.2 pb.2 pc.2 pd.2 e
  have eligible (x : ℕ) (hx : 2 ≤ x) (ex : Even x) : p x := by
    obtain ⟨y,hy⟩ := ex
    exact ⟨by omega, y, by omega⟩
  have eq : f a + f b = f c + f d := by
    unfold f
    simpa only [Int.cast_natCast] using he
  have pairs := reordering p f anti no a b c d
    (eligible a ha ea) (eligible b hb eb) (eligible c hc ec) (eligible d hd ed) eq
  omega

end OMA.R_mo_347464_R3
