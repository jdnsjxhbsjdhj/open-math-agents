import FormalConjectures.ErdosProblems.«324»

-- Reduction Erdos324.erdos_324.variants.quintic.R3 of Erdős Problem 324 — quintic
-- Credit: @Ethant35
-- uses note #2408654

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R3

/-
Write a < c < d < b and let m = c+d-a-b. Use the two reduced ratios

    u/v = (b+c-a-d)/m,     w/t = (b+d-a-c)/m.

We prove that M = vt(a+b+c+d)/m is integral and 5 divides vt.
Both tests below involve only the two reduced ratios and factor pairs of
explicit nonzero integers. There is no search over the common scale.
If only one denominator is divisible by five, the other ratio has
numerator and denominator with equal squares modulo 125. In the
square case, 25 must divide vt.

With Z = vt, H = uw, S = (ut)²+(wv)² and K = (u²-v²)(w²-t²), we get

    5(M²-2HM+S+3Z²)² = 20K(M²-Z²)+64Z⁴.

When K is a square the first test factors a difference of squares.
Otherwise the second test isolates the positive factor M²+S+3Z².
Both nonvanishing assertions below remain to be proved.

The symmetric coordinates and the identity for sums of cubes in the notes by
@GongNanyue on this problem motivated the norm identity used here.
-/

/-- Square case. The two factors encode a norm split over the integers. -/
def H1 : Prop :=
  ∀ u v w t : ℤ, 0 < v → v < u → 0 < t → u*t < w*v →
    Int.gcd u v = 1 → Int.gcd w t = 1 → 25 ∣ v*t →
    let Z := v*t
    let H := u*w
    let S := (u*t)^2 + (w*v)^2
    ∀ k : ℤ, 0 < k → k^2 = (u^2-v^2)*(w^2-t^2) →
    ((5 ∣ v ∧ 5 ∣ t) ∨ 625 ∣ k^2) →
    ∀ r s : ℤ, r*s = 20*Z^2*(16*Z^2-5*k^2) →
      r*s ≠ 0 → 20*k ∣ s-r →
      20*k*(u*t+w*v+Z) ≤ s-r → s-r < 80*k*H →
      (s-r)^2 - 40*k*H*(s-r) + 400*k^2*(S+3*Z^2) ≠ 40*k^2*(r+s)

/-- Nonsquare case. Test positive divisor pairs and a second divisibility
condition coming from the constant term of the quartic. -/
def H2 : Prop :=
  ∀ u v w t : ℤ, 0 < v → v < u → 0 < t → u*t < w*v →
    Int.gcd u v = 1 → Int.gcd w t = 1 → 5 ∣ v*t →
    ((5 ∣ v ∧ 5 ∣ t) ∨ (125 ∣ (u^2-v^2)*(w^2-t^2) ∧
       (625 ∣ (u^2-v^2)*(w^2-t^2) → 25 ∣ v*t))) →
    (¬ ∃ k : ℤ, 0 < k ∧ k^2 = (u^2-v^2)*(w^2-t^2)) →
    let Z := v*t
    let H := u*w
    let S := (u*t)^2 + (w*v)^2
    ∀ B A : ℤ, 0 < B → 0 < A →
      5*B*A = 20*(S^2-H^2*Z^2) + 60*S*Z^2 - 16*Z^4 →
      let D := B-A+4*(S-Z^2)
      4*H ∣ D → D ∣ 4*H*(5*S^2+10*S*Z^2+20*H^2*Z^2+Z^4) →
      4*H*(u*t+w*v+Z) ≤ D → D < 16*H^2 →
      D^2 ≠ 16*H^2*(B-S-3*Z^2)

theorem defect_pos {a b c d : ℤ} (ha : 0 ≤ a) (hac : a < c)
    (hcd : c < d) (hdb : d < b) (he : a^5+b^5 = c^5+d^5) :
    0 < c+d-(a+b) := by
  by_contra! hn
  have hs : c+d ≤ a+b := by omega
  have hv : d-c < b-a := by omega
  have hp : 0 < a+b := by omega
  have hq : 0 < c+d := by omega
  have h1 : (c+d)^5 ≤ (a+b)^5 := by gcongr
  have h2 : 10*(c+d)^3*(d-c)^2 ≤ 10*(a+b)^3*(b-a)^2 := by gcongr
  have h3 : 5*(c+d)*(d-c)^4 < 5*(a+b)*(b-a)^4 := by
    calc
      _ < 5*(c+d)*(b-a)^4 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv (by omega) (by decide)) (by omega)
      _ ≤ _ := by gcongr
  have hh : (a+b)^5+10*(a+b)^3*(b-a)^2+5*(a+b)*(b-a)^4 =
      (c+d)^5+10*(c+d)^3*(d-c)^2+5*(c+d)*(d-c)^4 := by
    linear_combination 16 * he
  omega

private theorem symmetric_norm {a b c d : ℤ} (he : a^5+b^5 = c^5+d^5) :
    let m := c+d-(a+b)
    let x := a+b+c+d
    let y := b+c-a-d
    let z := b+d-a-c
    5*(m*(x^2+y^2+z^2+3*m^2)-2*x*y*z)^2 =
      20*(x^2-m^2)*(y^2-m^2)*(z^2-m^2)+64*m^6 := by
  dsimp only
  linear_combination (-256*(c+d-(a+b))) * he

private theorem reduce_ratio (y m : ℤ) (hm : 0 < m) (hy : m < y) :
    ∃ u v : ℤ, 0 < v ∧ v < u ∧ Int.gcd u v = 1 ∧ m*u = y*v := by
  obtain ⟨g,u,v,hg,hcop,h1,h2⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right y hm.ne')
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  rw [h1, h2] at hy
  rw [h2] at hm
  refine ⟨u,v,?_,(mul_lt_mul_iff_left₀ hg').mp hy,hcop,?_⟩
  · exact (mul_lt_mul_iff_left₀ hg').mp (by simpa using hm)
  · rw [h1,h2]
    ring

private theorem scale_norm {m x y z H S Z : ℤ} (hm : 0 < m)
    (hp : m^2*H = y*z*Z) (hs : m^2*S = (y^2+z^2)*Z^2)
    (he : 5*(m*(x^2+y^2+z^2+3*m^2)-2*x*y*z)^2 =
      20*(x^2-m^2)*(y^2-m^2)*(z^2-m^2)+64*m^6) :
    5*((x*Z)^2-2*H*(x*Z)*m+(S+3*Z^2)*m^2)^2 =
      20*(H^2-S+Z^2)*((x*Z)^2-(Z*m)^2)*m^2+64*(Z*m)^4 := by
  let A := (x*Z)^2-2*H*(x*Z)*m+(S+3*Z^2)*m^2
  let B := m*(x^2+y^2+z^2+3*m^2)-2*x*y*z
  have ha : m*A = Z^2*B := by
    unfold A B
    linear_combination (-2*x*Z)*hp + m*hs
  have hk : m^4*(H^2-S+Z^2) = (y^2-m^2)*(z^2-m^2)*Z^2 := by
    linear_combination (m^2*H+y*z*Z)*hp - m^2*hs
  apply mul_left_cancel₀ (pow_ne_zero 2 hm.ne')
  unfold A B at *
  linear_combination Z^4 * he +
    5*(m*((x*Z)^2-2*H*(x*Z)*m+(S+3*Z^2)*m^2)+
      Z^2*(m*(x^2+y^2+z^2+3*m^2)-2*x*y*z))*ha -
    20*((x*Z)^2-(Z*m)^2)*hk

/-- If the remaining coordinate in lowest terms is r/s, its norm
equation forces s² to divide 5. This is why the search is integral. -/
private theorem integral_coordinate {P m H S Z K : ℤ} (hm : 0 < m)
    (he : 5*(P^2-2*H*P*m+(S+3*Z^2)*m^2)^2 =
      20*K*(P^2-(Z*m)^2)*m^2+64*(Z*m)^4) :
    ∃ M : ℤ, P = M*m ∧ 5*(M^2-2*H*M+S+3*Z^2)^2 =
      20*K*(M^2-Z^2)+64*Z^4 := by
  obtain ⟨g,r,s,hg,hcop,hP,hM⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right P hm.ne')
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hsp : 0 < s := (mul_lt_mul_iff_left₀ hg').mp (by simpa [← hM] using hm)
  rw [hP,hM] at he
  let A := r^2-2*H*r*s+(S+3*Z^2)*s^2
  have hr : 5*A^2 = 20*K*(r^2-(Z*s)^2)*s^2+64*(Z*s)^4 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hg'.ne')
    unfold A
    linear_combination he
  have hc : IsCoprime A s := by
    have h := ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow_left (m := 2)).add_mul_right_left
      (-2*H*r + (S+3*Z^2)*s)
    rw [show A = r^2 + (-2*H*r + (S+3*Z^2)*s)*s by unfold A; ring]
    exact h
  have hd : s^2 ∣ 5 := by
    apply (hc.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right
    rw [hr]
    exact ⟨20*K*(r^2-(Z*s)^2)+64*Z^4*s^2, by ring⟩
  have hle := Int.le_of_dvd (by decide : (0:ℤ) < 5) hd
  have hs : s = 1 := by
    have h : s ≤ 2 := by nlinarith
    interval_cases s
    · rfl
    · norm_num at hd
  refine ⟨r, by rw [hP,hM,hs,one_mul], ?_⟩
  unfold A at hr
  rw [hs] at hr
  linear_combination hr

private theorem five_denominator {M H S K Z : ℤ}
    (he : 5*(M^2-2*H*M+S+3*Z^2)^2 = 20*K*(M^2-Z^2)+64*Z^4) : 5 ∣ Z := by
  have h5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  have hd : (5 : ℤ) ∣ 64*Z^4 :=
    ⟨(M^2-2*H*M+S+3*Z^2)^2-4*K*(M^2-Z^2), by linear_combination -he⟩
  exact h5.dvd_of_dvd_pow ((h5.dvd_or_dvd hd).resolve_left (by norm_num))

private theorem square_constant {Z k : ℤ} (hz : 0 < Z) (hk : 0 < k) :
    20*Z^2*(16*Z^2 - 5*k^2) ≠ 0 := by
  apply mul_ne_zero (by positivity)
  intro h
  have hq : (16 : ℚ)*Z^2 = 5*k^2 := by exact_mod_cast sub_eq_zero.mp h
  have hs : IsSquare ((5 : ℕ) : ℚ) := by
    refine ⟨4*(Z : ℚ)/k, ?_⟩
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
    linear_combination -hq
  obtain ⟨n, hn⟩ := Rat.isSquare_natCast_iff.mp hs
  have hle : n ≤ 2 := by nlinarith
  interval_cases n <;> norm_num at hn

private theorem constant_dvd {M H S Z : ℤ}
    (he : 5*(M^2-2*H*M+S+3*Z^2)^2 =
      20*(H^2-S+Z^2)*(M^2-Z^2)+64*Z^4) :
    M ∣ 5*S^2+10*S*Z^2+20*H^2*Z^2+Z^4 := by
  refine ⟨20*H*(S+3*Z^2)-(30*S+10*Z^2)*M+20*H*M^2-5*M^3, ?_⟩
  linear_combination he

private theorem shifted_product {M H S Z : ℤ}
    (he : 5*(M^2-2*H*M+S+3*Z^2)^2 =
      20*(H^2-S+Z^2)*(M^2-Z^2)+64*Z^4) :
    5*(M^2+S+3*Z^2)*(5*S-Z^2-M*(4*H-M)) =
      20*(S^2-H^2*Z^2) + 60*S*Z^2 - 16*Z^4 := by
  linear_combination he

private theorem search_bounds {M H S Z : ℤ} (hm : 0 < M) (hz : 0 < Z)
    (hs : Z^2 < S) (hp : H^2*Z^2 ≤ S^2)
    (he : 5*(M^2-2*H*M+S+3*Z^2)^2 =
      20*(H^2-S+Z^2)*(M^2-Z^2)+64*Z^4) :
    M < 4*H ∧ 0 < 5*S-Z^2-M*(4*H-M) := by
  have hs0 : 0 < S := lt_of_le_of_lt (sq_nonneg Z) hs
  have hb : 0 < 5*(M^2+S+3*Z^2) := by positivity
  constructor
  · have h : 0 < 5*(M^2+S+3*Z^2)*(M*(4*H-M)) := by
      rw [show 5*(M^2+S+3*Z^2)*(M*(4*H-M)) =
        5*(5*S-Z^2)*M^2 + (5*S^2+10*S*Z^2+20*H^2*Z^2+Z^4) by linear_combination -he]
      have h5 : 0 < 5*S-Z^2 := by omega
      positivity
    exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right h hb.le) hm.le)
  · apply pos_of_mul_pos_right _ hb.le
    rw [shifted_product he]
    have ht := mul_lt_mul_of_pos_right hs (sq_pos_of_pos hz)
    nlinarith only [hp, ht, pow_pos hz 4]

private theorem five_cast (a : ℤ) : (a : ZMod 5) = 0 ↔ 5 ∣ a :=
  ZMod.intCast_zmod_eq_zero_iff_dvd a 5

private theorem numerator_unit {u v : ℤ} (hc : Int.gcd u v = 1) (h : 5 ∣ v) :
    ¬ 5 ∣ u := by
  intro hu
  have e := Int.gcd_eq_gcd_ab u v
  rw [hc] at e
  have h1 := dvd_add (dvd_mul_of_dvd_left hu (Int.gcdA u v))
    (dvd_mul_of_dvd_left h (Int.gcdB u v))
  rw [← e] at h1
  norm_num at h1

private theorem one_unit_square {u v w t : ℤ} (hc : Int.gcd u v = 1)
    (hc' : Int.gcd w t = 1) (h5 : 5 ∣ v*t) (h : ¬(5 ∣ v ∧ 5 ∣ t)) :
    ∃ y : ZMod 5, y ≠ 0 ∧ (((u*t)^2+(w*v)^2 : ℤ) : ZMod 5) = y^2 := by
  have p : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  rcases p.dvd_or_dvd h5 with hv | ht
  · refine ⟨↑(u*t), mt (five_cast _).mp (fun he => ?_), ?_⟩
    · exact h ⟨hv, (p.dvd_or_dvd he).resolve_left (numerator_unit hc hv)⟩
    · push_cast
      simp [(five_cast _).mpr hv]
  · refine ⟨↑(w*v), mt (five_cast _).mp (fun he => ?_), ?_⟩
    · exact h ⟨(p.dvd_or_dvd he).resolve_left (numerator_unit hc' ht), ht⟩
    · push_cast
      simp [(five_cast _).mpr ht]

/-- With just one denominator divisible by five, the norm first forces
M = H mod 5. Substituting twice lifts 5 ∣ K to 25 ∣ K, then to 125 ∣ K. -/
private theorem lift_five {M H S Z : ℤ} (hz : 5 ∣ Z)
    (hy : ∃ y : ZMod 5, y ≠ 0 ∧ (S : ZMod 5) = y^2)
    (he : 5*(M^2-2*H*M+S+3*Z^2)^2 =
      20*(H^2-S+Z^2)*(M^2-Z^2)+64*Z^4) :
    125 ∣ H^2-S+Z^2 ∧ (625 ∣ H^2-S+Z^2 → 25 ∣ Z) := by
  let T := M^2-2*H*M+S+3*Z^2
  let K := H^2-S+Z^2
  let R := 4*(M^2-Z^2)
  obtain ⟨z, hz'⟩ := hz
  have ht : T^2 = R*K + 8000*z^4 := by
    unfold T R K
    rw [hz'] at he ⊢
    linarith only [he]
  have hz0 : (Z : ZMod 5) = 0 := (five_cast _).mpr ⟨z,hz'⟩
  obtain ⟨y,hy0,hy2⟩ := hy
  have core : ∀ m h u : ZMod 5, u ≠ 0 →
      (m^2-2*h*m+u^2)^2 = 4*(h^2-u^2)*m^2 → m=h ∧ m≠0 ∧ h^2=u^2 := by decide
  have hv := congrArg (fun a : ℤ => (a : ZMod 5)) ht
  dsimp only [T,R,K] at hv
  push_cast at hv
  rw [hz0,hy2,show (8000 : ZMod 5) = 0 by decide] at hv
  obtain ⟨hm,hm0,hq⟩ := core M H y hy0 (by linear_combination hv)
  have p : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hR : ¬5 ∣ R := by
    rw [← five_cast]
    unfold R
    push_cast
    rw [hz0, zero_pow (by decide), sub_zero]
    exact mul_ne_zero (by decide) (pow_ne_zero 2 hm0)
  have hT5 : 5 ∣ T := by
    rw [← five_cast]
    unfold T
    push_cast
    rw [hz0, hy2, hm, ← hq]
    ring
  have hK25 : 25 ∣ K := by
    have hT2 : (25:ℤ) ∣ T^2 := pow_dvd_pow_of_dvd hT5 2
    rw [ht] at hT2
    exact p.pow_dvd_of_dvd_mul_left 2 hR
      ((dvd_add_left (dvd_mul_of_dvd_left (by norm_num : (25:ℤ) ∣ 8000) (z^4))).mp hT2)
  have hT25 : 25 ∣ T := by
    have hm5 : 5 ∣ M-H := by rw [← five_cast, Int.cast_sub, hm, sub_self]
    rw [show T = (M-H)^2-K+4*Z^2 by unfold T K; ring]
    exact dvd_add (dvd_sub (pow_dvd_pow_of_dvd hm5 2) hK25)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (show 5 ∣ Z from ⟨z,hz'⟩) 2) _)
  have hT2 : 625 ∣ T^2 := pow_dvd_pow_of_dvd hT25 2
  rw [ht] at hT2
  constructor
  · apply p.pow_dvd_of_dvd_mul_left 3 hR
    exact (dvd_add_left (dvd_mul_of_dvd_left (by norm_num : (125:ℤ) ∣ 8000) (z^4))).mp
      (dvd_trans (by norm_num : (125:ℤ) ∣ 625) hT2)
  · intro hK
    obtain ⟨b,hb⟩ := (dvd_add_right (dvd_mul_of_dvd_right hK R)).mp hT2
    have hd : 5 ∣ 64*z^4 := ⟨b, by linarith only [hb]⟩
    have h5z : 5 ∣ z := p.dvd_of_dvd_pow ((p.dvd_or_dvd hd).resolve_left (by norm_num))
    rw [hz']
    exact mul_dvd_mul_left 5 h5z

private theorem sieve {u v w t M : ℤ}
    (hc : Int.gcd u v = 1) (hc' : Int.gcd w t = 1)
    (h5 : 5 ∣ v*t)
    (he : let Z := v*t
          let H := u*w
          let S := (u*t)^2+(w*v)^2
          5*(M^2-2*H*M+S+3*Z^2)^2 =
            20*(H^2-S+Z^2)*(M^2-Z^2)+64*Z^4) :
    (5 ∣ v ∧ 5 ∣ t) ∨
      (125 ∣ (u^2-v^2)*(w^2-t^2) ∧ (625 ∣ (u^2-v^2)*(w^2-t^2) → 25 ∣ v*t)) := by
  by_cases h : 5 ∣ v ∧ 5 ∣ t
  · exact Or.inl h
  · right
    rw [show (u^2-v^2)*(w^2-t^2) = (u*w)^2-((u*t)^2+(w*v)^2)+(v*t)^2 by ring]
    exact lift_five (M := M) h5 (one_unit_square hc hc' h5 h) he

private theorem square_lift {k : ℤ} (h : 125 ∣ k^2) : 625 ∣ k^2 := by
  have p : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  obtain ⟨r,hr⟩ := p.dvd_of_dvd_pow (dvd_trans (by norm_num : (5:ℤ) ∣ 125) h)
  obtain ⟨s,hs⟩ := h
  rw [hr] at hs
  have hh : 5 ∣ r^2 := ⟨s, by linarith only [hs]⟩
  obtain ⟨l,hl⟩ := p.dvd_of_dvd_pow hh
  exact ⟨l^2, by rw [hr,hl]; ring⟩

private theorem divisor_test (h1 : H1) (h2 : H2) {u v w t M : ℤ}
    (hv : 0 < v) (hu : v < u) (ht : 0 < t) (hw : u*t < w*v)
    (hcop : Int.gcd u v = 1) (hcop' : Int.gcd w t = 1)
    (hl : u*t+w*v+v*t ≤ M)
    (he : let Z := v*t
          let H := u*w
          let S := (u*t)^2+(w*v)^2
          5*(M^2-2*H*M+S+3*Z^2)^2 =
            20*(H^2-S+Z^2)*(M^2-Z^2)+64*Z^4) : False := by
  let Z := v*t
  let H := u*w
  let S := (u*t)^2+(w*v)^2
  change 5*(M^2-2*H*M+S+3*Z^2)^2 =
    20*(H^2-S+Z^2)*(M^2-Z^2)+64*Z^4 at he
  change u*t+w*v+Z ≤ M at hl
  have hz : 0 < Z := mul_pos hv ht
  have hzu : Z < u*t := mul_lt_mul_of_pos_right hu ht
  have hm : 0 < M := by omega
  have hu' : 0 < u := by omega
  have hw' : 0 < w := pos_of_mul_pos_left (by omega : 0 < w*v) hv.le
  have hh : 0 < H := mul_pos hu' hw'
  have hs : Z^2 < S := by
    unfold S
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hzu hz.le (by decide))
      (le_add_of_nonneg_right (sq_nonneg _))
  have hp : H^2*Z^2 ≤ S^2 := by
    unfold H Z S
    nlinarith only [sq_nonneg ((u*t)^2), sq_nonneg ((w*v)^2), sq_nonneg (u*t*w*v)]
  have hK : (u^2-v^2)*(w^2-t^2) = H^2-S+Z^2 := by unfold H S Z; ring
  have h5 := five_denominator he
  have hlocal := sieve (M := M) hcop hcop' h5 he
  obtain ⟨hM, hA⟩ := search_bounds hm hz hs hp he
  by_cases hk : ∃ k : ℤ, 0 < k ∧ k^2 = (u^2-v^2)*(w^2-t^2)
  · obtain ⟨k, hk, hk2⟩ := hk
    let T := M^2-2*H*M+S+3*Z^2
    let r := 5*T-10*k*M
    let s := 5*T+10*k*M
    have ht2 : 5*T^2 = 20*k^2*(M^2-Z^2)+64*Z^4 := by
      rw [hk2, hK]
      exact he
    have hrs : r*s = 20*Z^2*(16*Z^2-5*k^2) := by
      unfold r s
      linear_combination 5*ht2
    have hgap : s-r = 20*k*M := by unfold r s; ring
    have hstrong : 25 ∣ v*t ∧ ((5 ∣ v ∧ 5 ∣ t) ∨ 625 ∣ k^2) := by
      rcases hlocal with h | ⟨h125, hc⟩
      · exact ⟨mul_dvd_mul h.1 h.2, Or.inl h⟩
      · rw [← hk2] at h125 hc
        have h625 := square_lift h125
        exact ⟨hc h625, Or.inr h625⟩
    apply h1 u v w t hv hu ht hw hcop hcop' hstrong.1 k hk hk2 hstrong.2 r s hrs
    · rw [hrs]
      exact square_constant hz hk
    · exact ⟨M, hgap⟩
    · rw [hgap]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    · rw [hgap]
      change 20*k*M < 80*k*H
      linarith only [mul_lt_mul_of_pos_left hM (by positivity : 0 < 20*k)]
    · change (s-r)^2 - 40*k*H*(s-r) + 400*k^2*(S+3*Z^2) = 40*k^2*(r+s)
      unfold r s T
      ring
  · let B := M^2+S+3*Z^2
    let A := 5*S-Z^2-M*(4*H-M)
    let D := B-A+4*(S-Z^2)
    have hb : 0 < B := by unfold B S; positivity
    have hd : D = 4*H*M := by unfold D B A; ring
    apply h2 u v w t hv hu ht hw hcop hcop' h5 hlocal hk B A hb hA (shifted_product he)
    · exact ⟨M, hd⟩
    · change D ∣ 4*H*(5*S^2+10*S*Z^2+20*H^2*Z^2+Z^4)
      rw [hd]
      exact mul_dvd_mul_left _ (constant_dvd he)
    · change 4*H*(u*t+w*v+Z) ≤ D
      rw [hd]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    · change D < 16*H^2
      rw [hd]
      linarith only [mul_lt_mul_of_pos_left hM (by positivity : 0 < 4*H)]
    · change D^2 = 16*H^2*(B-S-3*Z^2)
      rw [hd]
      unfold B
      ring

private theorem no_ordered (h1 : H1) (h2 : H2) {a b c d : ℤ}
    (ha : 0 ≤ a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (he : a^5+b^5 = c^5+d^5) : False := by
  let m := c+d-(a+b)
  let x := a+b+c+d
  let y := b+c-a-d
  let z := b+d-a-c
  have hm : 0 < m := defect_pos ha hac hcd hdb he
  have hy : m < y := by unfold m y; omega
  have hz : y < z := by unfold y z; omega
  have hx : y+z+m ≤ x := by unfold x y z m; omega
  obtain ⟨u,v,hv,hu,hcop,huv⟩ := reduce_ratio y m hm hy
  obtain ⟨w,t,ht,_,hcop',hwt⟩ := reduce_ratio z m hm (hy.trans hz)
  let Z := v*t
  let H := u*w
  let S := (u*t)^2+(w*v)^2
  have hZ : 0 < Z := mul_pos hv ht
  have hU : m*(u*t) = y*Z := by unfold Z; linear_combination t*huv
  have hV : m*(w*v) = z*Z := by unfold Z; linear_combination v*hwt
  have hw : u*t < w*v := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    rw [hU, hV]
    exact mul_lt_mul_of_pos_right hz hZ
  have hp : m^2*H = y*z*Z := by
    unfold H Z
    linear_combination (m*w)*huv + (y*v)*hwt
  have hs : m^2*S = (y^2+z^2)*Z^2 := by
    unfold S
    linear_combination (m*(u*t)+y*Z)*hU + (m*(w*v)+z*Z)*hV
  have hn : 5*(m*(x^2+y^2+z^2+3*m^2)-2*x*y*z)^2 =
      20*(x^2-m^2)*(y^2-m^2)*(z^2-m^2)+64*m^6 := symmetric_norm he
  obtain ⟨M, hM, hnorm⟩ := integral_coordinate hm (scale_norm hm hp hs hn)
  have hl : u*t+w*v+Z ≤ M := by
    apply (mul_le_mul_iff_right₀ hm).mp
    rw [mul_add, mul_add, hU, hV, mul_comm m M, ← hM, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right hx hZ.le
  exact divisor_test h1 h2 hv hu ht hw hcop hcop' hl hnorm

private theorem no_nested (h1 : H1) (h2 : H2) {a b c d : ℕ}
    (hac : a < c) (hcd : c < d) (he : a^5+b^5 = c^5+d^5) : False := by
  have hdb : d < b := by
    by_contra! hb
    have hlt := Nat.pow_lt_pow_left hac (by decide : 5 ≠ 0)
    have hle := Nat.pow_le_pow_left hb 5
    omega
  exact no_ordered (a := (a:ℤ)) (b := (b:ℤ)) (c := (c:ℤ)) (d := (d:ℤ))
    h1 h2 (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast he)

theorem main : H1 → H2 → type_of% @Erdos324.erdos_324.variants.quintic := by
  intro h1 h2
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  change a < b at hab
  change c < d at hcd
  change a^5+b^5 = c^5+d^5 at he
  rcases lt_trichotomy a c with h | h | h
  · exact (no_nested h1 h2 h hcd he).elim
  · subst c
    have hbd : b = d := Nat.pow_left_injective (by decide : 5 ≠ 0) (Nat.add_left_cancel he)
    rw [hbd]
  · exact (no_nested h1 h2 h hab he.symm).elim

end OMA.R_Erdos324_erdos_324_variants_quintic_R3
