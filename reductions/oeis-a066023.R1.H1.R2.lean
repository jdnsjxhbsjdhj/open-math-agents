import OMAReductions.R_oeis_a066023_R1

/-!
Integral shifted slopes for A066023. Credit @Geespe.

Write x = (m+1)/(n+1), y = x-1, z = x+n-1, w = n^2-n+1-x.
The four positive differences come from labels zero through three in
the merged R1 and the shifted witnesses in LittleMimir's reduction.
The exceptional prime seven is retained even when it divides n+1.

The three smaller problems concern a single cubic equation, the product
of all four differences, and a divisor of a cubic in m, respectively.
-/

namespace OMA.R_oeis_a066023_R1_H1_R2

/-- Every divisor of the part of Phi away from seven is one modulo seven. -/
theorem divisor_residue {n : ℤ} {q : ℕ}
    (hq : (q:ℤ) ∣ ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1)) (h7 : ¬ 7 ∣ q) (b : ℕ) (hb : b ∣ q) :
    b % 7 = 1 := by
  have res : ∀ a : ℕ, a ∣ q → a ≡ 1 [MOD 7] := by
    intro a
    induction a using Nat.recOnMul with
    | zero => intro h; exact False.elim (h7 (dvd_trans (dvd_zero 7) h))
    | one => intro _; exact Nat.ModEq.refl _
    | prime p hp =>
      intro h
      have hp7 : p ≠ 7 := by rintro rfl; exact h7 h
      have hd : (p:ℤ) ∣ ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1) := dvd_trans (Int.ofNat_dvd.mpr h) hq
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
      push_cast at hz
      let : Fact p.Prime := ⟨hp⟩
      let : Fact (Nat.Prime 7) := ⟨by decide⟩
      have hu : (-(n : ZMod p))^7 = 1 := by
        linear_combination -((n : ZMod p)+1)*hz
      have he : -(n : ZMod p) ≠ 1 := by
        intro e
        have e' : (n : ZMod p) = -1 := by linear_combination -e
        rw [e'] at hz
        have hh : (7 : ZMod p) = 0 := by linear_combination hz
        have hpd := (ZMod.natCast_eq_zero_iff 7 p).mp (by simpa using hh)
        exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hpd).elim hp.ne_one hp7
      have hnz : -(n : ZMod p) ≠ 0 := by
        intro e
        rw [e] at hu
        simp at hu
      have ho := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
      rw [orderOf_eq_prime hu he] at ho
      exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr ho).symm
    | mul a b ha hb' =>
      intro h
      have ea := ha (dvd_trans (dvd_mul_right _ _) h)
      have eb := hb' (dvd_trans (dvd_mul_left _ _) h)
      simpa only [one_mul] using ea.mul eb
  exact res b hb

lemma seven_part {n f : ℕ} (hf : (f:ℤ) = ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1)) (h7 : 7 ∣ f) :
    7 ∣ n+1 ∧ ∃ q : ℕ, f = 7*q ∧ ¬ 7 ∣ q := by
  have hn : 7 ∣ n+1 := by
    have he : ((n : ℤ)+1)*f = (n : ℤ)^7+1 := by rw [hf]; ring
    have h0 : (f : ZMod 7) = 0 := (ZMod.natCast_eq_zero_iff _ 7).mpr h7
    have e := congrArg (fun z : ℤ => (z : ZMod 7)) he
    push_cast at e
    rw [h0, mul_zero] at e
    have hpow : ∀ a : ZMod 7, a^7 = a := by decide
    rw [hpow] at e
    exact (ZMod.natCast_eq_zero_iff _ 7).mp (by push_cast; exact e.symm)
  obtain ⟨q, eq⟩ := h7
  refine ⟨hn, q, eq, ?_⟩
  obtain ⟨u, eu⟩ := hn
  have ex : (n:ℤ) = 7*u-1 := by omega
  rw [eq, ex] at hf
  push_cast at hf
  have hq : (q:ℤ) = 1+7*(7^4*(u:ℤ)^6-7^4*u^5+3*7^3*u^4-5*7^2*u^3+5*7*u^2-3*u) := by
    apply mul_left_cancel₀ (show (7:ℤ) ≠ 0 by decide)
    linear_combination hf
  intro h
  obtain ⟨v, ev⟩ := h
  rw [ev] at hq
  push_cast at hq
  omega

/-- Split off the small factors of a triple, keeping their product exact. -/
lemma split_triple {q k x y z : ℕ} (hk : 0 < k) (hl : k < 7)
    (h : x*y*z = k*q) (res : ∀ b : ℕ, b ∣ q → b % 7 = 1) :
    0 < x%7 ∧ 0 < y%7 ∧ 0 < z%7 ∧ (x%7)*(y%7)*(z%7) = k := by
  have q0 : 0 < q := by
    by_contra! he
    have := res q (dvd_refl _)
    omega
  have x0 : 0 < x := by
    by_contra! he
    have := Nat.mul_pos hk q0
    rw [show x = 0 by omega, zero_mul, zero_mul] at h
    omega
  have y0 : 0 < y := by
    by_contra! he
    have := Nat.mul_pos hk q0
    rw [show y = 0 by omega, mul_zero, zero_mul] at h
    omega
  have hx : x ∣ k*q := ⟨y*z, by rw [← h, mul_assoc]⟩
  obtain ⟨a, u, ha, hu, ax⟩ := Nat.dvd_mul.mp hx
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hu
  have h1 : y*z = r*s := by
    apply Nat.eq_of_mul_eq_mul_left x0
    rw [← mul_assoc, h, hr, hs, ← ax]
    ring
  have hy : y ∣ r*s := ⟨z, h1.symm⟩
  obtain ⟨b, v, hb, hv, by'⟩ := Nat.dvd_mul.mp hy
  obtain ⟨c, hc⟩ := hb
  obtain ⟨w, hw⟩ := hv
  have cz : c*w = z := by
    apply Nat.eq_of_mul_eq_mul_left y0
    rw [h1, hc, hw, ← by']
    ring
  have abc : a*b*c = k := by rw [hr, hc]; ring
  have pa : 0 < a ∧ 0 < b ∧ 0 < c := by
    have p : 0 < a*b*c := by omega
    have ab := Nat.pos_of_mul_pos_right p
    exact ⟨Nat.pos_of_mul_pos_right ab, Nat.pos_of_mul_pos_left ab, Nat.pos_of_mul_pos_left p⟩
  have la := Nat.le_of_dvd hk (show a ∣ k from ⟨r, hr⟩)
  have lb := Nat.le_of_dvd hk (show b ∣ k from ⟨a*c, by rw [← abc]; ring⟩)
  have lc := Nat.le_of_dvd hk (show c ∣ k from ⟨a*b, by rw [← abc]; ring⟩)
  have ru := res u ⟨s,hs⟩
  have rv := res v ⟨u*w, by rw [hs,hw]; ring⟩
  have rw' := res w ⟨u*v, by rw [hs,hw]; ring⟩
  have ex : x%7 = a := by
    rw [← ax, Nat.mul_mod, ru, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have ey : y%7 = b := by
    rw [← by', Nat.mul_mod, rv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have ez : z%7 = c := by
    rw [← cz, Nat.mul_mod, rw', mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [ex, ey, ez]
  exact ⟨pa.1,pa.2.1,pa.2.2,abc⟩

lemma small_product {n f x y z : ℕ} (hf : (f:ℤ) = ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1))
    (pos : 0 < x*y*z) (lt : x*y*z < f) (hd : f ∣ 7*(x*y*z)) :
    7 ∣ n+1 ∧ 0 < x%7 ∧ 0 < y%7 ∧ 0 < z%7 ∧
    (x%7)*(y%7)*(z%7) < 7 ∧ 7*(x*y*z) = (x%7)*(y%7)*(z%7)*f := by
  have h7 : 7 ∣ f := by
    by_contra h
    have hc := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h).symm
    exact lt.not_ge (Nat.le_of_dvd pos (hc.dvd_of_dvd_mul_left hd))
  obtain ⟨hn, q, eq, hq⟩ := seven_part hf h7
  have hdiv : q ∣ x*y*z := by
    rw [eq] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) hd
  obtain ⟨k,hk⟩ := hdiv
  have he : x*y*z = k*q := by rw [hk, mul_comm]
  have pk : 0 < k := Nat.pos_of_mul_pos_right (he ▸ pos : 0 < k*q)
  have lk : k < 7 := by
    rw [he,eq] at lt
    exact Nat.lt_of_mul_lt_mul_right lt
  have hres := divisor_residue (n := (n:ℤ)) (q := q)
    (by rw [← hf]; exact Int.ofNat_dvd.mpr ⟨7, by rw [eq, mul_comm]⟩) hq
  obtain ⟨px,py,pz,ek⟩ := split_triple pk lk he hres
  refine ⟨hn,px,py,pz,by omega,?_⟩
  rw [ek, he, eq]
  ring


lemma size {n f x w : ℕ} (hn : 1 < n) (hf : (f:ℤ) = ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1))
    (he : x+w+n = n^2+1) : (x+w)^2*n^2 < f := by
  zify at hn he ⊢
  have h : (x:ℤ)+w = (n:ℤ)^2-n+1 := by linarith
  rw [h, hf]
  have hp : 0 ≤ (n:ℤ)-2 := by omega
  have : 0 < ((n:ℤ)-2)^5+8*((n:ℤ)-2)^4+25*((n:ℤ)-2)^3+
      38*((n:ℤ)-2)^2+27*((n:ℤ)-2)+7 := by positivity
  linarith only [this]

lemma with_three {n f x y w : ℕ} (hf : (f:ℤ) = ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1))
    (hpos : 0 < x*y*w) (hsmall : 4*(x*y*w) < f)
    (diff : 7 ∣ n+1 → x%7 ≠ y%7) : ¬ f ∣ 7*(x*y*w) := by
  intro hd
  obtain ⟨h7,hx,hy,hw,_,e⟩ := small_product hf hpos (by omega) hd
  have hxy : 2 ≤ (x%7)*(y%7) := by
    have := diff h7
    rcases lt_or_gt_of_ne this with h | h
    · exact le_trans (by decide : 2 ≤ 1*2) (Nat.mul_le_mul hx (by omega))
    · exact le_trans (by decide : 2 ≤ 2*1) (Nat.mul_le_mul (by omega) hy)
  have hh := Nat.mul_le_mul hxy hw
  have h2 := Nat.mul_le_mul_right f hh
  omega

/-- The four positive magnitudes of the slope differences are
x = T, y = T-1, z = T+n-1, w = n^2-n+1-T.  The divisibility hypotheses
allow the exceptional factor 7 in the cyclotomic value. -/
theorem low_triple {n f x y z w : ℕ} (hn : 1 < n) (hf : (f:ℤ) = ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1))
    (hy : 0 < y) (hw : 0 < w) (hx : x = y+1) (hz : z = y+n)
    (he : x+w+n = n^2+1)
    (hd : f ∣ 7*(x*y*z) ∨ f ∣ 7*(x*y*w) ∨ f ∣ 7*(x*z*w) ∨ f ∣ 7*(y*z*w)) :
    7 ∣ n+1 ∧ x%7 = 3 ∧ y%7 = 2 ∧ z%7 = 1 ∧ 7*(x*y*z) = 6*f ∧
    ¬ f ∣ 7*(x*y*w) ∧ ¬ f ∣ 7*(x*z*w) ∧ ¬ f ∣ 7*(y*z*w) := by
  have hbound := size hn hf he
  have xl : 0 < x := by omega
  have zl : 0 < z := by omega
  have zz : z ≤ n^2 := by omega
  have xx : x ≤ z := by omega
  have yx : y ≤ x := by omega
  have ss : 4*(x*z*w) < f := by
    have h : 4*(x*w) ≤ (x+w)^2 := by
      zify
      nlinarith [sq_nonneg ((x:ℤ)-w)]
    calc
      4*(x*z*w) = 4*(x*w)*z := by ring
      _ ≤ (x+w)^2*n^2 := Nat.mul_le_mul h zz
      _ < f := hbound
  have s1 : 4*(x*y*w) < f := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (yx.trans xx)))) ss
  have s2 : 4*(y*z*w) < f := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ yx))) ss
  have e1 := with_three hf (by positivity) s1 (by intro _; omega)
  have e2 := with_three hf (by positivity) ss (by intro h; omega)
  have e3 := with_three hf (by positivity) s2 (by intro h; omega)
  have h0 := hd.resolve_right (fun h => h.elim e1 (fun h' => h'.elim e2 e3))
  have sm : x*y*z < f := by
    rw [pow_two] at hbound
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) zz) hbound
  obtain ⟨h7,ax,ay,az,lt,ek⟩ := small_product hf (by positivity) sm h0
  have order : x%7 = y%7+1 ∧ y%7 = z%7+1 := by omega
  have eq : z%7 = 1 := by
    by_contra! h
    have b := Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ x%7 by omega)
      (show 3 ≤ y%7 by omega)) (show 2 ≤ z%7 by omega)
    omega
  have ex : x%7 = 3 := by omega
  have ey : y%7 = 2 := by omega
  rw [ex,ey,eq] at ek
  exact ⟨h7,ex,ey,eq,ek,e1,e2,e3⟩


/-- A divisor of n+1 on which the linear solution T=3 occurs
also yields a congruence modulo its square. -/
theorem lift_linear {n t a : ℤ} (h7 : 7 ∣ n+1)
    (he : 7*(t*(t-1)*(t+n-1)) = 6*((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1))
    (ha : a ∣ n+1) (ht : a ∣ t-3) :
    a^2 ∣ 11*(t-3)+24*(n+1) := by
  obtain ⟨w,hw⟩ := h7
  obtain ⟨v,hv⟩ := ha
  obtain ⟨r,hr⟩ := ht
  let P := 6*(n+1)^3*w-6*(n+1)^3+18*(n+1)^2-30*(n+1)+30
  have H : 11*(t-3)+24*(n+1) =
      (n+1)^2*P-5*(t-3)*(n+1)-(t-3)^2*(n+t+4) := by
    apply mul_left_cancel₀ (show (7:ℤ) ≠ 0 by decide)
    unfold P
    linear_combination he + 6*(n+1)^5*hw
  refine ⟨v^2*P-5*r*v-r^2*(n+t+4), ?_⟩
  rw [H, hv, hr]
  ring

lemma estimate {n t : ℤ} (hn : 10 ≤ n) (ht : 1 < t)
    (hu : t+n ≤ n^2) (he : 7*(t*(t-1)*(t+n-1)) = 6*((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1)) :
    10*(n+1)^2 < 11*(t-3)+24*(n+1) ∧ 11*(t-3)+24*(n+1) < 11*(n+1)^2 := by
  refine ⟨?_, by linarith⟩
  let U := 10*n^2-4*n+19
  have gap : 7*U*(U-11)*(U+11*(n-1)) < 6*11^3*((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1) := by
    have h0 : 0 ≤ n-10 := by omega
    have h : 0 < 986*(n-10)^6+51874*(n-10)^5+1100986*(n-10)^4+
        11875480*(n-10)^3+66499422*(n-10)^2+169179054*(n-10)+108867814 := by
      positivity
    unfold U
    linarith only [h]
  by_contra! h
  have le : 11*t ≤ U := by unfold U; linarith
  have h1 : 7*(11*t)*(11*(t-1))*(11*(t+n-1)) ≤ 7*U*(U-11)*(U+11*(n-1)) := by
    have pU : 0 < U := by linarith
    have pV : 0 < U-11 := by linarith
    have pW : 0 < t+n-1 := by linarith
    gcongr <;> linarith
  linarith only [gap,h1,he]

/-- The entire modulus cannot be on the linear branch. -/
theorem exclude_linear {n t : ℤ} (hn : 1 < n) (ht : 1 < t) (hu : t+n ≤ n^2)
    (h7 : 7 ∣ n+1) (he : 7*(t*(t-1)*(t+n-1)) = 6*((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1)) :
    ¬ n+1 ∣ t-3 := by
  intro hd
  by_cases hl : 10 ≤ n
  · obtain ⟨r,hr⟩ := lift_linear h7 he (dvd_refl _) hd
    obtain ⟨h1,h2⟩ := estimate hl ht hu he
    rw [hr] at h1 h2
    have hp : 0 < (n+1)^2 := by positivity
    have l : 10 < r := lt_of_mul_lt_mul_left (by linarith only [h1] :
      (n+1)^2*10 < (n+1)^2*r) hp.le
    have u : r < 11 := lt_of_mul_lt_mul_left (by linarith only [h2] :
      (n+1)^2*r < (n+1)^2*11) hp.le
    omega
  · have e : n = 6 := by omega
    subst n
    have s : t = 3 ∨ t = 10 ∨ t = 17 ∨ t = 24 := by omega
    rcases s with e | e | e | e <;> subst t <;> norm_num at he


set_option maxHeartbeats 1800000 in
lemma factor_cubic (n m : ℤ) :
    m^6-m^5+m^4-m^3+m^2-m+1 =
    (n^6-n^5+n^4-n^3+n^2-n+1) *
      (1-(m-n)*(n^4+n^2+1)+(m-n)*(m+n^2)*(n^6+n^4-n^3+n^2+1)) +
    (m-n)*(m+n^2)*(m-n^3)*(m^3 + m^2*(n^3-n^2+n-1) + m*(n^6-n^5+2*n^4-2*n^3+2*n^2-n+1) +
      n^9-n^8+2*n^7-3*n^6+3*n^5-3*n^4+3*n^3-2*n^2+n-1) := by
  ring

lemma four_dvd {n t f : ℤ}
    (hf : f = n^6-n^5+n^4-n^3+n^2-n+1)
    (hd : f ∣ t*(((n+1)*t-1)^6-((n+1)*t-1)^5+((n+1)*t-1)^4-
        ((n+1)*t-1)^3+((n+1)*t-1)^2-((n+1)*t-1)+1)) :
    let m := (n+1)*t-1
    f ∣ 7*(t*(t-1)*(t+n-1)*(n^2-n+1-t))*(m^3 + m^2*(n^3-n^2+n-1) + m*(n^6-n^5+2*n^4-2*n^3+2*n^2-n+1) +
      n^9-n^8+2*n^7-3*n^6+3*n^5-3*n^4+3*n^3-2*n^2+n-1) := by
  let m := (n+1)*t-1
  let P := (m^3 + m^2*(n^3-n^2+n-1) + m*(n^6-n^5+2*n^4-2*n^3+2*n^2-n+1) +
      n^9-n^8+2*n^7-3*n^6+3*n^5-3*n^4+3*n^3-2*n^2+n-1)
  let V := t*(t-1)*(t+n-1)*(n^2-n+1-t)
  change f ∣ 7*V*P
  have h : f ∣ t*((m-n)*(m+n^2)*(m-n^3)*P) := by
    change f ∣ t*(m^6-m^5+m^4-m^3+m^2-m+1) at hd
    rw [factor_cubic, ← hf, mul_add] at hd
    have hleft : f ∣ t*(f*(1-(m-n)*(n^4+n^2+1)+
        (m-n)*(m+n^2)*(n^6+n^4-n^3+n^2+1))) :=
      dvd_mul_of_dvd_right (dvd_mul_right f _) t
    simpa only [add_sub_cancel_left] using dvd_sub hd hleft
  have he : t*((m-n)*(m+n^2)*(m-n^3)*P) = -((n+1)^3*(V*P)) := by
    unfold V
    have em : m = (n+1)*t-1 := rfl
    rw [em]
    ring
  rw [he, dvd_neg] at h
  have bez : 7 = (1+3*(n+1)+4*(n+1)^2)*f -
      (4*n^5-5*n^4+4*n^3-2*n^2+1)*(n+1)^3 := by rw [hf]; ring
  rw [mul_assoc, bez, sub_mul, mul_assoc (4*n^5-5*n^4+4*n^3-2*n^2+1)]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left f _) _) (dvd_mul_of_dvd_right h _)

/-- The only surviving low triple satisfies a genus four equation.
The full linear congruence branch is already excluded. -/
def H1 : Prop :=
  ∀ n t : ℤ, 1 < n → 1 < t → t+n ≤ n^2 → 7 ∣ n+1 → t%7 = 3 →
    ¬ n+1 ∣ t-3 →
    7*(t*(t-1)*(t+n-1)) ≠ 6*(n^6-n^5+n^4-n^3+n^2-n+1)

/-- All four low differences are needed. -/
def H2 : Prop :=
  ∀ (n x y z w f : ℕ), 1 < n → 0 < y → 0 < w → x = y+1 → z = y+n →
    x+w+n = n^2+1 → (f:ℤ) = (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1 →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ (f:ℤ) → (p:ℤ)^e < 2*(n:ℤ)^4) →
    ¬ f ∣ 7*(x*y*z) → ¬ f ∣ 7*(x*y*w) → ¬ f ∣ 7*(x*z*w) → ¬ f ∣ 7*(y*z*w) →
    ¬ f ∣ 7*(x*y*z*w)

/-- After the low differences have been removed a nontrivial factor
of the cyclotomic value must divide the explicit cubic. -/
def H3 : Prop :=
  ∀ (n x y z w f : ℕ), 1 < n → 0 < y → 0 < w → x = y+1 → z = y+n →
    x+w+n = n^2+1 → (f:ℤ) = (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1 →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ (f:ℤ) → (p:ℤ)^e < 2*(n:ℤ)^4) →
    ¬ f ∣ 7*(x*y*z) → ¬ f ∣ 7*(x*y*w) → ¬ f ∣ 7*(x*z*w) → ¬ f ∣ 7*(y*z*w) →
    ¬ f ∣ 7*(x*y*z*w) →
    ∀ d r : ℕ, d*r = f → d ∣ 7*(x*y*z*w) → 1 < r →
    let m : ℤ := ((n:ℤ)+1)*x-1
    let n : ℤ := n
    ¬ (r:ℤ) ∣ (m^3 + m^2*(n^3-n^2+n-1) + m*(n^6-n^5+2*n^4-2*n^3+2*n^2-n+1) +
      n^9-n^8+2*n^7-3*n^6+3*n^5-3*n^4+3*n^3-2*n^2+n-1)

section

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R1.H1 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a066023_R1.H1
  dsimp only
  intro n x hn hp hx hu hd
  have ht : x+n ≤ n^2 := by
    have hh : (n+1)*(x+n) < (n+1)*(n^2+1) := by nlinarith only [hu]
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hh)
  let y := x-1
  let z := y+n
  let w := n^2+1-(x+n)
  have hy : 0 < y := by unfold y; omega
  have hw : 0 < w := by unfold w; omega
  have ex : x = y+1 := by unfold y; omega
  have ew : x+w+n = n^2+1 := by unfold w; omega
  have pos : 0 < (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1 := by
    have val : ((n:ℤ)+1)*((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1) = (n:ℤ)^7+1 := by ring
    exact pos_of_mul_pos_right (val.symm ▸ (by positivity : 0 < (n:ℤ)^7+1)) (by positivity)
  let f := ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1).toNat
  have hf : (f:ℤ) = (n:ℤ)^6-n^5+n^4-n^3+n^2-n+1 := Int.toNat_of_nonneg pos.le
  have pf : 0 < f := by omega
  have hp' : ∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ (f:ℤ) → (p:ℤ)^e < 2*(n:ℤ)^4 := by
    rw [hf]; exact hp
  have ey : (y:ℤ) = (x:ℤ)-1 := by omega
  have ez : (z:ℤ) = (x:ℤ)+n-1 := by unfold z; omega
  have ew' : (w:ℤ) = (n:ℤ)^2-n+1-x := by zify at ew; linarith
  by_cases low : f ∣ 7*(x*y*z) ∨ f ∣ 7*(x*y*w) ∨ f ∣ 7*(x*z*w) ∨ f ∣ 7*(y*z*w)
  · obtain ⟨h7,tx,_,_,eq,_⟩ := low_triple hn hf hy hw ex rfl ew low
    have hn' : 1 < (n:ℤ) := by omega
    have hx' : 1 < (x:ℤ) := by omega
    have ht' : (x:ℤ)+n ≤ (n:ℤ)^2 := by exact_mod_cast ht
    have h7' : (7:ℤ) ∣ (n:ℤ)+1 := by omega
    zify at eq
    rw [ey, show (x:ℤ)-1+n = (x:ℤ)+n-1 by ring, hf] at eq
    exact h1 n x hn' hx' ht' h7' (by omega) (exclude_linear hn' hx' ht' h7' eq) eq
  push Not at low
  obtain ⟨a,b,c,e⟩ := low
  have hno := h2 n x y z w f hn hy hw ex rfl ew hf hp' a b c e
  let m : ℤ := ((n:ℤ)+1)*x-1
  let P := (m^3 + m^2*((n:ℤ)^3-(n:ℤ)^2+n-1) + m*((n:ℤ)^6-(n:ℤ)^5+2*(n:ℤ)^4-2*(n:ℤ)^3+2*(n:ℤ)^2-n+1) +
      (n:ℤ)^9-(n:ℤ)^8+2*(n:ℤ)^7-3*(n:ℤ)^6+3*(n:ℤ)^5-3*(n:ℤ)^4+3*(n:ℤ)^3-2*(n:ℤ)^2+n-1)
  have hh : (f:ℤ) ∣ (7*(x*y*z*w):ℕ)*P := by
    push_cast
    rw [ey,ez,ew']
    exact four_dvd hf (by rw [hf]; exact hd)
  have hh' : f ∣ 7*(x*y*z*w)*P.natAbs := by
    rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hh
    exact hh
  obtain ⟨d,r,dv,rv,dr⟩ := Nat.dvd_mul.mp hh'
  have pr : 1 < r := by
    by_contra! le
    have u : r = 0 ∨ r = 1 := by omega
    rcases u with u | u <;> rw [u] at dr
    · simp at dr; omega
    · rw [mul_one] at dr; exact hno (dr ▸ dv)
  exact h3 n x y z w f hn hy hw ex rfl ew hf hp' a b c e hno d r dr dv pr
    (Int.natCast_dvd.mpr rv)

end

end OMA.R_oeis_a066023_R1_H1_R2

