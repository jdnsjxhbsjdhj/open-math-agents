import OMAReductions.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1

namespace OeisA081978Proof

private def P : ℕ := 5227
private def Q : ℕ := 2 * P ^ 256 - 1

private structure Quad (R : Type*) where
  re : R
  im : R

namespace Quad

private lemma ext_eq {R : Type*} {a b : Quad R} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; congr

private lemma ext_iff {R : Type*} {a b : Quad R} : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact ext_eq h1 h2

variable {R : Type*} [CommRing R]

private instance : Zero (Quad R) := ⟨⟨0, 0⟩⟩
private instance : One (Quad R) := ⟨⟨1, 0⟩⟩
private instance : Add (Quad R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
private instance : Neg (Quad R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
private instance : Sub (Quad R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
private instance : Mul (Quad R) :=
  ⟨fun a b => ⟨a.re * b.re + 35 * (a.im * b.im), a.re * b.im + a.im * b.re⟩⟩

@[simp] private lemma zero_re : (0 : Quad R).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Quad R).im = 0 := rfl
@[simp] private lemma one_re : (1 : Quad R).re = 1 := rfl
@[simp] private lemma one_im : (1 : Quad R).im = 0 := rfl
@[simp] private lemma add_re (a b : Quad R) : (a + b).re = a.re + b.re := rfl
@[simp] private lemma add_im (a b : Quad R) : (a + b).im = a.im + b.im := rfl
@[simp] private lemma neg_re (a : Quad R) : (-a).re = -a.re := rfl
@[simp] private lemma neg_im (a : Quad R) : (-a).im = -a.im := rfl
@[simp] private lemma sub_re (a b : Quad R) : (a - b).re = a.re - b.re := rfl
@[simp] private lemma sub_im (a b : Quad R) : (a - b).im = a.im - b.im := rfl
@[simp] private lemma mul_re (a b : Quad R) :
    (a * b).re = a.re * b.re + 35 * (a.im * b.im) := rfl
@[simp] private lemma mul_im (a b : Quad R) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl

private instance : CommRing (Quad R) where
  add_assoc a b c := by apply ext_eq <;> simp <;> ring
  zero_add a := by apply ext_eq <;> simp
  add_zero a := by apply ext_eq <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext_eq <;> simp
  sub_eq_add_neg a b := by apply ext_eq <;> simp [sub_eq_add_neg]
  add_comm a b := by apply ext_eq <;> simp <;> ring
  left_distrib a b c := by apply ext_eq <;> simp <;> ring
  right_distrib a b c := by apply ext_eq <;> simp <;> ring
  zero_mul a := by apply ext_eq <;> simp
  mul_zero a := by apply ext_eq <;> simp
  mul_assoc a b c := by apply ext_eq <;> simp <;> ring
  one_mul a := by apply ext_eq <;> simp
  mul_one a := by apply ext_eq <;> simp
  mul_comm a b := by apply ext_eq <;> simp <;> ring

private lemma natCast_eq (n : ℕ) : (n : Quad R) = ⟨(n : R), 0⟩ := by
  induction n with
  | zero => apply ext_eq <;> simp
  | succ n ih => apply ext_eq <;> simp [ih]

private instance (r : ℕ) : CharP (Quad (ZMod r)) r := by
  constructor
  intro n
  rw [natCast_eq, Quad.ext_iff]
  simp [ZMod.natCast_eq_zero_iff]

private lemma pow_mk_zero (x : R) (n : ℕ) : (⟨x, 0⟩ : Quad R) ^ n = ⟨x ^ n, 0⟩ := by
  induction n with
  | zero => apply ext_eq <;> simp
  | succ n ih => apply ext_eq <;> simp [pow_succ, ih]

private lemma pow_im_two : (⟨0, 1⟩ : Quad R) ^ 2 = ⟨35, 0⟩ := by
  apply ext_eq <;> simp [sq]

end Quad

private def qpowTR : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, acc, _, _ => acc
  | fuel + 1, (bx, by_), (ax, ay), e, m =>
    if e == 0 then (ax, ay)
    else
      let ax' := if e % 2 == 1 then (ax * bx + 35 * (ay * by_)) % m else ax
      let ay' := if e % 2 == 1 then (ax * by_ + ay * bx) % m else ay
      let bx' := (bx * bx + 35 * (by_ * by_)) % m
      let by' := (2 * bx * by_) % m
      qpowTR fuel (bx', by') (ax', ay') (e / 2) m

private def qpowIterTR : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, x, _ => x
  | n + 1, x, m => qpowIterTR n (qpowTR 14 x (1, 0) P m) m

private def z255 : ℕ × ℕ := qpowIterTR 255 (71, 12) Q

private def certOk : Bool :=
  let zFull := qpowTR 14 z255 (1, 0) P Q
  (zFull.1 == 1) && (zFull.2 == 0) && (Nat.gcd z255.2 Q == 1) &&
    (Q % 5 != 0) && (Q % 7 != 0)

private theorem certOk_true : certOk = true := by decide +kernel

private lemma cert_zFull : qpowTR 14 z255 (1, 0) P Q = (1, 0) := by
  have h := certOk_true
  unfold certOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact Prod.ext h.1.1.1.1 h.1.1.1.2

private lemma cert_gcd : Nat.gcd z255.2 Q = 1 := by
  have h := certOk_true
  unfold certOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact h.1.1.2

private lemma cert_mod5 : Q % 5 ≠ 0 := by
  have h := certOk_true
  unfold certOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact h.1.2

private lemma cert_mod7 : Q % 7 ≠ 0 := by
  have h := certOk_true
  unfold certOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact h.2

private def toQuad (r : ℕ) (a : ℕ × ℕ) : Quad (ZMod r) := ⟨(a.1 : ZMod r), (a.2 : ZMod r)⟩

private lemma natCast_mod_of_dvd {r m : ℕ} (hr : r ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod r) = (x : ZMod r) := by
  have hdiv : x = x % m + m * (x / m) := (Nat.mod_add_div x m).symm
  have hm0 : (m : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff m r).mpr hr
  conv_rhs => rw [hdiv]
  push_cast
  simp [hm0]

private lemma toQuad_qpowTR {r : ℕ} (hr : r ∣ Q) :
    ∀ (fuel : ℕ) (b acc : ℕ × ℕ) (e : ℕ), e < 2 ^ fuel →
      toQuad r (qpowTR fuel b acc e Q) = toQuad r acc * (toQuad r b) ^ e
  | 0, _, acc, e, h => by
    have he : e = 0 := by omega
    subst he
    simp [qpowTR]
  | fuel + 1, (bx, by_), (ax, ay), e, h => by
    unfold qpowTR
    by_cases he : e = 0
    · subst he
      simp
    · have he_b : (e == 0) = false := beq_false_of_ne he
      simp only [he_b, Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [toQuad_qpowTR hr fuel _ _ (e / 2) hdiv]
      have hsq : toQuad r ((bx * bx + 35 * (by_ * by_)) % Q, (2 * bx * by_) % Q) =
          toQuad r (bx, by_) * toQuad r (bx, by_) := by
        apply Quad.ext_eq
        · simp [toQuad, natCast_mod_of_dvd hr]
        · simp [toQuad, natCast_mod_of_dvd hr]; ring
      rw [hsq, ← sq, ← pow_mul]
      by_cases hmod : e % 2 = 1
      · have hmod_b : (e % 2 == 1) = true := beq_iff_eq.mpr hmod
        simp only [hmod_b, ↓reduceIte]
        have hmul : toQuad r ((ax * bx + 35 * (ay * by_)) % Q, (ax * by_ + ay * bx) % Q) =
            toQuad r (ax, ay) * toQuad r (bx, by_) := by
          apply Quad.ext_eq <;> simp [toQuad, natCast_mod_of_dvd hr]
        rw [hmul, mul_assoc, ← pow_succ']
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [heq]
      · have hmod_b : (e % 2 == 1) = false := beq_false_of_ne hmod
        simp only [hmod_b, Bool.false_eq_true, ↓reduceIte]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private lemma toQuad_qpowIterTR {r : ℕ} (hr : r ∣ Q) :
    ∀ (n : ℕ) (x : ℕ × ℕ), toQuad r (qpowIterTR n x Q) = (toQuad r x) ^ (P ^ n)
  | 0, x => by simp [qpowIterTR]
  | n + 1, x => by
    rw [qpowIterTR, toQuad_qpowIterTR hr n, toQuad_qpowTR hr 14 x (1, 0) P (by decide)]
    have h1 : toQuad r (1, 0) = 1 := by apply Quad.ext_eq <;> simp [toQuad]
    rw [h1, one_mul, ← pow_mul, ← pow_succ']

private lemma pow_gcd_eq_one {M : Type*} [Monoid M] {x : M} :
    ∀ {a b : ℕ}, x ^ a = 1 → x ^ b = 1 → x ^ (Nat.gcd a b) = 1 := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    intro _ hb
    simpa using hb
  | H1 a b ha ih =>
    intro hxa hxb
    rw [Nat.gcd_rec]
    apply ih _ hxa
    have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
    have hmul : x ^ (a * (b / a)) * x ^ (b % a) = 1 := by
      rw [← pow_add, ← hdiv, hxb]
    rw [pow_mul, hxa, one_pow, one_mul] at hmul
    exact hmul

private lemma alpha_pow_r_pm_one {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h35 : (35 : ZMod r) ≠ 0) :
    (⟨6, 1⟩ : Quad (ZMod r)) ^ (r - 1) = 1 ∨ (⟨6, 1⟩ : Quad (ZMod r)) ^ (r + 1) = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  set α : Quad (ZMod r) := ⟨6, 1⟩
  set αinv : Quad (ZMod r) := ⟨6, -1⟩
  have hinv : α * αinv = 1 := by
    apply Quad.ext_eq
    · simp [α, αinv]; norm_num
    · simp [α, αinv]
  have hodd : r = 2 * ((r - 1) / 2) + 1 := by
    rcases hr.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hr2
    · omega
  have hpow_r : α ^ r = ⟨6, (35 : ZMod r) ^ ((r - 1) / 2)⟩ := by
    have hsplit : α = ⟨6, 0⟩ + ⟨0, 1⟩ := by apply Quad.ext_eq <;> simp [α]
    rw [hsplit, add_pow_char]
    have hre : (⟨6, 0⟩ : Quad (ZMod r)) ^ r = ⟨6, 0⟩ := by
      rw [Quad.pow_mk_zero, ZMod.pow_card]
    have him : (⟨0, 1⟩ : Quad (ZMod r)) ^ r = ⟨0, (35 : ZMod r) ^ ((r - 1) / 2)⟩ := by
      have hpow_eq : (⟨0, 1⟩ : Quad (ZMod r)) ^ r = (⟨0, 1⟩ : Quad (ZMod r)) ^ (2 * ((r - 1) / 2) + 1) :=
        congrArg ((⟨0, 1⟩ : Quad (ZMod r)) ^ ·) hodd
      rw [hpow_eq, pow_succ, pow_mul, Quad.pow_im_two, Quad.pow_mk_zero]
      apply Quad.ext_eq <;> simp
    rw [hre, him]
    apply Quad.ext_eq <;> simp
  set s : ZMod r := (35 : ZMod r) ^ ((r - 1) / 2)
  have hs2 : s * s = 1 := by
    dsimp only [s]
    rw [← pow_add, ← two_mul]
    have heq : 2 * ((r - 1) / 2) = r - 1 := by omega
    rw [heq]
    exact ZMod.pow_card_sub_one_eq_one h35
  have hs_cases : s = 1 ∨ s = -1 := by
    have hfac : (s - 1) * (s + 1) = 0 := by
      linear_combination hs2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  rcases hs_cases with hs1 | hsm1
  · left
    have har : α ^ r = α := by rw [hpow_r, hs1]
    have hr1 : r - 1 + 1 = r := by have := hr.two_le; omega
    calc
      α ^ (r - 1) = α ^ (r - 1) * (α * αinv) := by rw [hinv, mul_one]
      _ = α ^ (r - 1 + 1) * αinv := by rw [pow_succ, mul_assoc]
      _ = α ^ r * αinv := by rw [hr1]
      _ = α * αinv := by rw [har]
      _ = 1 := hinv
  · right
    have har : α ^ r = αinv := by rw [hpow_r, hsm1]
    calc
      α ^ (r + 1) = α ^ r * α := by rw [pow_succ]
      _ = αinv * α := by rw [har]
      _ = α * αinv := mul_comm _ _
      _ = 1 := hinv

private lemma pow_dvd_of_dvd_two_mul_not_pred {g : ℕ} (hP : P.Prime)
    (hdvd : g ∣ 2 * P ^ 256) (hndvd : ¬ g ∣ 2 * P ^ 255) : P ^ 256 ∣ g := by
  by_cases h2 : 2 ∣ g
  · rcases h2 with ⟨g', rfl⟩
    have hg' : g' ∣ P ^ 256 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd
    rcases (Nat.dvd_prime_pow hP).mp hg' with ⟨k, hk_le, rfl⟩
    by_cases hk : k = 256
    · subst hk; exact dvd_mul_left _ _
    · exfalso
      exact hndvd (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow P (by omega : k ≤ 255)))
  · have hcop : Nat.Coprime g 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
    have hg : g ∣ P ^ 256 := hcop.dvd_of_dvd_mul_left hdvd
    rcases (Nat.dvd_prime_pow hP).mp hg with ⟨k, hk_le, rfl⟩
    by_cases hk : k = 256
    · subst hk; exact dvd_refl _
    · exfalso
      exact hndvd (dvd_mul_of_dvd_right (Nat.pow_dvd_pow P (by omega : k ≤ 255)) 2)

private lemma sq_pred_ge (X : ℕ) (hX : 4 ≤ X) : 2 * X ≤ (X - 1) * (X - 1) := by
  cases X with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    nlinarith

private lemma prime_factor_ge (r : ℕ) (hr_prime : r.Prime) (hr_dvd : r ∣ Q) :
    P ^ 256 - 1 ≤ r := by
  have hP_prime : P.Prime := by unfold P; norm_num
  have hP_ge4 : 4 ≤ P ^ 256 := by
    have : P ≤ P ^ 256 := Nat.le_self_pow (by omega) P
    have hP5 : P = 5227 := rfl
    omega
  have hQdef : Q = 2 * P ^ 256 - 1 := rfl
  have hr2 : r ≠ 2 := by
    intro h2
    have h2dvd : 2 ∣ Q := h2 ▸ hr_dvd
    have hQodd : Q % 2 = 1 := by omega
    omega
  have hr5 : r ≠ 5 := by
    intro h5
    have : 5 ∣ Q := h5 ▸ hr_dvd
    have hQ5 := cert_mod5
    omega
  have hr7 : r ≠ 7 := by
    intro h7
    have : 7 ∣ Q := h7 ▸ hr_dvd
    have hQ7 := cert_mod7
    omega
  have h35 : (35 : ZMod r) ≠ 0 := by
    intro h0
    have hd35 : r ∣ 35 := (ZMod.natCast_eq_zero_iff 35 r).mp h0
    have h35eq : (35 : ℕ) = 5 * 7 := by norm_num
    rw [h35eq] at hd35
    rcases hr_prime.dvd_mul.mp hd35 with h5 | h7
    · exact hr5 ((Nat.prime_dvd_prime_iff_eq hr_prime (by norm_num)).mp h5)
    · exact hr7 ((Nat.prime_dvd_prime_iff_eq hr_prime (by norm_num)).mp h7)
  set α : Quad (ZMod r) := ⟨6, 1⟩
  have hz255_eq : toQuad r z255 = α ^ (2 * P ^ 255) := by
    unfold z255
    rw [toQuad_qpowIterTR hr_dvd 255]
    have hsq : toQuad r (71, 12) = α ^ 2 := by
      apply Quad.ext_eq
      · simp only [toQuad, α, sq, Quad.mul_re]
        norm_num
      · simp only [toQuad, α, sq, Quad.mul_im]
        norm_num
    rw [hsq, ← pow_mul]
  have hpow_full : α ^ (2 * P ^ 256) = 1 := by
    have h1 := toQuad_qpowTR hr_dvd 14 z255 (1, 0) P (by decide)
    have h2 : toQuad r (1, 0) = toQuad r (1, 0) * (toQuad r z255) ^ P :=
      (congrArg (toQuad r) cert_zFull).symm.trans h1
    have h10 : toQuad r (1, 0) = 1 := by apply Quad.ext_eq <;> simp [toQuad]
    rw [h10, one_mul, hz255_eq, ← pow_mul] at h2
    have hexp : 2 * P ^ 255 * P = 2 * P ^ 256 := by rw [mul_assoc, ← pow_succ]
    rw [hexp] at h2
    exact h2.symm
  have hpow_half_ne : α ^ (2 * P ^ 255) ≠ 1 := by
    intro h1
    have him : (toQuad r z255).im = 0 := by
      rw [hz255_eq, h1]
      rfl
    simp only [toQuad] at him
    have hr_dvd_z2 : r ∣ z255.2 := (ZMod.natCast_eq_zero_iff z255.2 r).mp him
    have hr_dvd_gcd : r ∣ Nat.gcd z255.2 Q := Nat.dvd_gcd hr_dvd_z2 hr_dvd
    have hr_dvd_one : r ∣ 1 := Eq.mp (congrArg (r ∣ ·) cert_gcd) hr_dvd_gcd
    exact hr_prime.not_dvd_one hr_dvd_one
  have hE : ∃ E : ℕ, 0 < E ∧ E ≤ r + 1 ∧ α ^ E = 1 := by
    rcases alpha_pow_r_pm_one hr_prime hr2 h35 with hsub | hadd
    · exact ⟨r - 1, by have := hr_prime.two_le; omega, by omega, hsub⟩
    · exact ⟨r + 1, by omega, le_rfl, hadd⟩
  rcases hE with ⟨E, hE_pos, hE_le, hαE⟩
  set g := Nat.gcd (2 * P ^ 256) E
  have hαg : α ^ g = 1 := pow_gcd_eq_one hpow_full hαE
  have hg_ndvd : ¬ g ∣ 2 * P ^ 255 := by
    rintro ⟨k, hk⟩
    apply hpow_half_ne
    rw [hk, pow_mul, hαg, one_pow]
  have hP_dvd_g : P ^ 256 ∣ g :=
    pow_dvd_of_dvd_two_mul_not_pred hP_prime (Nat.gcd_dvd_left _ _) hg_ndvd
  have hP_dvd_E : P ^ 256 ∣ E := Nat.dvd_trans hP_dvd_g (Nat.gcd_dvd_right _ _)
  have hP_le_E : P ^ 256 ≤ E := Nat.le_of_dvd hE_pos hP_dvd_E
  omega

private lemma prime_of_minFac_ge {n x : ℕ} (hx : 4 ≤ x) (hn : n = 2 * x - 1)
    (hmin : ∀ r : ℕ, r.Prime → r ∣ n → x - 1 ≤ r) : n.Prime := by
  have hn2 : 2 ≤ n := by omega
  by_contra hnot
  have hr_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hr_sq : n.minFac * n.minFac ≤ n := by
    rw [← sq]
    exact Nat.minFac_sq_le_self (by omega) hnot
  have hr_ge : x - 1 ≤ n.minFac := hmin n.minFac hr_prime hr_dvd
  have hsq_ge : (x - 1) * (x - 1) ≤ n.minFac * n.minFac := Nat.mul_le_mul hr_ge hr_ge
  have hbad : 2 * x ≤ (x - 1) * (x - 1) := sq_pred_ge x hx
  omega

private lemma q_prime : Q.Prime :=
  prime_of_minFac_ge
    (by
      have h1 : P ≤ P ^ 256 := Nat.le_self_pow (by omega) P
      have h2 : P = 5227 := rfl
      omega)
    rfl
    prime_factor_ge

end OeisA081978Proof

theorem OMA.solution : OMA.R_oeis_a081978_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro j hlo hhi hjp ⟨k, hk⟩
  have hk_ge5 : 5 ≤ k := by
    by_contra hlt
    have hle4 : k ≤ 4 := by omega
    have hpow : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) hle4
    omega
  have hk_le8 : k ≤ 8 := by
    by_contra hgt
    have hge9 : 9 ≤ k := by omega
    have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge9
    omega
  have hj257 : j = 257 := by
    interval_cases k
    · have hj : j = 33 := by omega
      rw [hj] at hjp
      exact absurd hjp (by decide)
    · have hj : j = 65 := by omega
      rw [hj] at hjp
      exact absurd hjp (by decide)
    · have hj : j = 129 := by omega
      rw [hj] at hjp
      exact absurd hjp (by decide)
    · omega
  subst hj257
  refine ⟨5227, 2 * 5227 ^ 256 - 1, by norm_num, OeisA081978Proof.q_prime, Or.inl ?_⟩
  have hpos : 0 < 2 * 5227 ^ 256 := by positivity
  exact (Nat.sub_add_cancel hpos).symm
