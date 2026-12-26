import OMAStatements.S_mo_476863

-- Problem: On the root numbers of quadruples of quadratic twists of elliptic curves
-- Upstream: formal-conjectures statements/mo-476863.lean:0 (declaration OMA.S_mo_476863.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO476863

/-! ### Stage 1: Gaussian integer Hecke character and L-function coefficients -/

def isPrimary (z : GaussianInt) : Prop :=
  z.re % 2 = 1 ∧ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1

instance : DecidablePred isPrimary := fun z => by
  unfold isPrimary; infer_instance

def primUnit (z : GaussianInt) : GaussianInt :=
  if z.re % 2 = 1 ∧ z.im % 2 = 0 then
    if (z.re + z.im) % 4 = 1 then 1 else -1
  else if z.re % 2 = 0 ∧ z.im % 2 = 1 then
    if (z.im - z.re) % 4 = 1 then ⟨0, -1⟩ else ⟨0, 1⟩
  else 0

def chi2Prim (z : GaussianInt) : GaussianInt :=
  if z.im % 8 = 0 then 1
  else if z.im % 8 = 2 then ⟨0, -1⟩
  else if z.im % 8 = 4 then -1
  else ⟨0, 1⟩

def chi2 (z : GaussianInt) : GaussianInt :=
  primUnit z * chi2Prim (primUnit z * z)

def heckeVal (d : ℕ) (z : GaussianInt) : GaussianInt :=
  ((jacobiSym z.norm d : ℤ) : GaussianInt) * chi2 z * z

def Q1 (n : ℕ) : Finset GaussianInt :=
  if n = 0 then ∅
  else ((Finset.Icc 1 (Nat.sqrt n)) ×ˢ (Finset.Icc 0 (Nat.sqrt n))).image
    (fun p => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt)) |>.filter (fun z => z.norm = (n : ℤ))

def q1Rep (z : GaussianInt) : GaussianInt :=
  if z = 0 then 0
  else if 0 < z.re ∧ 0 ≤ z.im then z
  else if 0 < z.im ∧ z.re ≤ 0 then ⟨z.im, -z.re⟩
  else if z.re < 0 ∧ z.im ≤ 0 then -z
  else ⟨-z.im, z.re⟩

def heckeSum (d n : ℕ) : GaussianInt :=
  ∑ z ∈ Q1 n, heckeVal d z

def heckeCoeffFun (d n : ℕ) : ℤ :=
  (heckeSum d n).re

def heckeCoeff (d : ℕ) : ArithmeticFunction ℤ :=
  ⟨heckeCoeffFun d, by simp [heckeCoeffFun, heckeSum, Q1]⟩

def sgn4 (b8 : ℕ) : ℤ :=
  if b8 % 4 = 0 then 1 else -1

def sgn8 (n : ℕ) : ℤ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

def powNegI (k : ℕ) : GaussianInt :=
  match k % 4 with
  | 0 => 1
  | 1 => ⟨0, -1⟩
  | 2 => -1
  | _ => ⟨0, 1⟩

def chi2Prim8 (b8 : ℕ) : GaussianInt :=
  if b8 % 8 = 0 then 1
  else if b8 % 8 = 2 then ⟨0, -1⟩
  else if b8 % 8 = 4 then -1
  else ⟨0, 1⟩

def phiZMod {p : ℕ} (I : ZMod p) (hI : I ^ 2 = -1) : GaussianInt →+* ZMod p where
  toFun z := (z.re : ZMod p) + (z.im : ZMod p) * I
  map_one' := by simp
  map_mul' x y := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg,
      Int.cast_one]
    linear_combination -(x.im : ZMod p) * (y.im : ZMod p) * hI
  map_zero' := by simp
  map_add' x y := by simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]; ring

def decZMod {p : ℕ} (I : ZMod p) (v : ZMod p) : GaussianInt :=
  if v = 1 then 1
  else if v = -1 then -1
  else if v = I then ⟨0, 1⟩
  else if v = -I then ⟨0, -1⟩
  else 0

def c2 (a b : ℤ) : ℤ := (chi2 ⟨a, b⟩).re

def cd (d : ℕ) (a b : ℤ) : ℤ := c2 a b * jacobiSym (a * a + b * b) d

noncomputable def eUnit (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

noncomputable def thetaD (d : ℕ) (t : ℝ) : ℝ :=
  (((8 * d : ℕ) : ℝ) / 2) *
    ∑ r : Fin (8 * d), ∑ s : Fin (8 * d),
      (cd d (r : ℤ) (s : ℤ) : ℝ) *
      HurwitzZeta.oddKernel ((((r : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * t) *
      HurwitzZeta.evenKernel ((((s : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * t)

def jacobi5Fast (m : ℕ) : ℤ :=
  match m % 5 with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | _ => 1

def jacobi13Fast (m : ℕ) : ℤ :=
  match m % 13 with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => -1
  | 6 => -1
  | 7 => -1
  | 8 => -1
  | 9 => 1
  | 10 => 1
  | 11 => -1
  | _ => 1

def jacobiFast (d m : ℕ) : ℤ :=
  if d = 1 then 1
  else if d = 5 then jacobi5Fast m
  else if d = 13 then jacobi13Fast m
  else jacobi5Fast m * jacobi13Fast m

def heckeValReFast (d a b : ℕ) : ℤ :=
  jacobiFast d (a * a + b * b) * (c2 (a : ℤ) (b : ℤ) * (a : ℤ) + c2 (b : ℤ) (a : ℤ) * (b : ℤ))

def stepPowLo (B rLo cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | k + 1 => stepPowLo B rLo ((cur * rLo) / B) k

def stepPowHi (B rHi cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | k + 1 => stepPowHi B rHi ((cur * rHi + B - 1) / B) k

def certInner (d K B rLo rHi a paLo paHi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, _, _, acc => acc
  | rem + 1, b, pbLo, pbHi, acc =>
    let n := a * a + b * b
    let acc' :=
      if n ≤ K then
        let v := heckeValReFast d a b
        if 0 ≤ v then
          acc + (((v.toNat * ((paLo * pbLo) / B)) / n : ℕ) : ℤ)
        else
          acc - (((((-v).toNat * ((paHi * pbHi + B - 1) / B) + (n - 1)) / n : ℕ) : ℤ))
      else acc
    certInner d K B rLo rHi a paLo paHi rem (b + 1)
      (stepPowLo B rLo pbLo (2 * b + 1)) (stepPowHi B rHi pbHi (2 * b + 1)) acc'

def certOuter (d K S B rLo rHi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, _, _, acc => acc
  | rem + 1, a, paLo, paHi, acc =>
    let acc' := certInner d K B rLo rHi a paLo paHi (S + 1) 0 B B acc
    certOuter d K S B rLo rHi rem (a + 1)
      (stepPowLo B rLo paLo (2 * a + 1)) (stepPowHi B rHi paHi (2 * a + 1)) acc'

def certSumB (d K S B rLo rHi : ℕ) : ℤ :=
  certOuter d K S B rLo rHi S 1 rLo rHi 0

def certCheck (d K S B rLo rHi : ℕ) : Bool :=
  decide (((stepPowHi B rHi B (K + 1) : ℕ) : ℤ) * (B : ℤ) <
    certSumB d K S B rLo rHi * ((B : ℤ) - (rHi : ℤ)))

/-! #### Basic lemmas on `GaussianInt` and `isPrimary`, `primUnit`, `chi2Prim`, `chi2`, `heckeVal` -/

lemma zsqrtd_norm_eq (z : GaussianInt) : z.norm = z.re * z.re + z.im * z.im := by
  simp [Zsqrtd.norm, sub_eq_add_neg]

lemma zsqrtd_norm_pow (z : GaussianInt) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

lemma zsqrtd_mul_star (z : GaussianInt) : z * star z = (z.norm : GaussianInt) := by
  ext
  · simp [zsqrtd_norm_eq]
  · simp [zsqrtd_norm_eq]; ring

lemma zsqrtd_norm_eq_one_iff (z : GaussianInt) : z.norm = 1 ↔ IsUnit z :=
  Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) z

lemma norm_mod_two (z : GaussianInt) : z.norm % 2 = (z.re + z.im) % 2 := by
  rw [zsqrtd_norm_eq]
  have hr : z.re * z.re % 2 = z.re % 2 := by
    rcases Int.emod_two_eq_zero_or_one z.re with h | h <;> simp [Int.mul_emod, h]
  have hi : z.im * z.im % 2 = z.im % 2 := by
    rcases Int.emod_two_eq_zero_or_one z.im with h | h <;> simp [Int.mul_emod, h]
  omega

lemma isPrimary_one : isPrimary 1 := by
  decide

lemma isPrimary_mul {z₁ z₂ : GaussianInt} (h₁ : isPrimary z₁) (h₂ : isPrimary z₂) :
    isPrimary (z₁ * z₂) := by
  rcases h₁ with ⟨ha₁, hb₁, hab₁⟩
  rcases h₂ with ⟨ha₂, hb₂, hab₂⟩
  refine ⟨?_, ?_, ?_⟩
  · change (z₁.re * z₂.re + (-1) * z₁.im * z₂.im) % 2 = 1
    have h1 : z₁.re * z₂.re % 2 = 1 := by rw [Int.mul_emod, ha₁, ha₂]; norm_num
    have h2 : (-1 * z₁.im * z₂.im) % 2 = 0 := by
      have : (-1) * z₁.im * z₂.im = -(z₁.im * z₂.im) := by ring
      rw [this, Int.neg_emod_two, Int.mul_emod, hb₁, hb₂]; norm_num
    omega
  · change (z₁.re * z₂.im + z₁.im * z₂.re) % 2 = 0
    have h1 : (z₁.re * z₂.im) % 2 = 0 := by rw [Int.mul_emod, hb₂]; norm_num
    have h2 : (z₁.im * z₂.re) % 2 = 0 := by rw [Int.mul_emod, hb₁]; norm_num
    omega
  · change (z₁.re * z₂.re + (-1) * z₁.im * z₂.im + (z₁.re * z₂.im + z₁.im * z₂.re)) % 4 = 1
    have h1 : (z₁.re * z₂.re + (-1) * z₁.im * z₂.im + (z₁.re * z₂.im + z₁.im * z₂.re)) =
        (z₁.re + z₁.im) * (z₂.re + z₂.im) - 2 * z₁.im * z₂.im := by ring
    rw [h1]
    have h2 : ((z₁.re + z₁.im) * (z₂.re + z₂.im)) % 4 = 1 := by
      rw [Int.mul_emod, hab₁, hab₂]; norm_num
    have h3 : (2 * z₁.im * z₂.im) % 4 = 0 := by
      obtain ⟨k₁, hk₁⟩ := Int.dvd_of_emod_eq_zero hb₁
      obtain ⟨k₂, hk₂⟩ := Int.dvd_of_emod_eq_zero hb₂
      rw [hk₁, hk₂]
      have : 2 * (2 * k₁) * (2 * k₂) = 4 * (2 * k₁ * k₂) := by ring
      rw [this]; omega
    omega

lemma isPrimary_star {z : GaussianInt} (hz : isPrimary z) : isPrimary (star z) := by
  rcases hz with ⟨ha, hb, hab⟩
  refine ⟨ha, ?_, ?_⟩
  · change (-z.im) % 2 = 0; omega
  · change (z.re + -z.im) % 4 = 1; omega

lemma isUnit_iff_mem (u : GaussianInt) :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  constructor
  · intro hu
    have hnorm : u.norm = 1 := (zsqrtd_norm_eq_one_iff u).mpr hu
    rw [zsqrtd_norm_eq] at hnorm
    have hre_le : u.re ≤ 1 ∧ -1 ≤ u.re := by constructor <;> nlinarith
    have him_le : u.im ≤ 1 ∧ -1 ≤ u.im := by constructor <;> nlinarith
    have hre : u.re = 0 ∨ u.re = 1 ∨ u.re = -1 := by omega
    have him : u.im = 0 ∨ u.im = 1 ∨ u.im = -1 := by omega
    rcases hre with h | h | h <;> rcases him with k | k | k
    · exfalso; nlinarith
    · right; right; left; ext <;> simp [h, k]
    · right; right; right; ext <;> simp [h, k]
    · left; ext <;> simp [h, k]
    · exfalso; nlinarith
    · exfalso; nlinarith
    · right; left; ext <;> simp [h, k]
    · exfalso; nlinarith
    · exfalso; nlinarith
  · rintro (rfl | rfl | rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg
    · exact ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, rfl⟩
    · exact ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩, rfl⟩

lemma isPrimary_unit_unique {u z : GaussianInt} (hu : IsUnit u) (hz : isPrimary z)
    (huz : isPrimary (u * z)) : u = 1 := by
  rcases (isUnit_iff_mem u).mp hu with rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    rcases hz with ⟨ha, hb, hab⟩
    rcases huz with ⟨ha', hb', hab'⟩
    simp only [neg_mul, one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg] at ha' hb' hab'
    omega
  · exfalso
    rcases hz with ⟨ha, hb, hab⟩
    rcases huz with ⟨ha', hb', hab'⟩
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, zero_mul, one_mul, zero_add, neg_mul] at ha' hb' hab'
    omega
  · exfalso
    rcases hz with ⟨ha, hb, hab⟩
    rcases huz with ⟨ha', hb', hab'⟩
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, zero_mul, one_mul, zero_add, neg_mul,
      mul_neg, neg_neg] at ha' hb' hab'
    omega

lemma primUnit_isUnit_of_odd {z : GaussianInt} (hz : z.norm % 2 = 1) :
    IsUnit (primUnit z) ∧ isPrimary (primUnit z * z) := by
  rw [norm_mod_two] at hz
  unfold primUnit
  by_cases h1 : z.re % 2 = 1 ∧ z.im % 2 = 0
  · rw [if_pos h1]
    by_cases h2 : (z.re + z.im) % 4 = 1
    · rw [if_pos h2]
      exact ⟨isUnit_one, by simpa [isPrimary, h1.1, h1.2] using h2⟩
    · rw [if_neg h2]
      refine ⟨isUnit_one.neg, ?_⟩
      simp only [isPrimary, neg_mul, one_mul, Zsqrtd.re_neg, Zsqrtd.im_neg]
      omega
  · rw [if_neg h1]
    have h2 : z.re % 2 = 0 ∧ z.im % 2 = 1 := by omega
    rw [if_pos h2]
    by_cases h3 : (z.im - z.re) % 4 = 1
    · rw [if_pos h3]
      refine ⟨(isUnit_iff_mem _).mpr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      simp only [isPrimary, Zsqrtd.re_mul, Zsqrtd.im_mul]
      omega
    · rw [if_neg h3]
      refine ⟨(isUnit_iff_mem _).mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      simp only [isPrimary, Zsqrtd.re_mul, Zsqrtd.im_mul]
      omega

lemma primUnit_eq_zero_of_even {z : GaussianInt} (hz : z.norm % 2 = 0) : primUnit z = 0 := by
  rw [norm_mod_two] at hz
  unfold primUnit
  rw [if_neg (by omega), if_neg (by omega)]

lemma primUnit_eq_of_isPrimary {u z : GaussianInt} (hu : IsUnit u) (huz : isPrimary (u * z)) :
    primUnit z = u := by
  have hodd : z.norm % 2 = 1 := by
    have h1 : (u * z).norm % 2 = 1 := by
      rw [norm_mod_two]; rcases huz with ⟨ha, hb, _⟩; omega
    have h2 : u.norm = 1 := (zsqrtd_norm_eq_one_iff u).mpr hu
    rw [Zsqrtd.norm_mul, h2, one_mul] at h1
    exact h1
  obtain ⟨hv, hvz⟩ := primUnit_isUnit_of_odd hodd
  obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
  have huinv_u : IsUnit uinv := isUnit_iff_exists_inv.mpr ⟨u, mul_comm u uinv ▸ huinv⟩
  have hunit : IsUnit (primUnit z * uinv) := hv.mul huinv_u
  have hEq : (primUnit z * uinv) * (u * z) = primUnit z * z := by
    rw [mul_assoc, ← mul_assoc uinv, mul_comm uinv u, huinv, one_mul]
  have h1 := isPrimary_unit_unique hunit huz (hEq.symm ▸ hvz)
  calc primUnit z = primUnit z * (uinv * u) := by rw [mul_comm uinv u, huinv, mul_one]
    _ = (primUnit z * uinv) * u := by rw [mul_assoc]
    _ = 1 * u := by rw [h1]
    _ = u := one_mul u

lemma primUnit_of_isPrimary {z : GaussianInt} (hz : isPrimary z) : primUnit z = 1 :=
  primUnit_eq_of_isPrimary isUnit_one (by simpa using hz)

lemma primUnit_mul {z₁ z₂ : GaussianInt} (h₁ : z₁.norm % 2 = 1) (h₂ : z₂.norm % 2 = 1) :
    primUnit (z₁ * z₂) = primUnit z₁ * primUnit z₂ := by
  obtain ⟨hu₁, hp₁⟩ := primUnit_isUnit_of_odd h₁
  obtain ⟨hu₂, hp₂⟩ := primUnit_isUnit_of_odd h₂
  apply primUnit_eq_of_isPrimary (hu₁.mul hu₂)
  have : (primUnit z₁ * primUnit z₂) * (z₁ * z₂) = (primUnit z₁ * z₁) * (primUnit z₂ * z₂) := by
    ring
  rw [this]
  exact isPrimary_mul hp₁ hp₂

lemma primUnit_star (z : GaussianInt) : primUnit (star z) = star (primUnit z) := by
  rcases Int.emod_two_eq_zero_or_one z.norm with h | h
  · have hs : (star z).norm % 2 = 0 := by simpa [Zsqrtd.norm_conj] using h
    rw [primUnit_eq_zero_of_even hs, primUnit_eq_zero_of_even h, star_zero]
  · obtain ⟨hu, hp⟩ := primUnit_isUnit_of_odd h
    apply primUnit_eq_of_isPrimary hu.star
    rw [← star_mul, mul_comm z]
    exact isPrimary_star hp

lemma chi2Prim_mul {z₁ z₂ : GaussianInt} (h₁ : isPrimary z₁) (h₂ : isPrimary z₂) :
    chi2Prim (z₁ * z₂) = chi2Prim z₁ * chi2Prim z₂ := by
  rcases h₁ with ⟨ha₁, hb₁, hab₁⟩
  rcases h₂ with ⟨ha₂, hb₂, hab₂⟩
  have him : (z₁ * z₂).im % 8 = (z₁.im + z₂.im) % 8 := by
    change (z₁.re * z₂.im + z₁.im * z₂.re) % 8 = (z₁.im + z₂.im) % 8
    have hdiff : (z₁.re * z₂.im + z₁.im * z₂.re) - (z₁.im + z₂.im) =
        (z₁.re - 1) * z₂.im + (z₂.re - 1) * z₁.im := by ring
    have h8 : 8 ∣ (z₁.re - 1) * z₂.im + (z₂.re - 1) * z₁.im := by
      obtain ⟨k₁, hk₁⟩ := Int.dvd_of_emod_eq_zero hb₁
      obtain ⟨k₂, hk₂⟩ := Int.dvd_of_emod_eq_zero hb₂
      have hm₁ : 4 ∣ (z₁.re - 1) + 2 * k₁ := by omega
      have hm₂ : 4 ∣ (z₂.re - 1) + 2 * k₂ := by omega
      obtain ⟨m₁, hm₁⟩ := hm₁
      obtain ⟨m₂, hm₂⟩ := hm₂
      refine ⟨m₁ * k₂ + m₂ * k₁ - k₁ * k₂, ?_⟩
      have hr₁ : z₁.re - 1 = 4 * m₁ - 2 * k₁ := by omega
      have hr₂ : z₂.re - 1 = 4 * m₂ - 2 * k₂ := by omega
      rw [hr₁, hr₂, hk₁, hk₂]
      ring
    omega
  unfold chi2Prim
  rw [him]
  have hb₁8 : z₁.im % 8 = 0 ∨ z₁.im % 8 = 2 ∨ z₁.im % 8 = 4 ∨ z₁.im % 8 = 6 := by omega
  have hb₂8 : z₂.im % 8 = 0 ∨ z₂.im % 8 = 2 ∨ z₂.im % 8 = 4 ∨ z₂.im % 8 = 6 := by omega
  rcases hb₁8 with h1 | h1 | h1 | h1 <;> rcases hb₂8 with h2 | h2 | h2 | h2 <;>
    have hsum : (z₁.im + z₂.im) % 8 = (z₁.im % 8 + z₂.im % 8) % 8 := Int.add_emod _ _ _ <;>
    simp [hsum, h1, h2] <;> decide

lemma chi2Prim_star {z : GaussianInt} (hz : isPrimary z) : chi2Prim (star z) = star (chi2Prim z) := by
  rcases hz with ⟨_, hb, _⟩
  have hb8 : z.im % 8 = 0 ∨ z.im % 8 = 2 ∨ z.im % 8 = 4 ∨ z.im % 8 = 6 := by omega
  unfold chi2Prim
  change (if (-z.im) % 8 = 0 then (1 : GaussianInt) else if (-z.im) % 8 = 2 then ⟨0, -1⟩
    else if (-z.im) % 8 = 4 then -1 else ⟨0, 1⟩) = _
  rcases hb8 with h | h | h | h
  · have hn : (-z.im) % 8 = 0 := by omega
    simp [hn, h]
  · have hn : (-z.im) % 8 = 6 := by omega
    simp [hn, h]
  · have hn : (-z.im) % 8 = 4 := by omega
    simp [hn, h]
  · have hn : (-z.im) % 8 = 2 := by omega
    simp [hn, h]

lemma chi2Prim_isUnit (z : GaussianInt) : IsUnit (chi2Prim z) := by
  unfold chi2Prim
  split_ifs <;> rw [isUnit_iff_mem] <;> simp

lemma chi2_mul (z₁ z₂ : GaussianInt) : chi2 (z₁ * z₂) = chi2 z₁ * chi2 z₂ := by
  rcases Int.emod_two_eq_zero_or_one z₁.norm with h1 | h1
  · have h12 : (z₁ * z₂).norm % 2 = 0 := by rw [Zsqrtd.norm_mul, Int.mul_emod, h1]; norm_num
    simp [chi2, primUnit_eq_zero_of_even h1, primUnit_eq_zero_of_even h12]
  · rcases Int.emod_two_eq_zero_or_one z₂.norm with h2 | h2
    · have h12 : (z₁ * z₂).norm % 2 = 0 := by rw [Zsqrtd.norm_mul, Int.mul_emod, h2]; norm_num
      simp [chi2, primUnit_eq_zero_of_even h2, primUnit_eq_zero_of_even h12]
    · obtain ⟨_, hp₁⟩ := primUnit_isUnit_of_odd h1
      obtain ⟨_, hp₂⟩ := primUnit_isUnit_of_odd h2
      unfold chi2
      rw [primUnit_mul h1 h2]
      have hmul : (primUnit z₁ * primUnit z₂) * (z₁ * z₂) =
          (primUnit z₁ * z₁) * (primUnit z₂ * z₂) := by ring
      rw [hmul, chi2Prim_mul hp₁ hp₂]
      ring

lemma chi2_of_isPrimary {z : GaussianInt} (hz : isPrimary z) : chi2 z = chi2Prim z := by
  simp [chi2, primUnit_of_isPrimary hz]

lemma chi2_one : chi2 1 = 1 := by
  rw [chi2_of_isPrimary isPrimary_one]; decide

lemma chi2_unit {u : GaussianInt} (hu : IsUnit u) : chi2 u * u = 1 := by
  rcases (isUnit_iff_mem u).mp hu with rfl | rfl | rfl | rfl <;> decide

lemma chi2_star (z : GaussianInt) : chi2 (star z) = star (chi2 z) := by
  rcases Int.emod_two_eq_zero_or_one z.norm with h | h
  · have hs : (star z).norm % 2 = 0 := by simpa [Zsqrtd.norm_conj] using h
    simp [chi2, primUnit_eq_zero_of_even h, primUnit_eq_zero_of_even hs]
  · obtain ⟨_, hp⟩ := primUnit_isUnit_of_odd h
    unfold chi2
    rw [primUnit_star, ← star_mul, mul_comm z, chi2Prim_star hp, star_mul, mul_comm]

lemma heckeVal_mul (d : ℕ) (z₁ z₂ : GaussianInt) :
    heckeVal d (z₁ * z₂) = heckeVal d z₁ * heckeVal d z₂ := by
  unfold heckeVal
  rw [Zsqrtd.norm_mul, jacobiSym.mul_left, Int.cast_mul, chi2_mul]
  ring

lemma heckeVal_unit_mul (d : ℕ) {u : GaussianInt} (hu : IsUnit u) (z : GaussianInt) :
    heckeVal d (u * z) = heckeVal d z := by
  rw [heckeVal_mul]
  have h1 : heckeVal d u = 1 := by
    unfold heckeVal
    have hnorm : u.norm = 1 := (zsqrtd_norm_eq_one_iff u).mpr hu
    rw [hnorm, jacobiSym.one_left, Int.cast_one, one_mul, chi2_unit hu]
  rw [h1, one_mul]

lemma heckeVal_star (d : ℕ) (z : GaussianInt) : heckeVal d (star z) = star (heckeVal d z) := by
  unfold heckeVal
  rw [Zsqrtd.norm_conj, chi2_star, star_mul, star_mul]
  have hj : star (((jacobiSym z.norm d : ℤ) : GaussianInt)) = ((jacobiSym z.norm d : ℤ) : GaussianInt) := by
    ext <;> simp
  rw [hj]
  ring

/-! #### `Q1` and `q1Rep` properties -/

lemma mem_Q1_iff {n : ℕ} {z : GaussianInt} :
    z ∈ Q1 n ↔ 0 < z.re ∧ 0 ≤ z.im ∧ z.norm = (n : ℤ) := by
  unfold Q1
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, Finset.notMem_empty, false_iff, not_and]
    intro hre him hnorm
    rw [zsqrtd_norm_eq] at hnorm
    simp only [Nat.cast_zero] at hnorm
    nlinarith
  · simp only [hn, ↓reduceIte, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨⟨a, b, ⟨⟨ha1, _⟩, ⟨_, _⟩⟩, rfl⟩, hnorm⟩
      exact ⟨by simp; omega, by simp, hnorm⟩
    · rintro ⟨hre, him, hnorm⟩
      refine ⟨⟨z.re.toNat, z.im.toNat, ⟨⟨?_, ?_⟩, ⟨Nat.zero_le _, ?_⟩⟩, ?_⟩, hnorm⟩
      · omega
      · have hsq : z.re.toNat * z.re.toNat ≤ n := by
          have : z.re * z.re ≤ (n : ℤ) := by rw [zsqrtd_norm_eq] at hnorm; nlinarith
          have hcast : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg (by omega)
          zify; rw [hcast]; exact this
        exact Nat.le_sqrt.mpr hsq
      · have hsq : z.im.toNat * z.im.toNat ≤ n := by
          have : z.im * z.im ≤ (n : ℤ) := by rw [zsqrtd_norm_eq] at hnorm; nlinarith
          have hcast : (z.im.toNat : ℤ) = z.im := Int.toNat_of_nonneg him
          zify; rw [hcast]; exact this
        exact Nat.le_sqrt.mpr hsq
      · ext
        · exact Int.toNat_of_nonneg (by omega)
        · exact Int.toNat_of_nonneg him

lemma q1Rep_associated (z : GaussianInt) : Associated (q1Rep z) z := by
  unfold q1Rep
  split_ifs with h0 h1 h2 h3
  · rw [h0]
  · exact Associated.refl z
  · refine ⟨⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩, ?_⟩
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  · refine ⟨⟨-1, -1, by decide, by decide⟩, ?_⟩
    ext <;> simp
  · refine ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩, ?_⟩
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma q1Rep_mem_Q1 {z : GaussianInt} (hz : z ≠ 0) : q1Rep z ∈ Q1 z.norm.natAbs := by
  rw [mem_Q1_iff]
  have hnorm : (q1Rep z).norm = z.norm := by
    obtain ⟨u, hu⟩ := q1Rep_associated z
    have h1 : (q1Rep z * (u : GaussianInt)).norm = z.norm := congr_arg Zsqrtd.norm hu
    rw [Zsqrtd.norm_mul, (zsqrtd_norm_eq_one_iff (u : GaussianInt)).mpr u.isUnit, mul_one] at h1
    exact h1
  have hnat : (z.norm.natAbs : ℤ) = z.norm := GaussianInt.abs_natCast_norm z
  refine ⟨?_, ?_, hnorm.trans hnat.symm⟩
  · unfold q1Rep
    rw [if_neg hz]
    split_ifs with h1 h2 h3
    · exact h1.1
    · exact h2.1
    · simp only [Zsqrtd.re_neg]; omega
    · simp only
      by_contra hle
      have hre0 : z.re = 0 ∨ 0 < z.re ∨ z.re < 0 := by omega
      have him0 : z.im = 0 ∨ 0 < z.im ∨ z.im < 0 := by omega
      rcases hre0 with hr | hr | hr <;> rcases him0 with hi | hi | hi
      · exact hz (by ext <;> assumption)
      · exact h2 ⟨hi, by omega⟩
      · omega
      · exact h1 ⟨hr, by omega⟩
      · exact h1 ⟨hr, by omega⟩
      · omega
      · exact h3 ⟨hr, by omega⟩
      · exact h2 ⟨hi, by omega⟩
      · exact h3 ⟨hr, by omega⟩
  · unfold q1Rep
    rw [if_neg hz]
    split_ifs with h1 h2 h3
    · exact h1.2
    · simp only; omega
    · simp only [Zsqrtd.im_neg]; omega
    · simp only
      by_contra hlt
      have : z.re < 0 := by omega
      have : z.im ≤ 0 := by
        by_contra hpos
        exact h2 ⟨by omega, by omega⟩
      exact h3 ⟨‹z.re < 0›, ‹z.im ≤ 0›⟩

lemma eq_of_associated_mem_Q1 {n : ℕ} {z₁ z₂ : GaussianInt} (h₁ : z₁ ∈ Q1 n) (h₂ : z₂ ∈ Q1 n)
    (hass : Associated z₁ z₂) : z₁ = z₂ := by
  obtain ⟨u, rfl⟩ := hass
  rw [mem_Q1_iff] at h₁ h₂
  rcases (isUnit_iff_mem (u : GaussianInt)).mp u.isUnit with hu | hu | hu | hu
  · rw [hu, mul_one]
  · exfalso; rw [hu, mul_neg, mul_one] at h₂; simp at h₂; omega
  · exfalso; rw [hu] at h₂; simp [Zsqrtd.re_mul, Zsqrtd.im_mul] at h₂; omega
  · exfalso; rw [hu] at h₂; simp [Zsqrtd.re_mul, Zsqrtd.im_mul] at h₂; omega

lemma q1Rep_eq_self {n : ℕ} {z : GaussianInt} (hz : z ∈ Q1 n) : q1Rep z = z := by
  have hz0 : z ≠ 0 := by
    rw [mem_Q1_iff] at hz
    intro h; subst h; simp at hz
  have hmem := q1Rep_mem_Q1 hz0
  rw [mem_Q1_iff] at hz
  rw [hz.2.2, Int.natAbs_natCast] at hmem
  exact eq_of_associated_mem_Q1 hmem (mem_Q1_iff.mpr hz) (q1Rep_associated z)

lemma heckeVal_q1Rep (d : ℕ) (z : GaussianInt) : heckeVal d (q1Rep z) = heckeVal d z := by
  obtain ⟨u, hu⟩ := q1Rep_associated z
  have h1 : heckeVal d (q1Rep z * (u : GaussianInt)) = heckeVal d z := congr_arg (heckeVal d) hu
  rw [mul_comm, heckeVal_unit_mul d u.isUnit] at h1
  exact h1

lemma heckeSum_im_eq_zero (d n : ℕ) : (heckeSum d n).im = 0 := by
  suffices star (heckeSum d n) = heckeSum d n by
    have := congr_arg Zsqrtd.im this
    simp at this
    omega
  unfold heckeSum
  rw [star_sum]
  let f : GaussianInt → GaussianInt := fun z => if z.im = 0 then z else ⟨z.im, z.re⟩
  refine Finset.sum_bij (fun z _ => f z) ?_ ?_ ?_ ?_
  · intro z hz
    rw [mem_Q1_iff] at hz ⊢
    dsimp [f]
    split_ifs with h
    · exact hz
    · refine ⟨by simp; omega, by simp; omega, ?_⟩
      rw [zsqrtd_norm_eq] at hz ⊢
      simp only
      linarith [hz.2.2]
  · intro z₁ hz₁ z₂ hz₂ hEq
    rw [mem_Q1_iff] at hz₁ hz₂
    dsimp [f] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact hEq
    · exfalso; have := congr_arg Zsqrtd.im hEq; simp at this; omega
    · exfalso; have := congr_arg Zsqrtd.im hEq; simp at this; omega
    · have hr := congr_arg Zsqrtd.re hEq
      have hi := congr_arg Zsqrtd.im hEq
      ext <;> simp at hr hi <;> omega
  · intro z hz
    refine ⟨f z, ?_, ?_⟩
    · rw [mem_Q1_iff] at hz ⊢
      dsimp [f]
      split_ifs with h
      · exact hz
      · refine ⟨by simp; omega, by simp; omega, ?_⟩
        rw [zsqrtd_norm_eq] at hz ⊢
        simp only
        linarith [hz.2.2]
    · rw [mem_Q1_iff] at hz
      dsimp [f]
      by_cases h1 : z.im = 0
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        have h2 : ¬ z.re = 0 := by omega
        simp [h2]
  · intro z hz
    dsimp [f]
    split_ifs with h
    · rw [← heckeVal_star]
      congr 1
      ext <;> simp [h]
    · rw [← heckeVal_star]
      have hEq : (⟨z.im, z.re⟩ : GaussianInt) = ⟨0, 1⟩ * star z := by
        ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
      rw [hEq, heckeVal_unit_mul d ((isUnit_iff_mem _).mpr (Or.inr (Or.inr (Or.inl rfl))))]

lemma heckeSum_eq_coe (d n : ℕ) : heckeSum d n = (heckeCoeffFun d n : GaussianInt) := by
  ext
  · simp [heckeCoeffFun]
  · simp [heckeSum_im_eq_zero]

/-! #### Multiplicativity of `heckeCoeff` -/

lemma coprime_of_norm_coprime {z w : GaussianInt} (h : Nat.Coprime z.norm.natAbs w.norm.natAbs) :
    IsRelPrime z w := by
  intro d hdz hdw
  have hd1 : d.norm.natAbs ∣ z.norm.natAbs := by
    obtain ⟨q, rfl⟩ := hdz
    exact ⟨q.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩
  have hd2 : d.norm.natAbs ∣ w.norm.natAbs := by
    obtain ⟨q, rfl⟩ := hdw
    exact ⟨q.norm.natAbs, by rw [Zsqrtd.norm_mul, Int.natAbs_mul]⟩
  have hd : d.norm.natAbs = 1 := Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  exact Zsqrtd.norm_eq_one_iff.mp hd

lemma exists_mul_of_norm_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {z : GaussianInt} (hz : z.norm = (m * n : ℤ)) :
    ∃ z₁ ∈ Q1 m, ∃ z₂ ∈ Q1 n, Associated (z₁ * z₂) z := by
  let _ : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  let g : GaussianInt := gcd z (m : GaussianInt)
  have hgz : g ∣ z := gcd_dvd_left z (m : GaussianInt)
  have hgm : g ∣ (m : GaussianInt) := gcd_dvd_right z (m : GaussianInt)
  have hg0 : g ≠ 0 := by
    intro hg
    rw [hg, zero_dvd_iff] at hgm
    have := congr_arg Zsqrtd.re hgm
    simp at this
    omega
  obtain ⟨w, hw⟩ := hgz
  obtain ⟨u, hu⟩ := hgm
  have hwu : IsRelPrime w u := by
    intro c hcw hcu
    have hgc1 : g * c ∣ z := by
      obtain ⟨w', rfl⟩ := hcw
      exact ⟨w', by rw [hw]; ring⟩
    have hgc2 : g * c ∣ (m : GaussianInt) := by
      obtain ⟨u', rfl⟩ := hcu
      exact ⟨u', by rw [hu]; ring⟩
    have hgcd : g * c ∣ g := dvd_gcd hgc1 hgc2
    obtain ⟨k, hk⟩ := hgcd
    have hck : c * k = 1 := mul_left_cancel₀ hg0 (by rw [← mul_assoc, ← hk, mul_one])
    exact isUnit_iff_exists_inv.mpr ⟨k, hck⟩
  have hw_dvd_un : w ∣ u * (n : GaussianInt) := by
    have hzs : z * star z = ((m : GaussianInt) * (n : GaussianInt)) := by
      rw [zsqrtd_mul_star, hz]; push_cast; rfl
    have h2 : g * (w * star z) = g * (u * (n : GaussianInt)) := by
      calc g * (w * star z) = (g * w) * star z := by ring
        _ = z * star z := by rw [← hw]
        _ = (m : GaussianInt) * (n : GaussianInt) := hzs
        _ = (g * u) * (n : GaussianInt) := by rw [← hu]
        _ = g * (u * (n : GaussianInt)) := by ring
    exact ⟨star z, (mul_left_cancel₀ hg0 h2).symm⟩
  have hwn : w ∣ (n : GaussianInt) := hwu.dvd_of_dvd_mul_left hw_dvd_un
  have hgn_dvd : g.norm.natAbs ∣ m * m := by
    have h1 : ((m : GaussianInt)).norm = g.norm * u.norm := by rw [hu, Zsqrtd.norm_mul]
    have h2 : ((m : GaussianInt)).norm = (m * m : ℤ) := by simp [zsqrtd_norm_eq]
    rw [h2] at h1
    exact ⟨u.norm.natAbs, by
      have := congr_arg Int.natAbs h1
      simpa [Int.natAbs_mul] using this⟩
  have hwn_dvd : w.norm.natAbs ∣ n * n := by
    obtain ⟨q, hq⟩ := hwn
    have h1 : ((n : GaussianInt)).norm = w.norm * q.norm := by rw [hq, Zsqrtd.norm_mul]
    have h2 : ((n : GaussianInt)).norm = (n * n : ℤ) := by simp [zsqrtd_norm_eq]
    rw [h2] at h1
    exact ⟨q.norm.natAbs, by
      have := congr_arg Int.natAbs h1
      simpa [Int.natAbs_mul] using this⟩
  have hprod : g.norm.natAbs * w.norm.natAbs = m * n := by
    have h1 : z.norm = g.norm * w.norm := by rw [hw, Zsqrtd.norm_mul]
    rw [hz] at h1
    have := congr_arg Int.natAbs h1
    simpa [Int.natAbs_mul] using this.symm
  have hcop_gn : Nat.Coprime g.norm.natAbs n :=
    (hmn.mul_left hmn).coprime_dvd_left hgn_dvd
  have hcop_wm : Nat.Coprime w.norm.natAbs m :=
    (hmn.symm.mul_left hmn.symm).coprime_dvd_left hwn_dvd
  have hgm_nat : g.norm.natAbs ∣ m :=
    hcop_gn.dvd_of_dvd_mul_right ⟨w.norm.natAbs, hprod.symm⟩
  have hwn_nat : w.norm.natAbs ∣ n :=
    hcop_wm.dvd_of_dvd_mul_left ⟨g.norm.natAbs, by linarith [hprod]⟩
  have hg_le : g.norm.natAbs ≤ m := Nat.le_of_dvd hm hgm_nat
  have hw_le : w.norm.natAbs ≤ n := Nat.le_of_dvd hn hwn_nat
  have hgn_eq : g.norm.natAbs = m := by
    by_contra hne
    have hlt : g.norm.natAbs < m := lt_of_le_of_ne hg_le hne
    have hmul_lt : g.norm.natAbs * w.norm.natAbs < m * n :=
      calc g.norm.natAbs * w.norm.natAbs ≤ g.norm.natAbs * n := Nat.mul_le_mul_left _ hw_le
        _ < m * n := Nat.mul_lt_mul_of_pos_right hlt hn
    omega
  have hwn_eq : w.norm.natAbs = n := by
    rw [hgn_eq] at hprod
    exact Nat.eq_of_mul_eq_mul_left hm hprod
  have hw0 : w ≠ 0 := by
    intro h; subst h; simp at hwn_eq; omega
  refine ⟨q1Rep g, ?_, q1Rep w, ?_, ?_⟩
  · simpa [hgn_eq] using q1Rep_mem_Q1 hg0
  · simpa [hwn_eq] using q1Rep_mem_Q1 hw0
  · rw [hw]
    exact (q1Rep_associated g).mul_mul (q1Rep_associated w)

lemma heckeCoeff_isMultiplicative (d : ℕ) : (heckeCoeff d).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · change heckeCoeffFun d 1 = 1
    have hQ1 : Q1 1 = {1} := by
      ext z
      rw [mem_Q1_iff, Finset.mem_singleton, zsqrtd_norm_eq]
      constructor
      · rintro ⟨hr, hi, hn⟩
        simp only [Nat.cast_one] at hn
        have : z.re = 1 ∧ z.im = 0 := by
          have : z.re ≤ 1 := by nlinarith
          have : z.im ≤ 0 := by nlinarith
          omega
        ext <;> simp [this.1, this.2]
      · rintro rfl; simp
    simp [heckeCoeffFun, heckeSum, hQ1, heckeVal, chi2_one]
  · intro m n hmn
    change heckeCoeffFun d (m * n) = heckeCoeffFun d m * heckeCoeffFun d n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [heckeCoeffFun, heckeSum, Q1]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [heckeCoeffFun, heckeSum, Q1]
    suffices hsum : heckeSum d (m * n) = heckeSum d m * heckeSum d n by
      rw [heckeSum_eq_coe, heckeSum_eq_coe, heckeSum_eq_coe] at hsum
      have := congr_arg Zsqrtd.re hsum
      simpa using this
    unfold heckeSum
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => q1Rep (p.1 * p.2)) ?_ ?_ ?_ ?_).symm
    · intro ⟨z₁, z₂⟩ hp
      rw [Finset.mem_product, mem_Q1_iff, mem_Q1_iff] at hp
      have hz10 : z₁ ≠ 0 := fun h => by rw [h] at hp; simp at hp
      have hz20 : z₂ ≠ 0 := fun h => by rw [h] at hp; simp at hp
      have hmem := q1Rep_mem_Q1 (mul_ne_zero hz10 hz20)
      have hnorm : (z₁ * z₂).norm.natAbs = m * n := by
        rw [Zsqrtd.norm_mul, hp.1.2.2, hp.2.2.2]
        exact Int.natAbs_natCast (m * n)
      rwa [hnorm] at hmem
    · intro ⟨z₁, z₂⟩ hp₁ ⟨w₁, w₂⟩ hp₂ hEq
      rw [Finset.mem_product] at hp₁ hp₂
      have h1 := (mem_Q1_iff.mp hp₁.1).2.2
      have h2 := (mem_Q1_iff.mp hp₁.2).2.2
      have h3 := (mem_Q1_iff.mp hp₂.1).2.2
      have h4 := (mem_Q1_iff.mp hp₂.2).2.2
      have hass : Associated (z₁ * z₂) (w₁ * w₂) :=
        (q1Rep_associated (z₁ * z₂)).symm.trans (hEq ▸ q1Rep_associated (w₁ * w₂))
      have hcop1 : IsRelPrime z₁ w₂ := coprime_of_norm_coprime (by
        rw [h1, h4, Int.natAbs_natCast, Int.natAbs_natCast]; exact hmn)
      have hcop2 : IsRelPrime w₁ z₂ := coprime_of_norm_coprime (by
        rw [h3, h2, Int.natAbs_natCast, Int.natAbs_natCast]; exact hmn)
      have hdvd1 : z₁ ∣ w₁ := hcop1.dvd_of_dvd_mul_right (dvd_trans ⟨z₂, rfl⟩ hass.dvd)
      have hdvd2 : w₁ ∣ z₁ := hcop2.dvd_of_dvd_mul_right (dvd_trans ⟨w₂, rfl⟩ hass.symm.dvd)
      have hzw1 : z₁ = w₁ := eq_of_associated_mem_Q1 hp₁.1 hp₂.1 (associated_of_dvd_dvd hdvd1 hdvd2)
      subst hzw1
      have hz10 : z₁ ≠ 0 := fun h => by rw [h] at h1; simp at h1; omega
      have hass2 : Associated z₂ w₂ := by
        obtain ⟨u, hu⟩ := hass
        exact ⟨u, mul_left_cancel₀ hz10 (by rw [← mul_assoc, hu])⟩
      have hzw2 : z₂ = w₂ := eq_of_associated_mem_Q1 hp₁.2 hp₂.2 hass2
      subst hzw2
      rfl
    · intro z hz
      have hnorm : z.norm = (m * n : ℤ) := by
        simpa [Nat.cast_mul] using (mem_Q1_iff.mp hz).2.2
      obtain ⟨z₁, hz₁, z₂, hz₂, hass⟩ := exists_mul_of_norm_mul hm hn hmn hnorm
      refine ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩, ?_⟩
      have hz10 : z₁ ≠ 0 := fun h => by rw [h] at hz₁; simp [mem_Q1_iff] at hz₁
      have hz20 : z₂ ≠ 0 := fun h => by rw [h] at hz₂; simp [mem_Q1_iff] at hz₂
      have hmem := q1Rep_mem_Q1 (mul_ne_zero hz10 hz20)
      have hnm : (z₁ * z₂).norm.natAbs = m * n := by
        rw [Zsqrtd.norm_mul, (mem_Q1_iff.mp hz₁).2.2, (mem_Q1_iff.mp hz₂).2.2]
        exact Int.natAbs_natCast (m * n)
      rw [hnm] at hmem
      exact eq_of_associated_mem_Q1 hmem hz ((q1Rep_associated _).trans hass)
    · intro ⟨z₁, z₂⟩ _
      rw [heckeVal_q1Rep, heckeVal_mul]

/-! #### Prime-power values of `heckeCoeff d` -/

lemma heckeCoeff_prime_pow_bad {d p k : ℕ} (hk : 0 < k)
    (hbad : p = 2 ∨ (p ∣ d ∧ p.Prime ∧ Odd d)) :
    heckeCoeff d (p ^ k) = 0 := by
  change (heckeSum d (p ^ k)).re = 0
  suffices heckeSum d (p ^ k) = 0 by simp [this]
  apply Finset.sum_eq_zero
  intro z hz
  have hnorm : z.norm = ((p ^ k : ℕ) : ℤ) := (mem_Q1_iff.mp hz).2.2
  unfold heckeVal
  rcases hbad with rfl | ⟨hpd, hp, hd_odd⟩
  · have heven : z.norm % 2 = 0 := by
      rw [hnorm]
      have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
      omega
    simp [chi2, primUnit_eq_zero_of_even heven]
  · have hgcd : ¬ Nat.Coprime z.norm.natAbs d := by
      rw [hnorm, Int.natAbs_natCast]
      intro hcop
      have h1 : p ∣ Nat.gcd (p ^ k) d := Nat.dvd_gcd (dvd_pow_self p hk.ne') hpd
      rw [hcop] at h1
      exact hp.not_dvd_one h1
    have hj : jacobiSym z.norm d = 0 := by
      have h0 : jacobiSym (z.norm.natAbs : ℤ) d = 0 := by
        rw [jacobiSym.eq_zero_iff]
        refine ⟨by rintro rfl; exact Nat.not_odd_zero hd_odd, ?_⟩
        intro hcop
        exact hgcd (by simpa [Int.gcd] using hcop)
      rwa [GaussianInt.abs_natCast_norm] at h0
    simp [hj]

lemma heckeCoeff_prime_pow_three_mod_four {d p k : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hpd : ¬ p ∣ d) :
    heckeCoeff d (p ^ k) = if Even k then (-(p : ℤ)) ^ (k / 2) else 0 := by
  change (heckeSum d (p ^ k)).re = _
  have hQ : ∀ k : ℕ, ∀ z ∈ Q1 (p ^ k), ∃ m, k = 2 * m ∧ z = (p ^ m : GaussianInt) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hz
      rw [mem_Q1_iff] at hz
      rcases hz with ⟨hz1, hz2, hnorm⟩
      rcases k with _ | _ | k
      · refine ⟨0, rfl, ?_⟩
        rw [zsqrtd_norm_eq] at hnorm
        simp only [pow_zero, Nat.cast_one] at hnorm
        have : z.re = 1 ∧ z.im = 0 := by
          have : z.re ≤ 1 := by nlinarith
          have : z.im ≤ 0 := by nlinarith
          omega
        ext <;> simp [this.1, this.2]
      · exfalso
        have hp_dvd : (p : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := by
          rw [zsqrtd_norm_eq] at hnorm
          refine ⟨1, ?_⟩
          have : (p ^ (0 + 1) : ℕ) = p := by simp
          rw [this] at hnorm
          nlinarith
        have : Fact p.Prime := ⟨hp⟩
        have hzero : (z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0 := by
          by_contra hne
          push Not at hne
          have hsq : (z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2 = 0 := by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re ^ 2 + z.im ^ 2) p).mpr hp_dvd
            simpa using this
          have him0 : (z.im : ZMod p) ≠ 0 := by
            intro hi
            rw [hi, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff] at hsq
            exact hne hsq hi
          have hns := ZMod.exists_sq_eq_neg_one_iff (p := p)
          have hsq1 : IsSquare (-1 : ZMod p) :=
            ⟨(z.re : ZMod p) / (z.im : ZMod p), by
              rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 him0)]; linear_combination -hsq⟩
          have := hns.mp hsq1
          omega
        obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hzero.1
        obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hzero.2
        rw [zsqrtd_norm_eq, hr, hs] at hnorm
        have hpp : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) := by
          refine ⟨r * r + s * s, ?_⟩
          have : (p ^ (0 + 1) : ℕ) = p := by simp
          rw [this] at hnorm
          nlinarith
        have hp2 := Int.ofNat_dvd.mp (by simpa using hpp : ((p * p : ℕ) : ℤ) ∣ (p : ℤ))
        have := Nat.le_of_dvd hp.pos hp2
        have := hp.two_le
        nlinarith
      · have hp_dvd : (p : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := by
          rw [zsqrtd_norm_eq] at hnorm
          refine ⟨(p ^ (k + 1) : ℕ), ?_⟩
          have hpow : ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) := by
            push_cast [pow_succ']; rfl
          nlinarith
        have : Fact p.Prime := ⟨hp⟩
        have hzero : (z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0 := by
          by_contra hne
          push Not at hne
          have hsq : (z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2 = 0 := by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re ^ 2 + z.im ^ 2) p).mpr hp_dvd
            simpa using this
          have him0 : (z.im : ZMod p) ≠ 0 := by
            intro hi
            rw [hi, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff] at hsq
            exact hne hsq hi
          have hns := ZMod.exists_sq_eq_neg_one_iff (p := p)
          have hsq1 : IsSquare (-1 : ZMod p) :=
            ⟨(z.re : ZMod p) / (z.im : ZMod p), by
              rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 him0)]; linear_combination -hsq⟩
          have := hns.mp hsq1
          omega
        obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hzero.1
        obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hzero.2
        let w : GaussianInt := ⟨r, s⟩
        have hppos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
        have hw1 : 0 < w.re := by dsimp [w]; nlinarith
        have hw2 : 0 ≤ w.im := by dsimp [w]; nlinarith
        have hwnorm : w.norm = ((p ^ k : ℕ) : ℤ) := by
          rw [zsqrtd_norm_eq] at hnorm ⊢
          dsimp [w]
          have h1 : (p : ℤ) * (p : ℤ) * (r * r + s * s) = (p : ℤ) * (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            have hpow : ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
              push_cast [pow_add, pow_two]; ring
            nlinarith [hnorm, hpow]
          exact mul_left_cancel₀ (mul_ne_zero hppos.ne' hppos.ne') h1
        obtain ⟨m, rfl, hweq⟩ := ih k (by omega) w (mem_Q1_iff.mpr ⟨hw1, hw2, hwnorm⟩)
        refine ⟨m + 1, by omega, ?_⟩
        have hz_eq : z = (p : GaussianInt) * w := by ext <;> simp [w, hr, hs]
        rw [hz_eq, hweq, pow_succ']
  have hval_p : heckeVal d (p : GaussianInt) = -((p : ℤ) : GaussianInt) := by
    have hp_prim : isPrimary (-(p : GaussianInt)) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
    have hchi : chi2 (p : GaussianInt) = -1 := by
      have hpu : primUnit (p : GaussianInt) = -1 :=
        primUnit_eq_of_isPrimary isUnit_one.neg (by simpa using hp_prim)
      rw [chi2, hpu, neg_mul, one_mul, neg_mul, one_mul]
      have : chi2Prim (-(p : GaussianInt)) = 1 := by simp [chi2Prim]
      rw [this]
    have hj : jacobiSym ((p : GaussianInt)).norm d = 1 := by
      have hnormp : ((p : GaussianInt)).norm = (p : ℤ) * (p : ℤ) := by simp [zsqrtd_norm_eq]
      rw [hnormp, jacobiSym.mul_left, ← sq, jacobiSym.sq_one]
      have hcop := hp.coprime_iff_not_dvd.mpr hpd
      simpa [Int.gcd] using hcop
    unfold heckeVal
    rw [hj, hchi]
    simp
  have hval_pm : ∀ m : ℕ, heckeVal d ((p : GaussianInt) ^ m) = (-(p : ℤ) : GaussianInt) ^ m := by
    intro m
    induction m with
    | zero => simp [heckeVal, chi2_one]
    | succ m ih => rw [pow_succ, heckeVal_mul, ih, hval_p, pow_succ]
  by_cases hev : Even k
  · rw [if_pos hev]
    obtain ⟨m, rfl⟩ := hev
    have hQeq : Q1 (p ^ (m + m)) = {(p ^ m : GaussianInt)} := by
      ext z
      rw [Finset.mem_singleton]
      constructor
      · intro hz
        obtain ⟨m', hm', rfl⟩ := hQ (m + m) z hz
        have : m' = m := by omega
        subst this; rfl
      · rintro rfl
        rw [mem_Q1_iff]
        have hcoe : ((p : GaussianInt) ^ m) = (((p ^ m : ℕ) : ℤ) : GaussianInt) := by
          push_cast; rfl
        rw [hcoe]
        refine ⟨?_, ?_, ?_⟩
        · rw [Zsqrtd.re_intCast]; exact Nat.cast_pos.mpr (pow_pos hp.pos m)
        · rw [Zsqrtd.im_intCast]
        · rw [zsqrtd_norm_eq, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
          push_cast [pow_add]; ring
    rw [heckeSum, hQeq, Finset.sum_singleton, hval_pm m, show (m + m) / 2 = m by omega]
    have hcast : ((-(p : ℤ) : GaussianInt) ^ m) = (((-(p : ℤ)) ^ m : ℤ) : GaussianInt) := by
      push_cast; rfl
    rw [hcast, Zsqrtd.re_intCast]
  · rw [if_neg hev]
    have hQe : Q1 (p ^ k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨m, rfl, _⟩ := hQ k z hz
      exact hev ⟨m, by omega⟩
    simp [heckeSum, hQe]

lemma heckeCoeff_prime_pow_one_mod_four {d p : ℕ} (hp : p.Prime)
    {π : GaussianInt} (hπ_norm : π.norm = (p : ℤ)) (hπ_prim : isPrimary π) :
    ∀ k : ℕ, heckeSum d (p ^ k) =
      ∑ j ∈ Finset.range (k + 1), (heckeVal d π) ^ j * (star (heckeVal d π)) ^ (k - j) := by
  have hπ_prime : Prime π := by
    rw [← irreducible_iff_prime]
    refine ⟨?_, ?_⟩
    · intro hu
      have h1 := (zsqrtd_norm_eq_one_iff π).mpr hu
      have := hp.two_le
      omega
    · intro a b hab
      have hnm : a.norm.natAbs * b.norm.natAbs = p := by
        have h1 : (a * b).norm = (p : ℤ) := hab ▸ hπ_norm
        rw [Zsqrtd.norm_mul] at h1
        have := congr_arg Int.natAbs h1
        simpa [Int.natAbs_mul] using this
      rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnm.symm⟩ with ha1 | hap
      · left; exact Zsqrtd.norm_eq_one_iff.mp ha1
      · right
        have hb1 : b.norm.natAbs = 1 := by nlinarith [hp.pos]
        exact Zsqrtd.norm_eq_one_iff.mp hb1
  have hstar_prime : Prime (star π) := by
    rw [← irreducible_iff_prime]
    refine ⟨?_, ?_⟩
    · intro hu
      have h1 := (zsqrtd_norm_eq_one_iff (star π)).mpr hu
      rw [Zsqrtd.norm_conj] at h1
      have := hp.two_le
      omega
    · intro a b hab
      have hnm : a.norm.natAbs * b.norm.natAbs = p := by
        have h1 : (a * b).norm = (p : ℤ) := by rw [← hab, Zsqrtd.norm_conj, hπ_norm]
        rw [Zsqrtd.norm_mul] at h1
        have := congr_arg Int.natAbs h1
        simpa [Int.natAbs_mul] using this
      rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnm.symm⟩ with ha1 | hap
      · left; exact Zsqrtd.norm_eq_one_iff.mp ha1
      · right
        have hb1 : b.norm.natAbs = 1 := by nlinarith [hp.pos]
        exact Zsqrtd.norm_eq_one_iff.mp hb1
  have hnot_ass : ¬ Associated π (star π) := by
    intro ⟨u, hu⟩
    rcases (isUnit_iff_mem (u : GaussianInt)).mp u.isUnit with hu1 | hu1 | hu1 | hu1
    · rw [hu1, mul_one] at hu
      have him : π.im = 0 := by have := congr_arg Zsqrtd.im hu; simp at this; omega
      rw [zsqrtd_norm_eq, him, mul_zero, add_zero] at hπ_norm
      have : π.re.natAbs * π.re.natAbs = p := by
        have := congr_arg Int.natAbs hπ_norm; simpa [Int.natAbs_mul] using this
      rcases hp.eq_one_or_self_of_dvd π.re.natAbs ⟨π.re.natAbs, this.symm⟩ with h1 | h2
      · nlinarith [hp.two_le]
      · nlinarith [hp.two_le]
    · rw [hu1, mul_neg, mul_one] at hu
      have hre : π.re = 0 := by have := congr_arg Zsqrtd.re hu; simp at this; omega
      rcases hπ_prim with ⟨ha, _, _⟩; omega
    · rw [hu1] at hu
      have hre := congr_arg Zsqrtd.re hu
      simp [Zsqrtd.re_mul] at hre
      rcases hπ_prim with ⟨ha, hb, _⟩; omega
    · rw [hu1] at hu
      have hre := congr_arg Zsqrtd.re hu
      simp [Zsqrtd.re_mul] at hre
      rcases hπ_prim with ⟨ha, hb, _⟩; omega
  have hfac : ∀ k : ℕ, ∀ z : GaussianInt, z.norm = ((p ^ k : ℕ) : ℤ) →
      ∃ j ≤ k, Associated z (π ^ j * (star π) ^ (k - j)) := by
    intro k
    induction k with
    | zero =>
      intro z hz
      refine ⟨0, le_rfl, ?_⟩
      simp only [pow_zero]
      have hu : IsUnit z := (zsqrtd_norm_eq_one_iff z).mp (by simpa using hz)
      exact ⟨hu.unit⁻¹, by simp⟩
    | succ k ih =>
      intro z hz
      have hmul : z * star z = (π * star π) ^ (k + 1) := by
        rw [zsqrtd_mul_star, hz, zsqrtd_mul_star, hπ_norm]; push_cast; rfl
      have hπ_dvd : π ∣ z * star z := by
        rw [hmul, mul_pow, pow_succ]
        exact ⟨π ^ k * (star π) ^ (k + 1), by ring⟩
      rcases hπ_prime.dvd_or_dvd hπ_dvd with h1 | h2
      · obtain ⟨w, rfl⟩ := h1
        have hwn : w.norm = ((p ^ k : ℕ) : ℤ) := by
          rw [Zsqrtd.norm_mul, hπ_norm] at hz
          have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            push_cast [pow_succ']; rfl
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (hz.trans hpow)
        obtain ⟨j, hj, hass⟩ := ih w hwn
        refine ⟨j + 1, by omega, ?_⟩
        have hsub : k + 1 - (j + 1) = k - j := by omega
        rw [hsub, pow_succ', mul_assoc]
        exact (Associated.refl π).mul_mul hass
      · have hs_dvd : star π ∣ z := by
          obtain ⟨q, hq⟩ := h2
          refine ⟨star q, ?_⟩
          have := congr_arg star hq
          simpa [mul_comm] using this
        obtain ⟨w, rfl⟩ := hs_dvd
        have hwn : w.norm = ((p ^ k : ℕ) : ℤ) := by
          rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπ_norm] at hz
          have hpow : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            push_cast [pow_succ']; rfl
          exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (hz.trans hpow)
        obtain ⟨j, hj, hass⟩ := ih w hwn
        refine ⟨j, by omega, ?_⟩
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, pow_succ', ← mul_left_comm]
        exact (Associated.refl (star π)).mul_mul hass
  have hj_inj : ∀ k : ℕ, ∀ j₁ ≤ k, ∀ j₂ ≤ k,
      Associated (π ^ j₁ * (star π) ^ (k - j₁)) (π ^ j₂ * (star π) ^ (k - j₂)) → j₁ = j₂ := by
    intro k j₁ hj₁ j₂ hj₂ hass
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ hj₂ j₁ hj₁ hass.symm (Ne.symm hne) (by omega)
    obtain ⟨u, hu⟩ := hass
    have hcancel : (star π) ^ (j₂ - j₁) * (u : GaussianInt) = π ^ (j₂ - j₁) := by
      have h1 : π ^ j₁ * (star π) ^ (k - j₂) * ((star π) ^ (j₂ - j₁) * (u : GaussianInt)) =
          π ^ j₁ * (star π) ^ (k - j₂) * (π ^ (j₂ - j₁)) := by
        calc π ^ j₁ * (star π) ^ (k - j₂) * ((star π) ^ (j₂ - j₁) * (u : GaussianInt))
            = π ^ j₁ * ((star π) ^ (k - j₂) * (star π) ^ (j₂ - j₁)) * (u : GaussianInt) := by ring
          _ = π ^ j₁ * (star π) ^ (k - j₁) * (u : GaussianInt) := by
              rw [← pow_add, show k - j₂ + (j₂ - j₁) = k - j₁ by omega]
          _ = π ^ j₂ * (star π) ^ (k - j₂) := hu
          _ = (π ^ j₁ * π ^ (j₂ - j₁)) * (star π) ^ (k - j₂) := by
              rw [← pow_add, show j₁ + (j₂ - j₁) = j₂ by omega]
          _ = π ^ j₁ * (star π) ^ (k - j₂) * π ^ (j₂ - j₁) := by ring
      have hne0 : π ^ j₁ * (star π) ^ (k - j₂) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hstar_prime.ne_zero)
      exact mul_left_cancel₀ hne0 h1
    have hdvd : star π ∣ π ^ (j₂ - j₁) := by
      rw [← hcancel]
      exact dvd_mul_of_dvd_left (dvd_pow_self (star π) (by omega)) _
    have hsp : star π ∣ π := hstar_prime.dvd_of_dvd_pow hdvd
    have hps : π ∣ star π := by
      obtain ⟨q, hq⟩ := hsp
      have := congr_arg star hq
      exact ⟨star q, by simpa [mul_comm] using this⟩
    exact hnot_ass (associated_of_dvd_dvd hps hsp)
  intro k
  unfold heckeSum
  refine (Finset.sum_bij (fun j _ => q1Rep (π ^ j * (star π) ^ (k - j))) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_range] at hj
    have hne0 : π ^ j * (star π) ^ (k - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hstar_prime.ne_zero)
    have hmem := q1Rep_mem_Q1 hne0
    have hnorm : (π ^ j * (star π) ^ (k - j)).norm.natAbs = p ^ k := by
      rw [Zsqrtd.norm_mul, zsqrtd_norm_pow, zsqrtd_norm_pow, Zsqrtd.norm_conj, hπ_norm,
        ← pow_add, show j + (k - j) = k by omega]
      exact Int.natAbs_natCast (p ^ k)
    rwa [hnorm] at hmem
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [Finset.mem_range] at hj₁ hj₂
    have hass : Associated (π ^ j₁ * (star π) ^ (k - j₁)) (π ^ j₂ * (star π) ^ (k - j₂)) :=
      (q1Rep_associated _).symm.trans (hEq ▸ q1Rep_associated _)
    exact hj_inj k j₁ (by omega) j₂ (by omega) hass
  · intro z hz
    obtain ⟨j, hj, hass⟩ := hfac k z (mem_Q1_iff.mp hz).2.2
    refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
    have hne0 : π ^ j * (star π) ^ (k - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ_prime.ne_zero) (pow_ne_zero _ hstar_prime.ne_zero)
    have hmem := q1Rep_mem_Q1 hne0
    have hnorm : (π ^ j * (star π) ^ (k - j)).norm.natAbs = p ^ k := by
      rw [Zsqrtd.norm_mul, zsqrtd_norm_pow, zsqrtd_norm_pow, Zsqrtd.norm_conj, hπ_norm,
        ← pow_add, show j + (k - j) = k by omega]
      exact Int.natAbs_natCast (p ^ k)
    rw [hnorm] at hmem
    exact eq_of_associated_mem_Q1 hmem hz ((q1Rep_associated _).trans hass.symm)
  · intro j _
    rw [heckeVal_q1Rep, heckeVal_mul]
    have hpow : ∀ (x : GaussianInt) (n : ℕ), heckeVal d (x ^ n) = (heckeVal d x) ^ n := by
      intro x n
      induction n with
      | zero => simp [heckeVal, chi2_one]
      | succ n ih => rw [pow_succ, heckeVal_mul, ih, pow_succ]
    rw [hpow, hpow, heckeVal_star]

lemma heckeCoeff_prime_pow_recurrence_one_mod_four {d p : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    {π : GaussianInt} (hπ_norm : π.norm = (p : ℤ)) (hπ_prim : isPrimary π) (k : ℕ) :
    heckeCoeff d (p ^ (k + 2)) =
      heckeCoeff d p * heckeCoeff d (p ^ (k + 1)) - (p : ℤ) * heckeCoeff d (p ^ k) := by
  let α := heckeVal d π
  let β := star α
  have hsum : ∀ n, heckeSum d (p ^ n) = ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j) :=
    heckeCoeff_prime_pow_one_mod_four hp hπ_norm hπ_prim
  have hαβ : α * β = (p : GaussianInt) := by
    rw [zsqrtd_mul_star]
    have hαn : α.norm = (p : ℤ) := by
      dsimp [α, heckeVal]
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hπ_norm]
      have hchi_n : (chi2 π).norm = 1 := by
        rw [chi2_of_isPrimary hπ_prim]
        exact (zsqrtd_norm_eq_one_iff _).mpr (chi2Prim_isUnit π)
      have hj_sq : (((jacobiSym (p : ℤ) d : ℤ) : GaussianInt)).norm = 1 := by
        have hjne : jacobiSym (p : ℤ) d ≠ 0 := by
          intro h0
          rcases (jacobiSym.eq_zero_iff).mp h0 with ⟨_, hnc⟩
          exact hnc (by simpa [Int.gcd] using hp.coprime_iff_not_dvd.mpr hpd)
        have hval : jacobiSym (p : ℤ) d = 1 ∨ jacobiSym (p : ℤ) d = -1 := by
          rcases jacobiSym.trichotomy (p : ℤ) d with h | h | h
          · exact False.elim (hjne h)
          · exact Or.inl h
          · exact Or.inr h
        rcases hval with h | h <;> simp [h, zsqrtd_norm_eq]
      rw [hj_sq, hchi_n]; ring
    rw [hαn]; push_cast; rfl
  have hap : (heckeCoeff d p : GaussianInt) = α + β := by
    have h1 := hsum 1
    rw [pow_one, heckeSum_eq_coe] at h1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simpa [heckeCoeff, add_comm] using h1
  suffices hrec : heckeSum d (p ^ (k + 2)) =
      (heckeCoeff d p : GaussianInt) * heckeSum d (p ^ (k + 1)) - (p : GaussianInt) * heckeSum d (p ^ k) by
    rw [heckeSum_eq_coe, heckeSum_eq_coe, heckeSum_eq_coe] at hrec
    have := congr_arg Zsqrtd.re hrec
    simpa [heckeCoeff] using this
  rw [hsum (k + 2), hsum (k + 1), hsum k, hap, ← hαβ]
  have h1 : (α + β) * ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j) =
      (∑ j ∈ Finset.range (k + 2), α ^ (j + 1) * β ^ (k + 1 - j)) +
      (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 2 - j)) := by
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show k + 2 - j = (k + 1 - j) + 1 by omega, pow_succ]; ring
  have h2 : ∑ j ∈ Finset.range (k + 3), α ^ j * β ^ (k + 2 - j) =
      β ^ (k + 2) + ∑ j ∈ Finset.range (k + 2), α ^ (j + 1) * β ^ (k + 1 - j) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have h3 : ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 2 - j) =
      β ^ (k + 2) + α * β * ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
    rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show k + 2 - (j + 1) = (k - j) + 1 by omega, pow_succ, pow_succ]; ring
  rw [h1, h2, h3]
  ring

/-! #### Elementary bounds on `heckeCoeff d n` -/

lemma abs_heckeVal_re_le (d : ℕ) (z : GaussianInt) : |(heckeVal d z).re| ≤ max |z.re| |z.im| := by
  unfold heckeVal
  have hj : |jacobiSym z.norm d| ≤ 1 := by
    rcases jacobiSym.trichotomy z.norm d with h | h | h <;> simp [h]
  have hchi : chi2 z = 0 ∨ chi2 z = 1 ∨ chi2 z = -1 ∨ chi2 z = ⟨0, 1⟩ ∨ chi2 z = ⟨0, -1⟩ := by
    rcases Int.emod_two_eq_zero_or_one z.norm with h | h
    · left; simp [chi2, primUnit_eq_zero_of_even h]
    · right
      obtain ⟨hu, _⟩ := primUnit_isUnit_of_odd h
      exact (isUnit_iff_mem _).mp (hu.mul (chi2Prim_isUnit _))
  rcases hchi with h | h | h | h | h
  · simp [h]
  · simp only [h, mul_one, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero,
      zero_mul, add_zero, abs_mul]
    calc |jacobiSym z.norm d| * |z.re| ≤ 1 * |z.re| :=
          mul_le_mul_of_nonneg_right hj (abs_nonneg _)
      _ = |z.re| := one_mul _
      _ ≤ max |z.re| |z.im| := le_max_left _ _
  · simp only [h, mul_neg, mul_one, neg_mul, Zsqrtd.re_neg, Zsqrtd.re_mul, Zsqrtd.re_intCast,
      Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero, abs_neg, abs_mul]
    calc |jacobiSym z.norm d| * |z.re| ≤ 1 * |z.re| :=
          mul_le_mul_of_nonneg_right hj (abs_nonneg _)
      _ = |z.re| := one_mul _
      _ ≤ max |z.re| |z.im| := le_max_left _ _
  · simp only [h, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero,
      zero_mul, add_zero, zero_add, mul_one, neg_mul, one_mul, abs_neg, abs_mul]
    calc |jacobiSym z.norm d| * |z.im| ≤ 1 * |z.im| :=
          mul_le_mul_of_nonneg_right hj (abs_nonneg _)
      _ = |z.im| := one_mul _
      _ ≤ max |z.re| |z.im| := le_max_right _ _
  · simp only [h, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero,
      zero_mul, add_zero, zero_add, mul_neg, mul_one, neg_mul, neg_neg, one_mul, neg_zero, abs_mul]
    calc |jacobiSym z.norm d| * |z.im| ≤ 1 * |z.im| :=
          mul_le_mul_of_nonneg_right hj (abs_nonneg _)
      _ = |z.im| := one_mul _
      _ ≤ max |z.re| |z.im| := le_max_right _ _

lemma abs_heckeCoeff_le_self (d n : ℕ) : |heckeCoeff d n| ≤ (n : ℤ) := by
  change |(heckeSum d n).re| ≤ (n : ℤ)
  have hre_sum : (heckeSum d n).re = ∑ z ∈ Q1 n, (heckeVal d z).re := by
    unfold heckeSum
    generalize Q1 n = s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Zsqrtd.re_add, ih, Finset.sum_cons]
  rw [hre_sum]
  have hcard : (Q1 n).card ≤ Nat.sqrt n := by
    have hinj : Set.InjOn (fun z : GaussianInt => z.re) (Q1 n : Set GaussianInt) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [Finset.mem_coe, mem_Q1_iff] at hz₁ hz₂
      rw [zsqrtd_norm_eq] at hz₁ hz₂
      have him : z₁.im = z₂.im := by nlinarith
      ext <;> assumption
    have hsub : (Q1 n).image (fun z : GaussianInt => z.re) ⊆ Finset.Icc (1 : ℤ) (Nat.sqrt n) := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      rw [mem_Q1_iff] at hz
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      have hsq : z.re.toNat * z.re.toNat ≤ n := by
        have : z.re * z.re ≤ (n : ℤ) := by rw [zsqrtd_norm_eq] at hz; nlinarith
        have hcast : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg (by omega)
        zify; rw [hcast]; exact this
      have := Nat.le_sqrt.mpr hsq
      omega
    calc (Q1 n).card = ((Q1 n).image (fun z : GaussianInt => z.re)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (1 : ℤ) (Nat.sqrt n)).card := Finset.card_le_card hsub
      _ = Nat.sqrt n := by simp [Int.card_Icc]
  calc |∑ z ∈ Q1 n, (heckeVal d z).re|
      ≤ ∑ z ∈ Q1 n, |(heckeVal d z).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Q1 n, (Nat.sqrt n : ℤ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        have h1 := abs_heckeVal_re_le d z
        rw [mem_Q1_iff] at hz
        have hr : |z.re| ≤ Nat.sqrt n := by
          rw [abs_of_pos hz.1]
          have hsq : z.re.toNat * z.re.toNat ≤ n := by
            have : z.re * z.re ≤ (n : ℤ) := by rw [zsqrtd_norm_eq] at hz; nlinarith
            have hcast : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg (by omega)
            zify; rw [hcast]; exact this
          have := Nat.le_sqrt.mpr hsq; omega
        have hi : |z.im| ≤ Nat.sqrt n := by
          rw [abs_of_nonneg hz.2.1]
          have hsq : z.im.toNat * z.im.toNat ≤ n := by
            have : z.im * z.im ≤ (n : ℤ) := by rw [zsqrtd_norm_eq] at hz; nlinarith
            have hcast : (z.im.toNat : ℤ) = z.im := Int.toNat_of_nonneg hz.2.1
            zify; rw [hcast]; exact this
          have := Nat.le_sqrt.mpr hsq; omega
        exact h1.trans (max_le hr hi)
    _ = ((Q1 n).card : ℤ) * (Nat.sqrt n : ℤ) := by simp
    _ ≤ (Nat.sqrt n : ℤ) * (Nat.sqrt n : ℤ) := by gcongr
    _ ≤ (n : ℤ) := by exact_mod_cast Nat.sqrt_le n

lemma heckeCoeff_prime_pow_bound {d p : ℕ} (hd : Odd d) (hp : p.Prime) (k : ℕ) :
    |(heckeCoeff d (p ^ k) : ℝ)| ≤ ((k + 1 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  rcases k with _ | k
  · simp [(heckeCoeff_isMultiplicative d).map_one]
  · by_cases hbad : p = 2 ∨ p ∣ d
    · have h0 : heckeCoeff d (p ^ (k + 1)) = 0 := by
        apply heckeCoeff_prime_pow_bad (Nat.succ_pos k)
        rcases hbad with rfl | hpd
        · exact Or.inl rfl
        · exact Or.inr ⟨hpd, hp, hd⟩
      rw [h0, Int.cast_zero, abs_zero]
      positivity
    · push Not at hbad
      rcases hbad with ⟨hp2, hpd⟩
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        have := hp.eq_two_or_odd
        omega
      rcases hp_mod with hp1 | hp3
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
        let z0 : GaussianInt := ⟨(x : ℤ), (y : ℤ)⟩
        have hz0_norm : z0.norm = (p : ℤ) := by
          rw [zsqrtd_norm_eq]; dsimp [z0]; exact_mod_cast (by linarith : x * x + y * y = p)
        have hz0_odd : z0.norm % 2 = 1 := by rw [hz0_norm]; omega
        obtain ⟨hu, hprim⟩ := primUnit_isUnit_of_odd hz0_odd
        let π := primUnit z0 * z0
        have hπ_norm : π.norm = (p : ℤ) := by
          dsimp [π]
          rw [Zsqrtd.norm_mul, (zsqrtd_norm_eq_one_iff _).mpr hu, one_mul, hz0_norm]
        have hsum := heckeCoeff_prime_pow_one_mod_four (d := d) hp hπ_norm hprim (k + 1)
        have hre_eq : (heckeCoeff d (p ^ (k + 1)) : ℝ) =
            ∑ j ∈ Finset.range (k + 2),
              (((heckeVal d π) ^ j * (star (heckeVal d π)) ^ (k + 1 - j)).re : ℝ) := by
          change ((heckeSum d (p ^ (k + 1))).re : ℝ) = _
          rw [hsum]
          have hre_s : ∀ (s : Finset ℕ) (f : ℕ → GaussianInt),
              (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re := by
            intro s f
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.sum_cons, Zsqrtd.re_add, ih, Finset.sum_cons]
          rw [hre_s]
          push_cast; rfl
        rw [hre_eq]
        have hα_norm : (heckeVal d π).norm ≤ (p : ℤ) := by
          unfold heckeVal
          rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hπ_norm]
          have hchi_n : (chi2 π).norm = 1 := by
            rw [chi2_of_isPrimary hprim]
            exact (zsqrtd_norm_eq_one_iff _).mpr (chi2Prim_isUnit π)
          have hj_le : (((jacobiSym (p : ℤ) d : ℤ) : GaussianInt)).norm ≤ 1 := by
            rcases jacobiSym.trichotomy (p : ℤ) d with h | h | h <;> simp [h, zsqrtd_norm_eq]
          rw [hchi_n, mul_one]
          nlinarith [hp.pos]
        have hterm : ∀ j ∈ Finset.range (k + 2),
            |(((heckeVal d π) ^ j * (star (heckeVal d π)) ^ (k + 1 - j)).re : ℝ)| ≤
              ((p ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          intro j hj
          rw [Finset.mem_range] at hj
          let w := (heckeVal d π) ^ j * (star (heckeVal d π)) ^ (k + 1 - j)
          have hw_norm : w.norm ≤ ((p ^ (k + 1) : ℕ) : ℤ) := by
            dsimp [w]
            rw [Zsqrtd.norm_mul, zsqrtd_norm_pow, zsqrtd_norm_pow, Zsqrtd.norm_conj, ← pow_add,
              show j + (k + 1 - j) = k + 1 by omega]
            have hnn := GaussianInt.norm_nonneg (heckeVal d π)
            have h1 := pow_le_pow_left₀ hnn hα_norm (k + 1)
            simpa using h1
          have hre_sq : ((w.re : ℝ)) ^ 2 ≤ ((p ^ (k + 1) : ℕ) : ℝ) := by
            have h1 : w.re * w.re ≤ w.norm := by rw [zsqrtd_norm_eq]; nlinarith
            have h2 : w.re * w.re ≤ ((p ^ (k + 1) : ℕ) : ℤ) := h1.trans hw_norm
            have h3 : ((w.re : ℝ)) * ((w.re : ℝ)) ≤ ((p ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast h2
            linarith [sq (w.re : ℝ)]
          rw [← Real.sqrt_eq_rpow]
          exact Real.abs_le_sqrt hre_sq
        calc |∑ j ∈ Finset.range (k + 2),
              (((heckeVal d π) ^ j * (star (heckeVal d π)) ^ (k + 1 - j)).re : ℝ)|
            ≤ ∑ j ∈ Finset.range (k + 2),
              |(((heckeVal d π) ^ j * (star (heckeVal d π)) ^ (k + 1 - j)).re : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range (k + 2), ((p ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
                Finset.sum_le_sum hterm
          _ = ((k + 1 + 1 : ℕ) : ℝ) * ((p ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [heckeCoeff_prime_pow_three_mod_four hp hp3 hpd]
        split_ifs with hev
        · obtain ⟨m, hm⟩ := hev
          have hdiv : (k + 1) / 2 = m := by omega
          rw [hdiv]
          have habs : |(((-(p : ℤ)) ^ m : ℤ) : ℝ)| = (p : ℝ) ^ m := by
            push_cast
            rw [abs_pow, abs_neg, abs_of_nonneg (Nat.cast_nonneg p)]
          rw [habs]
          have hpow : ((p ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ m := by
            rw [hm, show m + m = m * 2 by omega, pow_mul, Nat.cast_pow, Nat.cast_pow,
              ← Real.rpow_natCast ((p : ℝ) ^ m) 2, ← Real.rpow_mul (by positivity)]
            norm_num
          rw [hpow]
          have h1 : (1 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + 1)
          nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) m]
        · rw [Int.cast_zero, abs_zero]
          positivity

lemma heckeCoeff_bound_rpow {d : ℕ} (hd : Odd d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      |(heckeCoeff d n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε) := by
  let B : ℝ := max 1 (1 / (ε * Real.log 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hεlog : 0 < ε * Real.log 2 := mul_pos hε hlog2
  let N : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε)) + 1
  refine ⟨B ^ N, pow_pos hB0 N, ?_⟩
  have hpk : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |(heckeCoeff d (p ^ k) : ℝ)| ≤
        (if p < N then B else 1) * ((p ^ k : ℕ) : ℝ) ^ (1 / 2 + ε) := by
    intro p hp k
    rcases k with _ | k
    · simp only [pow_zero, (heckeCoeff_isMultiplicative d).map_one, Int.cast_one, abs_one,
        Nat.cast_one, Real.one_rpow, mul_one]
      split_ifs <;> linarith
    · have h1 := heckeCoeff_prime_pow_bound hd hp (k + 1)
      have hsplit : ((p ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 + ε) =
          ((p ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((p ^ (k + 1) : ℕ) : ℝ) ^ ε :=
        Real.rpow_add (Nat.cast_pos.mpr (pow_pos hp.pos _)) _ _
      rw [hsplit, ← mul_assoc]
      refine h1.trans ?_
      rw [mul_comm (if p < N then B else 1), mul_assoc, mul_comm (((p ^ (k + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hpe_pos : 0 < ((p ^ (k + 1) : ℕ) : ℝ) ^ ε :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos _)) ε
      split_ifs with hlt
      · -- `p < N`: use `(p^(k+1))^ε ≥ 2^((k+1)*ε) ≥ 1 + (k+1)*ε*log 2`
        have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hpow_ge : (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (ε * Real.log 2) ≤
            ((p ^ (k + 1) : ℕ) : ℝ) ^ ε := by
          calc (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (ε * Real.log 2)
              ≤ Real.exp (((k + 1 : ℕ) : ℝ) * (ε * Real.log 2)) := by
                linarith [Real.add_one_le_exp (((k + 1 : ℕ) : ℝ) * (ε * Real.log 2))]
            _ = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ε) := by
                rw [Real.rpow_def_of_pos zero_lt_two]; ring_nf
            _ ≤ (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ε) :=
                Real.rpow_le_rpow zero_le_two h2p (by positivity)
            _ = ((p ^ (k + 1) : ℕ) : ℝ) ^ ε := by
                rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (k + 1),
                  ← Real.rpow_mul (Nat.cast_nonneg p)]
        have hB_ge : 1 / (ε * Real.log 2) ≤ B := le_max_right _ _
        have hprod : ((k + 1 + 1 : ℕ) : ℝ) ≤ B * (1 + ((k + 1 : ℕ) : ℝ) * (ε * Real.log 2)) := by
          have h1' : (1 : ℝ) ≤ B * 1 := by linarith
          have h2' : ((k + 1 : ℕ) : ℝ) ≤ B * (((k + 1 : ℕ) : ℝ) * (ε * Real.log 2)) := by
            have hBmul : (1 : ℝ) ≤ B * (ε * Real.log 2) := (div_le_iff₀ hεlog).mp hB_ge
            nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
          have hadd : ((k + 1 + 1 : ℕ) : ℝ) = 1 + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          linarith
        calc ((k + 1 + 1 : ℕ) : ℝ) ≤ B * (1 + ((k + 1 : ℕ) : ℝ) * (ε * Real.log 2)) := hprod
          _ ≤ B * ((p ^ (k + 1) : ℕ) : ℝ) ^ ε := mul_le_mul_of_nonneg_left hpow_ge hB0.le
      · -- `N ≤ p`: `2 ≤ p^ε`, so `k + 2 ≤ 2^(k+1) ≤ (p^(k+1))^ε`
        rw [one_mul]
        have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
          have h1 : (2 : ℝ) ^ (1 / ε) ≤ (Nat.ceil ((2 : ℝ) ^ (1 / ε)) : ℝ) := Nat.le_ceil _
          have h2 : Nat.ceil ((2 : ℝ) ^ (1 / ε)) ≤ p := by omega
          exact h1.trans (Nat.cast_le.mpr h2)
        have h2_le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
          have hpow := Real.rpow_le_rpow (by positivity) hp_ge hε.le
          rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
          exact hpow
        have hk2 : ((k + 1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast (by
            clear h1 hsplit hpe_pos hlt hp_ge h2_le hB1 hB0 hlog2 hεlog
            induction k with
            | zero => norm_num
            | succ k ih =>
              calc k + 1 + 1 + 1 ≤ 2 * (k + 1 + 1) := by omega
                _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
                _ = 2 ^ (k + 2) := by ring : k + 1 + 1 ≤ 2 ^ (k + 1))
        calc ((k + 1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := hk2
          _ ≤ ((p : ℝ) ^ ε) ^ (k + 1) := pow_le_pow_left₀ zero_le_two h2_le (k + 1)
          _ = ((p ^ (k + 1) : ℕ) : ℝ) ^ ε := by
              rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ ε) (k + 1),
                ← Real.rpow_natCast (p : ℝ) (k + 1), ← Real.rpow_mul (Nat.cast_nonneg p),
                ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
  intro n hn
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h1 := Nat.prod_factorization_pow_eq_self hn.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using h1
  have hmul : heckeCoeff d n = ∏ p ∈ n.primeFactors, heckeCoeff d (p ^ n.factorization p) := by
    conv_lhs => rw [← hfac]
    exact (heckeCoeff_isMultiplicative d).map_prod (g := fun p => p ^ n.factorization p)
      (s := n.primeFactors) fun p hp q hq hpq =>
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  rw [hmul, Int.cast_prod, Finset.abs_prod]
  have hprod_le : ∏ p ∈ n.primeFactors, |(heckeCoeff d (p ^ n.factorization p) : ℝ)| ≤
      ∏ p ∈ n.primeFactors, ((if p < N then B else 1) * ((p ^ n.factorization p : ℕ) : ℝ) ^ (1 / 2 + ε)) := by
    refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
    exact hpk p (Nat.prime_of_mem_primeFactors hp) (n.factorization p)
  rw [Finset.prod_mul_distrib] at hprod_le
  have hprod_rpow : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ (1 / 2 + ε) =
      (n : ℝ) ^ (1 / 2 + ε) := by
    conv_rhs => rw [← hfac]
    rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  have hprod_B : ∏ p ∈ n.primeFactors, (if p < N then B else 1) ≤ B ^ N := by
    have hsub : n.primeFactors.filter (· < N) ⊆ Finset.range N := by
      intro p hp; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hp).2
    calc ∏ p ∈ n.primeFactors, (if p < N then B else 1)
        = ∏ _ ∈ n.primeFactors.filter (· < N), B := by rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      _ = B ^ (n.primeFactors.filter (· < N)).card := Finset.prod_const B
      _ ≤ B ^ (Finset.range N).card := pow_le_pow_right₀ hB1 (Finset.card_le_card hsub)
      _ = B ^ N := by simp
  rw [hprod_rpow] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_right hprod_B (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-! ### Stage 2A: Point counting on `y^2 = x^3 + 2 d^2 x` over `ZMod p` -/

lemma quartic_mod8_check (a8 b8 ba8 : Fin 8)
    (ha : a8.val % 2 = 1) (hb : b8.val % 2 = 0) (hab : (a8.val + b8.val) % 4 = 1)
    (hba : ba8.val = (b8.val + 8 - a8.val) % 8 ∨ ba8.val = (a8.val + 8 - b8.val) % 8) :
    ((sgn4 b8.val * sgn8 ba8.val : ℤ) : GaussianInt) *
      powNegI (((a8.val * a8.val + b8.val * b8.val - 1) / 4) % 4) =
      chi2Prim8 b8.val := by
  revert a8 b8 ba8 ha hb hab hba
  decide

lemma card_sq_eq_one_add_quadraticChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p => y ^ 2 = c).card : ℤ) =
      1 + quadraticChar (ZMod p) c := by
  by_cases hc : c = 0
  · subst hc
    have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one, MulChar.map_zero, add_zero]
  · by_cases hsq : IsSquare c
    · obtain ⟨r, rfl⟩ := hsq
      have hr0 : r ≠ 0 := fun h => hc (by simp [h])
      have hne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
        have h20 : (2 : ZMod p) ≠ 0 := by
          intro h2
          have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          have hp_pr : p.Prime := Fact.out
          have := Nat.le_of_dvd (by norm_num) this
          have := hp_pr.two_le
          omega
        exact hr0 ((mul_eq_zero.mp h2r).resolve_left h20)
      have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = r * r) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← sq]
        exact sq_eq_sq_iff_eq_or_eq_neg
      rw [hfilt, Finset.card_pair hne, Nat.cast_ofNat]
      have hqc : quadraticChar (ZMod p) (r * r) = 1 := by
        simp [quadraticChar_apply, quadraticCharFun, hc]
      rw [hqc]; norm_num
    · have hfilt : (Finset.univ.filter fun y : ZMod p => y ^ 2 = c) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← sq, hy]⟩
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
      have hqc : quadraticChar (ZMod p) c = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      rw [hqc]; ring

lemma point_card_shortWeierstrass {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A : ZMod p} (hA : A ≠ 0) :
    ((p : ℤ) + 1 - (Nat.card (WeierstrassCurve.mk (0 : ZMod p) 0 0 A 0).toAffine.Point : ℤ)) =
      -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) := by
  let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, A, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    have hΔeq : W.Δ = -64 * A ^ 3 := by
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔeq]
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have hp_pr : p.Prime := Fact.out
      have := Nat.le_of_dvd (by norm_num) this
      have := hp_pr.two_le
      omega
    have h64 : (-64 : ZMod p) ≠ 0 := by
      have : (-64 : ZMod p) = -((2 : ZMod p) ^ 6) := by norm_num
      rw [this]
      exact neg_ne_zero.mpr (pow_ne_zero 6 h2)
    exact mul_ne_zero h64 (pow_ne_zero 3 hA)
  have : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hΔ)
  let S := {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1}
  have heq : W.toAffine.Point ≃ Option S :=
    W.toAffine.nonsingularPointEquiv.trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight fun xy => by
        rw [← W.toAffine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
        simp [W]))
  have hcard : Nat.card W.toAffine.Point = 1 + Fintype.card S := by
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_option, add_comm]
  have hcardS : (Fintype.card S : ℤ) =
      ∑ x : ZMod p, ((Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + A * x).card : ℤ) := by
    have hbi : Fintype.card S =
        ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + A * x).card := by
      rw [Fintype.card_subtype, Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      refine Finset.card_bij (fun xy _ => xy.2) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        rw [← hxy.2]; exact hxy.1
      · intro xy₁ h₁ xy₂ h₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext (h₁.2.trans h₂.2.symm) hEq
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨(x, y), by simp [hy], rfl⟩
    exact_mod_cast hbi
  rw [hcard]
  push_cast [hcardS]
  simp_rw [card_sq_eq_one_add_quadraticChar hp2, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  ring

lemma sum_quadraticChar_three_mod_four {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) (A : ZMod p) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hneg1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_three_mod_four hp3]
  have hneg : ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) =
      -∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun x => ?_
    have h1 : (-x) ^ 3 + A * (-x) = (-1) * (x ^ 3 + A * x) := by ring
    change quadraticChar (ZMod p) (x ^ 3 + A * x) = -quadraticChar (ZMod p) ((-x) ^ 3 + A * (-x))
    rw [h1, map_mul, hneg1, neg_one_mul, neg_neg]
  omega

lemma sum_zmod_pow_eq_zero {p : ℕ} [Fact p.Prime] {m : ℕ} (hm0 : 0 < m) (hm : m < p - 1) :
    ∑ x : ZMod p, x ^ m = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgm_ne : (g : ZMod p) ^ m ≠ 1 := by
    intro h
    have hgu : g ^ m = 1 := Units.ext (by simpa using h)
    have hdvd : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hgu
    rw [hord] at hdvd
    have := Nat.le_of_dvd hm0 hdvd
    omega
  have hmul : (g : ZMod p) ^ m * ∑ x : ZMod p, x ^ m = ∑ x : ZMod p, x ^ m := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun x => ?_
    simp [mul_pow]
  have h0 : ((g : ZMod p) ^ m - 1) * ∑ x : ZMod p, x ^ m = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hgm_ne)

lemma elementary_quartic_supp_two {p : ℕ} [Fact p.Prime] (hp1 : p % 4 = 1)
    {π : GaussianInt} (hπ_norm : π.norm = (p : ℤ)) (hπ_prim : isPrimary π)
    {I : ZMod p} (hI : I ^ 2 = -1) (hφπ : phiZMod I hI π = 0) :
    ((-2 : ZMod p) ^ ((p - 1) / 4))⁻¹ = phiZMod I hI (chi2 π) := by
  have hp_pr : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by have := hp_pr.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp_pr.odd_of_ne_two hp2
  let a := π.re
  let b := π.im
  have hab_sq : a * a + b * b = (p : ℤ) := by simpa [a, b, zsqrtd_norm_eq] using hπ_norm
  rcases hπ_prim with ⟨ha_odd, hb_even, hab4⟩
  have hb_ne0 : b ≠ 0 := by
    intro hb0
    rw [hb0, mul_zero, add_zero] at hab_sq
    have h1 : a.natAbs * a.natAbs = p := by
      have := congr_arg Int.natAbs hab_sq; simpa [Int.natAbs_mul] using this
    rcases hp_pr.eq_one_or_self_of_dvd a.natAbs ⟨a.natAbs, h1.symm⟩ with h | h <;>
      nlinarith [hp_pr.two_le]
  have hb_modp_ne0 : (b : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0
    have hle : p ≤ b.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hb_ne0) (Int.ofNat_dvd_left.mp hdvd)
    have hsq : b.natAbs * b.natAbs ≤ p := by
      have : b * b ≤ (p : ℤ) := by nlinarith
      zify; rwa [abs_mul_abs_self]
    nlinarith [hp_pr.two_le]
  have h1I_ne0 : (1 + I : ZMod p) ≠ 0 := by
    intro h0
    have hIeq : I = -1 := by linear_combination h0
    rw [hIeq] at hI
    have h2 : (2 : ZMod p) = 0 := by linear_combination hI
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hneg2_eq : (-2 : ZMod p) = (1 + I) ^ 2 * I := by linear_combination -(I + 2) * hI
  have hpow_neg2 : (-2 : ZMod p) ^ ((p - 1) / 4) =
      (1 + I) ^ ((p - 1) / 2) * I ^ ((p - 1) / 4) := by
    rw [hneg2_eq, mul_pow, ← pow_mul, show 2 * ((p - 1) / 4) = (p - 1) / 2 by omega]
  have hb1I : (b : ZMod p) * (1 + I) = ((b - a : ℤ) : ZMod p) := by
    push_cast
    have hφ' : (a : ZMod p) + (b : ZMod p) * I = 0 := hφπ
    linear_combination hφ'
  have hq_eq : ∀ z : ℤ, ((z : ZMod p) ^ ((p - 1) / 2)) = (jacobiSym z p : ZMod p) := by
    intro z
    have h1 := legendreSym.eq_pow p z
    rw [show p / 2 = (p - 1) / 2 by omega] at h1
    rw [← h1, jacobiSym.legendreSym.to_jacobiSym]
  have hleg_1I : (1 + I) ^ ((p - 1) / 2) =
      ((jacobiSym b p * jacobiSym (b - a) p : ℤ) : ZMod p) := by
    have hmul : (b : ZMod p) ^ ((p - 1) / 2) * (1 + I) ^ ((p - 1) / 2) =
        ((b - a : ℤ) : ZMod p) ^ ((p - 1) / 2) := by
      rw [← mul_pow, hb1I]
    rw [hq_eq b, hq_eq (b - a)] at hmul
    have hjb_sq : jacobiSym b p * jacobiSym b p = 1 := by
      rw [← sq, jacobiSym.sq_one]
      rw [Int.gcd_comm]
      have hndvd : ¬ (p : ℤ) ∣ b := fun hd => hb_modp_ne0 ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr hd)
      exact hp_pr.coprime_iff_not_dvd.mpr (fun hd => hndvd (Int.ofNat_dvd_left.mpr hd))
    have hjb_sq_mod : (jacobiSym b p : ZMod p) * (jacobiSym b p : ZMod p) = 1 := by
      have := congr_arg (Int.cast (R := ZMod p)) hjb_sq
      simpa using this
    have hmul2 := congr_arg ((jacobiSym b p : ZMod p) * ·) hmul
    push_cast
    linear_combination hmul2 - (1 + I) ^ ((p - 1) / 2) * hjb_sq_mod
  have hjac_b : jacobiSym b p = if b % 4 = 0 then 1 else -1 := by
    have hneg_one : jacobiSym (-1) p = 1 := by
      rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_one_mod_four hp1]
    have hjac_abs : jacobiSym b p = jacobiSym (b.natAbs : ℤ) p := by
      rcases Int.natAbs_eq b with hb | hb
      · rw [← hb]
      · conv_lhs => rw [hb]
        rw [neg_eq_neg_one_mul, jacobiSym.mul_left, hneg_one, one_mul]
    rw [hjac_abs]
    let e := b.natAbs.factorization 2
    let m := b.natAbs / 2 ^ e
    have hbm : b.natAbs = 2 ^ e * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd b.natAbs 2)).symm
    have hm_odd : Odd m := by
      have hnd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (Int.natAbs_pos.mpr hb_ne0).ne'
      exact Nat.odd_iff.mpr (by omega)
    have hjm : jacobiSym (m : ℤ) p = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp1]
      have hmod : (p : ℤ) % (m : ℤ) = (a * a) % (m : ℤ) := by
        have hm_dvd_b : (m : ℤ) ∣ b := by
          have : m ∣ b.natAbs := ⟨2 ^ e, by rw [mul_comm]; exact hbm⟩
          exact Int.ofNat_dvd_left.mpr this
        obtain ⟨q, hq⟩ := hm_dvd_b
        have hdiff : (p : ℤ) = a * a + (m : ℤ) * (q * b) := by
          have : b * b = (m : ℤ) * (q * b) := by rw [hq]; ring
          linarith [hab_sq]
        rw [hdiff, Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left (p : ℤ) m, hmod, ← jacobiSym.mod_left (a * a) m,
        jacobiSym.mul_left, ← sq, jacobiSym.sq_one]
      have hcop_ab : Nat.Coprime a.natAbs b.natAbs := by
        by_contra hnc
        obtain ⟨q, hq_pr, hqa, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        have hq_sq : (q : ℤ) * (q : ℤ) ∣ (p : ℤ) := by
          obtain ⟨r, hr⟩ := Int.ofNat_dvd_left.mpr hqa
          obtain ⟨s, hs⟩ := Int.ofNat_dvd_left.mpr hqb
          refine ⟨r * r + s * s, ?_⟩
          rw [← hab_sq, hr, hs]; ring
        have hq2 := Int.ofNat_dvd.mp (by simpa using hq_sq : ((q * q : ℕ) : ℤ) ∣ (p : ℤ))
        have := Nat.le_of_dvd hp_pr.pos hq2
        rcases hp_pr.eq_one_or_self_of_dvd q (dvd_trans ⟨q, rfl⟩ hq2) with h1 | rfl
        · exact hq_pr.ne_one h1
        · nlinarith [hp_pr.two_le]
      have hcop_am : Nat.Coprime a.natAbs m :=
        hcop_ab.coprime_dvd_right ⟨2 ^ e, by rw [mul_comm]; exact hbm⟩
      simpa [Int.gcd] using hcop_am
    rw [hbm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, hjm, mul_one,
      jacobiSym.pow_left, jacobiSym.at_two hp_odd]
    by_cases hb4 : b % 4 = 0
    · rw [if_pos hb4]
      have hp8 : p % 8 = 1 := by
        have ha2 : a * a % 8 = 1 := by
          have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
          rcases this with h | h | h | h <;> simp [Int.mul_emod, h]
        have hb2 : b * b % 8 = 0 := by
          obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hb4
          rw [hk]; have : 4 * k * (4 * k) = 8 * (2 * k * k) := by ring
          rw [this]; omega
        omega
      rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_pos (by omega), one_pow]
    · rw [if_neg hb4]
      have he1 : e = 1 := by
        have h2d : 2 ∣ b.natAbs := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hb_even)
        have h4nd : ¬ 4 ∣ b.natAbs := fun h4 => hb4 (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr h4))
        have he_ge1 : 1 ≤ e := (Nat.prime_two.dvd_iff_one_le_factorization (Int.natAbs_pos.mpr hb_ne0).ne').mp h2d
        have he_lt2 : e < 2 := by
          by_contra hge
          apply h4nd
          exact dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ e)) (Nat.ordProj_dvd b.natAbs 2)
        omega
      have hp8 : p % 8 = 5 := by
        have ha2 : a * a % 8 = 1 := by
          have : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
          rcases this with h | h | h | h <;> simp [Int.mul_emod, h]
        have hb2 : b * b % 8 = 4 := by
          have : b % 8 = 2 ∨ b % 8 = 6 := by omega
          rcases this with h | h <;> simp [Int.mul_emod, h]
        omega
      rw [he1, pow_one, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega), if_neg (by omega)]
  have hjac_ba : jacobiSym (b - a) p = ZMod.χ₈ (b - a).natAbs := by
    have hneg_one : jacobiSym (-1) p = 1 := by
      rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_one_mod_four hp1]
    have hjac_abs : jacobiSym (b - a) p = jacobiSym ((b - a).natAbs : ℤ) p := by
      rcases Int.natAbs_eq (b - a) with h | h
      · rw [← h]
      · conv_lhs => rw [h]
        rw [neg_eq_neg_one_mul, jacobiSym.mul_left, hneg_one, one_mul]
    rw [hjac_abs]
    have hba_odd : Odd (b - a).natAbs := by
      rw [Nat.odd_iff]
      have : (b - a) % 2 = 1 := by omega
      omega
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hba_odd hp1]
    have h2p : 2 * (p : ℤ) = (b - a) * (b - a) + (a + b) * (a + b) := by linarith [hab_sq]
    have hmod : (2 * (p : ℤ)) % ((b - a).natAbs : ℤ) = ((a + b) * (a + b)) % ((b - a).natAbs : ℤ) := by
      have hdvd : ((b - a).natAbs : ℤ) ∣ (b - a) * (b - a) :=
        dvd_mul_of_dvd_left Int.natAbs_dvd_self (b - a)
      obtain ⟨q, hq⟩ := hdvd
      rw [h2p, hq, add_comm, Int.add_mul_emod_self_left]
    have hcop_ba : Nat.Coprime (a + b).natAbs (b - a).natAbs := by
      by_contra hnc
      obtain ⟨q, hq_pr, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      have hq_odd : q ≠ 2 := by
        rintro rfl
        have := Nat.odd_iff.mp hba_odd
        omega
      have hq_dvd_2a : (q : ℤ) ∣ 2 * a := by
        obtain ⟨r, hr⟩ := Int.ofNat_dvd_left.mpr hq1
        obtain ⟨s, hs⟩ := Int.ofNat_dvd_left.mpr hq2
        exact ⟨r - s, by linarith⟩
      have hq_dvd_2b : (q : ℤ) ∣ 2 * b := by
        obtain ⟨r, hr⟩ := Int.ofNat_dvd_left.mpr hq1
        obtain ⟨s, hs⟩ := Int.ofNat_dvd_left.mpr hq2
        exact ⟨r + s, by linarith⟩
      have hq_prime_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_pr
      have hq_ndvd2 : ¬ (q : ℤ) ∣ 2 := by
        intro h
        have hnat : q ∣ 2 := Int.ofNat_dvd.mp (by exact_mod_cast h)
        have := Nat.le_of_dvd (by norm_num) hnat
        have := hq_pr.two_le
        omega
      have hqa : (q : ℤ) ∣ a := (hq_prime_int.dvd_or_dvd hq_dvd_2a).resolve_left hq_ndvd2
      have hqb : (q : ℤ) ∣ b := (hq_prime_int.dvd_or_dvd hq_dvd_2b).resolve_left hq_ndvd2
      obtain ⟨r, hr⟩ := hqa
      obtain ⟨s, hs⟩ := hqb
      have hq_sq : (q : ℤ) * (q : ℤ) ∣ (p : ℤ) := by
        refine ⟨r * r + s * s, ?_⟩
        rw [← hab_sq, hr, hs]; ring
      have hq2' := Int.ofNat_dvd.mp (by simpa using hq_sq : ((q * q : ℕ) : ℤ) ∣ (p : ℤ))
      rcases hp_pr.eq_one_or_self_of_dvd q (dvd_trans ⟨q, rfl⟩ hq2') with h1 | rfl
      · exact hq_pr.ne_one h1
      · have := Nat.le_of_dvd hp_pr.pos hq2'; nlinarith [hp_pr.two_le]
    have hj2p : jacobiSym (2 * (p : ℤ)) (b - a).natAbs = 1 := by
      rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, jacobiSym.mul_left, ← sq,
        jacobiSym.sq_one]
      simpa [Int.gcd, Int.natAbs_abs] using hcop_ba
    rw [jacobiSym.mul_left, jacobiSym.at_two hba_odd] at hj2p
    have hχ8_sq : (ZMod.χ₈ (b - a).natAbs) * (ZMod.χ₈ (b - a).natAbs) = 1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by rw [Nat.odd_iff] at hba_odd; omega)]
      split_ifs <;> norm_num
    have hmul_χ8 := congr_arg (ZMod.χ₈ (b - a).natAbs * ·) hj2p
    rw [← mul_assoc, hχ8_sq, one_mul, mul_one] at hmul_χ8
    exact hmul_χ8
  have hinv : ((-2 : ZMod p) ^ ((p - 1) / 4))⁻¹ =
      (1 + I) ^ ((p - 1) / 2) * (-I) ^ ((p - 1) / 4) := by
    rw [hpow_neg2, mul_inv]
    have hsq1 : ((1 + I) ^ ((p - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one h1I_ne0
    have hinv1 : ((1 + I) ^ ((p - 1) / 2))⁻¹ = (1 + I) ^ ((p - 1) / 2) := by
      apply inv_eq_of_mul_eq_one_right
      simpa [sq] using hsq1
    have hinvI : (I ^ ((p - 1) / 4))⁻¹ = (-I) ^ ((p - 1) / 4) := by
      rw [← inv_pow]
      congr 1
      apply inv_eq_of_mul_eq_one_right
      linear_combination -hI
    rw [hinv1, hinvI]
  rw [hinv, hleg_1I, hjac_b, hjac_ba, chi2_of_isPrimary ⟨ha_odd, hb_even, hab4⟩]
  have hnegI_pow4 : (-I) ^ 4 = 1 := by
    calc (-I) ^ 4 = (I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hI]
      _ = 1 := by norm_num
  have hred : (-I) ^ ((p - 1) / 4) = (-I) ^ (((p - 1) / 4) % 4) := by
    conv_lhs => rw [← Nat.div_add_mod ((p - 1) / 4) 4]
    rw [pow_add, pow_mul, hnegI_pow4, one_pow, one_mul]
  rw [hred]
  let a8 : Fin 8 := ⟨(a % 8).toNat, by omega⟩
  let b8 : Fin 8 := ⟨(b % 8).toNat, by omega⟩
  let ba8 : Fin 8 := ⟨(b - a).natAbs % 8, Nat.mod_lt _ (by omega)⟩
  have ha8_odd : a8.val % 2 = 1 := by dsimp [a8]; omega
  have hb8_even : b8.val % 2 = 0 := by dsimp [b8]; omega
  have hab8 : (a8.val + b8.val) % 4 = 1 := by dsimp [a8, b8]; omega
  have hba8 : ba8.val = (b8.val + 8 - a8.val) % 8 ∨ ba8.val = (a8.val + 8 - b8.val) % 8 := by
    dsimp [a8, b8, ba8]
    rcases Int.natAbs_eq (b - a) with h | h
    · left; omega
    · right; omega
  have hcheck := congr_arg (phiZMod I hI) (quartic_mod8_check a8 b8 ba8 ha8_odd hb8_even hab8 hba8)
  rw [map_mul] at hcheck
  have hp16 : (p : ℤ) % 16 = ((a % 8) * (a % 8) + (b % 8) * (b % 8)) % 16 := by
    have hqa : a = 8 * (a / 8) + a % 8 := (Int.mul_ediv_add_emod a 8).symm
    have hqb : b = 8 * (b / 8) + b % 8 := (Int.mul_ediv_add_emod b 8).symm
    have ha_sq : a * a = (a % 8) * (a % 8) + 16 * (4 * (a / 8) * (a / 8) + (a / 8) * (a % 8)) := by
      conv_lhs => rw [hqa]
      ring
    have hb_sq : b * b = (b % 8) * (b % 8) + 16 * (4 * (b / 8) * (b / 8) + (b / 8) * (b % 8)) := by
      conv_lhs => rw [hqb]
      ring
    omega
  have hq4_eq : ((p - 1) / 4) % 4 = ((a8.val * a8.val + b8.val * b8.val - 1) / 4) % 4 := by
    dsimp [a8, b8]
    have ha_cast : ((a % 8).toNat : ℤ) = a % 8 := Int.toNat_of_nonneg (by omega)
    have hb_cast : ((b % 8).toNat : ℤ) = b % 8 := Int.toNat_of_nonneg (by omega)
    have ha_ge1 : 1 ≤ (a % 8).toNat := by omega
    have hsq_ge1 : 1 ≤ (a % 8).toNat * (a % 8).toNat + (b % 8).toNat * (b % 8).toNat := by nlinarith
    have hcast_sq : (((a % 8).toNat * (a % 8).toNat + (b % 8).toNat * (b % 8).toNat - 1 : ℕ) : ℤ) =
        (a % 8) * (a % 8) + (b % 8) * (b % 8) - 1 := by
      zify [hsq_ge1]; rw [ha_cast, hb_cast]
    omega
  have hphi_pow : ∀ k : ℕ, phiZMod I hI (powNegI k) = (-I) ^ (k % 4) := by
    intro k
    have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hk with h | h | h | h
    · simp [powNegI, h, phiZMod]
    · simp [powNegI, h, phiZMod]
    · simp only [powNegI, h, phiZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Zsqrtd.re_neg, Zsqrtd.re_one, Zsqrtd.im_neg, Zsqrtd.im_one, Int.cast_neg, Int.cast_one,
        Int.cast_zero, neg_sq]
      linear_combination -hI
    · simp only [powNegI, h, phiZMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Int.cast_zero, Int.cast_one, one_mul, zero_add]
      linear_combination I * hI
  have hsgn4_eq : (if b % 4 = 0 then (1 : ℤ) else -1) = sgn4 b8.val := by
    dsimp [sgn4, b8]
    have : b % 4 = 0 ↔ (b % 8).toNat % 4 = 0 := by omega
    simp [this]
  have hsgn8_eq : ZMod.χ₈ (b - a).natAbs = sgn8 ba8.val := by
    rw [ZMod.χ₈_nat_eq_if_mod_eight]
    dsimp [sgn8, ba8]
    have hba_odd2 : (b - a).natAbs % 2 = 1 := by omega
    rw [if_neg (by omega), Nat.mod_mod]
  have hchi_eq : chi2Prim π = chi2Prim8 b8.val := by
    unfold chi2Prim chi2Prim8
    dsimp [b8]
    have h0 : b % 8 = 0 ↔ (b % 8).toNat % 8 = 0 := by omega
    have h2 : b % 8 = 2 ↔ (b % 8).toNat % 8 = 2 := by omega
    have h4 : b % 8 = 4 ↔ (b % 8).toNat % 8 = 4 := by omega
    change (if b % 8 = 0 then (1 : GaussianInt) else if b % 8 = 2 then ⟨0, -1⟩
      else if b % 8 = 4 then -1 else ⟨0, 1⟩) = _
    simp [h0, h2, h4]
  have hphi_int : ∀ m : ℤ, phiZMod I hI (m : GaussianInt) = (m : ZMod p) := fun m => by
    simp [phiZMod]
  rw [hchi_eq, ← hcheck, hphi_int, hphi_pow, hsgn4_eq, hsgn8_eq, hq4_eq, Nat.mod_mod]

lemma exists_chi4_and_pi {p : ℕ} [Fact p.Prime] (hp1 : p % 4 = 1) :
    ∃ (I : ZMod p) (hI : I ^ 2 = -1) (χ₄ : MulChar (ZMod p) GaussianInt),
      (∀ x, phiZMod I hI (χ₄ x) = x ^ ((p - 1) / 4)) ∧
      (∀ x, χ₄ x * χ₄ x = ((quadraticChar (ZMod p) x : ℤ) : GaussianInt)) ∧
      (∀ x, star (χ₄ x) = χ₄ x * ((quadraticChar (ZMod p) x : ℤ) : GaussianInt)) ∧
      (∀ x, χ₄ x = 0 ∨ χ₄ x = 1 ∨ χ₄ x = -1 ∨ χ₄ x = ⟨0, 1⟩ ∨ χ₄ x = ⟨0, -1⟩) ∧
      (∀ z₁ z₂ : GaussianInt,
        (z₁ = 0 ∨ z₁ = 1 ∨ z₁ = -1 ∨ z₁ = ⟨0, 1⟩ ∨ z₁ = ⟨0, -1⟩) →
        (z₂ = 0 ∨ z₂ = 1 ∨ z₂ = -1 ∨ z₂ = ⟨0, 1⟩ ∨ z₂ = ⟨0, -1⟩) →
        phiZMod I hI z₁ = phiZMod I hI z₂ → z₁ = z₂) ∧
      let π : GaussianInt := -jacobiSum χ₄ ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom GaussianInt))
      phiZMod I hI π = 0 ∧ π.norm = (p : ℤ) ∧ isPrimary π := by
  have hp_pr : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by have := hp_pr.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let I : ZMod p := ((g ^ ((p - 1) / 4) : (ZMod p)ˣ) : ZMod p)
  have hI_sq : I ^ 2 = -1 := by
    have hI4 : I ^ 4 = 1 := by
      change (((g ^ ((p - 1) / 4)) ^ 4 : (ZMod p)ˣ) : ZMod p) = 1
      rw [← pow_mul, show (p - 1) / 4 * 4 = p - 1 by omega, ← hord, pow_orderOf_eq_one]
      rfl
    have hI2_ne1 : I ^ 2 ≠ 1 := by
      intro h1
      have hgu : g ^ ((p - 1) / 2) = 1 := Units.ext (by
        simpa [I, ← pow_mul, show (p - 1) / 4 * 2 = (p - 1) / 2 by omega] using h1)
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hgu)
      omega
    have hfac : (I ^ 2 - 1) * (I ^ 2 + 1) = 0 := by linear_combination hI4
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hI2_ne1)
    linear_combination h0
  have hI_ne0 : I ≠ 0 := by intro h; rw [h] at hI_sq; norm_num at hI_sq
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h; have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h1_ne_neg1 : (1 : ZMod p) ≠ -1 := fun h => h2_ne0 (by linear_combination h)
  have hI_ne1 : I ≠ 1 := fun h => h1_ne_neg1 (by rw [h] at hI_sq; linear_combination hI_sq)
  have hI_ne_neg1 : I ≠ -1 := fun h => h1_ne_neg1 (by rw [h] at hI_sq; linear_combination hI_sq)
  have hI_ne_negI : I ≠ -I := fun h => hI_ne0 ((mul_eq_zero.mp (by linear_combination h : (2 : ZMod p) * I = 0)).resolve_left h2_ne0)
  have hpow4_mem : ∀ x : ZMod p, x ^ ((p - 1) / 4) = 0 ∨ x ^ ((p - 1) / 4) = 1 ∨
      x ^ ((p - 1) / 4) = -1 ∨ x ^ ((p - 1) / 4) = I ∨ x ^ ((p - 1) / 4) = -I := by
    intro x
    by_cases hx : x = 0
    · left; rw [hx, zero_pow (by omega)]
    · right
      have hx4 : (x ^ ((p - 1) / 4)) ^ 4 = 1 := by
        rw [← pow_mul, show (p - 1) / 4 * 4 = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one hx
      have hfac : (x ^ ((p - 1) / 4) - 1) * (x ^ ((p - 1) / 4) + 1) *
          (x ^ ((p - 1) / 4) - I) * (x ^ ((p - 1) / 4) + I) = 0 := by
        linear_combination hx4 - ((x ^ ((p - 1) / 4)) ^ 2 - 1) * hI_sq
      rcases mul_eq_zero.mp hfac with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; left; exact eq_neg_of_add_eq_zero_left h2
        · right; right; left; exact sub_eq_zero.mp h3
      · right; right; right; exact eq_neg_of_add_eq_zero_left h4
  have hφ_dec : ∀ x : ZMod p, phiZMod I hI_sq (decZMod I (x ^ ((p - 1) / 4))) = x ^ ((p - 1) / 4) := by
    intro x
    rcases hpow4_mem x with h | h | h | h | h
    · dsimp [decZMod]; rw [h, if_neg zero_ne_one, if_neg (neg_ne_zero.mpr one_ne_zero).symm,
        if_neg hI_ne0.symm, if_neg (neg_ne_zero.mpr hI_ne0).symm]; simp [phiZMod]
    · dsimp [decZMod]; rw [h, if_pos rfl]; simp [phiZMod]
    · dsimp [decZMod]; rw [h, if_neg h1_ne_neg1.symm, if_pos rfl]; simp [phiZMod]
    · dsimp [decZMod]; rw [h, if_neg hI_ne1, if_neg hI_ne_neg1, if_pos rfl]; simp [phiZMod]
    · dsimp [decZMod]; rw [h, if_neg (fun e => hI_ne_neg1 (by linear_combination -e)),
        if_neg (fun e => hI_ne1 (by linear_combination -e)), if_neg hI_ne_negI.symm, if_pos rfl]
      simp [phiZMod]
  have hdec_mem : ∀ v : ZMod p,
      decZMod I v = 0 ∨ decZMod I v = 1 ∨ decZMod I v = -1 ∨ decZMod I v = ⟨0, 1⟩ ∨
      decZMod I v = ⟨0, -1⟩ := by
    intro v; dsimp [decZMod]; split_ifs <;> tauto
  have hφ_inj_5 : ∀ z₁ z₂ : GaussianInt,
      (z₁ = 0 ∨ z₁ = 1 ∨ z₁ = -1 ∨ z₁ = ⟨0, 1⟩ ∨ z₁ = ⟨0, -1⟩) →
      (z₂ = 0 ∨ z₂ = 1 ∨ z₂ = -1 ∨ z₂ = ⟨0, 1⟩ ∨ z₂ = ⟨0, -1⟩) →
      phiZMod I hI_sq z₁ = phiZMod I hI_sq z₂ → z₁ = z₂ := by
    intro z₁ z₂ h₁ h₂ hEq
    rcases h₁ with rfl | rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; simp [phiZMod] at hEq
    · exfalso; simp [phiZMod] at hEq
    · exfalso; simp [phiZMod] at hEq; exact hI_ne0 hEq.symm
    · exfalso; simp [phiZMod] at hEq; exact hI_ne0 hEq
    · exfalso; simp [phiZMod] at hEq
    · rfl
    · exfalso; simp [phiZMod] at hEq; exact h1_ne_neg1 hEq
    · exfalso; simp [phiZMod] at hEq; exact hI_ne1 hEq.symm
    · exfalso; simp [phiZMod] at hEq; exact hI_ne_neg1 (by linear_combination hEq)
    · exfalso; simp [phiZMod] at hEq
    · exfalso; simp [phiZMod] at hEq; exact h1_ne_neg1 hEq.symm
    · rfl
    · exfalso; simp [phiZMod] at hEq; exact hI_ne_neg1 hEq.symm
    · exfalso; simp [phiZMod] at hEq; exact hI_ne1 hEq.symm
    · exfalso; simp [phiZMod] at hEq; exact hI_ne0 hEq
    · exfalso; simp [phiZMod] at hEq; exact hI_ne1 hEq
    · exfalso; simp [phiZMod] at hEq; exact hI_ne_neg1 hEq
    · rfl
    · exfalso; simp [phiZMod] at hEq; exact hI_ne_negI hEq
    · exfalso; simp [phiZMod] at hEq; exact hI_ne0 hEq
    · exfalso; simp [phiZMod] at hEq; exact hI_ne_neg1 (by linear_combination -hEq)
    · exfalso; simp [phiZMod] at hEq; exact hI_ne1 hEq
    · exfalso; simp [phiZMod] at hEq; exact hI_ne_negI hEq.symm
    · rfl
  have h5_mul : ∀ z₁ z₂ : GaussianInt,
      (z₁ = 0 ∨ z₁ = 1 ∨ z₁ = -1 ∨ z₁ = ⟨0, 1⟩ ∨ z₁ = ⟨0, -1⟩) →
      (z₂ = 0 ∨ z₂ = 1 ∨ z₂ = -1 ∨ z₂ = ⟨0, 1⟩ ∨ z₂ = ⟨0, -1⟩) →
      (z₁ * z₂ = 0 ∨ z₁ * z₂ = 1 ∨ z₁ * z₂ = -1 ∨ z₁ * z₂ = ⟨0, 1⟩ ∨ z₁ * z₂ = ⟨0, -1⟩) := by
    rintro z₁ z₂ (rfl | rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl | rfl) <;> decide
  let χ₄ : MulChar (ZMod p) GaussianInt :=
    { toFun := fun x => decZMod I (x ^ ((p - 1) / 4))
      map_one' := by simp [decZMod]
      map_mul' := fun x y => by
        apply hφ_inj_5 _ _ (hdec_mem _) (h5_mul _ _ (hdec_mem _) (hdec_mem _))
        rw [map_mul, hφ_dec, hφ_dec, hφ_dec, mul_pow]
      map_nonunit' := fun x hx => by
        have hx0 : x = 0 := by simpa [isUnit_iff_ne_zero] using hx
        rw [hx0, zero_pow (by omega)]
        dsimp [decZMod]
        rw [if_neg zero_ne_one, if_neg (neg_ne_zero.mpr one_ne_zero).symm,
          if_neg hI_ne0.symm, if_neg (neg_ne_zero.mpr hI_ne0).symm] }
  let χ₂ : MulChar (ZMod p) GaussianInt :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom GaussianInt)
  have hχ₄_mem : ∀ x : ZMod p,
      χ₄ x = 0 ∨ χ₄ x = 1 ∨ χ₄ x = -1 ∨ χ₄ x = ⟨0, 1⟩ ∨ χ₄ x = ⟨0, -1⟩ := fun x => hdec_mem _
  have hφ_χ₄ : ∀ x : ZMod p, phiZMod I hI_sq (χ₄ x) = x ^ ((p - 1) / 4) := hφ_dec
  have hχ₂_apply : ∀ x : ZMod p, χ₂ x = ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) :=
    fun _ => rfl
  have hχ₄_sq : ∀ x : ZMod p, χ₄ x * χ₄ x = ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) := by
    intro x
    have hmem2 : ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) = 0 ∨
        ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) = 1 ∨
        ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) = -1 ∨
        ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) = ⟨0, 1⟩ ∨
        ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) = ⟨0, -1⟩ := by
      by_cases hx : x = 0
      · left; simp [hx]
      · rcases quadraticChar_dichotomy hx with h | h
        · right; left; simp [h]
        · right; right; left; simp [h]
    apply hφ_inj_5 _ _ (h5_mul _ _ (hχ₄_mem x) (hχ₄_mem x)) hmem2
    rw [map_mul, hφ_χ₄, ← pow_add, show (p - 1) / 4 + (p - 1) / 4 = p / 2 by omega]
    have hqpow := quadraticChar_eq_pow_of_char_ne_two' hchar x
    rw [ZMod.card] at hqpow
    simpa [phiZMod] using hqpow.symm
  have hχ₄_star : ∀ x : ZMod p, star (χ₄ x) = χ₄ x * ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) := by
    intro x
    rw [← hχ₄_sq x]
    rcases hχ₄_mem x with h | h | h | h | h <;> rw [h] <;> decide
  have hχ₄_inv : ∀ x : ZMod p, (χ₄⁻¹) x = star (χ₄ x) := by
    intro x
    by_cases hx : x = 0
    · simp [hx, MulChar.map_zero]
    · have h1 : χ₄ x * star (χ₄ x) = 1 := by
        rcases hχ₄_mem x with h | h | h | h | h
        · exfalso
          have := hφ_χ₄ x
          rw [h, map_zero] at this
          exact pow_ne_zero _ hx this.symm
        all_goals (rw [h]; decide)
      have h2 : χ₄ x * (χ₄⁻¹) x = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
      have hne0 : χ₄ x ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
      exact mul_left_cancel₀ hne0 (h2.trans h1.symm)
  have hχ₂_inv : χ₂⁻¹ = χ₂ := by
    apply MulChar.ext
    intro x
    have h1 : χ₂ x * χ₂ x = 1 := by
      rw [hχ₂_apply]
      rcases quadraticChar_dichotomy x.ne_zero with h | h <;> simp [h]
    have h2 : χ₂ x * (χ₂⁻¹) x = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply x.isUnit]
    have hne0 : χ₂ x ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
    exact mul_left_cancel₀ hne0 (h2.trans h1.symm)
  have hχ₄g : χ₄ (g : ZMod p) = ⟨0, 1⟩ := by
    change decZMod I ((g : ZMod p) ^ ((p - 1) / 4)) = ⟨0, 1⟩
    have hgi : (g : ZMod p) ^ ((p - 1) / 4) = I := (Units.val_pow_eq_pow_val g ((p - 1) / 4)).symm
    rw [hgi]; dsimp [decZMod]; rw [if_neg hI_ne1, if_neg hI_ne_neg1, if_pos rfl]
  have hχ₂g : χ₂ (g : ZMod p) = -1 := by
    rw [hχ₂_apply, ← hχ₄_sq, hχ₄g]; decide
  refine ⟨I, hI_sq, χ₄, hφ_χ₄, hχ₄_sq, hχ₄_star, hχ₄_mem, hφ_inj_5, ?_, ?_, ?_⟩
  · -- `phiZMod I hI_sq (-jacobiSum χ₄ χ₂) = 0`
    rw [jacobiSum, map_neg, map_sum, neg_eq_zero]
    have hterm : ∀ x : ZMod p, phiZMod I hI_sq (χ₄ x * χ₂ (1 - x)) =
        x ^ ((p - 1) / 4) * (1 - x) ^ ((p - 1) / 2) := by
      intro x
      rw [map_mul, hφ_χ₄, hχ₂_apply]
      congr 1
      have hqpow := quadraticChar_eq_pow_of_char_ne_two' hchar (1 - x)
      rw [ZMod.card, show p / 2 = (p - 1) / 2 by omega] at hqpow
      dsimp [phiZMod]
      simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast, Int.cast_zero, zero_mul, add_zero]
      exact hqpow
    have hsum_eq : ∑ x : ZMod p, phiZMod I hI_sq (χ₄ x * χ₂ (1 - x)) =
        ∑ x : ZMod p, x ^ ((p - 1) / 4) * (1 - x) ^ ((p - 1) / 2) :=
      Finset.sum_congr rfl fun x _ => hterm x
    rw [hsum_eq]
    have hexp : ∀ x : ZMod p, x ^ ((p - 1) / 4) * (1 - x) ^ ((p - 1) / 2) =
        ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
          ((Nat.choose ((p - 1) / 2) k : ZMod p) * (-1 : ZMod p) ^ k) * x ^ ((p - 1) / 4 + k) := by
      intro x
      rw [show (1 - x : ZMod p) = -x + 1 by ring, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul x, mul_pow, pow_add]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum, sum_zmod_pow_eq_zero (by omega) (by omega), mul_zero]
  · -- `(-jacobiSum χ₄ χ₂).norm = p`
    let emb : GaussianInt →+* ℂ := GaussianInt.toComplex
    have hχ₄_ne1 : χ₄.ringHomComp emb ≠ 1 := by
      intro h
      have hg1 := congr_arg (fun f : MulChar (ZMod p) ℂ => f (g : ZMod p)) h
      simp [MulChar.ringHomComp_apply, hχ₄g, emb, MulChar.one_apply g.isUnit] at hg1
      have := congr_arg Complex.im hg1
      simp at this
    have hχ₂_ne1 : χ₂.ringHomComp emb ≠ 1 := by
      intro h
      have hg1 := congr_arg (fun f : MulChar (ZMod p) ℂ => f (g : ZMod p)) h
      simp [MulChar.ringHomComp_apply, hχ₂g, emb, MulChar.one_apply g.isUnit] at hg1
      norm_num at hg1
    have hmul_ne1 : (χ₄.ringHomComp emb) * (χ₂.ringHomComp emb) ≠ 1 := by
      intro h
      have hg1 := congr_arg (fun f : MulChar (ZMod p) ℂ => f (g : ZMod p)) h
      simp [MulChar.mul_apply, MulChar.ringHomComp_apply, hχ₄g, hχ₂g, emb,
        MulChar.one_apply g.isUnit] at hg1
      have := congr_arg Complex.im hg1
      simp at this
    have hchar_ne : ringChar ℂ ≠ ringChar (ZMod p) := by
      rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hp_pr.ne_zero.symm
    have hjac_mul := jacobiSum_mul_jacobiSum_inv hchar_ne hχ₄_ne1 hχ₂_ne1 hmul_ne1
    have hinv_comp : ∀ χ : MulChar (ZMod p) GaussianInt,
        (χ.ringHomComp emb)⁻¹ = χ⁻¹.ringHomComp emb := by
      intro χ
      apply MulChar.ext
      intro x
      rw [MulChar.ringHomComp_apply, MulChar.inv_apply, MulChar.inv_apply, MulChar.ringHomComp_apply]
    rw [hinv_comp χ₄, hinv_comp χ₂, jacobiSum_ringHomComp,
      jacobiSum_ringHomComp, ← map_mul, ZMod.card] at hjac_mul
    have hstar_eq : jacobiSum χ₄⁻¹ χ₂⁻¹ = star (jacobiSum χ₄ χ₂) := by
      rw [jacobiSum, jacobiSum, star_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hχ₄_inv, hχ₂_inv, star_mul]
      have hst2 : star (χ₂ (1 - x)) = χ₂ (1 - x) := by rw [hχ₂_apply]; ext <;> simp
      rw [hst2, mul_comm]
    rw [hstar_eq] at hjac_mul
    have hprod_eq : jacobiSum χ₄ χ₂ * star (jacobiSum χ₄ χ₂) = (p : GaussianInt) :=
      GaussianInt.toComplex_injective (by simpa [emb] using hjac_mul)
    have hπ_mul : (-jacobiSum χ₄ χ₂) * star (-jacobiSum χ₄ χ₂) = (p : GaussianInt) := by
      simpa using hprod_eq
    rw [zsqrtd_mul_star] at hπ_mul
    have := congr_arg Zsqrtd.re hπ_mul
    simpa using this
  · -- `isPrimary (-jacobiSum χ₄ χ₂)`
    have hχ₄_ne1 : χ₄ ≠ 1 := by
      intro h
      have := congr_arg (fun f : MulChar (ZMod p) GaussianInt => f (g : ZMod p)) h
      rw [hχ₄g, MulChar.one_apply g.isUnit] at this
      exact absurd this (by decide)
    have hχ₂_ne1 : χ₂ ≠ 1 := by
      intro h
      have := congr_arg (fun f : MulChar (ZMod p) GaussianInt => f (g : ZMod p)) h
      rw [hχ₂g, MulChar.one_apply g.isUnit] at this
      exact absurd this (by decide)
    have hsum_id : jacobiSum χ₄ χ₂ = -(p : GaussianInt) +
        ∑ x ∈ Finset.univ \ {0, 1}, (χ₄ x - 1) * (χ₂ (1 - x) - 1) := by
      have h0 : ∑ x : ZMod p, (χ₄ x - 1) * (χ₂ (1 - x) - 1) =
          jacobiSum χ₄ χ₂ + (p : GaussianInt) := by
        have h1 : ∀ x : ZMod p, (χ₄ x - 1) * (χ₂ (1 - x) - 1) =
            χ₄ x * χ₂ (1 - x) - χ₄ x - χ₂ (1 - x) + 1 := fun x => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ x : ZMod p, χ₄ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ₄_ne1
        have hs2 : ∑ x : ZMod p, χ₂ (1 - x) = 0 := by
          rw [Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p)) (fun x => χ₂ (1 - x)) (fun x => χ₂ x)
            (fun x => by simp)]
          exact MulChar.sum_eq_zero_of_ne_one hχ₂_ne1
        rw [hs1, hs2]
        simp [jacobiSum, ZMod.card]
      have hsplit : ∑ x : ZMod p, (χ₄ x - 1) * (χ₂ (1 - x) - 1) =
          (∑ x ∈ Finset.univ \ {0, 1}, (χ₄ x - 1) * (χ₂ (1 - x) - 1)) +
          ∑ x ∈ ({0, 1} : Finset (ZMod p)), (χ₄ x - 1) * (χ₂ (1 - x) - 1) :=
        (Finset.sum_sdiff (Finset.subset_univ _)).symm
      have h01 : ∑ x ∈ ({0, 1} : Finset (ZMod p)), (χ₄ x - 1) * (χ₂ (1 - x) - 1) = 0 := by
        rw [Finset.sum_pair zero_ne_one]
        simp
      rw [h01, add_zero] at hsplit
      rw [← hsplit]
      linear_combination -h0
    have hdvd_sum : (⟨2, 2⟩ : GaussianInt) ∣
        ∑ x ∈ Finset.univ \ {0, 1}, (χ₄ x - 1) * (χ₂ (1 - x) - 1) := by
      refine Finset.dvd_sum fun x hx => ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hx
      have h1 : (⟨1, -1⟩ : GaussianInt) ∣ (χ₄ x - 1) := by
        rcases hχ₄_mem x with h | h | h | h | h
        · exfalso
          have := hφ_χ₄ x
          rw [h, map_zero] at this
          exact pow_ne_zero _ hx.1 this.symm
        · rw [h]; exact ⟨0, by decide⟩
        · rw [h]; exact ⟨⟨-1, -1⟩, by decide⟩
        · rw [h]; exact ⟨-1, by decide⟩
        · rw [h]; exact ⟨⟨0, -1⟩, by decide⟩
      have h2 : (2 : GaussianInt) ∣ (χ₂ (1 - x) - 1) := by
        rw [hχ₂_apply]
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm hx.2)) with h | h
        · rw [h]; exact ⟨0, by simp⟩
        · rw [h]; exact ⟨-1, by norm_num⟩
      obtain ⟨q₁, hq₁⟩ := h1
      obtain ⟨q₂, hq₂⟩ := h2
      refine ⟨⟨0, -1⟩ * q₁ * q₂, ?_⟩
      rw [hq₁, hq₂]
      have h22 : (⟨1, -1⟩ : GaussianInt) * 2 = ⟨2, 2⟩ * ⟨0, -1⟩ := by decide
      calc (⟨1, -1⟩ * q₁) * (2 * q₂) = (⟨1, -1⟩ * 2) * (q₁ * q₂) := by ring
        _ = (⟨2, 2⟩ * ⟨0, -1⟩) * (q₁ * q₂) := by rw [h22]
        _ = ⟨2, 2⟩ * (⟨0, -1⟩ * q₁ * q₂) := by ring
    have hdvd_p1 : (⟨2, 2⟩ : GaussianInt) ∣ ((p : GaussianInt) - 1) := by
      have h4 : (4 : GaussianInt) ∣ ((p : GaussianInt) - 1) := by
        refine ⟨(((p - 1) / 4 : ℕ) : GaussianInt), ?_⟩
        have : (p : ℤ) - 1 = 4 * (((p - 1) / 4 : ℕ) : ℤ) := by omega
        ext
        · simpa using this
        · simp
      exact dvd_trans ⟨⟨1, -1⟩, by decide⟩ h4
    have hdvd_π : (⟨2, 2⟩ : GaussianInt) ∣ (-jacobiSum χ₄ χ₂ - 1) := by
      have hπ_sub : -jacobiSum χ₄ χ₂ - 1 = ((p : GaussianInt) - 1) -
          ∑ x ∈ Finset.univ \ {0, 1}, (χ₄ x - 1) * (χ₂ (1 - x) - 1) := by
        rw [hsum_id]; ring
      rw [hπ_sub]
      exact dvd_sub hdvd_p1 hdvd_sum
    obtain ⟨q, hq⟩ := hdvd_π
    have hre : (-jacobiSum χ₄ χ₂).re = 1 + 2 * q.re - 2 * q.im := by
      have := congr_arg Zsqrtd.re hq
      simp only [Zsqrtd.re_sub, Zsqrtd.re_one, Zsqrtd.re_mul] at this
      omega
    have him : (-jacobiSum χ₄ χ₂).im = 2 * q.re + 2 * q.im := by
      have := congr_arg Zsqrtd.im hq
      simp only [Zsqrtd.im_sub, Zsqrtd.im_one, Zsqrtd.im_mul] at this
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; omega
    · rw [him]; omega
    · rw [hre, him]; omega

lemma point_count_eq_heckeCoeff_one_mod_four {d p : ℕ} [Fact p.Prime] (hd4 : d % 4 = 1)
    (hp1 : p % 4 = 1) (hpd : ¬ p ∣ d) :
    ∃ π : GaussianInt, π.norm = (p : ℤ) ∧ isPrimary π ∧
      ((p : ℤ) + 1 - (Nat.card (WeierstrassCurve.mk (0 : ZMod p) 0 0 ((2 * d ^ 2 : ℤ) : ZMod p) 0).toAffine.Point : ℤ)) =
        heckeCoeff d p := by
  have hp_pr : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by have := hp_pr.two_le; omega
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp_pr.odd_of_ne_two hp2
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h; have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hA : ((2 * d ^ 2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ 2 * (d : ℤ) ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
    have hnat : p ∣ 2 * d ^ 2 := Int.ofNat_dvd.mp (by exact_mod_cast hdvd)
    rcases hp_pr.dvd_mul.mp hnat with h2 | hd2
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · exact hpd (hp_pr.dvd_of_dvd_pow hd2)
  rw [point_card_shortWeierstrass hp2 hA]
  obtain ⟨I, hI, χ₄, hφ_χ₄, hχ₄_sq, hχ₄_star, hχ₄_mem, hφ_inj_5, hφπ, hπ_norm, hπ_prim⟩ :=
    exists_chi4_and_pi (p := p) hp1
  let χ₂ : MulChar (ZMod p) GaussianInt :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom GaussianInt)
  have hχ₂_apply : ∀ x : ZMod p, χ₂ x = ((quadraticChar (ZMod p) x : ℤ) : GaussianInt) :=
    fun _ => rfl
  let π : GaussianInt := -jacobiSum χ₄ χ₂
  let A : ZMod p := ((2 * d ^ 2 : ℤ) : ZMod p)
  have hS_eq : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) : ℤ) : GaussianInt) =
      star (χ₄ (-A)) * jacobiSum χ₄ χ₂ + star (star (χ₄ (-A)) * jacobiSum χ₄ χ₂) := by
    have hlhs : ((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) : ℤ) : GaussianInt) =
        ∑ x : ZMod p, χ₂ x * χ₂ (x ^ 2 + A) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← map_mul, hχ₂_apply]; congr 2; ring
    rw [hlhs]
    have hgroup : ∑ x : ZMod p, χ₂ x * χ₂ (x ^ 2 + A) =
        ∑ u : ZMod p, (1 + χ₂ u) * χ₄ u * χ₂ (u + A) := by
      have hfiber : ∑ x : ZMod p, χ₂ x * χ₂ (x ^ 2 + A) =
          ∑ u : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u),
            χ₂ x * χ₂ (x ^ 2 + A) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x ^ 2)
          (fun _ _ => Finset.mem_univ _)]
      rw [hfiber]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hterm : ∀ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = u),
          χ₂ x * χ₂ (x ^ 2 + A) = χ₄ u * χ₂ (u + A) := by
        intro x hx
        have hxu : x ^ 2 = u := (Finset.mem_filter.mp hx).2
        rw [hxu, ← hxu, sq, map_mul, hχ₄_sq, hχ₂_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcard_u : ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = u)).card : GaussianInt) =
          1 + χ₂ u := by
        have hc := card_sq_eq_one_add_quadraticChar hp2 u
        have hc' := congr_arg (Int.cast (R := GaussianInt)) hc
        simpa [hχ₂_apply] using hc'
      rw [hcard_u]
      ring
    rw [hgroup]
    have hsplit : ∑ u : ZMod p, (1 + χ₂ u) * χ₄ u * χ₂ (u + A) =
        (∑ u : ZMod p, χ₄ u * χ₂ (u + A)) + (∑ u : ZMod p, star (χ₄ u) * χ₂ (u + A)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hχ₄_star u, ← hχ₂_apply u]; ring
    rw [hsplit]
    have h1 : ∑ u : ZMod p, χ₄ u * χ₂ (u + A) = star (χ₄ (-A)) * jacobiSum χ₄ χ₂ := by
      have hnegA : -A ≠ 0 := neg_ne_zero.mpr hA
      have hχ₂_neg1 : χ₂ (-1) = 1 := by
        rw [hχ₂_apply, quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_one_mod_four hp1]; simp
      have hχ₂_A : χ₂ A = χ₂ (-A) := by
        have h1 : χ₂ (-A) = χ₂ ((-1) * A) := by congr 1; ring
        rw [h1, map_mul, hχ₂_neg1, one_mul]
      rw [jacobiSum, Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft₀ (-A) hnegA)
        (fun t => star (χ₄ (-A)) * (χ₄ t * χ₂ (1 - t)))
        (fun u => χ₄ u * χ₂ (u + A)) fun t => ?_).symm
      simp only [Equiv.mulLeft₀_apply]
      rw [show -A * t + A = A * (1 - t) by ring, map_mul, map_mul, hχ₂_A, hχ₄_star (-A),
        ← hχ₂_apply (-A)]
      ring
    have h2 : ∑ u : ZMod p, star (χ₄ u) * χ₂ (u + A) =
        star (∑ u : ZMod p, χ₄ u * χ₂ (u + A)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [star_mul]
      have hst : star (χ₂ (u + A)) = χ₂ (u + A) := by rw [hχ₂_apply]; ext <;> simp
      rw [hst, mul_comm]
    rw [h2, h1]
  have hstar_match : star (χ₄ (-A)) = ((jacobiSym (p : ℤ) d : ℤ) : GaussianInt) * chi2 π := by
    have hnegA_eq : -A = (-2 : ZMod p) * ((d : ZMod p) ^ 2) := by dsimp [A]; push_cast; ring
    rw [hnegA_eq, map_mul, star_mul]
    have hd_part : star (χ₄ ((d : ZMod p) ^ 2)) = ((jacobiSym (p : ℤ) d : ℤ) : GaussianInt) := by
      rw [sq, map_mul, hχ₄_sq]
      have hst : star (((quadraticChar (ZMod p) (d : ZMod p) : ℤ) : GaussianInt)) =
          ((quadraticChar (ZMod p) (d : ZMod p) : ℤ) : GaussianInt) := by ext <;> simp
      rw [hst]
      have hqd : quadraticChar (ZMod p) (d : ZMod p) = jacobiSym (d : ℤ) p := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        simp [legendreSym]
      rw [hqd, jacobiSym.quadratic_reciprocity_one_mod_four hd4 hp_odd]
    have h2_part : star (χ₄ (-2 : ZMod p)) = chi2 π := by
      have hmem_chi : chi2 π = 0 ∨ chi2 π = 1 ∨ chi2 π = -1 ∨ chi2 π = ⟨0, 1⟩ ∨ chi2 π = ⟨0, -1⟩ := by
        rw [chi2_of_isPrimary hπ_prim]
        have := (isUnit_iff_mem _).mp (chi2Prim_isUnit π)
        tauto
      have hmem_st : star (χ₄ (-2 : ZMod p)) = 0 ∨ star (χ₄ (-2 : ZMod p)) = 1 ∨
          star (χ₄ (-2 : ZMod p)) = -1 ∨ star (χ₄ (-2 : ZMod p)) = ⟨0, 1⟩ ∨
          star (χ₄ (-2 : ZMod p)) = ⟨0, -1⟩ := by
        rcases hχ₄_mem (-2 : ZMod p) with h | h | h | h | h <;> rw [h] <;> decide
      apply hφ_inj_5 _ _ hmem_st hmem_chi
      have hφ_st : phiZMod I hI (star (χ₄ (-2 : ZMod p))) = ((-2 : ZMod p) ^ ((p - 1) / 4))⁻¹ := by
        have h1 : χ₄ (-2 : ZMod p) * star (χ₄ (-2 : ZMod p)) = 1 := by
          rcases hχ₄_mem (-2 : ZMod p) with h | h | h | h | h
          · exfalso
            have := hφ_χ₄ (-2 : ZMod p)
            rw [h, map_zero] at this
            exact pow_ne_zero _ (neg_ne_zero.mpr h2_ne0) this.symm
          all_goals (rw [h]; decide)
        have h2 := congr_arg (phiZMod I hI) h1
        rw [map_mul, map_one, hφ_χ₄] at h2
        exact (inv_eq_of_mul_eq_one_right h2).symm
      rw [hφ_st]
      exact elementary_quartic_supp_two hp1 hπ_norm hπ_prim hI hφπ
    rw [hd_part, h2_part, mul_comm]
  refine ⟨π, hπ_norm, hπ_prim, ?_⟩
  have hhecke_p : (heckeCoeff d p : GaussianInt) = heckeVal d π + star (heckeVal d π) := by
    have h1 := heckeCoeff_prime_pow_one_mod_four (d := d) hp_pr hπ_norm hπ_prim 1
    rw [pow_one, heckeSum_eq_coe, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simpa [heckeCoeff, add_comm] using h1
  have hval_eq : heckeVal d π = star (χ₄ (-A)) * π := by
    unfold heckeVal
    rw [hπ_norm, hstar_match]
  have hnegS : -((∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + A * x) : ℤ) : GaussianInt) =
      (heckeCoeff d p : GaussianInt) := by
    rw [hS_eq, hhecke_p, hval_eq]
    dsimp [π]
    simp [star_neg]
    ring
  have := congr_arg Zsqrtd.re hnegS
  rw [Zsqrtd.re_neg, Zsqrtd.re_intCast, Zsqrtd.re_intCast] at this
  exact this

/-! ### Stage 2B: Local field reduction, local polynomials, and Euler product match -/

lemma nat_card_point_map_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (W : WeierstrassCurve F₁) (e : F₁ ≃+* F₂) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have heq : (W.map e.toRingHom).toAffine.Point ≃ W.toAffine.Point := by
    refine (W.map e.toRingHom).toAffine.nonsingularPointEquiv.trans ?_
    refine (Equiv.optionCongr ?_).trans W.toAffine.nonsingularPointEquiv.symm
    refine Equiv.subtypeEquiv (e.symm.toEquiv.prodCongr e.symm.toEquiv) ?_
    intro ⟨x, y⟩
    simp only [Equiv.prodCongr_apply, RingEquiv.toEquiv_eq_coe, Prod.map_apply,
      RingEquiv.coe_toEquiv, WeierstrassCurve.Affine.nonsingular_iff,
      WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
    have hinj := e.symm.injective
    constructor
    · rintro ⟨he, hns⟩
      refine ⟨?_, ?_⟩
      · have h1 := congr_arg e.symm he
        simpa [map_add, map_mul, map_pow] using h1
      · rcases hns with h1 | h2
        · left; intro hc; apply h1
          have := congr_arg e hc
          simpa [map_add, map_mul, map_pow, map_ofNat] using this
        · right; intro hc; apply h2
          have := congr_arg e hc
          simpa [map_add, map_mul, map_pow, map_ofNat] using this
    · rintro ⟨he, hns⟩
      refine ⟨?_, ?_⟩
      · have h1 := congr_arg e he
        simpa [map_add, map_mul, map_pow] using h1
      · rcases hns with h1 | h2
        · left; intro hc; apply h1
          have := congr_arg e.symm hc
          simpa [map_add, map_mul, map_pow, map_ofNat] using this
        · right; intro hc; apply h2
          have := congr_arg e.symm hc
          simpa [map_add, map_mul, map_pow, map_ofNat] using this
  exact Nat.card_congr heq

lemma nat_card_point_variableChange {F : Type*} [Field F]
    (C : WeierstrassCurve.VariableChange F) (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hCW : (C • W).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
    exact (C.u⁻¹.isUnit.pow 12).mul (W.isElliptic_iff.mp inferInstance)
  let fwd : F × F → F × F := fun xy =>
    ((C.u : F) ^ 2 * xy.1 + C.r, (C.u : F) ^ 3 * xy.2 + (C.u : F) ^ 2 * C.s * xy.1 + C.t)
  let bwd : F × F → F × F := fun xy =>
    (((C.u⁻¹ : Fˣ) : F) ^ 2 * (xy.1 - C.r),
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * (xy.2 - C.s * (xy.1 - C.r) - C.t))
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  have huinv : ((C.u⁻¹ : Fˣ) : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  have hfb : Function.LeftInverse bwd fwd := by
    intro ⟨x, y⟩
    dsimp [fwd, bwd]
    rw [huinv]
    ext <;> (field_simp [hu0]; ring)
  have hbf : Function.RightInverse bwd fwd := by
    intro ⟨x, y⟩
    dsimp [fwd, bwd]
    rw [huinv]
    ext <;> (field_simp [hu0]; ring)
  have heq_eq : ∀ xy : F × F,
      (C • W).toAffine.Equation xy.1 xy.2 ↔ W.toAffine.Equation (fwd xy).1 (fwd xy).2 := by
    intro ⟨x, y⟩
    rw [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
    simp only [fwd, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, huinv]
    have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu0
    have hpoly :
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
          (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
            W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) =
        (C.u : F) ^ 6 * (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
          (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
          (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
            (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
              3 * C.r ^ 2 - 2 * C.s * C.t) * x +
            (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁))) := by
      field_simp [hu0]
      ring
    constructor
    · intro h
      have h0 : y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
          (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
          (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
            (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
              3 * C.r ^ 2 - 2 * C.s * C.t) * x +
            (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
              C.t ^ 2 - C.r * C.t * W.a₁)) = 0 := sub_eq_zero.mpr h
      rw [h0, mul_zero] at hpoly
      exact sub_eq_zero.mp hpoly
    · intro h
      have h0 : ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
          W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
          W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
          (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
            W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆) = 0 := sub_eq_zero.mpr h
      rw [h0] at hpoly
      exact sub_eq_zero.mp ((mul_eq_zero.mp hpoly.symm).resolve_left hu6)
  have heq : (C • W).toAffine.Point ≃ W.toAffine.Point := by
    refine (C • W).toAffine.nonsingularPointEquiv.trans ?_
    refine (Equiv.optionCongr ?_).trans W.toAffine.nonsingularPointEquiv.symm
    refine Equiv.subtypeEquiv ⟨fwd, bwd, hfb, hbf⟩ fun xy => ?_
    rw [← (C • W).toAffine.equation_iff_nonsingular, ← W.toAffine.equation_iff_nonsingular]
    exact heq_eq xy
  exact Nat.card_congr heq

lemma local_residue_card_and_val (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    let p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v).1
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    let valR := (IsDiscreteValuationRing.maximalIdeal R).valuation K
    (∃ e : IsLocalRing.ResidueField R ≃+* ZMod p,
      ∀ m : ℤ, e (IsLocalRing.residue R (m : R)) = (m : ZMod p)) ∧
    Nat.card (IsLocalRing.ResidueField R) = p ∧
    valR (p : K) = WithZero.exp (-1 : ℤ) ∧
    (∀ m : ℤ, ¬ (p : ℤ) ∣ m → valR (m : K) = 1) := by
  intro p R K valR
  have : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let eR : R ≃+* ℤ_[p] := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv eR).trans PadicInt.residueField
  have he_int : ∀ m : ℤ, e (IsLocalRing.residue R (m : R)) = (m : ZMod p) := fun m => by
    have : IsLocalRing.residue R (m : R) = (m : IsLocalRing.ResidueField R) := map_intCast _ m
    rw [this, map_intCast]
  have hcard : Nat.card (IsLocalRing.ResidueField R) = p := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hvarpi : Irreducible (p : R) :=
    ⟨fun hu => PadicInt.irreducible_p.not_isUnit (by simpa [map_natCast] using hu.map eR.toRingHom),
      fun a b hab => by
        have h1 : (p : ℤ_[p]) = eR a * eR b := by
          simpa [map_natCast, map_mul] using congr_arg eR hab
        exact (PadicInt.irreducible_p.isUnit_or_isUnit h1).imp
          (fun h => by simpa using h.map eR.symm.toRingHom)
          (fun h => by simpa using h.map eR.symm.toRingHom)⟩
  have hval_p : valR (p : K) = WithZero.exp (-1 : ℤ) := by
    have halg : (p : K) = algebraMap R K (p : R) := (map_natCast (algebraMap R K) p).symm
    rw [halg]
    dsimp [valR]
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_singleton
      (IsDiscreteValuationRing.maximalIdeal R) hvarpi.ne_zero hvarpi.maximalIdeal_eq
  have hval_unit : ∀ m : ℤ, ¬ (p : ℤ) ∣ m → valR (m : K) = 1 := by
    intro m hm
    have hm_ne : (m : ZMod p) ≠ 0 := fun h0 => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp h0)
    have hres_ne : IsLocalRing.residue R (m : R) ≠ 0 := by
      intro h0
      have := congr_arg e h0
      rw [he_int, map_zero] at this
      exact hm_ne this
    have hnotmem : (m : R) ∉ IsLocalRing.maximalIdeal R := by
      rwa [← IsLocalRing.residue_eq_zero_iff]
    have hu : IsUnit (m : R) := by
      rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnotmem
    have halg : (m : K) = algebraMap R K (m : R) := (map_intCast (algebraMap R K) m).symm
    rw [halg]
    dsimp [valR]
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    exact hnotmem
  exact ⟨⟨e, he_int⟩, hcard, hval_p, hval_unit⟩

lemma local_powerSeries_eq_heckeCoeff {d : ℕ} (hd4 : d % 4 = 1) (hdsf : Squarefree d)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    let p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v).1
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    let W := (OMA.S_mo_476863.curve 2 (d : ℤ)).baseChange K
    W.localPowerSeries R = PowerSeries.mk (fun k => heckeCoeff d (p ^ k)) := by
  intro p R K W
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have : Fact p.Prime := ⟨hp⟩
  have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
  have hd_ne0 : d ≠ 0 := by omega
  let valR := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  obtain ⟨⟨e, he_int⟩, hcard, hval_p, hval_unit⟩ := local_residue_card_and_val v
  -- Basic coefficients of `W`
  have ha1 : W.a₁ = 0 := by simp [W, OMA.S_mo_476863.curve, WeierstrassCurve.baseChange]
  have ha2 : W.a₂ = 0 := by simp [W, OMA.S_mo_476863.curve, WeierstrassCurve.baseChange]
  have ha3 : W.a₃ = 0 := by simp [W, OMA.S_mo_476863.curve, WeierstrassCurve.baseChange]
  have ha4 : W.a₄ = 2 * (d : K) ^ 2 := by
    simp only [W, OMA.S_mo_476863.curve, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, map_mul, map_pow, map_ofNat,
      map_natCast]
  have ha6 : W.a₆ = 0 := by simp [W, OMA.S_mo_476863.curve, WeierstrassCurve.baseChange]
  have hΔ : W.Δ = -512 * (d : K) ^ 6 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1, ha2, ha3, ha4, ha6]
    ring
  have hc4 : W.c₄ = -96 * (d : K) ^ 2 := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha1, ha2, ha3, ha4]
    ring
  let W_R : WeierstrassCurve R := ⟨0, 0, 0, 2 * (d : R) ^ 2, 0⟩
  have hW_int : W.IsIntegral R := by
    refine ⟨⟨W_R, ?_⟩⟩
    apply WeierstrassCurve.ext <;>
      simp [W_R, ha1, ha2, ha3, ha4, ha6, WeierstrassCurve.baseChange, map_mul, map_pow,
        map_ofNat, map_natCast]
  -- Compute `valR W.Δ` and show `WithZero.exp (-12) < valR W.Δ` in all cases
  have hΔ_bound : WithZero.exp (-12 : ℤ) < valR W.Δ ∧
      (p = 2 ∨ p ∣ d → valR W.Δ < 1 ∧ valR W.c₄ < 1) ∧
      (p ≠ 2 ∧ ¬ p ∣ d → valR W.Δ = 1) := by
    have hexp_pow : ∀ n : ℕ, (WithZero.exp (-1 : ℤ)) ^ n = WithZero.exp (-(n : ℤ)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, ← WithZero.exp_add]
        congr 1; omega
    by_cases hp2 : p = 2
    · have hndvd : ¬ (p : ℤ) ∣ -(d : ℤ) ^ 6 := by
        rw [hp2, Int.dvd_neg]
        intro h2
        have : 2 ∣ d ^ 6 := Int.ofNat_dvd.mp (by exact_mod_cast h2)
        have : 2 ∣ d := Nat.prime_two.dvd_of_dvd_pow this
        omega
      have hΔ_eq : valR W.Δ = WithZero.exp (-9 : ℤ) := by
        have hfac : -512 * (d : K) ^ 6 = (p : K) ^ 9 * ((-(d : ℤ) ^ 6 : ℤ) : K) := by
          rw [hp2]; push_cast; ring
        rw [hΔ, hfac, map_mul, map_pow, hval_p, hval_unit _ hndvd, mul_one, hexp_pow]
        norm_num
      have hc4_lt : valR W.c₄ < 1 := by
        have hfac : -96 * (d : K) ^ 2 = (p : K) ^ 5 * ((-3 * (d : ℤ) ^ 2 : ℤ) : K) := by
          rw [hp2]; push_cast; ring
        have hndvd3 : ¬ (p : ℤ) ∣ -3 * (d : ℤ) ^ 2 := by
          rw [hp2]
          intro h2
          have h2' : (2 : ℤ) ∣ ((3 * d ^ 2 : ℕ) : ℤ) := by
            have := Int.dvd_neg.mpr h2
            simpa [neg_mul] using this
          have : 2 ∣ 3 * d ^ 2 := Int.ofNat_dvd.mp h2'
          rcases Nat.prime_two.dvd_mul.mp this with h | h
          · omega
          · have := Nat.prime_two.dvd_of_dvd_pow h; omega
        rw [hc4, hfac, map_mul, map_pow, hval_p, hval_unit _ hndvd3, mul_one, hexp_pow]
        exact WithZero.coe_lt_coe.mpr (by decide)
      refine ⟨?_, fun _ => ⟨?_, hc4_lt⟩, fun h => absurd hp2 h.1⟩
      · rw [hΔ_eq]; exact WithZero.coe_lt_coe.mpr (by decide)
      · rw [hΔ_eq]; exact WithZero.coe_lt_coe.mpr (by decide)
    · by_cases hpd : p ∣ d
      · obtain ⟨d', rfl⟩ := hpd
        have hndvd_d' : ¬ p ∣ d' := by
          intro h
          have hp2_dvd : p * p ∣ p * d' := Nat.mul_dvd_mul_left p h
          exact hp.not_isUnit (hdsf p hp2_dvd)
        have hndvd_512 : ¬ (p : ℤ) ∣ -512 * (d' : ℤ) ^ 6 := by
          intro h
          have h' : (p : ℤ) ∣ ((512 * d' ^ 6 : ℕ) : ℤ) := by
            have := Int.dvd_neg.mpr h
            simpa [neg_mul] using this
          have hnat : p ∣ 512 * d' ^ 6 := Int.ofNat_dvd.mp h'
          rcases hp.dvd_mul.mp hnat with h512 | hd6
          · have h2p : p ∣ 2 ^ 9 := by simpa using h512
            have := hp.dvd_of_dvd_pow h2p
            have := Nat.le_of_dvd (by norm_num) this
            have := hp.two_le; omega
          · exact hndvd_d' (hp.dvd_of_dvd_pow hd6)
        have hΔ_eq : valR W.Δ = WithZero.exp (-6 : ℤ) := by
          have hfac : -512 * ((p * d' : ℕ) : K) ^ 6 =
              (p : K) ^ 6 * ((-512 * (d' : ℤ) ^ 6 : ℤ) : K) := by
            have h512 : ((-512 : ℤ) : K) = -512 := by norm_num
            rw [Int.cast_mul, h512, Int.cast_pow, Int.cast_natCast, Nat.cast_mul]; ring
          rw [hΔ, hfac, map_mul, map_pow, hval_p, hval_unit _ hndvd_512, mul_one, hexp_pow]
          norm_num
        have hc4_lt : valR W.c₄ < 1 := by
          have hfac : -96 * ((p * d' : ℕ) : K) ^ 2 =
              (p : K) ^ 2 * algebraMap R K ((-96 * (d' : ℤ) ^ 2 : ℤ) : R) := by
            have h96 : ((-96 : ℤ) : K) = -96 := by norm_num
            rw [map_intCast, Int.cast_mul, h96, Int.cast_pow, Int.cast_natCast, Nat.cast_mul]; ring
          rw [hc4, hfac, map_mul, map_pow, hval_p, hexp_pow]
          have hle1 : valR (algebraMap R K ((-96 * (d' : ℤ) ^ 2 : ℤ) : R)) ≤ 1 :=
            IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
          have hlt1 : WithZero.exp (-(2 : ℤ)) < 1 := WithZero.coe_lt_coe.mpr (by decide)
          have hmul_le : WithZero.exp (-(2 : ℤ)) *
              valR (algebraMap R K ((-96 * (d' : ℤ) ^ 2 : ℤ) : R)) ≤
              WithZero.exp (-(2 : ℤ)) * 1 := by gcongr
          calc WithZero.exp (-(2 : ℤ)) * valR (algebraMap R K ((-96 * (d' : ℤ) ^ 2 : ℤ) : R))
              ≤ WithZero.exp (-(2 : ℤ)) * 1 := hmul_le
            _ = WithZero.exp (-(2 : ℤ)) := mul_one _
            _ < 1 := hlt1
        refine ⟨?_, fun _ => ⟨?_, hc4_lt⟩, fun h => absurd ⟨d', rfl⟩ h.2⟩
        · rw [hΔ_eq]; exact WithZero.coe_lt_coe.mpr (by decide)
        · rw [hΔ_eq]; exact WithZero.coe_lt_coe.mpr (by decide)
      · have hndvd_Δ : ¬ (p : ℤ) ∣ -512 * (d : ℤ) ^ 6 := by
          intro h
          have h' : (p : ℤ) ∣ ((512 * d ^ 6 : ℕ) : ℤ) := by
            have := Int.dvd_neg.mpr h
            simpa [neg_mul] using this
          have hnat : p ∣ 512 * d ^ 6 := Int.ofNat_dvd.mp h'
          rcases hp.dvd_mul.mp hnat with h512 | hd6
          · have h2p : p ∣ 2 ^ 9 := by simpa using h512
            have := hp.dvd_of_dvd_pow h2p
            have := Nat.le_of_dvd (by norm_num) this
            have := hp.two_le; omega
          · exact hpd (hp.dvd_of_dvd_pow hd6)
        have hΔ_eq : valR W.Δ = 1 := by
          have hcast : -512 * (d : K) ^ 6 = ((-512 * (d : ℤ) ^ 6 : ℤ) : K) := by
            have h512 : ((-512 : ℤ) : K) = -512 := by norm_num
            rw [Int.cast_mul, h512, Int.cast_pow, Int.cast_natCast]
          rw [hΔ, hcast]; exact hval_unit _ hndvd_Δ
        refine ⟨?_, fun h => (h.elim hp2 hpd).elim, fun _ => hΔ_eq⟩
        rw [hΔ_eq]; exact WithZero.coe_lt_coe.mpr (by decide)
  -- Show `W` is minimal (`IsMinimal R W`)
  have hW_min : W.IsMinimal R := by
    refine ⟨⟨by simpa using hW_int, fun C hC _ => ?_⟩⟩
    have hCW_int : (C • W).IsIntegral R := hC
    change (WeierstrassCurve.valuation_Δ_aux R (C • W)).1 ≤
      (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W)).1
    rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hCW_int),
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW_int)]
    change valR (C • W).Δ ≤ valR W.Δ
    have hCW_le1 : valR (C • W).Δ ≤ 1 := by
      obtain ⟨r, hr⟩ := WeierstrassCurve.Δ_integral_of_isIntegral R (C • W)
      rw [← hr]
      exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow] at hCW_le1 ⊢
    have hu_le1 : valR ((C.u⁻¹ : Kˣ) : K) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hne0 : valR ((C.u⁻¹ : Kˣ) : K) ≠ 0 := by intro h0; rw [h0] at hgt; exact not_lt_bot hgt
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne0
      have hk_pos : (0 : ℤ) < Multiplicative.toAdd k := by
        have : (1 : Multiplicative ℤ) < k := WithZero.coe_lt_coe.mp (hk.symm ▸ hgt)
        exact this
      have hk_ge1 : (1 : ℤ) ≤ Multiplicative.toAdd k := by omega
      have hpow_ge : WithZero.exp (12 : ℤ) ≤ valR ((C.u⁻¹ : Kˣ) : K) ^ 12 := by
        rw [← hk, ← WithZero.coe_pow]
        apply WithZero.coe_le_coe.mpr
        change (12 : ℤ) ≤ 12 • Multiplicative.toAdd k
        rw [nsmul_eq_mul]; omega
      have h1_lt : (1 : WithZero (Multiplicative ℤ)) < valR ((C.u⁻¹ : Kˣ) : K) ^ 12 * valR W.Δ := by
        have hpos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (12 : ℤ) := WithZero.zero_lt_coe _
        have hmul_eq : WithZero.exp (12 : ℤ) * WithZero.exp (-12 : ℤ) =
            (1 : WithZero (Multiplicative ℤ)) := by
          rw [← WithZero.exp_add]; simp
        calc (1 : WithZero (Multiplicative ℤ)) = WithZero.exp (12 : ℤ) * WithZero.exp (-12 : ℤ) :=
              hmul_eq.symm
          _ < WithZero.exp (12 : ℤ) * valR W.Δ := mul_lt_mul_of_pos_left hΔ_bound.1 hpos
          _ ≤ valR ((C.u⁻¹ : Kˣ) : K) ^ 12 * valR W.Δ := by gcongr
      exact not_lt_of_ge hCW_le1 h1_lt
    calc valR ((C.u⁻¹ : Kˣ) : K) ^ 12 * valR W.Δ
        ≤ 1 ^ 12 * valR W.Δ := by gcongr
      _ = valR W.Δ := by simp
  -- Relate `W' = W.minimal R = C • W` back to `W`
  let C : WeierstrassCurve.VariableChange K := (W.exists_isMinimal R).choose
  let W' : WeierstrassCurve K := W.minimal R
  have hW'_eq : W' = C • W := rfl
  have hW'_min : W'.IsMinimal R := inferInstance
  have hW'_int : W'.IsIntegral R := inferInstance
  have hval_Δ_eq : valR W'.Δ = valR W.Δ := by
    have h1 : valR W'.Δ ≤ valR W.Δ := by
      have hm := hW_min.val_Δ_maximal
      by_contra hlt
      push Not at hlt
      have h1' : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W) ≤
          WeierstrassCurve.valuation_Δ_aux R (C • W) := by
        change (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W)).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R W').1
        rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW_int),
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW'_int)]
        exact hlt.le
      have h2' := hm.2 (show (C • W).IsIntegral R from hW'_int) h1'
      change (WeierstrassCurve.valuation_Δ_aux R W').1 ≤
        (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W)).1 at h2'
      rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW_int),
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW'_int)] at h2'
      exact not_lt_of_ge h2' hlt
    have h2 : valR W.Δ ≤ valR W'.Δ := by
      have hm := hW'_min.val_Δ_maximal
      have hCinv : (C⁻¹ • W').IsIntegral R := by rw [hW'_eq, inv_smul_smul]; exact hW_int
      by_contra hlt
      push Not at hlt
      have h1' : WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W') ≤
          WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W') := by
        change (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W')).1 ≤
          (WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W')).1
        rw [one_smul, show C⁻¹ • W' = W by rw [hW'_eq, inv_smul_smul],
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW_int),
          WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW'_int)]
        exact hlt.le
      have h2' := hm.2 hCinv h1'
      change (WeierstrassCurve.valuation_Δ_aux R (C⁻¹ • W')).1 ≤
        (WeierstrassCurve.valuation_Δ_aux R ((1 : WeierstrassCurve.VariableChange K) • W')).1 at h2'
      rw [one_smul, show C⁻¹ • W' = W by rw [hW'_eq, inv_smul_smul],
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW_int),
        WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (hW := hW'_int)] at h2'
      exact not_lt_of_ge h2' hlt
    exact le_antisymm h1 h2
  have hval_uinv : valR ((C.u⁻¹ : Kˣ) : K) = 1 := by
    have hΔ0 : valR W.Δ ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le hΔ_bound.1)
    have h1 : valR ((C.u⁻¹ : Kˣ) : K) ^ 12 * valR W.Δ = 1 * valR W.Δ := by
      calc valR ((C.u⁻¹ : Kˣ) : K) ^ 12 * valR W.Δ
          = valR W'.Δ := by
              rw [hW'_eq, WeierstrassCurve.variableChange_Δ, map_mul, map_pow]
        _ = 1 * valR W.Δ := by rw [hval_Δ_eq, one_mul]
    have hpow1 : valR ((C.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hΔ0 h1
    have hne0 : valR ((C.u⁻¹ : Kˣ) : K) ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hpow1; exact zero_ne_one hpow1
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← hk] at hpow1 ⊢
    have hk1 : k ^ 12 = 1 := WithZero.coe_inj.mp (by simpa [← WithZero.coe_pow] using hpow1)
    have hadd : (12 : ℕ) • Multiplicative.toAdd k = 0 := hk1
    have hk0 : Multiplicative.toAdd k = 0 := by rw [nsmul_eq_mul] at hadd; omega
    have : k = 1 := hk0
    rw [this]; rfl
  have hval_u : valR (C.u : K) = 1 := by
    have h1 : valR (C.u : K) * valR ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul]; simp
    rw [hval_uinv, mul_one] at h1; exact h1
  have hval_c4_eq : valR W'.c₄ = valR W.c₄ := by
    rw [hW'_eq, WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hval_uinv]; simp
  -- Show `W.localPowerSeries R = PowerSeries.mk (fun k => heckeCoeff d (p ^ k))`
  let g : PowerSeries ℤ := PowerSeries.mk (fun k => heckeCoeff d (p ^ k))
  suffices hmul : ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) * g = 1 ∧
      PowerSeries.constantCoeff ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) = 1 by
    have hinv := PowerSeries.invOfUnit_mul ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) 1
      (by simpa using hmul.2)
    calc W.localPowerSeries R = W.localPowerSeries R * 1 := (mul_one _).symm
      _ = W.localPowerSeries R * (((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ) * g) := by
          rw [hmul.1]
      _ = (W.localPowerSeries R * ((W.localPolynomial R : Polynomial ℤ) : PowerSeries ℤ)) * g :=
          (mul_assoc _ _ _).symm
      _ = 1 * g := by rw [WeierstrassCurve.localPowerSeries, hinv]
      _ = g := one_mul g
  by_cases hbad : p = 2 ∨ p ∣ d
  · -- Additive reduction: `W.localPolynomial R = 1`
    have hadd : W'.HasAdditiveReduction R :=
      ⟨(hΔ_bound.2.1 hbad).1 |> (hval_Δ_eq.symm ▸ ·),
        (hΔ_bound.2.1 hbad).2 |> (hval_c4_eq.symm ▸ ·)⟩
    have hpoly : W.localPolynomial R = 1 := by
      unfold WeierstrassCurve.localPolynomial
      have hnot_good : ¬ W'.HasGoodReduction R := hadd.not_hasGoodReduction
      have hnot_mult : ¬ W'.HasMultiplicativeReduction R := hadd.not_hasMultiplicativeReduction
      have hnot_split : ¬ W'.HasSplitMultiplicativeReduction R :=
        fun h => hnot_mult h.toHasMultiplicativeReduction
      rw [if_neg hnot_good, if_neg hnot_split, if_neg hnot_mult]
    rw [hpoly, Polynomial.coe_one, one_mul, map_one]
    refine ⟨?_, rfl⟩
    ext n
    rcases n with _ | n
    · simp [g, (heckeCoeff_isMultiplicative d).map_one]
    · simp only [g, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      apply heckeCoeff_prime_pow_bad (Nat.succ_pos n)
      rcases hbad with hp2 | hpd
      · exact Or.inl hp2
      · exact Or.inr ⟨hpd, hp, hd_odd⟩
  · -- Good reduction: `W.localPolynomial R = 1 - C a_p * X + C p * X^2`
    push Not at hbad
    rcases hbad with ⟨hp2, hpd⟩
    have hgood : W'.HasGoodReduction R := ⟨hval_Δ_eq.trans (hΔ_bound.2.2 ⟨hp2, hpd⟩)⟩
    -- Lift `C` to `VariableChange R`
    obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) (K := K) hval_u.le
    obtain ⟨uRinv, huRinv⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) (K := K) hval_uinv.le
    have huR_mul : uR * uRinv = 1 := IsFractionRing.injective R K (by
      rw [map_mul, map_one, huR, huRinv]; simp)
    let uUnit : Rˣ := ⟨uR, uRinv, huR_mul, mul_comm uR uRinv ▸ huR_mul⟩
    have hval2 : valR (2 : K) = 1 := by
      have hndvd2 : ¬ (p : ℤ) ∣ 2 := by
        intro h
        have hnat : p ∣ 2 := Int.ofNat_dvd.mp (by exact_mod_cast h)
        have := Nat.le_of_dvd (by norm_num) hnat
        have := hp.two_le; omega
      simpa using hval_unit 2 hndvd2
    have hval_s : valR C.s ≤ 1 := by
      have h1 : valR W'.a₁ ≤ 1 := by
        rw [← WeierstrassCurve.integralModel_a₁_eq R W']
        exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
      rw [hW'_eq, WeierstrassCurve.variableChange_a₁, ha1, zero_add, map_mul, map_mul,
        hval_uinv, hval2, one_mul, one_mul] at h1
      exact h1
    have hval_t : valR C.t ≤ 1 := by
      have h1 : valR W'.a₃ ≤ 1 := by
        rw [← WeierstrassCurve.integralModel_a₃_eq R W']
        exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
      rw [hW'_eq, WeierstrassCurve.variableChange_a₃, ha3, ha1, mul_zero, add_zero, zero_add,
        map_mul, map_pow, map_mul, hval_uinv, hval2, one_pow, one_mul, one_mul] at h1
      exact h1
    have hval_r : valR C.r ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : valR W'.a₆ ≤ 1 := by
        rw [← WeierstrassCurve.integralModel_a₆_eq R W']
        exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
      have ha6_eq : W'.a₆ = ((C.u⁻¹ : Kˣ) : K) ^ 6 * (C.r ^ 3 + C.r * W.a₄ + -(C.t ^ 2)) := by
        rw [hW'_eq, WeierstrassCurve.variableChange_a₆, ha1, ha2, ha3, ha6]; ring
      rw [ha6_eq, map_mul, map_pow, hval_uinv, one_pow, one_mul] at h1
      have hA_le1 : valR W.a₄ ≤ 1 := by
        rw [ha4]
        have : 2 * (d : K) ^ 2 = algebraMap R K (2 * (d : R) ^ 2) := by
          simp [map_mul, map_pow, map_ofNat, map_natCast]
        rw [this]
        exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
      have hr_lt3 : valR C.r < valR (C.r ^ 3) := by
        rw [map_pow]
        have hpos : (0 : WithZero (Multiplicative ℤ)) < valR C.r :=
          lt_of_le_of_lt bot_le (lt_trans (WithZero.zero_lt_coe _) hgt)
        have h1lt : (1 : WithZero (Multiplicative ℤ)) < valR C.r ^ 2 := by
          calc (1 : WithZero (Multiplicative ℤ)) = 1 * 1 := (one_mul 1).symm
            _ < valR C.r * valR C.r := mul_lt_mul'' hgt hgt bot_le bot_le
            _ = valR C.r ^ 2 := (sq _).symm
        calc valR C.r = valR C.r * 1 := (mul_one _).symm
          _ < valR C.r * valR C.r ^ 2 := mul_lt_mul_of_pos_left h1lt hpos
          _ = valR C.r ^ 3 := (pow_succ' (valR C.r) 2).symm
      have hrA_lt : valR (C.r * W.a₄) < valR (C.r ^ 3) := by
        calc valR (C.r * W.a₄) = valR C.r * valR W.a₄ := map_mul _ _ _
          _ ≤ valR C.r * 1 := by gcongr
          _ = valR C.r := mul_one _
          _ < valR (C.r ^ 3) := hr_lt3
      have ht2_lt : valR (-(C.t ^ 2)) < valR (C.r ^ 3) := by
        rw [valR.map_neg, map_pow]
        calc valR C.t ^ 2 ≤ 1 ^ 2 := by gcongr
          _ = 1 := one_pow 2
          _ < valR C.r := hgt
          _ < valR (C.r ^ 3) := hr_lt3
      have hsum1 : valR (C.r ^ 3 + C.r * W.a₄) = valR (C.r ^ 3) :=
        valR.map_add_eq_of_lt_left hrA_lt
      have hsum2 : valR (C.r ^ 3 + C.r * W.a₄ + -(C.t ^ 2)) = valR (C.r ^ 3) :=
        (valR.map_add_eq_of_lt_left (hsum1.symm ▸ ht2_lt)).trans hsum1
      rw [hsum2] at h1
      exact not_lt_of_ge h1 (lt_trans hgt hr_lt3)
    obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) (K := K) hval_r
    obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) (K := K) hval_s
    obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) (K := K) hval_t
    let CR : WeierstrassCurve.VariableChange R := ⟨uUnit, rR, sR, tR⟩
    have hCR_map : CR.map (algebraMap R K) = C := by
      rcases hC_eq : C with ⟨u, r, s, t⟩
      simp only [hC_eq] at huR hrR hsR htR
      simp only [CR, WeierstrassCurve.VariableChange.map, WeierstrassCurve.VariableChange.mk.injEq]
      exact ⟨Units.ext huR, hrR, hsR, htR⟩
    have hmodel_eq : W'.integralModel R = CR • W_R := by
      have h1 : (W'.integralModel R).baseChange K = (CR • W_R).baseChange K := by
        rw [WeierstrassCurve.baseChange_integralModel_eq, hW'_eq, WeierstrassCurve.baseChange,
          ← WeierstrassCurve.map_variableChange, hCR_map]
        congr 1
        apply WeierstrassCurve.ext <;>
          simp [W_R, ha1, ha2, ha3, ha4, ha6, map_mul, map_pow, map_ofNat, map_natCast]
      have hinj := IsFractionRing.injective R K
      apply WeierstrassCurve.ext
      · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₁ h1)
      · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₂ h1)
      · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₃ h1)
      · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₄ h1)
      · exact hinj (by simpa [WeierstrassCurve.baseChange] using congr_arg WeierstrassCurve.a₆ h1)
    have hred_eq : W'.reduction R =
        (CR.map (IsLocalRing.residue R)) • (W_R.map (IsLocalRing.residue R)) := by
      rw [WeierstrassCurve.reduction, hmodel_eq, WeierstrassCurve.map_variableChange]
    have hW_red_ell : (W_R.map (IsLocalRing.residue R)).IsElliptic := by
      have hW'_ell : (W'.reduction R).IsElliptic :=
        (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
      rw [hred_eq, WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ] at hW'_ell
      rw [WeierstrassCurve.isElliptic_iff]
      exact (IsUnit.mul_iff.mp hW'_ell).2
    have hmap_zmod : (W_R.map (IsLocalRing.residue R)).map e.toRingHom =
        WeierstrassCurve.mk (0 : ZMod p) 0 0 ((2 * (d : ℤ) ^ 2 : ℤ) : ZMod p) 0 := by
      apply WeierstrassCurve.ext <;>
        simp [W_R, map_mul, map_pow, map_ofNat, map_natCast, Int.cast_mul, Int.cast_pow,
          Int.cast_ofNat, Int.cast_natCast]
    have hcard_pts : Nat.card (W'.reduction R).toAffine.Point =
        Nat.card (WeierstrassCurve.mk (0 : ZMod p) 0 0 ((2 * (d : ℤ) ^ 2 : ℤ) : ZMod p) 0).toAffine.Point := by
      rw [hred_eq, nat_card_point_variableChange, ← nat_card_point_map_equiv _ e, hmap_zmod]
    have hpoly : W.localPolynomial R =
        1 - Polynomial.C (heckeCoeff d p) * Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
      unfold WeierstrassCurve.localPolynomial
      rw [if_pos hgood]
      have hap_eq : (Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          (Nat.card (W'.reduction R).toAffine.Point : ℤ) = heckeCoeff d p := by
        rw [hcard, hcard_pts]
        have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega
        rcases hp_mod with hp1 | hp3
        · obtain ⟨_, _, _, hEq⟩ := point_count_eq_heckeCoeff_one_mod_four (d := d) (p := p) hd4 hp1 hpd
          exact hEq
        · have hA : ((2 * (d : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have hdvd : (p : ℤ) ∣ 2 * (d : ℤ) ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
            have hnat : p ∣ 2 * d ^ 2 := Int.ofNat_dvd.mp (by exact_mod_cast hdvd)
            rcases hp.dvd_mul.mp hnat with h2 | hd2
            · have := Nat.le_of_dvd (by norm_num) h2; omega
            · exact hpd (hp.dvd_of_dvd_pow hd2)
          rw [point_card_shortWeierstrass hp2 hA, sum_quadraticChar_three_mod_four hp3, neg_zero]
          have h3 := heckeCoeff_prime_pow_three_mod_four (d := d) (k := 1) hp hp3 hpd
          simp only [pow_one, Nat.not_even_one, ↓reduceIte] at h3
          exact h3.symm
      rw [hap_eq, hcard]
    rw [hpoly]
    have hcoe : ((1 - Polynomial.C (heckeCoeff d p) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) =
        1 - PowerSeries.C (heckeCoeff d p) * PowerSeries.X +
          PowerSeries.C (p : ℤ) * PowerSeries.X ^ 2 := by
      rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
        Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C,
        Polynomial.coe_C]
    rw [hcoe]
    refine ⟨?_, by simp⟩
    have hcoeff_X : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.X * g) =
        if 1 ≤ m then g.coeff (m - 1) else 0 := fun m => by
      rw [← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul']
    ext n
    rw [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, hcoeff_X, PowerSeries.coeff_X_pow_mul']
    rcases n with _ | _ | n
    · simp [g, (heckeCoeff_isMultiplicative d).map_one]
    · simp [g, (heckeCoeff_isMultiplicative d).map_one]
    · simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        (by omega : 1 ≤ n + 2), (by omega : 2 ≤ n + 2),
        show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, g, PowerSeries.coeff_mk]
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega
      rcases hp_mod with hp1 | hp3
      · obtain ⟨π, hπ_norm, hπ_prim, _⟩ := point_count_eq_heckeCoeff_one_mod_four (d := d) (p := p) hd4 hp1 hpd
        have hrec := heckeCoeff_prime_pow_recurrence_one_mod_four (d := d) hp hpd hπ_norm hπ_prim n
        linarith
      · have h0 := heckeCoeff_prime_pow_three_mod_four (d := d) (k := n) hp hp3 hpd
        have h2 := heckeCoeff_prime_pow_three_mod_four (d := d) (k := n + 2) hp hp3 hpd
        have hp1' := heckeCoeff_prime_pow_three_mod_four (d := d) (k := 1) hp hp3 hpd
        simp only [pow_one, Nat.not_even_one, ↓reduceIte] at hp1'
        rw [hp1', zero_mul, sub_zero, h2, h0]
        by_cases hev : Even n
        · obtain ⟨m, rfl⟩ := hev
          have hev2 : Even (m + m + 2) := ⟨m + 1, by omega⟩
          rw [if_pos hev2, if_pos ⟨m, rfl⟩, show (m + m + 2) / 2 = m + 1 by omega,
            show (m + m) / 2 = m by omega, pow_succ']
          ring
        · have hnev2 : ¬ Even (n + 2) := fun ⟨m, hm⟩ => hev ⟨m - 1, by omega⟩
          rw [if_neg hnev2, if_neg hev, mul_zero, add_zero]

lemma curve_LFunction_eq_heckeCoeff {d : ℕ} (hd4 : d % 4 = 1) (hdsf : Squarefree d) :
    (OMA.S_mo_476863.curve 2 (d : ℤ)).LFunction = heckeCoeff d := by
  classical
  let W := OMA.S_mo_476863.curve 2 (d : ℤ)
  let F : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) → ArithmeticFunction ℤ :=
    fun v => (W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  have hq_eq : ∀ v, Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := fun v => (local_residue_card_and_val v).2.1
  have hF_ps : ∀ v, F v = ArithmeticFunction.ofPowerSeries (Rat.HeightOneSpectrum.primesEquiv v).1
      (PowerSeries.mk fun k => heckeCoeff d ((Rat.HeightOneSpectrum.primesEquiv v).1 ^ k)) := by
    intro v
    dsimp [F, WeierstrassCurve.localEulerFactor]
    rw [hq_eq v, local_powerSeries_eq_heckeCoeff hd4 hdsf v]
  have hF_mult : ∀ v, (F v).IsMultiplicative := by
    intro v
    rw [hF_ps v]
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      (Rat.HeightOneSpectrum.primesEquiv v).2.isPrimePow _
      (by simp [(heckeCoeff_isMultiplicative d).map_one])
  have hL_mult : W.LFunction.IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_eulerProduct F hF_mult
  have hNorth : Northcott (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
      (Rat.HeightOneSpectrum.primesEquiv v).1) := ⟨fun B => by
    have hsub : {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) |
        (Rat.HeightOneSpectrum.primesEquiv v).1 ≤ B} ⊆
        (fun n : ℕ => if h : n.Prime then Rat.HeightOneSpectrum.primesEquiv.symm ⟨n, h⟩ else
          Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩) '' (Set.Iic B) := by
      intro v hv
      refine ⟨(Rat.HeightOneSpectrum.primesEquiv v).1, hv, ?_⟩
      dsimp only
      rw [dif_pos (Rat.HeightOneSpectrum.primesEquiv v).2]
      exact Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v
    exact ((Set.finite_Iic B).image _).subset hsub⟩
  have hprime_pow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, W.LFunction (p ^ k) = heckeCoeff d (p ^ k) := by
    intro p hp k
    let v₀ := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩
    have hv₀_p : (Rat.HeightOneSpectrum.primesEquiv v₀).1 = p :=
      congr_arg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
    have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
      (q := fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
        (Rat.HeightOneSpectrum.primesEquiv v).1)
      (f := fun v => PowerSeries.mk fun k => heckeCoeff d ((Rat.HeightOneSpectrum.primesEquiv v).1 ^ k))
      (fun v => by simp [(heckeCoeff_isMultiplicative d).map_one]) (p ^ k)
    rw [Filter.eventually_atTop] at htend
    obtain ⟨s₀, hs₀⟩ := htend
    let s := insert v₀ s₀
    have hs := hs₀ s (Finset.subset_insert v₀ s₀)
    have hFeq : (fun v => ArithmeticFunction.ofPowerSeries (Rat.HeightOneSpectrum.primesEquiv v).1
        (PowerSeries.mk fun k => heckeCoeff d ((Rat.HeightOneSpectrum.primesEquiv v).1 ^ k))) = F := by
      ext v n; exact (hF_ps v).symm ▸ rfl
    rw [hFeq] at hs
    change ArithmeticFunction.eulerProduct F (p ^ k) = heckeCoeff d (p ^ k)
    rw [← hs]
    have hprod_split : (∏ v ∈ s, F v) = F v₀ * (∏ v ∈ s.erase v₀, F v) :=
      (Finset.mul_prod_erase s F (Finset.mem_insert_self v₀ s₀)).symm
    rw [hprod_split, ArithmeticFunction.mul_apply]
    have hother : ∀ v ∈ s.erase v₀, ∀ m : ℕ, F v (p ^ m) = if m = 0 then 1 else 0 := by
      intro v hv m
      have hv_ne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      have hq_ne : (Rat.HeightOneSpectrum.primesEquiv v).1 ≠ p := by
        intro hq
        apply hv_ne
        apply Rat.HeightOneSpectrum.primesEquiv.injective
        exact Subtype.ext (hq.trans hv₀_p.symm)
      have hq_pr : (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
        (Rat.HeightOneSpectrum.primesEquiv v).2
      rw [hF_ps v]
      rcases m with _ | m
      · simp [(heckeCoeff_isMultiplicative d).map_one]
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [ArithmeticFunction.ofPowerSeries_apply hq_pr.one_lt, Function.extend_apply',
          Pi.zero_apply]
        rintro ⟨j, hj⟩
        have hj0 : j ≠ 0 := by
          rintro rfl
          simp only [pow_zero] at hj
          have h1 : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
          omega
        have hq_dvd : (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ p ^ (m + 1) :=
          hj ▸ dvd_pow_self _ hj0
        have hq_dvd_p : (Rat.HeightOneSpectrum.primesEquiv v).1 ∣ p := hq_pr.dvd_of_dvd_pow hq_dvd
        exact hq_ne ((Nat.prime_dvd_prime_iff_eq hq_pr hp).mp hq_dvd_p)
    have hprod_other : ∀ m : ℕ, (∏ v ∈ s.erase v₀, F v) (p ^ m) = if m = 0 then 1 else 0 := by
      intro m
      generalize ht : s.erase v₀ = t
      have hother' : ∀ v ∈ t, ∀ r : ℕ, F v (p ^ r) = if r = 0 then 1 else 0 := ht ▸ hother
      clear ht hother
      revert m
      induction t using Finset.cons_induction with
      | empty =>
        intro m
        simp only [Finset.prod_empty, ArithmeticFunction.one_apply]
        rcases m with _ | m
        · simp
        · simp [hp.ne_one]
      | cons a t ha ih =>
        intro m
        rw [Finset.prod_cons, ArithmeticFunction.mul_apply]
        have hterm : ∀ x ∈ (p ^ m).divisorsAntidiagonal,
            F a x.1 * (∏ v ∈ t, F v) x.2 = if x = (1, 1) then 1 else 0 := by
          intro ⟨u, w⟩ hmem
          rw [Nat.mem_divisorsAntidiagonal] at hmem
          obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨w, hmem.1.symm⟩
          obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨p ^ i, by rw [mul_comm]; exact hmem.1.symm⟩
          rw [hother' a (Finset.mem_cons_self a t) i,
            ih (fun v hv => hother' v (Finset.mem_cons_of_mem hv)) j]
          rcases i with _ | i <;> rcases j with _ | j
          · simp
          · simp [hp.ne_one]
          · simp [hp.ne_one]
          · simp [hp.ne_one]
        rw [Finset.sum_congr rfl hterm]
        rcases m with _ | m
        · simp
        · rw [Finset.sum_eq_zero]
          · simp
          · intro ⟨u, w⟩ hmem
            rw [Nat.mem_divisorsAntidiagonal] at hmem
            rw [if_neg]
            rintro ⟨rfl, rfl⟩
            have hlt : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
            have heq1 : (1 : ℕ) = p ^ (m + 1) := by simpa using hmem.1
            omega
    rw [Finset.sum_eq_single (p ^ k, 1)]
    · rw [show (1 : ℕ) = p ^ 0 by simp, hprod_other 0, if_pos rfl, mul_one, hF_ps v₀, hv₀_p,
        ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt, PowerSeries.coeff_mk]
    · intro ⟨u, w⟩ hmem hne
      rw [Nat.mem_divisorsAntidiagonal] at hmem
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ⟨u, by rw [mul_comm]; exact hmem.1.symm⟩
      rcases j with _ | j
      · exfalso; apply hne
        simp only [pow_zero, mul_one] at hmem
        exact Prod.ext hmem.1 rfl
      · rw [hprod_other (j + 1), if_neg (Nat.succ_ne_zero j), mul_zero]
    · intro hnotmem
      exfalso; apply hnotmem
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨mul_one _, (pow_pos hp.pos k).ne'⟩
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h1 := Nat.prod_factorization_pow_eq_self hn.ne'
      simpa [Finsupp.prod, Nat.support_factorization] using h1
    rw [← hfac]
    rw [hL_mult.map_prod (g := fun p => p ^ n.factorization p) (s := n.primeFactors)
      (fun p hp q hq hpq => ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)]
    rw [(heckeCoeff_isMultiplicative d).map_prod (g := fun p => p ^ n.factorization p)
      (s := n.primeFactors) (fun p hp q hq hpq => ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _)]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact hprime_pow p (Nat.prime_of_mem_primeFactors hp) (n.factorization p)

/-! ### Stage 3: 2D Theta function, finite Fourier transform, and modularity -/

lemma primUnit_mod8 (a b : ℤ) : primUnit ⟨a, b⟩ = primUnit ⟨a % 8, b % 8⟩ := by
  have ha2 : a % 2 = (a % 8) % 2 := by omega
  have hb2 : b % 2 = (b % 8) % 2 := by omega
  have hab4 : (a + b) % 4 = (a % 8 + b % 8) % 4 := by omega
  have hba4 : (b - a) % 4 = (b % 8 - a % 8) % 4 := by omega
  simp only [primUnit, ha2, hb2, hab4, hba4]

lemma chi2Prim_mod8 (z w : GaussianInt) (him : z.im % 8 = w.im % 8) :
    chi2Prim z = chi2Prim w := by
  simp only [chi2Prim, him]

lemma chi2_mod8 (a b : ℤ) : chi2 ⟨a, b⟩ = chi2 ⟨a % 8, b % 8⟩ := by
  unfold chi2
  rw [primUnit_mod8 a b]
  congr 1
  apply chi2Prim_mod8
  simp only [Zsqrtd.im_mul]
  rw [Int.add_emod, Int.add_emod ((primUnit ⟨a % 8, b % 8⟩).re * (b % 8))]
  conv_lhs => rw [Int.mul_emod _ b, Int.mul_emod _ a]
  conv_rhs => rw [Int.mul_emod _ (b % 8), Int.mul_emod _ (a % 8)]
  simp only [Int.emod_emod]

lemma c2_mod8 (a b : ℤ) : c2 a b = c2 (a % 8) (b % 8) := by
  simp only [c2, chi2_mod8 a b]

lemma chi2_im_eq_neg_c2_swap_fin8 :
    ∀ a b : Fin 8, (chi2 ⟨(a : ℤ), (b : ℤ)⟩).im = -c2 (b : ℤ) (a : ℤ) := by
  decide

lemma chi2_im_eq_neg_c2_swap (a b : ℤ) : (chi2 ⟨a, b⟩).im = -c2 b a := by
  rw [chi2_mod8 a b, c2_mod8 b a]
  have ha : 0 ≤ a % 8 ∧ a % 8 < 8 := ⟨Int.emod_nonneg a (by norm_num), Int.emod_lt_of_pos a (by norm_num)⟩
  have hb : 0 ≤ b % 8 ∧ b % 8 < 8 := ⟨Int.emod_nonneg b (by norm_num), Int.emod_lt_of_pos b (by norm_num)⟩
  have h := chi2_im_eq_neg_c2_swap_fin8 ⟨(a % 8).toNat, by omega⟩ ⟨(b % 8).toNat, by omega⟩
  simpa [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1] using h

lemma heckeVal_re_eq_cd (d : ℕ) (a b : ℤ) :
    (heckeVal d ⟨a, b⟩).re = cd d a b * a + cd d b a * b := by
  unfold heckeVal cd c2
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul,
    add_zero, zsqrtd_norm_eq]
  have him := chi2_im_eq_neg_c2_swap a b
  unfold c2 at him
  rw [him]
  have hcomm : b * b + a * a = a * a + b * b := add_comm _ _
  rw [hcomm]
  ring

lemma c2_mul_five_fin8 :
    ∀ a b : Fin 8, c2 (5 * (a : ℤ)) (5 * (b : ℤ)) = c2 (a : ℤ) (b : ℤ) := by
  decide

lemma c2_mul_mod4 {d : ℕ} (hd : d % 4 = 1) (a b : ℤ) : c2 (d * a) (d * b) = c2 a b := by
  rw [c2_mod8 (d * a) (d * b), c2_mod8 a b]
  have ha : 0 ≤ a % 8 ∧ a % 8 < 8 := ⟨Int.emod_nonneg a (by norm_num), Int.emod_lt_of_pos a (by norm_num)⟩
  have hb : 0 ≤ b % 8 ∧ b % 8 < 8 := ⟨Int.emod_nonneg b (by norm_num), Int.emod_lt_of_pos b (by norm_num)⟩
  have hd8 : d % 8 = 1 ∨ d % 8 = 5 := by omega
  rcases hd8 with h1 | h5
  · have hda : (d * a) % 8 = a % 8 := by
      rw [Int.mul_emod, show ((d : ℤ) % 8) = 1 by omega, one_mul, Int.emod_emod]
    have hdb : (d * b) % 8 = b % 8 := by
      rw [Int.mul_emod, show ((d : ℤ) % 8) = 1 by omega, one_mul, Int.emod_emod]
    rw [hda, hdb]
  · have hda : (d * a) % 8 = (5 * (a % 8)) % 8 := by
      rw [Int.mul_emod, show ((d : ℤ) % 8) = 5 by omega]
    have hdb : (d * b) % 8 = (5 * (b % 8)) % 8 := by
      rw [Int.mul_emod, show ((d : ℤ) % 8) = 5 by omega]
    rw [hda, hdb, ← c2_mod8]
    have h := c2_mul_five_fin8 ⟨(a % 8).toNat, by omega⟩ ⟨(b % 8).toNat, by omega⟩
    simpa [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1] using h

lemma cd_mod (d : ℕ) (a b : ℤ) :
    cd d a b = cd d (a % (8 * d : ℕ)) (b % (8 * d : ℕ)) := by
  unfold cd
  congr 1
  · rw [c2_mod8 a b, c2_mod8 (a % (8 * d : ℕ)) (b % (8 * d : ℕ))]
    have hd8 : (8 : ℤ) ∣ ((8 * d : ℕ) : ℤ) := ⟨d, by push_cast; ring⟩
    rw [Int.emod_emod_of_dvd a hd8, Int.emod_emod_of_dvd b hd8]
  · rw [jacobiSym.mod_left (a * a + b * b) d,
      jacobiSym.mod_left (a % (8 * d : ℕ) * (a % (8 * d : ℕ)) +
        b % (8 * d : ℕ) * (b % (8 * d : ℕ))) d]
    congr 1
    have hdd : (d : ℤ) ∣ ((8 * d : ℕ) : ℤ) := ⟨8, by push_cast; ring⟩
    have ha : (a % (8 * d : ℕ)) % (d : ℤ) = a % (d : ℤ) := Int.emod_emod_of_dvd a hdd
    have hb : (b % (8 * d : ℕ)) % (d : ℤ) = b % (d : ℤ) := Int.emod_emod_of_dvd b hdd
    rw [Int.add_emod, Int.mul_emod a a, Int.mul_emod b b, ← ha, ← hb,
      ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

lemma cd_add_mul (d : ℕ) (k l a b : ℤ) :
    cd d (k * (8 * d : ℕ) + a) (l * (8 * d : ℕ) + b) = cd d a b := by
  rw [cd_mod d (k * (8 * d : ℕ) + a) (l * (8 * d : ℕ) + b),
    Int.mul_add_emod_self_right, Int.mul_add_emod_self_right, ← cd_mod]

lemma eUnit_add (N : ℕ) (k₁ k₂ : ℤ) :
    eUnit N (k₁ + k₂) = eUnit N k₁ * eUnit N k₂ := by
  unfold eUnit
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eUnit_zero (N : ℕ) : eUnit N 0 = 1 := by
  simp [eUnit]

lemma eUnit_add_mul {N : ℕ} (hN : N ≠ 0) (k m : ℤ) :
    eUnit N (k + (N : ℤ) * m) = eUnit N k := by
  rw [eUnit_add]
  suffices h : eUnit N ((N : ℤ) * m) = 1 by rw [h, mul_one]
  unfold eUnit
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : 2 * Real.pi * Complex.I * (((N : ℤ) * m : ℤ) : ℂ) / (N : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hNc]
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I m

lemma eUnit_mod {N : ℕ} (hN : N ≠ 0) (k : ℤ) :
    eUnit N (k % (N : ℤ)) = eUnit N k := by
  have h := eUnit_add_mul hN (k % (N : ℤ)) (k / (N : ℤ))
  rw [show k % (N : ℤ) + (N : ℤ) * (k / (N : ℤ)) = k by linarith [Int.emod_add_mul_ediv k (N : ℤ)]] at h
  exact h.symm

lemma eUnit_pow (N : ℕ) (n : ℕ) : (eUnit N 1) ^ n = eUnit N (n : ℤ) := by
  induction n with
  | zero => simp [eUnit_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← eUnit_add]
    push_cast
    rfl

lemma eUnit_mul_split {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (x y : ℤ) :
    eUnit (m * n) ((n : ℤ) * x + (m : ℤ) * y) = eUnit m x * eUnit n y := by
  unfold eUnit
  rw [← Complex.exp_add]
  congr 1
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp [hmc, hnc]

lemma eUnit_eight_sq : (eUnit 8 1) ^ 2 = Complex.I := by
  rw [eUnit_pow]
  unfold eUnit
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (((2 : ℕ) : ℤ) : ℂ) / ((8 : ℕ) : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.exp_pi_div_two_mul_I

lemma eUnit_eight_pow_four : (eUnit 8 1) ^ 4 = -1 := by
  have : (eUnit 8 1) ^ 4 = ((eUnit 8 1) ^ 2) ^ 2 := by ring
  rw [this, eUnit_eight_sq, Complex.I_sq]

lemma c2_fin8_val (r s : Fin 8) :
    c2 (r : ℤ) (s : ℤ) =
      (if r.1 = 1 ∧ s.1 = 0 then 1
       else if r.1 = 1 ∧ s.1 = 4 then -1
       else if r.1 = 3 ∧ s.1 = 0 then -1
       else if r.1 = 3 ∧ s.1 = 4 then 1
       else if r.1 = 5 ∧ s.1 = 0 then 1
       else if r.1 = 5 ∧ s.1 = 4 then -1
       else if r.1 = 7 ∧ s.1 = 0 then -1
       else if r.1 = 7 ∧ s.1 = 4 then 1
       else if r.1 = 2 ∧ s.1 % 2 = 1 then 1
       else if r.1 = 6 ∧ s.1 % 2 = 1 then -1
       else 0) := by
  revert r s; decide

lemma fourier_c2_fin8 (u' v' : Fin 8) :
    ∑ r : Fin 8, ∑ s : Fin 8, (c2 (r : ℤ) (s : ℤ) : ℂ) *
        eUnit 8 ((u' : ℤ) * r + (v' : ℤ) * s) =
      8 * Complex.I * (c2 (u' : ℤ) (v' : ℤ) : ℂ) := by
  set ζ : ℂ := eUnit 8 1
  have hζ2 : ζ ^ 2 = Complex.I := eUnit_eight_sq
  have hζ4 : ζ ^ 4 = -1 := eUnit_eight_pow_four
  have he : ∀ k : ℕ, eUnit 8 (k : ℤ) = ζ ^ k := fun k => (eUnit_pow 8 k).symm
  have hsum_expand :
      ∑ r : Fin 8, ∑ s : Fin 8, (c2 (r : ℤ) (s : ℤ) : ℂ) *
        eUnit 8 ((u' : ℤ) * r + (v' : ℤ) * s) =
      (ζ ^ u'.1 - ζ ^ (3 * u'.1) + ζ ^ (5 * u'.1) - ζ ^ (7 * u'.1)) * (1 - ζ ^ (4 * v'.1)) +
      (ζ ^ (2 * u'.1) - ζ ^ (6 * u'.1)) *
        (ζ ^ v'.1 + ζ ^ (3 * v'.1) + ζ ^ (5 * v'.1) + ζ ^ (7 * v'.1)) := by
    have hsplit : ∀ r s : Fin 8, eUnit 8 ((u' : ℤ) * r + (v' : ℤ) * s) =
        ζ ^ (r.1 * u'.1) * ζ ^ (s.1 * v'.1) := by
      intro r s
      rw [eUnit_add]
      have h1 : (u' : ℤ) * (r : ℤ) = ((r.1 * u'.1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : (v' : ℤ) * (s : ℤ) = ((s.1 * v'.1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2, he, he]
    simp_rw [hsplit, c2_fin8_val]
    simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  rw [hsum_expand, c2_fin8_val]
  have hpow : ∀ n : ℕ, ζ ^ n = ζ ^ (n % 8) := by
    intro n
    have h8 : ζ ^ 8 = 1 := by
      calc ζ ^ 8 = (ζ ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hζ4]
        _ = 1 := by norm_num
    conv_lhs => rw [← Nat.div_add_mod n 8, pow_add, pow_mul, h8, one_pow, one_mul]
  have h3 : ζ ^ 3 = Complex.I * ζ := by calc ζ ^ 3 = ζ ^ 2 * ζ := by ring
    _ = Complex.I * ζ := by rw [hζ2]
  have h5 : ζ ^ 5 = -ζ := by calc ζ ^ 5 = ζ ^ 4 * ζ := by ring
    _ = -ζ := by rw [hζ4]; ring
  have h6 : ζ ^ 6 = -Complex.I := by calc ζ ^ 6 = ζ ^ 4 * ζ ^ 2 := by ring
    _ = -Complex.I := by rw [hζ4, hζ2]; ring
  have h7 : ζ ^ 7 = -Complex.I * ζ := by calc ζ ^ 7 = ζ ^ 4 * ζ ^ 2 * ζ := by ring
    _ = -Complex.I * ζ := by rw [hζ4, hζ2]; ring
  have hA : (ζ ^ u'.1 - ζ ^ (3 * u'.1) + ζ ^ (5 * u'.1) - ζ ^ (7 * u'.1)) =
      if u'.1 = 2 then 4 * Complex.I else if u'.1 = 6 then -4 * Complex.I else 0 := by
    rw [hpow u'.1, hpow (3 * u'.1), hpow (5 * u'.1), hpow (7 * u'.1)]
    fin_cases u' <;> norm_num [hζ2, h3, hζ4, h5, h6, h7] <;> try ring
  have hB : (1 - ζ ^ (4 * v'.1)) = if v'.1 % 2 = 1 then 2 else 0 := by
    rw [hpow (4 * v'.1)]
    fin_cases v' <;> norm_num [hζ4]
  have hC : (ζ ^ (2 * u'.1) - ζ ^ (6 * u'.1)) =
      if u'.1 = 1 ∨ u'.1 = 5 then 2 * Complex.I
      else if u'.1 = 3 ∨ u'.1 = 7 then -2 * Complex.I else 0 := by
    rw [hpow (2 * u'.1), hpow (6 * u'.1)]
    fin_cases u' <;> norm_num [hζ2, hζ4, h6] <;> ring
  have hD : (ζ ^ v'.1 + ζ ^ (3 * v'.1) + ζ ^ (5 * v'.1) + ζ ^ (7 * v'.1)) =
      if v'.1 = 0 then 4 else if v'.1 = 4 then -4 else 0 := by
    rw [hpow v'.1, hpow (3 * v'.1), hpow (5 * v'.1), hpow (7 * v'.1)]
    fin_cases v' <;> norm_num [hζ2, h3, hζ4, h5, h6, h7]
  rw [hA, hB, hC, hD]
  fin_cases u' <;> fin_cases v' <;> norm_num <;> try ring

lemma fourier_c2_mod8 (u v : ℤ) :
    ∑ r : Fin 8, ∑ s : Fin 8, (c2 (r : ℤ) (s : ℤ) : ℂ) * eUnit 8 (u * r + v * s) =
      8 * Complex.I * (c2 u v : ℂ) := by
  have hu_mod : ∀ r s : Fin 8, eUnit 8 (u * r + v * s) =
      eUnit 8 ((u % 8) * r + (v % 8) * s) := by
    intro r s
    rw [← eUnit_mod (by norm_num : (8 : ℕ) ≠ 0) (u * r + v * s),
      ← eUnit_mod (by norm_num : (8 : ℕ) ≠ 0) ((u % 8) * r + (v % 8) * s)]
    congr 1
    have h1 : (u * (r : ℤ)) % 8 = (u % 8 * (r : ℤ)) % 8 := by
      conv_lhs => rw [Int.mul_emod]
      conv_rhs => rw [Int.mul_emod]
      rw [Int.emod_emod]
    have h2 : (v * (s : ℤ)) % 8 = (v % 8 * (s : ℤ)) % 8 := by
      conv_lhs => rw [Int.mul_emod]
      conv_rhs => rw [Int.mul_emod]
      rw [Int.emod_emod]
    omega
  simp_rw [hu_mod]
  rw [c2_mod8 u v]
  have hu0 : 0 ≤ u % 8 ∧ u % 8 < 8 := ⟨Int.emod_nonneg u (by norm_num), Int.emod_lt_of_pos u (by norm_num)⟩
  have hv0 : 0 ≤ v % 8 ∧ v % 8 < 8 := ⟨Int.emod_nonneg v (by norm_num), Int.emod_lt_of_pos v (by norm_num)⟩
  let u' : Fin 8 := ⟨(u % 8).toNat, by omega⟩
  let v' : Fin 8 := ⟨(v % 8).toNat, by omega⟩
  have hu' : (u' : ℤ) = u % 8 := Int.toNat_of_nonneg hu0.1
  have hv' : (v' : ℤ) = v % 8 := Int.toNat_of_nonneg hv0.1
  rw [← hu', ← hv']
  exact fourier_c2_fin8 u' v'

lemma fourier_jacobi_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hp4 : p % 4 = 1) (u v : ℤ) :
    ∑ r : ZMod p, ∑ s : ZMod p,
        (jacobiSym ((r.val : ℤ) * (r.val : ℤ) + (s.val : ℤ) * (s.val : ℤ)) p : ℂ) *
        eUnit p (u * (r.val : ℤ) + v * (s.val : ℤ)) =
      (p : ℂ) * (jacobiSym (u * u + v * v) p : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp_ne0 : p ≠ 0 := hp.ne_zero
  have hp2 : p ≠ 2 := by omega
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
    have hge : 2 ≤ p := hp.two_le
    omega
  -- Construct primitive additive character `ψ : AddChar (ZMod p) ℂ`
  set ζ : ℂ := eUnit p 1
  have hζ_pow : ζ ^ p = 1 := by
    rw [eUnit_pow]
    have h := eUnit_add_mul hp_ne0 0 1
    simpa [eUnit_zero] using h
  have hζ_ne1 : ζ ≠ 1 := by
    intro h
    dsimp only [ζ, eUnit] at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have heq : ((p : ℂ)⁻¹) = (n : ℂ) := by
      simp only [Int.cast_one] at hn
      have h1 : 2 * Real.pi * Complex.I * (1 : ℂ) / (p : ℂ) =
          (2 * Real.pi * Complex.I) * (p : ℂ)⁻¹ := by ring
      have h2 : (n : ℂ) * (2 * Real.pi * Complex.I) = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      rw [h1, h2] at hn
      exact mul_left_cancel₀ hpi hn
    have hnp : (n : ℂ) * (p : ℂ) = 1 := by
      rw [← heq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp_ne0)]
    have hnpZ : n * (p : ℤ) = 1 := by exact_mod_cast hnp
    have hdvd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have := Int.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  let ψ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hζ_pow
  have hψ_ne1 : ψ ≠ 1 := by
    intro h
    have h1 : ψ 1 = 1 := by rw [h]; rfl
    rw [AddChar.zmodChar_apply, ZMod.val_one, pow_one] at h1
    exact hζ_ne1 h1
  have hψ_prim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ_ne1
  have hψ_eq : ∀ x : ZMod p, ψ x = eUnit p (x.val : ℤ) := by
    intro x
    rw [AddChar.zmodChar_apply, eUnit_pow]
  -- Construct quadratic multiplicative character `χ : MulChar (ZMod p) ℂ`
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_quad : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hχ_ne1 : χ ≠ 1 := by
    intro h
    have h1 : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one (by
      rw [ZMod.ringChar_zmod_n]; exact hp2)
    apply h1
    ext x
    have hx : χ x = (1 : MulChar (ZMod p) ℂ) x := by rw [h]
    simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom, MulChar.one_apply x.isUnit] at hx ⊢
    exact_mod_cast hx
  have hχ_jacobi : ∀ x : ZMod p, χ x = (jacobiSym (x.val : ℤ) p : ℂ) := by
    intro x
    simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
    have hleg : quadraticChar (ZMod p) x = legendreSym p (x.val : ℤ) := by
      change quadraticChar (ZMod p) x = quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p)
      simp
    rw [hleg, jacobiSym.legendreSym.to_jacobiSym]
  have hχ_jacobi_int : ∀ m : ℤ, χ (m : ZMod p) = (jacobiSym m p : ℂ) := by
    intro m
    rw [hχ_jacobi]
    congr 1
    rw [jacobiSym.mod_left m p, jacobiSym.mod_left ((m : ZMod p).val : ℤ) p]
    congr 1
    have hdvd : (p : ℤ) ∣ (((m : ZMod p).val : ℤ) - m) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; simp)
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  -- Find `J : ZMod p` with `J ^ 2 = -1`
  have hJ_ex : ∃ J : ZMod p, J ^ 2 = -1 := by
    have h := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    rcases h with ⟨J, hJ⟩
    exact ⟨J, by rw [sq, ← hJ]⟩
  obtain ⟨J, hJ⟩ := hJ_ex
  have hJ_ne0 : J ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hJ
    have : (1 : ZMod p) = 0 := by linear_combination hJ
    exact one_ne_zero this
  have hχ_neg1 : χ (-1) = 1 := by
    rw [← hJ, sq, map_mul, ← sq, ← MulChar.pow_apply' _ two_ne_zero, hχ_quad.sq_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hJ_ne0)]
  -- Bijection `(r, s) ↦ (r + J * s, r - J * s)`
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun q => (q.1 + J * q.2, q.1 - J * q.2)
      invFun := fun q => ((q.1 + q.2) * (2 : ZMod p)⁻¹, (q.1 - q.2) * (2 * J)⁻¹)
      left_inv := fun ⟨r, s⟩ => by
        ext <;> dsimp only <;> field_simp [h2_ne0, hJ_ne0] <;> ring
      right_inv := fun ⟨x, y⟩ => by
        ext <;> dsimp only <;> field_simp [h2_ne0, hJ_ne0] <;> ring }
  let a : ZMod p := ((u : ZMod p) - J * (v : ZMod p)) * (2 : ZMod p)⁻¹
  let b : ZMod p := ((u : ZMod p) + J * (v : ZMod p)) * (2 : ZMod p)⁻¹
  have hsum_eq :
      ∑ r : ZMod p, ∑ s : ZMod p,
        (jacobiSym ((r.val : ℤ) * (r.val : ℤ) + (s.val : ℤ) * (s.val : ℤ)) p : ℂ) *
        eUnit p (u * (r.val : ℤ) + v * (s.val : ℤ)) =
      (∑ x : ZMod p, χ x * ψ (a * x)) * (∑ y : ZMod p, χ y * ψ (b * y)) := by
    rw [← Fintype.sum_prod_type', Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ (fun ⟨r, s⟩ => ?_)
    have hnorm : (r : ZMod p) * r + s * s = (r + J * s) * (r - J * s) := by
      have : (r + J * s) * (r - J * s) = r * r - J ^ 2 * (s * s) := by ring
      rw [this, hJ]; ring
    have hchi : (jacobiSym ((r.val : ℤ) * (r.val : ℤ) + (s.val : ℤ) * (s.val : ℤ)) p : ℂ) =
        χ (r + J * s) * χ (r - J * s) := by
      rw [← map_mul, ← hnorm, ← hχ_jacobi_int]
      congr 1; push_cast; simp
    have hlin : (u : ZMod p) * r + (v : ZMod p) * s = a * (r + J * s) + b * (r - J * s) := by
      dsimp only [a, b]
      have h1 : ((u : ZMod p) - J * (v : ZMod p)) * (2 : ZMod p)⁻¹ * (r + J * s) +
          ((u : ZMod p) + J * (v : ZMod p)) * (2 : ZMod p)⁻¹ * (r - J * s) =
          (2 * (2 : ZMod p)⁻¹) * ((u : ZMod p) * r - J ^ 2 * (v : ZMod p) * s) := by ring
      rw [h1, mul_inv_cancel₀ h2_ne0, one_mul, hJ]; ring
    have hpsi : eUnit p (u * (r.val : ℤ) + v * (s.val : ℤ)) =
        ψ (a * (r + J * s)) * ψ (b * (r - J * s)) := by
      rw [← ψ.map_add_eq_mul, ← hlin, hψ_eq]
      rw [← eUnit_mod hp_ne0 (u * (r.val : ℤ) + v * (s.val : ℤ)),
        ← eUnit_mod hp_ne0 ((((u : ZMod p) * r + (v : ZMod p) * s).val : ℤ))]
      congr 1
      have hdvd : (p : ℤ) ∣ ((((u : ZMod p) * r + (v : ZMod p) * s).val : ℤ) -
          (u * (r.val : ℤ) + v * (s.val : ℤ))) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; simp)
      exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)).symm
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hchi, hpsi]; ring
  rw [hsum_eq]
  have hab_prod : 4 * (a * b) = (u : ZMod p) * (u : ZMod p) + (v : ZMod p) * (v : ZMod p) := by
    dsimp only [a, b]
    have h1 : 4 * (((u : ZMod p) - J * (v : ZMod p)) * (2 : ZMod p)⁻¹ *
        (((u : ZMod p) + J * (v : ZMod p)) * (2 : ZMod p)⁻¹)) =
        (2 * (2 : ZMod p)⁻¹) ^ 2 * ((u : ZMod p) * (u : ZMod p) - J ^ 2 * ((v : ZMod p) * (v : ZMod p))) := by
      ring
    rw [h1, mul_inv_cancel₀ h2_ne0, one_pow, one_mul, hJ]; ring
  have hRHS : (jacobiSym (u * u + v * v) p : ℂ) = χ (a * b) := by
    rw [← hχ_jacobi_int]
    have h4 : ((u * u + v * v : ℤ) : ZMod p) = (2 : ZMod p) * (2 : ZMod p) * (a * b) := by
      push_cast; rw [← hab_prod]; ring
    rw [h4, map_mul, map_mul, ← sq, ← MulChar.pow_apply' _ two_ne_zero, hχ_quad.sq_eq_one,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr h2_ne0), one_mul]
  rw [hRHS]
  by_cases ha : a = 0
  · rw [ha, zero_mul, MulChar.map_zero, mul_zero]
    have h0 : ∑ x : ZMod p, χ x * ψ (0 * x) = 0 := by
      simp_rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
      exact χ.sum_eq_zero_of_ne_one hχ_ne1
    rw [h0, zero_mul]
  · by_cases hb : b = 0
    · rw [hb, mul_zero, MulChar.map_zero, mul_zero]
      have h0 : ∑ y : ZMod p, χ y * ψ (0 * y) = 0 := by
        simp_rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
        exact χ.sum_eq_zero_of_ne_one hχ_ne1
      rw [h0, mul_zero]
    · have ha_g : ∑ x : ZMod p, χ x * ψ (a * x) = χ a * gaussSum χ ψ := by
        have h1 : ∑ x : ZMod p, χ x * ψ (a * x) = gaussSum χ (ψ.mulShift (Units.mk0 a ha : ZMod p)) := by
          simp [gaussSum, AddChar.mulShift_apply]
        rw [h1, gaussSum_mulShift_eq χ ψ (Units.mk0 a ha), hχ_quad.inv]
        rfl
      have hb_g : ∑ y : ZMod p, χ y * ψ (b * y) = χ b * gaussSum χ ψ := by
        have h1 : ∑ y : ZMod p, χ y * ψ (b * y) = gaussSum χ (ψ.mulShift (Units.mk0 b hb : ZMod p)) := by
          simp [gaussSum, AddChar.mulShift_apply]
        rw [h1, gaussSum_mulShift_eq χ ψ (Units.mk0 b hb), hχ_quad.inv]
        rfl
      rw [ha_g, hb_g]
      have hsq := gaussSum_sq hχ_ne1 hχ_quad hψ_prim
      rw [hχ_neg1, one_mul, ZMod.card] at hsq
      calc (χ a * gaussSum χ ψ) * (χ b * gaussSum χ ψ)
          = (χ a * χ b) * gaussSum χ ψ ^ 2 := by ring
        _ = χ (a * b) * (p : ℂ) := by rw [← map_mul, hsq]
        _ = (p : ℂ) * χ (a * b) := mul_comm _ _

lemma zmod_crt_bijective {m n : ℕ} (hcop : Nat.Coprime m n) [NeZero m] [NeZero n] :
    Function.Bijective (fun q : ZMod m × ZMod n =>
      ((n : ZMod (m * n)) * (q.1.val : ZMod (m * n)) +
        (m : ZMod (m * n)) * (q.2.val : ZMod (m * n)))) := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [ZMod.card]⟩
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
  have h1 : (n : ZMod m) * x₁ = (n : ZMod m) * x₂ := by
    have hcast := congr_arg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) heq
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at hcast
    exact hcast
  have h2 : (m : ZMod n) * y₁ = (m : ZMod n) * y₂ := by
    have hcast := congr_arg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) heq
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add,
      ZMod.natCast_zmod_val] at hcast
    exact hcast
  have hun : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime n m).mpr hcop.symm
  have hum : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr hcop
  exact Prod.ext (hun.mul_left_cancel h1) (hum.mul_left_cancel h2)

lemma jacobiSym_crt_sq {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n) (r₁ s₁ r₂ s₂ : ℤ) :
    jacobiSym (((n : ℤ) * r₁ + (m : ℤ) * r₂) * ((n : ℤ) * r₁ + (m : ℤ) * r₂) +
      ((n : ℤ) * s₁ + (m : ℤ) * s₂) * ((n : ℤ) * s₁ + (m : ℤ) * s₂)) (m * n) =
    jacobiSym (r₁ * r₁ + s₁ * s₁) m * jacobiSym (r₂ * r₂ + s₂ * s₂) n := by
  rw [jacobiSym.mul_right]
  congr 1
  · have hmod : (((n : ℤ) * r₁ + (m : ℤ) * r₂) * ((n : ℤ) * r₁ + (m : ℤ) * r₂) +
        ((n : ℤ) * s₁ + (m : ℤ) * s₂) * ((n : ℤ) * s₁ + (m : ℤ) * s₂)) % (m : ℤ) =
        ((n : ℤ) ^ 2 * (r₁ * r₁ + s₁ * s₁)) % (m : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      refine Int.emod_eq_zero_of_dvd ⟨2 * n * r₁ * r₂ + m * r₂ * r₂ + 2 * n * s₁ * s₂ + m * s₂ * s₂, ?_⟩
      ring
    rw [jacobiSym.mod_left _ m, hmod, ← jacobiSym.mod_left _ m, jacobiSym.mul_left,
      jacobiSym.sq_one' (Int.gcd_natCast_natCast n m ▸ hcop.symm), one_mul]
  · have hmod : (((n : ℤ) * r₁ + (m : ℤ) * r₂) * ((n : ℤ) * r₁ + (m : ℤ) * r₂) +
        ((n : ℤ) * s₁ + (m : ℤ) * s₂) * ((n : ℤ) * s₁ + (m : ℤ) * s₂)) % (n : ℤ) =
        ((m : ℤ) ^ 2 * (r₂ * r₂ + s₂ * s₂)) % (n : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      refine Int.emod_eq_zero_of_dvd ⟨2 * m * r₁ * r₂ + n * r₁ * r₁ + 2 * m * s₁ * s₂ + n * s₁ * s₁, ?_⟩
      ring
    rw [jacobiSym.mod_left _ n, hmod, ← jacobiSym.mod_left _ n, jacobiSym.mul_left,
      jacobiSym.sq_one' (Int.gcd_natCast_natCast m n ▸ hcop), one_mul]

lemma fourier_jacobi_mul {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (hm : ∀ u v : ℤ, ∑ r : ZMod m, ∑ s : ZMod m,
        (jacobiSym ((r.val : ℤ) * (r.val : ℤ) + (s.val : ℤ) * (s.val : ℤ)) m : ℂ) *
        eUnit m (u * (r.val : ℤ) + v * (s.val : ℤ)) =
      (m : ℂ) * (jacobiSym (u * u + v * v) m : ℂ))
    (hn : ∀ u v : ℤ, ∑ r : ZMod n, ∑ s : ZMod n,
        (jacobiSym ((r.val : ℤ) * (r.val : ℤ) + (s.val : ℤ) * (s.val : ℤ)) n : ℂ) *
        eUnit n (u * (r.val : ℤ) + v * (s.val : ℤ)) =
      (n : ℂ) * (jacobiSym (u * u + v * v) n : ℂ))
    (u v : ℤ) :
    ∑ r : ZMod (m * n), ∑ s : ZMod (m * n),
        (jacobiSym ((r.val : ℤ) * (r.val : ℤ) + (s.val : ℤ) * (s.val : ℤ)) (m * n) : ℂ) *
        eUnit (m * n) (u * (r.val : ℤ) + v * (s.val : ℤ)) =
      ((m * n : ℕ) : ℂ) * (jacobiSym (u * u + v * v) (m * n) : ℂ) := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let e := Equiv.ofBijective _ (zmod_crt_bijective hcop)
  have hterm : ∀ (r₁ s₁ : ZMod m) (r₂ s₂ : ZMod n),
      (jacobiSym (((e (r₁, r₂)).val : ℤ) * ((e (r₁, r₂)).val : ℤ) +
          ((e (s₁, s₂)).val : ℤ) * ((e (s₁, s₂)).val : ℤ)) (m * n) : ℂ) *
        eUnit (m * n) (u * ((e (r₁, r₂)).val : ℤ) + v * ((e (s₁, s₂)).val : ℤ)) =
      ((jacobiSym ((r₁.val : ℤ) * (r₁.val : ℤ) + (s₁.val : ℤ) * (s₁.val : ℤ)) m : ℂ) *
        eUnit m (u * (r₁.val : ℤ) + v * (s₁.val : ℤ))) *
      ((jacobiSym ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ)) n : ℂ) *
        eUnit n (u * (r₂.val : ℤ) + v * (s₂.val : ℤ))) := by
    intro r₁ s₁ r₂ s₂
    have he_mod : ∀ (x : ZMod m) (y : ZMod n),
        ((e (x, y)).val : ℤ) % ((m * n : ℕ) : ℤ) =
        ((n : ℤ) * (x.val : ℤ) + (m : ℤ) * (y.val : ℤ)) % ((m * n : ℕ) : ℤ) := by
      intro x y
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (m * n)).mp ?_
      push_cast
      simp [e]
    have hjac : jacobiSym (((e (r₁, r₂)).val : ℤ) * ((e (r₁, r₂)).val : ℤ) +
        ((e (s₁, s₂)).val : ℤ) * ((e (s₁, s₂)).val : ℤ)) (m * n) =
        jacobiSym ((r₁.val : ℤ) * (r₁.val : ℤ) + (s₁.val : ℤ) * (s₁.val : ℤ)) m *
        jacobiSym ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ)) n := by
      rw [← jacobiSym_crt_sq hcop (r₁.val : ℤ) (s₁.val : ℤ) (r₂.val : ℤ) (s₂.val : ℤ)]
      conv_lhs => rw [jacobiSym.mod_left _ (m * n)]
      conv_rhs => rw [jacobiSym.mod_left _ (m * n)]
      congr 1
      rw [Int.add_emod, Int.mul_emod ((e (r₁, r₂)).val : ℤ), Int.mul_emod ((e (s₁, s₂)).val : ℤ),
        he_mod r₁ r₂, he_mod s₁ s₂, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]
    have hexp : eUnit (m * n) (u * ((e (r₁, r₂)).val : ℤ) + v * ((e (s₁, s₂)).val : ℤ)) =
        eUnit m (u * (r₁.val : ℤ) + v * (s₁.val : ℤ)) *
        eUnit n (u * (r₂.val : ℤ) + v * (s₂.val : ℤ)) := by
      rw [← eUnit_mul_split (NeZero.ne m) (NeZero.ne n)]
      conv_lhs => rw [← eUnit_mod (Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n))]
      conv_rhs => rw [← eUnit_mod (Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n))]
      congr 1
      have hr := he_mod r₁ r₂
      have hs := he_mod s₁ s₂
      rw [Int.add_emod, Int.mul_emod u, Int.mul_emod v, hr, hs, ← Int.mul_emod, ← Int.mul_emod,
        ← Int.add_emod]
      congr 1; ring
    rw [hjac, hexp, Int.cast_mul]; ring
  calc ∑ r : ZMod (m * n), ∑ s : ZMod (m * n),
        (jacobiSym ((r.val : ℤ) * (r.val : ℤ) + (s.val : ℤ) * (s.val : ℤ)) (m * n) : ℂ) *
        eUnit (m * n) (u * (r.val : ℤ) + v * (s.val : ℤ))
      = ∑ p : ZMod m × ZMod n, ∑ q : ZMod m × ZMod n,
          (jacobiSym (((e p).val : ℤ) * ((e p).val : ℤ) +
            ((e q).val : ℤ) * ((e q).val : ℤ)) (m * n) : ℂ) *
          eUnit (m * n) (u * ((e p).val : ℤ) + v * ((e q).val : ℤ)) := by
        rw [← Fintype.sum_equiv e]
        intro p
        rw [← Fintype.sum_equiv e]
        intro q; rfl
    _ = ∑ r₁ : ZMod m, ∑ r₂ : ZMod n, ∑ s₁ : ZMod m, ∑ s₂ : ZMod n,
          ((jacobiSym ((r₁.val : ℤ) * (r₁.val : ℤ) + (s₁.val : ℤ) * (s₁.val : ℤ)) m : ℂ) *
            eUnit m (u * (r₁.val : ℤ) + v * (s₁.val : ℤ))) *
          ((jacobiSym ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ)) n : ℂ) *
            eUnit n (u * (r₂.val : ℤ) + v * (s₂.val : ℤ))) := by
        simp_rw [Fintype.sum_prod_type, hterm]
    _ = (∑ r₁ : ZMod m, ∑ s₁ : ZMod m,
          (jacobiSym ((r₁.val : ℤ) * (r₁.val : ℤ) + (s₁.val : ℤ) * (s₁.val : ℤ)) m : ℂ) *
            eUnit m (u * (r₁.val : ℤ) + v * (s₁.val : ℤ))) *
        (∑ r₂ : ZMod n, ∑ s₂ : ZMod n,
          (jacobiSym ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ)) n : ℂ) *
            eUnit n (u * (r₂.val : ℤ) + v * (s₂.val : ℤ))) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm]
    _ = ((m : ℂ) * (jacobiSym (u * u + v * v) m : ℂ)) *
        ((n : ℂ) * (jacobiSym (u * u + v * v) n : ℂ)) := by rw [hm, hn]
    _ = ((m * n : ℕ) : ℂ) * (jacobiSym (u * u + v * v) (m * n) : ℂ) := by
        rw [jacobiSym.mul_right, Nat.cast_mul, Int.cast_mul]; ring

lemma fourier_jacobi_good {d : ℕ} [NeZero d] (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) (u v : ℤ) :
    ∑ r : ZMod d, ∑ s : ZMod d,
        (jacobiSym ((r.val : ℤ) * (r.val : ℤ) + (s.val : ℤ) * (s.val : ℤ)) d : ℂ) *
        eUnit d (u * (r.val : ℤ) + v * (s.val : ℤ)) =
      (d : ℂ) * (jacobiSym (u * u + v * v) d : ℂ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · have he1 : ∀ k : ℤ, eUnit 1 k = 1 := fun k => by
      simpa [eUnit_zero] using eUnit_add_mul (N := 1) one_ne_zero 0 k
    simp [he1]
  · exact fourier_jacobi_prime (p := 5) (by decide) (by decide) u v
  · exact fourier_jacobi_prime (p := 13) (by decide) (by decide) u v
  · exact fourier_jacobi_mul (m := 5) (n := 13) (by decide)
      (fourier_jacobi_prime (p := 5) (by decide) (by decide))
      (fourier_jacobi_prime (p := 13) (by decide) (by decide)) u v

lemma fourier_cd {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) (u v : ℤ) :
    ∑ r : Fin (8 * d), ∑ s : Fin (8 * d),
        (cd d (r : ℤ) (s : ℤ) : ℂ) * eUnit (8 * d) (u * (r : ℤ) + v * (s : ℤ)) =
      ((8 * d : ℕ) : ℂ) * Complex.I * (cd d u v : ℂ) := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  have hd_ne0 : d ≠ 0 := hd_pos.ne'
  have hd4 : d % 4 = 1 := by fin_cases hd <;> decide
  have hcop : Nat.Coprime 8 d := by fin_cases hd <;> decide
  have : NeZero d := ⟨hd_ne0⟩
  have : NeZero (8 * d) := ⟨Nat.mul_ne_zero (by norm_num) hd_ne0⟩
  let eFin : Fin (8 * d) ≃ ZMod (8 * d) :=
    { toFun := fun x => (x.1 : ZMod (8 * d))
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.2)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  have hfin_zmod :
      ∑ r : Fin (8 * d), ∑ s : Fin (8 * d),
        (cd d (r : ℤ) (s : ℤ) : ℂ) * eUnit (8 * d) (u * (r : ℤ) + v * (s : ℤ)) =
      ∑ r : ZMod (8 * d), ∑ s : ZMod (8 * d),
        (cd d (r.val : ℤ) (s.val : ℤ) : ℂ) * eUnit (8 * d) (u * (r.val : ℤ) + v * (s.val : ℤ)) := by
    refine Fintype.sum_equiv eFin _ _ fun r => ?_
    refine Fintype.sum_equiv eFin _ _ fun s => ?_
    have hr : (eFin r).val = r.1 := ZMod.val_natCast_of_lt r.2
    have hs : (eFin s).val = s.1 := ZMod.val_natCast_of_lt s.2
    rw [hr, hs]
  rw [hfin_zmod]
  let e := Equiv.ofBijective _ (zmod_crt_bijective (m := 8) (n := d) hcop)
  have he_mod : ∀ (x : ZMod 8) (y : ZMod d),
      ((e (x, y)).val : ℤ) % ((8 * d : ℕ) : ℤ) =
      ((d : ℤ) * (x.val : ℤ) + (8 : ℤ) * (y.val : ℤ)) % ((8 * d : ℕ) : ℤ) := by
    intro x y
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (8 * d)).mp ?_
    push_cast; simp [e]
  have hterm : ∀ (r₁ s₁ : ZMod 8) (r₂ s₂ : ZMod d),
      (cd d ((e (r₁, r₂)).val : ℤ) ((e (s₁, s₂)).val : ℤ) : ℂ) *
        eUnit (8 * d) (u * ((e (r₁, r₂)).val : ℤ) + v * ((e (s₁, s₂)).val : ℤ)) =
      ((c2 (r₁.val : ℤ) (s₁.val : ℤ) : ℂ) * eUnit 8 (u * (r₁.val : ℤ) + v * (s₁.val : ℤ))) *
      ((jacobiSym ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ)) d : ℂ) *
        eUnit d (u * (r₂.val : ℤ) + v * (s₂.val : ℤ))) := by
    intro r₁ s₁ r₂ s₂
    have hcd : cd d ((e (r₁, r₂)).val : ℤ) ((e (s₁, s₂)).val : ℤ) =
        c2 (r₁.val : ℤ) (s₁.val : ℤ) *
        jacobiSym ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ)) d := by
      rw [cd_mod d ((e (r₁, r₂)).val : ℤ) ((e (s₁, s₂)).val : ℤ), he_mod r₁ r₂, he_mod s₁ s₂,
        ← cd_mod]
      unfold cd
      congr 1
      · rw [c2_mod8]
        have h1 : ((d : ℤ) * (r₁.val : ℤ) + 8 * (r₂.val : ℤ)) % 8 =
            ((d : ℤ) * (r₁.val : ℤ)) % 8 := by omega
        have h2 : ((d : ℤ) * (s₁.val : ℤ) + 8 * (s₂.val : ℤ)) % 8 =
            ((d : ℤ) * (s₁.val : ℤ)) % 8 := by omega
        rw [h1, h2, ← c2_mod8, c2_mul_mod4 hd4]
      · have hmod : (((d : ℤ) * (r₁.val : ℤ) + 8 * (r₂.val : ℤ)) *
            ((d : ℤ) * (r₁.val : ℤ) + 8 * (r₂.val : ℤ)) +
            ((d : ℤ) * (s₁.val : ℤ) + 8 * (s₂.val : ℤ)) *
            ((d : ℤ) * (s₁.val : ℤ) + 8 * (s₂.val : ℤ))) % (d : ℤ) =
            ((8 : ℤ) ^ 2 * ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ))) % (d : ℤ) := by
          apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          refine Int.emod_eq_zero_of_dvd ⟨(d : ℤ) * (r₁.val : ℤ) ^ 2 + 16 * (r₁.val : ℤ) * (r₂.val : ℤ) +
            (d : ℤ) * (s₁.val : ℤ) ^ 2 + 16 * (s₁.val : ℤ) * (s₂.val : ℤ), ?_⟩
          ring
        rw [jacobiSym.mod_left _ d, hmod, ← jacobiSym.mod_left _ d, jacobiSym.mul_left,
          jacobiSym.sq_one' (Int.gcd_natCast_natCast 8 d ▸ hcop), one_mul]
    have hexp : eUnit (8 * d) (u * ((e (r₁, r₂)).val : ℤ) + v * ((e (s₁, s₂)).val : ℤ)) =
        eUnit 8 (u * (r₁.val : ℤ) + v * (s₁.val : ℤ)) *
        eUnit d (u * (r₂.val : ℤ) + v * (s₂.val : ℤ)) := by
      rw [← eUnit_mul_split (by norm_num : (8 : ℕ) ≠ 0) hd_ne0]
      conv_lhs => rw [← eUnit_mod (Nat.mul_ne_zero (by norm_num) hd_ne0)]
      conv_rhs => rw [← eUnit_mod (Nat.mul_ne_zero (by norm_num) hd_ne0)]
      congr 1
      rw [Int.add_emod, Int.mul_emod u, Int.mul_emod v, he_mod r₁ r₂, he_mod s₁ s₂,
        ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]
      congr 1; ring
    rw [hcd, hexp, Int.cast_mul]; ring
  calc ∑ r : ZMod (8 * d), ∑ s : ZMod (8 * d),
        (cd d (r.val : ℤ) (s.val : ℤ) : ℂ) * eUnit (8 * d) (u * (r.val : ℤ) + v * (s.val : ℤ))
      = ∑ p : ZMod 8 × ZMod d, ∑ q : ZMod 8 × ZMod d,
          (cd d ((e p).val : ℤ) ((e q).val : ℤ) : ℂ) *
          eUnit (8 * d) (u * ((e p).val : ℤ) + v * ((e q).val : ℤ)) := by
        rw [← Fintype.sum_equiv e]
        intro p
        rw [← Fintype.sum_equiv e]
        intro q; rfl
    _ = ∑ r₁ : ZMod 8, ∑ r₂ : ZMod d, ∑ s₁ : ZMod 8, ∑ s₂ : ZMod d,
          ((c2 (r₁.val : ℤ) (s₁.val : ℤ) : ℂ) * eUnit 8 (u * (r₁.val : ℤ) + v * (s₁.val : ℤ))) *
          ((jacobiSym ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ)) d : ℂ) *
            eUnit d (u * (r₂.val : ℤ) + v * (s₂.val : ℤ))) := by
        simp_rw [Fintype.sum_prod_type, hterm]
    _ = (∑ r₁ : ZMod 8, ∑ s₁ : ZMod 8,
          (c2 (r₁.val : ℤ) (s₁.val : ℤ) : ℂ) * eUnit 8 (u * (r₁.val : ℤ) + v * (s₁.val : ℤ))) *
        (∑ r₂ : ZMod d, ∑ s₂ : ZMod d,
          (jacobiSym ((r₂.val : ℤ) * (r₂.val : ℤ) + (s₂.val : ℤ) * (s₂.val : ℤ)) d : ℂ) *
            eUnit d (u * (r₂.val : ℤ) + v * (s₂.val : ℤ))) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm]
    _ = (8 * Complex.I * (c2 u v : ℂ)) * ((d : ℂ) * (jacobiSym (u * u + v * v) d : ℂ)) := by
        rw [fourier_jacobi_good hd u v]
        congr 1
        exact fourier_c2_mod8 u v
    _ = ((8 * d : ℕ) : ℂ) * Complex.I * (cd d u v : ℂ) := by
        unfold cd; push_cast; ring

/-! #### Infinite series representations and modularity of `thetaD` -/

lemma hasSum_prod_fintype {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι × κ → ℝ} {a : ι → ℝ} (h : ∀ i, HasSum (fun k => f (i, k)) (a i)) :
    HasSum f (∑ i : ι, a i) := by
  have hind : ∀ i : ι, HasSum (fun x : ι × κ => if x.1 = i then f x else 0) (a i) := by
    intro i
    have hinj : Function.Injective (fun k : κ => (i, k)) := fun _ _ heq => (Prod.mk.inj heq).2
    have h1 := (Function.Injective.hasSum_iff hinj (f := fun x : ι × κ => if x.1 = i then f x else 0)
      (a := a i)
      (by
        intro ⟨j, k⟩ hne
        simp only [Set.mem_range, not_exists, Prod.mk.injEq] at hne
        split_ifs with hji
        · exfalso; exact hne k ⟨hji.symm, rfl⟩
        · rfl)).mp
    exact h1 ((h i).congr_fun fun k => by simp)
  have hsum := hasSum_sum (s := (Finset.univ : Finset ι)) (fun i _ => hind i)
  refine hsum.congr_fun fun x => ?_
  simp

lemma hasSum_thetaD_pair {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : ℤ × ℤ =>
      ((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2 *
        Real.exp (-Real.pi * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) * t / (8 * d : ℕ)))
      (thetaD d t) := by
  set M : ℕ := 8 * d
  have hM_pos : 0 < M := by positivity
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMt : 0 < (M : ℝ) * t := mul_pos hMr_pos ht
  have hterm : ∀ rs : Fin M × Fin M,
      HasSum (fun mn : ℤ × ℤ =>
        ((cd d (mn.1 * M + rs.1) (mn.2 * M + rs.2) * (mn.1 * M + rs.1) : ℤ) : ℝ) / 2 *
        Real.exp (-Real.pi *
          (((mn.1 * M + rs.1) * (mn.1 * M + rs.1) + (mn.2 * M + rs.2) * (mn.2 * M + rs.2) : ℤ) : ℝ) *
          t / (M : ℝ)))
      (((M : ℝ) / 2) * ((cd d (rs.1 : ℤ) (rs.2 : ℤ) : ℝ) *
        HurwitzZeta.oddKernel ((((rs.1 : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) * t) *
        HurwitzZeta.evenKernel ((((rs.2 : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) * t))) := by
    intro ⟨r, s⟩
    have hodd := HurwitzZeta.hasSum_int_oddKernel (((r : ℕ) : ℝ) / (M : ℝ)) hMt
    have heven := HurwitzZeta.hasSum_int_evenKernel (((s : ℕ) : ℝ) / (M : ℝ)) hMt
    have hmul := hodd.mul heven (summable_mul_of_summable_norm hodd.summable.norm heven.summable.norm)
    have hscaled := (hmul.mul_left (cd d (r : ℤ) (s : ℤ) : ℝ)).mul_left ((M : ℝ) / 2)
    rw [← mul_assoc (cd d (r : ℤ) (s : ℤ) : ℝ)] at hscaled
    refine hscaled.congr_fun fun ⟨m, n⟩ => ?_
    rw [cd_add_mul d m n (r : ℤ) (s : ℤ)]
    have hlin : (M : ℝ) * ((m : ℝ) + ((r : ℕ) : ℝ) / (M : ℝ)) =
        ((m * (M : ℤ) + (r : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp [hMr_pos.ne']
    have hlin2 : (M : ℝ) * ((n : ℝ) + ((s : ℕ) : ℝ) / (M : ℝ)) =
        ((n * (M : ℤ) + (s : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp [hMr_pos.ne']
    have hexp : -Real.pi * ((m : ℝ) + ((r : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ((M : ℝ) * t) +
        (-Real.pi * ((n : ℝ) + ((s : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ((M : ℝ) * t)) =
        -Real.pi * (((m * (M : ℤ) + (r : ℤ)) * (m * (M : ℤ) + (r : ℤ)) +
          (n * (M : ℤ) + (s : ℤ)) * (n * (M : ℤ) + (s : ℤ)) : ℤ) : ℝ) * t / (M : ℝ) := by
      push_cast
      field_simp [hMr_pos.ne']
      ring
    have hval : ((M : ℝ) / 2) * ((cd d (r : ℤ) (s : ℤ) : ℝ) *
        (((m : ℝ) + ((r : ℕ) : ℝ) / (M : ℝ)) *
          Real.exp (-Real.pi * ((m : ℝ) + ((r : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ((M : ℝ) * t)) *
          Real.exp (-Real.pi * ((n : ℝ) + ((s : ℕ) : ℝ) / (M : ℝ)) ^ 2 * ((M : ℝ) * t)))) =
        ((cd d (r : ℤ) (s : ℤ) * (m * (M : ℤ) + (r : ℤ)) : ℤ) : ℝ) / 2 *
        Real.exp (-Real.pi * (((m * (M : ℤ) + (r : ℤ)) * (m * (M : ℤ) + (r : ℤ)) +
          (n * (M : ℤ) + (s : ℤ)) * (n * (M : ℤ) + (s : ℤ)) : ℤ) : ℝ) * t / (M : ℝ)) := by
      rw [mul_assoc ((m : ℝ) + _), ← Real.exp_add, hexp]
      rw [Int.cast_mul, ← hlin]
      ring
    simpa [mul_assoc] using hval.symm
  let hbi : (Fin M × Fin M) × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun ⟨⟨r, s⟩, ⟨m, n⟩⟩ => (m * (M : ℤ) + (r : ℤ), n * (M : ℤ) + (s : ℤ))
      invFun := fun ⟨a, b⟩ =>
        ((⟨(a % (M : ℤ)).toNat, by
            have := Int.emod_lt_of_pos a (Int.natCast_pos.mpr hM_pos)
            have := Int.emod_nonneg a (Int.natCast_ne_zero.mpr hM_pos.ne')
            omega⟩,
          ⟨(b % (M : ℤ)).toNat, by
            have := Int.emod_lt_of_pos b (Int.natCast_pos.mpr hM_pos)
            have := Int.emod_nonneg b (Int.natCast_ne_zero.mpr hM_pos.ne')
            omega⟩),
         (a / (M : ℤ), b / (M : ℤ)))
      left_inv := fun ⟨⟨r, s⟩, ⟨m, n⟩⟩ => by
        have hr0 : (m * (M : ℤ) + (r : ℤ)) % (M : ℤ) = (r : ℤ) := by
          rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.2)]
        have hs0 : (n * (M : ℤ) + (s : ℤ)) % (M : ℤ) = (s : ℤ) := by
          rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast s.2)]
        have hdm : (m * (M : ℤ) + (r : ℤ)) / (M : ℤ) = m := by
          rw [Int.mul_add_ediv_right _ _ (Int.natCast_ne_zero.mpr hM_pos.ne'),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.2), add_zero]
        have hdn : (n * (M : ℤ) + (s : ℤ)) / (M : ℤ) = n := by
          rw [Int.mul_add_ediv_right _ _ (Int.natCast_ne_zero.mpr hM_pos.ne'),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast s.2), add_zero]
        ext <;> simp [hr0, hs0, hdm, hdn]
      right_inv := fun ⟨a, b⟩ => by
        have ha0 := Int.emod_nonneg a (Int.natCast_ne_zero.mpr hM_pos.ne')
        have hb0 := Int.emod_nonneg b (Int.natCast_ne_zero.mpr hM_pos.ne')
        ext
        · dsimp only; rw [Int.toNat_of_nonneg ha0]; linarith [Int.emod_add_mul_ediv a (M : ℤ)]
        · dsimp only; rw [Int.toNat_of_nonneg hb0]; linarith [Int.emod_add_mul_ediv b (M : ℤ)] }
  have hsum_prod : HasSum (fun x : (Fin M × Fin M) × (ℤ × ℤ) =>
      ((cd d (hbi x).1 (hbi x).2 * (hbi x).1 : ℤ) : ℝ) / 2 *
        Real.exp (-Real.pi * (((hbi x).1 * (hbi x).1 + (hbi x).2 * (hbi x).2 : ℤ) : ℝ) * t / (M : ℝ)))
      (thetaD d t) := by
    have htheta : thetaD d t =
        ∑ rs : Fin M × Fin M, ((M : ℝ) / 2) * ((cd d (rs.1 : ℤ) (rs.2 : ℤ) : ℝ) *
          HurwitzZeta.oddKernel ((((rs.1 : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) * t) *
          HurwitzZeta.evenKernel ((((rs.2 : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) * t)) := by
      unfold thetaD
      rw [Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    rw [htheta]
    exact hasSum_prod_fintype hterm
  exact (hbi.hasSum_iff).mp hsum_prod

lemma fiber_cd_sum_eq_heckeCoeff (d n : ℕ) :
    ∑ p ∈ ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
      (fun p : ℤ × ℤ => p.1 * p.1 + p.2 * p.2 = (n : ℤ)),
      ((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2 = (heckeCoeff d n : ℝ) := by
  set S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
      (fun p : ℤ × ℤ => p.1 * p.1 + p.2 * p.2 = (n : ℤ))
  have hmem_S : ∀ a b : ℤ, (a, b) ∈ S ↔ a * a + b * b = (n : ℤ) := by
    intro a b
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
    intro h
    have ha2 : a * a ≤ (n : ℤ) := by nlinarith
    have hb2 : b * b ≤ (n : ℤ) := by nlinarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have hswap : ∑ p ∈ S, (cd d p.1 p.2 * p.1 : ℤ) = ∑ p ∈ S, (cd d p.2 p.1 * p.2 : ℤ) := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ h; rw [hmem_S] at h ⊢; dsimp [Prod.swap]; linarith
    · intro x _ y _ h; exact Prod.swap_injective h
    · intro ⟨a, b⟩ h
      refine ⟨(b, a), Finset.mem_coe.mpr ((hmem_S b a).mpr ?_), rfl⟩
      rw [Finset.mem_coe, hmem_S] at h; linarith
    · intro ⟨a, b⟩ _; rfl
  have hdouble : 2 * ∑ p ∈ S, (cd d p.1 p.2 * p.1 : ℤ) =
      ∑ p ∈ S, (heckeVal d ⟨p.1, p.2⟩).re := by
    rw [two_mul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    exact (heckeVal_re_eq_cd d a b).symm
  have hquad : ∑ p ∈ S, (heckeVal d ⟨p.1, p.2⟩).re = 4 * heckeCoeff d n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hS0 : S = {(0, 0)} := by
        ext ⟨a, b⟩
        rw [hmem_S, Finset.mem_singleton, Prod.mk.injEq]
        simp only [Nat.cast_zero]
        constructor
        · intro h; exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨rfl, rfl⟩; norm_num
      rw [hS0, Finset.sum_singleton]
      simp [heckeVal, chi2, primUnit]
    · -- Partition `S` into 4 copies of `Q1 n` via units `{1, -1, I, -I}`
      let rot : Fin 4 → GaussianInt
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => ⟨0, 1⟩
        | ⟨2, _⟩ => -1
        | ⟨3, _⟩ => ⟨0, -1⟩
      have hrot_unit : ∀ k : Fin 4, IsUnit (rot k) := by
        intro k
        rw [← zsqrtd_norm_eq_one_iff]
        fin_cases k <;> decide
      have hQ1_mem : ∀ z : GaussianInt, z ∈ Q1 n ↔ 0 < z.re ∧ 0 ≤ z.im ∧ z.norm = (n : ℤ) := by
        intro z
        simp only [Q1, if_neg hn.ne', Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨a, b⟩, ⟨⟨ha1, _⟩, ⟨_, _⟩⟩, rfl⟩, hnorm⟩
          dsimp only at hnorm ⊢
          exact ⟨by omega, by omega, hnorm⟩
        · rintro ⟨hre, him, hnorm⟩
          have ha_sq : z.re.toNat * z.re.toNat ≤ n := by
            have h1 : z.re * z.re + z.im * z.im = (n : ℤ) := by rwa [← zsqrtd_norm_eq]
            have h2 : z.re * z.re ≤ (n : ℤ) := by nlinarith
            have h3 : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg (by omega)
            zify; rw [h3]; exact h2
          have hb_sq : z.im.toNat * z.im.toNat ≤ n := by
            have h1 : z.re * z.re + z.im * z.im = (n : ℤ) := by rwa [← zsqrtd_norm_eq]
            have h2 : z.im * z.im ≤ (n : ℤ) := by nlinarith
            have h3 : (z.im.toNat : ℤ) = z.im := Int.toNat_of_nonneg him
            zify; rw [h3]; exact h2
          refine ⟨⟨(z.re.toNat, z.im.toNat), ⟨⟨by omega, Nat.le_sqrt.mpr ha_sq⟩,
            ⟨Nat.zero_le _, Nat.le_sqrt.mpr hb_sq⟩⟩, ?_⟩, hnorm⟩
          ext
          · exact Int.toNat_of_nonneg (by omega)
          · exact Int.toNat_of_nonneg him
      have hbij : ∑ p ∈ S, (heckeVal d ⟨p.1, p.2⟩).re =
          ∑ x ∈ (Finset.univ : Finset (Fin 4)) ×ˢ Q1 n,
            (heckeVal d (rot x.1 * x.2)).re := by
        symm
        refine Finset.sum_nbij (fun x : Fin 4 × GaussianInt => ((rot x.1 * x.2).re, (rot x.1 * x.2).im))
          ?_ ?_ ?_ ?_
        · intro ⟨k, z⟩ hx
          rw [Finset.mem_product] at hx
          have hz := (hQ1_mem z).mp hx.2
          rw [hmem_S, ← zsqrtd_norm_eq, Zsqrtd.norm_mul,
            (zsqrtd_norm_eq_one_iff _).mpr (hrot_unit k), one_mul, hz.2.2]
        · intro ⟨k₁, z₁⟩ hx₁ ⟨k₂, z₂⟩ hx₂ heq
          rw [Finset.mem_coe, Finset.mem_product] at hx₁ hx₂
          have hz₁ := (hQ1_mem z₁).mp hx₁.2
          have hz₂ := (hQ1_mem z₂).mp hx₂.2
          have hmul : rot k₁ * z₁ = rot k₂ * z₂ := by
            ext
            · exact (Prod.mk.inj heq).1
            · exact (Prod.mk.inj heq).2
          have hk : k₁ = k₂ := by
            rcases k₁ with ⟨i₁, hi₁⟩; rcases k₂ with ⟨i₂, hi₂⟩
            interval_cases i₁ <;> interval_cases i₂
            all_goals try rfl
            all_goals
              have hre := congr_arg Zsqrtd.re hmul
              have him := congr_arg Zsqrtd.im hmul
              simp only [rot, one_mul, neg_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_neg,
                Zsqrtd.im_neg] at hre him
              omega
          subst hk
          obtain ⟨u, hu⟩ := hrot_unit k₁
          have hz : z₁ = z₂ := by
            have := congr_arg (fun w : GaussianInt => ((u⁻¹ : GaussianIntˣ) : GaussianInt) * w) hmul
            simpa [← hu, ← mul_assoc] using this
          exact Prod.ext rfl hz
        · intro ⟨a, b⟩ hmem
          rw [Finset.mem_coe, hmem_S] at hmem
          have hne0 : a ≠ 0 ∨ b ≠ 0 := by
            by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; omega
          by_cases h1 : 0 < a ∧ 0 ≤ b
          · refine ⟨(⟨0, by decide⟩, ⟨a, b⟩), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
              (hQ1_mem _).mpr ⟨h1.1, h1.2, by rw [zsqrtd_norm_eq]; exact hmem⟩⟩), by simp [rot]⟩
          · by_cases h2 : 0 < b ∧ a ≤ 0
            · refine ⟨(⟨1, by decide⟩, ⟨b, -a⟩), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
                (hQ1_mem _).mpr ⟨h2.1, by dsimp; omega, by rw [zsqrtd_norm_eq]; dsimp; linarith⟩⟩), ?_⟩
              simp [rot, Zsqrtd.re_mul, Zsqrtd.im_mul]
            · by_cases h3 : a < 0 ∧ b ≤ 0
              · refine ⟨(⟨2, by decide⟩, ⟨-a, -b⟩), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  (hQ1_mem _).mpr ⟨by dsimp; omega, by dsimp; omega, by rw [zsqrtd_norm_eq]; dsimp; linarith⟩⟩), ?_⟩
                simp [rot]
              · have h4 : 0 ≤ a ∧ b < 0 := by omega
                refine ⟨(⟨3, by decide⟩, ⟨-b, a⟩), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  (hQ1_mem _).mpr ⟨by dsimp; omega, h4.1, by rw [zsqrtd_norm_eq]; dsimp; linarith⟩⟩), ?_⟩
                simp [rot, Zsqrtd.re_mul, Zsqrtd.im_mul]
        · intro ⟨k, z⟩ _; rfl
      rw [hbij, Finset.sum_product]
      have hinner : ∀ k : Fin 4, ∑ z ∈ Q1 n, (heckeVal d (rot k * z)).re = heckeCoeff d n := by
        intro k
        simp_rw [heckeVal_unit_mul d (hrot_unit k)]
        change ∑ z ∈ Q1 n, (heckeVal d z).re = (∑ z ∈ Q1 n, heckeVal d z).re
        exact (map_sum (⟨⟨Zsqrtd.re, rfl⟩, fun _ _ => rfl⟩ : GaussianInt →+ ℤ)
          (fun z => heckeVal d z) (Q1 n)).symm
      simp_rw [hinner]
      simp [Finset.sum_const]
  have hint : ∑ p ∈ S, (cd d p.1 p.2 * p.1 : ℤ) = 2 * heckeCoeff d n := by omega
  calc ∑ p ∈ S, ((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2
      = (∑ p ∈ S, ((cd d p.1 p.2 * p.1 : ℤ) : ℝ)) / 2 := (Finset.sum_div _ _ _).symm
    _ = ((∑ p ∈ S, (cd d p.1 p.2 * p.1 : ℤ) : ℤ) : ℝ) / 2 := by push_cast; rfl
    _ = ((2 * heckeCoeff d n : ℤ) : ℝ) / 2 := by rw [hint]
    _ = (heckeCoeff d n : ℝ) := by push_cast; ring

lemma hasSum_thetaD_hecke {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (heckeCoeff d n : ℝ) * Real.exp (-Real.pi * (n : ℝ) * t / (8 * d : ℕ)))
      (thetaD d t) := by
  have hpair := hasSum_thetaD_pair hd ht
  have hfib := hpair.tsum_fiberwise (fun p : ℤ × ℤ => (p.1 * p.1 + p.2 * p.2).toNat)
  refine hfib.congr_fun fun n => ?_
  set S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
      (fun p : ℤ × ℤ => p.1 * p.1 + p.2 * p.2 = (n : ℤ))
  have hset : ((fun p : ℤ × ℤ => (p.1 * p.1 + p.2 * p.2).toNat) ⁻¹' {n}) = (S : Set (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    have hnn : 0 ≤ a * a + b * b := by nlinarith
    constructor
    · intro h
      have heq : a * a + b * b = (n : ℤ) := by
        have := congr_arg (Int.ofNat) h
        simpa [Int.toNat_of_nonneg hnn] using this
      exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, heq⟩
    · rintro ⟨_, heq⟩
      rw [heq]; exact Int.toNat_natCast n
  symm
  rw [tsum_congr_set_coe (fun p : ℤ × ℤ => ((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2 *
      Real.exp (-Real.pi * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) * t / (8 * d : ℕ))) hset,
    tsum_fintype]
  have hsum_coe : (∑ b : (S : Set (ℤ × ℤ)),
      ((cd d (b : ℤ × ℤ).1 (b : ℤ × ℤ).2 * (b : ℤ × ℤ).1 : ℤ) : ℝ) / 2 *
      Real.exp (-Real.pi * (((b : ℤ × ℤ).1 * (b : ℤ × ℤ).1 + (b : ℤ × ℤ).2 * (b : ℤ × ℤ).2 : ℤ) : ℝ) *
        t / (8 * d : ℕ))) =
      ∑ p ∈ S, ((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2 *
      Real.exp (-Real.pi * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) * t / (8 * d : ℕ)) := by
    rw [← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_coe) _ _ fun _ => rfl
  rw [hsum_coe]
  have hconst : ∀ p ∈ S,
      ((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2 *
        Real.exp (-Real.pi * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) * t / (8 * d : ℕ)) =
      (((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2) *
        Real.exp (-Real.pi * (n : ℝ) * t / (8 * d : ℕ)) := by
    intro p hp
    have heq : p.1 * p.1 + p.2 * p.2 = (n : ℤ) := (Finset.mem_filter.mp hp).2
    rw [heq]; push_cast; rfl
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, fiber_cd_sum_eq_heckeCoeff d n]

lemma hasSum_sinKernel_mul_cosKernel (a b x : ℝ) (hx : 0 < x) :
    HasSum (fun p : ℤ × ℤ =>
      (-Complex.I * (p.1 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (p.1 : ℂ) + (b : ℂ) * (p.2 : ℂ))) *
        (Real.exp (-Real.pi * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) * x) : ℂ))
      ((HurwitzZeta.sinKernel (a : UnitAddCircle) x : ℂ) *
        (HurwitzZeta.cosKernel (b : UnitAddCircle) x : ℂ)) := by
  have hsin := HurwitzZeta.hasSum_int_sinKernel a hx
  have hcos := HurwitzZeta.hasSum_int_cosKernel b hx
  have hsin_norm : Summable (fun u : ℤ =>
      ‖-Complex.I * (u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ)) *
        (Real.exp (-Real.pi * (u : ℝ) ^ 2 * x) : ℂ)‖) := by
    have h0 := (HurwitzZeta.hasSum_int_oddKernel 0 hx).summable.norm
    refine h0.congr fun u => ?_
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (u : ℂ) =
          (((2 * Real.pi * a * (u : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast, hexp_norm,
      mul_one, Complex.norm_real, Real.norm_eq_abs, add_zero]
  have hcos_norm : Summable (fun v : ℤ =>
      ‖Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (v : ℂ)) *
        (Real.exp (-Real.pi * (v : ℝ) ^ 2 * x) : ℂ)‖) := by
    have h0 := (HurwitzZeta.hasSum_int_evenKernel 0 hx).summable
    refine h0.congr fun v => ?_
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (v : ℂ))‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (v : ℂ) =
          (((2 * Real.pi * b * (v : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, hexp_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), add_zero]
  have hmul_sum := summable_mul_of_summable_norm hsin_norm hcos_norm
  have hmul : HasSum (fun p : ℤ × ℤ =>
      (-Complex.I * (p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (p.1 : ℂ)) *
        (Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * x) : ℂ)) *
      (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (p.2 : ℂ)) *
        (Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * x) : ℂ)))
      ((HurwitzZeta.sinKernel (a : UnitAddCircle) x : ℂ) *
        (HurwitzZeta.cosKernel (b : UnitAddCircle) x : ℂ)) := by
    rw [← hsin.tsum_eq, ← hcos.tsum_eq, tsum_mul_tsum_of_summable_norm hsin_norm hcos_norm]
    exact hmul_sum.hasSum
  refine hmul.congr_fun fun ⟨u, v⟩ => ?_
  have he1 : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (v : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (u : ℂ) + (b : ℂ) * (v : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : (Real.exp (-Real.pi * (u : ℝ) ^ 2 * x) : ℂ) *
      (Real.exp (-Real.pi * (v : ℝ) ^ 2 * x) : ℂ) =
      (Real.exp (-Real.pi * ((u * u + v * v : ℤ) : ℝ) * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; push_cast; ring
  symm
  set E1 : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ))
  set E2 : ℂ := Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (v : ℂ))
  set R1 : ℂ := (Real.exp (-Real.pi * (u : ℝ) ^ 2 * x) : ℂ)
  set R2 : ℂ := (Real.exp (-Real.pi * (v : ℝ) ^ 2 * x) : ℂ)
  calc -Complex.I * (u : ℂ) * E1 * R1 * (E2 * R2)
      = (-Complex.I * (u : ℂ)) * (E1 * E2) * (R1 * R2) := by ring
    _ = (-Complex.I * (u : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (u : ℂ) + (b : ℂ) * (v : ℂ))) *
        (Real.exp (-Real.pi * ((u * u + v * v : ℤ) : ℝ) * x) : ℂ) := by rw [he1, he2]

lemma thetaD_functional_equation {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) {t : ℝ}
    (ht : 0 < t) :
    thetaD d (1 / t) = t ^ 2 * thetaD d t := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  set M : ℕ := 8 * d
  have hM_pos : 0 < M := by positivity
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMc_ne0 : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMr_pos.ne'
  have htM_pos : 0 < t / (M : ℝ) := div_pos ht hMr_pos
  -- Step 1: Apply kernel functional equations to `thetaD d (1 / t)`
  have hstep1 : thetaD d (1 / t) =
      (t ^ 2 / (2 * (M : ℝ))) *
      ∑ r : Fin M, ∑ s : Fin M,
        (cd d (r : ℤ) (s : ℤ) : ℝ) *
        HurwitzZeta.sinKernel ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) *
        HurwitzZeta.cosKernel ((((s : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) := by
    unfold thetaD
    have hinv : ((8 * d : ℕ) : ℝ) * (1 / t) = (M : ℝ) / t := by simp only [M]; ring
    have hinv2 : 1 / ((M : ℝ) / t) = t / (M : ℝ) := one_div_div (M : ℝ) t
    have hpow : (((M : ℝ) / t) ^ (3 / 2 : ℝ)) * (((M : ℝ) / t) ^ (1 / 2 : ℝ)) =
        ((M : ℝ) / t) ^ 2 := by
      rw [← Real.rpow_add (div_pos hMr_pos ht)]
      norm_num
    have hfactor : (1 / ((M : ℝ) / t) ^ (3 / 2 : ℝ)) * (1 / ((M : ℝ) / t) ^ (1 / 2 : ℝ)) =
        t ^ 2 / (M : ℝ) ^ 2 := by
      rw [one_div_mul_one_div, hpow, div_pow, one_div_div]
    have hterm : ∀ r s : Fin M,
        (cd d (r : ℤ) (s : ℤ) : ℝ) *
          HurwitzZeta.oddKernel ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) * (1 / t)) *
          HurwitzZeta.evenKernel ((((s : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) * (1 / t)) =
        (t ^ 2 / (M : ℝ) ^ 2) * ((cd d (r : ℤ) (s : ℤ) : ℝ) *
          HurwitzZeta.sinKernel ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) *
          HurwitzZeta.cosKernel ((((s : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ))) := by
      intro r s
      rw [show (M : ℝ) * (1 / t) = (M : ℝ) / t by ring,
        HurwitzZeta.oddKernel_functional_equation, HurwitzZeta.evenKernel_functional_equation, hinv2]
      linear_combination (cd d (r : ℤ) (s : ℤ) : ℝ) *
        HurwitzZeta.sinKernel ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) *
        HurwitzZeta.cosKernel ((((s : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) * hfactor
    change ((M : ℝ) / 2) * ∑ r : Fin M, ∑ s : Fin M,
      (cd d (r : ℤ) (s : ℤ) : ℝ) *
        HurwitzZeta.oddKernel ((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) * (1 / t)) *
        HurwitzZeta.evenKernel ((((s : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) ((M : ℝ) * (1 / t)) = _
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp [hMr_pos.ne']
  -- Step 2: Expand `sinKernel * cosKernel` in `ℂ` and apply `fourier_cd`
  apply Complex.ofReal_injective
  have hRHS_sum : HasSum (fun p : ℤ × ℤ =>
      ((t ^ 2 : ℝ) : ℂ) * ((((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2 *
        Real.exp (-Real.pi * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) * t / (M : ℝ)) : ℝ) : ℂ))
      ((t ^ 2 * thetaD d t : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]
    exact (Complex.hasSum_ofReal.mpr (hasSum_thetaD_pair hd_pos ht)).mul_left ((t ^ 2 : ℝ) : ℂ)
  have hterm_rs : ∀ rs : Fin M × Fin M,
      HasSum (fun p : ℤ × ℤ =>
        ((cd d (rs.1 : ℤ) (rs.2 : ℤ) : ℂ) * (-Complex.I * (p.1 : ℂ)) *
          eUnit M (p.1 * (rs.1 : ℤ) + p.2 * (rs.2 : ℤ)) *
          (Real.exp (-Real.pi * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) * t / (M : ℝ)) : ℂ)))
        ((cd d (rs.1 : ℤ) (rs.2 : ℤ) : ℂ) *
          (HurwitzZeta.sinKernel ((((rs.1 : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) : ℂ) *
          (HurwitzZeta.cosKernel ((((rs.2 : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) : ℂ)) := by
    intro ⟨r, s⟩
    have hmul := (hasSum_sinKernel_mul_cosKernel
      (((r : ℕ) : ℝ) / (M : ℝ)) (((s : ℕ) : ℝ) / (M : ℝ)) (t / (M : ℝ)) htM_pos).mul_left
        (cd d (r : ℤ) (s : ℤ) : ℂ)
    rw [← mul_assoc] at hmul
    refine hmul.congr_fun fun ⟨u, v⟩ => ?_
    have he1 : Complex.exp (2 * Real.pi * Complex.I *
        (((((r : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * (u : ℂ) +
          ((((s : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * (v : ℂ))) =
        eUnit M (u * (r : ℤ) + v * (s : ℤ)) := by
      unfold eUnit; congr 1; push_cast; ring
    have he2 : -Real.pi * ((u * u + v * v : ℤ) : ℝ) * (t / (M : ℝ)) =
        -Real.pi * ((u * u + v * v : ℤ) : ℝ) * t / (M : ℝ) := by ring
    rw [he1, he2]; ring
  have hsum_rs := (hasSum_sum (s := (Finset.univ : Finset (Fin M × Fin M)))
    (fun rs _ => hterm_rs rs)).mul_left ((t ^ 2 / (2 * (M : ℝ)) : ℝ) : ℂ)
  have hsum_val : ((t ^ 2 / (2 * (M : ℝ)) : ℝ) : ℂ) *
      ∑ rs : Fin M × Fin M,
        (cd d (rs.1 : ℤ) (rs.2 : ℤ) : ℂ) *
        (HurwitzZeta.sinKernel ((((rs.1 : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) : ℂ) *
        (HurwitzZeta.cosKernel ((((rs.2 : ℕ) : ℝ) / (M : ℝ) : ℝ) : UnitAddCircle) (t / (M : ℝ)) : ℂ) =
      ((thetaD d (1 / t) : ℝ) : ℂ) := by
    rw [hstep1, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [Complex.ofReal_mul]
  rw [hsum_val] at hsum_rs
  have hLHS_sum : HasSum (fun p : ℤ × ℤ =>
      ((t ^ 2 : ℝ) : ℂ) * ((((cd d p.1 p.2 * p.1 : ℤ) : ℝ) / 2 *
        Real.exp (-Real.pi * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) * t / (M : ℝ)) : ℝ) : ℂ))
      ((thetaD d (1 / t) : ℝ) : ℂ) := by
    refine hsum_rs.congr_fun fun ⟨u, v⟩ => ?_
    have hpull : ∑ rs : Fin M × Fin M,
        (cd d (rs.1 : ℤ) (rs.2 : ℤ) : ℂ) * (-Complex.I * (u : ℂ)) *
          eUnit M (u * (rs.1 : ℤ) + v * (rs.2 : ℤ)) *
          (Real.exp (-Real.pi * ((u * u + v * v : ℤ) : ℝ) * t / (M : ℝ)) : ℂ) =
        (-Complex.I * (u : ℂ)) *
          (Real.exp (-Real.pi * ((u * u + v * v : ℤ) : ℝ) * t / (M : ℝ)) : ℂ) *
          (∑ r : Fin M, ∑ s : Fin M,
            (cd d (r : ℤ) (s : ℤ) : ℂ) * eUnit M (u * (r : ℤ) + v * (s : ℤ))) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hpull, fourier_cd hd u v]
    have hI : (-Complex.I) * Complex.I = 1 := by simp
    have hM_cancel : ((M : ℂ) / (M : ℂ)) = 1 := div_self hMc_ne0
    have hMc : ((8 * d : ℕ) : ℂ) = (M : ℂ) := rfl
    rw [hMc]
    symm
    set E : ℂ := (Real.exp (-Real.pi * ((u * u + v * v : ℤ) : ℝ) * t / (M : ℝ)) : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast,
      Complex.ofReal_ofNat, Int.cast_mul]
    calc (t : ℂ) ^ 2 / (2 * (M : ℂ)) *
          (-Complex.I * (u : ℂ) * E * ((M : ℂ) * Complex.I * (cd d u v : ℂ)))
        = ((M : ℂ) / (M : ℂ)) * ((-Complex.I) * Complex.I) *
          ((t : ℂ) ^ 2 * ((cd d u v : ℂ) * (u : ℂ) / 2 * E)) := by ring
      _ = (t : ℂ) ^ 2 * ((cd d u v : ℂ) * (u : ℂ) / 2 * E) := by rw [hM_cancel, hI, one_mul, one_mul]
  exact hLHS_sum.unique hRHS_sum

/-! ### Stage 4: Analytic continuation and functional equation via `WeakFEPair` -/

lemma thetaD_continuousOn {d : ℕ} (hd : 0 < d) : ContinuousOn (thetaD d) (Set.Ioi 0) := by
  unfold thetaD
  have hM : (0 : ℝ) < ((8 * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun r _ =>
    continuousOn_finsetSum _ fun s _ => ?_)
  refine (continuousOn_const.mul ?_).mul ?_
  · exact (HurwitzZeta.continuousOn_oddKernel _).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun x hx => mul_pos hM hx)
  · exact (HurwitzZeta.continuousOn_evenKernel _).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun x hx => mul_pos hM hx)

lemma evenKernel_isBigO_one (a : UnitAddCircle) :
    HurwitzZeta.evenKernel a =O[Filter.atTop] (fun _ : ℝ => (1 : ℝ)) := by
  obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub a
  have hexp1 : (fun x : ℝ => Real.exp (-p * x)) =O[Filter.atTop] (fun _ : ℝ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hsub : (fun x => HurwitzZeta.evenKernel a x - (if a = 0 then (1 : ℝ) else 0)) =O[Filter.atTop]
      (fun _ : ℝ => (1 : ℝ)) := hO.trans hexp1
  have hconst : (fun _ : ℝ => (if a = 0 then (1 : ℝ) else 0)) =O[Filter.atTop]
      (fun _ : ℝ => (1 : ℝ)) :=
    Asymptotics.isBigO_const_const (if a = 0 then (1 : ℝ) else 0) one_ne_zero Filter.atTop
  simpa using hsub.add hconst

lemma thetaD_isBigO_atTop {d : ℕ} (hd : 0 < d) (α : ℝ) :
    (fun x : ℝ => (thetaD d x : ℂ)) =O[Filter.atTop] (fun x : ℝ => x ^ α) := by
  have hM : (0 : ℝ) < ((8 * d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have htend : Filter.Tendsto (fun x : ℝ => ((8 * d : ℕ) : ℝ) * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hM Filter.tendsto_id
  have hreal : thetaD d =O[Filter.atTop] (fun x : ℝ => x ^ α) := by
    change (fun x : ℝ => (((8 * d : ℕ) : ℝ) / 2) *
      ∑ r : Fin (8 * d), ∑ s : Fin (8 * d),
        (cd d (r : ℤ) (s : ℤ) : ℝ) *
        HurwitzZeta.oddKernel ((((r : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x) *
        HurwitzZeta.evenKernel ((((s : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x)) =O[Filter.atTop]
      (fun x : ℝ => x ^ α)
    refine Asymptotics.IsBigO.const_mul_left ?_ _
    have hsum_bigO : ∀ {ι : Type} (s : Finset ι) (u : ι → ℝ → ℝ),
        (∀ i ∈ s, u i =O[Filter.atTop] (fun x : ℝ => x ^ α)) →
        (fun x : ℝ => ∑ i ∈ s, u i x) =O[Filter.atTop] (fun x : ℝ => x ^ α) := by
      intro ι s u hu
      classical
      induction s using Finset.induction_on with
      | empty => simpa using Asymptotics.isBigO_zero (fun x : ℝ => x ^ α) Filter.atTop
      | insert a s ha ih =>
        have h1 : (fun x : ℝ => ∑ i ∈ insert a s, u i x) =
            (fun x : ℝ => u a x + ∑ i ∈ s, u i x) := by
          ext x; exact Finset.sum_insert ha
        rw [h1]
        exact (hu a (Finset.mem_insert_self a s)).add
          (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))
    refine hsum_bigO (Finset.univ : Finset (Fin (8 * d))) (fun (r : Fin (8 * d)) (x : ℝ) => ∑ s : Fin (8 * d),
        (cd d (r : ℤ) (s : ℤ) : ℝ) *
        HurwitzZeta.oddKernel (((r.1 : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x) *
        HurwitzZeta.evenKernel (((s.1 : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x))
      fun r _ => ?_
    refine hsum_bigO (Finset.univ : Finset (Fin (8 * d))) (fun (s : Fin (8 * d)) (x : ℝ) =>
        (cd d (r : ℤ) (s : ℤ) : ℝ) *
        HurwitzZeta.oddKernel (((r.1 : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x) *
        HurwitzZeta.evenKernel (((s.1 : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x))
      fun s _ => ?_
    have hterm_eq : (fun x : ℝ =>
        (cd d (r : ℤ) (s : ℤ) : ℝ) *
        HurwitzZeta.oddKernel ((((r : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x) *
        HurwitzZeta.evenKernel ((((s : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x)) =
        (fun x : ℝ => (cd d (r : ℤ) (s : ℤ) : ℝ) *
        (HurwitzZeta.oddKernel ((((r : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x) *
         HurwitzZeta.evenKernel ((((s : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle) ((8 * d : ℕ) * x))) := by
      ext x; ring
    rw [hterm_eq]
    refine Asymptotics.IsBigO.const_mul_left ?_ _
    obtain ⟨p, hp, hodd⟩ := HurwitzZeta.isBigO_atTop_oddKernel
      ((((r : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle)
    have hodd' := hodd.comp_tendsto htend
    have heven' := (evenKernel_isBigO_one
      ((((s : ℕ) : ℝ) / (8 * d : ℕ) : ℝ) : UnitAddCircle)).comp_tendsto htend
    have hprod := hodd'.mul heven'
    simp only [Function.comp_def, mul_one] at hprod
    have hdecay : (fun x : ℝ => Real.exp (-p * (((8 * d : ℕ) : ℝ) * x))) =O[Filter.atTop]
        (fun x : ℝ => x ^ α) := by
      have h1 := (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hp hM) α).isBigO
      refine h1.congr' (Filter.Eventually.of_forall fun x => ?_) Filter.EventuallyEq.rfl
      congr 1; ring
    exact hprod.trans hdecay
  rw [← Asymptotics.isBigO_norm_left]
  simp only [Complex.norm_real]
  exact Asymptotics.isBigO_norm_left.mpr hreal

noncomputable def thetaFEPair (d : ℕ) (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) : WeakFEPair ℂ where
  f := Complex.ofReal ∘ thetaD d
  g := Complex.ofReal ∘ thetaD d
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    (thetaD_continuousOn (by fin_cases hd <;> decide))).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    (thetaD_continuousOn (by fin_cases hd <;> decide))).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    simp only [Function.comp_apply, one_mul, smul_eq_mul, ← Complex.ofReal_mul]
    rw [thetaD_functional_equation hd hx]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  hf_top r := by
    simpa only [Function.comp_apply, sub_zero] using thetaD_isBigO_atTop (by fin_cases hd <;> decide) r
  hg_top r := by
    simpa only [Function.comp_apply, sub_zero] using thetaD_isBigO_atTop (by fin_cases hd <;> decide) r

lemma isStrong_thetaFEPair (d : ℕ) (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) :
    IsStrongFEPair (thetaFEPair d hd) :=
  ⟨rfl, rfl⟩

lemma thetaFEPair_Lambda_feq (d : ℕ) (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) (s : ℂ) :
    (thetaFEPair d hd).Λ (2 - s) = (thetaFEPair d hd).Λ s := by
  have hfeq := (thetaFEPair d hd).functional_equation s
  have hS := isStrong_thetaFEPair d hd
  have hsymm : (thetaFEPair d hd).symm.Λ s = (thetaFEPair d hd).Λ s := by
    rw [hS.symm_Λ_eq, hS.Λ_eq]; rfl
  have hk : ((thetaFEPair d hd).k : ℂ) = 2 := by simp [thetaFEPair]
  have hε : (thetaFEPair d hd).ε = 1 := rfl
  rw [hk, hε, one_smul, hsymm] at hfeq
  exact hfeq

lemma sqrt_conductor_div_two_pi (d : ℕ) :
    Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) = ((8 * d : ℕ) : ℝ) / Real.pi := by
  have hsq : (((16 * d) ^ 2 : ℕ) : ℝ) = ((16 * d : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [hsq, Real.sqrt_sq (Nat.cast_nonneg _)]
  push_cast
  ring

lemma thetaFEPair_Lambda_eq_LSeries {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ))
    {s : ℂ} (hs : 3 / 2 < s.re) :
    (thetaFEPair d hd).Λ s =
      (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
        Complex.Gamma s * LSeries ((↑) ∘ heckeCoeff d) s := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  have hd_odd : Odd d := by fin_cases hd <;> decide
  set M : ℕ := 8 * d
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hs_pos : 0 < s.re := by linarith
  have hS := isStrong_thetaFEPair d hd
  rw [hS.Λ_eq]
  have hq : ∀ n : ℕ, ((heckeCoeff d n : ℤ) : ℂ) = 0 ∨ 0 < (n : ℝ) / (M : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · left; simp
    · right; exact div_pos (Nat.cast_pos.mpr hn) hM_pos
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => ((heckeCoeff d n : ℤ) : ℂ) *
        Real.exp (-Real.pi * ((n : ℝ) / (M : ℝ)) * t))
        ((thetaFEPair d hd).f t) := by
    intro t ht
    have h1 := Complex.hasSum_ofReal.mpr (hasSum_thetaD_hecke hd_pos ht)
    refine h1.congr_fun fun n => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    congr 3; ring
  have h_sum : Summable fun n : ℕ => ‖((heckeCoeff d n : ℤ) : ℂ)‖ / ((n : ℝ) / (M : ℝ)) ^ s.re := by
    set ε : ℝ := (s.re - 3 / 2) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, hC, hbound⟩ := heckeCoeff_bound_rpow hd_odd hε
    have hp_sum : Summable fun n : ℕ => (C * (M : ℝ) ^ s.re) * (1 / (n : ℝ) ^ (1 + ε)) :=
      (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp_sum
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    · have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdiv : ((n : ℝ) / (M : ℝ)) ^ s.re = (n : ℝ) ^ s.re / (M : ℝ) ^ s.re :=
        Real.div_rpow hnr.le hM_pos.le _
      rw [hdiv, div_div_eq_mul_div, Complex.norm_intCast]
      have hb := hbound n hn
      have hpow_eq : (n : ℝ) ^ s.re = (n : ℝ) ^ (1 / 2 + ε) * (n : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_add hnr]; congr 1; dsimp [ε]; ring
      rw [hpow_eq, div_mul_eq_div_div, mul_one_div]
      have hle : |(heckeCoeff d n : ℝ)| * (M : ℝ) ^ s.re / (n : ℝ) ^ (1 / 2 + ε) ≤
          C * (M : ℝ) ^ s.re := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hnr _)]
        calc |(heckeCoeff d n : ℝ)| * (M : ℝ) ^ s.re
            ≤ (C * (n : ℝ) ^ (1 / 2 + ε)) * (M : ℝ) ^ s.re := by
              gcongr
          _ = C * (M : ℝ) ^ s.re * (n : ℝ) ^ (1 / 2 + ε) := by ring
      gcongr
  have hmellin := hasSum_mellin_pi_mul hq hs_pos hF h_sum
  rw [sqrt_conductor_div_two_pi d]
  have hscale : (((M : ℝ) / Real.pi : ℝ) : ℂ) ^ s =
      (Real.pi : ℂ) ^ (-s) * (M : ℂ) ^ s := by
    have hpi_ne : (Real.pi : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      exact Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hmul : (((M : ℝ) / Real.pi : ℝ) : ℂ) ^ s * (Real.pi : ℂ) ^ s = (M : ℂ) ^ s := by
      rw [← Complex.mul_cpow_ofReal_nonneg (div_nonneg hM_pos.le Real.pi_pos.le) Real.pi_pos.le,
        ← Complex.ofReal_mul, div_mul_cancel₀ _ Real.pi_ne_zero, Complex.ofReal_natCast]
    have hpi_inv : (Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ s = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), neg_add_cancel,
        Complex.cpow_zero]
    apply mul_right_cancel₀ hpi_ne
    rw [hmul, mul_assoc, mul_comm ((M : ℂ) ^ s), ← mul_assoc, hpi_inv, one_mul]
  have hL_sum : HasSum (fun n : ℕ =>
      ((((M : ℝ) / Real.pi : ℝ) : ℂ) ^ s * Complex.Gamma s) *
        LSeries.term ((↑) ∘ heckeCoeff d) s n)
      (mellin (thetaFEPair d hd).f s) := by
    refine hmellin.congr_fun fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn.ne', Function.comp_apply, hscale]
      have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hden : (((n : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ s * (M : ℂ) ^ s = (n : ℂ) ^ s := by
        rw [← Complex.ofReal_natCast M,
          ← Complex.mul_cpow_ofReal_nonneg (div_nonneg hnr.le hM_pos.le) hM_pos.le,
          ← Complex.ofReal_mul, div_mul_cancel₀ _ hM_pos.ne', Complex.ofReal_natCast]
      have hM_ne : (M : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
        exact Or.inl (Nat.cast_ne_zero.mpr (by positivity))
      have hden' : (((n : ℝ) / (M : ℝ) : ℝ) : ℂ) ^ s = (n : ℂ) ^ s / (M : ℂ) ^ s :=
        eq_div_of_mul_eq hM_ne hden
      rw [hden']
      field_simp [hM_ne]
  have htsum := hL_sum.tsum_eq
  rw [tsum_mul_left] at htsum
  rw [← htsum, LSeries]

noncomputable def LFuncD (d : ℕ) (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) (s : ℂ) : ℂ :=
  (thetaFEPair d hd).Λ s * (Complex.Gamma s)⁻¹ *
    (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ)) ^ (-s)

lemma differentiable_LFuncD (d : ℕ) (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) :
    Differentiable ℂ (LFuncD d hd) := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  have hc_pos : 0 < Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) := by
    rw [sqrt_conductor_div_two_pi d]; positivity
  have hc_ne : ((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc_pos.ne'
  refine ((isStrong_thetaFEPair d hd).differentiable_Λ.mul Complex.differentiable_one_div_Gamma).mul ?_
  exact (differentiable_id.neg).const_cpow (Or.inl hc_ne)

lemma hasAnalyticL_LFuncD {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) :
    OMA.S_mo_476863.hasAnalyticL (OMA.S_mo_476863.curve 2 (d : ℤ)) (LFuncD d hd) := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  have hd4 : d % 4 = 1 := by fin_cases hd <;> decide
  have hdsf : Squarefree d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact squarefree_one
    · exact (by decide : Nat.Prime 5).squarefree
    · exact (by decide : Nat.Prime 13).squarefree
    · rw [show (65 : ℕ) = 5 * 13 from rfl, Nat.squarefree_mul (by decide)]
      exact ⟨(by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 13).squarefree⟩
  refine ⟨fun z => (differentiable_LFuncD d hd).analyticAt z, fun s hs => ?_⟩
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc_pos : 0 < Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) := by
    rw [sqrt_conductor_div_two_pi d]; positivity
  have hc_ne : ((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hcpow : (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
      (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ (-s)) = 1 := by
    rw [← Complex.cpow_add _ _ hc_ne, add_neg_cancel, Complex.cpow_zero]
  rw [WeierstrassCurve.LSeries, curve_LFunction_eq_heckeCoeff hd4 hdsf]
  unfold LFuncD
  rw [thetaFEPair_Lambda_eq_LSeries hd hs]
  calc (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
        LSeries ((↑) ∘ heckeCoeff d) s) * (Complex.Gamma s)⁻¹ *
        ((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ (-s)
      = ((((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
          (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ (-s))) *
        (Complex.Gamma s * (Complex.Gamma s)⁻¹) *
        LSeries ((↑) ∘ heckeCoeff d) s := by ring
    _ = LSeries ((↑) ∘ heckeCoeff d) s := by rw [hcpow, mul_inv_cancel₀ hG_ne, one_mul, one_mul]

lemma completed_LFuncD_eq_Lambda {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ))
    {s : ℂ} (hs : 0 < s.re) :
    OMA.S_mo_476863.completed ((16 * d) ^ 2) (LFuncD d hd) s = (thetaFEPair d hd).Λ s := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hc_pos : 0 < Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) := by
    rw [sqrt_conductor_div_two_pi d]; positivity
  have hc_ne : ((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hcpow : (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
      (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ (-s)) = 1 := by
    rw [← Complex.cpow_add _ _ hc_ne, add_neg_cancel, Complex.cpow_zero]
  unfold OMA.S_mo_476863.completed LFuncD
  calc ((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
        ((thetaFEPair d hd).Λ s * (Complex.Gamma s)⁻¹ *
          ((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ (-s))
      = ((((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ s) *
          (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ^ (-s))) *
        (Complex.Gamma s * (Complex.Gamma s)⁻¹) * (thetaFEPair d hd).Λ s := by ring
    _ = (thetaFEPair d hd).Λ s := by rw [hcpow, mul_inv_cancel₀ hG_ne, one_mul, one_mul]

lemma signLaw_LFuncD {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) :
    OMA.S_mo_476863.signLaw ((16 * d) ^ 2) (LFuncD d hd) 1 := by
  intro t ht0 ht2
  rw [one_mul, completed_LFuncD_eq_Lambda hd (by simpa using ht0),
    completed_LFuncD_eq_Lambda hd (by simp; linarith),
    thetaFEPair_Lambda_feq d hd (t : ℂ)]

/-! ### Stage 5: Non-vanishing at `s = 1` via fixed-point rational certificate -/

lemma thetaFEPair_Lambda_one_eq_two_mul_Ioi {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) :
    (thetaFEPair d hd).Λ 1 = 2 * ((∫ t : ℝ in Set.Ioi 1, thetaD d t : ℝ) : ℂ) := by
  have hS := isStrong_thetaFEPair d hd
  rw [hS.Λ_eq]
  have hconv : MellinConvergent (thetaFEPair d hd).f 1 := (hS.hasMellin 1).1
  have hint0 : MeasureTheory.IntegrableOn (Complex.ofReal ∘ thetaD d) (Set.Ioi (0 : ℝ)) := by
    refine hconv.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [thetaFEPair]
  have hint_Ioc : MeasureTheory.IntegrableOn (Complex.ofReal ∘ thetaD d) (Set.Ioc (0 : ℝ) 1) :=
    hint0.mono_set Set.Ioc_subset_Ioi_self
  have hint_Ioi1 : MeasureTheory.IntegrableOn (Complex.ofReal ∘ thetaD d) (Set.Ioi (1 : ℝ)) :=
    hint0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hmellin1 : mellin (thetaFEPair d hd).f 1 =
      ∫ t : ℝ in Set.Ioi (0 : ℝ), (thetaD d t : ℂ) := by
    unfold mellin
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [thetaFEPair]
  rw [hmellin1]
  have hsplit : (∫ t : ℝ in Set.Ioi (0 : ℝ), (thetaD d t : ℂ)) =
      (∫ t : ℝ in Set.Ioc (0 : ℝ) 1, (thetaD d t : ℂ)) +
      (∫ t : ℝ in Set.Ioi (1 : ℝ), (thetaD d t : ℂ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_Ioc hint_Ioi1
  rw [hsplit, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  -- Show `∫ t in Ioo 0 1, thetaD d t = ∫ t in Ioi 1, thetaD d t` via `mellin_comp_inv`
  let g : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator (Complex.ofReal ∘ thetaD d)
  have hg_inv := mellin_comp_inv g (-1)
  have hg_rhs : mellin g (-(-1 : ℂ)) = ∫ t : ℝ in Set.Ioi (1 : ℝ), (thetaD d t : ℂ) := by
    rw [neg_neg]
    unfold mellin
    have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) • g t = g t := fun t _ => by simp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h1]
    dsimp only [g]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_right zero_le_one]
    rfl
  have hg_lhs : mellin (fun t => g t⁻¹) (-1) = ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, (thetaD d t : ℂ) := by
    unfold mellin
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
        (t : ℂ) ^ ((-1 : ℂ) - 1) • g t⁻¹ =
        (Set.Ioo (0 : ℝ) 1).indicator (Complex.ofReal ∘ thetaD d) t := by
      intro t ht
      have ht0 : 0 < t := ht
      by_cases ht1 : t < 1
      · have hinv1 : t⁻¹ ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr ((one_lt_inv₀ ht0).mpr ht1)
        have hmem_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
        rw [Set.indicator_of_mem hmem_oo]
        dsimp only [g]
        rw [Set.indicator_of_mem hinv1, Function.comp_apply, Function.comp_apply, smul_eq_mul,
          ← one_div, thetaD_functional_equation hd ht0, Complex.ofReal_mul, Complex.ofReal_pow]
        have hpow : (t : ℂ) ^ ((-1 : ℂ) - 1) * (t : ℂ) ^ 2 = 1 := by
          rw [show ((-1 : ℂ) - 1) = (-2 : ℂ) by norm_num, ← Complex.cpow_natCast (t : ℂ) 2,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
          norm_num
        rw [← mul_assoc, hpow, one_mul]
      · have hinv1 : t⁻¹ ∉ Set.Ioi (1 : ℝ) := by
          rw [Set.mem_Ioi, not_lt]
          exact inv_le_one_of_one_le₀ (le_of_not_gt ht1)
        have hnot_oo : t ∉ Set.Ioo (0 : ℝ) 1 := fun h => ht1 h.2
        rw [Set.indicator_of_notMem hnot_oo]
        dsimp only [g]
        rw [Set.indicator_of_notMem hinv1, smul_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    rfl
  rw [← hg_lhs, hg_inv, hg_rhs, ← two_mul]
  congr 1
  exact integral_ofReal

lemma integral_exp_neg_mul_Ioi_one {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ in Set.Ioi (1 : ℝ), Real.exp (-c * t) = Real.exp (-c) / c := by
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u)) 1 hc
  simp only [mul_one, smul_eq_mul, integral_exp_neg_Ioi] at h1
  have hcongr : (fun x : ℝ => Real.exp (-(c * x))) = (fun x : ℝ => Real.exp (-c * x)) := by
    ext x; congr 1; ring
  rw [hcongr] at h1
  rw [h1, div_eq_inv_mul]

lemma hasSum_Lambda_one_series {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) :
    HasSum (fun n : ℕ =>
      if n = 0 then (0 : ℝ)
      else (heckeCoeff d n : ℝ) / (n : ℝ) * (Real.exp (-Real.pi / ((8 * d : ℕ) : ℝ))) ^ n)
      (((thetaFEPair d hd).Λ 1).re * (Real.pi / (2 * ((8 * d : ℕ) : ℝ)))) := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  set M : ℕ := 8 * d
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by positivity)
  set q : ℝ := Real.exp (-Real.pi / (M : ℝ))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hM_pos)
  have hq_pow : ∀ n : ℕ, q ^ n = Real.exp (-Real.pi * (n : ℝ) / (M : ℝ)) := by
    intro n
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  let F : ℕ → ℝ → ℝ := fun n t =>
    (heckeCoeff d n : ℝ) * Real.exp (-Real.pi * (n : ℝ) * t / (M : ℝ))
  have hF_int : ∀ n : ℕ, MeasureTheory.IntegrableOn (F n) (Set.Ioi (1 : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : F 0 = 0 := by ext t; simp [F]
      rw [h0]; exact MeasureTheory.integrableOn_zero
    · have hneg : -(Real.pi * (n : ℝ) / (M : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
      have h1 : MeasureTheory.IntegrableOn
          (fun t : ℝ => (heckeCoeff d n : ℝ) * Real.exp (-(Real.pi * (n : ℝ) / (M : ℝ)) * t))
          (Set.Ioi (1 : ℝ)) :=
        (integrableOn_exp_mul_Ioi hneg 1).const_mul (heckeCoeff d n : ℝ)
      refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only [F]; congr 2; ring
  have hF_norm_eq : ∀ n : ℕ, ∫ t : ℝ in Set.Ioi (1 : ℝ), ‖F n t‖ =
      if n = 0 then 0 else |(heckeCoeff d n : ℝ)| * (((M : ℝ) / (Real.pi * (n : ℝ))) * q ^ n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F]
    · rw [if_neg hn.ne']
      have hcn : 0 < Real.pi * (n : ℝ) / (M : ℝ) := by positivity
      have hcongr : ∀ t ∈ Set.Ioi (1 : ℝ),
          ‖F n t‖ = |(heckeCoeff d n : ℝ)| * Real.exp (-(Real.pi * (n : ℝ) / (M : ℝ)) * t) := by
        intro t _
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        congr 2; ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ioi_one hcn, hq_pow n]
      have harg : -(Real.pi * (n : ℝ) / (M : ℝ)) = -Real.pi * (n : ℝ) / (M : ℝ) := by ring
      rw [harg]
      field_simp [hM_pos.ne', Real.pi_ne_zero, (Nat.cast_pos.mpr hn).ne']
  have hnorm_sum : Summable fun n : ℕ => ∫ t : ℝ in Set.Ioi (1 : ℝ), ‖F n t‖ := by
    have hgeom : Summable fun n : ℕ => ((M : ℝ) / Real.pi) * q ^ n :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _
    refine Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hgeom
    rw [hF_norm_eq n]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; positivity
    · rw [if_neg hn.ne']
      have habs : |(heckeCoeff d n : ℝ)| ≤ (n : ℝ) := by
        exact_mod_cast abs_heckeCoeff_le_self d n
      have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc |(heckeCoeff d n : ℝ)| * ((M : ℝ) / (Real.pi * (n : ℝ)) * q ^ n)
          ≤ (n : ℝ) * ((M : ℝ) / (Real.pi * (n : ℝ)) * q ^ n) := by gcongr
        _ = (M : ℝ) / Real.pi * q ^ n := by field_simp [hnr.ne', Real.pi_ne_zero]
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hnorm_sum
  have htsum_eq : ∫ t : ℝ in Set.Ioi (1 : ℝ), ∑' n : ℕ, F n t =
      ∫ t : ℝ in Set.Ioi (1 : ℝ), thetaD d t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact (hasSum_thetaD_hecke hd_pos (lt_trans zero_lt_one ht)).tsum_eq
  rw [htsum_eq] at hsum_int
  have hΛre : ((thetaFEPair d hd).Λ 1).re = 2 * ∫ t : ℝ in Set.Ioi (1 : ℝ), thetaD d t := by
    rw [thetaFEPair_Lambda_one_eq_two_mul_Ioi hd]
    simp
  have hscaled := hsum_int.mul_left (Real.pi / (M : ℝ))
  have htarget : (Real.pi / (M : ℝ)) * (∫ t : ℝ in Set.Ioi (1 : ℝ), thetaD d t) =
      ((thetaFEPair d hd).Λ 1).re * (Real.pi / (2 * (M : ℝ))) := by
    rw [hΛre]; ring
  rw [htarget] at hscaled
  refine hscaled.congr_fun fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [F]
  · rw [if_neg hn.ne']
    have hcn : 0 < Real.pi * (n : ℝ) / (M : ℝ) := by positivity
    have hcongr : ∀ t ∈ Set.Ioi (1 : ℝ),
        F n t = (heckeCoeff d n : ℝ) * Real.exp (-(Real.pi * (n : ℝ) / (M : ℝ)) * t) := by
      intro t _; dsimp only [F]; congr 2; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ioi_one hcn, hq_pow n]
    have harg : -(Real.pi * (n : ℝ) / (M : ℝ)) = -Real.pi * (n : ℝ) / (M : ℝ) := by ring
    rw [harg]
    field_simp [hM_pos.ne', Real.pi_ne_zero, (Nat.cast_pos.mpr hn).ne']

lemma pos_tsum_of_partial_gt_tail_gen {a : ℕ → ℤ} (ha : ∀ n : ℕ, |a n| ≤ (n : ℤ))
    {K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpart : q ^ (K + 1) / (1 - q) <
      ∑ n ∈ Finset.range (K + 1),
        if n = 0 then (0 : ℝ) else (a n : ℝ) / (n : ℝ) * q ^ n) :
    0 < ∑' n : ℕ, if n = 0 then (0 : ℝ) else (a n : ℝ) / (n : ℝ) * q ^ n := by
  let f : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else (a n : ℝ) / (n : ℝ) * q ^ n
  have hnorm_le : ∀ n : ℕ, ‖f n‖ ≤ q ^ n := by
    intro n
    dsimp only [f]
    split_ifs with h0
    · rw [norm_zero]; positivity
    · have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have habs : |(a n : ℝ)| ≤ (n : ℝ) := by exact_mod_cast ha n
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hnr, abs_of_pos (pow_pos hq0 n)]
      calc |(a n : ℝ)| / (n : ℝ) * q ^ n
          ≤ (n : ℝ) / (n : ℝ) * q ^ n := by gcongr
        _ = q ^ n := by rw [div_self hnr.ne', one_mul]
  have hsum_norm : Summable (fun n : ℕ => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
      (summable_geometric_of_lt_one hq0.le hq1)
  have hsum : Summable f := hsum_norm.of_norm
  change 0 < ∑' n : ℕ, f n
  rw [← hsum.sum_add_tsum_nat_add (K + 1)]
  have htail_bound : |∑' m : ℕ, f (m + (K + 1))| ≤ q ^ (K + 1) / (1 - q) := by
    have hshift_norm : Summable (fun m : ℕ => ‖f (m + (K + 1))‖) :=
      hsum_norm.comp_injective (add_left_injective (K + 1))
    have hgeom_shift : Summable (fun m : ℕ => q ^ (K + 1) * q ^ m) :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left _
    calc |∑' m : ℕ, f (m + (K + 1))|
        = ‖∑' m : ℕ, f (m + (K + 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖f (m + (K + 1))‖ := norm_tsum_le_tsum_norm hshift_norm
      _ ≤ ∑' m : ℕ, q ^ (K + 1) * q ^ m := by
          refine Summable.tsum_le_tsum (fun m => ?_) hshift_norm hgeom_shift
          calc ‖f (m + (K + 1))‖ ≤ q ^ (m + (K + 1)) := hnorm_le _
            _ = q ^ (K + 1) * q ^ m := by rw [pow_add, mul_comm]
      _ = q ^ (K + 1) * ∑' m : ℕ, q ^ m := tsum_mul_left
      _ = q ^ (K + 1) * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0.le hq1]
      _ = q ^ (K + 1) / (1 - q) := (div_eq_mul_inv _ _).symm
  have htail_ge : -(q ^ (K + 1) / (1 - q)) ≤ ∑' m : ℕ, f (m + (K + 1)) :=
    (abs_le.mp htail_bound).1
  linarith

lemma pos_tsum_of_partial_gt_tail {d K : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpart : q ^ (K + 1) / (1 - q) <
      ∑ n ∈ Finset.range (K + 1),
        if n = 0 then (0 : ℝ) else (heckeCoeff d n : ℝ) / (n : ℝ) * q ^ n) :
    0 < ∑' n : ℕ, if n = 0 then (0 : ℝ) else (heckeCoeff d n : ℝ) / (n : ℝ) * q ^ n :=
  pos_tsum_of_partial_gt_tail_gen (abs_heckeCoeff_le_self d) hq0 hq1 hpart

/-! #### Fast fixed-point double-sum certificate -/

lemma partial_sum_eq_double_sum {d K S : ℕ} (hKS : K < (S + 1) * (S + 1)) (q : ℝ) :
    ∑ n ∈ Finset.range (K + 1),
      (if n = 0 then (0 : ℝ) else (heckeCoeff d n : ℝ) / (n : ℝ) * q ^ n) =
    ∑ a ∈ Finset.Ico 1 (1 + S), ∑ b ∈ Finset.Ico 0 (0 + (S + 1)),
      if a * a + b * b ≤ K then
        ((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) / ((a * a + b * b : ℕ) : ℝ) * q ^ (a * a + b * b)
      else 0 := by
  set P : Finset (ℕ × ℕ) :=
    ((Finset.Ico 1 (1 + S)) ×ˢ (Finset.Ico 0 (0 + (S + 1)))).filter (fun p => p.1 * p.1 + p.2 * p.2 ≤ K)
  have hRHS : ∑ a ∈ Finset.Ico 1 (1 + S), ∑ b ∈ Finset.Ico 0 (0 + (S + 1)),
      (if a * a + b * b ≤ K then
        ((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) / ((a * a + b * b : ℕ) : ℝ) * q ^ (a * a + b * b)
      else 0) =
      ∑ p ∈ P, ((heckeVal d ⟨(p.1 : ℤ), (p.2 : ℤ)⟩).re : ℝ) / ((p.1 * p.1 + p.2 * p.2 : ℕ) : ℝ) *
        q ^ (p.1 * p.1 + p.2 * p.2) := by
    rw [← Finset.sum_product', Finset.sum_filter]
  rw [hRHS]
  have hmaps : ∀ p ∈ P, p.1 * p.1 + p.2 * p.2 ∈ Finset.range (K + 1) := by
    intro p hp
    rw [Finset.mem_range]
    have := (Finset.mem_filter.mp hp).2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [if_pos rfl]
    symm
    apply Finset.sum_eq_zero
    intro ⟨a, b⟩ hab
    exfalso
    simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_Ico] at hab
    have : 1 ≤ a := hab.1.1.1.1
    nlinarith [hab.2]
  · rw [if_neg hn_pos.ne']
    have hconst : ∀ p ∈ P.filter (fun p => p.1 * p.1 + p.2 * p.2 = n),
        ((heckeVal d ⟨(p.1 : ℤ), (p.2 : ℤ)⟩).re : ℝ) / ((p.1 * p.1 + p.2 * p.2 : ℕ) : ℝ) *
          q ^ (p.1 * p.1 + p.2 * p.2) =
        ((heckeVal d ⟨(p.1 : ℤ), (p.2 : ℤ)⟩).re : ℝ) * (q ^ n / (n : ℝ)) := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]; ring
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    have hcoeff : ∑ p ∈ P.filter (fun p => p.1 * p.1 + p.2 * p.2 = n),
        ((heckeVal d ⟨(p.1 : ℤ), (p.2 : ℤ)⟩).re : ℝ) = (heckeCoeff d n : ℝ) := by
      have hhecke : heckeCoeff d n = ∑ z ∈ Q1 n, (heckeVal d z).re := by
        change (∑ z ∈ Q1 n, heckeVal d z).re = _
        exact map_sum (⟨⟨Zsqrtd.re, rfl⟩, fun _ _ => rfl⟩ : GaussianInt →+ ℤ)
          (fun z => heckeVal d z) (Q1 n)
      rw [hhecke, Int.cast_sum]
      refine Finset.sum_nbij (fun p : ℕ × ℕ => (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : GaussianInt)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_Ico] at hp
        simp only [Q1, if_neg hn_pos.ne', Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_Icc]
        refine ⟨⟨(a, b), ⟨⟨hp.1.1.1.1, Nat.le_sqrt.mpr (by nlinarith [hp.2])⟩,
          ⟨Nat.zero_le _, Nat.le_sqrt.mpr (by nlinarith [hp.2])⟩⟩, rfl⟩, ?_⟩
        rw [zsqrtd_norm_eq]; dsimp; exact_mod_cast hp.2
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        have h1 : (a₁ : ℤ) = (a₂ : ℤ) := congr_arg Zsqrtd.re heq
        have h2 : (b₁ : ℤ) = (b₂ : ℤ) := congr_arg Zsqrtd.im heq
        exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
      · intro z hz
        rw [Finset.mem_coe] at hz
        simp only [Q1, if_neg hn_pos.ne', Finset.mem_filter, Finset.mem_image, Finset.mem_product,
          Finset.mem_Icc] at hz
        rcases hz with ⟨⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨_, hb2⟩⟩, rfl⟩, hnorm⟩
        rw [zsqrtd_norm_eq] at hnorm
        dsimp only at hnorm
        have hsum_eq : a * a + b * b = n := by exact_mod_cast hnorm
        have haS : a < 1 + S := by
          by_contra hge; push Not at hge
          have : (S + 1) * (S + 1) ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hbS : b < 0 + (S + 1) := by
          by_contra hge; push Not at hge
          have : (S + 1) * (S + 1) ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
          omega
        refine ⟨(a, b), Finset.mem_coe.mpr ?_, rfl⟩
        simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨⟨⟨ha1, haS⟩, ⟨Nat.zero_le _, hbS⟩⟩, by omega⟩, hsum_eq⟩
      · intro _ _; rfl
    rw [hcoeff]; ring

lemma jacobi5Fast_eq (m : ℕ) : jacobi5Fast m = jacobiSym (m : ℤ) 5 := by
  rw [jacobiSym.mod_left (m : ℤ) 5]
  have hmod : (m : ℤ) % ((5 : ℕ) : ℤ) = ((m % 5 : ℕ) : ℤ) := by omega
  rw [hmod]
  unfold jacobi5Fast
  have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  set r := m % 5
  interval_cases r <;> norm_num

lemma jacobi13Fast_eq (m : ℕ) : jacobi13Fast m = jacobiSym (m : ℤ) 13 := by
  rw [jacobiSym.mod_left (m : ℤ) 13]
  have hmod : (m : ℤ) % ((13 : ℕ) : ℤ) = ((m % 13 : ℕ) : ℤ) := by omega
  rw [hmod]
  unfold jacobi13Fast
  have hlt : m % 13 < 13 := Nat.mod_lt m (by decide)
  set r := m % 13
  interval_cases r <;> norm_num

lemma jacobiFast_eq {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) (m : ℕ) :
    jacobiFast d m = jacobiSym (m : ℤ) d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simp [jacobiFast]
  · simp [jacobiFast, jacobi5Fast_eq]
  · simp [jacobiFast, jacobi13Fast_eq]
  · simp only [jacobiFast, show (65 : ℕ) ≠ 1 by decide, show (65 : ℕ) ≠ 5 by decide,
      show (65 : ℕ) ≠ 13 by decide, if_false]
    rw [jacobi5Fast_eq, jacobi13Fast_eq, ← jacobiSym.mul_right]

lemma heckeValReFast_eq {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) (a b : ℕ) :
    heckeValReFast d a b = (heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re := by
  rw [heckeVal_re_eq_cd]
  unfold heckeValReFast cd
  rw [jacobiFast_eq hd (a * a + b * b)]
  have h1 : (((a * a + b * b : ℕ) : ℤ)) = (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) := by push_cast; ring
  have h2 : (b : ℤ) * (b : ℤ) + (a : ℤ) * (a : ℤ) = (a : ℤ) * (a : ℤ) + (b : ℤ) * (b : ℤ) := add_comm _ _
  rw [h1, h2]; ring

lemma nat_div_le_real_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

lemma real_div_le_nat_ceil_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hmod
    omega
  exact_mod_cast hnat

lemma stepPowLo_le {B rLo : ℕ} (hB : 0 < B) {q : ℝ} (hq : (rLo : ℝ) / (B : ℝ) ≤ q)
    (k m cur : ℕ) (hcur : (cur : ℝ) / (B : ℝ) ≤ q ^ m) :
    ((stepPowLo B rLo cur k : ℕ) : ℝ) / (B : ℝ) ≤ q ^ (m + k) := by
  induction k generalizing m cur with
  | zero => simpa [stepPowLo] using hcur
  | succ k ih =>
    have hBr : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hq0 : 0 ≤ q := le_trans (by positivity) hq
    have hnext : (((cur * rLo) / B : ℕ) : ℝ) / (B : ℝ) ≤ q ^ (m + 1) := by
      calc (((cur * rLo) / B : ℕ) : ℝ) / (B : ℝ)
          ≤ (((cur * rLo : ℕ) : ℝ) / (B : ℝ)) / (B : ℝ) := by
            gcongr; exact nat_div_le_real_div (cur * rLo) B
        _ = ((cur : ℝ) / (B : ℝ)) * ((rLo : ℝ) / (B : ℝ)) := by push_cast; ring
        _ ≤ q ^ m * q := mul_le_mul hcur hq (by positivity) (pow_nonneg hq0 m)
        _ = q ^ (m + 1) := (pow_succ q m).symm
    have hstep := ih (m + 1) ((cur * rLo) / B) hnext
    simpa [stepPowLo, Nat.add_assoc, Nat.add_comm 1 k] using hstep

lemma le_stepPowHi {B rHi : ℕ} (hB : 0 < B) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ (rHi : ℝ) / (B : ℝ))
    (k m cur : ℕ) (hcur : q ^ m ≤ (cur : ℝ) / (B : ℝ)) :
    q ^ (m + k) ≤ ((stepPowHi B rHi cur k : ℕ) : ℝ) / (B : ℝ) := by
  induction k generalizing m cur with
  | zero => simpa [stepPowHi] using hcur
  | succ k ih =>
    have hBr : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hnext : q ^ (m + 1) ≤ (((cur * rHi + B - 1) / B : ℕ) : ℝ) / (B : ℝ) := by
      calc q ^ (m + 1) = q ^ m * q := pow_succ q m
        _ ≤ ((cur : ℝ) / (B : ℝ)) * ((rHi : ℝ) / (B : ℝ)) :=
            mul_le_mul hcur hq hq0 (by positivity)
        _ = (((cur * rHi : ℕ) : ℝ) / (B : ℝ)) / (B : ℝ) := by push_cast; ring
        _ ≤ (((cur * rHi + B - 1) / B : ℕ) : ℝ) / (B : ℝ) := by
            gcongr; exact real_div_le_nat_ceil_div (cur * rHi) hB
    have hstep := ih (m + 1) ((cur * rHi + B - 1) / B) hnext
    simpa [stepPowHi, Nat.add_assoc, Nat.add_comm 1 k] using hstep

lemma certInner_le {d K B rLo rHi a : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ))
    (hB : 0 < B) (ha : 0 < a) {q : ℝ} (hq0 : 0 ≤ q)
    (hqLo : (rLo : ℝ) / (B : ℝ) ≤ q) (hqHi : q ≤ (rHi : ℝ) / (B : ℝ))
    {paLo paHi : ℕ} (hpaLo : (paLo : ℝ) / (B : ℝ) ≤ q ^ (a * a))
    (hpaHi : q ^ (a * a) ≤ (paHi : ℝ) / (B : ℝ))
    (rem b pbLo pbHi : ℕ) (acc : ℤ)
    (hpbLo : (pbLo : ℝ) / (B : ℝ) ≤ q ^ (b * b))
    (hpbHi : q ^ (b * b) ≤ (pbHi : ℝ) / (B : ℝ)) :
    (((certInner d K B rLo rHi a paLo paHi rem b pbLo pbHi acc - acc : ℤ) : ℝ) / (B : ℝ)) ≤
      ∑ j ∈ Finset.Ico b (b + rem),
        if a * a + j * j ≤ K then
          ((heckeVal d ⟨(a : ℤ), (j : ℤ)⟩).re : ℝ) / ((a * a + j * j : ℕ) : ℝ) * q ^ (a * a + j * j)
        else 0 := by
  induction rem generalizing b pbLo pbHi acc with
  | zero => simp [certInner]
  | succ rem ih =>
    have hBr : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    set n := a * a + b * b
    have hn_pos : 0 < n := by positivity
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    set delta : ℤ :=
      if n ≤ K then
        let v := heckeValReFast d a b
        if 0 ≤ v then
          (((v.toNat * ((paLo * pbLo) / B)) / n : ℕ) : ℤ)
        else
          -(((((-v).toNat * ((paHi * pbHi + B - 1) / B) + (n - 1)) / n : ℕ) : ℤ))
      else 0
    have hacc' :
        (if n ≤ K then
          let v := heckeValReFast d a b
          if 0 ≤ v then acc + (((v.toNat * ((paLo * pbLo) / B)) / n : ℕ) : ℤ)
          else acc - (((((-v).toNat * ((paHi * pbHi + B - 1) / B) + (n - 1)) / n : ℕ) : ℤ))
        else acc) = acc + delta := by
      dsimp only [delta]
      split_ifs <;> ring
    have hdelta_le : (delta : ℝ) / (B : ℝ) ≤
        (if a * a + b * b ≤ K then
          ((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) / ((a * a + b * b : ℕ) : ℝ) * q ^ (a * a + b * b)
        else 0) := by
      dsimp only [delta]
      split_ifs with hle hv
      · have hv_eq : (heckeValReFast d a b : ℝ) = ((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) := by
          exact_mod_cast heckeValReFast_eq hd a b
        have hv_nat : ((heckeValReFast d a b).toNat : ℝ) = ((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) := by
          rw [← hv_eq]; exact_mod_cast Int.toNat_of_nonneg hv
        have hpLo : (((paLo * pbLo) / B : ℕ) : ℝ) / (B : ℝ) ≤ q ^ n := by
          calc (((paLo * pbLo) / B : ℕ) : ℝ) / (B : ℝ)
              ≤ (((paLo * pbLo : ℕ) : ℝ) / (B : ℝ)) / (B : ℝ) := by
                gcongr; exact nat_div_le_real_div (paLo * pbLo) B
            _ = ((paLo : ℝ) / (B : ℝ)) * ((pbLo : ℝ) / (B : ℝ)) := by push_cast; ring
            _ ≤ q ^ (a * a) * q ^ (b * b) := mul_le_mul hpaLo hpbLo (by positivity) (pow_nonneg hq0 _)
            _ = q ^ n := (pow_add q (a * a) (b * b)).symm
        have hv_nn : 0 ≤ ((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) := by
          rw [← hv_eq]; exact_mod_cast hv
        calc ((((heckeValReFast d a b).toNat * ((paLo * pbLo) / B) / n : ℕ) : ℤ) : ℝ) / (B : ℝ)
            = (((heckeValReFast d a b).toNat * ((paLo * pbLo) / B) / n : ℕ) : ℝ) / (B : ℝ) := by push_cast; rfl
          _ ≤ ((((heckeValReFast d a b).toNat * ((paLo * pbLo) / B) : ℕ) : ℝ) / (n : ℝ)) / (B : ℝ) := by
              gcongr; exact nat_div_le_real_div _ n
          _ = (((heckeValReFast d a b).toNat : ℝ) / (n : ℝ)) *
              ((((paLo * pbLo) / B : ℕ) : ℝ) / (B : ℝ)) := by push_cast; ring
          _ ≤ (((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) / (n : ℝ)) * q ^ n := by
              rw [hv_nat]; gcongr
      · have hv_lt : heckeValReFast d a b < 0 := by omega
        have hv_eq : (heckeValReFast d a b : ℝ) = ((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) := by
          exact_mod_cast heckeValReFast_eq hd a b
        have hv_nat : ((-heckeValReFast d a b).toNat : ℝ) = -((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) := by
          rw [← hv_eq]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -heckeValReFast d a b)
        have hpHi : q ^ n ≤ (((paHi * pbHi + B - 1) / B : ℕ) : ℝ) / (B : ℝ) := by
          calc q ^ n = q ^ (a * a) * q ^ (b * b) := pow_add q (a * a) (b * b)
            _ ≤ ((paHi : ℝ) / (B : ℝ)) * ((pbHi : ℝ) / (B : ℝ)) :=
                mul_le_mul hpaHi hpbHi (pow_nonneg hq0 _) (by positivity)
            _ = (((paHi * pbHi : ℕ) : ℝ) / (B : ℝ)) / (B : ℝ) := by push_cast; ring
            _ ≤ (((paHi * pbHi + B - 1) / B : ℕ) : ℝ) / (B : ℝ) := by
                gcongr; exact real_div_le_nat_ceil_div (paHi * pbHi) hB
        have hnat_sub : (-heckeValReFast d a b).toNat * ((paHi * pbHi + B - 1) / B) + n - 1 =
            (-heckeValReFast d a b).toNat * ((paHi * pbHi + B - 1) / B) + (n - 1) := by omega
        have hpos_le :
            (-((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ)) / (n : ℝ) * q ^ n ≤
            (((((-heckeValReFast d a b).toNat * ((paHi * pbHi + B - 1) / B) + (n - 1)) / n : ℕ) : ℝ)) / (B : ℝ) := by
          rw [← hv_nat]
          calc (((-heckeValReFast d a b).toNat : ℝ) / (n : ℝ)) * q ^ n
              ≤ (((-heckeValReFast d a b).toNat : ℝ) / (n : ℝ)) *
                ((((paHi * pbHi + B - 1) / B : ℕ) : ℝ) / (B : ℝ)) := by gcongr
            _ = ((((-heckeValReFast d a b).toNat * ((paHi * pbHi + B - 1) / B) : ℕ) : ℝ) / (n : ℝ)) / (B : ℝ) := by
                push_cast; ring
            _ ≤ (((((-heckeValReFast d a b).toNat * ((paHi * pbHi + B - 1) / B) + n - 1) / n : ℕ) : ℝ)) / (B : ℝ) := by
                gcongr; exact real_div_le_nat_ceil_div _ hn_pos
            _ = (((((-heckeValReFast d a b).toNat * ((paHi * pbHi + B - 1) / B) + (n - 1)) / n : ℕ) : ℝ)) / (B : ℝ) := by
                rw [hnat_sub]
        rw [Int.cast_neg, Int.cast_natCast]
        change -(((((-heckeValReFast d a b).toNat * ((paHi * pbHi + B - 1) / B) + (n - 1)) / n : ℕ) : ℝ)) / (B : ℝ) ≤
          ((heckeVal d ⟨(a : ℤ), (b : ℤ)⟩).re : ℝ) / (n : ℝ) * q ^ n
        rw [neg_div, neg_mul] at hpos_le
        rw [neg_div]
        linarith
      · simp
    have hpbLo' : ((stepPowLo B rLo pbLo (2 * b + 1) : ℕ) : ℝ) / (B : ℝ) ≤ q ^ ((b + 1) * (b + 1)) := by
      rw [show (b + 1) * (b + 1) = b * b + (2 * b + 1) by ring]
      exact stepPowLo_le hB hqLo (2 * b + 1) (b * b) pbLo hpbLo
    have hpbHi' : q ^ ((b + 1) * (b + 1)) ≤ ((stepPowHi B rHi pbHi (2 * b + 1) : ℕ) : ℝ) / (B : ℝ) := by
      rw [show (b + 1) * (b + 1) = b * b + (2 * b + 1) by ring]
      exact le_stepPowHi hB hq0 hqHi (2 * b + 1) (b * b) pbHi hpbHi
    have hih := ih (b + 1) (stepPowLo B rLo pbLo (2 * b + 1))
      (stepPowHi B rHi pbHi (2 * b + 1)) (acc + delta) hpbLo' hpbHi'
    rw [show b + (rem + 1) = (b + 1) + rem by omega]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : b < (b + 1) + rem)]
    change (((certInner d K B rLo rHi a paLo paHi rem (b + 1)
      (stepPowLo B rLo pbLo (2 * b + 1)) (stepPowHi B rHi pbHi (2 * b + 1))
      (if n ≤ K then
        let v := heckeValReFast d a b
        if 0 ≤ v then acc + (((v.toNat * ((paLo * pbLo) / B)) / n : ℕ) : ℤ)
        else acc - (((((-v).toNat * ((paHi * pbHi + B - 1) / B) + (n - 1)) / n : ℕ) : ℤ))
      else acc) - acc : ℤ) : ℝ) / (B : ℝ)) ≤ _
    rw [hacc']
    have hsplit : ((certInner d K B rLo rHi a paLo paHi rem (b + 1)
        (stepPowLo B rLo pbLo (2 * b + 1)) (stepPowHi B rHi pbHi (2 * b + 1)) (acc + delta) - acc : ℤ) : ℝ) / (B : ℝ) =
        (delta : ℝ) / (B : ℝ) +
        ((certInner d K B rLo rHi a paLo paHi rem (b + 1)
          (stepPowLo B rLo pbLo (2 * b + 1)) (stepPowHi B rHi pbHi (2 * b + 1)) (acc + delta) - (acc + delta) : ℤ) : ℝ) / (B : ℝ) := by
      push_cast; ring
    rw [hsplit]
    exact add_le_add hdelta_le hih

lemma certOuter_le {d K S B rLo rHi : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ))
    (hB : 0 < B) {q : ℝ} (hq0 : 0 ≤ q)
    (hqLo : (rLo : ℝ) / (B : ℝ) ≤ q) (hqHi : q ≤ (rHi : ℝ) / (B : ℝ))
    (rem a paLo paHi : ℕ) (acc : ℤ) (ha : 0 < a)
    (hpaLo : (paLo : ℝ) / (B : ℝ) ≤ q ^ (a * a))
    (hpaHi : q ^ (a * a) ≤ (paHi : ℝ) / (B : ℝ)) :
    (((certOuter d K S B rLo rHi rem a paLo paHi acc - acc : ℤ) : ℝ) / (B : ℝ)) ≤
      ∑ i ∈ Finset.Ico a (a + rem), ∑ j ∈ Finset.Ico 0 (0 + (S + 1)),
        if i * i + j * j ≤ K then
          ((heckeVal d ⟨(i : ℤ), (j : ℤ)⟩).re : ℝ) / ((i * i + j * j : ℕ) : ℝ) * q ^ (i * i + j * j)
        else 0 := by
  induction rem generalizing a paLo paHi acc with
  | zero => simp [certOuter]
  | succ rem ih =>
    have hBr : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hB1 : (B : ℝ) / (B : ℝ) = 1 := div_self hBr.ne'
    have hinner := certInner_le (K := K) hd hB ha hq0 hqLo hqHi hpaLo hpaHi (S + 1) 0 B B acc
      (by simp [hB1]) (by simp [hB1])
    have hpaLo' : ((stepPowLo B rLo paLo (2 * a + 1) : ℕ) : ℝ) / (B : ℝ) ≤ q ^ ((a + 1) * (a + 1)) := by
      rw [show (a + 1) * (a + 1) = a * a + (2 * a + 1) by ring]
      exact stepPowLo_le hB hqLo (2 * a + 1) (a * a) paLo hpaLo
    have hpaHi' : q ^ ((a + 1) * (a + 1)) ≤ ((stepPowHi B rHi paHi (2 * a + 1) : ℕ) : ℝ) / (B : ℝ) := by
      rw [show (a + 1) * (a + 1) = a * a + (2 * a + 1) by ring]
      exact le_stepPowHi hB hq0 hqHi (2 * a + 1) (a * a) paHi hpaHi
    set acc' := certInner d K B rLo rHi a paLo paHi (S + 1) 0 B B acc
    have hih := ih (a + 1) (stepPowLo B rLo paLo (2 * a + 1))
      (stepPowHi B rHi paHi (2 * a + 1)) acc' (by omega) hpaLo' hpaHi'
    rw [show a + (rem + 1) = (a + 1) + rem by omega]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a < (a + 1) + rem)]
    change (((certOuter d K S B rLo rHi rem (a + 1)
      (stepPowLo B rLo paLo (2 * a + 1)) (stepPowHi B rHi paHi (2 * a + 1)) acc' - acc : ℤ) : ℝ) / (B : ℝ)) ≤ _
    have hsplit : ((certOuter d K S B rLo rHi rem (a + 1)
        (stepPowLo B rLo paLo (2 * a + 1)) (stepPowHi B rHi paHi (2 * a + 1)) acc' - acc : ℤ) : ℝ) / (B : ℝ) =
        ((acc' - acc : ℤ) : ℝ) / (B : ℝ) +
        ((certOuter d K S B rLo rHi rem (a + 1)
          (stepPowLo B rLo paLo (2 * a + 1)) (stepPowHi B rHi paHi (2 * a + 1)) acc' - acc' : ℤ) : ℝ) / (B : ℝ) := by
      push_cast; ring
    rw [hsplit]
    exact add_le_add hinner hih

lemma Lambda_one_ne_zero_of_cert {d K S B rLo rHi : ℕ}
    (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ))
    (hB : 0 < B) (hKS : K < (S + 1) * (S + 1)) (hrHi_lt : rHi < B)
    (hqLo : (rLo : ℝ) / (B : ℝ) ≤ Real.exp (-Real.pi / ((8 * d : ℕ) : ℝ)))
    (hqHi : Real.exp (-Real.pi / ((8 * d : ℕ) : ℝ)) ≤ (rHi : ℝ) / (B : ℝ))
    (hcert : certCheck d K S B rLo rHi = true) :
    (thetaFEPair d hd).Λ 1 ≠ 0 := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  have hBr : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set q : ℝ := Real.exp (-Real.pi / ((8 * d : ℕ) : ℝ))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := lt_of_le_of_lt hqHi ((div_lt_one hBr).mpr (by exact_mod_cast hrHi_lt))
  have hcert_ineq : (((stepPowHi B rHi B (K + 1) : ℕ) : ℝ)) * (B : ℝ) <
      (certSumB d K S B rLo rHi : ℝ) * ((B : ℝ) - (rHi : ℝ)) := by
    unfold certCheck at hcert
    rw [decide_eq_true_eq] at hcert
    exact_mod_cast hcert
  have hsub_pos : (0 : ℝ) < (B : ℝ) - (rHi : ℝ) := by
    have : (rHi : ℝ) < (B : ℝ) := by exact_mod_cast hrHi_lt
    linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have htail_le : q ^ (K + 1) / (1 - q) ≤
      (((stepPowHi B rHi B (K + 1) : ℕ) : ℝ)) / ((B : ℝ) - (rHi : ℝ)) := by
    have hB1 : (B : ℝ) / (B : ℝ) = 1 := div_self hBr.ne'
    have hnum : q ^ (K + 1) ≤ ((stepPowHi B rHi B (K + 1) : ℕ) : ℝ) / (B : ℝ) := by
      simpa using le_stepPowHi hB hq0.le hqHi (K + 1) 0 B (by simp [hB1])
    have hden : ((B : ℝ) - (rHi : ℝ)) / (B : ℝ) ≤ 1 - q := by
      rw [sub_div, hB1]; linarith
    have hden_pos : 0 < ((B : ℝ) - (rHi : ℝ)) / (B : ℝ) := div_pos hsub_pos hBr
    calc q ^ (K + 1) / (1 - q)
        ≤ (((stepPowHi B rHi B (K + 1) : ℕ) : ℝ) / (B : ℝ)) / (((B : ℝ) - (rHi : ℝ)) / (B : ℝ)) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
      _ = ((stepPowHi B rHi B (K + 1) : ℕ) : ℝ) / ((B : ℝ) - (rHi : ℝ)) :=
          div_div_div_cancel_right₀ hBr.ne' _ _
  have hcert_lt : ((stepPowHi B rHi B (K + 1) : ℕ) : ℝ) / ((B : ℝ) - (rHi : ℝ)) <
      (certSumB d K S B rLo rHi : ℝ) / (B : ℝ) := by
    rw [div_lt_div_iff₀ hsub_pos hBr]
    exact hcert_ineq
  have hpart_ge : (certSumB d K S B rLo rHi : ℝ) / (B : ℝ) ≤
      ∑ n ∈ Finset.range (K + 1),
        if n = 0 then (0 : ℝ) else (heckeCoeff d n : ℝ) / (n : ℝ) * q ^ n := by
    rw [partial_sum_eq_double_sum hKS q]
    have h1 := certOuter_le (K := K) (S := S) hd hB hq0.le hqLo hqHi S 1 rLo rHi 0 one_pos
      (by simpa using hqLo) (by simpa using hqHi)
    simpa [certSumB] using h1
  have htsum_pos : 0 < ∑' n : ℕ, if n = 0 then (0 : ℝ) else (heckeCoeff d n : ℝ) / (n : ℝ) * q ^ n :=
    pos_tsum_of_partial_gt_tail hq0 hq1 (lt_of_le_of_lt htail_le (lt_of_lt_of_le hcert_lt hpart_ge))
  have hhas := hasSum_Lambda_one_series hd
  rw [hhas.tsum_eq] at htsum_pos
  intro h0
  rw [h0] at htsum_pos
  simp at htsum_pos

lemma exp_neg_pi_div_bounds {M B rLo rHi : ℕ} (hM : 4 ≤ M) (hB : 0 < B)
    (hLo : (rLo : ℝ) * (1 + (3.1416 / (M : ℝ)) + (3.1416 / (M : ℝ)) ^ 2 / 2 +
        (3.1416 / (M : ℝ)) ^ 3 / 6 + 5 * (3.1416 / (M : ℝ)) ^ 4 / 96) ≤ (B : ℝ))
    (hHi : (B : ℝ) ≤ (rHi : ℝ) * (1 + (3.1415 / (M : ℝ)) + (3.1415 / (M : ℝ)) ^ 2 / 2 +
        (3.1415 / (M : ℝ)) ^ 3 / 6)) :
    (rLo : ℝ) / (B : ℝ) ≤ Real.exp (-Real.pi / (M : ℝ)) ∧
      Real.exp (-Real.pi / (M : ℝ)) ≤ (rHi : ℝ) / (B : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hBr : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  set xLo : ℝ := 3.1415 / (M : ℝ)
  set xHi : ℝ := 3.1416 / (M : ℝ)
  have hxLo_pos : 0 ≤ xLo := by positivity
  have hxHi_pos : 0 ≤ xHi := by positivity
  have hxHi_le1 : xHi ≤ 1 := by
    dsimp only [xHi]; rw [div_le_one hMr]; linarith
  have hpiLo : xLo ≤ Real.pi / (M : ℝ) := by
    dsimp only [xLo]; gcongr; exact Real.pi_gt_d4.le
  have hpiHi : Real.pi / (M : ℝ) ≤ xHi := by
    dsimp only [xHi]; gcongr; exact Real.pi_lt_d4.le
  have hexp_ub : Real.exp (Real.pi / (M : ℝ)) ≤
      1 + xHi + xHi ^ 2 / 2 + xHi ^ 3 / 6 + 5 * xHi ^ 4 / 96 := by
    have h1 := Real.exp_bound' hxHi_pos hxHi_le1 (n := 4) (by decide)
    have hsum4 : ∑ m ∈ Finset.range 4, xHi ^ m / (m.factorial : ℝ) =
        1 + xHi + xHi ^ 2 / 2 + xHi ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum4] at h1
    have h5 : xHi ^ 4 * ((4 : ℕ) + 1) / ((4 : ℕ).factorial * (4 : ℕ)) = 5 * xHi ^ 4 / 96 := by
      norm_num [Nat.factorial]; ring
    rw [h5] at h1
    exact (Real.exp_le_exp.mpr hpiHi).trans h1
  have hexp_lb : 1 + xLo + xLo ^ 2 / 2 + xLo ^ 3 / 6 ≤ Real.exp (Real.pi / (M : ℝ)) := by
    have h1 := Real.sum_le_exp_of_nonneg hxLo_pos 4
    have hsum4 : ∑ m ∈ Finset.range 4, xLo ^ m / (m.factorial : ℝ) =
        1 + xLo + xLo ^ 2 / 2 + xLo ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum4] at h1
    exact h1.trans (Real.exp_le_exp.mpr hpiLo)
  have hneg : Real.exp (-Real.pi / (M : ℝ)) = (Real.exp (Real.pi / (M : ℝ)))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [hneg]
  constructor
  · rw [div_le_iff₀ hBr, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    calc (rLo : ℝ) * Real.exp (Real.pi / (M : ℝ))
        ≤ (rLo : ℝ) * (1 + xHi + xHi ^ 2 / 2 + xHi ^ 3 / 6 + 5 * xHi ^ 4 / 96) := by gcongr
      _ ≤ (B : ℝ) := hLo
  · rw [le_div_iff₀ hBr, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
    calc (B : ℝ)
        ≤ (rHi : ℝ) * (1 + xLo + xLo ^ 2 / 2 + xLo ^ 3 / 6) := hHi
      _ ≤ (rHi : ℝ) * Real.exp (Real.pi / (M : ℝ)) := by gcongr

lemma cert_d1 : certCheck 1 8 2 1000000000 675156290 675729765 = true := by decide +kernel
lemma cert_d5 : certCheck 5 55 7 1000000000 924464763 924468769 = true := by decide +kernel
lemma cert_d13 : certCheck 13 190 13 1000000000 970243992 970244967 = true := by decide +kernel
lemma cert_d65 : certCheck 65 1150 33 1000000000 993976674 993976867 = true := by decide +kernel

lemma thetaFEPair_Lambda_one_ne_zero {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) :
    (thetaFEPair d hd).Λ 1 ≠ 0 := by
  have hd_cases := hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd_cases
  rcases hd_cases with rfl | rfl | rfl | rfl
  · have hb := exp_neg_pi_div_bounds (M := 8) (B := 1000000000) (rLo := 675156290) (rHi := 675729765)
      (by decide) (by decide) (by norm_num) (by norm_num)
    exact Lambda_one_ne_zero_of_cert hd (by decide) (by decide) (by decide) hb.1 hb.2 cert_d1
  · have hb := exp_neg_pi_div_bounds (M := 40) (B := 1000000000) (rLo := 924464763) (rHi := 924468769)
      (by decide) (by decide) (by norm_num) (by norm_num)
    exact Lambda_one_ne_zero_of_cert hd (by decide) (by decide) (by decide) hb.1 hb.2 cert_d5
  · have hb := exp_neg_pi_div_bounds (M := 104) (B := 1000000000) (rLo := 970243992) (rHi := 970244967)
      (by decide) (by decide) (by norm_num) (by norm_num)
    exact Lambda_one_ne_zero_of_cert hd (by decide) (by decide) (by decide) hb.1 hb.2 cert_d13
  · have hb := exp_neg_pi_div_bounds (M := 520) (B := 1000000000) (rLo := 993976674) (rHi := 993976867)
      (by decide) (by decide) (by norm_num) (by norm_num)
    exact Lambda_one_ne_zero_of_cert hd (by decide) (by decide) (by decide) hb.1 hb.2 cert_d65

lemma rankZeroPlus_good {d : ℕ} (hd : d ∈ ({1, 5, 13, 65} : Finset ℕ)) :
    OMA.S_mo_476863.rankZeroPlus (OMA.S_mo_476863.curve 2 (d : ℤ)) := by
  have hd_pos : 0 < d := by fin_cases hd <;> decide
  refine ⟨(16 * d) ^ 2, LFuncD d hd, by positivity, hasAnalyticL_LFuncD hd, ?_, signLaw_LFuncD hd, ?_⟩
  · have hΛ1_ne : (thetaFEPair d hd).Λ 1 ≠ 0 := thetaFEPair_Lambda_one_ne_zero hd
    have hL1_ne : LFuncD d hd 1 ≠ 0 := by
      unfold LFuncD
      have hG1 : Complex.Gamma 1 ≠ 0 := by rw [Complex.Gamma_one]; exact one_ne_zero
      have hc_pos : 0 < Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) := by
        rw [sqrt_conductor_div_two_pi d]; positivity
      have hc_ne : ((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hcp_ne : (((Real.sqrt ((16 * d) ^ 2 : ℕ) / (2 * Real.pi) : ℝ) : ℂ)) ^ (-(1 : ℂ)) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hc_ne
      exact mul_ne_zero (mul_ne_zero hΛ1_ne (inv_ne_zero hG1)) hcp_ne
    have hana : AnalyticAt ℂ (LFuncD d hd) 1 := (differentiable_LFuncD d hd).analyticAt 1
    exact (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hana.meromorphicAt).mp
      ⟨LFuncD d hd 1, hL1_ne, hana.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  · intro eps heps
    have h1 := heps 1 zero_lt_one one_lt_two
    have h21 : (2 - (1 : ℂ)) = 1 := by norm_num
    rw [show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one, h21,
      completed_LFuncD_eq_Lambda hd (by norm_num)] at h1
    have hΛ1_ne : (thetaFEPair d hd).Λ 1 ≠ 0 := thetaFEPair_Lambda_one_ne_zero hd
    exact mul_right_cancel₀ hΛ1_ne (by simpa using h1.symm)

end MO476863

theorem OMA.solution : type_of% @OMA.S_mo_476863.main := by
  refine ⟨2, 5, 13, ?_, ?_, ?_, by decide, by decide, by decide,
    ⟨-2, 1, by norm_num⟩, ⟨-6, 1, by norm_num⟩, ⟨-5, 2, by norm_num⟩, ?_⟩
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
  · intro i
    fin_cases i
    · exact MO476863.rankZeroPlus_good (d := 1) (by decide)
    · exact MO476863.rankZeroPlus_good (d := 5) (by decide)
    · exact MO476863.rankZeroPlus_good (d := 13) (by decide)
    · exact MO476863.rankZeroPlus_good (d := 65) (by decide)
