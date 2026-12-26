import OMAReductions.R_mo_495980_R2

-- Credit: @longvvy

open OMA.S_mo_495980
noncomputable section
namespace WindCert

abbrev E := EisensteinPair

lemma om : omegaCM = ((-1 : ℂ) + (↑(Real.sqrt 3) : ℂ) * Complex.I) / 2 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / 3 =
      ↑(Real.pi - Real.pi / 3) * Complex.I := by push_cast; ring
  unfold omegaCM
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

lemma om_sq : omegaCM ^ 2 = -1 - omegaCM := by
  have h : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [om]
  linear_combination (Complex.I ^ 2 / 4) * h + (3 / 4 : ℂ) * Complex.I_sq

lemma vadd (a b : E) : valueE (addE a b) = valueE a + valueE b := by
  simp only [valueE, addE, Int.cast_add]
  ring

lemma vmul (a b : E) : valueE (mulE a b) = valueE a * valueE b := by
  simp only [valueE, mulE, Int.cast_add, Int.cast_sub, Int.cast_mul]
  linear_combination - (a.2 : ℂ) * b.2 * om_sq

lemma vz : valueE zeroE = 0 := by simp [zeroE, valueE]

def mass (a : E) : ℤ := |a.1| + |a.2|

lemma vbound (a : E) : ‖valueE a‖ ≤ (mass a : ℝ) := by
  have h : ‖omegaCM‖ = 1 := by
    rw [omegaCM, Complex.norm_exp]
    norm_num [Complex.div_re, Complex.mul_re, Complex.mul_im]
  refine (norm_add_le _ _).trans ?_
  simp [h, mass]

def rpart (a b : E) : ℤ := (2*a.1-a.2)*90 + (2*b.1-b.2)*113
def ipart (a b : E) : ℤ := 182*a.2 - 169*b.2
def safe (a b : E) : Bool :=
  let r := rpart a b
  let s := ipart a b
  decide (mass a + mass b ≤ 10 ∧
    ((200 < 10*r+17*s ∧ 200 < 10*r+18*s) ∨
     (10*r+17*s < -200 ∧ 10*r+18*s < -200)))

lemma avoid (a b : E) (hs : safe a b = true) (u v : ℂ)
    (hu : ‖u - (90 - 182 * Complex.I) / 1000‖ < 1 / 1000)
    (hv : ‖v - (113 + 169 * Complex.I) / 1000‖ < 1 / 1000) :
    valueE a * u + valueE b * v ≠ 0 := by
  intro hz
  let x : ℂ := 90 - 182 * Complex.I
  let y : ℂ := 113 + 169 * Complex.I
  have he : valueE a * x + valueE b * y =
      valueE a * (u - x / 1000) * (-1000) + valueE b * (v - y / 1000) * (-1000) := by
    linear_combination 1000 * hz
  simp only [safe, decide_eq_true_eq] at hs
  have hm : (mass a : ℝ) + mass b ≤ 10 := by exact_mod_cast hs.1
  have hb : ‖valueE a * x + valueE b * y‖ ≤ 10 := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg]
    norm_num
    calc
      _ ≤ ‖valueE a‖ * (1 / 1000) * 1000 + ‖valueE b‖ * (1 / 1000) * 1000 := by
        gcongr
      _ ≤ 10 := by linarith [vbound a, vbound b]
  have hr : 2 * (valueE a * x + valueE b * y).re =
      (rpart a b : ℝ) + Real.sqrt 3 * ipart a b := by
    simp [x, y, valueE, om, rpart, ipart,
      Complex.mul_re, Complex.mul_im]
    ring
  have h₁ : 17 ≤ 10 * Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h₂ : 10 * Real.sqrt 3 ≤ 18 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have h₃ := abs_le.mp ((Complex.abs_re_le_norm _).trans hb)
  have h₄ : ((200:ℝ) < 10*rpart a b+17*ipart a b ∧ (200:ℝ) < 10*rpart a b+18*ipart a b) ∨
      (10*(rpart a b:ℝ)+17*ipart a b < -200 ∧ 10*(rpart a b:ℝ)+18*ipart a b < -200) := by
    exact_mod_cast hs.2
  rcases le_total (0:ℝ) (ipart a b) with hp | hp
  · have ha := mul_le_mul_of_nonneg_right h₁ hp
    have hc := mul_le_mul_of_nonneg_right h₂ hp
    rcases h₄ with h | h <;> linarith
  · have ha := mul_le_mul_of_nonpos_right h₁ hp
    have hc := mul_le_mul_of_nonpos_right h₂ hp
    rcases h₄ with h | h <;> linarith

-- Each digit is signed. The error below the i-th digit and the digit
-- itself are both bounded, independently of the higher digits.
def base : ℤ := 16777216
def Fits (i : ℕ) (w p v : ℤ) : Prop :=
  |v| ≤ w ∧ ∃ h : ℤ, |p - base^i * (v + base*h)| * base ≤ w * base^i

variable {i : ℕ} {w w' p q v u : ℤ}

lemma bp : 0 < base := by decide

lemma Fits.plus (a : Fits i w p v) (b : Fits i w' q u) :
    Fits i (w+w') (p+q) (v+u) := by
  obtain ⟨ha,x,hx⟩ := a
  obtain ⟨hb,y,hy⟩ := b
  refine ⟨(abs_add_le _ _).trans (add_le_add ha hb), x+y, ?_⟩
  rw [show p+q-base^i*(v+u+base*(x+y)) =
    (p-base^i*(v+base*x))+(q-base^i*(u+base*y)) by ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) bp.le).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add hx hy

lemma Fits.scale (a : Fits i w p v) (k : ℤ) :
    Fits i (|k| * w) (k*p) (k*v) := by
  obtain ⟨ha,x,hx⟩ := a
  refine ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _), k*x, ?_⟩
  rw [show k*p-base^i*(k*v+base*(k*x)) = k*(p-base^i*(v+base*x)) by ring,
    abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

lemma Fits.grow (a : Fits i w p v) (b : w ≤ w') : Fits i w' p v := by
  obtain ⟨ha,x,hx⟩ := a
  exact ⟨ha.trans b,x,hx.trans (mul_le_mul_of_nonneg_right b (pow_nonneg bp.le _))⟩

lemma Fits.unique (a : Fits i w 0 v) (hw : w < 8388608) : v = 0 := by
  obtain ⟨ha,x,hx⟩ := a
  have h := pow_pos bp i
  rw [zero_sub, abs_neg, abs_mul, abs_of_pos h, mul_assoc, mul_comm w] at hx
  have hy := le_of_mul_le_mul_left hx h
  unfold base at hy
  have hv := abs_le.mp ha
  have hg := abs_le.mp (show |v + 16777216*x| ≤ 0 by omega)
  omega

lemma digit (i j : ℕ) : Fits i 1 (base^j) (if j=i then 1 else 0) := by
  rcases lt_trichotomy j i with h | h | h
  · rw [if_neg h.ne]
    refine ⟨by decide,0,?_⟩
    simp only [mul_zero, add_zero, sub_zero, one_mul, abs_of_pos (pow_pos bp j), ← pow_succ]
    exact pow_le_pow_right₀ (by unfold base; decide) h
  · subst j
    refine ⟨by simp,0,?_⟩
    simp [pow_nonneg bp.le]
  · rw [if_neg h.ne']
    refine ⟨by decide,base^(j-(i+1)),?_⟩
    rw [zero_add, ← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le h]
    simp [pow_nonneg bp.le]

abbrev Pack := E × ℤ
def emp : Pack := (zeroE,0)
def joinP (a b : Pack) : Pack := (addE a.1 b.1, a.2+b.2)
def timesP (a : E) (b : Pack) : Pack := (mulE a b.1,(|a.1|+2*|a.2|)*b.2)
def minusP (a b : Pack) := joinP a (timesP (-1,0) b)
def Matches (n : ℕ) (t : Pack) (a : E) : Prop :=
  Fits n t.2 t.1.1 a.1 ∧ Fits n t.2 t.1.2 a.2

variable {n : ℕ} {t s : Pack} {a b : E}
lemma mzero : Matches n emp zeroE := by
  constructor <;> exact ⟨by decide,0,by simp [emp,zeroE]⟩

lemma Matches.plus (h : Matches n t a) (g : Matches n s b) :
    Matches n (joinP t s) (addE a b) := ⟨h.1.plus g.1, h.2.plus g.2⟩

lemma Matches.scale (h : Matches n t a) (k : E) :
    Matches n (timesP k t) (mulE k a) := by
  have hw := (abs_nonneg _).trans h.1.1
  constructor
  · have e := (h.1.scale k.1).plus (h.2.scale (-k.2))
    rw [abs_neg, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← add_mul] at e
    exact e.grow (mul_le_mul_of_nonneg_right (show |k.1|+|k.2| ≤ |k.1|+2*|k.2| by have := abs_nonneg k.2; omega) hw)
  · have e := ((h.2.scale k.1).plus (h.1.scale k.2)).plus (h.2.scale (-k.2))
    rw [abs_neg, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
        show |k.1| * t.2 + |k.2| * t.2 + |k.2| * t.2 = (|k.1|+2*|k.2|)*t.2 by ring] at e
    exact e

lemma Matches.minus (h : Matches n t a) (g : Matches n s b) :
    Matches n (minusP t s) (subE a b) := by
  have e := h.plus (g.scale (-1,0))
  simpa [minusP, subE, negE, timesP, mulE] using e

abbrev Ix := Fin 288
def unitTab (i : Ix) := Array.ofFn fun j : Ix => if j = i then ((1,0) : E) else zeroE
def symP (c d : ℤ) : Pack :=
  let j := 8*localIndex 27 3 inverse27 c d + localIndex 7 7 inverse7 c d
  if j < 288 then timesP (chiE (if d%7=0 then c else d)) ((base^j,0),1) else emp

lemma msym (i : Ix) (c d : ℤ) : Matches i.val (symP c d) (symbol (unitTab i) c d) := by
  unfold symP symbol
  let j := 8*localIndex 27 3 inverse27 c d + localIndex 7 7 inverse7 c d
  let k := chiE (if d%7=0 then c else d)
  change Matches i.val (if j < 288 then timesP k ((base^j,0),1) else emp)
    (mulE k ((unitTab i)[j]?.getD zeroE))
  split
  next hj =>
    apply Matches.scale
    rw [Array.getElem?_eq_getElem (by simpa [unitTab] using hj)]
    simp only [unitTab, Array.getElem_ofFn, Option.getD_some, Fin.ext_iff]
    have e := digit i.val j
    split
    · rename_i h
      rw [if_pos h] at e
      exact ⟨e, mzero.2.grow (by show (0:ℤ) ≤ 1; decide)⟩
    · rename_i h
      rw [if_neg h] at e
      exact ⟨e, mzero.2.grow (by show (0:ℤ) ≤ 1; decide)⟩
  next hj =>
    rw [Array.getElem?_eq_none (by simpa [unitTab] using Nat.le_of_not_gt hj)]
    simpa [mulE, zeroE] using (mzero (n := i.val))

def windP : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Pack
  | 0, _, _, _, _, _ => emp
  | f+1, a, d, p, r, s =>
    if d=0 then emp else
      let z := (a/d)*r+p
      joinP (symP z (s*r)) (windP f d (a%d) r z (-s))

lemma mwind (i : Ix) (f : ℕ) (a d p r s : ℤ) :
    Matches i.val (windP f a d p r s) (windAux (unitTab i) f a d p r s) := by
  induction f generalizing a d p r s with
  | zero => exact mzero
  | succ f ih =>
    rw [windP, windAux]
    split
    · exact mzero
    · exact (msym i _ _).plus (ih _ _ _ _ _)

def wp (r : ℚ) := windP (2*r.den.log2+3) r.num r.den 1 0 (-1)
def ep (a d : ℤ) := if d=0 then emp else wp ((a:ℚ)/(d:ℚ))
lemma mep (i : Ix) (a d : ℤ) :
    Matches i.val (ep a d) (endpoint (unitTab i) a d) := by
  unfold ep endpoint
  split
  · exact mzero
  · exact mwind i _ _ _ _ _ _

abbrev Mat := ℤ × ℤ × ℤ × ℤ
def hp (p : ℕ) (g : Mat) : Pack :=
  let (a,b,c,d) := g
  let l := ((List.range p).map fun j =>
    minusP (ep (a+j*c) (p*c)) (ep (b+j*d) (p*d))).foldr joinP emp
  if p=2 then joinP l (timesP (chiE p) (minusP (ep (p*a) c) (ep (p*b) d)))
  else l

lemma mhp (i : Ix) (p : ℕ) (g : Mat) :
    Matches i.val (hp p g) (heckeSum (unitTab i) p g) := by
  obtain ⟨a,b,c,d⟩ := g
  have aux (l : List ℕ) : Matches i.val
      ((l.map fun j => minusP (ep (a+j*c) (p*c)) (ep (b+j*d) (p*d))).foldr joinP emp)
      ((l.map fun j => subE (endpoint (unitTab i) (a+j*c) (p*c))
        (endpoint (unitTab i) (b+j*d) (p*d))).foldr addE zeroE) := by
    induction l with
    | nil => exact mzero
    | cons j l ih => exact ((mep i _ _).minus (mep i _ _)).plus ih
  simp only [hp, heckeSum]
  split
  · exact (aux _).plus (((mep i _ _).minus (mep i _ _)).scale _)
  · exact aux _

abbrev Row := ℕ × Mat
def row (r : Row) : Pack :=
  let (t,a,b,c,d) := r
  let g := (a,b,c,d)
  let i := cosetIndex g
  let u := symP c d
  if a*d-b*c=1 then
    if t=0 then joinP u (symP d (-c))
    else if t=1 then joinP (joinP u (symP d (-c-d))) (symP (-c-d) c)
    else if t=2 then if heckeTwoRows.contains i then hp 2 g else emp
    else if i=0 ∨ i=252 then
      if t=3 then hp 3 g else minusP (hp 7 g) (timesP (1,3) u)
    else emp
  else emp

def combine : List Pack → List E → Pack
  | t::ts, e::es => joinP (timesP e t) (combine ts es)
  | _, _ => emp

def comp (k : ℤ) (a b : E) (d : ℕ) (p : Pack) :=
  joinP (timesP (d,0) (minusP (minusP (wp ((7:ℚ)^k * cusp)) (wp 0))
    (joinP (timesP a (wp 0)) (timesP b (wp (1/3)))))) p
def test (s : Pack) : Bool := s.1 == zeroE && decide (s.2 < 8388608)

def lin (X : Ix → ℂ) (f : Array E → E) : ℂ := ∑ i, valueE (f (unitTab i)) * X i
def W (X : Ix → ℂ) (r : ℚ) := lin X (fun tab => wind tab r)
def S (X : Ix → ℂ) (c d : ℤ) := lin X (fun tab => symbol tab c d)
def H (X : Ix → ℂ) (p : ℕ) (g : Mat) := lin X (fun tab => heckeSum tab p g)
def Rules (X : Ix → ℂ) : Prop :=
  ∀ a b c d : ℤ, a*d-b*c=1 →
    let g := (a,b,c,d)
    let i := cosetIndex g
    S X c d + S X d (-c) = 0 ∧
    S X c d + S X d (-c-d) + S X (-c-d) c = 0 ∧
    (heckeTwoRows.contains i = true → H X 2 g = 0) ∧
    ((i = 0 ∨ i = 252) → H X 3 g = 0 ∧ H X 7 g = valueE (1,3) * S X c d)

def Rep (X : Ix → ℂ) (t : Pack) (z : ℂ) : Prop :=
  ∃ f : Ix → E, (∀ i, Matches i.val t (f i)) ∧ ∑ i, valueE (f i) * X i = z

variable {X : Ix → ℂ} {x y : ℂ}

lemma remp : Rep X emp 0 :=
  ⟨fun _ => zeroE, fun _ => mzero, by simp [vz]⟩

lemma Rep.plus (a : Rep X t x) (b : Rep X s y) : Rep X (joinP t s) (x+y) := by
  obtain ⟨f,hf,rfl⟩ := a
  obtain ⟨g,hg,rfl⟩ := b
  exact ⟨fun i => addE (f i) (g i), fun i => (hf i).plus (hg i),
    by simp only [vadd, add_mul, Finset.sum_add_distrib]⟩

lemma Rep.scale (a : Rep X t x) (e : E) : Rep X (timesP e t) (valueE e * x) := by
  obtain ⟨f,hf,rfl⟩ := a
  exact ⟨fun i => mulE e (f i), fun i => (hf i).scale e,
    by simp only [vmul, mul_assoc, Finset.mul_sum]⟩

lemma Rep.minus (a : Rep X t x) (b : Rep X s y) : Rep X (minusP t s) (x-y) := by
  simpa only [minusP, show valueE (-1,0) = -1 by simp [valueE], neg_one_mul, sub_eq_add_neg]
    using a.plus (b.scale (-1,0))

lemma Rep.finish (a : Rep X t x) (ht : test t = true) : x = 0 := by
  simp only [test, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨f,hf,rfl⟩ := a
  apply Finset.sum_eq_zero
  intro i _
  have e := hf i
  unfold Matches at e
  rw [ht.1] at e
  have h : f i = zeroE := Prod.ext (e.1.unique ht.2) (e.2.unique ht.2)
  rw [h,vz,zero_mul]

lemma rsym (X : Ix → ℂ) (c d : ℤ) : Rep X (symP c d) (S X c d) :=
  ⟨fun i => symbol (unitTab i) c d, fun i => msym i c d, rfl⟩
lemma rwnd (X : Ix → ℂ) (r : ℚ) : Rep X (wp r) (W X r) :=
  ⟨fun i => wind (unitTab i) r, fun i => mwind i _ _ _ _ _ _, rfl⟩
lemma rhp (X : Ix → ℂ) (p : ℕ) (g : Mat) : Rep X (hp p g) (H X p g) :=
  ⟨fun i => heckeSum (unitTab i) p g, fun i => mhp i p g, rfl⟩

lemma rrow (h : Rules X) (r : Row) : Rep X (row r) 0 := by
  obtain ⟨t,a,b,c,d⟩ := r
  simp only [row]
  split
  next hd =>
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h a b c d hd
    have z := rsym X c d
    split
    · exact h₀ ▸ z.plus (rsym X d (-c))
    split
    · exact h₁ ▸ (z.plus (rsym X d (-c-d))).plus (rsym X (-c-d) c)
    split
    · split
      next hi => exact (h₂ hi) ▸ rhp X 2 (a,b,c,d)
      · exact remp
    split
    next hi =>
      split
      · exact (h₃ hi).1 ▸ rhp X 3 (a,b,c,d)
      · simpa only [(h₃ hi).2, sub_self] using
          (rhp X 7 (a,b,c,d)).minus (z.scale (1,3))
    · exact remp
  · exact remp

lemma rcombine (h : Rules X) (rs : List Row) (cs : List E) :
    Rep X (combine (rs.map row) cs) 0 := by
  induction rs generalizing cs with
  | nil => cases cs <;> exact remp
  | cons r rs ih =>
    cases cs with
    | nil => exact remp
    | cons c cs =>
      simpa only [combine, List.map_cons, mul_zero, add_zero] using ((rrow h r).scale c).plus (ih cs)

def Goal (k : ℤ) : Prop :=
  ∃ a b : E, safe a b = true ∧ ∀ X, Rules X →
    W X ((7:ℚ)^k * cusp) - W X 0 = valueE a * W X 0 + valueE b * W X (1/3)

lemma certify (k : ℤ) (a b : E) (d : ℕ) (rs : List Row) (cs : List E)
    (hs : safe a b = true) (hd : 0 < d)
    (hc : test (comp k a b d (combine (rs.map row) cs)) = true) : Goal k := by
  refine ⟨a,b,hs,?_⟩
  intro X h
  have e := ((((rwnd X ((7:ℚ)^k * cusp)).minus (rwnd X 0)).minus
    (((rwnd X 0).scale a).plus ((rwnd X (1/3)).scale b))).scale (d,0)).plus
      (rcombine h rs cs)
  have eq := e.finish hc
  rw [add_zero, mul_eq_zero] at eq
  exact sub_eq_zero.mp (eq.resolve_left (by simp [valueE, hd.ne']))

def block0 : List Row := [(0,1,0,0,1),(0,25,12,27,13),(0,19,7,27,10),(0,14,1,27,2),(0,11,2,27,5),(0,7,1,27,4),(0,1,0,27,1),(0,4,1,27,7),(0,1,0,28,1),(0,0,-1,1,1),(0,1,14,2,29),(0,3,19,5,32),(0,15,1,29,2),(0,13,2,32,5),(0,3,23,4,31),(0,0,-1,1,28),(0,5,12,7,17),(0,2,3,13,20),(0,1,0,2,1),(0,7,9,17,22),(0,12,13,23,25),(0,7,12,11,19),(0,1,3,5,16),(0,0,-1,1,14),(0,4,3,21,16),(0,1,3,3,10),(0,1,1,12,13),(0,1,0,3,1),(0,2,3,15,23),(0,5,9,6,11),(0,5,24,6,29),(0,14,13,15,14),(0,5,6,14,17),(0,5,18,8,29),(0,4,3,13,10),(0,7,6,22,19),(0,1,0,4,1),(0,2,3,5,8),(0,14,9,17,11),(0,0,-1,1,7)]
def block40 : List Row := [(0,3,4,14,19),(0,4,3,29,22),(0,0,-1,1,11),(0,6,7,11,13),(0,1,0,32,1),(0,1,0,5,1),(0,5,3,13,8),(0,7,6,8,7),(0,8,3,21,8),(0,17,13,30,23),(0,2,3,3,5),(0,11,10,12,11),(0,1,1,15,16),(0,2,15,3,23),(0,1,0,6,1),(0,2,9,3,14),(0,1,0,7,1),(0,11,3,29,8),(0,0,-1,1,4),(0,5,3,8,5),(0,7,9,10,13),(0,13,15,19,22),(0,2,3,11,17),(0,11,9,17,14),(0,2,3,7,11),(0,1,0,8,1),(0,9,10,17,19),(0,4,3,5,4),(0,8,3,13,5),(0,0,-1,1,17),(0,31,30,32,31),(0,1,3,2,7),(0,1,0,63,1),(0,4,7,9,16),(0,1,0,9,1),(0,1,1,9,10),(0,7,3,9,4),(0,7,10,9,13),(0,17,16,18,17),(0,4,3,9,7)]
def block80 : List Row := [(0,1,1,7,8),(0,19,25,22,29),(0,0,-1,1,32),(0,0,-1,1,5),(0,1,0,11,1),(0,6,5,13,11),(0,5,8,8,13),(0,15,11,19,14),(0,16,3,21,4),(0,2,1,15,8),(0,19,18,39,37),(0,5,19,6,23),(0,5,4,6,5),(0,1,0,12,1),(0,11,5,24,11),(0,1,2,3,7),(0,1,0,14,1),(0,17,11,20,13),(0,12,11,25,23),(0,7,4,19,11),(0,0,-1,1,2),(0,13,10,22,17),(0,13,4,16,5),(0,5,2,17,7),(0,17,4,21,5),(0,1,2,6,13),(0,29,28,30,29),(0,4,5,15,19),(0,5,7,12,17),(0,2,1,3,2),(0,2,7,3,11),(0,7,2,24,7),(0,4,1,7,2),(0,0,-1,1,8),(0,2,5,5,13),(0,1,0,17,1),(0,9,8,19,17),(0,1,1,4,5),(0,1,1,31,32),(0,8,5,11,7)]
def block120 : List Row := [(0,32,1,63,2),(0,5,1,9,2),(0,8,7,9,8),(0,8,15,9,17),(0,5,6,9,11),(0,1,1,18,19),(0,2,1,9,5),(0,2,3,9,14),(0,1,0,21,1),(0,14,27,15,29),(0,11,8,15,11),(0,1,7,3,22),(0,1,4,3,13),(0,23,22,24,23),(0,1,1,3,4),(0,7,4,12,7),(0,11,1,21,2),(0,5,2,12,5),(0,4,1,15,4),(0,2,5,3,8),(0,47,46,48,47),(0,1,4,6,25),(0,7,6,15,13),(0,1,1,6,7),(1,1,0,0,1),(1,25,12,27,13),(1,19,7,27,10),(1,14,1,27,2),(1,11,2,27,5),(1,7,1,27,4),(1,1,0,27,1),(1,4,1,27,7),(1,1,0,28,1),(1,0,-1,1,1),(1,1,14,2,29),(1,3,19,5,32),(1,15,1,29,2),(1,13,2,32,5),(1,3,23,4,31),(1,0,-1,1,28)]
def block160 : List Row := [(1,5,12,7,17),(1,2,3,13,20),(1,1,0,2,1),(1,7,9,17,22),(1,12,13,23,25),(1,7,12,11,19),(1,1,3,5,16),(1,0,-1,1,14),(1,4,3,21,16),(1,1,3,3,10),(1,1,1,12,13),(1,1,0,3,1),(1,2,3,15,23),(1,5,9,6,11),(1,5,24,6,29),(1,14,13,15,14),(1,5,6,14,17),(1,5,18,8,29),(1,4,3,13,10),(1,7,6,22,19),(1,1,0,4,1),(1,2,3,5,8),(1,14,9,17,11),(1,0,-1,1,7),(1,3,4,14,19),(1,4,3,29,22),(1,0,-1,1,11),(1,6,7,11,13),(1,1,0,32,1),(1,1,0,5,1),(1,5,3,13,8),(1,7,6,8,7),(1,8,3,21,8),(1,17,13,30,23),(1,2,3,3,5),(1,11,10,12,11),(1,1,1,15,16),(1,2,15,3,23),(1,1,0,6,1),(1,2,9,3,14)]
def block200 : List Row := [(1,1,0,7,1),(1,11,3,29,8),(1,0,-1,1,4),(1,5,3,8,5),(1,7,9,10,13),(1,13,15,19,22),(1,2,3,11,17),(1,11,9,17,14),(1,2,3,7,11),(1,1,0,8,1),(1,9,10,17,19),(1,4,3,5,4),(1,8,3,13,5),(1,0,-1,1,17),(1,31,30,32,31),(1,1,3,2,7),(1,1,1,7,8),(1,19,25,22,29),(1,0,-1,1,32),(1,0,-1,1,5),(1,1,0,11,1),(1,6,5,13,11),(1,5,8,8,13),(1,15,11,19,14),(1,1,0,14,1),(1,17,11,20,13),(1,12,11,25,23),(1,7,4,19,11),(1,0,-1,1,2),(1,13,10,22,17),(1,13,4,16,5),(1,5,2,17,7),(1,4,1,7,2),(1,0,-1,1,8),(1,2,5,5,13),(1,1,0,17,1),(1,9,8,19,17),(1,1,1,4,5),(1,1,1,31,32),(1,8,5,11,7)]
def block240 : List Row := [(2,1,0,0,1),(2,5,12,7,17),(2,12,13,23,25),(2,2,3,15,23),(2,14,13,15,14),(2,5,18,8,29),(2,4,3,29,22),(2,17,13,30,23),(2,11,9,17,14),(2,9,10,17,19),(2,11,7,25,16),(2,17,10,22,13),(2,15,11,19,14),(2,21,20,64,61),(2,13,10,22,17),(2,7,2,24,7),(2,9,7,14,11),(2,21,19,32,29),(2,5,6,9,11),(2,5,3,23,14),(2,37,36,38,37),(2,23,22,24,23),(2,10,13,13,17),(2,9,5,25,14),(2,7,6,15,13),(2,1,13,2,27),(2,13,17,16,21),(2,5,13,8,21),(2,9,5,16,9),(2,3,2,13,9),(2,1,1,17,18),(2,0,-1,1,63),(2,19,20,37,39),(2,1,1,29,30),(2,14,11,19,15),(2,11,7,14,9),(2,18,17,19,18),(2,2,1,17,9),(2,1,31,2,63),(2,2,1,29,15)]
def block280 : List Row := [(2,9,2,13,3),(2,1,1,47,48),(3,1,0,0,1),(3,19,20,37,39),(7,1,0,0,1),(7,19,20,37,39)]
def rows : List Row := block0 ++ block40 ++ block80 ++ block120 ++ block160 ++ block200 ++ block240 ++ block280

-- Two signed digits, offset by 512, per row.
def unpack : ℕ → ℕ → List E
  | 0, _ => []
  | m+1, z => ((↑(z%1024) : ℤ)-512, (↑(z/1024%1024) : ℤ)-512) :: unpack m (z/1048576)

abbrev Data := ℤ × E × E × ℕ × ℕ
def check (r : Data) : Bool :=
  let (k,a,b,d,z) := r
  safe a b && decide (0 < d) && test (comp k a b d (combine (rows.map row) (unpack 286 z)))

lemma checks (rs : List Data) (h : rs.all check = true) (k : ℤ)
    (hm : k ∈ rs.map Prod.fst) : Goal k := by
  obtain ⟨⟨j,a,b,d,z⟩,hj,rfl⟩ := List.mem_map.mp hm
  have hh := List.all_eq_true.mp h _ hj
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact certify j a b d rows (unpack 286 z) hh.1.1 hh.1.2 hh.2

def batch0 : List Data := [
  (-9,(1,1),(2,1),54,0x81a0c802127b9b8729ca6ed7f80de28923c802007d1f7771ac8d9fd669e87ea2477d73802007d1af74df47d1dc80200802008020080200861eb80e069fa2d77dbe58588862158862d9762a82585802005d9227e9fa7a1e8681ac8560c74db5861cd7961e7e9fa741cd801fa80dbe861eb8019487e507ee2375dd573a50721e782a3294a567f9e7655ed85a0b745c3872449863b7e1fc90e41866415adc67e20572ddb6fdfc94a6884e0e8d20b81dab6fded84e0e82a298c6629266b88a1a7e199661517763e6f1847eded895f07e20594a688a229722117699f7e28c8a2057ca0584da855963661ea7d617962477a5ff7eea17ee23805c99d9f093d8d949d894a5687e507ca02986b38a2058de3869187902d78ea7da8e2687e5081dab8c6c87ee239324172dc384e1772dc384e0e6d9de9565c679fc75de78c6b690e4184e0e8360884e0e84e0e9da6879a207ee2384e0e84e0e84e0e84e0e84e0e84e0e84e0e4f9cc749d76a195839fb7aa52aaa9d88e2867dc5779f59a2766956b6b9b061da78d625839fb71983821fb83a2283a0d9428261dcb8ca2886a077320788e28785b0815dd67d4d8c9b0942197d9ce6b9aaa327fa02528be3da1a9467dc56657a6ddbf851d7791ef881f57b5f28be37869f267dc5822046f5bf815dd73d4a85e048a6197316b839fb8a6347e6558160d5d5d7821fb8d6258b2076b9987b5f267ddd9ae34629ce6adbf9065295a0d822408827c5f9c5816138a6467b5f27c1cb821fb65a0a7fe287021698ab589a617ce37816139ae1379e1c6b998761d790586905e39ea31761fb8e20162a10aaa9dae69485e016c57186a078155f815dd7fe3756a347b6439422b6b9aa785b0839fe67d4d761fb7b5f26e9e37192f86a5e785e3785b07e6559f5ef8a61973d4a8d63d7b5e98d63d7b5f292a224fd809dddd815dd89a0d6f5bf7b5f27cdf87b5f27b5f27c1b0791e0815dd7b5f27b5f27b5f27b5f27b5f27b5f27b5f2be246),
  (-8,(1,0),(2,-1),54,0x8aa1e891ee772008d95e8e63c7c5eb8b5e28020071df76bd9a6bdac8861e80e36759cd802007f5dc795d08aa51802008020080200802007d1d06a5be74de56a5d07c6338ce4271dee7a1ac7960c86e2d7425d6a5d671203832218c21e729d083e03795bb80e1e83e30795e87c6217ae0672b7a8ae20842058d1ff98671775ed811d57edf0926088c6328ae357bde49e52a7bde7782027b1db8721a8ae4a7c9d57ca17775f987dde7ee0b79a2c7be1484e297ee0b7edf0842296f163a46327edd56fdde7a5b44e154842057a5db7c9d587dde7fa38799e17e2118ea8978e0b7d5f0739ff8a1b188a4184e2f751f36fdf393df384205835cf739d294a987edd57edf08ae2093e3e991a27d5f08c63e5c602955c68d1d86cdf68ae207be149ce118f61781da58123e859f98123e7ee0b84e357b1db8c6268423593e237b1db859de78e0e7ee0b859de7a5cca7518842057ee0b7ee0b8c60b7ee0b8c60b8c60b7ee0b9627d6f5777fe3182e109061f7624f761e3846197921370dce7862b71a0d80a28839e982e107322883a2b7c20179e469c6107e631755d18c9f87920a815f5755e07c1fb6725e67d8f9ea0a7f22b816107799888de08461c6f619846197561685e40821da761e96ea017aa22791c561ed68461993610852257c1fb6c5dd7e5e37c1cb76dec82e106e9e6845ec755e37c23483a2b839e9785f878622815f58d5e97a9d473e077e6019427094e6a85e4c8e26d7e64f7c1fb779d4815f576df283a2b8d63a719fe93661a0e82821efa928b7c1fb73dce8d68278622809c888e19726016c592875f58fa0d8ca2e7624f731929060d76de07a9cb6c60d7c1fb7ce318767f8ede3815dd81610755e06c5c26725e89a3d815f58b20a80a6485e2b899ef755e0845ec7a9a17c1cb6c5dd7f1c27aa077f1c2815f57b5cb82e256df517c1fb696108522573df5875f273df573df57da16816107c1fb815f573df573df5815f573df573df5815f54a905),
  (-7,(-2,-2),(-1,-2),54,0x7d20c84a008da128da00879d0855fd7ae2d80200879faa362d88600766037adeb96a57802008e61e819e5735fa80200802008020080200802037e9eb7ba36879fd80deb6d5fa831e8856188c2127b9f791642825eb7ddbe735e28264e885f7819e880df786e0f7ae0c7c5e580deb825fa8026c79a117e1ff85a23631c98b9fc7bdf0775e7775fc811f081208829ea8dde787dfc751a8859ed7bdf3961ff84df9811f990dcf7bde7805f979a17781d886632805f9805f0751f68e9f978e3b902388ade4781d58e9e47e1ff81e0b84df97bde7721c9865f3775e169dde7f9f681e08842147bdb1866087edfc81df384de45c51e7e1ff8361496226896178721d775e779a117edff745e181e087b1f97a57e7a626799ed8d24179a11781d863da57be088123e745d5829f9745d5805f982a058a20884e1d811db5f5a5859ed84e02799ed805f984e028960b925e77e1ff805f9805f9805f9805f9805f9805f9805f987de48b210852047e5f8821ef8464f821fe786047fdfb7b62596658785c891e017f2077e5f886a137b6078160a79db07263d725b07c2018e23d941fb7fe07869ef822018be1f9d23780a4f8461088e1986a2582e0d7da1670207786049d29177a2283a0d85e07785dd7b5fe8521f726197860488e617aa1382201a0e5b7e5ef7f2258ee3a7e5f873de6882287e5e679def7b6077f20770dec846197fe0782de087634791d17860a7560470e1c73dd15d5c2779d482201785e67fe0782e047b60770dc57fdc8749f56f61088e1f6ba01822017f210731e9846198e2378a61f7fde09065280a0a7e60d6a1da8464f67de67b61c8e21679e07a3eac822017cdec5214d7fe2280a1088e19869ef816018be1f79def7fe07869fb839ef749f57a9ef869ef8822883a3d7f225a0e5b8be2b7da078be2b7fe077d9fb6f5ef79e3a822017ce047aa137fe0786a137fe077fe07809f288e19822017fe077fe077fe077fe077fe077fe077fe076f5e6),
  (-6,(-2,-1),(-1,0),18,0x81a0c832007d1e8832067b5fe8360286617802007f60976dc57b1e17d6177d5ff7de09802007d1f78121a7b5ec8020080200802008020081e087b1fc845fb7a1e87de007ea0385df8825eb7ddee7f2137b6167e5ef7860478e08815fb811f9785cb7e5f884e117ca05836057adee7e1f375a2a80a0680607845f787a4d76de57a5e6866077d9f182614835fb7c5f68adfb831f08320e81df57ea0588a2e83a0c806018961084df57e5fa8560870de281a207e5fa7e9f3859fb8862f80e1779dd37b9f98021a7b1f2806077fe0083a0c84df5805ec821f4791f48161e7bdfb819ff7b1f57ea0882e1e8721c841f88420483a068060783208829ec759e7779eb8660780a06855ed891e1819ff7e2046e1db8da2f8b614851ee80a0670de2885fc8521e88e037b1f5836017b1f57e5fa82221879e181e137ee07855fc81df583df97f9f27e5fa7f5e7865f58ddfb806077e5fa7e5fa82e0c7e5fa7e5fa7e5fa7e5fa8761e815ed7d6097ea0187a13819f87d1ef7d2108021c8660f7d2227ee0c7fa277fdff7ea01795fe7c9f483606792119362f72212799fd81de87d60681e067f9fa7fdf97721f789b388e0885e1a79df98760e7edeb83e0a801e97d21076a007c5fe8160281a167b1f480e1986603756057d21081e097e60b7fdf97ae04805f4815f97e20f7ea01836158f61e831fe7b9f57c9f47fdff761e77b60b81e0679a008de1b842157c22c7edfd7a1d17ce1184e307d5f17fdf98661581e06802017c9f47ddfb856017e2158320d8720c82e117fdf97ddec7ca0c7b60b7fe147edfa7c9dc801e9846058120c7da14819f882df37c1fc765f87ba0a7c9fa7fdf97d1f87823986a2684e0979df97f9fa7ae137721f7da1481e067ae04745e27f9f77d6097f9fa8f61e7e5f3815f97ae048520b7cdff8520b81e06829f17462a7420a7fdf97d1fb7e60b7d5f480a0e81e0681e067c9f47e60b7fdf981e0681e0681e0681e0681e0681e0681e0672dbe),
  (-5,(0,-1),(0,0),54,0x7a1f4771ee89200771ee825798320677e368020077215825e88c21270624886127a22480200729d67123f7e99d8020080200802008020077de87a2218c22181a1581a1e7a1d0a4e877f60380dcd80deb8aa279a672789c7759eb83deb7a22d7d19781a248fe30801ee8262a819b2831c4baa248ca01822227d9e079e1f869dd839f585e10749b07e61992a136f5fb6adda845c886a04851f88ca1f911fb7e63786a0a9a2647cdfe851e6a0e3a6c57d79df8851e6821f29ae2277a8e6359e731956b9f86ea8577a2e749ec7da107e6377cdfe935e08ee3d6ddef9726d8c9fb86a2e79e1645559809f58161c9f61f8d6346adb0822226c5da851f29117d70da785e108ca019c5fe731b9869f8899d77d9ec611fe79e3aa623d8ca016c57d6d1b67ce0a7da437c1b37f1ec7c1b3851e688e37a0e346f5da851d4761c8851f876dfb8fa07851e6845fb9361061dc882222851e6851e6851e6851e6851e6851e6851e68fa0d7821d85a2f799d27d5f3baea7806327be387a60587e509264485a4d73a11799f6799d2865c681dc994a3b811c687e386cdae7d5e78ddf072df688a1a739ff7e1de8d247865e17d5ea7ca0b7a5f0806387edcc90e058de3b7be3885a47835ff715c07d61d8de177be058ea6e956267be38745e47b2087e1de8a2387b1f07b22c721ea799d29268393e838de3e7e23581dc9799f6721b4836027b21a4d5ba896538ae8f66e1a8c5b187154805e48723b8d20b8ba14896717b21a8421a81dc981de49b64d78ddb919f0926117e1de8ba14745e7859c3836026ce20691488ddae8723e73a0575db17b20ebaea78363b72dcc625c96cded956507e1de93e2672e056cdf0829f97a5f0739ff63e028d2477a5f37b21a63db484d9093ded679c6739ff93e83799f67b22c8a2388424d812148424d7b21a775c9559fcc0e2c7e1de902147b2087b21a709f97b21a7b21a7c9cc7a5f07e1de7b21a7b21a7b21a7b21a7b21a7b21a7b21a7524d)]
lemma valid0 : batch0.all check = true := by decide +kernel

def batch5 : List Data := [
  (-4,(1,0),(-1,-1),54,0x789fa7ba24772009b2a2735eb7a1f48262a80200669c1795f48da068861e80e127e9e88020081a1292233741c180200802008020084a2488606879eb849c18320f7a1d0819e89161b89e457ddf17dde5741858e60c7a1cd90a21735cd8020f8624b892306ede8789d686dfa7a1f47d1f44a050859db812088120287e23889f99923b84dfc8d238775ff8122f8664196ee678dea829fc7ca148d21d619ab89617799d28424480620709fc7d5968ae0566d9c751ea82a2075dd29da7478df66c1f385a0e9da6b97a3885a2c8ba1489617806207edea7d61181e1d799bd859f3859ea805de8064d781e166dfc81dc975e0890e988120884e1a751de6d9d58963b84dfc85a1187e5c8d27d811fc799f9841fc679f68362c829e7811ed8ae057825c7a5f685a41799e77e220799e77e1fc78dc37ee26655d8781cc7ca3885a26806177c9db7e1fc8de4d7bdea9270a812087e1fc7e1fc7e1fc7e1fc7e1fc7e1fc7e1fc661b182231779dd7aa16786017fdb388e168761667d9b85e0a76d868fa01689ef86a2e7f2047cdd476de98ca07719e088e048edf88edd78462267dfe822047a9ef7f1f873183785dd84646671c57b6048a62e82e4079dbf7fde9876167a9b97b5d179e046ddb98a5f5725b3851f86951a8761676df27a9da7f1f8839c883a3a882347c1e07f20497df5755fb85df2839fb76de986a2e821da7fde08fa0482e767b5f58d5e98a5c8755ef689bc88e0a959f5719c57a9d4936198b216851e676de97e61c845fb76dd7749d470de36d1d47a9d488e01779dd7fde0816167c20479dc8882167aa0d7e6138b2227fdb39c6318a5f879e0191de36f5687f1f87b5e68ee3d76dce8b1f57b6047f213785a4731837cde98b21679e348a5fe7b5fb7f2107a9ef755fb9422e88234839c886a19821e086a19822048763d911fe634b47f1f8851e07a9da8220483a2582204822047c1f87b6047f1f882204822048220482204822048220482204be2a9),
  (-3,(4,1),(2,1),54,0x87a187b9dc80224849b8795e57c618801fa80200741d98f2067b9cd801ee801f4795cd80200789fd705d684a308020080200802008020078a097c5be879fd83e1e8ce54759eb74df1885d68861b7a20678a0c7a2127e9dc7e9f485612705cd982277dde27d23c801f77a1fa83e0c81a0984a908ee347fdfb82e3d6e9e69120198a1c7da0a88201726077aa0d79de97917a7fe0d7c2228160d755d79063a7a9e97ce2581622791e68160477a1f8bdef7ce1f81604851f591e16695ad7f1ce9125583a2576db67a9f27fdfb76dce7a9e9791e68521f8b21383a017aa16779e97f2017e5c2731f5869fe85e3d80a2b76e0d7cdf57fdfb7fe077c1d4875d7719987da0a8ee3486a768a6317f2017e5f8821d77d9d1779dd7fe288ee348bdef88e0a81619851f582e1388e2582e13816046d21c846408220a8161f8d62e8160d875fe7fe1681604875fe7da0a749567fdfb8160481604816048160481604816048160480a34871ed709c9811ff7f9e48d20b7d5de805f38424d7820281e41769d87a60b835db811ff88a2385a17842267f9e179a2c7edb1871ba90229811db7edfc715cc8060575dcf91a1a7fa23679e4829f6679bd871ae8661791a38805f37a5cc8360b8120b82a2f7b20b78e027bdff87286805f3859fc7edf38060572dd2896027ede1841db811ff6fdde746117a5ff7a5ed85a17835db841c98721a7edfc895db60e0e7820e6cdab895c08a1ff811d2721cc99241806056b5ba7edfc739f385a17932447d6148a20e7e1f97c9ff84e29806058ddf9896088721a7b1e18661a83611859ed88a177e1ff8422c8d20b81e20895f3715ab859b18360b80605805f9769f0805ff871f3829f6715cc7998a75dcf7b2057edfc841f388a1d8ea4481df9715cc7461187dff7ede172dd27d5ed775db7d5ed7edfc931e47459687e718060579a057edf37edfc805ea7edfc7edfc82a08829f6806057edfc7edfc7edfc7edfc7edfc7edfc7edfc6d9de),
  (-2,(-1,-2),(-2,-2),18,0x81a007d1f4802128c22a82dfe80608816078020081e177c609779ef84e117ddf781e17802007e20b88222795e88020080200802008020083e18812147e5dd8321883e067e9f7855ee7ddf77fdf8822078460a83e0980e1281e027adfd80a0d79def8060282e01811f9825f77c5f47e9f783218809f2806057d5ed861f77f6037c5f47ddf7771df805fc80df17d60e83e097b9f4839ec7de037ca0589a0485a0881601896087adeb7edfc835e47ce047f2107edfc7d9fb7f9db8c63576def75e0b8421d88a3283218806057fe0485a087adeb7e5e0829fc81a128060281607811ff812057f20a8560085a08819fa82a087f1f28060582a0e799f07e20579a1d7ddf7809f27fddd791e3811ff7c9fc8320f7ca0b7c5f4839f8809f27ce0479dda82204805ff799ed7f603799ed7edfc81a097f1ef7de0380dfd7cde67de037cdf57c9ea7edfc7cdf57ddf780dfd806057edfc7edfc7edfc7edfc7edfc7edfc7edfc805f0825f7816017f201801eb811f67fa0584a0c83a168360b88a268860685a237edff7f20183e0c7a9f88760a82a117dddf82a087d2037edf086e1e816047fa0e7fdfb8721d7a2097e5f883e0c826097fe1c76def82df2799ed84a0c812207ddf48160a82210852168360b846017c5f784a0c7e613825fd7fdfb8361a80e067f60382a177f2018a60d835fc821f27da017a9f87edff791fb85615816047c2228360b8b20784a1e79dd1701c581df988dec7f5eb7fdfb8760181604812057a9f8835ff865f97f1e97d9e97e9ee7fdfb7fdfb7fe047d9ec8561581e207ee027d1f4822077edf97f20a86a10811f681df97d9f87be207ea0c8120e7fdfb7d9f28ca1f7d2007ede7826097fa0e806238721d81208816047fe1c7fdec821e97e6077fa0e835fc7ee117f6038361a86a1380dfd86a13816047e9f784622842087fdfb81a03825fd8160483a1681604816047d9f8826097fdfb816048160481604816048160481604816047ce28),
  (-1,(1,1),(2,1),54,0x7d1fa84a36922368d994975e28e61880df1802007de0f89e4b8c26f5fd857de39765c1802008d9d97a1c4795be802008020080200849ee8e5ca95206795f7711ac585767d1df8264e9be577f5be801d3495227add3916127356471e0990a039a6398ce0671de562197885fd80de287a1b579ca691e481e11685bd5b9a57eded8965096e6b97a476fdfc75e0587df6ad66ba228c7e19c9e683932595ea268ba1a66dcf60e209b6a18962c75dc096dd85b9ba8061a9026b8427d8f65f8adf97bdb77e169889fc81148865ff8c5cc8ba1a9b6a196e4a6da148117869e508ddf9799e7811c38294257dcc751ea9625c7b1f6a827481e11889c6a52b6ae247afa2396e6b691e4685e19f29b829f98125c949878d2cb93e8685a14649f696dd89569e769e483617739b196e59739b18962c661c98a28357db775df390e6899e5f7be237b1d28962c896599b68fb1ea181e117bdf68962c8962c7bdf68962c8962c7bdf65f6687b5b970dbf86a197326d7dabe8fa375e1747a9d4876135517a7e5aa5c995996318b2076c57a749e66adaa9424f696376e9569422b786226f5f88460a9721c7e5ef61165a4a5b85e4676db069595a6e76afedf7860a8b2915e1745818c58d5c88de07c1e09e9ce76da77e5f552d955e17476e37665a17e5ef6f5989f6108a60d749a18b20785dd769628869ec629d1749e699631a79f564d5f76dd489a228a607629836412c996a998a2b94e6781628605ad79e018a60d7fde67319b749e679dd18465b7020180a8b7f2887565b79e01906046ea2264d5f695b6965e09a20a9d26172607972225b14a7dabea3e198520a905ec9a2105818c7e5ef77a3a641237021c8163d695959ba0a97e1f611657d9da7fde67ce1c78562671ef8a5e99721c69628a25e98a60d6f5988ca4f695a78ca4f76dd49a23758d087c2107e5ef791d7665a18460a8522e76dd476dd4851ec695957e5ef8460a76dd48460a8460a76dd476dd48460ac0598),
  (0,(-4,-1),(-2,-2),54,0x7a2189223684a12a427e8e63c82612765fd80200645fd825cd8a9d97ae277f5d362e4b8020078a0f7d22a89dee8020080200802008020065dd6699dc71e03861fa95e78831eb9be6c7ae157f648741f1706488860f645ac826247add98aa578b5c192e3089e517d2158262183dfa879f10f9707a9c279dc594def8b27385db382db082dcba7a0d9c63a9ae55845f8caeb57f19e8b24c845d7749837aaa67f22288e139ae6a94e01815ec88e64635867321c815ec821c5899e9665d770ddd85df577a616d1ce8fa5e79dfb7b6107f22294e018a604a1a4c762046655c7cde98521971a37942287fe52792587f1c8852289599e79dfb7aa287f21c672136d19b82dcb7a9c2b764fa49a777a19761c26d1cb6898f8d6107da347a9c263586a9dec761e679e25881ef7e5ef881ef815ec8820d9ea07876137fde997db6845d78d5fb89a04815ec8d5fb82dcbdceeb79dfb815ec815ec815ec815ec815ec815ec815ec94e52aa6c58de717b1e794a536c1d8829f38122c631e46cdc9511ea81e6e81247775ed7b1e772df0811de745f6661e19ce476f1c06c1a596e145f5fc715de85a3e8663b5ba597518d8c63e7d6507d63566da2805bd7be08631638122c7822c81e207be146f1fc6d9e472e05806293554b81262715d57be29866056864a7bdf680617602297b1e76fe239ce7a88a26a3a0b811de775ed6a9b76b5ff7ee14799b472e4197a9b6320e72dab841b169da57d5f69b6598660581e237ee1484223811de8f5ff896297c9d57c9878a1fc745cf8660563dc6799c66b5ff75dfc6fe32781b47fa4183617709ea811e46c1d8715757b1d86fdf6649b46aa6286605859d8721db769c072df97d63585a3e48db15ba597c9d87ee14775e48f6628a1c36fdc985a3e9ce7a5c5a5806176864a7821181e11782117ee14781f3626081c95486605859ff7be297ee14769fc7ee147ee1482a0e7d635866057ee147ee147ee147ee147ee147ee147ee146fd0c)]
lemma valid5 : batch5.all check = true := by decide +kernel

def batch10 : List Data := [
  (1,(0,2),(0,1),18,0x7e9f47ea06832067ba0080dfa80e037de00802007c6097f60083e0c7f5e880e06801f780200826007f5f484a038020080200802008020081a0080e067f60383e007ddeb83e0080e128321880dfa7f5f77d1df8560c801fd819eb81a008020683e0980e097f6007f5e87f60680dfd80e00849dc805fc7f9ff7c9f37a5e7835f3842058060881df07bdf081e0581e0e78e14806177e2028121782a0e78df07e1ff7e1f37d60b7ee0e805ff7f9fc84df67d5f3805ff806147ca0b7b1f9805f684e0b81df68060282a027f9ff836057e1ff7ee0e82a087e20b859ff811ff81dff80602841ff7f9ff7c9ed7d5f982a1180611806177f9ff7edf97fa1a859fc87e0b80608805fc836027fa148060281e02866087760e7e20e83608805fc84df67d6117d5f97ee0b812027fa0b81202805ff7d5ed82a1d7bdf67f9f97ee0b812178120881e08805ff812088061a7761a7f9ff805ff805ff805ff805ff805ff805ff805ff782057ce017fdef7fdfe7b5fb80a01822077fde97f1f58160a7cde37f1f57a9ec8220d7fdfe821f2822018220782e0479dfe7e5d1815f582204791f87fe017fe0480a01809ec85e19809fe7c1fb7fdf88221c82e1c7e5f2846137fde97fde6815ec7f1f87d9fb8520d7f1f880a07875ec7fde97fdf87f1e980a01815f582e0d80a077fdf27fdfe809fe7b60a7fe077f1f2822018220d82e04815f27fe017fe01822107cdef7e5dd7f20a8761c816047f1f57e5fb80a017f2047fe01815f8822017fdfe7c20a7cde97fe047aa017d9f580a01846107e5f2815f27d9f8815f585e138160a7e601809fb809e680a01822107fdef7fdfe809f57fde980a0181607815e9785f57e6017fdf87fe047cdfe809ec7f1f57fe017f1f8839e67fe017f1fb7fe047b60a83a0180a07815f57f1fe809f57f1fe7fe0182e137e5d7875e980a01815fe7f1e97fe017e5f87fe017fe01809fe7fde680a017fe017fe017fe017fe017fe017fe017fe018fa13),
  (2,(-1,-1),(1,1),18,0x7d1fa802007d1fa7ba12802187c5fd7f60980200759d680ddf825f47f5f7825fd771d3802007f5fa771f18e618802008020080200802007a1eb7b9fd8020c7d1eb8262786e0c802367de007b9fa7d1f780e007f609795e28260c8860079609892188261b7f60383e007de1580dfd80e00801ca88a05811f988a0b7b20b88a0284e087ee118962c8420e842147e1f07a62381e027ca2c7e1f9835f3721e17a60582a0575dff7ee1181df984229829e47d5d881df981dfc8421a691b787df9889e475dfc751e77e21a7c9f97ee057a6057ee118722f84e177edf984dea7c9f081e0e7ca0281e0b7bdea78dfc7ee117ee087ee08811f97a5fc799fc7edf97e1d57ee1188a058de3587e0b7d5fc811ed7d6027edea7e2117f9ff88a05829e48661d7edfc7fa0e866117b1f38661181df9811ff87226805e77f9f38662f7e1f984e028721781df984e0281e057a623811f981df981df981df981df981df981df981df97ee0e80a3480a107e5f27a9fb7e5f5809f27e5fe755e37fdfb79dc87861c73dcb7d9fb7e5f2821ef85dfb815fe755da82e1f82dec821f589a0d761c57e5f5779fb7f207785f5851f5822077b5f8815ef7d9d1815ef82210869fb7e5fe869ef89a107c1f57b5ef7b60d7b5fe7f20d85ddd7e5fe815d7822077f20779dd17ce0780a0d785d47e5f279e107da1c8161c8a61985dfb7d9fb87610815ef7e6077b5d4725f27c2377b5e08461694e227ce017e6288823483a0779e107e6078160a85dfb85e257b61c8520788df881607809e383a077c1f283a07815ef791d176de38761c785f883a107b5e986a047e5f581616815f87c1ce7cdf5815f87f20785e047da017e5e67f1f8815ef779fb725cb785f57fdfb7e6077c1d78220d8ca1f7d9ef779fb7da1c821ef80a0d79dd179def8520d79def7e6077aa017b5d782df27f20782dfe822077e607791e97e6077e6077f204815ef7f2077e6077e6077e6077e6077e6077e6077e607815f2),
  (3,(-4,-2),(-2,-1),18,0x7ea0c8620c7ea069223681a008260081e14802007e21a8060e811e17de1e82e0475e2f802007b1f983617769e18020080200802008020079df5826097b9e87f5fd7c6127b9eb8ea08831f77a9f87c5f76e21b84df67b1f9789f17e1ff84e1a7d1d68761083608789fd815fe795e8809f5531ee7d5eb836037c5f581e15809f6831f586df8821e78521a831f880a0ea4e34859e57e9f886dfb815f088e6583e0a7e6058ae1e8cdf27f5f87e5f36f1c47ba257f5f8849fb859fa8ee2977dfe789f87920582e11819fe7ee037edf483e0a8cdf2815e189e1c73dea7e9fb809f682205799fa7de0483a4182a1b855f285a03919d97ee037c1ff829fa755ea77dd786df87d5eb855e08e5da7d9f3805f17b1eb86a2f8c60f81df17d5eb6f1c492df27ca0987a2278df48560778df47f5f8816178f1f87f6287adf58cde686dfb832017edf17f5f883201885f2aae407ee037f5f87f5f87f5f87f5f87f5f87f5f87f5f88da5b8aa267ea147e1fb90633825fc832027aa1b7be0a82dfa6fa237fa077e61e81dfb7e1fb73df17c5f6801ff7c9fb8560e761e57d5e982dfd81e3780df682e157cdfd71e267e5eb815f77d20b7960882df783de484204795cf7aa1b76e3377a007b5f7806107dde47d1ff86e055b5cc7aa1b7f60e79605815fd7361a81df28560b71a217e1fb819f99123c829fb806047c5f681dfb7a9e57360e80e087ea0b8821583e17742117e9e7751c57edec831f37e20a815fd87a0580e087d1f97c5f680dfc892057ae05829f58c6167ce0f815fd7b1e67c5f97360e7ee1f76de87e1d182a0d7fa0a7c5f07da06825fc7e1ad7a9fd742027ce066ea277cdfd8420180e057ea177c1f47960882e157ae2071e267ee0480e087ee1974ddb825e77adf982e159123c775dd8560b7361a8760c7adf98760c80e087ede97061a579c9815fd7d9eb7960580e088160f80e0880e087a1f079608815fd80e0880e0880e0880e0880e0880e0880e086f969),
  (4,(0,1),(0,2),18,0x832007d1fa7e9f4771dc7b9df831fa82e01802008a61c7fe1f822047f60381dff8b22880200821f88460a755ec8020080200802008020081e11856008560080e18801ee7ba067f1d7819f7841ff7ea038561e815fb85e167de007a9fb7fdec765e87f9ea815f57ea06835f9802067c9fc9b2487fe0c8220677214839f17be0a7f60880df3769e07b1fb7adea82a0d71db17e603831fc801fc7edfe8f60a84a057f9fe839fa7dddb7ea02805e97da2186e1d7ea027d2027e5f18ea2e7adff77e08829f28961c7a1d28220680a0084a057dddb7a5d77e9f982a0780e1a7d5f27f9f8815f1789ff8961c85df1819f37fdf179de58220680607851f47ede07a20580de17fe0c705d571de47f9f87e5fa8520c82a10815df815fa7fe0c7da21759d282e0f83df67e5f4831fc7e5f47ea0282a0d77dd57f60b8020e789d8801fc801ff7cdee7ea02801ff7f5f96edab822067ea027ea027ea027ea027ea027ea027ea02885fc7dde07c5ec80a08871f787a0180df581dfd89a1781e0f8ce3d85df084e1880a0280a087ee217b9fb7f60489a027c5e38061b821f9775f18a62f819fe805f47e1fa8e60a7ca0f78deb80df87f60d7ee157ddf57d9f38320d7d5fd81e0c7b1f77ee0986a0b7e9f580201801f88e64f81dfd7de0d802047e1fa87a287f1f0801f28722480a0886201829df815f376df67b9fb80a027b1ee82625819fe826258a1fd831e986e25819f5719e485e0b83dfe785de7e1fa831fb819fe801fe7b9fb7c5fb849e97d1f580a1a7d9f98421e7e1fa8520580df88262585e2982a0079ded86a0282e0e7ea017b20c87a017c1f98060f81a2585a0f8661b7e1fa7fdf98320d8561f866067f61f805f48fe2b8e61c7f20b819fe816117c5f578a0783216805f4829df82214801f287a2881e0c7d20481e0c819fe7d9f384a2e9462b7e1fa7ca0080204819fe83612819fe819fe81a047f60d7e1fa819fe819fe819fe819fe819fe819fe819fe79622),
  (5,(-4,-2),(-2,-1),54,0x7a1e280212729ee7ba7e9524e801f7741fd80200819f472a157f5fd8621581a0986e1e802007adfd8ce3c89e098020080200802008020080e0c74e36789e895e1e819cd976338324871e39819ee8ce0c9d5e5982457adfd8b6097adfd862576e2127a2398c1e58cdf184a0f819cd855f18913a7e5bc7b5fe91de08ede67c23464dc5701fb70de3929ec8ca107aa166ba9d755e98c9c873dfe83a1f70d92779ef85dce7a9b97020d809ef8a6048fa4688db3809ef73e07701b6876347920d8521c7b60179e348826a7b5fe8ca49779ef7020d7561083a2b8522b8bddd8e246846138525e8ca077cdb36f5b9852017b5f5875fb7b5fe79df56ea167f24382e64701fb7e5bc851cb749fb8461382df294e79515d16ae1c9362e7e5bc8fa46732017e5d76ba04779e96dde0779e9809ef94dda6e9f8869c58a5da659b973dfe73de3845ec809ef73de37920d6baaf7b5fe809ef809ef809ef809ef809ef809ef809ef6956b7523297a4a7bded6cdc0739f97ca388ae17811bd842298c5c3926478d1bd7a6327bded955e488a118de29745e7799ab9864d7163275e0881e267fa1181e4484e028ba057161a81dea9b63b902058066e6aa1d859ea6cda88ae178ae568b9f07a5e47f9d59025f8c61d8c64a949638ae1776a118c60284e029aa477822975e268060b7bded89629709ba7be11901ff88a117a63278e71901f37fa116cde77eddb8ae08a2e415f59f775ff739e192617739d884e028963b7fa119261788a11751bd715d56fd9c865e77b1d5775a884e026da147a5ba901f38adf07e1d58660b60e23721ba7c9e7919ea739f981e2f84e0b7e22079a4178dcf84e028660ba462069dab739d29020581e447b2358ba05889f97fa117ee2096dea8adc072dd881e44709ba75e2075e269aa4788a179262088a177fa116b6269da3b8058784e0293e298c6027fa117be147fa117fa11811de9020584e027fa117fa117fa117fa117fa117fa117fa11a46a7)]
lemma valid10 : batch10.all check = true := by decide +kernel

def batch15 : List Data := [
  (6,(-3,0),(0,0),18,0x7d1fa84a128021284a24856217de00801f4802007e9f18922a832037e9f48320077ddf80200801fd7f5ee81a12802008020080200819fa7e9e57f5e8789f1826007c60681a037c6037f5fa7de0380200771ee7d1ee849f4801ee80e0c80e038aa277ddfa7a1fa802097d1f480e0681a0f609a67edf6805f986623769d887211841f6812028722384e117ca0b84dff8ea4a81e057e1fc8360b835f3746027e1f37ee057d60e85a1481e08769f987dff78ded7ee0285a0b7ee08805db8120285a1d7c9f3805d27ca0281e057edf67e1f385a147fa0b82a177f9e7811f07e1ff7b1f97be028a20b7b20278df37c9f97edff90e11805f97edf37fa0e7ee1788a08812027edf6812268f6357e1ff83608871f98420b8420578dfc7d5fc87dff8de32805f97e1f38060b7edf98060b81e087e1f6806207fa08806058962081dff81e087ee0881e0881e087e1fc9325c805f981e0881e0881e0881e0881e0881e0881e087ca147c21380a138520780a16761f57e5f87e5fb7c1e37d9ec73dd17c1ec7ce01815fb822017c1fb8220d7a9ec7f1e9761fe845e37d9e680a1f822017e5f88160a7fe0770dcb89a287da077c20a7f1fe839ef86a167b6017c1e67e5fb76dec7ce01822077d9ef7c1ef7e5f87cdf5719b67e5fb822047e6017fe0776de0816047fdfb7a9ef82201785da786017cdfb876198220d815fb821f57a9ec7e5f88be01755e0791f279dcb7fe0483a1f809ec7c1e67da137e5fb7cdec815fe7d9fb8220d822047cdfe7f1fe8220180a1982dfb7e5fb7b5ef7fe047a9ec809f57fdfe8160d779f582201821fb809f2761f5815e081601845fb809e96f5ef7fe078160d821ce7fdfb7a9ef7f1fe82e047f1da70dcb822017cdec852077f2077f210845fb8160a78601815e97fdfb76de07fdf5816077fdf57e5f88220a815da67db97fe077f2017e6017e5f8815f87e5f87e5f883a107f1fe7fe077e5f87e5f87e5f87e5f87e5f87e5f87e5f8881c8),
  (7,(-1,1),(1,-1),54,0x8322a8da128da24a41dc8e5e28b61b8863c802008869f74dfa71dd071dfa7ae0069a4b8020083e187f62a7598b802008020080200802007ea0c8fe6c7f60371da0765df6edaca962493a1e7f5ee7f5f1531e5885d07d2336999d741d09824e7dd6792e398e60068dc48fe2a71dbb7c5d62aab46ddb67f213689777e631695836d1bf97e3476d8c7fdf8875b97e5fed6e348d6198e1f892a257c1fe8d6e28b243731f59060da56467b5e9899fe545566ae617b5e98760a88201942b573e227fd8f8ee1684652a49f87f21382dd78b243a56468f9d48e201791cb671e988e0185e04822077c1a76ea4f94e558fa0d8ee019f5bf7f2138461398a6a89a10725b397e346ddb68452c9599285e047b5fe7fdc891ee2a9270905f26ddb654556a3dc57b6078ee4f749c895a4f749c87b5e976e13aa9fb73e46731cb965e992a257c1f885dd47b5e97c1f897e34e46467f2137b5e97b5e97b5e97b5e97b5e97b5e97b5e9912cd9e62f81dff7a5fc93e958425988a2372de77fa538962654e3585a177e2268d20b7a5fc57190751bd811d584e508c6384a57b6fe0b7699082a9884e179264a811ed6aa6e81dcf829de93241685cc932508ae0881e026fded72de757e266859c7f9fc87247931e78420896223295cc72de76e5fc6d9db811ed69e1793df98d2355f61a7a5fc8a226abeaa90e176a990751bd8d20b84e025adba84e176fe11acab08de1754dff76a1a75d6c6b6266f21d78db1811ed97a3884e1775dcc751bd75dba9aa3e69e0569df68723561a11811ed806086b5f65adba70a2c7edff805a599e8c775ff7fa116799684259901ae715ff686268126b60e41811ed7bded715c3716657d629685cc9264a7bed46aa6e799ed84e17722266614e6e57573a0b9264aabeaa721b18d23569e178ba386a9b18ba3884e17895ed445d53fe53811ed805cc6d9db84e177a62c84e1784e17769d2685cc811ed84e1784e1784e1784e1784e1784e1784e17618a3),
  (8,(1,1),(2,2),54,0x87a06771ca801b86097077deb84a1280e008020087a515fd887ea008ce0c825f48f2728020087a3683251891bb8020080200802008020071e247ba1b8aa396fa03a5a547e9f48fe157660386e4576603a42bd856367121b8da3f7c59d87a2d699af8aa008fe308aa0c8e6547d20c7d200da356809dd7d9e07c1eca0e735e189779bf7e5fe821a488dd18f9ef7560d4cccc70dd494288701d4731c59d22b816438e2048ca34755c87a9e09de3a69631906107a9e06b9c2845bc62a467e5c86897d9127674a3d8b22e7da167f23481643755c88d5ec845dd8463d7f1d77d9e38820a8be527b6259ba4397e468161f88e3a5a5b07d9e07b62277a1c809fb58db37e5fe809dd85d985812f7aa0a779cb7c2646715c785c87aa19809dd696316d1627e60a8520792a13779da92a137a9e091e1973d74875c87da0a76198701d4845dd8f9fb7a9e0845dd70dc843c967d9e07a9e07a9e07a9e07a9e07a9e07a9e07a9e0ada2b91a1d94a23781f690dd584ddb84df68f62c8665f745f692674a0aa17fa35721fc781f687e387edbd76a0b79a149cdf06fe506fde16cd7269e14781ea7fa2382a20a82d15f58d81dd288a4181e024ed906559c8adf384e238f62c9aa3596df375e028064178e417be2382a08b37348f62c6cda29022c82a208a268769fc829f687256781f68f67796dcf90e3e8a1c97edbd721fc769d28ae3885a20655d287e2fabe9596e98805ed7816681e56962779a9e1829ea8664185a208d238715bd865f09263590de1751a87bdc3829ea829ea7762f829ff8ae3872e1479a3280614859f682a1d72ded889e484ddb60de7775c6745e772de1a5e5082a2084dde8ae657d5cc85a2f81e027fa237a668a82d17bdf985a206fdd893e6e7ede17b2027fa2396dcf69220829f68a2686d9ed88a266d9ed85a206e5e791a92c9f4682a207b1f69022c85a2070a0585a2085a2082a2c81e0282a2085a2085a2085a2085a2085a2085a2085a203c20b),
  (9,(-1,1),(1,-1),18,0x8020681a0c7a1f4892247f609802098361d80200781f9775d57d5db80e097cdfb7bdf0802007edf98361d7edea8020080200802008320680a0a7c60f849f180de57d1eb83e0987e178321282df5802037ddca84df375df083dfa7c9f081214801f783a198360580df7846077e9e57fdfb651a682df37fdf084de28521d7b9ef7bdf48060f83e0d826018720980dfb8c64b7f20b85a067d60c7ea0474def836127ddec809f981e1b7f9fd861f87cdf3769e57e1f17d603815fc856347ee157e1df7ddfb8262585a067e6088520b8361281e1b81a048360683e0478df48020183e077fe088660c795ec7f2117d5f47f2058523b7fe1481a0d7c1fc7ba107ca098060f82df38adfd8721880e017cdf97cdf974e25822208760b7fded815f382a2780a058421b7a9de7ee0c7a9de7f9fd7e9f5836007a5df7d5e88121b7ee067f9fa815f37f9fd7f9fa8060f8de577fe027f9fd7f9fd7f9fd7f9fd7f9fd7f9fd7f9fd72de286a158220980e0b7b20779df47fe00811f57adfc83619791d386e0e7b1f2826147f5ff7e1e07cdee845fa74dff876097f9fb7d205841fe772087c1f17d60d805fe791e87b1e388a168460c7fdf182a227ce037f6057a9f1811f57bddd805e37f9fe7c5fc82e1280a068761873db5811f57b5fd815fa805fe7f1e584a1d82e187a5e97f5ff882188360d84a057e9f07cdee826147d60d7e5e580a03792098721686a0f809fd779f47dde17960b85e2a7b9e781df889a248220f82df77cdee7fe0380a06779f180e057c5fc78df881df87ddff755eb7e5e57e9fc811fb7d1f980e0b7b9ff7e6068420479df48f226811fb79df77d60a7b1c5805ec7e9f382227791f1811ef7fdf18061375603791e87f6028220f77202869e8839f77e6007d60d7ee0d8561a82e187f1e585a22815f485a2280a0381a0b7d9f16e9c1805fe835f5815fa80a037ee0d80a0380a037f1e87fdf1805fe80a0380a0380a0380a0380a0380a0380a0393618),
  (10,(0,2),(0,1),54,0x7ea06802127ba36892488e6217de1b789fd802006f9fd802277add078a03861f7651f18020071dbe742187c5c1802008020080200802007360377200789df8aa428861580de2976518620383e097f5fa795e58f245765eb825d37d1eb83e4e921f780e158322d7add68020f83ddf855fa531707f1c27c1fb899ef7b5da8ca0d82ddd852138a5ce8a61f8b21f76e018e27f839f886a1686a1f7b5d47f25e7f2107da1391e7385225815f588e0182db3659d4815f588e049963a6d25561171719f579e227aa288223a7c1fb7b5e37f21085225935fb8b23a7a9f2815e383a0d82e107860a791f276def8223491222852289a20a7c1fb762047aa1c7b5d46f5da852137f1c29ea2b9060a82e107f1d48ee1c61de07fe2b8b2347f1c282db397e197a9f87c2137cdd4852257cdd4815f573e04936586e9ef821fb97e0786a1f821fb85204815f5821fb852138e25b7c1fb815f5815f5815f5815f5815f5815f5815f57e61388a4782a297d5f07be148720e8060e7ca08752087ca11679fc8ae1d75e2c829ed7d5f0805d5811f0865ff75dfc769ed859ae775d28961d7a6297ee0b8123e842056fdf684e267eded7d6237b1ed66df3751bd895ff805b47ca08739e47d5e1775f97820e88a1a7e2058723b721817ca08781e7799e184205685f9896117e2056b5ea7d5f088a237d64d8421481dde811f0829ed75dae7b1db7ee0b709ea7525390e4a631b4949ab8ad96871b78f5ed94a238420588a357ee0b78df6811f0919ed94a4d7a5ba835d885a0e7b1f38420575de1871c67b1db6ce0578de18a1d86fe267c9f3751d8859e48720e8a1f37b1d85ddc9721d8661f6842058a1fc8f5e4691d27099f7b1ed8123e619d56fdf67c9ea7ee0b72ded8f5db955de769db8123e7d64d799db7e205685f98362c7b1db8362c7ee0b8c5fc66da56d99c8420583608799e17ee0b7b1fc7ee0b7ee0b829ea7b1ed842057ee0b7ee0b7ee0b7ee0b7ee0b7ee0b7ee0b8f5ff)]
lemma valid15 : batch15.all check = true := by decide +kernel

def batch20 : List Data := [
  (11,(-1,-1),(1,1),54,0x819e87ba0089224771b8885fa826007ddfd8020074dd98ce0984a21855c77f60f8ce09802008920f801d08e6308020080200802008020086e0c801ee7c60f879f47c5d08aa157360c8563383df47e9eb825dc86e0f7dde286dee86e0f801fd86e2d8260c7c5f1831d97c60980e0680203ad25a7fa02805ff7edff661ab87df98c62c7a5ff8a21d75dcc7d61784e20685b77b238769fc7d62982a29781cc799f07bde1685d875dff806027bdfc9261a811e4806027b22970a11715b18c6119262f889ed811f0841ea805ff87e0e799f075dff7ee4a769fc9321480614835f97f9ff8d20b841ea805d8781c67e226751f6721f0805ff811f07b2389923b94a2f7a5ff7fa028062f7ca237f9ff84214919f96f20b75dfc85a0e7fa029261a6e6027b1f07ee118421d7ee118421d806027c9d579a2f7a5db7d5f372e027d62981e1782a1a8060281e177a63563db7805ff8060280602806028060280602806028060271608785dd82dd780a01761d77c2168520d851c8869e082e19851e079dd47319b8461f80a018a60486a108160a7f1f56ae13851928b1fb8a63a73dc87fdfe809fe7fe01839dd9a2558762273dd485e018464082e437b5e080a43851c88e1ec88de6815f27f1da8821c7e5e97e5fb97e49851c8845f582dd77fe018d5fe8461682e0d8b20180a017cdef6dde67c20a7c1dd86a108461f92a3d8a6017fdfe852048160d749bf899bc79e3192a7f7fe1f785e67b5fb7fe01785ef7fdfe839ef86a107ce016c5fb7d9e37f2196d1ec7fe017fe018a6347c1f28a601815b688df888246852257ce0785204851c87c216786198b20a8a61c8b1f88e2107fe017f2107a995761e67ce0d85e01809fe7fdd1839dd7f1ec7fdfe845f28a5e67920781601809fe6dde691e1f82e0d8d5fe7c1e3815ef7c1e37fdfe83a2b8a5b09ea767fe01809f582dd77fdfe7d9e67fdfe7fdfe80a0485dcb7fe017fdfe7fdfe7fdfe7fdfe7fdfe7fdfe7fdfe97e2e),
  (12,(-3,-1),(0,-2),54,0x81a0c8920077200922249161e795dc765f7802006456792ddf8a9e580e5786e036a5f180200741d3741ee8b672802008020080200771ee6a5b8651b877dfd87a2a7c6728aa5d7de186edc77961e7e9eb8267e7f62d6d5827de5a95e3f6b1e58b60973612826218c26971dd980e18831f75c25a9323881ded9e6297e25f9ce3b87e207edbd9aa71986568f6657edf6a2de181196601de7d59f811c98d244751c08c64784dea87dbd84de475e3e7d5d285a2089608841c38d1ff78d51836058de475a1c36d9a26020278ddb6e5ea751c087dbd745fc8d26e7223296e2c7d5f37e21d6aa0b7f9cc90e62709fc7e1ae6d9e48116081ded721d87818478235751b77edbd93238a46c59c1ab799f98a1f0589b17b15184dc67e2209c24a7d5d2925c07c9de71605812417a5bd8124184de491a3b8ba238c63b865e7895f678db1865f97b22c84de4865f9835ababde181ded84e1a84e1a84e1a84e1a84de484de484e1a9e63273e0d82e61821e398a1f80a34809f57f26a719c273de37c234695ec8c9f573db9791d17b63a8b240816286a1a197e678ca22882019f68270d747b5e66d1c87e61364255821a18ee46785e08164370d7a82d9b8160a6119b7f26a95ab28769a7b5e0731bc5f9ce79e07756075d61f7f26a9ae138764f7e61376e0a6adb079e196a1ef791d1665d782e2e701ec98a738b24073db9641e3786437b61c851b664db36ba497321082dad8b23d73d957ce167ce6d876256f5d776df87aa318b2407ce1f755d18fa13a4a438e1ce94e018762567daa8e222786438be04755b06a1aa671e382e0d7c1c88827c80a3467d7d92a1c6f5ce779d47f2a07e6138e2286d2318c9ce7fdc581643641b65bd3b64255851f276df88a5e685e829424973dc56d1c882e2e73dcb79e1976e0a7f1bf85e437f1bf7b61c6e9c573e2856a3a7e6138ca198764f7b5e6851d47b61c7b61c7c1fe816437e5dd7b5e67b5e67b5e67b5e67b61c7b5e67b5e64fd62),
  (13,(-2,0),(-1,0),54,0x789fa84a128da12772247f5f1802097ae09802006b1e592ddf91609735eb7ddcd6ede8802007adf771e098fe0680200802008020080200711dc74de587a45855d987a2183e0386e577a206826037e9fd826127f5f7765ca795ee861dc81a128d9c17ea1b8262180e0f83e33879fd85609771b87edf97d5f690e2067a298d1ab8c5d887e17a16298ae1788a2f835db87e5f8a20b88a4a81df07819c6fe057761a87e0882a298c629829ff8a2866fd8178205829ff81de78ae1a625ea7a605949db7760b66dcf8424a7d5f67e2177761a8c62988a208f61478dd87759c7fa058060b7a61481e0275e08752058060884211739c37d5f67fa298a226781d2751a587e177edf9a46478ea0e8060b75dd57edb17d6058722084e297edf96fd81902237c9f97ca178ea027a5ea8ea02829ff842059fe3e8c61781df08ba1181df0842028f623829ff8420287e178c6717d5f6829ff829ff829ff829ff829ff829ff829ff8c6208ca9d8522b7fdf5822317e5fe7e5fe761f573dd47ce076e9bf69622761ec785f87fdf5791e088de673df270dc58a68b64165761a794216611aa7da018160782e0a719f2989d77f23473e28785e97c1d482de37ce25809e3761f5785e3876018222879df2785f27c1fe7e622785a1761f576db97e61082e0a749ef7aa017e61070ddd7fdf568a289067f86a3d9421088de6785f87cde373dd77da01731658225e8225b611e3779da965f56adcb6f6289122582e0a7aa3a7da0185e1f88de67cde980a22791ef82dd78762879dc282e0a755e979dd173dd7779e077a0189a0d8464f809fb755fe761da7e5fe80a167c1ef7cdb370dd48ca3d82e0a809d75b18f7f1fb82231785e9816075bdb9719f27e5f27da01719b083a0486a017cde0816079067f6f5b07e610749ef719fe85e16719fe7da017c1fb5b1b3719b382e0a85e077e6107da0170ddd7da017da01851fe785e982e0a7da017da017da017da017da017da017da01785bc),
  (14,(-1,1),(1,2),54,0x831f47b9ee801ee609a67a1eb7ddf7819e28020088618771fa7f6187d1fa81a12801f1802007f5f47adfd832008020080200802008020080dfa825f783dfa7661583e1580e067a1f77addf7d1f781a0c7ba2478a1886218802127f5fd789eb795ee7c5df7ea0083e0c801f483e1580e0cbf2b485e13809fb77a138b210786048520a809f87cde07f20d7b5f2791ef6597a83a01822047d9fb8221385dfb815fe822137b6197c1e6816078460a80a1f89a13816077fe048760d761fb851d473dda7e5fe7cdfb701e0809fb7b5f5815fe7c1e685e0476df27cdf28ca467ce047e5fe7cdef725e086a40869f585e2280a0d83a13809fb7f1e97f1e6869dd7a9fe809f885e13761fe7c1ef7e5fe85e137ce1c8a5ce7b5da7b5f585e1380a1f815f583a017e5d483a01809ef83a018160783a16785e38520a8221f85e077d9fb7fdfb7e5fb816077fdfb809f861168809fb816078160781607816078160781607816079722e745c07bdfc81e02902268de207bdf37c9ff8961a811f6872177fa147ca117e1ed81e0284e267ee027b2088c60e841e481235829f6775de8360e7edf97a5ed7fa0584211751f07ede47b1f67fa0878dd87e1ea87211902327c9ff75dff7fa05805f08360e7d60880605799f39aa867c9ff8120282a057fa057a5f97bded7e1e181dfc81e0281e117f9e17f9f97fa1d7ee027e1ed835e48421a7edf97e1f3805e78121482a1792617865f09022c8d22c84e087fa057d5ff7edf97d6087ee0288a1a84e178ea1487e0e8360e8d2177fa05811f38de2976a1a7a5fc81df385a1781dcc835fc84dfc8121a8de207edcf7f9f37f9ed81dea7c9ed7fa058121788a3e889ff84df07fa087a5ed8a202842118360e7edf9805f67d61a85a26841ff7a5ed7f9e1799db7e1e17a5f97c9ff7fa117c9ff7edf97c9ea81e23a826b7fa057a60882a057edf981e057edf97edf982a0e722087fa057edf97edf97edf97edf97edf97edf97edf9649f6),
  (15,(-1,0),(1,0),6,0x809fe7f9fc7fa027d1f47f5ff7f1fd7edf780200821f783e0f806038160181603825fe8020080e017fdf77fe0c8020080200802007f1fe812007edf37f9ff80e0b80a037f6057b5f17e1f680e0780a038360e7e60182dfe80e0480a0a7d9f28020b7d1f77e60181e0b7ddf781a09806058921e80e0b805fe81e107f1f182211806027d5f57de017fe037e20580dff795e17f1fd7e9fa7f5fc80a04835f77f5f680e06811ff7cdf180a037da00836118320381207805ff7edfe805ee80dff8121180dfd7fdf17d9fe80dfc7e9fd7f5f67cdf17d9fc7e5fe8060482e047f2017e5fd7f5fc7f5fe83e027f9f97ddfc7e9fd7e9f3805fe7f9f97f1f481a0481a077d5f580e0b7de137ea027f5ff81e0581603805ed7c9ec7d60381e0d84e117d1f5811ff7d9f380a067f5fc80a0680a03802037bdfc82e03826087d9f97edfe802007e60380a03802007ddf978ddd8060480a0980a0980a0380a0380a0380a0380a0980df67b9f17f1ff81e03809f380e027edfc81203815fe7ddf985a0d7edf083a087f5fa80e0183a1480e0a80608825fb7c5f58520d80a0180210852007f9fd7f5f57fe02819fe8120f7ea007fdfe82e0b7e9fa7fdfd7f601812098120381e0b80e0d80a00805fc7d5fc802007d5fa86e1f8120382607816027fdfc82a077e9fb7ddf88460580e017d9f67cdef7d9f98020880e0a7f5fa7ddf98360f7f9fd839ff7d1f07d9f582a0181a007f60f81dfb7e5f47fa037f6047d1f27f1f97f60380e0a806057e9f682a03806057fdfc82e007f604805fd82e078360f82a04822057ea077ddf5811ff815fe8120c80e027c1fc81a0383605805f681a0d7fe0280a07811fd821fd809ff82e0b7e5f3825ed819fe816047f1f983a0281a1280a0b81e007f5f57b5ef7fe087ddf882a077f9fa80e047f9fa7f9fd801fd85207862157fdfc80609816027f9fd81dfd7f9fd7f9fd8120082e0b7fdfc7f9f77f9f77f9fd7f9f77f9fd7f9fd7f9f77d60c)]
lemma valid20 : batch20.all check = true := by decide +kernel

end WindCert
open WindCert

theorem OMA.solution : OMA.R_mo_495980_R2.H1 := by
  intro k h₁ h₂
  have g : Goal k := by
    interval_cases k
    · exact checks _ valid0 (-9) (by decide)
    · exact checks _ valid0 (-8) (by decide)
    · exact checks _ valid0 (-7) (by decide)
    · exact checks _ valid0 (-6) (by decide)
    · exact checks _ valid0 (-5) (by decide)
    · exact checks _ valid5 (-4) (by decide)
    · exact checks _ valid5 (-3) (by decide)
    · exact checks _ valid5 (-2) (by decide)
    · exact checks _ valid5 (-1) (by decide)
    · exact checks _ valid5 (0) (by decide)
    · exact checks _ valid10 (1) (by decide)
    · exact checks _ valid10 (2) (by decide)
    · exact checks _ valid10 (3) (by decide)
    · exact checks _ valid10 (4) (by decide)
    · exact checks _ valid10 (5) (by decide)
    · exact checks _ valid15 (6) (by decide)
    · exact checks _ valid15 (7) (by decide)
    · exact checks _ valid15 (8) (by decide)
    · exact checks _ valid15 (9) (by decide)
    · exact checks _ valid15 (10) (by decide)
    · exact checks _ valid20 (11) (by decide)
    · exact checks _ valid20 (12) (by decide)
    · exact checks _ valid20 (13) (by decide)
    · exact checks _ valid20 (14) (by decide)
    · exact checks _ valid20 (15) (by decide)
  obtain ⟨a,b,hs,he⟩ := g
  exact ⟨a,b,avoid a b hs,he⟩
