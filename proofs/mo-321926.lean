import OMAStatements.S_mo_321926
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_321926

namespace OMA.P_mo_321926

abbrev K := QuadraticAlgebra Rat (-3) 0

instance : Fact (∀ r : Rat, r ^ 2 ≠ -3 + 0 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

def e (x : QSqrtNeg3) : K := ⟨x.re, x.im⟩

theorem ei : Function.Injective e := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases h
  rfl

@[simp] theorem ee {x y} : e x = e y ↔ x = y := ei.eq_iff
@[simp] theorem ez : e kZero = 0 := rfl
@[simp] theorem eo : e kOne = 1 := rfl
@[simp] theorem er (q : Rat) : e (kOfRat q) = (q : K) := rfl
@[simp] theorem ea (x y) : e (kAdd x y) = e x + e y := rfl
@[simp] theorem en (x) : e (kNeg x) = -e x := rfl
@[simp] theorem es (x y) : e (kSub x y) = e x - e y := rfl
@[simp] theorem eMul (x y) : e (kMul x y) = e x * e y := by
  ext <;> simp [e, kMul] <;> ring
@[simp] theorem ev (x) : e (kInv x) = (e x)⁻¹ := by
  ext <;> simp [e, kInv, kNorm, QuadraticAlgebra.inv_def, QuadraticAlgebra.norm_def,
    div_eq_mul_inv, pow_two] <;> ring
@[simp] theorem ed (x y) : e (kDiv x y) = e x / e y := by
  simp [kDiv, div_eq_mul_inv]
theorem ep (x y : QSqrtNeg3) :
    x = y ↔ x.re = y.re ∧ x.im = y.im := by
  cases x; cases y; simp
theorem pair {x y z w : QSqrtNeg3} :
    (x, y) = (z, w) ↔ e x = e z ∧ e y = e w := by simp

def m (a b : Int) := kAdd (kOfRat a) (kMul (kOfRat b) kOmega)
def c (a b : Int) : QSqrtNeg3 := ⟨a,b⟩

theorem mm (a b d f : Int) : kMul (m a b) (m d f) = m (a*d-b*f) (a*f+b*d-b*f) := by
  rw [ep]; push_cast [m, kAdd, kMul, kOmega, kOfRat]; constructor <;> ring
theorem cc (a b d f : Int) : kMul (c a b) (c d f) = c (a*d-3*b*f) (a*f+b*d) := by
  rw [ep]; push_cast [c, kMul]; constructor <;> ring
theorem cm (a b : Int) : c a b = m (a+b) (2*b) := by
  rw [ep]; push_cast [c, m, kAdd, kMul, kOmega, kOfRat]; constructor <;> ring
theorem mshift (a b : Int) : kSub (m a b) kOmega = m a (b-1) := by
  rw [ep]; push_cast [m, kAdd, kMul, kOmega, kOfRat, kSub]; constructor <;> ring
theorem mNorm (a b : Int) :
    (e (m a b)).norm = ((a*a-a*b+b*b : Int) : Rat) := by
  push_cast [QuadraticAlgebra.norm_def, e, m, kAdd, kMul, kOfRat, kOmega]
  ring
theorem cNorm (a b : Int) : (e (c a b)).norm = ((a*a+3*b*b : Int) : Rat) := by
  push_cast [QuadraticAlgebra.norm_def, e, c]
  ring
theorem normOne {x y : QSqrtNeg3} {A B : Int}
    (hx : (e x).norm = A) (hy : (e y).norm = B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : kMul x y = kOne) : A = 1 := by
  have q := congrArg (fun z => (e z).norm) h
  simp only [eMul, eo, map_mul, QuadraticAlgebra.norm_one, hx, hy] at q
  have hAB : A * B = 1 := by exact_mod_cast q
  exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hAB).elim And.left (fun h => by omega)
theorem maxUnit (a b : Int) (h : a*a-a*b+b*b = 1) :
    m a b = kOne ∨ m a b = kNeg kOne ∨ m a b = kOmega ∨ m a b = kNeg kOmega ∨
    m a b = kMul kOmega kOmega ∨ m a b = kNeg (kMul kOmega kOmega) := by
  have ha : 3*(a*a) ≤ 4 := by nlinarith [sq_nonneg (2*b-a)]
  have hb : 3*(b*b) ≤ 4 := by nlinarith [sq_nonneg (2*a-b)]
  have ha' : a^2 ≤ (1 : Int)^2 := by rw [pow_two]; omega
  have hb' : b^2 ≤ (1 : Int)^2 := by rw [pow_two]; omega
  have ha₁ : a ≤ 1 := le_of_sq_le_sq ha' (by decide +kernel)
  have ha₂ : -1 ≤ a := by
    have : -a ≤ 1 := le_of_sq_le_sq (by simpa using ha') (by decide +kernel)
    omega
  have hb₁ : b ≤ 1 := le_of_sq_le_sq hb' (by decide +kernel)
  have hb₂ : -1 ≤ b := by
    have : -b ≤ 1 := le_of_sq_le_sq (by simpa using hb') (by decide +kernel)
    omega
  interval_cases a <;> interval_cases b <;> first | decide +kernel | norm_num at h

theorem condUnit (a b : Int) (h : a*a+3*b*b = 1) :
    c a b = kOne ∨ c a b = kNeg kOne := by
  have hb₀ : 0 ≤ b*b := mul_self_nonneg _
  have hb₁ : 3*(b*b) ≤ 1 := by nlinarith [sq_nonneg a]
  have hb : b*b = 0 := by omega
  have : b = 0 := mul_self_eq_zero.mp hb
  subst b
  have ha : a*a = 1 := by linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

theorem translate {u y a b : K} (hu : u ≠ 0) (h : y*y = u*(u*u+a*u+b)) :
    let U := u+a+b/u
    let Y := y*((u*u-b)/(u*u))
    Y*Y = U*(U*U-2*a*U+(a*a-4*b)) := by
  dsimp
  calc
    _ = (y*y)*((u*u-b)/(u*u))^2 := by ring
    _ = _ := by rw [h]; field_simp; ring

theorem omegaSq : e kOmega * e kOmega = -(e kOmega + 1) := by
  have h : kMul kOmega kOmega = kNeg (kAdd kOmega kOne) := by decide +kernel
  simpa only [eMul, en, ea, eo] using congrArg e h

theorem omegaCube : (e kOmega)^3 = 1 := by
  have h : kMul (kMul kOmega kOmega) kOmega = kOne := by decide +kernel
  simpa only [eMul, eo, pow_succ, pow_two, pow_zero, one_mul] using congrArg e h

theorem compose (u y : K) (hu : u ≠ 0) (hy : y ≠ 0)
    (h : y*y = u*(u*u-3*u+3)) :
    let U := u-3+3/u
    let Y := y*((u*u-3)/(u*u))
    let X := (U*U+6*U-3)/(4*U)-1
    let t := (3*((u-1)*(u-1)))/(2*y)
    X = t*t-(u-1)-(u-1) ∧ Y*(U*U+3)/(8*(U*U)) = t*((u-1)-(t*t-(u-1)-(u-1)))-y := by
  have hU : u-3+3/u = y^2/u^2 := by
    field_simp
    linear_combination -h
  dsimp
  simp only [hU]
  constructor
  · apply mul_left_cancel₀ (a := 4*u^2*y^2) (by simp [hu, hy])
    calc
      _ = y^4+2*u^2*y^2-3*u^4 := by field_simp <;> ring
      _ = 9*u^2*(u-1)^4-8*u^2*y^2*(u-1) := by
        linear_combination (9*u^3-9*u^2+3*u+y^2)*h
      _ = _ := by field_simp <;> ring
  · apply mul_left_cancel₀ (a := 8*u^2*y^3) (by simp [hu, hy])
    calc
      _ = (u^2-3)*(y^4+3*u^4) := by field_simp <;> ring
      _ = 36*u^2*(u-1)^3*y^2-27*u^2*(u-1)^6-8*u^2*y^4 := by
        linear_combination (-27*u^5+81*u^4-84*u^3+45*u^2-9*u+y^2*(9*u^2-3))*h
      _ = _ := by field_simp <;> ring

theorem formCases (D : Int) (hD : -28 ≤ D) (f : ReducedForm D) :
    1 ≤ f.a ∧ f.a ≤ 3 := by
  have h₁ := mul_nonneg (show 0 ≤ f.a-f.b by linarith [f.hhigh])
    (show 0 ≤ f.a+f.b by linarith [f.hlow])
  have h₂ := mul_nonneg f.ha.le (show 0 ≤ f.c-f.a by linarith [f.hac])
  have h₃ : 3*(f.a*f.a) ≤ 28 := by nlinarith [f.hdisc]
  have h₄ : f.a^2 ≤ (3 : Int)^2 := by rw [pow_two]; omega
  exact ⟨by have := f.ha; omega, le_of_sq_le_sq h₄ (by decide +kernel)⟩

end OMA.P_mo_321926

open OMA.P_mo_321926

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_321926.main := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨by decide +kernel, ?_, ⟨by unfold onCurve; decide +kernel, by unfold onCurve; decide +kernel, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro x h
    apply ei
    simpa using mul_inv_cancel₀ (show e x ≠ 0 by simpa only [ez] using (mt (fun h => ei h) h : e x ≠ e kZero))
  · intro x
    constructor
    · intro h
      have h' := h kOne (show inMaxOrder kOne from ⟨1, 0, by decide +kernel⟩)
      rwa [show kMul x kOne = x by apply ei; simp] at h'
    · rintro ⟨a,b,rfl⟩ _ ⟨d,f,rfl⟩
      exact ⟨_, _, mm a b d f⟩
  · intro x
    constructor
    · intro h
      have h' := h kOne (show inCond2Order kOne from ⟨1, 0, by decide +kernel⟩)
      rwa [show kMul x kOne = x by apply ei; simp] at h'
    · rintro ⟨a,b,rfl⟩ _ ⟨d,f,rfl⟩
      exact ⟨_, _, cc a b d f⟩
  · rintro _ ⟨a,b,rfl⟩
    exact ⟨_, _, cm a b⟩
  · rintro ⟨a,b,h⟩
    have hb := congrArg QSqrtNeg3.im h
    change (1 : Rat)/2 = (b : Rat) at hb
    have : (2 : Rat) * b = 1 := by linarith
    have : (2 : Int)*b = 1 := by exact_mod_cast this
    omega
  · rintro _ ⟨a,b,rfl⟩
    change inCond2Order (m a b) ∨ inCond2Order (kSub (m a b) kOmega)
    rw [mshift]
    rcases (show b = 2*(b/2) ∨ b-1 = 2*(b/2) by omega) with h | h
    · left
      refine ⟨a-b/2, b/2, ?_⟩
      change _ = c (a-b/2) (b/2)
      rw [cm]
      congr 1 <;> omega
    · right
      refine ⟨a-b/2, b/2, ?_⟩
      change _ = c (a-b/2) (b/2)
      rw [cm]
      congr 1 <;> omega
  · intro x
    constructor
    · rintro ⟨⟨a,b,rfl⟩, _, ⟨d,f,rfl⟩, h⟩
      apply maxUnit
      exact normOne (mNorm a b) (mNorm d f) (by nlinarith [sq_nonneg (2*a-b), sq_nonneg b])
        (by nlinarith [sq_nonneg (2*d-f), sq_nonneg f]) h
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨1,0,by decide +kernel⟩, kOne, ⟨1,0,by decide +kernel⟩, by decide +kernel⟩
      · exact ⟨⟨-1,0,by decide +kernel⟩, kNeg kOne, ⟨-1,0,by decide +kernel⟩, by decide +kernel⟩
      · exact ⟨⟨0,1,by decide +kernel⟩, kMul kOmega kOmega, ⟨-1,-1,by decide +kernel⟩, by decide +kernel⟩
      · exact ⟨⟨0,-1,by decide +kernel⟩, kNeg (kMul kOmega kOmega), ⟨1,1,by decide +kernel⟩, by decide +kernel⟩
      · exact ⟨⟨-1,-1,by decide +kernel⟩, kOmega, ⟨0,1,by decide +kernel⟩, by decide +kernel⟩
      · exact ⟨⟨1,1,by decide +kernel⟩, kNeg kOmega, ⟨0,-1,by decide +kernel⟩, by decide +kernel⟩
  · intro x
    constructor
    · rintro ⟨⟨a,b,rfl⟩, _, ⟨d,f,rfl⟩, h⟩
      exact condUnit a b (normOne (cNorm a b) (cNorm d f)
        (by nlinarith [sq_nonneg a, sq_nonneg b]) (by nlinarith [sq_nonneg d, sq_nonneg f]) h)
    · rintro (rfl | rfl)
      · exact ⟨⟨1,0,by decide +kernel⟩, kOne, ⟨1,0,by decide +kernel⟩, by decide +kernel⟩
      · exact ⟨⟨-1,0,by decide +kernel⟩, kNeg kOne, ⟨-1,0,by decide +kernel⟩, by decide +kernel⟩
  · intro x y h
    constructor
    · simp only [onCurve, omegaActCoords, ← ee, eMul, ea, er] at h ⊢
      norm_num [curveMax] at h ⊢
      rw [h]
      linear_combination - (e x)^3 * omegaCube
    · by_cases hx : x = kZero
      · subst x
        have hz : kMul kOmega kZero = kZero := by decide +kernel
        simp only [omegaActCoords, Prod.fst, Prod.snd, hz]
        simp only [ecAddRaw, ecAddSlope, if_pos rfl]
        rw [pair]
        simp [curveMax, show kMul (kMul kOmega kOmega) kZero = kZero by decide +kernel]
      · have hne : x ≠ kMul kOmega x := by
          intro he
          have h' : e x = e kOmega * e x := by simpa only [eMul] using congrArg e he
          have hh : e x ≠ 0 := by simpa only [ez] using (mt (fun h => ei h) hx : e x ≠ e kZero)
          have ho : e kOmega ≠ 1 := by simpa only [eo] using (mt (fun h => ei h) (show kOmega ≠ kOne by decide +kernel) : e kOmega ≠ e kOne)
          exact ho (mul_right_cancel₀ hh (by simpa using h'.symm))
        simp only [omegaActCoords, Prod.fst, Prod.snd]
        simp only [ecAddRaw, ecAddSlope, if_neg hne, pair, eMul, es, ed, en]
        simp only [sub_self, zero_div, zero_mul, zero_sub, and_true]
        linear_combination -e x * omegaSq
  · intro x y h hu
    simp only [onCurve, ← ee, twoIsogCoords, ea, eo, eMul, es, ed, er] at h ⊢
    norm_num [curveMax, curveCond2] at h ⊢
    have hu' : e x + 1 ≠ 0 := by simpa only [ea, eo, ez] using (mt (fun h => ei h) hu : e (kAdd x kOne) ≠ e kZero)
    have ht := translate (u := e x+1) (y := e y) (a := -3) (b := 3) hu' (by linear_combination h)
    dsimp at ht
    convert ht using 1 <;> ring
  · intro x y h hu
    simp only [onCurve, ← ee, dualTwoIsogCoords, ea, eo, eMul, es, ed, er] at h ⊢
    norm_num [curveMax, curveCond2] at h ⊢
    have hu' : e x - 2 ≠ 0 := by
      simpa only [ez, es, er, Rat.cast_ofNat] using (mt (fun h => ei h) hu : e (kSub x (kOfRat 2)) ≠ e kZero)
    have ht := translate (u := e x-2) (y := e y) (a := 6) (b := -3) hu' (by linear_combination h)
    dsimp at ht
    let u := e x - 2
    let V := (u*u+6*u-3)/(4*u)
    let W := e y*(u*u+3)/(8*(u*u))
    change W*W = (V-1)*(V-1)*(V-1)+1
    change e y*((u*u-(-3))/(u*u)) * (e y*((u*u-(-3))/(u*u))) =
      (u+6+(-3)/u)*((u+6+(-3)/u)*(u+6+(-3)/u)-2*6*(u+6+(-3)/u)+(6*6-4*(-3))) at ht
    have hv : u+6+(-3)/u = 4*V := by dsimp [V]; field_simp [show u ≠ 0 from hu'] <;> ring
    have hw : e y*((u*u-(-3))/(u*u)) = 8*W := by dsimp [W]; field_simp [show u ≠ 0 from hu'] <;> ring
    rw [hv, hw] at ht
    linear_combination (1/64 : K)*ht
  · intro x y h hu hy
    simp only [onCurve, ← ee, ea, eo, eMul, es, ed, er] at h
    norm_num [curveMax] at h
    simp only [twoIsogCoords, dualTwoIsogCoords, ecAddRaw, ecAddSlope, if_pos rfl,
      pair, ea, eo, eMul, es, ed, er]
    norm_num [curveMax]
    have hu' : e x + 1 ≠ 0 := by simpa only [ea, eo, ez] using (mt (fun h => ei h) hu : e (kAdd x kOne) ≠ e kZero)
    have hy' : e y ≠ 0 := by simpa only [ez] using (mt (fun h => ei h) hy : e y ≠ e kZero)
    have ht := compose (e x+1) (e y) hu' hy' (by linear_combination h)
    dsimp at ht
    constructor
    · convert ht.1 using 1 <;> ring
    · convert ht.2 using 1 <;> ring
  · refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    all_goals first
      | exact ⟨⟨_,_,_,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,rfl,rfl,rfl⟩
      | intro F
        have ⟨ha₁,ha₃⟩ := formCases _ (by decide +kernel) F
        obtain ⟨a,b,c,ha,hd,hp,hl,hh,hac,ht⟩ := F
        dsimp at *
        interval_cases a <;> interval_cases b <;> norm_num at hd <;>
          first
          | omega
          | have hc : c = 2 ∨ c = 3 ∨ c = 4 := by omega
            rcases hc with rfl | rfl | rfl <;> first | omega | norm_num at hp
