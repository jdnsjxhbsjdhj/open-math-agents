import OMAStatements.S_mo_457190
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

theorem OMA.solution : type_of% @OMA.S_mo_457190.main := by
  intro a ha
  refine ⟨fun x y hxy => Real.exp_lt_exp.mpr (by nlinarith), fun x y => ?_⟩
  rw [mul_add, Real.exp_add]

namespace OMA.S_mo_457190.Law

variable {I : Type*} {f : I → ℝ → ℝ}

theorem test_iff (hf : ∀ i, StrictMono (f i)) (K : ℝ → ℝ → ℝ) :
    Test f K ↔ ∃ b c, ∀ x y, K x y = f b x * f c y := by
  constructor
  · rintro ⟨hd, hk, b, c, hbc, hu, hv⟩
    refine ⟨b, c, fun x y => mul_left_cancel₀ hd.ne' ?_⟩
    rw [hk, ← hu, ← hv, ← hbc]
    ring
  · rintro ⟨b, c, hk⟩
    have hu (x) : scale (f c) * f b x = u K x := by
      simp only [u, scale, hk]
      ring
    have hv (y) : scale (f b) * f c y = v K y := by
      simp only [v, scale, hk]
      ring
    have hd : scale (f b) * scale (f c) = delta K := by
      unfold delta scale
      rw [← hu, ← hu]
      unfold scale
      ring
    refine ⟨?_, ?_, b, c, hd, hu, hv⟩
    · rw [← hd]
      exact mul_pos (sub_pos.mpr (hf b zero_lt_one)) (sub_pos.mpr (hf c zero_lt_one))
    · intro x y
      rw [hk, ← hd, ← hu, ← hv]
      ring

/-- All common laws, with no continuity or common-image assumption. -/
theorem admits_iff (hf : ∀ i, StrictMono (f i)) (o : I) (F : ℝ → ℝ → ℝ) :
    Admits f F ↔ ∃ i j, F = candidate f o i j ∧
      ∀ a, Test f (fun x y => f a (candidate f o i j x y)) := by
  constructor
  · intro h
    obtain ⟨i, j, hij⟩ := h o
    have he : F = candidate f o i j := by
      funext x y
      unfold candidate
      rw [← hij, Function.leftInverse_invFun (hf o).injective]
    refine ⟨i, j, he, fun a => ?_⟩
    rw [← he, test_iff hf]
    exact h a
  · rintro ⟨i, j, rfl, ht⟩ a
    exact (test_iff hf _).mp (ht a)

theorem exists_iff (hf : ∀ i, StrictMono (f i)) (o : I) :
    (∃ F, Admits f F) ↔ ∃ i j, ∀ a, Test f (fun x y => f a (candidate f o i j x y)) := by
  simp_rw [admits_iff hf o]
  exact ⟨by rintro ⟨_, i, j, _, h⟩; exact ⟨i, j, h⟩,
    by rintro ⟨i, j, h⟩; exact ⟨_, i, j, rfl, h⟩⟩

end OMA.S_mo_457190.Law

/- Parts 2 and 3 of #169117. On positive arguments P is ordinary real power. -/
noncomputable section
open Real Function
namespace OMA.S_mo_457190.Law.Power

def P (p x : ℝ) := if x < 0 then -((-x) ^ p) else x ^ p

variable {x y p q : ℝ}
lemma pp (hx : 0 < x) (p : ℝ) : P p x = x ^ p := if_neg hx.not_gt
lemma pn (hp : 0 < p) (x : ℝ) : P p (-x) = -P p x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [P, h, (neg_pos.mpr h).not_gt]
  · simp [P, h, Real.zero_rpow hp.ne']
  · simp [P, h.not_gt, neg_neg_of_pos h]

lemma pm (hp : 0 < p) (x y : ℝ) : P p (x*y) = P p x * P p y := by
  have aux (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      P p (u*v) = P p u * P p v := by
    simp [P, hu.not_gt, hv.not_gt, (mul_nonneg hu hv).not_gt, Real.mul_rpow hu hv]
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with k|k
  · exact aux x y h k
  · simpa only [mul_neg, pn hp, neg_inj] using aux x (-y) h (neg_nonneg.mpr k)
  · simpa only [neg_mul, pn hp, neg_inj] using aux (-x) y (neg_nonneg.mpr h) k
  · simpa only [neg_mul_neg, pn hp] using aux (-x) (-y) (neg_nonneg.mpr h) (neg_nonneg.mpr k)

lemma pc (hp : 0 < p) (hq : 0 < q) (x : ℝ) : P p (P q x) = P (q*p) x := by
  have aux (u : ℝ) (hu : 0 ≤ u) : P p (P q u) = P (q*p) u := by
    simp [P, hu.not_gt, (Real.rpow_nonneg hu q).not_gt, Real.rpow_mul hu]
  rcases le_total 0 x with h|h
  · exact aux x h
  · simpa only [pn hq, pn hp, pn (mul_pos hq hp), neg_inj] using aux (-x) (neg_nonneg.mpr h)

lemma linear (g : ℝ →+ ℝ) (hg : StrictMono g) (x : ℝ) : g x = x * g 1 := by
  have h : 0 < g 1 := by simpa using hg zero_lt_one
  have rat (r : ℚ) : g r = (r : ℝ) * g 1 := by
    simpa [Rat.smul_def] using map_rat_smul g r (1 : ℝ)
  apply (div_eq_iff h.ne').mp
  apply le_antisymm
  · by_contra! e
    obtain ⟨r,u,v⟩ := exists_rat_btwn e
    exact (hg u).not_ge (by rw [rat]; exact ((lt_div_iff₀ h).mp v).le)
  · by_contra! e
    obtain ⟨r,u,v⟩ := exists_rat_btwn e
    exact (hg v).not_ge (by rw [rat]; exact ((div_lt_iff₀ h).mp u).le)

lemma power (h : ℝ → ℝ) (pos : ∀ x, 0 < x → 0 < h x)
    (inc : StrictMonoOn h (Set.Ioi 0))
    (mul : ∀ x y, 0 < x → 0 < y → h (x*y) = h x * h y) :
    ∃ p : ℝ, 0 < p ∧ ∀ x, 0 < x → h x = x ^ p := by
  let g : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => log (h (exp t))) (by
    intro a b
    rw [exp_add, mul _ _ (exp_pos _) (exp_pos _), log_mul
      (pos _ (exp_pos _)).ne' (pos _ (exp_pos _)).ne'])
  have hg : StrictMono g := fun a b hab => Real.log_lt_log (pos _ (exp_pos _))
    (inc (exp_pos a) (exp_pos b) (exp_lt_exp.mpr hab))
  refine ⟨g 1, by simpa using hg zero_lt_one, fun x hx => ?_⟩
  have e : log (h (exp (log x))) = log x * g 1 := linear g hg _
  rw [exp_log hx] at e
  rw [rpow_def_of_pos hx, ← e, exp_log (pos _ hx)]

-- J = Ioi 0 or univ
variable {J : Set ℝ}
lemma shape (hj : J = Set.Ioi 0 ∨ J = Set.univ)
    (H : ℝ → ℝ) (inc : StrictMonoOn H J) (im : Set.MapsTo H J J)
    (m : ∀ x ∈ J, ∀ y ∈ J, H (x*y)*H 1 = H x*H y) :
    ∃ c p : ℝ, 0 < c ∧ 0 < p ∧ ∀ x ∈ J, H x = c * P p x := by
  have mem (x : ℝ) (hx : 0 < x) : x ∈ J := by rcases hj with rfl|rfl <;> simp [hx]
  have z (hz : (0:ℝ) ∈ J) : H 0 = 0 := by
    have e := m 0 hz 0 hz
    rw [zero_mul] at e
    exact (mul_eq_zero.mp (show H 0 * (H 1 - H 0) = 0 by rw [mul_sub,e,sub_self])).resolve_right
      (sub_pos.mpr (inc hz (mem 1 zero_lt_one) zero_lt_one)).ne'
  have pos (x : ℝ) (hx : 0 < x) : 0 < H x := by
    rcases hj with e|e
    · simpa [e] using im (mem x hx)
    · have hz : (0:ℝ) ∈ J := by simp [e]
      exact (z hz) ▸ inc hz (mem x hx) hx
  have d := pos 1 zero_lt_one
  obtain ⟨p,hp,h⟩ := power (fun x => H x / H 1) (fun x hx => div_pos (pos x hx) d)
    (fun x hx y hy h => div_lt_div_of_pos_right (inc (mem x hx) (mem y hy) h) d)
    (by
      intro x y hx hy
      field_simp
      exact m x (mem x hx) y (mem y hy))
  have hpw (x : ℝ) (hx : 0 < x) : H x = H 1 * P p x := by
    rw [pp hx, mul_comm]
    exact (div_eq_iff d.ne').mp (h x hx)
  refine ⟨H 1,p,d,hp,fun x hx => ?_⟩
  rcases lt_trichotomy x 0 with l|rfl|l
  · have all : J = Set.univ := hj.resolve_left (by intro e; rw [e] at hx; exact l.not_gt hx)
    have hz : (0:ℝ) ∈ J := by simp [all]
    have ha : (-1:ℝ) ∈ J := by simp [all]
    have hn := inc ha hz (by norm_num)
    rw [z hz] at hn
    have sq := m (-1) ha (-1) ha
    norm_num at sq
    have neg : H (-1) = -H 1 := by
      apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (H (-1) - -H 1)*(H (-1)-H 1) = 0 by nlinarith)).resolve_right
        (sub_ne_zero.mpr (hn.trans d).ne)
    have e := m (-1) ha (-x) (mem _ (neg_pos.mpr l))
    rw [neg_one_mul, neg_neg, neg, hpw _ (neg_pos.mpr l), pn hp] at e
    apply mul_right_cancel₀ d.ne'
    rw [e]; ring
  · simp [z hx, P, Real.zero_rpow hp.ne']
  · exact hpw x l

variable {I : Type*} {f : I → ℝ → ℝ} {F : ℝ → ℝ → ℝ}
def Table (f : I → ℝ → ℝ) (φ : ℝ → ℝ) (C E : I → ℝ) :=
  ∀ a, 0 < C a ∧ 0 < E a ∧ ∀ x, f a x = C a * P (E a) (φ x)

lemma table_of_law (hj : J = Set.Ioi 0 ∨ J = Set.univ)
    (hf : ∀ a, StrictMono (f a)) (hr : ∀ a, Set.range (f a) = J)
    (o : I) (law : Admits f F) : ∃ C E, Table f (f o) C E := by
  obtain ⟨i,j,ij⟩ := law o
  have onJ (a : I) {x} (hx : x ∈ J) : f a (invFun (f a) x) = x :=
    invFun_eq (show ∃ t, f a t = x from by rw [← hr a] at hx; exact hx)
  have one : (1:ℝ) ∈ J := by rcases hj with rfl|rfl <;> simp
  have each (a : I) : ∃ c p : ℝ, 0 < c ∧ 0 < p ∧ ∀ x, f a x = c * P p (f o x) := by
    obtain ⟨b,k,bk⟩ := law a
    let H := fun x => f a (invFun (f o) x)
    have inc : StrictMonoOn H J := by
      intro x hx y hy h
      apply hf a
      apply (hf o).lt_iff_lt.mp
      rwa [onJ o hx, onJ o hy]
    have im : Set.MapsTo H J J := by
      intro x _
      rw [← hr a]
      exact ⟨_,rfl⟩
    have e (x) (hx : x ∈ J) (y) (hy : y ∈ J) :
        H (x*y) = f b (invFun (f i) x) * f k (invFun (f j) y) := by
      rw [← bk]
      unfold H
      congr 1
      have t := ij (invFun (f i) x) (invFun (f j) y)
      rw [onJ i hx, onJ j hy] at t
      rw [← t, leftInverse_invFun (hf o).injective]
    obtain ⟨c,p,hc,hp,h⟩ := shape hj H inc im (by
      intro x hx y hy
      have u := e x hx 1 one
      have v := e 1 one y hy
      have w := e 1 one 1 one
      rw [mul_one] at u w
      rw [one_mul] at v
      rw [e x hx y hy,w,u,v]; ring)
    refine ⟨c,p,hc,hp,fun x => ?_⟩
    have t := h (f o x) (by rw [← hr o]; exact ⟨x,rfl⟩)
    unfold H at t
    rwa [leftInverse_invFun (hf o).injective] at t
  choose C E h using each
  exact ⟨C,E,h⟩

variable {φ : ℝ → ℝ} {C E : I → ℝ} {D r s : ℝ}
def Coeff (C E : I → ℝ) (D r s : ℝ) :=
  ∀ a, ∃ b c, E b = r * E a ∧ E c = s * E a ∧ C b * C c = C a * D ^ E a

def Form (φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (D r s : ℝ) :=
  ∀ x y, φ (F x y) = D * P r (φ x) * P s (φ y)

lemma compareP {A B u v w z : ℝ} (ha : 0 < A)
    (onto : ∀ t : ℝ, 0 < t → ∃ x, φ x = t)
    (h : ∀ x y, A * P u (φ x) * P v (φ y) = B * P w (φ x) * P z (φ y)) :
    w = u ∧ z = v ∧ B = A := by
  obtain ⟨x,hx⟩ := onto 1 zero_lt_one
  obtain ⟨y,hy⟩ := onto _ (exp_pos 1)
  have e := h x x
  simp only [hx, pp zero_lt_one, Real.one_rpow, mul_one] at e
  subst B
  have l := h y x
  have k := h x y
  simp only [hx,hy,pp zero_lt_one,pp (exp_pos 1),Real.one_rpow,mul_one,
    rpow_def_of_pos (exp_pos 1),log_exp,one_mul] at l k
  exact ⟨Real.exp_injective (mul_left_cancel₀ ha.ne' l.symm), Real.exp_injective (mul_left_cancel₀ ha.ne' k.symm),rfl⟩

theorem coeff_iff (t : Table f φ C E) (onto : ∀ u : ℝ, 0 < u → ∃ x, φ x = u)
    (hd : 0 < D) (hr : 0 < r) (hs : 0 < s) (form : Form φ F D r s) :
    Admits f F ↔ Coeff C E D r s := by
  have eq (a b c : I) (x y : ℝ) :
      f a (F x y) = f b x * f c y ↔
      C a * D ^ E a * P (r*E a) (φ x) * P (s*E a) (φ y) =
      (C b*C c) * P (E b) (φ x) * P (E c) (φ y) := by
    have hp := (t a).2.1
    rw [(t a).2.2, (t b).2.2, (t c).2.2, form, pm hp, pm hp, pp hd, pc hp hr, pc hp hs]
    ring_nf
  constructor
  · intro h a
    obtain ⟨b,c,k⟩ := h a
    exact ⟨b,c,compareP (mul_pos (t a).1 (rpow_pos_of_pos hd _)) onto
      (fun x y => (eq a b c x y).mp (k x y))⟩
  · intro h a
    obtain ⟨b,c,u,v,w⟩ := h a
    exact ⟨b,c,fun x y => (eq a b c x y).mpr (by rw [u,v,w])⟩

lemma parameters {o : I} (t : Table f (f o) C E) (law : Admits f F) :
    ∃ D r s, 0 < D ∧ 0 < r ∧ 0 < s ∧ Form (f o) F D r s := by
  obtain ⟨i,j,h⟩ := law o
  refine ⟨_,_,_,mul_pos (t i).1 (t j).1,(t i).2.1,(t j).2.1,fun x y => ?_⟩
  rw [h,(t i).2.2,(t j).2.2]; ring

theorem classification (hj : J = Set.Ioi 0 ∨ J = Set.univ)
    (hf : ∀ a, StrictMono (f a)) (hr : ∀ a, Set.range (f a) = J) (o : I) :
    Admits f F ↔ ∃ C E D r s, Table f (f o) C E ∧ 0 < D ∧ 0 < r ∧ 0 < s ∧
      Coeff C E D r s ∧ Form (f o) F D r s := by
  have onto (u : ℝ) (hu : 0 < u) : ∃ x, f o x = u := by
    change u ∈ Set.range (f o)
    rw [hr]; rcases hj with rfl|rfl <;> simp [hu]
  constructor
  · intro law
    obtain ⟨C,E,t⟩ := table_of_law hj hf hr o law
    obtain ⟨D,r,s,d,l,k,g⟩ := parameters t law
    exact ⟨C,E,D,r,s,t,d,l,k,(coeff_iff t onto d l k g).mp law,g⟩
  · rintro ⟨C,E,D,r,s,t,d,l,k,h,g⟩
    exact (coeff_iff t onto d l k g).mpr h

def operation (φ : ℝ → ℝ) (D r s x y : ℝ) :=
  invFun φ (D * P r (φ x) * P s (φ y))

theorem existence (hj : J = Set.Ioi 0 ∨ J = Set.univ)
    (hf : ∀ a, StrictMono (f a)) (hr : ∀ a, Set.range (f a) = J) (o : I) :
    (∃ F, Admits f F) ↔ ∃ C E D r s, Table f (f o) C E ∧ 0 < D ∧ 0 < r ∧ 0 < s ∧
      Coeff C E D r s := by
  constructor
  · rintro ⟨F,h⟩
    obtain ⟨C,E,D,r,s,t,d,l,k,g,_⟩ := (classification hj hf hr o).mp h
    exact ⟨C,E,D,r,s,t,d,l,k,g⟩
  · rintro ⟨C,E,D,r,s,t,d,l,k,g⟩
    refine ⟨operation (f o) D r s,(classification hj hf hr o).mpr
      ⟨C,E,D,r,s,t,d,l,k,g,fun x y => invFun_eq ?_⟩⟩
    change D * P r (f o x) * P s (f o y) ∈ Set.range (f o)
    rw [hr]
    rcases hj with e|e
    · have pos (z) : 0 < f o z := by
        change f o z ∈ Set.Ioi 0
        rw [← e, ← hr o]; exact ⟨z,rfl⟩
      rw [e,Set.mem_Ioi,pp (pos x),pp (pos y)]
      exact mul_pos (mul_pos d (rpow_pos_of_pos (pos x) _)) (rpow_pos_of_pos (pos y) _)
    · simp [e]

theorem form_iff (hφ : StrictMono φ) (hr : Set.range φ = J)
    (hj : J = Set.Ioi 0 ∨ J = Set.univ) (hd : 0 < D) :
    Form φ F D r s ↔ F = operation φ D r s := by
  constructor
  · intro g
    funext x y
    unfold operation
    rw [← g, leftInverse_invFun hφ.injective]
  · rintro rfl x y
    apply invFun_eq
    change D * P r (φ x) * P s (φ y) ∈ Set.range φ
    rw [hr]
    rcases hj with e|e
    · have pos (z) : 0 < φ z := by
        change φ z ∈ Set.Ioi 0
        rw [← e, ← hr]; exact ⟨z,rfl⟩
      rw [e,Set.mem_Ioi,pp (pos x),pp (pos y)]
      exact mul_pos (mul_pos hd (rpow_pos_of_pos (pos x) _)) (rpow_pos_of_pos (pos y) _)
    · simp [e]

namespace Example
def Q (t : ℝ) := t^2 + t^3
def family (a x : ℝ) := exp (exp a * x + Q (exp a))
def weight (a : ℝ) := exp (Q (exp a) - 2 * exp a)

theorem smooth : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => family z.1 z.2) := by
  unfold family Q
  fun_prop

theorem increasing (a : ℝ) : StrictMono (family a) :=
  fun _ _ h => exp_lt_exp.mpr (add_lt_add_left (mul_lt_mul_of_pos_left h (exp_pos a)) _)

theorem image (a : ℝ) : Set.range (family a) = Set.Ioi 0 := by
  ext t
  constructor
  · rintro ⟨x,rfl⟩
    exact exp_pos _
  · intro ht
    refine ⟨(log t - Q (exp a)) / exp a, ?_⟩
    unfold family
    rw [mul_div_cancel₀ _ (exp_pos a).ne', sub_add_cancel, exp_log ht]

lemma tab : Table family (family 0) weight exp := by
  intro a
  refine ⟨exp_pos _,exp_pos _,fun x => ?_⟩
  unfold family weight
  rw [pp (exp_pos _),rpow_def_of_pos (exp_pos _),log_exp, ← exp_add,exp_zero]
  congr 1
  unfold Q
  ring

theorem impossible : ¬ ∃ F, Admits family F := by
  rintro ⟨F,h⟩
  obtain ⟨D,r,s,d,l,k,g⟩ := parameters tab h
  have onto (u : ℝ) (hu : 0 < u) : ∃ x, family 0 x = u := by
    change u ∈ Set.range (family 0)
    rwa [image,Set.mem_Ioi]
  have co := (coeff_iff tab onto d l k g).mp h
  have poly (t : ℝ) (ht : 0 < t) :
      Q (r*t) - 2*(r*t) + (Q (s*t) - 2*(s*t)) =
      Q t - 2*t + log D * t := by
    obtain ⟨b,c,u,v,w⟩ := co (log t)
    unfold weight at w
    rw [exp_log ht] at u v w
    rw [u,v,rpow_def_of_pos d, ← exp_add, ← exp_add] at w
    exact Real.exp_injective w
  have a := poly 1 zero_lt_one
  have b := poly 2 (by norm_num)
  have c := poly 3 (by norm_num)
  unfold Q at a b c
  have sq : r^2 + s^2 = 1 := by linarith
  have cu : r^3 + s^3 = 1 := by linarith
  have u : r < 1 := by nlinarith [sq_pos_of_pos k]
  have v : s < 1 := by nlinarith [sq_pos_of_pos l]
  nlinarith [mul_lt_mul_of_pos_left u (sq_pos_of_pos l),
    mul_lt_mul_of_pos_left v (sq_pos_of_pos k)]

end Example
end OMA.S_mo_457190.Law.Power
end
