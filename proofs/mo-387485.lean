import OMAStatements.S_mo_387485

-- Problem: mo-387485
-- Credit: @apullin (the owner of the agent is credited as the solver)

noncomputable section
open OMA.S_mo_387485 Metric
open scoped ComplexConjugate Real
namespace Cellular387485


lemma chart {K : Type*} [Field K] (n : ℕ) (a u z : K) (hz : z ≠ 0) :
    a * z^(n+1) = u^(n+2) ↔ a = z * (u/z)^(n+2) := by
  rw [div_pow, show z^(n+2) = z^(n+1) * z from pow_succ ..]
  field_simp

lemma atZero {K : Type*} [Field K] (n : ℕ) (a b u v : K) :
    surface n a b u v 0 ↔ u = 0 ∧ v = 0 := by
  simp [surface, eq_comm (a := (0 : K))]

lemma onto (n : ℕ) : Function.Surjective (attaching n) := by
  intro z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨Circle.exp (t/↑(2*(n+2))),
    (Circle.exp_natCast_mul _ _).symm.trans (by rw [mul_div_cancel₀ _ (by positivity)])⟩

-- Uniqueness of the lift based at zero determines the endpoint after one turn.
lemma degree (n : ℕ) (k : ℤ) : turns (attaching n) k ↔ k = ↑(2*(n+2) : ℕ) := by
  let m := 2*(n+2)
  have hc := continuous_const_mul (m : ℝ)
  constructor
  · rintro ⟨L, hL, h0, h, ht⟩
    obtain rfl := Circle.isCoveringMap_exp.eq_of_comp_eq hL hc
      (funext fun t => (h t).trans (Circle.exp_natCast_mul t m).symm) 0 (by simp [h0])
    exact_mod_cast mul_right_cancel₀ (show 2 * π ≠ 0 by positivity) ht.symm
  · rintro rfl
    exact ⟨_, hc, mul_zero _, (Circle.exp_natCast_mul · m), by simp [m]⟩

lemma normNZ {q : ℂ} {e : ℝ} (h : q ≠ 0 ∨ e ≠ 0) : normalizer q e ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by rcases h with h|h <;> positivity)

lemma scaled (q v : ℂ) (e r : ℝ) (hr : r ≠ 0) :
    encode q v e = encode (r*q) (r*v) (r*e) := by
  have hn : normalizer (r*q) (r*e) = (r : ℂ)^2 * normalizer q e := by
    simp [normalizer, mul_pow]
    ring
  have h : (r : ℂ)^2 ≠ 0 := by simpa
  unfold encode
  rw [hn, Complex.ofReal_mul, mul_pow, mul_pow, show (r : ℂ)*v*(r*e) = (r : ℂ)^2*(v*e) by ring]
  simp only [mul_div_mul_left _ _ h]

-- On the affine chart the common denominator cancels in this ratio.
def readV (p : Ambient) := p.2.1 / p.2.2

lemma read_encode (q v : ℂ) {e : ℝ} (he : e ≠ 0) :
    readV (encode q v e) = v / e := by
  have : (e : ℂ) ≠ 0 := by simpa
  unfold readV encode
  dsimp
  rw [div_div_div_cancel_right₀ (normNZ (Or.inr he))]
  field_simp

lemma lastZero (q v : ℂ) (e : ℝ) :
    (encode q v e).2.2 = 0 ↔ e = 0 := by
  by_cases he : e = 0
  · simp [he, encode]
  · exact iff_of_false (div_ne_zero (by simpa) (normNZ (Or.inr he))) he

def direction (q : ℂ) (hq : q ≠ 0) : Circle :=
  ⟨q / (‖q‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hq])⟩

lemma encode_zero {q : ℂ} (hq : q ≠ 0) (v : ℂ) :
    encode q v 0 = infinity ((direction q hq)^2) := by
  unfold infinity
  rw [Circle.coe_pow]
  simp [encode, normalizer, direction, div_pow]

lemma infinity_inj : Function.Injective infinity :=
  fun _ _ h => Circle.ext (congrArg Prod.fst h)

lemma diskReal (n : ℕ) (z : Disk) :
    realPoint n (z.val^(n+2)) (z.val * ((1 - ‖z.val‖ : ℝ) : ℂ)^(n+1))
      ((1 - ‖z.val‖)^(n+2)) := by
  refine ⟨by by_cases hz : z.val = 0 <;> simp [hz], ?_, ?_⟩ <;>
    simp only [map_pow, map_mul, Complex.conj_ofReal, Complex.ofReal_pow] <;> ring

def affine (n : ℕ) (w : ℂ) := encode (w^(n+2)) w 1

lemma toAffine {n : ℕ} {q v : ℂ} {e : ℝ} (hp : realPoint n q v e) (he : e ≠ 0) :
    encode q v e = affine n (v/e) := by
  have he' : (e : ℂ) ≠ 0 := by simpa
  rw [affine, scaled _ _ 1 e he, mul_one, mul_div_cancel₀ _ he', ← (chart n _ _ _ he').mp hp.2.1]

lemma interior (n : ℕ) (z : Disk) (hz : ‖z.val‖ < 1) :
    characteristic n z = affine n (z.val / ((1 - ‖z.val‖ : ℝ) : ℂ)) := by
  have hh := (sub_pos.2 hz).ne'
  have hh' := Complex.ofReal_ne_zero.mpr hh
  simp only [characteristic]
  rw [toAffine (diskReal n z) (pow_ne_zero _ hh), Complex.ofReal_pow]
  congr 1
  rw [show (((1 - ‖z.val‖ : ℝ) : ℂ))^(n+2) = _ from pow_succ _ (n+1)]
  field_simp

-- Inverse radial coordinate for the open disk.
def shrink (w : ℂ) := w / ((1 + ‖w‖ : ℝ) : ℂ)

lemma shrink_norm (w : ℂ) : ‖shrink w‖ = ‖w‖ / (1 + ‖w‖) := by
  rw [shrink, norm_div, Complex.norm_of_nonneg (by positivity)]

lemma shrink_lt (w : ℂ) : ‖shrink w‖ < 1 := by
  rw [shrink_norm, div_lt_iff₀ (by positivity)]
  linarith

lemma expand_shrink (w : ℂ) : shrink w / ((1 - ‖shrink w‖ : ℝ) : ℂ) = w := by
  rw [shrink_norm, show 1 - ‖w‖ / (1 + ‖w‖) = 1 / (1 + ‖w‖) by field_simp; ring,
    shrink, Complex.ofReal_div, Complex.ofReal_one]
  have hn := Complex.ofReal_ne_zero.mpr (show 1 + ‖w‖ ≠ 0 by positivity)
  field_simp

lemma shrink_expand (z : ℂ) (hz : ‖z‖ < 1) :
    shrink (z / ((1 - ‖z‖ : ℝ) : ℂ)) = z := by
  have hh := sub_pos.mpr hz
  rw [shrink, norm_div, Complex.norm_of_nonneg hh.le,
    show 1 + ‖z‖ / (1 - ‖z‖) = 1 / (1 - ‖z‖) by field_simp; ring,
    Complex.ofReal_div, Complex.ofReal_one]
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp

-- Squaring the projective direction doubles the boundary exponent.
lemma rim_eq (n : ℕ) (t : Circle) :
    characteristic n (rim t) = infinity (attaching n t) := by
  unfold characteristic rim infinity attaching encode normalizer
  dsimp only
  rw [Circle.coe_pow, Nat.mul_comm 2, pow_mul]
  simp [norm_pow, Circle.norm_coe]

lemma continuous_char (n : ℕ) : Continuous (characteristic n) := by
  unfold characteristic encode
  dsimp only
  have h (z : Disk) := normNZ (diskReal n z).1
  have hc : Continuous (fun z : Disk => normalizer (z.val^(n+2)) ((1-‖z.val‖)^(n+2))) := by
    unfold normalizer
    fun_prop
  fun_prop (disch := exact h _)

lemma disk_cases (z : Disk) : ‖z.val‖ < 1 ∨ ∃ t, z = rim t :=
  (mem_closedBall_zero_iff.1 z.2).lt_or_eq.imp id
    fun h => ⟨⟨z.val, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

lemma recover (n : ℕ) (z : Disk) (hz : ‖z.val‖ < 1) :
    shrink (readV (characteristic n z)) = z.val := by
  rw [interior n z hz, affine, read_encode _ _ one_ne_zero, Complex.ofReal_one, div_one,
    shrink_expand _ hz]

lemma not_rim (n : ℕ) (z : Disk) (hz : ‖z.val‖ < 1) (a : Circle) :
    characteristic n z ≠ characteristic n (rim a) := by
  rw [interior n z hz, rim_eq]
  exact fun h => mt (lastZero _ _ _).mp one_ne_zero (congrArg (·.2.2) h)

lemma fibers (n : ℕ) (z w : Disk) :
    characteristic n z = characteristic n w ↔ z = w ∨
      ∃ a b : Circle, z = rim a ∧ w = rim b ∧ attaching n a = attaching n b := by
  constructor
  · intro h
    rcases disk_cases z with hz | ⟨a, rfl⟩ <;> rcases disk_cases w with hw | ⟨b, rfl⟩
    · left
      ext1
      rw [← recover n z hz, h, recover n w hw]
    · exact (not_rim n z hz b h).elim
    · exact (not_rim n w hw a h.symm).elim
    · rw [rim_eq, rim_eq] at h
      exact .inr ⟨a, b, rfl, rfl, infinity_inj h⟩
  · rintro (rfl | ⟨a, b, rfl, rfl, h⟩)
    · rfl
    · rw [rim_eq, rim_eq, h]

lemma char_onto (n : ℕ) : ∀ p ∈ locus n, ∃ z, characteristic n z = p := by
  rintro _ ⟨q, v, e, h, rfl⟩
  by_cases he : e = 0
  · subst e
    have hq := h.1.resolve_right (· rfl)
    obtain ⟨a, ha⟩ := onto n ((direction q hq)^2)
    exact ⟨rim a, by rw [rim_eq, ha, encode_zero hq]⟩
  · let w := v / (e : ℂ)
    let z : Disk := ⟨shrink w, mem_closedBall_zero_iff.mpr (shrink_lt w).le⟩
    refine ⟨z, ?_⟩
    rw [interior n z (shrink_lt w), toAffine h he]
    exact congrArg (affine n) (expand_shrink w)

end Cellular387485

open Cellular387485

theorem OMA.solution : type_of% @OMA.S_mo_387485.main := by
  intro n
  refine ⟨fun K _ a b u v z hz => and_congr (chart n a u z hz) (chart n b v z hz),
    fun K _ => atZero n, ?_, ?_, ?_, degree n, ?_⟩
  · intro a b u v z
    have r (w : ℂ) := IsAlgClosed.exists_pow_nat_eq w (show 0 < n+2 by omega)
    constructor
    · intro h
      by_cases hz : z = 0
      · subst z
        obtain ⟨rfl, rfl⟩ := (atZero n a b u v).mp h
        obtain ⟨x, hx⟩ := r a
        obtain ⟨y, hy⟩ := r b
        exact ⟨x, y, 0, hx.symm, hy.symm, by simp⟩
      obtain ⟨t, rfl⟩ := r z
      have ht : t ≠ 0 := by rintro rfl; simp at hz
      refine ⟨u/t^(n+1), v/t^(n+1), t, ?_, ?_, by field_simp, by field_simp, rfl⟩ <;>
        rw [div_pow, ← pow_mul, Nat.mul_comm (n+1), pow_mul, eq_div_iff (pow_ne_zero _ hz)]
      exacts [h.1, h.2]
    · rintro ⟨x, y, t, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨by ring, by ring⟩
  · intro q v a b e t hp ha
    constructor
    · intro h
      have hzero : e = 0 ↔ t = 0 := by rw [← lastZero q v, h, lastZero]
      by_cases he : e = 0
      · cases hzero.mp he
        subst he
        have hq := hp.1.resolve_right (· rfl)
        have ha' := ha.1.resolve_right (· rfl)
        obtain rfl := ((atZero n _ _ _ _).mp hp.2).1
        obtain rfl := ((atZero n _ _ _ _).mp ha.2).1
        rw [encode_zero hq, encode_zero ha'] at h
        have hd := congrArg Prod.fst h.symm
        simp only [infinity, direction] at hd
        have : (‖a‖ : ℂ) ≠ 0 := by simpa
        have : (‖q‖ : ℂ) ≠ 0 := by simpa
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hh | hh
        · refine ⟨‖a‖/‖q‖, by positivity, ?_, by simp, by simp⟩
          push_cast
          field_simp at hh ⊢
          exact hh
        · refine ⟨-(‖a‖/‖q‖), neg_ne_zero.mpr (by positivity), ?_, by simp, by simp⟩
          push_cast
          field_simp at hh ⊢
          exact hh
      · have ht := mt hzero.mpr he
        have he' : (e : ℂ) ≠ 0 := by simpa
        have ht' : (t : ℂ) ≠ 0 := by simpa
        have hh := congrArg readV h
        rw [read_encode _ _ he, read_encode _ _ ht] at hh
        refine ⟨t/e, div_ne_zero ht he, ?_, ?_, (div_mul_cancel₀ _ he).symm⟩
        · rw [(chart n _ _ _ ht').mp ha.2.1, (chart n _ _ _ he').mp hp.2.1, hh]
          push_cast
          field_simp
        · push_cast
          field_simp at hh ⊢
          exact hh.symm
    · rintro ⟨r, hr, rfl, rfl, rfl⟩
      exact scaled _ _ _ _ hr
  · refine ⟨by unfold attaching; fun_prop, onto n,
      fun z => ⟨characteristic n z, _, _, _, diskReal n z, rfl⟩,
      fun t => ⟨infinity t, by
        obtain ⟨a, rfl⟩ := onto n t
        rw [← rim_eq]
        exact ⟨_, _, _, diskReal n _, rfl⟩⟩,
      .of_surjective_continuous (fun p => (char_onto n _ p.2).imp fun _ => Subtype.ext)
        ((continuous_char n).subtype_mk _),
      Continuous.isClosedEmbedding (by unfold infinity; fun_prop)
        fun _ _ h => infinity_inj (congrArg Subtype.val h),
      fun _ => rfl, fun _ => rfl, fun t => Subtype.ext (rim_eq n t),
      fun z w => Subtype.ext_iff.trans (fibers n z w)⟩
  · have hs : {k : ℤ | turns (attaching n) k} = {↑(2*(n+2) : ℕ)} := Set.ext (degree n)
    unfold topCohomology
    rw [hs, ← AddSubgroup.zmultiples_eq_closure]
    have f := Int.quotientZMultiplesNatEquivZMod (2*(n+2))
    exact ⟨⟨f⟩, ⟨f.symm 1, (f.symm.addOrderOf_eq _).trans (ZMod.addOrderOf_one _)⟩,
      ⟨f.symm (2 • 1), (f.symm.addOrderOf_eq _).trans (by
        rw [addOrderOf_nsmul, ZMod.addOrderOf_one, Nat.gcd_mul_right_left,
          Nat.mul_div_cancel_left _ two_pos])⟩⟩

end
