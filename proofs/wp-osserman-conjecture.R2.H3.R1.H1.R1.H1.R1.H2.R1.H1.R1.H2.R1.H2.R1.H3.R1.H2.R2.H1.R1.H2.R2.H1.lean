import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R2_H1

open scoped BigOperators
open Matrix MvPolynomial Topology Filter
open OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1
  (pair_T q_eval eval_scale_hom)

private abbrev V := Fin 16 → ℝ
private abbrev M := Matrix (Fin 16) (Fin 16) ℝ
private abbrev Tens := Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ

private def Jac (T : Tens) (u : V) : M :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * T i j k l

private def F4 (T : Tens) (x y z w : V) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * w l * T i j k l

private lemma F4_jac (T : Tens) (u x y : V) :
    y ⬝ᵥ (Jac T u *ᵥ x) = F4 T x u u y := by
  simp only [dotProduct, mulVec, Jac, F4, Matrix.of_apply]
  calc ∑ l, y l * ∑ i, (∑ j, ∑ k, u j * u k * T i j k l) * x i
      = ∑ l, ∑ i, ∑ j, ∑ k, x i * u j * u k * y l * T i j k l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ l, ∑ j, ∑ k, x i * u j * u k * y l * T i j k l := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, ∑ k, x i * u j * u k * y l * T i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, x i * u j * u k * y l * T i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

private lemma F4_12 {T : Tens} (h1 : ∀ i j k l, T i j k l = -T j i k l) (x y z w : V) :
    F4 T x y z w = -F4 T y x z w := by
  unfold F4
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [h1 i j k l]; ring

private lemma F4_34 {T : Tens} (h2 : ∀ i j k l, T i j k l = -T i j l k) (x y z w : V) :
    F4 T x y z w = -F4 T x y w z := by
  unfold F4
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [h2 i j k l]; ring

private lemma F4_pair {T : Tens} (hp : ∀ i j k l, T i j k l = T k l i j) (x y z w : V) :
    F4 T x y z w = F4 T z w x y := by
  unfold F4
  calc ∑ i, ∑ j, ∑ k, ∑ l, x i * y j * z k * w l * T i j k l
      = ∑ i, ∑ k, ∑ j, ∑ l, x i * y j * z k * w l * T i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, x i * y j * z k * w l * T i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, x i * y j * z k * w l * T i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, x i * y j * z k * w l * T i j k l :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hp i j k l]; ring

private lemma F4_add1 (T : Tens) (x1 x2 y z w : V) (s1 s2 : ℝ) :
    F4 T (s1 • x1 + s2 • x2) y z w = s1 * F4 T x1 y z w + s2 * F4 T x2 y z w := by
  unfold F4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma F4_add2 (T : Tens) (x y1 y2 z w : V) (s1 s2 : ℝ) :
    F4 T x (s1 • y1 + s2 • y2) z w = s1 * F4 T x y1 z w + s2 * F4 T x y2 z w := by
  unfold F4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma F4_add3 (T : Tens) (x y z1 z2 w : V) (s1 s2 : ℝ) :
    F4 T x y (s1 • z1 + s2 • z2) w = s1 * F4 T x y z1 w + s2 * F4 T x y z2 w := by
  unfold F4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma jac_symm {T : Tens}
    (h1 : ∀ i j k l, T i j k l = -T j i k l)
    (h2 : ∀ i j k l, T i j k l = -T i j l k)
    (h3 : ∀ i j k l, T i j k l + T j k i l + T k i j l = 0) (u : V) :
    (Jac T u).transpose = Jac T u := by
  have hp := pair_T h1 h2 h3
  ext l i
  simp only [transpose_apply, Jac, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hp l k j i, h1 j i l k, h2 i j l k]; ring

private lemma dot_self_pos {x : V} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm)

private lemma duality_R {T : Tens} {a b c : ℝ} {P Q R : V → M}
    (h1 : ∀ i j k l, T i j k l = -T j i k l)
    (h2 : ∀ i j k l, T i j k l = -T i j l k)
    (h3 : ∀ i j k l, T i j k l + T j k i l + T k i j l = 0)
    (hspec : ∀ u : V, ∑ i, u i * u i = 1 →
      (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ (R u).transpose = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 3 ∧ (R u).trace = 2 ∧
      Jac T u = a • P u + b • Q u + c • R u)
    (hcR : Continuous fun u : {u : V // ∑ i, u i * u i = 1} => R u.1)
    {u w : V} (hu : ∑ i, u i * u i = 1) (hw : ∑ i, w i * w i = 1)
    (hRw : R u *ᵥ w = w) :
    Jac T w *ᵥ u = c • u := by
  have hp := pair_T h1 h2 h3
  have huu : u ⬝ᵥ u = 1 := hu
  have hww : w ⬝ᵥ w = 1 := hw
  have hJR : ∀ v : V, ∑ i, v i * v i = 1 → Jac T v * R v = c • R v := by
    intro v hv
    obtain ⟨-, -, -, -, -, iR, -, oPR, oQR, -, -, -, hJ⟩ := hspec v hv
    rw [hJ, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      oPR, oQR, iR, smul_zero, smul_zero, zero_add, zero_add]
  have hJw : Jac T u *ᵥ w = c • w := by
    conv_lhs => rw [← hRw]
    rw [mulVec_mulVec, hJR u hu, smul_mulVec, hRw]
  have key : ∀ x : V, x ⬝ᵥ x = 1 → u ⬝ᵥ x = 0 → F4 T w u x w = 0 := by
    intro x hx hux
    have hxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hux
    have hS : ∀ s : ℝ, ∑ i, (Real.cos s • u + Real.sin s • x) i *
        (Real.cos s • u + Real.sin s • x) i = 1 := by
      intro s
      change (Real.cos s • u + Real.sin s • x) ⬝ᵥ (Real.cos s • u + Real.sin s • x) = 1
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hx, huu, hux,
        hxu, smul_eq_mul]
      linear_combination Real.cos_sq_add_sin_sq s
    let e : ℝ → V := fun s => R (Real.cos s • u + Real.sin s • x) *ᵥ w
    have hec : Continuous e := by
      have hcont : Continuous fun s : ℝ => R (Real.cos s • u + Real.sin s • x) :=
        hcR.comp (f := fun s : ℝ => (⟨Real.cos s • u + Real.sin s • x, hS s⟩ :
          {u : V // ∑ i, u i * u i = 1})) (Continuous.subtype_mk (by fun_prop) _)
      exact hcont.matrix_mulVec continuous_const
    have he0 : e 0 = w := by simp [e, hRw]
    have hid : ∀ s : ℝ, Real.sin s * (Real.cos s * (F4 T (e s) u x w + F4 T (e s) x u w) +
        Real.sin s * (F4 T (e s) x x w - F4 T (e s) u u w)) = 0 := by
      intro s
      have e1 : Jac T (Real.cos s • u + Real.sin s • x) *ᵥ e s = c • e s := by
        simp only [e, mulVec_mulVec, hJR _ (hS s), smul_mulVec]
      have e2 := congrArg (fun v => w ⬝ᵥ v) e1
      simp only [F4_jac, F4_add2, F4_add3, dotProduct_smul, smul_eq_mul] at e2
      have e3 : F4 T (e s) u u w = c * (w ⬝ᵥ e s) := by
        rw [← F4_jac, dotProduct_mulVec, ← mulVec_transpose, jac_symm h1 h2 h3, hJw,
          smul_dotProduct, smul_eq_mul]
      linear_combination e2 - e3 + F4 T (e s) u u w * (1 - Real.cos_sq_add_sin_sq s)
    have cF : ∀ p q : V, Continuous fun s => F4 T (e s) p q w := by
      intro p q; unfold F4
      have : ∀ i, Continuous fun s => e s i := fun i => (continuous_apply i).comp hec
      fun_prop
    let g : ℝ → ℝ := fun s => Real.cos s * (F4 T (e s) u x w + F4 T (e s) x u w) +
      Real.sin s * (F4 T (e s) x x w - F4 T (e s) u u w)
    have cg : Continuous g :=
      (Real.continuous_cos.mul ((cF _ _).add (cF _ _))).add
        (Real.continuous_sin.mul ((cF _ _).sub (cF _ _)))
    have h0 : g 0 = 0 := by
      have t1 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (g 0)) :=
        cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hpos : 0 < Real.sin s :=
          Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_gt_three]))
        exact ((mul_eq_zero.1 (hid s)).resolve_left hpos.ne').symm
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]; infer_instance
      exact tendsto_nhds_unique t1 t2
    simp only [g, he0, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h0
    have e4 : F4 T w x u w = F4 T w u x w := by
      rw [F4_pair hp, F4_12 h1, F4_34 h2, neg_neg]
    linarith
  have huu2 : u ⬝ᵥ (Jac T w *ᵥ u) = c := by
    have e1 : F4 T w u u w = c := by
      rw [← F4_jac, hJw, dotProduct_smul, hww, smul_eq_mul, mul_one]
    rw [F4_jac, F4_12 h1, F4_34 h2, neg_neg]; exact e1
  let y : V := Jac T w *ᵥ u - c • u
  have huy : u ⬝ᵥ y = 0 := by
    simp only [y, dotProduct_sub, huu2, dotProduct_smul, huu, smul_eq_mul, mul_one, sub_self]
  by_cases hy0 : y = 0
  · exact sub_eq_zero.1 hy0
  · exfalso
    have hpos : 0 < y ⬝ᵥ y := dot_self_pos hy0
    let nz : V := (Real.sqrt (y ⬝ᵥ y))⁻¹ • y
    have hnz : nz ⬝ᵥ nz = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hk := key nz hnz (by rw [dotProduct_smul, huy, smul_zero])
    have e5 : y ⬝ᵥ (Jac T w *ᵥ u) = F4 T w u y w := by
      rw [F4_jac, F4_12 h1, F4_34 h2, neg_neg]
    have e6 : F4 T w u nz w = (Real.sqrt (y ⬝ᵥ y))⁻¹ * F4 T w u y w := by
      have := F4_add3 T w u y 0 w (Real.sqrt (y ⬝ᵥ y))⁻¹ 0
      simpa [nz] using this
    rw [e6] at hk
    have e7 := (mul_eq_zero.1 hk).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hpos).ne')
    have hyu : y ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huy
    have e8 : y ⬝ᵥ y = 0 := by
      change y ⬝ᵥ (Jac T w *ᵥ u - c • u) = 0
      rw [dotProduct_sub, e5, e7, dotProduct_smul, hyu, smul_eq_mul, mul_zero, sub_self]
    exact hpos.ne' e8

private lemma great_circle_R {T : Tens} {a b c : ℝ} {P Q R : V → M}
    (h1 : ∀ i j k l, T i j k l = -T j i k l)
    (h2 : ∀ i j k l, T i j k l = -T i j l k)
    (h3 : ∀ i j k l, T i j k l + T j k i l + T k i j l = 0)
    (hord : a < 0 ∧ 0 < b ∧ 0 < c ∧ b ≠ c)
    (hspec : ∀ u : V, ∑ i, u i * u i = 1 →
      (P u).transpose = P u ∧ (Q u).transpose = Q u ∧ (R u).transpose = R u ∧
      P u * P u = P u ∧ Q u * Q u = Q u ∧ R u * R u = R u ∧
      P u * Q u = 0 ∧ P u * R u = 0 ∧ Q u * R u = 0 ∧
      (P u).trace = 3 ∧ (Q u).trace = 3 ∧ (R u).trace = 2 ∧
      Jac T u = a • P u + b • Q u + c • R u)
    (hcR : Continuous fun u : {u : V // ∑ i, u i * u i = 1} => R u.1)
    {u w : V} (hu : ∑ i, u i * u i = 1) (hw : ∑ i, w i * w i = 1)
    (huw : u ⬝ᵥ w = 0) (hRw : R u *ᵥ w = w) (t : ℝ) :
    let v : V := (Real.sqrt (1 + t ^ 2))⁻¹ • (u + t • w)
    (∑ i, v i * v i = 1) ∧ R v *ᵥ (w - t • u) = w - t • u := by
  obtain ⟨ha, hb, hc, hbc⟩ := hord
  have huu : u ⬝ᵥ u = 1 := hu
  have hww : w ⬝ᵥ w = 1 := hw
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  have hpos : 0 < 1 + t ^ 2 := by positivity
  let s : ℝ := Real.sqrt (1 + t ^ 2)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hss : s * s = 1 + t ^ 2 := Real.mul_self_sqrt hpos.le
  let v : V := s⁻¹ • (u + t • w)
  have hv : ∑ i, v i * v i = 1 := by
    change v ⬝ᵥ v = 1
    simp only [v, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, huu, hww, huw,
      hwu, smul_eq_mul]
    have : s⁻¹ * (s⁻¹ * (1 + t * 0) + t * (s⁻¹ * (0 + t * 1))) = (s * s)⁻¹ * (1 + t ^ 2) := by ring
    rw [this, hss, inv_mul_cancel₀ hpos.ne']
  refine ⟨hv, ?_⟩
  have hJR : ∀ x : V, ∑ i, x i * x i = 1 → Jac T x * R x = c • R x := by
    intro x hx
    obtain ⟨-, -, -, -, -, iR, -, oPR, oQR, -, -, -, hJ⟩ := hspec x hx
    rw [hJ, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      oPR, oQR, iR, smul_zero, smul_zero, zero_add, zero_add]
  have hJw : Jac T u *ᵥ w = c • w := by
    conv_lhs => rw [← hRw]
    rw [mulVec_mulVec, hJR u hu, smul_mulVec, hRw]
  have hJu : Jac T w *ᵥ u = c • u := duality_R h1 h2 h3 hspec hcR hu hw hRw
  have hJv : Jac T v *ᵥ (w - t • u) = c • (w - t • u) := by
    have h1' : Jac T (u + t • w) *ᵥ (w - t • u) = (c * (1 + t ^ 2)) • (w - t • u) := by
      funext l
      have hdot : ∀ z : V, z ⬝ᵥ (Jac T (u + t • w) *ᵥ (w - t • u)) =
          z ⬝ᵥ ((c * (1 + t ^ 2)) • (w - t • u)) := by
        intro z
        have z1 : ∀ p q, F4 T u u p q = 0 := fun p q => by linarith [F4_12 h1 u u p q]
        have z2 : ∀ p q, F4 T w w p q = 0 := fun p q => by linarith [F4_12 h1 w w p q]
        have z3 : F4 T w u u z = c * (z ⬝ᵥ w) := by
          rw [← F4_jac, hJw, dotProduct_smul, smul_eq_mul]
        have z4 : F4 T u w w z = c * (z ⬝ᵥ u) := by
          rw [← F4_jac, hJu, dotProduct_smul, smul_eq_mul]
        have z5 : F4 T w u w z = -(c * (z ⬝ᵥ u)) := by rw [F4_12 h1, z4]
        have z6 : F4 T u w u z = -(c * (z ⬝ᵥ w)) := by rw [F4_12 h1, z3]
        rw [F4_jac]
        have hsub : w - t • u = (1 : ℝ) • w + (-t) • u := by module
        have hadd : u + t • w = (1 : ℝ) • u + t • w := by module
        rw [hsub, hadd, F4_add1, F4_add2, F4_add2, F4_add3, F4_add3, F4_add3, F4_add3]
        simp only [z1, z2, z3, z4, z5, z6, dotProduct_smul, dotProduct_add, smul_eq_mul]
        ring
      simpa [single_one_dotProduct] using hdot (Pi.single l 1)
    have hsc : Jac T v = (1 + t ^ 2)⁻¹ • Jac T (u + t • w) := by
      ext l i
      simp only [Jac, v, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have : s⁻¹ * s⁻¹ = (1 + t ^ 2)⁻¹ := by rw [← mul_inv, hss]
      linear_combination ((u + t • w) j * (u + t • w) k * T i j k l) * this
    rw [hsc, smul_mulVec, h1', smul_smul,
      show (1 + t ^ 2)⁻¹ * (c * (1 + t ^ 2)) = c by field_simp]
  -- Since Jac T v = a P + b Q + c R and c ∉ {0, a, b}, any c-eigenvector of Jac T v is fixed by R v.
  obtain ⟨-, -, -, iP, iQ, iR, oPQ, oPR, oQR, -, -, -, hJ⟩ := hspec v hv
  have hQP : Q v * P v = 0 := by
    have := congrArg Matrix.transpose oPQ
    obtain ⟨sP, sQ, -, -, -, -, -, -, -, -, -, -, -⟩ := hspec v hv
    simpa [transpose_mul, sP, sQ] using this
  have hRP : R v * P v = 0 := by
    have := congrArg Matrix.transpose oPR
    obtain ⟨sP, -, sR, -, -, -, -, -, -, -, -, -, -⟩ := hspec v hv
    simpa [transpose_mul, sP, sR] using this
  have hRQ : R v * Q v = 0 := by
    have := congrArg Matrix.transpose oQR
    obtain ⟨-, sQ, sR, -, -, -, -, -, -, -, -, -, -⟩ := hspec v hv
    simpa [transpose_mul, sQ, sR] using this
  let x : V := w - t • u
  have hP0 : P v *ᵥ x = 0 := by
    have h1 := congrArg (P v *ᵥ ·) hJv
    rw [mulVec_mulVec, hJ, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, iP, oPQ, oPR, smul_zero, smul_zero, add_zero, add_zero, smul_mulVec,
      mulVec_smul] at h1
    have h2 : (a - c) • (P v *ᵥ x) = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (by linarith)
  have hQ0 : Q v *ᵥ x = 0 := by
    have h1 := congrArg (Q v *ᵥ ·) hJv
    rw [mulVec_mulVec, hJ, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, hQP, iQ, oQR, smul_zero, smul_zero, zero_add, add_zero, smul_mulVec,
      mulVec_smul] at h1
    have h2 : (b - c) • (Q v *ᵥ x) = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hbc)
  have hR1 : c • (R v *ᵥ x) = c • x := by
    have h1 := hJv
    rw [hJ, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, hP0, hQ0,
      smul_zero, smul_zero, zero_add, zero_add] at h1
    exact h1
  exact (smul_right_injective V hc.ne') hR1

/-- Elementary classification of real polynomials g0, g1 of degree <= 3 with g0^2 + g1^2 = (1 + t^2)^2
and g0(0) + I * g1(0) = cos θ + I * sin θ. -/
private lemma circle_poly_class (θ : ℝ) (p0 p1 : Polynomial ℝ)
    (hd0 : p0.natDegree ≤ 3) (hd1 : p1.natDegree ≤ 3)
    (he0 : p0.eval 0 = Real.cos θ) (he1 : p1.eval 0 = Real.sin θ)
    (hsq : ∀ t : ℝ, (p0.eval t) ^ 2 + (p1.eval t) ^ 2 = (1 + t ^ 2) ^ 2) :
    let a1 : ℝ := -Real.sin θ * p0.coeff 1 + Real.cos θ * p1.coeff 1
    let a2 : ℝ := Real.cos θ * p0.coeff 2 + Real.sin θ * p1.coeff 2
    let b1 : ℝ := Real.cos θ * p0.coeff 1 + Real.sin θ * p1.coeff 1
    let b2 : ℝ := -Real.sin θ * p0.coeff 2 + Real.cos θ * p1.coeff 2
    b1 = 0 ∧ p0.coeff 3 = 0 ∧ p1.coeff 3 = 0 ∧
      ((a1 = 0 ∧ a2 = 1 ∧ b2 = 0) ∨ (a1 = 2 ∧ a2 = -1 ∧ b2 = 0) ∨ (a1 = -2 ∧ a2 = -1 ∧ b2 = 0)) := by
  let q0 : Polynomial ℝ := Polynomial.C (Real.cos θ) * p0 + Polynomial.C (Real.sin θ) * p1
  let q1 : Polynomial ℝ := Polynomial.C (-Real.sin θ) * p0 + Polynomial.C (Real.cos θ) * p1
  have hcs := Real.cos_sq_add_sin_sq θ
  have hqsq : ∀ t : ℝ, (q0.eval t) ^ 2 + (q1.eval t) ^ 2 = (1 + t ^ 2) ^ 2 := by
    intro t
    have h1 : (q0.eval t) ^ 2 + (q1.eval t) ^ 2 =
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((p0.eval t) ^ 2 + (p1.eval t) ^ 2) := by
      simp only [q0, q1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [h1, hcs, one_mul, hsq t]
  have hq0_0 : q0.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [q0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, he0, he1]
    linear_combination hcs
  have hq1_0 : q1.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [q1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, he0, he1]
    ring
  have hqd0 : q0.natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hd0
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hd1
  have hqd1 : q1.natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hd0
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hd1
  have hexp : ∀ q : Polynomial ℝ, q.natDegree ≤ 3 →
      q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X +
          Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (q.coeff 3) * Polynomial.X ^ 3 := by
    intro q hq
    ext k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with
      rfl | rfl | rfl | rfl | hk
    · simp [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    · simp [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    · simp [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    · simp [Polynomial.coeff_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow]
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have h2 : k ≠ 2 := by omega
      have h3 : k ≠ 3 := by omega
      simp [h0, h1, h2, h3]
  have hpoly : q0 ^ 2 + q1 ^ 2 = (1 + Polynomial.X ^ 2) ^ 2 := by
    refine Polynomial.funext fun t => ?_
    simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X] using hqsq t
  set u1 := q0.coeff 1
  set u2 := q0.coeff 2
  set u3 := q0.coeff 3
  set v1 := q1.coeff 1
  set v2 := q1.coeff 2
  set v3 := q1.coeff 3
  have hq0_eq : q0 = Polynomial.C 1 + Polynomial.C u1 * Polynomial.X +
      Polynomial.C u2 * Polynomial.X ^ 2 + Polynomial.C u3 * Polynomial.X ^ 3 := by
    rw [← hq0_0]; exact hexp q0 hqd0
  have hq1_eq : q1 = Polynomial.C v1 * Polynomial.X +
      Polynomial.C v2 * Polynomial.X ^ 2 + Polynomial.C v3 * Polynomial.X ^ 3 := by
    have := hexp q1 hqd1
    rw [hq1_0, map_zero, zero_add] at this
    exact this
  have hcoeff : ∀ k : ℕ, (q0 ^ 2 + q1 ^ 2).coeff k = ((1 + Polynomial.X ^ 2) ^ 2).coeff k := fun k =>
    congrArg (fun f => f.coeff k) hpoly
  have hrhs : (1 + Polynomial.X ^ 2 : Polynomial ℝ) ^ 2 =
      Polynomial.C 1 + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  have hlhs : q0 ^ 2 + q1 ^ 2 =
      Polynomial.C 1 +
      Polynomial.C (2 * u1) * Polynomial.X +
      Polynomial.C (u1 ^ 2 + 2 * u2 + v1 ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * u1 * u2 + 2 * u3 + 2 * v1 * v2) * Polynomial.X ^ 3 +
      Polynomial.C (u2 ^ 2 + 2 * u1 * u3 + v2 ^ 2 + 2 * v1 * v3) * Polynomial.X ^ 4 +
      Polynomial.C (2 * u2 * u3 + 2 * v2 * v3) * Polynomial.X ^ 5 +
      Polynomial.C (u3 ^ 2 + v3 ^ 2) * Polynomial.X ^ 6 := by
    rw [hq0_eq, hq1_eq]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hc1 := hcoeff 1
  have hc2 := hcoeff 2
  have hc3 := hcoeff 3
  have hc4 := hcoeff 4
  have hc6 := hcoeff 6
  rw [hlhs, hrhs] at hc1 hc2 hc3 hc4 hc6
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow] at hc1 hc2 hc3 hc4 hc6
  norm_num at hc1 hc2 hc3 hc4 hc6
  have hu3 : u3 = 0 := by nlinarith [sq_nonneg u3, sq_nonneg v3]
  have hv3 : v3 = 0 := by nlinarith [sq_nonneg u3, sq_nonneg v3]
  have hu1 : u1 = 0 := by linarith
  have hp3_0 : p0.coeff 3 = 0 := by
    have hq03 : Real.cos θ * p0.coeff 3 + Real.sin θ * p1.coeff 3 = 0 := by
      simpa [u3, q0, Polynomial.coeff_add, Polynomial.coeff_C_mul] using hu3
    have hq13 : -Real.sin θ * p0.coeff 3 + Real.cos θ * p1.coeff 3 = 0 := by
      simpa [v3, q1, Polynomial.coeff_add, Polynomial.coeff_C_mul] using hv3
    linear_combination Real.cos θ * hq03 - Real.sin θ * hq13 - p0.coeff 3 * hcs
  have hp3_1 : p1.coeff 3 = 0 := by
    have hq03 : Real.cos θ * p0.coeff 3 + Real.sin θ * p1.coeff 3 = 0 := by
      simpa [u3, q0, Polynomial.coeff_add, Polynomial.coeff_C_mul] using hu3
    have hq13 : -Real.sin θ * p0.coeff 3 + Real.cos θ * p1.coeff 3 = 0 := by
      simpa [v3, q1, Polynomial.coeff_add, Polynomial.coeff_C_mul] using hv3
    linear_combination Real.sin θ * hq03 + Real.cos θ * hq13 - p1.coeff 3 * hcs
  have hq_c : u1 = Real.cos θ * p0.coeff 1 + Real.sin θ * p1.coeff 1 ∧
      v1 = -Real.sin θ * p0.coeff 1 + Real.cos θ * p1.coeff 1 ∧
      u2 = Real.cos θ * p0.coeff 2 + Real.sin θ * p1.coeff 2 ∧
      v2 = -Real.sin θ * p0.coeff 2 + Real.cos θ * p1.coeff 2 := by
    simp [u1, v1, u2, v2, q0, q1, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  rw [hu1] at hc2 hc3 hc4
  rw [hu3] at hc3 hc4
  rw [hv3] at hc4
  refine ⟨hq_c.1 ▸ hu1, hp3_0, hp3_1, ?_⟩
  rw [← hq_c.2.1, ← hq_c.2.2.1, ← hq_c.2.2.2]
  have h2' : 2 * u2 + v1 ^ 2 = 2 := by linear_combination hc2
  have h3' : v1 * v2 = 0 := by linear_combination hc3 / 2
  have h4' : u2 ^ 2 + v2 ^ 2 = 1 := by linear_combination hc4
  by_cases hv1 : v1 = 0
  · left
    have hu2 : u2 = 1 := by rw [hv1] at h2'; linarith
    have hv2 : v2 = 0 := by
      rw [hu2] at h4'
      exact sq_eq_zero_iff.1 (by linarith)
    exact ⟨hv1, hu2, hv2⟩
  · have hv2 : v2 = 0 := (mul_eq_zero.1 h3').resolve_left hv1
    have hu2_sq : (u2 - 1) * (u2 + 1) = 0 := by rw [hv2] at h4'; linear_combination h4'
    rcases mul_eq_zero.1 hu2_sq with h | h
    · exfalso
      have hu2 : u2 = 1 := by linarith
      rw [hu2] at h2'
      exact hv1 (sq_eq_zero_iff.1 (by linarith))
    · have hu2 : u2 = -1 := by linarith
      have hv1_sq : (v1 - 2) * (v1 + 2) = 0 := by rw [hu2] at h2'; linear_combination h2'
      rcases mul_eq_zero.1 hv1_sq with h' | h'
      · exact Or.inr (Or.inl ⟨by linarith, hu2, hv2⟩)
      · exact Or.inr (Or.inr ⟨by linarith, hu2, hv2⟩)

private lemma eval_line_poly (p : MvPolynomial (Fin 16) ℝ) (hp : p.IsHomogeneous 3) (u w : V) :
    ∃ f : Polynomial ℝ, f.natDegree ≤ 3 ∧ ∀ t : ℝ, f.eval t = eval (u + t • w) p := by
  let f : Polynomial ℝ :=
    MvPolynomial.aeval (fun j => Polynomial.C (u j) + Polynomial.C (w j) * Polynomial.X) p
  refine ⟨f, ?_, fun t => ?_⟩
  · have hdeg : ∀ m ∈ p.support,
        (Polynomial.C (p.coeff m) * ∏ j : Fin 16,
          (Polynomial.C (u j) + Polynomial.C (w j) * Polynomial.X) ^ m j).natDegree ≤ 3 := by
      intro m hm
      have hsum : ∑ j : Fin 16, m j = 3 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp (mem_support_iff.1 hm)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have h1 : ∀ j : Fin 16,
          ((Polynomial.C (u j) + Polynomial.C (w j) * Polynomial.X) ^ m j).natDegree ≤ m j := by
        intro j
        refine le_trans (Polynomial.natDegree_pow_le) ?_
        have hlin : (Polynomial.C (u j) + Polynomial.C (w j) * Polynomial.X).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · simp
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        exact (Nat.mul_le_mul_left (m j) hlin).trans (by simp)
      exact (Finset.sum_le_sum fun j _ => h1 j).trans (by omega)
    have hf_sum : f = ∑ m ∈ p.support, Polynomial.C (p.coeff m) *
        ∏ j : Fin 16, (Polynomial.C (u j) + Polynomial.C (w j) * Polynomial.X) ^ m j := by
      dsimp only [f]
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [monomial_eq, map_mul, aeval_C, Polynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype m (fun j e => X j ^ e) (fun _ => pow_zero _), map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow, aeval_X]
    rw [hf_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le p.support _ hdeg
  · have hcomp := MvPolynomial.map_aeval
      (fun j => Polynomial.C (u j) + Polynomial.C (w j) * Polynomial.X)
      (Polynomial.evalRingHom t) p
    change Polynomial.evalRingHom t f = eval (u + t • w) p
    rw [hcomp, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext r; simp
    · funext j
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

private lemma poly_eval_deg3 (p : Polynomial ℝ) (hp : p.natDegree ≤ 3) (x : ℝ) :
    p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp [Finset.sum_range_succ]

private lemma continuous_eval_circle (p : MvPolynomial (Fin 16) ℝ) (u w0 w1 : V) (x : ℝ) :
    Continuous fun φ : ℝ => eval (u + x • (Real.cos φ • w0 + Real.sin φ • w1)) p := by
  have hcw : Continuous fun φ : ℝ => Real.cos φ • w0 + Real.sin φ • w1 :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  exact (MvPolynomial.continuous_eval p).comp (continuous_const.add (hcw.const_smul x))

theorem solve_H1 :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R2.H1 := by
  intro T a b c P Q R hT hord hspec W hWhom hWsq hWort hWR θ u hu t
  obtain ⟨hT1, hT2, hT3⟩ := hT
  have hspec' : ∀ v : V, ∑ i, v i * v i = 1 →
      (P v).transpose = P v ∧ (Q v).transpose = Q v ∧ (R v).transpose = R v ∧
      P v * P v = P v ∧ Q v * Q v = Q v ∧ R v * R v = R v ∧
      P v * Q v = 0 ∧ P v * R v = 0 ∧ Q v * R v = 0 ∧
      (P v).trace = 3 ∧ (Q v).trace = 3 ∧ (R v).trace = 2 ∧
      Jac T v = a • P v + b • Q v + c • R v := hspec
  have hcR : Continuous fun v : {v : V // ∑ i, v i * v i = 1} => R v.1 := by
    have heq : (fun v : {v : V // ∑ i, v i * v i = 1} => R v.1) =
        fun v => ∑ s : Fin 2, vecMulVec (fun i => eval v.1 (W s i)) (fun i => eval v.1 (W s i)) :=
      funext fun v => hWR v.1 v.2
    rw [heq]
    refine continuous_finsetSum _ fun s _ => continuous_pi fun l => continuous_pi fun i => ?_
    simp only [vecMulVec_apply]
    exact ((MvPolynomial.continuous_eval (W s l)).comp continuous_subtype_val).mul
      ((MvPolynomial.continuous_eval (W s i)).comp continuous_subtype_val)
  have hu' : u ⬝ᵥ u = 1 := hu
  let w0 : V := fun i => eval u (W 0 i)
  let w1 : V := fun i => eval u (W 1 i)
  have hw00 : w0 ⬝ᵥ w0 = 1 := by
    have h0 := congrArg (eval u) (hWsq 0 0)
    rw [if_pos rfl, map_sum, map_pow, q_eval, hu', one_pow] at h0
    rw [← h0]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  have hw11 : w1 ⬝ᵥ w1 = 1 := by
    have h0 := congrArg (eval u) (hWsq 1 1)
    rw [if_pos rfl, map_sum, map_pow, q_eval, hu', one_pow] at h0
    rw [← h0]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  have hw01 : w0 ⬝ᵥ w1 = 0 := by
    have h0 := congrArg (eval u) (hWsq 0 1)
    have hne : (0 : Fin 2) ≠ 1 := by decide
    rw [if_neg hne, map_sum, map_zero] at h0
    rw [← h0]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  have hw10 : w1 ⬝ᵥ w0 = 0 := by rw [dotProduct_comm]; exact hw01
  have huw0 : u ⬝ᵥ w0 = 0 := by
    have h0 := congrArg (eval u) (hWort 0)
    rw [map_sum, map_zero] at h0
    rw [← h0]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_X]
  have huw1 : u ⬝ᵥ w1 = 0 := by
    have h0 := congrArg (eval u) (hWort 1)
    rw [map_sum, map_zero] at h0
    rw [← h0]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_X]
  let w : ℝ → V := fun φ => Real.cos φ • w0 + Real.sin φ • w1
  have hw_unit : ∀ φ : ℝ, ∑ i, w φ i * w φ i = 1 := by
    intro φ
    change w φ ⬝ᵥ w φ = 1
    simp only [w, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hw00, hw11,
      hw01, hw10, smul_eq_mul]
    linear_combination Real.cos_sq_add_sin_sq φ
  have huw_zero : ∀ φ : ℝ, u ⬝ᵥ w φ = 0 := by
    intro φ
    simp only [w, dotProduct_add, dotProduct_smul, huw0, huw1, smul_eq_mul]; ring
  have hRw_fix : ∀ φ : ℝ, R u *ᵥ w φ = w φ := by
    intro φ
    rw [hWR u hu, Fin.sum_univ_two, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
    have d0 : w0 ⬝ᵥ w φ = Real.cos φ := by
      simp only [w, dotProduct_add, dotProduct_smul, hw00, hw01, smul_eq_mul]; ring
    have d1 : w1 ⬝ᵥ w φ = Real.sin φ := by
      simp only [w, dotProduct_add, dotProduct_smul, hw10, hw11, smul_eq_mul]; ring
    change MulOpposite.op (w0 ⬝ᵥ w φ) • w0 + MulOpposite.op (w1 ⬝ᵥ w φ) • w1 = w φ
    rw [d0, d1]
    funext i
    simp [w, mul_comm]
  let gPoly : ℝ → Fin 2 → Polynomial ℝ := fun φ s =>
    ∑ i : Fin 16, Polynomial.C (w φ i) *
      MvPolynomial.aeval (fun j => Polynomial.C (u j) + Polynomial.C (w φ j) * Polynomial.X) (W s i)
  have hg_eval : ∀ φ s x, (gPoly φ s).eval x = (fun i => eval (u + x • w φ) (W s i)) ⬝ᵥ w φ := by
    intro φ s x
    simp only [gPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcomp := MvPolynomial.map_aeval
      (fun j => Polynomial.C (u j) + Polynomial.C (w φ j) * Polynomial.X)
      (Polynomial.evalRingHom x) (W s i)
    have hev : (MvPolynomial.aeval (fun j => Polynomial.C (u j) + Polynomial.C (w φ j) * Polynomial.X)
        (W s i)).eval x = eval (u + x • w φ) (W s i) := by
      change Polynomial.evalRingHom x _ = eval (u + x • w φ) (W s i)
      rw [hcomp, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
      congr 1
      · ext r; simp
      · funext j
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rw [hev, mul_comm]
  have hg_deg : ∀ φ s, (gPoly φ s).natDegree ≤ 3 := by
    intro φ s
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    obtain ⟨f, hfdeg, hfev⟩ := eval_line_poly (W s i) (hWhom s i) u (w φ)
    have hfeq : MvPolynomial.aeval
        (fun j => Polynomial.C (u j) + Polynomial.C (w φ j) * Polynomial.X) (W s i) = f := by
      refine Polynomial.funext fun x => ?_
      rw [hfev x]
      have hcomp := MvPolynomial.map_aeval
        (fun j => Polynomial.C (u j) + Polynomial.C (w φ j) * Polynomial.X)
        (Polynomial.evalRingHom x) (W s i)
      change Polynomial.evalRingHom x _ = _
      rw [hcomp, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
      congr 1
      · ext r; simp
      · funext j
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rw [hfeq]; exact hfdeg
  have hg_sq : ∀ φ x, ((gPoly φ 0).eval x) ^ 2 + ((gPoly φ 1).eval x) ^ 2 = (1 + x ^ 2) ^ 2 := by
    intro φ x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    let sc : ℝ := Real.sqrt (1 + x ^ 2)
    have hsc : sc * sc = 1 + x ^ 2 := Real.mul_self_sqrt hpos.le
    obtain ⟨hv, hRv⟩ := great_circle_R hT1 hT2 hT3 hord hspec' hcR hu (hw_unit φ)
      (huw_zero φ) (hRw_fix φ) x
    set v : V := sc⁻¹ • (u + x • w φ)
    have hdot : (w φ - x • u) ⬝ᵥ (R v *ᵥ (w φ - x • u)) = 1 + x ^ 2 := by
      rw [hRv]
      have hwu' : w φ ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw_zero φ
      have hww' : w φ ⬝ᵥ w φ = 1 := hw_unit φ
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hu', hww',
        huw_zero φ, hwu', smul_eq_mul]
      ring
    have hsc3 : ∀ s : Fin 2, (fun i => eval v (W s i)) = (sc⁻¹ ^ 3) • fun i => eval (u + x • w φ) (W s i) := by
      intro s; funext i
      have h1 := eval_scale_hom (hWhom s i) sc⁻¹ (u + x • w φ)
      exact h1
    have hW_dot : ∀ s : Fin 2,
        (fun i => eval (u + x • w φ) (W s i)) ⬝ᵥ (w φ - x • u) =
          (1 + x ^ 2) * (gPoly φ s).eval x := by
      intro s
      have hort : (u + x • w φ) ⬝ᵥ (fun i => eval (u + x • w φ) (W s i)) = 0 := by
        have h0 := congrArg (eval (u + x • w φ)) (hWort s)
        rw [map_sum, map_zero] at h0
        rw [← h0]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_X]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at hort
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm _ u, hg_eval]
      have hcomm : w φ ⬝ᵥ (fun i => eval (u + x • w φ) (W s i)) =
          (fun i => eval (u + x • w φ) (W s i)) ⬝ᵥ w φ := dotProduct_comm _ _
      rw [hcomm] at hort
      linear_combination -x * hort
    rw [hWR v hv, Fin.sum_univ_two, add_mulVec, dotProduct_add, vecMulVec_mulVec, vecMulVec_mulVec,
      dotProduct_smul, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, MulOpposite.unop_op, hsc3 0, hsc3 1, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (w φ - x • u), dotProduct_comm (w φ - x • u), hW_dot 0, hW_dot 1] at hdot
    have hsc6 : (sc⁻¹ ^ 3) * (sc⁻¹ ^ 3) = ((1 + x ^ 2) ^ 3)⁻¹ := by
      have : (sc⁻¹ * sc⁻¹) ^ 3 = (sc⁻¹ ^ 3) * (sc⁻¹ ^ 3) := by ring
      rw [← this, ← mul_inv, hsc, inv_pow]
    have halg : (sc⁻¹ ^ 3) * (sc⁻¹ ^ 3) * ((1 + x ^ 2) ^ 2 *
        (((gPoly φ 0).eval x) ^ 2 + ((gPoly φ 1).eval x) ^ 2)) = 1 + x ^ 2 := by
      linear_combination hdot
    rw [hsc6] at halg
    have hne : (1 + x ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hpos.ne'
    have hmul := congrArg ((1 + x ^ 2) ^ 3 * ·) halg
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
    have hmul2 : (1 + x ^ 2) ^ 2 * (((gPoly φ 0).eval x) ^ 2 + ((gPoly φ 1).eval x) ^ 2) =
        (1 + x ^ 2) ^ 2 * (1 + x ^ 2) ^ 2 := by linear_combination hmul
    exact mul_left_cancel₀ (pow_ne_zero 2 hpos.ne') hmul2
  have hg_zero : ∀ φ : ℝ, (gPoly φ 0).eval 0 = Real.cos φ ∧ (gPoly φ 1).eval 0 = Real.sin φ := by
    intro φ
    rw [hg_eval, hg_eval]
    simp only [zero_smul, add_zero, w, dotProduct_add, dotProduct_smul, smul_eq_mul]
    change (Real.cos φ * (w0 ⬝ᵥ w0) + Real.sin φ * (w0 ⬝ᵥ w1) = Real.cos φ) ∧
      (Real.cos φ * (w1 ⬝ᵥ w0) + Real.sin φ * (w1 ⬝ᵥ w1) = Real.sin φ)
    rw [hw00, hw11, hw01, hw10]
    constructor <;> ring
  have hcl_all : ∀ φ : ℝ,
      (Real.cos φ * (gPoly φ 0).coeff 1 + Real.sin φ * (gPoly φ 1).coeff 1) = 0 ∧
      (gPoly φ 0).coeff 3 = 0 ∧ (gPoly φ 1).coeff 3 = 0 ∧
      (((-Real.sin φ * (gPoly φ 0).coeff 1 + Real.cos φ * (gPoly φ 1).coeff 1) = 0 ∧
        (Real.cos φ * (gPoly φ 0).coeff 2 + Real.sin φ * (gPoly φ 1).coeff 2) = 1 ∧
        (-Real.sin φ * (gPoly φ 0).coeff 2 + Real.cos φ * (gPoly φ 1).coeff 2) = 0) ∨
       ((-Real.sin φ * (gPoly φ 0).coeff 1 + Real.cos φ * (gPoly φ 1).coeff 1) = 2 ∧
        (Real.cos φ * (gPoly φ 0).coeff 2 + Real.sin φ * (gPoly φ 1).coeff 2) = -1 ∧
        (-Real.sin φ * (gPoly φ 0).coeff 2 + Real.cos φ * (gPoly φ 1).coeff 2) = 0) ∨
       ((-Real.sin φ * (gPoly φ 0).coeff 1 + Real.cos φ * (gPoly φ 1).coeff 1) = -2 ∧
        (Real.cos φ * (gPoly φ 0).coeff 2 + Real.sin φ * (gPoly φ 1).coeff 2) = -1 ∧
        (-Real.sin φ * (gPoly φ 0).coeff 2 + Real.cos φ * (gPoly φ 1).coeff 2) = 0)) :=
    fun φ => circle_poly_class φ (gPoly φ 0) (gPoly φ 1) (hg_deg φ 0) (hg_deg φ 1)
      (hg_zero φ).1 (hg_zero φ).2 (hg_sq φ)
  let a1 : ℝ → ℝ := fun φ =>
    -Real.sin φ * (gPoly φ 0).coeff 1 + Real.cos φ * (gPoly φ 1).coeff 1
  have ha1_vals : ∀ φ : ℝ, a1 φ = 0 ∨ a1 φ = 2 ∨ a1 φ = -2 := by
    intro φ
    rcases (hcl_all φ).2.2.2 with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hc3z : ∀ (φ : ℝ) (s : Fin 2), (gPoly φ s).coeff 3 = 0 := by
    intro φ s
    fin_cases s
    · exact (hcl_all φ).2.1
    · exact (hcl_all φ).2.2.1
  have ha1_cont : Continuous a1 := by
    have hcoeff1 : ∀ s : Fin 2, Continuous fun φ : ℝ => (gPoly φ s).coeff 1 := by
      intro s
      have heq : (fun φ : ℝ => (gPoly φ s).coeff 1) =
          fun φ => ((gPoly φ s).eval 1 - (gPoly φ s).eval (-1)) / 2 := by
        funext φ
        have h1 := poly_eval_deg3 (gPoly φ s) (hg_deg φ s) 1
        have hm1 := poly_eval_deg3 (gPoly φ s) (hg_deg φ s) (-1)
        have hc3 := hc3z φ s
        rw [hc3] at h1 hm1
        linarith
      rw [heq]
      have hcont_ev : ∀ x : ℝ, Continuous fun φ : ℝ => (gPoly φ s).eval x := by
        intro x
        have : (fun φ : ℝ => (gPoly φ s).eval x) =
            fun φ => ∑ i : Fin 16, eval (u + x • w φ) (W s i) * w φ i :=
          funext fun φ => hg_eval φ s x
        rw [this]
        have hcw : Continuous w :=
          (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
        refine continuous_finsetSum _ fun i _ => ?_
        exact (continuous_eval_circle (W s i) u w0 w1 x).mul ((continuous_apply i).comp hcw)
      exact ((hcont_ev 1).sub (hcont_ev (-1))).div_const 2
    exact (Real.continuous_sin.neg.mul (hcoeff1 0)).add (Real.continuous_cos.mul (hcoeff1 1))
  have ha1_const : ∀ φ : ℝ, a1 φ = a1 0 := by
    intro φ
    by_contra hne
    have hrange : Set.range a1 ⊆ ({0, 2, -2} : Set ℝ) := by
      rintro _ ⟨x, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ha1_vals x
    have hconn : IsConnected (Set.range a1) := isConnected_range ha1_cont
    have hmem0 : a1 0 ∈ Set.range a1 := ⟨0, rfl⟩
    have hmem1 : a1 φ ∈ Set.range a1 := ⟨φ, rfl⟩
    have hmid : ∃ y : ℝ, y ∉ ({0, 2, -2} : Set ℝ) ∧
        ((a1 0 < y ∧ y < a1 φ) ∨ (a1 φ < y ∧ y < a1 0)) := by
      rcases ha1_vals 0 with h0 | h0 | h0 <;> rcases ha1_vals φ with h1 | h1 | h1 <;>
        rw [h0, h1] at hne ⊢
      · exact absurd rfl hne
      · exact ⟨1, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨-1, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨1, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
      · exact absurd rfl hne
      · exact ⟨1, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨-1, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨1, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
      · exact absurd rfl hne
    obtain ⟨y, hy_not, hy_bet⟩ := hmid
    have hy_mem : y ∈ Set.range a1 := by
      rcases le_total 0 φ with hle | hle
      · rcases hy_bet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨z, -, hz⟩ := intermediate_value_Icc hle ha1_cont.continuousOn ⟨h1.le, h2.le⟩
          exact ⟨z, hz⟩
        · obtain ⟨z, -, hz⟩ := intermediate_value_Icc' hle ha1_cont.continuousOn ⟨h1.le, h2.le⟩
          exact ⟨z, hz⟩
      · rcases hy_bet with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨z, -, hz⟩ := intermediate_value_Icc' hle ha1_cont.continuousOn ⟨h1.le, h2.le⟩
          exact ⟨z, hz⟩
        · obtain ⟨z, -, hz⟩ := intermediate_value_Icc hle ha1_cont.continuousOn ⟨h1.le, h2.le⟩
          exact ⟨z, hz⟩
    exact hy_not (hrange hy_mem)
  have ha1_pi : a1 Real.pi = -a1 0 := by
    have hw_pi : w Real.pi = -w 0 := by
      funext i; simp [w, Real.cos_pi, Real.sin_pi]
    have hg_pi : ∀ s x, (gPoly Real.pi s).eval (-x) = -(gPoly 0 s).eval x := by
      intro s x
      rw [hg_eval, hg_eval, hw_pi]
      have harg : u + (-x) • (-w 0) = u + x • w 0 := by module
      rw [harg, dotProduct_neg]
    have hcoeff1_pi : ∀ s : Fin 2, (gPoly Real.pi s).coeff 1 = (gPoly 0 s).coeff 1 := by
      intro s
      have hc3_0 : (gPoly 0 s).coeff 3 = 0 := hc3z 0 s
      have hc3_P : (gPoly Real.pi s).coeff 3 = 0 := hc3z Real.pi s
      have h1 := hg_pi s 1
      have hm1 := hg_pi s (-1)
      rw [poly_eval_deg3 (gPoly Real.pi s) (hg_deg Real.pi s) (-1),
        poly_eval_deg3 (gPoly 0 s) (hg_deg 0 s) 1, hc3_0, hc3_P] at h1
      rw [show -(-1 : ℝ) = 1 by norm_num, poly_eval_deg3 (gPoly Real.pi s) (hg_deg Real.pi s) 1,
        poly_eval_deg3 (gPoly 0 s) (hg_deg 0 s) (-1), hc3_0, hc3_P] at hm1
      linarith
    simp only [a1, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, hcoeff1_pi 1]
    ring
  have ha1_zero : a1 θ = 0 := by
    have h0 : a1 0 = 0 := by linarith [ha1_const Real.pi, ha1_pi]
    rw [ha1_const θ, h0]
  have hcl := hcl_all θ
  have hcase : (-Real.sin θ * (gPoly θ 0).coeff 1 + Real.cos θ * (gPoly θ 1).coeff 1 = 0) ∧
      (Real.cos θ * (gPoly θ 0).coeff 2 + Real.sin θ * (gPoly θ 1).coeff 2 = 1) ∧
      (-Real.sin θ * (gPoly θ 0).coeff 2 + Real.cos θ * (gPoly θ 1).coeff 2 = 0) := by
    rcases hcl.2.2.2 with h | h | h
    · exact h
    · exfalso; have : a1 θ = 2 := h.1; linarith
    · exfalso; have : a1 θ = -2 := h.1; linarith
  have hcs := Real.cos_sq_add_sin_sq θ
  have hc1_0 : (gPoly θ 0).coeff 1 = 0 := by
    linear_combination Real.cos θ * hcl.1 - Real.sin θ * hcase.1 - (gPoly θ 0).coeff 1 * hcs
  have hc1_1 : (gPoly θ 1).coeff 1 = 0 := by
    linear_combination Real.sin θ * hcl.1 + Real.cos θ * hcase.1 - (gPoly θ 1).coeff 1 * hcs
  have hc2_0 : (gPoly θ 0).coeff 2 = Real.cos θ := by
    linear_combination Real.cos θ * hcase.2.1 - Real.sin θ * hcase.2.2 - (gPoly θ 0).coeff 2 * hcs
  have hc2_1 : (gPoly θ 1).coeff 2 = Real.sin θ := by
    linear_combination Real.sin θ * hcase.2.1 + Real.cos θ * hcase.2.2 - (gPoly θ 1).coeff 2 * hcs
  have hg_exact : (gPoly θ 0).eval t = Real.cos θ * (1 + t ^ 2) ∧
      (gPoly θ 1).eval t = Real.sin θ * (1 + t ^ 2) := by
    have hc0_0 : (gPoly θ 0).coeff 0 = Real.cos θ := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact (hg_zero θ).1
    have hc0_1 : (gPoly θ 1).coeff 0 = Real.sin θ := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact (hg_zero θ).2
    constructor
    · rw [poly_eval_deg3 (gPoly θ 0) (hg_deg θ 0) t, hc0_0, hc1_0, hc2_0, hcl.2.1]; ring
    · rw [poly_eval_deg3 (gPoly θ 1) (hg_deg θ 1) t, hc0_1, hc1_1, hc2_1, hcl.2.2.1]; ring
  -- Now reconstruct Wθ(u + t * w θ) = (1 + t^2) * (w θ - t * u) from R v *v (w θ - t * u) = w θ - t * u!
  have hpos : 0 < 1 + t ^ 2 := by positivity
  let sc : ℝ := Real.sqrt (1 + t ^ 2)
  have hsc : sc * sc = 1 + t ^ 2 := Real.mul_self_sqrt hpos.le
  obtain ⟨hv, hRv⟩ := great_circle_R hT1 hT2 hT3 hord hspec' hcR hu (hw_unit θ)
    (huw_zero θ) (hRw_fix θ) t
  set v : V := sc⁻¹ • (u + t • w θ)
  have hsc3 : ∀ s : Fin 2, (fun i => eval v (W s i)) =
      (sc⁻¹ ^ 3) • fun i => eval (u + t • w θ) (W s i) := fun s =>
    funext fun i => eval_scale_hom (hWhom s i) sc⁻¹ (u + t • w θ)
  have hW_dot : ∀ s : Fin 2,
      (fun i => eval (u + t • w θ) (W s i)) ⬝ᵥ (w θ - t • u) =
        (1 + t ^ 2) * (gPoly θ s).eval t := by
    intro s
    have hort : (u + t • w θ) ⬝ᵥ (fun i => eval (u + t • w θ) (W s i)) = 0 := by
      have h0 := congrArg (eval (u + t • w θ)) (hWort s)
      rw [map_sum, map_zero] at h0
      rw [← h0]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_X]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at hort
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm _ u, hg_eval]
    have hcomm : w θ ⬝ᵥ (fun i => eval (u + t • w θ) (W s i)) =
        (fun i => eval (u + t • w θ) (W s i)) ⬝ᵥ w θ := dotProduct_comm _ _
    rw [hcomm] at hort
    linear_combination -t * hort
  have hWθ_u : (fun j => eval u (C (Real.cos θ) * W 0 j + C (Real.sin θ) * W 1 j)) = w θ := by
    funext j; simp [w, w0, w1]
  dsimp only
  rw [hWθ_u]
  rw [hWR v hv, Fin.sum_univ_two, add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    hsc3 0, hsc3 1, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    hW_dot 0, hW_dot 1, hg_exact.1, hg_exact.2] at hRv
  have hsc6 : (sc⁻¹ ^ 3) * (sc⁻¹ ^ 3) = ((1 + t ^ 2) ^ 3)⁻¹ := by
    have : (sc⁻¹ * sc⁻¹) ^ 3 = (sc⁻¹ ^ 3) * (sc⁻¹ ^ 3) := by ring
    rw [← this, ← mul_inv, hsc, inv_pow]
  funext i
  have hi := congrFun hRv i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul, map_add, map_mul, eval_C] at hi ⊢
  have h1 : (sc⁻¹ ^ 3 * (sc⁻¹ ^ 3 * ((1 + t ^ 2) * (1 + t ^ 2)))) *
      (Real.cos θ * eval (u + t • w θ) (W 0 i) + Real.sin θ * eval (u + t • w θ) (W 1 i)) =
      w θ i - t * u i := by linear_combination hi
  have hcoef : sc⁻¹ ^ 3 * (sc⁻¹ ^ 3 * ((1 + t ^ 2) * (1 + t ^ 2))) = (1 + t ^ 2)⁻¹ := by
    calc sc⁻¹ ^ 3 * (sc⁻¹ ^ 3 * ((1 + t ^ 2) * (1 + t ^ 2)))
        = ((sc⁻¹ ^ 3) * (sc⁻¹ ^ 3)) * (1 + t ^ 2) ^ 2 := by ring
      _ = ((1 + t ^ 2) ^ 3)⁻¹ * (1 + t ^ 2) ^ 2 := by rw [hsc6]
      _ = (1 + t ^ 2)⁻¹ := by field_simp
  rw [hcoef] at h1
  have h2 := congrArg ((1 + t ^ 2) * ·) h1
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
  exact h2

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R2_H1

theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R2.H1 :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R2_H1.solve_H1
