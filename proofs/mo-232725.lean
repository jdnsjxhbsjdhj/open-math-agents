import OMAStatements.S_mo_232725

open Polynomial UniqueFactorizationMonoid FreeAbelianGroup OMA.S_mo_232725
open scoped Classical

namespace P1Cycles

variable {K : Type} [Field K]

private lemma zeros_val (p : K[X]) :
    (finiteZeros p).map Subtype.val = normalizedFactors p := by
  rw [finiteZeros, Multiset.map_map]
  exact Multiset.attach_map_val _

private lemma points_ext {s t : Multiset (AffinePoint K)}
    (h : s.map Subtype.val = t.map Subtype.val) : s = t :=
  Multiset.map_injective Subtype.val_injective h

private lemma zeros_one : finiteZeros (1 : K[X]) = 0 := by
  apply points_ext
  rw [zeros_val, normalizedFactors_one, Multiset.map_zero]

private lemma zeros_point (a : AffinePoint K) : finiteZeros a.val = {a} := by
  apply points_ext
  rw [zeros_val, normalizedFactors_irreducible a.property.2, a.property.1.normalize_eq_self,
    Multiset.map_singleton]

private lemma zeros_mul {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    finiteZeros (p * q) = finiteZeros p + finiteZeros q := by
  apply points_ext
  rw [zeros_val, normalizedFactors_mul hp hq, Multiset.map_add, zeros_val, zeros_val]

private lemma div_mul {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyDiv (p * q) = polyDiv p + polyDiv q := by
  unfold polyDiv
  rw [zeros_mul hp hq, Multiset.map_add, Multiset.sum_add, natDegree_mul hp hq,
    Nat.cast_add, add_smul]
  abel

private lemma div_one : polyDiv (1 : K[X]) = 0 := by
  simp [polyDiv, zeros_one]

private lemma degree_div {p : K[X]} (hp : p ≠ 0) : cycleDegree (polyDiv p) = 0 := by
  have hdeg : ((normalizedFactors p).map natDegree).sum = p.natDegree := by
    rw [← natDegree_multiset_prod _ (zero_notMem_normalizedFactors _),
      prod_normalizedFactors_eq hp]
    exact natDegree_eq_of_degree_eq degree_normalize
  have hfin :
      cycleDegree ((finiteZeros p).map fun a => of (some a)).sum = (p.natDegree : ℤ) := by
    rw [map_multiset_sum, Multiset.map_map, ← hdeg, Nat.cast_multiset_sum,
      ← zeros_val, Multiset.map_map, Multiset.map_map]
    simp [Function.comp_def, cycleDegree]
  rw [polyDiv, map_sub, hfin, map_zsmul]
  simp [cycleDegree]

-- 从任意循环中减去同次数的无穷远点，逐个闭点构造首一分子、分母。
private lemma represent (z : ZeroCycle K) :
    ∃ p q : K[X], p.Monic ∧ q.Monic ∧
      z - cycleDegree z • of none = polyDiv p - polyDiv q := by
  induction z using FreeAbelianGroup.induction_on with
  | zero =>
      exact ⟨1, 1, monic_one, monic_one, by simp⟩
  | of x =>
      cases x with
      | none =>
          exact ⟨1, 1, monic_one, monic_one, by simp [cycleDegree]⟩
      | some a =>
          refine ⟨a.val, 1, a.property.1, monic_one, ?_⟩
          rw [div_one, sub_zero]
          simp [cycleDegree, polyDiv, zeros_point]
  | neg x ih =>
      obtain ⟨p, q, hp, hq, h⟩ := ih
      refine ⟨q, p, hq, hp, ?_⟩
      rw [map_neg, neg_smul, ← neg_sub (polyDiv p) (polyDiv q), ← h]
      abel
  | add x y ihx ihy =>
      obtain ⟨p, q, hp, hq, hx⟩ := ihx
      obtain ⟨r, s, hr, hs, hy⟩ := ihy
      refine ⟨p * r, q * s, hp.mul hr, hq.mul hs, ?_⟩
      rw [div_mul hp.ne_zero hr.ne_zero, div_mul hq.ne_zero hs.ne_zero,
        map_add, add_smul, add_sub_add_comm, hx, hy]
      abel

-- 内层变量是参数 T，外层变量是射影直线的仿射坐标。
private noncomputable def pencil (p q : K[X]) : K[X][X] :=
  C (X : K[X]) * p.map C + C (1 - X : K[X]) * q.map C

private lemma pencil_linear (p q : K[X]) (i : ℕ) :
    ((pencil p q).coeff i).natDegree ≤ 1 := by
  rw [pencil, coeff_add, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map]
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_mul_C_le _ _).trans natDegree_X_le
  · exact (natDegree_mul_C_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (by simp) natDegree_X_le))

-- 两个首一多项式同次时最高系数为 1，否则系数的公因子同时整除 T 和 1 - T。
private lemma pencil_primitive {p q : K[X]} (hp : p.Monic) (hq : q.Monic) :
    (pencil p q).IsPrimitive := by
  intro r hr
  rw [pencil, C_dvd_iff_dvd_coeff] at hr
  simp only [coeff_add, coeff_C_mul, coeff_map] at hr
  have h₁ := hr p.natDegree
  have h₂ := hr q.natDegree
  rw [hp.coeff_natDegree, C_1, mul_one] at h₁
  rw [hq.coeff_natDegree, C_1, mul_one] at h₂
  apply isUnit_of_dvd_one
  have he : (X : K[X]) + (1 - X) = 1 := by abel
  rcases lt_trichotomy p.natDegree q.natDegree with h | h | h
  · rw [coeff_eq_zero_of_natDegree_lt h, C_0, mul_zero, zero_add] at h₂
    have hx := (dvd_add_left (dvd_mul_of_dvd_left h₂ _)).mp h₁
    exact he ▸ dvd_add hx h₂
  · rw [← h, hp.coeff_natDegree, C_1, mul_one, he] at h₂
    exact h₂
  · rw [coeff_eq_zero_of_natDegree_lt h, C_0, mul_zero, add_zero] at h₁
    have hy := (dvd_add_right (dvd_mul_of_dvd_left h₁ _)).mp h₂
    exact he ▸ dvd_add h₁ hy

private lemma specialize_ne_zero {F : K[X][X]} (hF : F.IsPrimitive) (t : K) :
    F.map (evalRingHom t) ≠ 0 := by
  intro h
  apply not_isUnit_X_sub_C t
  apply hF
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff_isRoot, IsRoot, ← coe_evalRingHom, ← coeff_map, h, coeff_zero]

private lemma boundary (F : K[X][X]) :
    fiberCycle F 1 - fiberCycle F 0 =
      polyDiv (F.map (evalRingHom 1)) - polyDiv (F.map (evalRingHom 0)) := by
  simp only [fiberCycle, polyDiv, sub_smul]
  abel

private lemma pencil_boundary (p q : K[X]) :
    fiberCycle (pencil p q) 1 - fiberCycle (pencil p q) 0 = polyDiv p - polyDiv q := by
  have h₁ : (pencil p q).map (evalRingHom 1) = p := by
    ext i
    simp [pencil, coe_evalRingHom]
  have h₀ : (pencil p q).map (evalRingHom 0) = q := by
    ext i
    simp [pencil, coe_evalRingHom]
  rw [boundary, h₁, h₀]

end P1Cycles

open P1Cycles

theorem OMA.solution : type_of% @OMA.S_mo_232725.main := by
  intro K _ z
  have realize : cycleDegree z = 0 →
      ∃ p q : K[X], p.Monic ∧ q.Monic ∧ z = polyDiv p - polyDiv q := by
    intro hz
    obtain ⟨p, q, hp, hq, h⟩ := represent z
    rw [hz, zero_smul, sub_zero] at h
    exact ⟨p, q, hp, hq, h⟩
  constructor
  · constructor
    · rintro ⟨p, q, hp, hq, rfl⟩
      rw [map_sub, degree_div hp, degree_div hq, sub_zero]
    · intro hz
      obtain ⟨p, q, hp, hq, h⟩ := realize hz
      exact ⟨p, q, hp.ne_zero, hq.ne_zero, h⟩
  · constructor
    · intro hz
      obtain ⟨p, q, hp, hq, h⟩ := realize hz
      exact ⟨pencil p q, pencil_primitive hp hq, pencil_linear p q,
        h.trans (pencil_boundary p q).symm⟩
    · rintro ⟨F, hF, _, rfl⟩
      rw [boundary, map_sub, degree_div (specialize_ne_zero hF 1),
        degree_div (specialize_ne_zero hF 0), sub_zero]
