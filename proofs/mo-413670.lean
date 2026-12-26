import OMAStatements.S_mo_413670

open MvPolynomial OMA.S_mo_413670

namespace LocalChart

variable {R : Type} [CommRing R] {n : ℕ}

-- 赋值环上每次比较 w 和 u 的整除性，决定进入哪一个图。
private theorem factorChart {B : Type} [CommRing B] [IsDomain B] [ValuationRing B]
    (hn : 0 < n) (u v w : B) (h : u * v = w ^ n) :
    ∃ (i j : ℕ) (a b : B), i + j + 1 = n ∧ w = a * b ∧
      u = a * w ^ i ∧ v = b * w ^ j := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    by_cases hu : u = 0
    · have hw : w = 0 := by
        apply eq_zero_of_pow_eq_zero (n := n + 1)
        rw [← h, hu, zero_mul]
      exact ⟨n, 0, 0, v, by omega, by simp [hw], by simp [hu], by simp⟩
    rcases ValuationRing.dvd_total u w with ⟨b, hb⟩ | ⟨a, ha⟩
    · refine ⟨0, n, u, b, by omega, hb, by simp, mul_left_cancel₀ hu ?_⟩
      rw [h, pow_succ', ← mul_assoc, hb]
    · cases n with
      | zero => exact ⟨0, 0, u, v, rfl, by simpa using h.symm, by simp, by simp⟩
      | succ m =>
        have hw : w ≠ 0 := by intro h0; exact hu (by rw [ha, h0, zero_mul])
        have hav : a * v = w ^ (m + 1) := by
          apply mul_left_cancel₀ hw
          rw [← mul_assoc, ← ha, h, pow_succ' w (m + 1)]
        obtain ⟨i, j, c, b, hij, hcb, hac, hv⟩ := ih (by omega) a hav
        exact ⟨i + 1, j, c, b, by omega, hcb, by rw [ha, hac, pow_succ]; ring, hv⟩

private noncomputable def term (r : R) (i j k : ℕ) : MvPolynomial (Fin 3) R :=
  C r * X 0 ^ i * X 1 ^ j * X 2 ^ k

private theorem term_eq (r : R) (i j k : ℕ) :
    term r i j k = monomial
      (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k) r := by
  rw [term, C_mul_X_pow_eq_monomial, ← monomial_add_single, ← monomial_add_single]

private theorem byTerms {P : MvPolynomial (Fin 3) R → Prop}
    (f : MvPolynomial (Fin 3) R) (ht : ∀ r i j k, P (term r i j k))
    (ha : ∀ a b, P a → P b → P (a + b)) : P f := by
  refine MvPolynomial.induction_on' f ?_ ha
  intro s r
  have hs : Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) +
      Finsupp.single 2 (s 2) = s := by
    ext l
    fin_cases l <;> simp
  simpa only [term_eq, hs] using ht r (s 0) (s 1) (s 2)

private theorem fixedProduct (d : Rˣ) :
    diagonal d (X 0 * X 1) = X 0 * X 1 := by
  have hc : (C (d : R) : MvPolynomial (Fin 3) R) * C (↑(d⁻¹) : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp [diagonal, mul_mul_mul_comm (C (d : R)) (X (0 : Fin 3)) (C (↑(d⁻¹) : R)), hc]

private theorem fixedPull {d : Rˣ} (hd : IsPrimitiveRoot d n)
    (F : MvPolynomial (Fin 4) R) : diagonal d (pull R n F) = pull R n F := by
  have h : (diagonal d).comp (pull R n) = pull R n := by
    apply MvPolynomial.algHom_ext
    intro l
    have h₀ : (d : R) ^ n = 1 := (IsPrimitiveRoot.coe_units_iff.mpr hd).pow_eq_one
    have h₁ : (↑(d⁻¹) : R) ^ n = 1 := (IsPrimitiveRoot.coe_units_iff.mpr hd.inv).pow_eq_one
    fin_cases l
    · have hC : (C (d : R) : MvPolynomial (Fin 3) R) ^ n = 1 := by
        rw [← map_pow, h₀, map_one]
      simp [pull, diagonal, mul_pow, hC]
    · have hC : (C (↑(d⁻¹) : R) : MvPolynomial (Fin 3) R) ^ n = 1 := by
        rw [← map_pow, h₁, map_one]
      simp [pull, diagonal, mul_pow, hC]
    · simpa [pull] using fixedProduct d
    · simp [pull, diagonal]
  exact DFunLike.congr_fun h F

private theorem termWeight (d : Rˣ) (r : R) (i j k l : ℕ) :
    (diagonal d)^[l] (term r i j k) =
      C (((d : R) ^ i * (↑(d⁻¹) : R) ^ j) ^ l) * term r i j k := by
  have he : diagonal d (term r i j k) =
      C ((d : R) ^ i * (↑(d⁻¹) : R) ^ j) * term r i j k := by
    simp [diagonal, term, algebraMap_eq, mul_pow]
    ring
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, algHom_C, algebraMap_eq, he,
      pow_succ, ← mul_assoc, ← map_mul]

private theorem termLift (r : R) (i j k a b l : ℕ)
    (hi : i = n * a + l) (hj : j = n * b + l) :
    term r i j k ∈ (pull R n).range := by
  refine ⟨C r * X 0 ^ a * X 1 ^ b * X 2 ^ l * X 3 ^ k, ?_⟩
  simp [pull, term, algebraMap_eq, hi, hj, mul_pow, pow_add, pow_mul]
  ring

-- 对每个单项式作循环求和。权重非零时几何和消失，
-- 权重为零时两个指数模 n 相同，余数给出 w = xy 的幂次。
private theorem orbitSum [IsDomain R] {d : Rˣ} (hd : IsPrimitiveRoot d n)
    (f : MvPolynomial (Fin 3) R) :
    (∑ l ∈ Finset.range n, (diagonal d)^[l] f) ∈ (pull R n).range := by
  apply byTerms f
  · intro r i j k
    let z := (d : R) ^ i * (↑(d⁻¹) : R) ^ j
    have he : (∑ l ∈ Finset.range n, (diagonal d)^[l] (term r i j k)) =
        C (∑ l ∈ Finset.range n, z ^ l) * term r i j k := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => termWeight d r i j k l
    rw [he]
    by_cases hz : z = 1
    · have hu : d ^ i * (d⁻¹) ^ j = 1 := by
        apply Units.ext
        simpa [z] using hz
      have hij : i % n = j % n := by
        rw [← IsPrimitiveRoot.iff_orderOf.mp hd, ← pow_inj_mod]
        rwa [inv_pow, mul_inv_eq_one] at hu
      apply (pull R n).range.mul_mem
      · exact (pull R n).range.algebraMap_mem _
      exact termLift r i j k (i / n) (j / n) (i % n)
        (Nat.div_add_mod i n).symm (by rw [hij, Nat.div_add_mod])
    · have hnz : z ^ n = 1 := by
        have h₀ := (IsPrimitiveRoot.coe_units_iff.mpr hd).pow_eq_one
        have h₁ := (IsPrimitiveRoot.coe_units_iff.mpr hd.inv).pow_eq_one
        unfold z; rw [mul_pow, pow_right_comm (d : R) i n,
          pow_right_comm (↑(d⁻¹) : R) j n, h₀, h₁, one_pow, one_pow, one_mul]
      have hs : (∑ l ∈ Finset.range n, z ^ l) = 0 :=
        (mul_eq_zero.mp ((geom_sum_mul z n).trans (sub_eq_zero.mpr hnz))).resolve_right
          (sub_ne_zero.mpr hz)
      rw [hs, map_zero, zero_mul]
      exact (pull R n).range.zero_mem
  · intro a b ha hb
    have hadd (l : ℕ) : (diagonal d)^[l] (a + b) =
        (diagonal d)^[l] a + (diagonal d)^[l] b := by
      induction l with
      | zero => rfl
      | succ l ih => simp only [Function.iterate_succ_apply', ih, map_add]
    simp only [hadd, Finset.sum_add_distrib]
    exact (pull R n).range.add_mem ha hb

private theorem invariants [IsDomain R] (π : R) {d : Rˣ} (hn : IsUnit (n : R))
    (hd : IsPrimitiveRoot d n) (f : MvPolynomial (Fin 3) R) :
    chartEquation π ∣ diagonal d f - f ↔
      ∃ F : MvPolynomial (Fin 4) R, chartEquation π ∣ pull R n F - f := by
  have hrel : diagonal d (chartEquation π) = chartEquation π := by
    rw [chartEquation, map_sub, map_mul, fixedProduct, algHom_C, algebraMap_eq]
    simp [diagonal]
  have stable {a b : MvPolynomial (Fin 3) R} (h : chartEquation π ∣ a - b) :
      chartEquation π ∣ diagonal d a - diagonal d b := by
    simpa only [hrel, map_sub] using map_dvd (diagonal d) h
  constructor
  · intro h
    have hi (l : ℕ) : chartEquation π ∣ (diagonal d)^[l] f - f := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Function.iterate_succ_apply']
        simpa only [sub_add_sub_cancel] using dvd_add (stable ih) h
    obtain ⟨F, hF⟩ := orbitSum hd f
    change pull R n F = _ at hF
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv'.mp hn
    refine ⟨C c * F, ?_⟩
    have hs : chartEquation π ∣ ∑ l ∈ Finset.range n, ((diagonal d)^[l] f - f) :=
      Finset.dvd_sum fun l _ => hi l
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    rw [map_mul, algHom_C, algebraMap_eq, hF]
    have hc' : (C c : MvPolynomial (Fin 3) R) * (n : MvPolynomial (Fin 3) R) = 1 := by
      simpa using congrArg (C : R →+* MvPolynomial (Fin 3) R) hc
    simpa only [mul_sub, ← mul_assoc, hc', one_mul] using dvd_mul_of_dvd_right hs (C c)
  · rintro ⟨F, hF⟩
    have h := stable hF
    rw [fixedPull hd] at h
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hF h

section NormalForm

variable {B : Type} [CommRing B]

-- 把同余的两指数按商和余数归约，不同余的项投影为零。
private def reduceXY (n : ℕ) (u v w : B) (i j : ℕ) : B :=
  if i % n = j % n then u ^ (i / n) * v ^ (j / n) * w ^ (i % n) else 0

private theorem reduceStep (hn : 0 < n) {u v w : B} (h : u * v = w ^ n) (i j : ℕ) :
    reduceXY n u v w (i+1) (j+1) = reduceXY n u v w i j * w := by
  by_cases e : i % n = j % n
  · have e' : (i + 1) % n = (j + 1) % n := (show i ≡ j [MOD n] from e).add_right 1
    rw [reduceXY, reduceXY, if_pos e', if_pos e]
    have em : (i+1) % n = (i % n + 1) % n := by simp
    rcases (show i % n + 1 ≤ n from Nat.mod_lt i hn).eq_or_lt with he | he
    · have di : n ∣ i+1 := Nat.dvd_of_mod_eq_zero (by rw [em, he, Nat.mod_self])
      have dj : n ∣ j+1 := Nat.dvd_of_mod_eq_zero (by rw [← e', Nat.mod_eq_zero_of_dvd di])
      rw [Nat.succ_div_of_dvd di, Nat.succ_div_of_dvd dj, Nat.mod_eq_zero_of_dvd di,
        pow_zero, pow_succ, pow_succ, mul_one]
      calc
        _ = u ^ (i/n) * v ^ (j/n) * (u * v) := by ring
        _ = _ := by rw [h, mul_assoc (_ * _) (w ^ (i % n)) w, ← pow_succ w, he]
    · have di : ¬n ∣ i+1 := by
        intro hd
        have h0 := Nat.mod_eq_zero_of_dvd hd
        rw [em, Nat.mod_eq_of_lt he] at h0
        omega
      have dj : ¬n ∣ j+1 := fun hd =>
        di (Nat.dvd_of_mod_eq_zero (e'.trans (Nat.mod_eq_zero_of_dvd hd)))
      rw [Nat.succ_div_of_not_dvd di, Nat.succ_div_of_not_dvd dj, em,
        Nat.mod_eq_of_lt he, pow_succ, ← mul_assoc]
  · have e' : (i + 1) % n ≠ (j + 1) % n := fun h' => e (Nat.ModEq.add_right_cancel' 1 h')
    simp [reduceXY, e, e']

variable [Algebra R B]

private noncomputable def project (R : Type) [CommRing R] [Algebra R B]
    (n : ℕ) (u v w t : B) : MvPolynomial (Fin 3) R →ₗ[R] B :=
  (basisMonomials (Fin 3) R).constr R fun s =>
    reduceXY n u v w (s 0) (s 1) * t ^ (s 2)

private theorem projectTerm (u v w t : B) (r : R) (i j k : ℕ) :
    project R n u v w t (term r i j k) =
      algebraMap R B r * (reduceXY n u v w i j * t ^ k) := by
  let s : Fin 3 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k
  have he : term r i j k = r • basisMonomials (Fin 3) R s := by
    rw [term_eq, smul_eq_C_mul, coe_basisMonomials, C_mul_monomial, mul_one]
  rw [he, map_smul, project, Module.Basis.constr_basis, Algebra.smul_def]
  simp [s]

private theorem projectGen (hn : 0 < n) (u v w t : B) (h : u * v = w ^ n)
    (f : MvPolynomial (Fin 3) R) (l : Fin 4) :
    project R n u v w t (f * pull R n (X l)) =
      project R n u v w t f * ![u,v,w,t] l := by
  apply byTerms f
  · intro r i j k
    fin_cases l
    · have hm : term r i j k * pull R n (X 0) = term r (i+n) j k := by
        simp [term, pull, pow_add]
        ring
      change project R n u v w t (term r i j k * pull R n (X 0)) =
        project R n u v w t (term r i j k) * u
      rw [hm, projectTerm, projectTerm]
      simp only [reduceXY, Nat.add_div_right _ hn, Nat.add_mod_right, pow_succ]
      split <;> ring
    · have hm : term r i j k * pull R n (X 1) = term r i (j+n) k := by
        simp [term, pull, pow_add]
        ring
      change project R n u v w t (term r i j k * pull R n (X 1)) =
        project R n u v w t (term r i j k) * v
      rw [hm, projectTerm, projectTerm]
      simp only [reduceXY, Nat.add_div_right _ hn, Nat.add_mod_right, pow_succ]
      split <;> ring
    · have hm : term r i j k * pull R n (X 2) = term r (i+1) (j+1) k := by
        simp [term, pull, pow_succ]
        ring
      change project R n u v w t (term r i j k * pull R n (X 2)) =
        project R n u v w t (term r i j k) * w
      rw [hm, projectTerm, projectTerm, reduceStep hn h]
      ring
    · have hm : term r i j k * pull R n (X 3) = term r i j (k+1) := by
        simp [term, pull, pow_succ, mul_assoc]
      change project R n u v w t (term r i j k * pull R n (X 3)) =
        project R n u v w t (term r i j k) * t
      rw [hm, projectTerm, projectTerm, pow_succ]
      ring
  · intro a b ha hb
    rw [add_mul, map_add, ha, hb, map_add, add_mul]

-- 若目标代数中 uv = wⁿ，则上述投影与四个商坐标的乘法相容。
private theorem projection (hn : 0 < n) (q : MvPolynomial (Fin 4) R →ₐ[R] B)
    (h : q (X 0) * q (X 1) = q (X 2) ^ n)
    (f : MvPolynomial (Fin 3) R) (F : MvPolynomial (Fin 4) R) :
    let L := project R n (q (X 0)) (q (X 1)) (q (X 2)) (q (X 3))
    L (f * pull R n F) = L f * q F := by
  intro L
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [algHom_C, algebraMap_eq, algHom_C, mul_comm f, ← smul_eq_C_mul,
      map_smul, Algebra.smul_def, mul_comm]
  | add F G hF hG =>
    rw [map_add, mul_add, map_add, hF, hG, map_add, mul_add]
  | mul_X F l hF =>
    have he : ![q (X 0), q (X 1), q (X 2), q (X 3)] l = q (X l) := by
      fin_cases l <;> rfl
    rw [map_mul (pull R n), ← mul_assoc, map_mul q, ← mul_assoc, ← hF]
    exact (projectGen hn _ _ _ (q (X 3)) h (f * pull R n F) l).trans (by rw [he])

private theorem relationVanishes (π : R) (hn : 0 < n)
    (q : MvPolynomial (Fin 4) R →ₐ[R] B) (h₁ : q (X 0 * X 1 - X 2 ^ n) = 0)
    (h₂ : q (X 2 * X 3 - C π) = 0) (F : MvPolynomial (Fin 4) R)
    (hF : chartEquation π ∣ pull R n F) : q F = 0 := by
  rw [map_sub, map_mul, map_pow, sub_eq_zero] at h₁
  let L := project R n (q (X 0)) (q (X 1)) (q (X 2)) (q (X 3))
  have hone : L 1 = 1 := by
    have he : (1 : MvPolynomial (Fin 3) R) = term 1 0 0 0 := by simp [term]
    change project R n _ _ _ _ 1 = 1
    rw [he, projectTerm]
    simp [reduceXY]
  have he : L (1 * pull R n F) = L 1 * q F := projection hn q h₁ 1 F
  obtain ⟨g, hg⟩ := hF
  have hrel : pull R n (X 2 * X 3 - C π) = chartEquation π := by
    simp [pull, chartEquation, algebraMap_eq]
  rw [hone, one_mul, one_mul, hg, mul_comm, ← hrel] at he
  rw [← he]
  exact (projection hn q h₁ g (X 2 * X 3 - C π)).trans (by rw [h₂, mul_zero])

end NormalForm

private theorem relations (π : R) (hn : 0 < n) (F : MvPolynomial (Fin 4) R) :
    chartEquation π ∣ pull R n F ↔
      F ∈ Ideal.span {X 0 * X 1 - X 2 ^ n, X 2 * X 3 - C π} := by
  let J : Ideal (MvPolynomial (Fin 4) R) :=
    Ideal.span {X 0 * X 1 - X 2 ^ n, X 2 * X 3 - C π}
  constructor
  · intro hF
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    apply relationVanishes π hn (Ideal.Quotient.mkₐ R J) _ _ F hF
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  · intro hF
    let I : Ideal (MvPolynomial (Fin 3) R) := Ideal.span {chartEquation π}
    have h : J ≤ I.comap (pull R n) := by
      apply Ideal.span_le.mpr
      intro f hf
      change pull R n f ∈ I
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · simp [pull, mul_pow]
      · have he : pull R n (X 2 * X 3 - C π) = chartEquation π := by
          simp [pull, chartEquation, algebraMap_eq]
        rw [he]
        exact Ideal.subset_span (Set.mem_singleton _)
    exact Ideal.mem_span_singleton.mp (show pull R n F ∈ I from h hF)

end LocalChart

theorem OMA.solution : type_of% @OMA.S_mo_413670.main := by
  intro R _ _ π n d hn hu hd
  refine ⟨LocalChart.invariants π hu hd, LocalChart.relations π hn, ?_⟩
  intro B _ _ _ _ u v w t
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨i, j, a, b, hij, hab, ha, hb⟩ := LocalChart.factorChart hn u v w h
    exact ⟨i, j, a, b, hij, by rw [← hab, ht], hab, ha, hb⟩
  · rintro ⟨i, j, a, b, hij, ht, hab, ha, hb⟩
    refine ⟨?_, by rw [hab, ht]⟩
    rw [ha, hb, ← hij, pow_succ, pow_add, hab]
    ring
