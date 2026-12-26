import OMAReductions.R_mo_217638_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_217638_R1_H2_R1_H1

private lemma minVars_le_of_rpow_lt {d n : ℕ}
    (hn : (n : ℝ) > (d : ℝ) ^ (3 / 2 : ℝ)) :
    Nat.sqrt (d ^ 3) + 1 ≤ n := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hrpow_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hd0 _
  have hsq : ((d : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (n : ℝ) ^ 2 := by
    nlinarith
  have hpow : ((d : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = ((d ^ 3 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast ((d : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hd0]
    norm_num
  rw [hpow] at hsq
  have hnat : d ^ 3 < n ^ 2 := by
    exact_mod_cast hsq
  have hsqrt : Nat.sqrt (d ^ 3) < n := by
    by_contra h
    have hle : n ≤ Nat.sqrt (d ^ 3) := Nat.le_of_not_lt h
    have h1 : n ^ 2 ≤ (Nat.sqrt (d ^ 3)) ^ 2 := Nat.pow_le_pow_left hle 2
    have h2 : (Nat.sqrt (d ^ 3)) ^ 2 ≤ d ^ 3 := by
      simpa [sq] using Nat.sqrt_le (d ^ 3)
    omega
  omega

private lemma minVars_mono {a b : ℕ} (h : a ≤ b) :
    Nat.sqrt (a ^ 3) + 1 ≤ Nat.sqrt (b ^ 3) + 1 := by
  have hpow : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h 3
  exact Nat.add_le_add_right (Nat.sqrt_le_sqrt hpow) 1

private noncomputable def restrictVars {K : Type} [CommSemiring K] {m n : ℕ} (_h : m ≤ n)
    (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin m) K :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i : Fin n => if hi : i.1 < m then MvPolynomial.X ⟨i.1, hi⟩ else 0) f

private lemma restrictVars_isHomogeneous {K : Type} [CommSemiring K] {m n d : ℕ} (h : m ≤ n)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    (restrictVars h f).IsHomogeneous d := by
  have h1 := hf.eval₂ MvPolynomial.C
    (fun i : Fin n => if hi : i.1 < m then MvPolynomial.X ⟨i.1, hi⟩ else 0)
    (fun r => MvPolynomial.isHomogeneous_C (Fin m) r)
    (fun i => by
      split_ifs
      · exact MvPolynomial.isHomogeneous_X K _
      · exact MvPolynomial.isHomogeneous_zero (Fin m) K 1)
  rw [one_mul] at h1
  exact h1

private def padVec {K : Type} [Zero K] {m n : ℕ} (x : Fin m → K) : Fin n → K :=
  fun i => if hi : i.1 < m then x ⟨i.1, hi⟩ else 0

private lemma eval_padVec_eq_eval_restrictVars {K : Type} [CommSemiring K] {m n : ℕ} (h : m ≤ n)
    (f : MvPolynomial (Fin n) K) (x : Fin m → K) :
    MvPolynomial.eval (padVec x) f = MvPolynomial.eval x (restrictVars h f) := by
  unfold restrictVars
  rw [MvPolynomial.eval_eval₂]
  have hC : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id K := by
    ext r
    simp
  rw [hC]
  show MvPolynomial.eval₂ (RingHom.id K) (padVec x) f = _
  congr 1
  ext i
  unfold padVec
  split_ifs <;> simp

private lemma padVec_ne_zero {K : Type} [Zero K] {m n : ℕ} (h : m ≤ n)
    {x : Fin m → K} (hx : x ≠ 0) : (padVec (n := n) x) ≠ 0 := by
  intro h0
  apply hx
  ext i
  have hi := congr_fun h0 ⟨i.1, lt_of_lt_of_le i.2 h⟩
  simpa [padVec, i.2] using hi

private lemma map_restrictVars {K L : Type} [CommSemiring K] [CommSemiring L] (φ : K →+* L)
    {m n : ℕ} (h : m ≤ n) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.map φ (restrictVars h f) = restrictVars h (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [restrictVars]
  | add p q hp hq =>
    rw [restrictVars, MvPolynomial.eval₂_add, map_add, map_add, restrictVars, MvPolynomial.eval₂_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    rw [restrictVars, MvPolynomial.eval₂_mul, map_mul, map_mul, restrictVars,
      MvPolynomial.eval₂_mul, MvPolynomial.map_X, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
    have hX : MvPolynomial.map φ
        (if hi : i.1 < m then (MvPolynomial.X ⟨i.1, hi⟩ : MvPolynomial (Fin m) K) else 0) =
        (if hi : i.1 < m then (MvPolynomial.X ⟨i.1, hi⟩ : MvPolynomial (Fin m) L) else 0) := by
      split_ifs <;> simp
    exact congrArg₂ (· * ·) hp hX

private lemma eval_map_comp {K L : Type} [CommSemiring K] [CommSemiring L] {n : ℕ}
    (φ : K →+* L) (y : Fin n → K) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.eval (fun k => φ (y k)) (MvPolynomial.map φ p) =
      φ (MvPolynomial.eval y p) := by
  rw [MvPolynomial.eval_map]
  exact (MvPolynomial.hom_eval₂ p (RingHom.id K) φ y).symm

private lemma countable_mvPolynomial {σ K : Type} [Countable σ] [CommSemiring K] [Countable K] :
    Countable (MvPolynomial σ K) :=
  Function.Injective.countable (f := AddMonoidAlgebra.coeffLinearEquiv K)
    (AddMonoidAlgebra.coeffLinearEquiv K).injective

private lemma exists_zero_deg_one {K : Type} [Field K]
    (f : MvPolynomial (Fin 2) K) (hf : f.IsHomogeneous 1) :
    ∃ x : Fin 2 → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0 := by
  set a : K := MvPolynomial.coeff (Finsupp.single 0 1) f
  set b : K := MvPolynomial.coeff (Finsupp.single 1 1) f
  have hfeq : f = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 := by
    ext m
    by_cases hm : m.degree = 1
    · have hsum : m 0 + m 1 = 1 := by
        have hdeg : m.degree = ∑ i : Fin 2, m i := by
          change m.sum (fun _ k => k) = _
          exact Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)
        rw [Fin.sum_univ_two] at hdeg
        omega
      have hcases : m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
        by_cases h0 : m 0 = 1
        · left
          ext i
          fin_cases i
          · simp [h0]
          · have : m 1 = 0 := by omega
            simp [this]
        · right
          have hm0 : m 0 = 0 := by omega
          have hm1 : m 1 = 1 := by omega
          ext i
          fin_cases i
          · simp [hm0]
          · simp [hm1]
      have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
        intro heq
        have := congr_arg (fun g : Fin 2 →₀ ℕ => g 0) heq
        simp at this
      have hne10 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := hne01.symm
      rcases hcases with rfl | rfl
      · simp [a, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne01]
      · simp [b, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne10]
    · have h1 : MvPolynomial.coeff m f = 0 := by
        by_contra hne
        have hw : m.degree = 1 := by
          rw [Finsupp.degree_eq_weight_one]
          exact hf hne
        exact hm hw
      have h2 : MvPolynomial.coeff m (MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b * MvPolynomial.X 1) = 0 := by
        have hhom : (MvPolynomial.C a * MvPolynomial.X 0 +
            MvPolynomial.C b * MvPolynomial.X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
          (MvPolynomial.isHomogeneous_C_mul_X a 0).add (MvPolynomial.isHomogeneous_C_mul_X b 1)
        by_contra hne
        have hw : m.degree = 1 := by
          rw [Finsupp.degree_eq_weight_one]
          exact hhom hne
        exact hm hw
      rw [h1, h2]
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
    · intro h0
      have := congr_fun h0 0
      simp at this
    · rw [hfeq, hab.1, hab.2]
      simp
  · refine ⟨fun i => if i = 0 then b else -a, ?_, ?_⟩
    · intro h0
      apply hab
      have h00 := congr_fun h0 0
      have h01 := congr_fun h0 1
      simp at h00 h01
      exact ⟨h01, h00⟩
    · rw [hfeq]
      simp [mul_comm]

private lemma homogeneousComponent_mul_eq_of_le {K : Type} [CommRing K] {n : ℕ}
    {p q : MvPolynomial (Fin n) K} {a b : ℕ}
    (hp : ∀ m ∈ p.support, a ≤ m.degree) (hq : ∀ m ∈ q.support, b ≤ m.degree) :
    MvPolynomial.homogeneousComponent (a + b) (p * q) =
      MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q := by
  have hp_zero : ∀ i < a, MvPolynomial.homogeneousComponent i p = 0 := fun i hi =>
    MvPolynomial.homogeneousComponent_eq_zero' i p (fun m hm => ne_of_gt (lt_of_lt_of_le hi (hp m hm)))
  have hq_zero : ∀ j < b, MvPolynomial.homogeneousComponent j q = 0 := fun j hj =>
    MvPolynomial.homogeneousComponent_eq_zero' j q (fun m hm => ne_of_gt (lt_of_lt_of_le hj (hq m hm)))
  have hsum : p * q = ∑ i ∈ Finset.range (p.totalDegree + 1),
      ∑ j ∈ Finset.range (q.totalDegree + 1),
        MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, ← MvPolynomial.sum_homogeneousComponent q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hsum, map_sum]
  simp_rw [map_sum]
  have hterm : ∀ i j,
      MvPolynomial.homogeneousComponent (a + b)
        (MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q) =
      if i = a ∧ j = b then
        MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q
      else 0 := by
    intro i j
    have hhom : (MvPolynomial.homogeneousComponent i p *
        MvPolynomial.homogeneousComponent j q).IsHomogeneous (i + j) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous i p).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j q)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    by_cases hij : a + b = i + j
    · by_cases hi : i < a
      · rw [hp_zero i hi, zero_mul, if_pos hij, if_neg (by omega)]
      · by_cases hj : j < b
        · rw [hq_zero j hj, mul_zero, if_pos hij, if_neg (by omega)]
        · have hia : i = a := by omega
          have hjb : j = b := by omega
          subst hia; subst hjb
          simp
    · rw [if_neg hij, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  simp_rw [hterm]
  by_cases ha : a ∈ Finset.range (p.totalDegree + 1)
  · by_cases hb : b ∈ Finset.range (q.totalDegree + 1)
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hbn; exact absurd hb hbn
      · intro i _ hia; simp [hia]
      · intro han; exact absurd ha han
    · have hq0 : MvPolynomial.homogeneousComponent b q = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero
        simp only [Finset.mem_range, not_lt] at hb
        omega
      simp [hq0]
  · have hp0 : MvPolynomial.homogeneousComponent a p = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero
      simp only [Finset.mem_range, not_lt] at ha
      omega
    simp [hp0]

private lemma homogeneousComponent_mul_eq_of_ge {K : Type} [CommRing K] {n : ℕ}
    {p q : MvPolynomial (Fin n) K} {a b : ℕ}
    (hp : ∀ m ∈ p.support, m.degree ≤ a) (hq : ∀ m ∈ q.support, m.degree ≤ b) :
    MvPolynomial.homogeneousComponent (a + b) (p * q) =
      MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q := by
  have hp_zero : ∀ i, a < i → MvPolynomial.homogeneousComponent i p = 0 := fun i hi =>
    MvPolynomial.homogeneousComponent_eq_zero' i p (fun m hm => ne_of_lt (lt_of_le_of_lt (hp m hm) hi))
  have hq_zero : ∀ j, b < j → MvPolynomial.homogeneousComponent j q = 0 := fun j hj =>
    MvPolynomial.homogeneousComponent_eq_zero' j q (fun m hm => ne_of_lt (lt_of_le_of_lt (hq m hm) hj))
  have hsum : p * q = ∑ i ∈ Finset.range (p.totalDegree + 1),
      ∑ j ∈ Finset.range (q.totalDegree + 1),
        MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, ← MvPolynomial.sum_homogeneousComponent q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hsum, map_sum]
  simp_rw [map_sum]
  have hterm : ∀ i j,
      MvPolynomial.homogeneousComponent (a + b)
        (MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q) =
      if i = a ∧ j = b then
        MvPolynomial.homogeneousComponent a p * MvPolynomial.homogeneousComponent b q
      else 0 := by
    intro i j
    have hhom : (MvPolynomial.homogeneousComponent i p *
        MvPolynomial.homogeneousComponent j q).IsHomogeneous (i + j) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous i p).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous j q)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    by_cases hij : a + b = i + j
    · by_cases hi : a < i
      · rw [hp_zero i hi, zero_mul, if_pos hij, if_neg (by omega)]
      · by_cases hj : b < j
        · rw [hq_zero j hj, mul_zero, if_pos hij, if_neg (by omega)]
        · have hia : i = a := by omega
          have hjb : j = b := by omega
          subst hia; subst hjb
          simp
    · rw [if_neg hij, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  simp_rw [hterm]
  by_cases ha : a ∈ Finset.range (p.totalDegree + 1)
  · by_cases hb : b ∈ Finset.range (q.totalDegree + 1)
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro hbn; exact absurd hb hbn
      · intro i _ hia; simp [hia]
      · intro han; exact absurd ha han
    · have hq0 : MvPolynomial.homogeneousComponent b q = 0 := by
        apply MvPolynomial.homogeneousComponent_eq_zero
        simp only [Finset.mem_range, not_lt] at hb
        omega
      simp [hq0]
  · have hp0 : MvPolynomial.homogeneousComponent a p = 0 := by
      apply MvPolynomial.homogeneousComponent_eq_zero
      simp only [Finset.mem_range, not_lt] at ha
      omega
    simp [hp0]

private lemma isHomogeneous_of_mul_isHomogeneous {K : Type} [Field K] {n d : ℕ}
    {p q : MvPolynomial (Fin n) K} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hpq : (p * q).IsHomogeneous d) :
    ∃ a b : ℕ, p.IsHomogeneous a ∧ q.IsHomogeneous b ∧ a + b = d := by
  have hp_supp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp0
  have hq_supp : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
  set Sp : Finset ℕ := p.support.image Finsupp.degree
  set Sq : Finset ℕ := q.support.image Finsupp.degree
  have hSp : Sp.Nonempty := hp_supp.image _
  have hSq : Sq.Nonempty := hq_supp.image _
  set amin : ℕ := Sp.min' hSp
  set amax : ℕ := Sp.max' hSp
  set bmin : ℕ := Sq.min' hSq
  set bmax : ℕ := Sq.max' hSq
  have hamin_le : ∀ m ∈ p.support, amin ≤ m.degree := fun m hm =>
    Finset.min'_le Sp _ (Finset.mem_image_of_mem _ hm)
  have hbmin_le : ∀ m ∈ q.support, bmin ≤ m.degree := fun m hm =>
    Finset.min'_le Sq _ (Finset.mem_image_of_mem _ hm)
  have hle_amax : ∀ m ∈ p.support, m.degree ≤ amax := fun m hm =>
    Finset.le_max' Sp _ (Finset.mem_image_of_mem _ hm)
  have hle_bmax : ∀ m ∈ q.support, m.degree ≤ bmax := fun m hm =>
    Finset.le_max' Sq _ (Finset.mem_image_of_mem _ hm)
  have hcomp_ne : ∀ (r : MvPolynomial (Fin n) K) (k : ℕ),
      k ∈ r.support.image Finsupp.degree → MvPolynomial.homogeneousComponent k r ≠ 0 := by
    intro r k hk
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    intro h0
    have hc := congr_arg (MvPolynomial.coeff m) h0
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero] at hc
    exact (MvPolynomial.mem_support_iff.mp hm) hc
  have hmin_ne : MvPolynomial.homogeneousComponent (amin + bmin) (p * q) ≠ 0 := by
    rw [homogeneousComponent_mul_eq_of_le hamin_le hbmin_le]
    exact mul_ne_zero (hcomp_ne p amin (Finset.min'_mem Sp hSp))
      (hcomp_ne q bmin (Finset.min'_mem Sq hSq))
  have hmax_ne : MvPolynomial.homogeneousComponent (amax + bmax) (p * q) ≠ 0 := by
    rw [homogeneousComponent_mul_eq_of_ge hle_amax hle_bmax]
    exact mul_ne_zero (hcomp_ne p amax (Finset.max'_mem Sp hSp))
      (hcomp_ne q bmax (Finset.max'_mem Sq hSq))
  have hmin_eq : amin + bmin = d := by
    by_contra hne
    have h0 := MvPolynomial.homogeneousComponent_of_mem hpq (m := amin + bmin)
    rw [if_neg hne] at h0
    exact hmin_ne h0
  have hmax_eq : amax + bmax = d := by
    by_contra hne
    have h0 := MvPolynomial.homogeneousComponent_of_mem hpq (m := amax + bmax)
    rw [if_neg hne] at h0
    exact hmax_ne h0
  have hamin_amax : amin ≤ amax := Finset.min'_le Sp amax (Finset.max'_mem Sp hSp)
  have hbmin_bmax : bmin ≤ bmax := Finset.min'_le Sq bmax (Finset.max'_mem Sq hSq)
  have ha_eq : amin = amax := by omega
  have hb_eq : bmin = bmax := by omega
  refine ⟨amin, bmin, ?_, ?_, hmin_eq⟩
  · intro m hm
    have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hm
    have h1 := hamin_le m hmem
    have h2 := hle_amax m hmem
    change (Finsupp.weight (fun _ => 1)) m = amin
    rw [← Finsupp.degree_eq_weight_one]
    omega
  · intro m hm
    have hmem : m ∈ q.support := MvPolynomial.mem_support_iff.mpr hm
    have h1 := hbmin_le m hmem
    have h2 := hle_bmax m hmem
    change (Finsupp.weight (fun _ => 1)) m = bmin
    rw [← Finsupp.degree_eq_weight_one]
    omega

private lemma isHomogeneous_unique_deg {K : Type} [CommSemiring K] {n a b : ℕ}
    {p : MvPolynomial (Fin n) K} (hp0 : p ≠ 0)
    (ha : p.IsHomogeneous a) (hb : p.IsHomogeneous b) : a = b := by
  rcases MvPolynomial.support_nonempty.mpr hp0 with ⟨m, hm⟩
  have hne : MvPolynomial.coeff m p ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have h1 := ha hne
  have h2 := hb hne
  omega

private lemma isUnit_of_isHomogeneous_zero {K : Type} [Field K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp0 : p ≠ 0) (hp : p.IsHomogeneous 0) :
    IsUnit p := by
  have heq : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
    conv_lhs => rw [← MvPolynomial.homogeneousComponent_eq_self hp]
    rw [MvPolynomial.homogeneousComponent_zero]
  have hc0 : MvPolynomial.coeff 0 p ≠ 0 := by
    intro h0
    apply hp0
    rw [heq, h0, map_zero]
  rw [heq]
  exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

private lemma not_isUnit_of_isHomogeneous_pos {K : Type} [Field K] {n d : ℕ}
    {p : MvPolynomial (Fin n) K} (hd : 1 ≤ d) (hp : p.IsHomogeneous d) :
    ¬ IsUnit p := by
  intro hu
  rcases isUnit_iff_exists_inv.mp hu with ⟨q, hpq⟩
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpq; exact zero_ne_one hpq
  have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpq; exact zero_ne_one hpq
  have h1 : (p * q).IsHomogeneous 0 := by
    rw [hpq]
    exact MvPolynomial.isHomogeneous_one (Fin n) K
  rcases isHomogeneous_of_mul_isHomogeneous hp0 hq0 h1 with ⟨a, b, ha, _, hab⟩
  have hda : d = a := isHomogeneous_unique_deg hp0 hp ha
  omega

private lemma exists_irreducible_homogeneous_dvd {K : Type} [Field K] {n : ℕ} :
    ∀ d : ℕ, 1 ≤ d → ∀ p : MvPolynomial (Fin n) K, p ≠ 0 → p.IsHomogeneous d →
      ∃ d' : ℕ, 1 ≤ d' ∧ d' ≤ d ∧ ∃ q : MvPolynomial (Fin n) K,
        q.IsHomogeneous d' ∧ Irreducible q ∧ q ∣ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd p hp0 hp
    by_cases hirr : Irreducible p
    · exact ⟨d, hd, le_rfl, p, hp, hirr, dvd_refl p⟩
    · have hnu : ¬ IsUnit p := not_isUnit_of_isHomogeneous_pos hd hp
      have hred : ∃ a b, p = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra h
        apply hirr
        refine ⟨hnu, ?_⟩
        intro a b hab
        by_cases ha : IsUnit a
        · exact Or.inl ha
        · by_cases hb : IsUnit b
          · exact Or.inr hb
          · exact False.elim (h ⟨a, b, hab, ha, hb⟩)
      rcases hred with ⟨a, b, rfl, hna, hnb⟩
      have ha0 : a ≠ 0 := fun h0 => hp0 (by simp [h0])
      have hb0 : b ≠ 0 := fun h0 => hp0 (by simp [h0])
      rcases isHomogeneous_of_mul_isHomogeneous ha0 hb0 hp with ⟨da, db, hda, hdb, hdab⟩
      have hda_pos : 1 ≤ da := by
        by_contra h0
        have hda0 : da = 0 := by omega
        subst hda0
        exact hna (isUnit_of_isHomogeneous_zero ha0 hda)
      have hdb_pos : 1 ≤ db := by
        by_contra h0
        have hdb0 : db = 0 := by omega
        subst hdb0
        exact hnb (isUnit_of_isHomogeneous_zero hb0 hdb)
      have hda_lt : da < d := by omega
      rcases ih da hda_lt hda_pos a ha0 hda with ⟨d', hd'1, hd'2, q, hqhom, hqirr, hqdvd⟩
      exact ⟨d', hd'1, le_trans hd'2 (le_of_lt hda_lt), q, hqhom, hqirr, dvd_mul_of_dvd_left hqdvd b⟩

private lemma step_kill_any {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (hstep : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ d : ℕ, 2 ≤ d → d ≤ D →
      ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d → Irreducible f →
        (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
            x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
          Good L (MvPolynomial.map φ F)) :
    ∀ d : ℕ, 1 ≤ d → d ≤ D →
    ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
            x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
          Good L (MvPolynomial.map φ F) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1 hdD K _ _ F hFhom hFgood f hfhom
    by_cases hzero : ∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0
    · refine ⟨K, inferInstance, inferInstance, RingHom.id K, ?_, ?_⟩
      · simpa [MvPolynomial.map_id] using hzero
      · simpa [MvPolynomial.map_id] using hFgood
    · have haniso : ∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0 := by
        intro x hx hev
        exact hzero ⟨x, hx, hev⟩
      by_cases hd_eq1 : d = 1
      · subst hd_eq1
        have hz := exists_zero_deg_one f hfhom
        exact False.elim (hzero hz)
      · have hd2 : 2 ≤ d := by omega
        have hf0 : f ≠ 0 := by
          intro h0
          apply haniso (fun i => if i = ⟨0, Nat.succ_pos _⟩ then 1 else 0)
          · intro hz
            have := congr_fun hz ⟨0, Nat.succ_pos _⟩
            simp at this
          · simp [h0]
        rcases exists_irreducible_homogeneous_dvd d hd1 f hf0 hfhom with
          ⟨d', hd'1, hd'le, q, hqhom, hqirr, ⟨r, hr⟩⟩
        by_cases hlt : d' < d
        · have hmv : Nat.sqrt (d' ^ 3) + 1 ≤ Nat.sqrt (d ^ 3) + 1 := minVars_mono hd'le
          let q' := restrictVars hmv q
          have hq'hom : q'.IsHomogeneous d' := restrictVars_isHomogeneous hmv hqhom
          rcases ih d' hlt hd'1 (le_trans hd'le hdD) K F hFhom hFgood q' hq'hom with
            ⟨L, instFL, instCL, φ, ⟨x, hxne, hxev⟩, hgoodL⟩
          refine ⟨L, instFL, instCL, φ, ⟨padVec x, padVec_ne_zero hmv hxne, ?_⟩, hgoodL⟩
          rw [hr, map_mul, map_mul, eval_padVec_eq_eval_restrictVars hmv]
          rw [← map_restrictVars φ hmv q]
          rw [hxev, zero_mul]
        · have hd'eq : d' = d := by omega
          subst hd'eq
          have hqaniso : ∀ x : Fin (Nat.sqrt (d' ^ 3) + 1) → K, x ≠ 0 →
              MvPolynomial.eval x q ≠ 0 := by
            intro x hx hqev
            apply haniso x hx
            rw [hr, map_mul, hqev, zero_mul]
          rcases hstep K F hFhom hFgood d' hd2 hdD q hqhom hqirr hqaniso with
            ⟨L, instFL, instCL, φ, ⟨x, hxne, hxev⟩, hgoodL⟩
          refine ⟨L, instFL, instCL, φ, ⟨x, hxne, ?_⟩, hgoodL⟩
          rw [hr, map_mul, map_mul, hxev, zero_mul]

private structure Stage (d0 n0 : ℕ)
    (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop) : Type 1 where
  K : Type
  instField : Field K
  instCountable : Countable K
  F : MvPolynomial (Fin n0) K
  F_hom : F.IsHomogeneous d0
  F_good : Good K F

private abbrev StageHom {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s t : Stage d0 n0 Good) : Type :=
  letI : Field s.K := s.instField
  letI : Field t.K := t.instField
  s.K →+* t.K

private abbrev Task (D : ℕ) (K : Type) [Field K] : Type :=
  Σ d : Fin (D + 1), MvPolynomial (Fin (Nat.sqrt (d.1 ^ 3) + 1)) K

private noncomputable def enumStage {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (D : ℕ) (s : Stage d0 n0 Good) :
    letI : Field s.K := s.instField
    ℕ → Task D s.K :=
  letI : Field s.K := s.instField
  letI : Countable s.K := s.instCountable
  haveI : Nonempty (Task D s.K) := ⟨⟨⟨0, Nat.zero_lt_succ D⟩, 0⟩⟩
  haveI : ∀ d : Fin (D + 1), Countable (MvPolynomial (Fin (Nat.sqrt (d.1 ^ 3) + 1)) s.K) :=
    fun _ => countable_mvPolynomial
  haveI : Countable (Task D s.K) := inferInstance
  Classical.choose (exists_surjective_nat (Task D s.K))

private lemma enumStage_surjective {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (D : ℕ) (s : Stage d0 n0 Good) :
    Function.Surjective (enumStage D s) := by
  let : Field s.K := s.instField
  let : Countable s.K := s.instCountable
  have : Nonempty (Task D s.K) := ⟨⟨⟨0, Nat.zero_lt_succ D⟩, 0⟩⟩
  have : ∀ d : Fin (D + 1), Countable (MvPolynomial (Fin (Nat.sqrt (d.1 ^ 3) + 1)) s.K) :=
    fun _ => countable_mvPolynomial
  have : Countable (Task D s.K) := inferInstance
  exact Classical.choose_spec (exists_surjective_nat (Task D s.K))

private structure PrefixData (d0 n0 : ℕ)
    (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop) (m : ℕ) : Type 1 where
  top : Stage d0 n0 Good
  stage : Fin (m + 1) → Stage d0 n0 Good
  toTop : ∀ i : Fin (m + 1), StageHom (stage i) top

private structure StepOut (d0 n0 D : ℕ)
    (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop)
    (m : ℕ) (P : PrefixData d0 n0 Good m) : Type 1 where
  next : Stage d0 n0 Good
  φ : StageHom P.top next
  hF :
    letI : Field P.top.K := P.top.instField
    letI : Field next.K := next.instField
    MvPolynomial.map φ P.top.F = next.F
  hkills :
    letI : Field P.top.K := P.top.instField
    letI : Field next.K := next.instField
    let ifin : Fin (m + 1) := ⟨(Nat.unpair m).1, Nat.lt_succ_of_le (Nat.unpair_left_le m)⟩
    letI : Field (P.stage ifin).K := (P.stage ifin).instField
    let task := enumStage D (P.stage ifin) (Nat.unpair m).2
    1 ≤ task.1.1 →
    (MvPolynomial.map (P.toTop ifin) task.2).IsHomogeneous task.1.1 →
    ∃ x : Fin (Nat.sqrt (task.1.1 ^ 3) + 1) → next.K,
      x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map (φ.comp (P.toTop ifin)) task.2) = 0

private lemma nextStep_nonempty {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (hstep : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ d : ℕ, 2 ≤ d → d ≤ D →
      ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d → Irreducible f →
        (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
            x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
          Good L (MvPolynomial.map φ F))
    (m : ℕ) (P : PrefixData d0 n0 Good m) : Nonempty (StepOut d0 n0 D Good m P) := by
  let : Field P.top.K := P.top.instField
  let : Countable P.top.K := P.top.instCountable
  let ifin : Fin (m + 1) := ⟨(Nat.unpair m).1, Nat.lt_succ_of_le (Nat.unpair_left_le m)⟩
  let : Field (P.stage ifin).K := (P.stage ifin).instField
  let task : Task D (P.stage ifin).K := enumStage D (P.stage ifin) (Nat.unpair m).2
  let d : ℕ := task.1.1
  let p_top : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) P.top.K :=
    MvPolynomial.map (P.toTop ifin) task.2
  by_cases hcond : 1 ≤ d ∧ p_top.IsHomogeneous d
  · have hdD : d ≤ D := Nat.lt_succ_iff.mp task.1.2
    rcases step_kill_any hstep d hcond.1 hdD P.top.K P.top.F P.top.F_hom P.top.F_good p_top hcond.2
      with ⟨L, instFL, instCL, φ, hzero, hgoodL⟩
    exact ⟨{
      next := ⟨L, instFL, instCL, MvPolynomial.map φ P.top.F, P.top.F_hom.map φ, hgoodL⟩
      φ := φ
      hF := rfl
      hkills := fun _ _ => by
        rw [← MvPolynomial.map_map]
        exact hzero }⟩
  · exact ⟨{
      next := P.top
      φ := RingHom.id P.top.K
      hF := MvPolynomial.map_id P.top.F
      hkills := fun h1 h2 => False.elim (hcond ⟨h1, h2⟩) }⟩

private noncomputable def nextStep {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (hstep : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ d : ℕ, 2 ≤ d → d ≤ D →
      ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d → Irreducible f →
        (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
            x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
          Good L (MvPolynomial.map φ F))
    (m : ℕ) (P : PrefixData d0 n0 Good m) : StepOut d0 n0 D Good m P :=
  Classical.choice (nextStep_nonempty hstep m P)

private def stageHomCast {d0 n0 : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    {s1 s2 t : Stage d0 n0 Good} (h : s1 = s2)
    (ψ : StageHom s2 t) : StageHom s1 t := by
  subst h
  exact ψ

private lemma kill_transport {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    {s1 s2 t1 t2 : Stage d0 n0 Good}
    (hs : s1 = s2)
    (ψ1 : StageHom s1 t1)
    (ψ2 : StageHom s2 t1)
    (hψ : stageHomCast hs.symm ψ1 = ψ2)
    (φ : StageHom t1 t2)
    (j : ℕ) (dfin : Fin (D + 1)) (hd1 : 1 ≤ dfin.1)
    (p : letI : Field s2.K := s2.instField; MvPolynomial (Fin (Nat.sqrt (dfin.1 ^ 3) + 1)) s2.K)
    (hj : enumStage D s2 j = ⟨dfin, p⟩)
    (hphom : letI : Field s2.K := s2.instField; p.IsHomogeneous dfin.1)
    (hk :
      letI : Field t1.K := t1.instField
      letI : Field t2.K := t2.instField
      letI : Field s1.K := s1.instField
      let task := enumStage D s1 j
      1 ≤ task.1.1 →
      (MvPolynomial.map ψ1 task.2).IsHomogeneous task.1.1 →
      ∃ x : Fin (Nat.sqrt (task.1.1 ^ 3) + 1) → t2.K,
        x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map (φ.comp ψ1) task.2) = 0) :
    letI : Field t1.K := t1.instField
    letI : Field t2.K := t2.instField
    letI : Field s2.K := s2.instField
    ∃ x : Fin (Nat.sqrt (dfin.1 ^ 3) + 1) → t2.K,
      x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map (φ.comp ψ2) p) = 0 := by
  subst hs
  change ψ1 = ψ2 at hψ
  subst hψ
  let : Field t1.K := t1.instField
  let : Field t2.K := t2.instField
  let : Field s1.K := s1.instField
  have h1 := hk (by rw [hj]; exact hd1) (by rw [hj]; exact hphom.map ψ1)
  rcases htask : enumStage D s1 j with ⟨d', p'⟩
  rw [htask] at hj
  cases hj
  rw [htask] at h1
  exact h1

private def extendPrefix {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    {m : ℕ} (P : PrefixData d0 n0 Good m) (out : StepOut d0 n0 D Good m P) :
    PrefixData d0 n0 Good (m + 1) :=
  let st : Fin (m + 2) → Stage d0 n0 Good :=
    fun i => if h : i.1 < m + 1 then P.stage ⟨i.1, h⟩ else out.next
  { top := out.next
    stage := st
    toTop := fun i =>
      if h : i.1 < m + 1 then
        letI : Field (P.stage ⟨i.1, h⟩).K := (P.stage ⟨i.1, h⟩).instField
        letI : Field P.top.K := P.top.instField
        letI : Field out.next.K := out.next.instField
        stageHomCast (dif_pos h : st i = P.stage ⟨i.1, h⟩) (out.φ.comp (P.toTop ⟨i.1, h⟩))
      else
        letI : Field out.next.K := out.next.instField
        stageHomCast (dif_neg h : st i = out.next) (RingHom.id out.next.K) }

private noncomputable def buildPrefix {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s0 : Stage d0 n0 Good)
    (hstep : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ d : ℕ, 2 ≤ d → d ≤ D →
      ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d → Irreducible f →
        (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
            x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
          Good L (MvPolynomial.map φ F)) :
    ∀ m : ℕ, PrefixData d0 n0 Good m
  | 0 =>
    letI : Field s0.K := s0.instField
    { top := s0
      stage := fun _ => s0
      toTop := fun _ => RingHom.id s0.K }
  | m + 1 =>
    extendPrefix (buildPrefix s0 hstep m) (nextStep hstep m (buildPrefix s0 hstep m))

private noncomputable def trans {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1)) : ∀ (i j : ℕ), i ≤ j → G i →+* G j
  | i, 0, h => by
    have hi : i = 0 := Nat.eq_zero_of_le_zero h
    subst hi
    exact RingHom.id (G 0)
  | i, j + 1, h =>
    if heq : i = j + 1 then by
      subst heq
      exact RingHom.id (G (j + 1))
    else
      (stepHom j).comp (trans stepHom i j (by omega))

private lemma trans_refl {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1)) (i : ℕ) :
    trans stepHom i i le_rfl = RingHom.id (G i) := by
  cases i with
  | zero => rfl
  | succ j => simp [trans]

private lemma trans_succ {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1)) (i j : ℕ) (h : i ≤ j) :
    trans stepHom i (j + 1) (Nat.le_succ_of_le h) =
      (stepHom j).comp (trans stepHom i j h) := by
  have hne : i ≠ j + 1 := by omega
  simp [trans, hne]

private lemma trans_comp {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1)) :
    ∀ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k),
      (trans stepHom j k hjk).comp (trans stepHom i j hij) =
        trans stepHom i k (le_trans hij hjk) := by
  intro i j k
  induction k with
  | zero =>
    intro hij hjk
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    have hi : i = 0 := Nat.eq_zero_of_le_zero (le_trans hij hjk)
    subst hi; subst hj
    simp [trans_refl]
  | succ k ih =>
    intro hij hjk
    by_cases heq : j = k + 1
    · subst heq
      rw [trans_refl, RingHom.id_comp]
    · have hjk' : j ≤ k := by omega
      have hik' : i ≤ k := le_trans hij hjk'
      rw [trans_succ stepHom j k hjk', trans_succ stepHom i k hik', RingHom.comp_assoc,
        ih hij hjk']

private lemma buildPrefix_stage_eq {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s0 : Stage d0 n0 Good)
    (hstep : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ d : ℕ, 2 ≤ d → d ≤ D →
      ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d → Irreducible f →
        (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
            x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
          Good L (MvPolynomial.map φ F)) :
    ∀ (m i : ℕ) (hi : i ≤ m),
      (buildPrefix s0 hstep m).stage ⟨i, Nat.lt_succ_of_le hi⟩ =
        (buildPrefix s0 hstep i).top := by
  intro m
  induction m with
  | zero =>
    intro i hi
    have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h0
    rfl
  | succ m ih =>
    intro i hi
    by_cases hlt : i < m + 1
    · change (if h : i < m + 1 then (buildPrefix s0 hstep m).stage ⟨i, h⟩ else _) = _
      rw [dif_pos hlt]
      exact ih i (Nat.lt_succ_iff.mp hlt)
    · have heq : i = m + 1 := by omega
      subst heq
      change (if h : m + 1 < m + 1 then _ else (buildPrefix s0 hstep (m + 1)).top) = _
      rw [dif_neg (lt_irrefl _)]

private lemma extendPrefix_toTop_lt {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    {m : ℕ} (P : PrefixData d0 n0 Good m) (out : StepOut d0 n0 D Good m P)
    (i : Fin (m + 2)) (h : i.1 < m + 1) :
    (extendPrefix P out).toTop i =
      letI : Field (P.stage ⟨i.1, h⟩).K := (P.stage ⟨i.1, h⟩).instField
      letI : Field P.top.K := P.top.instField
      letI : Field out.next.K := out.next.instField
      stageHomCast (dif_pos h : (extendPrefix P out).stage i = P.stage ⟨i.1, h⟩)
        (out.φ.comp (P.toTop ⟨i.1, h⟩)) :=
  dif_pos h

private lemma extendPrefix_toTop_neg {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    {m : ℕ} (P : PrefixData d0 n0 Good m) (out : StepOut d0 n0 D Good m P)
    (i : Fin (m + 2)) (h : ¬ i.1 < m + 1) :
    (extendPrefix P out).toTop i =
      letI : Field out.next.K := out.next.instField
      stageHomCast (dif_neg h : (extendPrefix P out).stage i = out.next)
        (RingHom.id out.next.K) :=
  dif_neg h

private lemma buildPrefix_toTop_eq {d0 n0 D : ℕ}
    {Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop}
    (s0 : Stage d0 n0 Good)
    (hstep : ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ d : ℕ, 2 ≤ d → d ≤ D →
      ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
        f.IsHomogeneous d → Irreducible f →
        (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
            x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
          Good L (MvPolynomial.map φ F)) :
    let P := buildPrefix s0 hstep
    let G : ℕ → Type := fun k => (P k).top.K
    letI : ∀ k, Field (G k) := fun k => (P k).top.instField
    let stepHom : ∀ k, G k →+* G (k + 1) := fun k => (nextStep hstep k (P k)).φ
    ∀ (m i : ℕ) (hi : i ≤ m),
      stageHomCast (buildPrefix_stage_eq s0 hstep m i hi).symm
        ((P m).toTop ⟨i, Nat.lt_succ_of_le hi⟩) = trans stepHom i m hi := by
  intro P G stepHom m
  let : ∀ k, Field (G k) := fun k => (P k).top.instField
  induction m with
  | zero =>
    intro i hi
    have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst h0
    rw [trans_refl stepHom 0]
    rfl
  | succ m ih =>
    intro i hi
    by_cases hlt : i < m + 1
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      rw [trans_succ stepHom i m him, ← ih i him]
      have hcast : ∀ {s1 s2 s3 t : Stage d0 n0 Good} (h12 : s1 = s2) (h23 : s2 = s3)
          (ψ : StageHom s3 t),
          stageHomCast h12 (stageHomCast h23 ψ) = stageHomCast (h12.trans h23) ψ := by
        intro s1 s2 s3 t h12 h23 ψ
        subst h12; subst h23; rfl
      have hcomp : ∀ {s1 s2 t1 t2 : Stage d0 n0 Good} (h12 : s1 = s2)
          (ψ1 : StageHom s2 t1) (ψ2 : StageHom t1 t2),
          letI : Field s1.K := s1.instField
          letI : Field s2.K := s2.instField
          letI : Field t1.K := t1.instField
          letI : Field t2.K := t2.instField
          ψ2.comp (stageHomCast h12 ψ1) = stageHomCast h12 (ψ2.comp ψ1) := by
        intro s1 s2 t1 t2 h12 ψ1 ψ2
        subst h12; rfl
      rw [show (P (m + 1)).toTop ⟨i, Nat.lt_succ_of_le hi⟩ =
        (extendPrefix (P m) (nextStep hstep m (P m))).toTop ⟨i, Nat.lt_succ_of_le hi⟩ from rfl]
      rw [extendPrefix_toTop_lt (P m) (nextStep hstep m (P m)) ⟨i, Nat.lt_succ_of_le hi⟩ hlt]
      exact (hcast _ _ _).trans (hcomp _ _ _).symm
    · have heq : i = m + 1 := by omega
      subst heq
      rw [trans_refl stepHom (m + 1)]
      have hcast : ∀ {s1 s2 s3 t : Stage d0 n0 Good} (h12 : s1 = s2) (h23 : s2 = s3)
          (ψ : StageHom s3 t),
          stageHomCast h12 (stageHomCast h23 ψ) = stageHomCast (h12.trans h23) ψ := by
        intro s1 s2 s3 t h12 h23 ψ
        subst h12; subst h23; rfl
      rw [show (P (m + 1)).toTop ⟨m + 1, Nat.lt_succ_of_le hi⟩ =
        (extendPrefix (P m) (nextStep hstep m (P m))).toTop ⟨m + 1, Nat.lt_succ_of_le hi⟩ from rfl]
      rw [extendPrefix_toTop_neg (P m) (nextStep hstep m (P m)) ⟨m + 1, Nat.lt_succ_of_le hi⟩
        (lt_irrefl _)]
      exact hcast _ _ _

private lemma directLimit_lift_finset {G : ℕ → Type} [∀ m, Field (G m)]
    (stepHom : ∀ m, G m →+* G (m + 1))
    [DirectedSystem G (fun i j h => trans stepHom i j h)]
    {α : Type*} [DecidableEq α] (s : Finset α)
    (u : α → Ring.DirectLimit G (fun i j h => trans stepHom i j h)) :
    ∃ (m : ℕ) (v : α → G m),
      ∀ a ∈ s, Ring.DirectLimit.of G (fun i j h => trans stepHom i j h) m (v a) = u a := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ => 0, fun _ ha => absurd ha (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    rcases ih with ⟨m1, v1, hv1⟩
    have hmem : ∃ (i : ℕ) (x : G i),
        Ring.DirectLimit.of G (fun i j h => trans stepHom i j h) i x = u a :=
      Ring.DirectLimit.induction_on (u a) (fun i x => ⟨i, x, rfl⟩)
    rcases hmem with ⟨m2, x2, hx2⟩
    let m := max m1 m2
    have hm1 : m1 ≤ m := le_max_left m1 m2
    have hm2 : m2 ≤ m := le_max_right m1 m2
    refine ⟨m, fun b => if b = a then trans stepHom m2 m hm2 x2 else trans stepHom m1 m hm1 (v1 b),
      ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · simp only [↓reduceIte]
      rw [Ring.DirectLimit.of_f, hx2]
    · have hba : b ≠ a := fun h => ha (h ▸ hbs)
      simp only [hba, ↓reduceIte]
      rw [Ring.DirectLimit.of_f, hv1 b hbs]

theorem tower_theorem :
    ∀ d0 n0 D : ℕ, 1 ≤ d0 → d0 < n0 →
      (∃ (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop),
        (∃ (K0 : Type) (_ : Field K0) (_ : Countable K0) (F0 : MvPolynomial (Fin n0) K0),
          F0.IsHomogeneous d0 ∧ Good K0 F0) ∧
        (∀ (K : Type) [Field K] (F : MvPolynomial (Fin n0) K),
          Good K F → ∀ x : Fin n0 → K, x ≠ 0 → MvPolynomial.eval x F ≠ 0) ∧
        (∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
          F.IsHomogeneous d0 → Good K F →
          ∀ d : ℕ, 2 ≤ d → d ≤ D →
          ∀ f : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) K,
            f.IsHomogeneous d → Irreducible f →
            (∀ x : Fin (Nat.sqrt (d ^ 3) + 1) → K, x ≠ 0 → MvPolynomial.eval x f ≠ 0) →
            ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
              (∃ x : Fin (Nat.sqrt (d ^ 3) + 1) → L,
                x ≠ 0 ∧ MvPolynomial.eval x (MvPolynomial.map φ f) = 0) ∧
              Good L (MvPolynomial.map φ F))) →
      ∃ (K : Type) (_ : Field K),
        (∀ d n : ℕ, 1 ≤ d → d ≤ D → ((n : ℝ) > (d : ℝ) ^ (3 / 2 : ℝ)) →
          ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
            ∃ x : Fin n → K, x ≠ 0 ∧ MvPolynomial.eval x f = 0) ∧
        (∃ F : MvPolynomial (Fin n0) K, F.IsHomogeneous d0 ∧
          ∀ x : Fin n0 → K, x ≠ 0 → MvPolynomial.eval x F ≠ 0) := by
  intro d0 n0 D _ _ ⟨Good, ⟨K0, instFK0, instCK0, F0, hF0hom, hF0good⟩, haniso, hstep⟩
  let s0 : Stage d0 n0 Good := ⟨K0, instFK0, instCK0, F0, hF0hom, hF0good⟩
  let P := buildPrefix s0 hstep
  let G : ℕ → Type := fun m => (P m).top.K
  let : ∀ m, Field (G m) := fun m => (P m).top.instField
  let stepHom : ∀ m, G m →+* G (m + 1) := fun m => (nextStep hstep m (P m)).φ
  have hstepF : ∀ m, MvPolynomial.map (stepHom m) (P m).top.F = (P (m + 1)).top.F :=
    fun m => (nextStep hstep m (P m)).hF
  have htransF : ∀ i j (h : i ≤ j),
      MvPolynomial.map (trans stepHom i j h) (P i).top.F = (P j).top.F := by
    intro i j
    induction j with
    | zero =>
      intro h
      have hi : i = 0 := Nat.eq_zero_of_le_zero h
      subst hi
      rw [trans_refl, MvPolynomial.map_id]
    | succ j ih =>
      intro h
      by_cases heq : i = j + 1
      · subst heq
        rw [trans_refl, MvPolynomial.map_id]
      · have hij : i ≤ j := by omega
        rw [trans_succ stepHom i j hij, ← MvPolynomial.map_map, ih hij, hstepF j]
  let : DirectedSystem G (fun i j h => trans stepHom i j h) :=
    { map_self := fun i x => by simp [trans_refl]
      map_map := fun k j i hij hjk x => by
        simpa [RingHom.comp_apply] using
          congr_arg (fun φ : G i →+* G k => φ x) (trans_comp stepHom i j k hij hjk) }
  let Kinf : Type := Ring.DirectLimit G (fun i j h => trans stepHom i j h)
  let : Field Kinf := Field.DirectLimit.field G (trans stepHom)
  let of : ∀ m, G m →+* Kinf := fun m => Ring.DirectLimit.of G (fun i j h => trans stepHom i j h) m
  have hof_trans : ∀ i j (h : i ≤ j), (of j).comp (trans stepHom i j h) = of i := by
    intro i j h
    ext x
    exact Ring.DirectLimit.of_f h x
  refine ⟨Kinf, inferInstance, ?_, ?_⟩
  · -- C_{3/2} up to degree D
    intro d n hd1 hdD hn f hfhom
    have hmv : Nat.sqrt (d ^ 3) + 1 ≤ n := minVars_le_of_rpow_lt hn
    let f' := restrictVars hmv f
    have hf'hom : f'.IsHomogeneous d := restrictVars_isHomogeneous hmv hfhom
    rcases directLimit_lift_finset stepHom f'.support (fun mon => MvPolynomial.coeff mon f') with
      ⟨i, c, hc⟩
    let p : MvPolynomial (Fin (Nat.sqrt (d ^ 3) + 1)) (G i) :=
      ∑ mon ∈ f'.support, MvPolynomial.monomial mon (c mon)
    have hmap_p : MvPolynomial.map (of i) p = f' := by
      ext mon
      simp only [p, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      by_cases hmem : mon ∈ f'.support
      · rw [Finset.sum_eq_single mon]
        · simp only [↓reduceIte]
          exact hc mon hmem
        · intro b _ hbm; simp [hbm]
        · intro hm; exact absurd hmem hm
      · rw [Finset.sum_eq_zero]
        · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
        · intro b hb
          have hbm : b ≠ mon := fun h => hmem (h ▸ hb)
          simp [hbm]
    have hphom : p.IsHomogeneous d :=
      MvPolynomial.IsHomogeneous.of_map (of i).injective (hmap_p.symm ▸ hf'hom)
    let dfin : Fin (D + 1) := ⟨d, Nat.lt_succ_of_le hdD⟩
    rcases enumStage_surjective D (P i).top ⟨dfin, p⟩ with ⟨j, hj⟩
    let m : ℕ := Nat.pair i j
    have hunp : Nat.unpair m = (i, j) := Nat.unpair_pair i j
    have hunp1 : (Nat.unpair m).1 = i := congr_arg Prod.fst hunp
    have hunp2 : (Nat.unpair m).2 = j := congr_arg Prod.snd hunp
    have hi_le_m : i ≤ m := by
      have := Nat.unpair_left_le m
      rw [hunp1] at this
      exact this
    have hfin_eq : (⟨(Nat.unpair m).1, Nat.lt_succ_of_le (Nat.unpair_left_le m)⟩ : Fin (m + 1)) =
        ⟨i, Nat.lt_succ_of_le hi_le_m⟩ := Fin.ext hunp1
    have hstage_eq : (P m).stage ⟨(Nat.unpair m).1, Nat.lt_succ_of_le (Nat.unpair_left_le m)⟩ =
        (P i).top := by
      rw [hfin_eq]
      exact buildPrefix_stage_eq s0 hstep m i hi_le_m
    have htoTop_eq : stageHomCast hstage_eq.symm
        ((P m).toTop ⟨(Nat.unpair m).1, Nat.lt_succ_of_le (Nat.unpair_left_le m)⟩) =
        trans stepHom i m hi_le_m := by
      have h1 := buildPrefix_toTop_eq s0 hstep m i hi_le_m
      have hgen : ∀ (a b : Fin (m + 1)) (hab : a = b) (hs : (P m).stage b = (P i).top),
          stageHomCast (hab ▸ hs : (P m).stage a = (P i).top).symm ((P m).toTop a) =
          stageHomCast hs.symm ((P m).toTop b) := by
        intro a b hab hs
        subst hab
        rfl
      have h2 := hgen ⟨(Nat.unpair m).1, Nat.lt_succ_of_le (Nat.unpair_left_le m)⟩
        ⟨i, Nat.lt_succ_of_le hi_le_m⟩ hfin_eq (buildPrefix_stage_eq s0 hstep m i hi_le_m)
      exact h2.trans h1
    have hkill_raw := kill_transport hstage_eq
      ((P m).toTop ⟨(Nat.unpair m).1, Nat.lt_succ_of_le (Nat.unpair_left_le m)⟩)
      (trans stepHom i m hi_le_m) htoTop_eq (stepHom m) (Nat.unpair m).2 dfin hd1 p
      (by rw [hunp2]; exact hj) hphom ((nextStep hstep m (P m)).hkills)
    have hkill : ∃ y : Fin (Nat.sqrt (d ^ 3) + 1) → G (m + 1),
        y ≠ 0 ∧ MvPolynomial.eval y
          (MvPolynomial.map (trans stepHom i (m + 1) (Nat.le_succ_of_le hi_le_m)) p) = 0 := by
      rw [trans_succ stepHom i m hi_le_m]
      exact hkill_raw
    rcases hkill with ⟨y, hyne, hyev⟩
    let z : Fin (Nat.sqrt (d ^ 3) + 1) → Kinf := fun k => of (m + 1) (y k)
    have hzne : z ≠ 0 := by
      intro h0
      apply hyne
      ext k
      have hk := congr_fun h0 k
      exact (of (m + 1)).injective (by simpa [z] using hk)
    have hzev : MvPolynomial.eval z f' = 0 := by
      rw [← hmap_p, ← hof_trans i (m + 1) (Nat.le_succ_of_le hi_le_m), ← MvPolynomial.map_map]
      rw [eval_map_comp (of (m + 1)) y, hyev, map_zero]
    exact ⟨padVec z, padVec_ne_zero hmv hzne, by rw [eval_padVec_eq_eval_restrictVars hmv, hzev]⟩
  · -- Anisotropic form F_inf of degree d0 in n0 variables
    refine ⟨MvPolynomial.map (of 0) (P 0).top.F, (P 0).top.F_hom.map (of 0), ?_⟩
    intro x hxne hxev
    rcases directLimit_lift_finset stepHom (Finset.univ : Finset (Fin n0)) x with ⟨m, y, hy⟩
    have hyne : y ≠ 0 := by
      intro h0
      apply hxne
      ext k
      have hk := hy k (Finset.mem_univ k)
      rw [h0] at hk
      simpa using hk.symm
    have hFm : MvPolynomial.map (of 0) (P 0).top.F = MvPolynomial.map (of m) (P m).top.F := by
      rw [← htransF 0 m (Nat.zero_le m), MvPolynomial.map_map, hof_trans 0 m (Nat.zero_le m)]
    have hev0 : of m (MvPolynomial.eval y (P m).top.F) = 0 := by
      have hxeq : x = fun k => of m (y k) := funext fun k => (hy k (Finset.mem_univ k)).symm
      rw [hFm, hxeq, eval_map_comp] at hxev
      exact hxev
    have hyev : MvPolynomial.eval y (P m).top.F = 0 :=
      (of m).injective (by simpa using hev0)
    exact haniso (G m) (P m).top.F (P m).top.F_good y hyne hyev

end OMA.P_mo_217638_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_217638_R1_H2_R1.H1 :=
  OMA.P_mo_217638_R1_H2_R1_H1.tower_theorem
