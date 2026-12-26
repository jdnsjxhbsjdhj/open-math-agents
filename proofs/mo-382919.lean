import OMAStatements.S_mo_382919
import Mathlib

namespace OMA.P_mo_382919

open OMA.S_mo_382919 Polynomial

private noncomputable def expPoly (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range N, C ((Nat.factorial k : ℚ)⁻¹) * X ^ k

private noncomputable def logPoly (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.Ico 1 N, C ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) * X ^ k

private lemma aeval_expPoly {A : Type u} [CommRing A] [Algebra ℚ A] (N : ℕ) (x : A) :
    aeval x (expPoly N) = ∑ k ∈ Finset.range N, (Nat.factorial k : ℚ)⁻¹ • x ^ k := by
  simp [expPoly, Algebra.smul_def]

private lemma aeval_logPoly {A : Type u} [CommRing A] [Algebra ℚ A] (N : ℕ) (t : A) :
    aeval t (logPoly N) = ∑ k ∈ Finset.Ico 1 N, ((-1 : ℚ) ^ (k - 1) * (k : ℚ)⁻¹) • t ^ k := by
  simp [logPoly, Algebra.smul_def]

private lemma expPoly_eq_mod {A : Type u} [CommRing A] [Algebra ℚ A] {x : A} {M N : ℕ}
    (hx : x ^ M = 0) (hMN : M ≤ N) : aeval x (expPoly M) = aeval x (expPoly N) := by
  rw [aeval_expPoly, aeval_expPoly]
  apply Finset.sum_subset (Finset.range_mono hMN)
  intro k _ hk
  have hMk : M ≤ k := Nat.le_of_not_lt (by simpa using hk)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMk
  rw [pow_add, hx, zero_mul, smul_zero]

private lemma logPoly_eq_mod {A : Type u} [CommRing A] [Algebra ℚ A] {t : A} {M N : ℕ}
    (ht : t ^ M = 0) (hMN : M ≤ N) : aeval t (logPoly M) = aeval t (logPoly N) := by
  rw [aeval_logPoly, aeval_logPoly]
  apply Finset.sum_subset (by intro k hk; simp only [Finset.mem_Ico] at hk ⊢; exact ⟨hk.1, lt_of_lt_of_le hk.2 hMN⟩)
  intro k hk hkn
  simp only [Finset.mem_Ico] at hk hkn
  have hMk : M ≤ k := by omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMk
  rw [pow_add, ht, zero_mul, smul_zero]

private lemma coeff_eq_zero_of_deriv_lt (p : Polynomial ℚ) (N : ℕ)
    (h0 : p.coeff 0 = 0) (hd : ∀ k < N, p.derivative.coeff k = 0) :
    ∀ k < N + 1, p.coeff k = 0 := by
  intro k hk
  cases k with
  | zero => exact h0
  | succ m =>
    have hm := hd m (by omega)
    rw [coeff_derivative] at hm
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hm).resolve_right hne

private lemma expPoly_derivative (N : ℕ) :
    (expPoly (N + 1)).derivative = expPoly N := by
  rw [expPoly, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, derivative_C, add_zero]
  unfold expPoly
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul, derivative_X_pow, add_tsub_cancel_right]
  have hfk : (Nat.factorial (k + 1) : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ) = (Nat.factorial k : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
  calc C ((Nat.factorial (k + 1) : ℚ)⁻¹) * (C ((k + 1 : ℕ) : ℚ) * X ^ k)
      = C ((Nat.factorial (k + 1) : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ)) * X ^ k := by
          rw [← mul_assoc, ← map_mul]
    _ = C ((Nat.factorial k : ℚ)⁻¹) * X ^ k := by rw [hfk]

private lemma logPoly_derivative (N : ℕ) :
    (1 + X) * (logPoly (N + 1)).derivative = 1 - (-X : Polynomial ℚ) ^ N := by
  have hd : (logPoly (N + 1)).derivative = ∑ k ∈ Finset.range N, (-X : Polynomial ℚ) ^ k := by
    rw [logPoly, map_sum]
    have hico : Finset.Ico 1 (N + 1) = (Finset.range N).map
        ⟨fun k => k + 1, fun _ _ h => Nat.succ.inj h⟩ := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
      constructor
      · intro hk; exact ⟨k - 1, by omega, by change k - 1 + 1 = k; omega⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨Nat.succ_pos j, Nat.succ_lt_succ hj⟩
    rw [hico, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (C ((-1 : ℚ) ^ (k + 1 - 1) * ((k + 1 : ℕ) : ℚ)⁻¹) * X ^ (k + 1)).derivative = (-X : Polynomial ℚ) ^ k
    rw [add_tsub_cancel_right, derivative_C_mul, derivative_X_pow, add_tsub_cancel_right]
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hmul : (-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ) = (-1 : ℚ) ^ k := by
      field_simp
    calc C ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹) * (C ((k + 1 : ℕ) : ℚ) * X ^ k)
        = C ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ)) * X ^ k := by
            rw [← mul_assoc, ← map_mul]
      _ = C ((-1 : ℚ) ^ k) * X ^ k := by rw [hmul]
      _ = (-X : Polynomial ℚ) ^ k := by
            rw [show (-X : Polynomial ℚ) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow]
  rw [hd]
  have hgeom := geom_sum_mul (-X : Polynomial ℚ) N
  have h1 : (-X : Polynomial ℚ) - 1 = -(1 + X) := by ring
  rw [h1] at hgeom
  linear_combination -hgeom

private lemma expPoly_eval_zero (N : ℕ) (hN : 0 < N) : (expPoly N).eval 0 = 1 := by
  rw [expPoly, eval_finsetSum]
  cases N with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ']
    simp

private lemma logPoly_eval_zero (N : ℕ) : (logPoly N).eval 0 = 0 := by
  rw [logPoly, eval_finsetSum]
  apply Finset.sum_eq_zero
  intro k hk
  simp only [Finset.mem_Ico] at hk
  simp [zero_pow (show k ≠ 0 by omega)]

private lemma dvd_comp_of_dvd {p q r : Polynomial ℚ} {N : ℕ}
    (hr0 : r.eval 0 = 0) (hdvd : X ^ N ∣ p - q) : X ^ N ∣ p.comp r - q.comp r := by
  obtain ⟨s, hs⟩ := hdvd
  have hxr : X ∣ r := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  have hpow : X ^ N ∣ r ^ N := pow_dvd_pow_of_dvd hxr N
  have hcomp : p.comp r - q.comp r = r ^ N * s.comp r := by
    rw [← sub_comp, hs, mul_comp, pow_comp, X_comp]
  rw [hcomp]
  exact dvd_mul_of_dvd_left hpow _

private lemma logPoly_comp_expPoly_dvd (N : ℕ) (hN : 1 ≤ N) :
    X ^ N ∣ (logPoly N).comp (expPoly N - 1) - X := by
  cases N with
  | zero => omega
  | succ m =>
    let r : Polynomial ℚ := expPoly (m + 1) - 1
    let P : Polynomial ℚ := (logPoly (m + 1)).comp r - X
    have hr0 : r.eval 0 = 0 := by
      simp [r, expPoly_eval_zero (m + 1) (by omega)]
    have hP0 : P.coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]
      simp [P, eval_comp, hr0, logPoly_eval_zero]
    have hPderiv : X ^ m ∣ P.derivative := by
      have hdP : P.derivative = (logPoly (m + 1)).derivative.comp r * r.derivative - 1 := by
        simp [P, derivative_comp, mul_comm]
      rw [hdP]
      have hrd : r.derivative = expPoly m := by
        simp [r, expPoly_derivative]
      have hEm : X ^ m ∣ expPoly (m + 1) - expPoly m := by
        rw [expPoly, Finset.sum_range_succ, expPoly, add_sub_cancel_left]
        exact dvd_mul_left _ _
      have h1 : X ^ m ∣ (1 + r) * (logPoly (m + 1)).derivative.comp r - 1 := by
        have hbase : X ^ m ∣ (1 + X) * (logPoly (m + 1)).derivative - 1 := by
          rw [logPoly_derivative]
          have : (1 - (-X : Polynomial ℚ) ^ m) - 1 = -((-1 : Polynomial ℚ) ^ m * X ^ m) := by
            rw [show (-X : Polynomial ℚ) = (-1) * X by ring, mul_pow]; ring
          rw [this]
          exact dvd_neg.mpr (dvd_mul_left _ _)
        have hcmp := dvd_comp_of_dvd hr0 hbase
        simpa [sub_comp, mul_comp, add_comp, one_comp, X_comp] using hcmp
      have hrew : (logPoly (m + 1)).derivative.comp r * r.derivative - 1 =
          ((1 + r) * (logPoly (m + 1)).derivative.comp r - 1) -
            (logPoly (m + 1)).derivative.comp r * (expPoly (m + 1) - expPoly m) := by
        rw [hrd]; dsimp only [r]; ring
      rw [hrew]
      exact dvd_sub h1 (dvd_mul_of_dvd_right hEm _)
    rw [X_pow_dvd_iff]
    exact coeff_eq_zero_of_deriv_lt P m hP0 fun k hk => (X_pow_dvd_iff.mp hPderiv) k hk

private lemma expPoly_comp_logPoly_dvd (N : ℕ) (hN : 1 ≤ N) :
    X ^ N ∣ (expPoly N).comp (logPoly N) - (1 + X) := by
  cases N with
  | zero => omega
  | succ m =>
    let l : Polynomial ℚ := logPoly (m + 1)
    let Q : Polynomial ℚ := (expPoly (m + 1)).comp l
    have hl0 : l.eval 0 = 0 := logPoly_eval_zero (m + 1)
    have hQ0 : Q.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      simp [Q, eval_comp, hl0, expPoly_eval_zero (m + 1) (by omega)]
    have hode : X ^ m ∣ (1 + X) * Q.derivative - Q := by
      have hdQ : Q.derivative = (expPoly m).comp l * l.derivative := by
        simp [Q, derivative_comp, expPoly_derivative, mul_comm]
      have hEm : X ^ m ∣ (expPoly (m + 1)).comp l - (expPoly m).comp l := by
        have hbase : X ^ m ∣ expPoly (m + 1) - expPoly m := by
          rw [expPoly, Finset.sum_range_succ, expPoly, add_sub_cancel_left]
          exact dvd_mul_left _ _
        exact dvd_comp_of_dvd hl0 hbase
      have hlogd : X ^ m ∣ (1 + X) * l.derivative - 1 := by
        rw [show l = logPoly (m + 1) from rfl, logPoly_derivative]
        have : (1 - (-X : Polynomial ℚ) ^ m) - 1 = -((-1 : Polynomial ℚ) ^ m * X ^ m) := by
          rw [show (-X : Polynomial ℚ) = (-1) * X by ring, mul_pow]; ring
        rw [this]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      have hrew : (1 + X) * Q.derivative - Q =
          Q * ((1 + X) * l.derivative - 1) -
            (1 + X) * l.derivative * ((expPoly (m + 1)).comp l - (expPoly m).comp l) := by
        rw [hdQ]; dsimp only [Q]; ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right hlogd _) (dvd_mul_of_dvd_right hEm _)
    have hcoeff : ∀ k < m + 1, Q.coeff k = (1 + X : Polynomial ℚ).coeff k := by
      intro k hk
      induction k with
      | zero => simp [hQ0]
      | succ j ih =>
        have hodej := (X_pow_dvd_iff.mp hode) j (by omega)
        have hlhs : ((1 + X) * Q.derivative - Q).coeff j =
            ((j : ℚ) + 1) * Q.coeff (j + 1) + (j : ℚ) * Q.coeff j - Q.coeff j := by
          rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_derivative]
          cases j with
          | zero => simp
          | succ r =>
            rw [coeff_X_mul, coeff_derivative]
            push_cast
            ring
        rw [hlhs] at hodej
        have hprev := ih (by omega)
        rw [hprev] at hodej
        have hne : ((j : ℚ) + 1) ≠ 0 := by positivity
        cases j with
        | zero =>
          simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, coeff_add, coeff_one_zero,
            coeff_X_zero, sub_eq_zero] at hodej
          simpa [coeff_add, coeff_one, coeff_X] using hodej
        | succ r =>
          cases r with
          | zero =>
            simp only [coeff_add, coeff_one, coeff_X] at hodej ⊢
            norm_num at hodej ⊢
            linarith
          | succ s =>
            simp only [coeff_add, coeff_one, coeff_X] at hodej ⊢
            have hr0 : (if s + 2 = 0 then (1 : ℚ) else 0) = 0 := by simp
            have hr1 : (if (1 : ℕ) = s + 2 then (1 : ℚ) else 0) = 0 := by simp
            have hs0 : (if s + 3 = 0 then (1 : ℚ) else 0) = 0 := by simp
            have hs1 : (if (1 : ℕ) = s + 3 then (1 : ℚ) else 0) = 0 := by simp
            rw [hr0, hr1] at hodej
            rw [hs0, hs1]
            simp only [add_zero, mul_zero, sub_zero] at hodej
            have hne' : ((s + 2 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
            simpa using (mul_eq_zero.mp hodej).resolve_left hne'
    rw [X_pow_dvd_iff]
    intro k hk
    rw [coeff_sub, hcoeff k hk, sub_self]

private lemma expPoly_mul_mod {A : Type u} [CommRing A] [Algebra ℚ A] {x y : A} {M N : ℕ}
    (hx : x ^ M = 0) (hy : y ^ N = 0) :
    aeval x (expPoly M) * aeval y (expPoly N) = aeval (x + y) (expPoly (M + N)) := by
  rw [aeval_expPoly, aeval_expPoly, aeval_expPoly, Finset.sum_mul_sum]
  have h1 :
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N,
        ((Nat.factorial i : ℚ)⁻¹ • x ^ i) * ((Nat.factorial j : ℚ)⁻¹ • y ^ j) =
      ∑ p ∈ (Finset.range M ×ˢ Finset.range N),
        ((Nat.factorial p.1 : ℚ)⁻¹ * (Nat.factorial p.2 : ℚ)⁻¹) • (x ^ p.1 * y ^ p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h2 :
      ∑ k ∈ Finset.range (M + N), (Nat.factorial k : ℚ)⁻¹ • (x + y) ^ k =
      ∑ q ∈ (Finset.range (M + N)).sigma (fun k => Finset.range (k + 1)),
        ((Nat.factorial q.2 : ℚ)⁻¹ * (Nat.factorial (q.1 - q.2) : ℚ)⁻¹) •
          (x ^ q.2 * y ^ (q.1 - q.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hch : (Nat.factorial k : ℚ)⁻¹ * (k.choose i : ℚ) =
        (Nat.factorial i : ℚ)⁻¹ * (Nat.factorial (k - i) : ℚ)⁻¹ := by
      have hnat : (k.choose i : ℚ) * (Nat.factorial i : ℚ) * (Nat.factorial (k - i) : ℚ) =
          (Nat.factorial k : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
      have hfk : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hfi : (Nat.factorial i : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      have hfj : (Nat.factorial (k - i) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - i)
      field_simp; linarith
    calc (Nat.factorial k : ℚ)⁻¹ • (x ^ i * y ^ (k - i) * (k.choose i : A))
        = (Nat.factorial k : ℚ)⁻¹ • ((k.choose i : ℚ) • (x ^ i * y ^ (k - i))) := by
            rw [mul_comm, ← map_natCast (algebraMap ℚ A), ← Algebra.smul_def]
      _ = ((Nat.factorial k : ℚ)⁻¹ * (k.choose i : ℚ)) • (x ^ i * y ^ (k - i)) := by
            rw [smul_smul]
      _ = ((Nat.factorial i : ℚ)⁻¹ * (Nat.factorial (k - i) : ℚ)⁻¹) • (x ^ i * y ^ (k - i)) := by
            rw [hch]
  rw [h1, h2]
  symm
  let S := ((Finset.range (M + N)).sigma (fun k => Finset.range (k + 1))).filter
    (fun q => q.2 < M ∧ q.1 - q.2 < N)
  have hsub :
      ∑ q ∈ (Finset.range (M + N)).sigma (fun k => Finset.range (k + 1)),
        ((Nat.factorial q.2 : ℚ)⁻¹ * (Nat.factorial (q.1 - q.2) : ℚ)⁻¹) •
          (x ^ q.2 * y ^ (q.1 - q.2)) =
      ∑ q ∈ S,
        ((Nat.factorial q.2 : ℚ)⁻¹ * (Nat.factorial (q.1 - q.2) : ℚ)⁻¹) •
          (x ^ q.2 * y ^ (q.1 - q.2)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hqS
    simp only [Finset.mem_filter, hq, true_and, not_and_or, not_lt] at hqS
    rcases hqS with hi | hj
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
      rw [hd, pow_add, hx, zero_mul, zero_mul, smul_zero]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      rw [hd, pow_add, hy, zero_mul, mul_zero, smul_zero]
  rw [hsub]
  refine Finset.sum_nbij'
    (fun q => (q.2, q.1 - q.2))
    (fun p => ⟨p.1 + p.2, p.1⟩)
    (fun q hq => by
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hq ⊢
      exact hq.2)
    (fun p hp => by
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hp ⊢
      have h1 : p.1 < M := hp.1
      have h2 : p.2 < N := hp.2
      exact ⟨⟨Nat.add_lt_add h1 h2, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩, h1,
        by rw [add_tsub_cancel_left]; exact h2⟩)
    (fun q hq => by
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hq
      have hle : q.2 ≤ q.1 := Nat.le_of_lt_succ hq.1.2
      exact Sigma.ext (by dsimp; omega) (by simp))
    (fun p _ => by ext <;> dsimp <;> omega)
    (fun _ _ => rfl)

private lemma exp_isNilp_sub_one {A : Type u} [CommRing A] [Algebra ℚ A] {x : A} {M : ℕ}
    (hx : x ^ M = 0) : IsNilpotent (aeval x (expPoly M) - 1) := by
  cases M with
  | zero =>
    have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using hx.symm)
    exact ⟨1, Subsingleton.elim _ _⟩
  | succ m =>
    have hsum : aeval x (expPoly (m + 1)) - 1 =
        x * ∑ k ∈ Finset.range m, (Nat.factorial (k + 1) : ℚ)⁻¹ • x ^ k := by
      rw [aeval_expPoly, Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.mul_smul_comm, pow_succ']
    rw [hsum]
    exact Commute.isNilpotent_mul_right (Commute.all _ _) ⟨m + 1, hx⟩

private lemma log_isNilp {A : Type u} [CommRing A] [Algebra ℚ A] {t : A} {M : ℕ}
    (ht : t ^ M = 0) : IsNilpotent (aeval t (logPoly M)) := by
  cases M with
  | zero =>
    have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using ht.symm)
    exact ⟨1, Subsingleton.elim _ _⟩
  | succ m =>
    have hsum : aeval t (logPoly (m + 1)) =
        t * ∑ k ∈ Finset.range m, ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)⁻¹) • t ^ k := by
      rw [aeval_logPoly]
      have hico : Finset.Ico 1 (m + 1) = (Finset.range m).map
          ⟨fun k => k + 1, fun _ _ h => Nat.succ.inj h⟩ := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k - 1, by omega, by change k - 1 + 1 = k; omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨Nat.succ_pos j, Nat.succ_lt_succ hj⟩
      rw [hico, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((-1 : ℚ) ^ (k + 1 - 1) * ((k + 1 : ℕ) : ℚ)⁻¹) • t ^ (k + 1) = _
      rw [add_tsub_cancel_right, Algebra.mul_smul_comm, pow_succ']
    rw [hsum]
    exact Commute.isNilpotent_mul_right (Commute.all _ _) ⟨m + 1, ht⟩

private lemma exp_log_equiv (A : Type u) [CommRing A] [Algebra ℚ A] :
    ∃ φ : GaPts A ≃ GmPts A,
      (φ ⟨0, IsNilpotent.zero⟩).1 = 1 ∧
      (∀ x y : GaPts A,
        (φ ⟨x.1 + y.1, Commute.isNilpotent_add (Commute.all x.1 y.1) x.2 y.2⟩).1 =
          (φ x).1 * (φ y).1) ∧
      (∀ x : GaPts A, ∃ N : ℕ, x.1 ^ N = 0 ∧
        (φ x).1 = ∑ k ∈ Finset.range N, ((Nat.factorial k : ℚ)⁻¹) • x.1 ^ k) := by
  let toF : GaPts A → GmPts A := fun x =>
    ⟨aeval x.1 (expPoly x.2.choose), exp_isNilp_sub_one x.2.choose_spec⟩
  let invF : GmPts A → GaPts A := fun u =>
    ⟨aeval (u.1 - 1) (logPoly u.2.choose), log_isNilp u.2.choose_spec⟩
  let φ : GaPts A ≃ GmPts A :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        apply Subtype.ext
        set K₁ : ℕ := x.2.choose
        set K₂ : ℕ := (exp_isNilp_sub_one x.2.choose_spec).choose
        set N : ℕ := max 1 (max K₁ K₂)
        have hxN : x.1 ^ N = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left K₁ K₂) (le_max_right 1 _))
          change x.1 ^ max 1 (max K₁ K₂) = 0
          rw [hd, pow_add, x.2.choose_spec, zero_mul]
        have hstep1 : aeval (aeval x.1 (expPoly K₁) - 1) (logPoly K₂) =
            aeval (aeval x.1 (expPoly N) - 1) (logPoly N) := by
          have h1 := logPoly_eq_mod (exp_isNilp_sub_one x.2.choose_spec).choose_spec
            (le_trans (le_max_right K₁ K₂) (le_max_right 1 _))
          have h2 := expPoly_eq_mod x.2.choose_spec (le_trans (le_max_left K₁ K₂) (le_max_right 1 _))
          rw [h1, h2]
        change aeval (aeval x.1 (expPoly K₁) - 1) (logPoly K₂) = x.1
        rw [hstep1]
        obtain ⟨s, hs⟩ := logPoly_comp_expPoly_dvd N (le_max_left 1 _)
        have hval := congrArg (aeval x.1) hs
        simp only [map_sub, map_mul, map_pow, aeval_X, aeval_comp, aeval_one, hxN, zero_mul] at hval
        exact sub_eq_zero.mp hval
      right_inv := fun u => by
        apply Subtype.ext
        set K₁ : ℕ := u.2.choose
        set K₂ : ℕ := (log_isNilp u.2.choose_spec).choose
        set N : ℕ := max 1 (max K₁ K₂)
        have htN : (u.1 - 1) ^ N = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left K₁ K₂) (le_max_right 1 _))
          change (u.1 - 1) ^ max 1 (max K₁ K₂) = 0
          rw [hd, pow_add, u.2.choose_spec, zero_mul]
        have hstep1 : aeval (aeval (u.1 - 1) (logPoly K₁)) (expPoly K₂) =
            aeval (aeval (u.1 - 1) (logPoly N)) (expPoly N) := by
          have h1 := expPoly_eq_mod (log_isNilp u.2.choose_spec).choose_spec
            (le_trans (le_max_right K₁ K₂) (le_max_right 1 _))
          have h2 := logPoly_eq_mod u.2.choose_spec (le_trans (le_max_left K₁ K₂) (le_max_right 1 _))
          rw [h1, h2]
        change aeval (aeval (u.1 - 1) (logPoly K₁)) (expPoly K₂) = u.1
        rw [hstep1]
        obtain ⟨s, hs⟩ := expPoly_comp_logPoly_dvd N (le_max_left 1 _)
        have hval := congrArg (aeval (u.1 - 1)) hs
        simp only [map_sub, map_add, map_one, map_mul, map_pow, aeval_X, aeval_comp, htN,
          zero_mul] at hval
        have := sub_eq_zero.mp hval
        rw [this]; ring }
  refine ⟨φ, ?_, ?_, ?_⟩
  · change aeval (0 : A) (expPoly (IsNilpotent.zero : IsNilpotent (0 : A)).choose) = 1
    set K : ℕ := (IsNilpotent.zero : IsNilpotent (0 : A)).choose
    rw [expPoly_eq_mod (IsNilpotent.zero : IsNilpotent (0 : A)).choose_spec (le_max_right 1 K)]
    rw [← expPoly_eq_mod (M := 1) (pow_one (0 : A)) (le_max_left 1 K)]
    simp [expPoly]
  · intro x y
    change aeval (x.1 + y.1) (expPoly _) =
      aeval x.1 (expPoly x.2.choose) * aeval y.1 (expPoly y.2.choose)
    rw [expPoly_mul_mod x.2.choose_spec y.2.choose_spec]
    set M := x.2.choose + y.2.choose
    set K := (Commute.isNilpotent_add (Commute.all x.1 y.1) x.2 y.2).choose
    have hM : (x.1 + y.1) ^ M = 0 := by
      rw [add_pow]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : x.2.choose ≤ i
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [pow_add, x.2.choose_spec, zero_mul, zero_mul, zero_mul]
      · have hj : y.2.choose ≤ M - i := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
        rw [hd, pow_add, y.2.choose_spec, zero_mul, mul_zero, zero_mul]
    rw [expPoly_eq_mod (Commute.isNilpotent_add (Commute.all x.1 y.1) x.2 y.2).choose_spec
          (le_max_left K M),
        ← expPoly_eq_mod hM (le_max_right K M)]
  · intro x
    exact ⟨x.2.choose, x.2.choose_spec, aeval_expPoly _ _⟩

end OMA.P_mo_382919

theorem OMA.solution : type_of% @OMA.S_mo_382919.main := by
  refine ⟨?_, ?_, ?_, fun A _ _ => OMA.P_mo_382919.exp_log_equiv A⟩
  · intro A _
    refine ⟨⟨?_, ?_⟩, fun x => Subtype.ext (add_sub_cancel_right x.1 1),
      fun u => Subtype.ext (sub_add_cancel u.1 1), Subtype.ext (zero_add 1),
      fun B _ f x => by simp [OMA.S_mo_382919.toGm], ?_, ?_, ?_⟩
    · intro x y h
      apply Subtype.ext
      exact add_right_cancel (congrArg Subtype.val h)
    · intro u
      exact ⟨OMA.S_mo_382919.toGa u, Subtype.ext (sub_add_cancel u.1 1)⟩
    · intro x y
      exact ⟨Commute.isNilpotent_add (Commute.all x.1 y.1) x.2 y.2, x.2.neg⟩
    · intro u v
      have hu : IsNilpotent (u.1 - 1) := u.2
      have hv : IsNilpotent (v.1 - 1) := v.2
      refine ⟨?_, ?_⟩
      · have hrew : u.1 * v.1 - 1 = (u.1 - 1) * (v.1 - 1) + (u.1 - 1) + (v.1 - 1) := by ring
        rw [hrew]
        exact Commute.isNilpotent_add (Commute.all _ _)
          (Commute.isNilpotent_add (Commute.all _ _)
            (Commute.isNilpotent_mul_left (Commute.all _ _) hv) hu) hv
      · obtain ⟨n, hn⟩ := hu
        let w : A := ∑ k ∈ Finset.range n, (-(u.1 - 1)) ^ k
        have huw : u.1 * w = 1 := by
          have hgeom := geom_sum_mul (-(u.1 - 1)) n
          have h1 : (-(u.1 - 1) : A) - 1 = -u.1 := by ring
          have h0 : (-(u.1 - 1) : A) ^ n = 0 := by
            rw [neg_eq_neg_one_mul, mul_pow, hn, mul_zero]
          rw [h1, h0, zero_sub] at hgeom
          linear_combination -hgeom
        have hwnilp : IsNilpotent (w - 1) := by
          have : w - 1 = -(u.1 - 1) * w := by
            linear_combination huw
          rw [this]
          exact Commute.isNilpotent_mul_right (Commute.all _ _) u.2.neg
        exact ⟨⟨w, hwnilp⟩, huw⟩
    · intro x y hxy
      change (x.1 + 1) * (y.1 + 1) = (x.1 + y.1) + 1
      linear_combination hxy
  · dsimp only
    let A := Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3}
    let mk : Polynomial ℤ →+* A := Ideal.Quotient.mk _
    let xbar : A := mk Polynomial.X
    have hx : IsNilpotent xbar := ⟨3, by
      change mk (Polynomial.X ^ 3) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl⟩
    refine ⟨hx, ?_⟩
    intro heq
    change (xbar + 1) * (xbar + 1) = (xbar + xbar) + 1 at heq
    have hsq : xbar ^ 2 = 0 := by linear_combination heq
    have hmem : (Polynomial.X : Polynomial ℤ) ^ 2 ∈ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ 3} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [xbar, mk] using hsq
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hc2 := congrArg (fun p : Polynomial ℤ => p.coeff 2) hq
    simp [Polynomial.coeff_X_pow_mul'] at hc2
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    dsimp only
    let A := Polynomial (ZMod p) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ (p + 1)}
    let mk : Polynomial (ZMod p) →+* A := Ideal.Quotient.mk _
    let xbar : A := mk Polynomial.X
    have hxp : xbar ^ (p + 1) = 0 := by
      change mk (Polynomial.X ^ (p + 1)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have hpx : ∀ x : OMA.S_mo_382919.GaPts A, p • x.1 = 0 := fun x => by
      have hpA : (p : A) = 0 := by
        change mk (p : Polynomial (ZMod p)) = 0
        rw [show (p : Polynomial (ZMod p)) = Polynomial.C (p : ZMod p) by simp]
        simp
      rw [nsmul_eq_mul, hpA, zero_mul]
    have hu_nilp : IsNilpotent ((1 + xbar) - 1) := ⟨p + 1, by simpa using hxp⟩
    have hu_ne : (1 + xbar) ^ p ≠ 1 := by
      intro h1
      have hch : CharP A p := by
        refine ⟨fun n => ?_⟩
        constructor
        · intro hn
          have hmem : (Polynomial.C (n : ZMod p)) ∈
              Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ (p + 1)} := by
            rw [← Ideal.Quotient.eq_zero_iff_mem]
            simpa [mk] using hn
          rw [Ideal.mem_span_singleton] at hmem
          obtain ⟨q, hq⟩ := hmem
          have hc0 := congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) hq
          simp at hc0
          exact (ZMod.natCast_eq_zero_iff n p).mp hc0
        · intro hd
          have : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hd
          change mk (Polynomial.C (n : ZMod p)) = 0
          simp [this]
      have hfrob : (1 + xbar) ^ p = 1 + xbar ^ p := by
        rw [add_pow, Finset.sum_range_succ]
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
        have hmid : ∑ k ∈ Finset.range (p - 1),
            (1 : A) ^ (k + 1) * xbar ^ (p - (k + 1)) * (p.choose (k + 1) : A) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hklt : k + 1 < p := by
            have := Finset.mem_range.mp hk
            have := hp.pos
            omega
          have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hklt
          obtain ⟨q, hq⟩ := hdvd
          have hpA : (p : A) = 0 := by
            change mk (p : Polynomial (ZMod p)) = 0
            rw [show (p : Polynomial (ZMod p)) = Polynomial.C (p : ZMod p) by simp]
            simp
          rw [hq, Nat.cast_mul, hpA, zero_mul, mul_zero]
        have hsplit := Finset.sum_range_succ'
          (fun x : ℕ => (1 : A) ^ x * xbar ^ (p - x) * (p.choose x : A)) (p - 1)
        rw [hp1] at hsplit
        rw [hsplit, hmid, zero_add]
        simp [add_comm]
      rw [hfrob] at h1
      have hxp0 : xbar ^ p = 0 := by linear_combination h1
      have hmem : (Polynomial.X : Polynomial (ZMod p)) ^ p ∈
          Ideal.span {(Polynomial.X : Polynomial (ZMod p)) ^ (p + 1)} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        simpa [xbar, mk] using hxp0
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hcp := congrArg (fun f : Polynomial (ZMod p) => f.coeff p) hq
      simp [Polynomial.coeff_X_pow_mul'] at hcp
    refine ⟨hpx, ⟨⟨1 + xbar, hu_nilp⟩, hu_ne⟩, ?_⟩
    rintro ⟨φ, hhom⟩
    have h01 : (φ ⟨0, IsNilpotent.zero⟩).1 = 1 := by
      have h0 := hhom ⟨0, IsNilpotent.zero⟩ ⟨0, IsNilpotent.zero⟩
      have h1 : (φ ⟨0, IsNilpotent.zero⟩).1 * (φ ⟨0, IsNilpotent.zero⟩).1 =
          (φ ⟨0, IsNilpotent.zero⟩).1 * 1 := by simpa using h0.symm
      obtain ⟨k, hk⟩ := (φ ⟨0, IsNilpotent.zero⟩).2
      have hunit : IsUnit (φ ⟨0, IsNilpotent.zero⟩).1 := by
        have := IsNilpotent.isUnit_add_one ⟨k, hk⟩
        simpa [sub_add_cancel] using this
      exact hunit.mul_left_cancel h1
    have hnsmul : ∀ (n : ℕ) (x : OMA.S_mo_382919.GaPts A), IsNilpotent (n • x.1) :=
      fun n x => by
        rw [nsmul_eq_mul]
        exact Commute.isNilpotent_mul_left (Commute.all _ _) x.2
    have hpow : ∀ (n : ℕ) (x : OMA.S_mo_382919.GaPts A),
        (φ ⟨n • x.1, hnsmul n x⟩).1 = (φ x).1 ^ n := by
      intro n x
      induction n with
      | zero => simpa using h01
      | succ m ih =>
        have hstep := hhom ⟨m • x.1, hnsmul m x⟩ x
        have hsub : (⟨(m + 1) • x.1, hnsmul (m + 1) x⟩ : OMA.S_mo_382919.GaPts A) =
            ⟨m • x.1 + x.1, Commute.isNilpotent_add (Commute.all _ _) (hnsmul m x) x.2⟩ :=
          Subtype.ext (succ_nsmul x.1 m)
        exact (congrArg Subtype.val (congrArg φ hsub)).trans
          (hstep.trans ((congrArg (· * (φ x).1) ih).trans (pow_succ (φ x).1 m).symm))
    obtain ⟨x, hx⟩ := φ.surjective ⟨1 + xbar, hu_nilp⟩
    have hres := hpow p x
    have hz : (⟨p • x.1, hnsmul p x⟩ : OMA.S_mo_382919.GaPts A) = ⟨0, IsNilpotent.zero⟩ :=
      Subtype.ext (hpx x)
    have h1 := congrArg (fun z : OMA.S_mo_382919.GaPts A => (φ z).1) hz
    have h2 : (φ x).1 ^ p = (1 + xbar) ^ p := congrArg (fun z : OMA.S_mo_382919.GmPts A => z.1 ^ p) hx
    exact hu_ne (h2.symm.trans (hres.symm.trans (h1.trans h01)))
