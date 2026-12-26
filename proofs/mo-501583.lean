import OMAStatements.S_mo_501583

open OMA.S_mo_501583

private lemma coeff_zero_eq {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries.coeff 0 f = PowerSeries.constantCoeff f :=
  PowerSeries.coeff_zero_eq_constantCoeff_apply f

private lemma antidiag_sum {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal n) : x.1 + x.2 = n := by
  exact Finset.HasAntidiagonal.mem_antidiagonal.mp hx

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) :
    ∀ k n : ℕ, n < k → PowerSeries.coeff n (g ^ k) = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn
    exact absurd hn (Nat.not_lt_zero n)
  | succ k ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = n := antidiag_sum hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, coeff_zero_eq, hg0, mul_zero]
    · have hx1 : x.1 < k := by omega
      rw [ih x.1 hx1, zero_mul]

private lemma coeff_pow_congr_lt {R : Type*} [CommRing R] {g h : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) (hh0 : PowerSeries.constantCoeff h = 0)
    (n : ℕ) (hgh : ∀ j < n, PowerSeries.coeff j g = PowerSeries.coeff j h) :
    ∀ k : ℕ, 2 ≤ k → PowerSeries.coeff n (g ^ k) = PowerSeries.coeff n (h ^ k) := by
  intro k hk
  have hgen : ∀ m k : ℕ, (∀ j ≤ m, PowerSeries.coeff j g = PowerSeries.coeff j h) →
      PowerSeries.coeff m (g ^ k) = PowerSeries.coeff m (h ^ k) := by
    intro m k
    induction k generalizing m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hm
      rw [pow_succ g k, pow_succ h k, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = m := antidiag_sum hx
      rw [ih x.1 (fun j hj => hm j (by omega)), hm x.2 (by omega)]
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pow_succ g (k + 1), pow_succ h (k + 1), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = n := antidiag_sum hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_zero_eq, coeff_zero_eq, hg0, hh0, mul_zero, mul_zero]
      · by_cases hx1 : x.1 = 0
        · rw [hx1, coeff_pow_eq_zero_of_lt hg0 (k + 1) 0 (by omega),
              coeff_pow_eq_zero_of_lt hh0 (k + 1) 0 (by omega), zero_mul, zero_mul]
        · have hx1_lt : x.1 < n := by omega
          have hx2_lt : x.2 < n := by omega
          rw [hgen x.1 (k + 1) (fun j hj => hgh j (by omega)), hgh x.2 hx2_lt]

private noncomputable def invStep {R : Type*} [CommRing R] (f : PowerSeries R) (uInv : R)
    (n : ℕ) (rec : ∀ j, j < n → R) : R :=
  match n with
  | 0 => 0
  | 1 => uInv
  | m + 2 =>
    let gTrunc : PowerSeries R :=
      PowerSeries.mk fun j => if hj : j < m + 2 then rec j hj else 0
    (-uInv) * ∑ k ∈ Finset.Ico 2 (m + 3),
      PowerSeries.coeff k f * PowerSeries.coeff (m + 2) (gTrunc ^ k)

private noncomputable def invCoeffs {R : Type*} [CommRing R] (f : PowerSeries R) (uInv : R) :
    ℕ → R :=
  WellFounded.fix Nat.lt_wfRel.wf (fun n rec => invStep f uInv n rec)

private lemma invCoeffs_eq {R : Type*} [CommRing R] (f : PowerSeries R) (uInv : R) (n : ℕ) :
    invCoeffs f uInv n = invStep f uInv n (fun j _ => invCoeffs f uInv j) := by
  exact WellFounded.fix_eq Nat.lt_wfRel.wf (fun n rec => invStep f uInv n rec) n

theorem OMA.solution : type_of% @OMA.S_mo_501583.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ P _ p1 p2 hcop hp2
    have hnot : p1 ∉ P := by
      intro hp1
      rcases hcop with ⟨a, b, hab⟩
      have h1 : (1 : R) ∈ P := by
        rw [← hab]
        exact P.add_mem (P.mul_mem_left a hp1) (P.mul_mem_left b hp2)
      exact P.ne_top_iff_one.mp (Ideal.IsPrime.ne_top inferInstance) h1
    refine ⟨hnot, ?_⟩
    exact IsLocalization.map_units (Localization.AtPrime P) (⟨p1, hnot⟩ : P.primeCompl)
  · intro R _ P _ I J hsup hle
    have hnot_le : ¬ I ≤ P := by
      intro hIP
      have : (⊤ : Ideal R) ≤ P := by
        rw [← hsup]
        exact sup_le hIP hle
      exact (Ideal.IsPrime.ne_top inferInstance) (top_unique this)
    rcases Set.not_subset.mp hnot_le with ⟨a, haI, haP⟩
    exact ⟨a, haI, IsLocalization.map_units (Localization.AtPrime P) (⟨a, haP⟩ : P.primeCompl)⟩
  · intro R _ f g hg0
    constructor
    · rw [← coeff_zero_eq, psComp, PowerSeries.coeff_mk, Finset.range_one, Finset.sum_singleton,
          pow_zero, coeff_zero_eq, coeff_zero_eq, map_one, mul_one]
    · rw [psComp, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, pow_zero, pow_one, PowerSeries.coeff_one,
          if_neg one_ne_zero, mul_zero, zero_add]
  · intro R _ f hf0 hu
    let u : Rˣ := hu.unit
    let uInv : R := (u⁻¹ : Rˣ)
    have hmul_u : PowerSeries.coeff 1 f * uInv = 1 := by
      change (u : R) * ((u⁻¹ : Rˣ) : R) = 1
      exact u.val_inv
    let g : PowerSeries R := PowerSeries.mk (invCoeffs f uInv)
    have hg0 : PowerSeries.constantCoeff g = 0 := by
      rw [← coeff_zero_eq, PowerSeries.coeff_mk, invCoeffs_eq, invStep]
    have hg1 : PowerSeries.coeff 1 g = uInv := by
      rw [PowerSeries.coeff_mk, invCoeffs_eq, invStep]
    refine ⟨g, hg0, ?_, ?_⟩
    · rw [hg1]; exact u⁻¹.isUnit
    · ext n
      cases n with
      | zero =>
        rw [psComp, PowerSeries.coeff_mk, Finset.range_one, Finset.sum_singleton,
            pow_zero, coeff_zero_eq, hf0, zero_mul, PowerSeries.coeff_X, if_neg zero_ne_one]
      | succ n =>
        cases n with
        | zero =>
          simp only [psComp, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.range_one,
              Finset.sum_singleton, pow_zero, pow_one, coeff_zero_eq, hf0, zero_mul, zero_add,
              hg1, hmul_u, PowerSeries.coeff_X, ↓reduceIte]
        | succ n =>
          have hX0 : PowerSeries.coeff (n + 2) (PowerSeries.X : PowerSeries R) = 0 := by
            rw [PowerSeries.coeff_X, if_neg (by omega)]
          rw [hX0, psComp, PowerSeries.coeff_mk]
          have hsplit : ∑ k ∈ Finset.range (n + 3),
              PowerSeries.coeff k f * PowerSeries.coeff (n + 2) (g ^ k) =
              PowerSeries.coeff 1 f * PowerSeries.coeff (n + 2) g +
              ∑ k ∈ Finset.Ico 2 (n + 3),
                PowerSeries.coeff k f * PowerSeries.coeff (n + 2) (g ^ k) := by
            rw [show Finset.range (n + 3) = Finset.range 2 ∪ Finset.Ico 2 (n + 3) by
                  ext k; simp; omega,
                Finset.sum_union (by simp [Finset.disjoint_left]; omega)]
            simp [Finset.sum_range_succ, coeff_zero_eq, hf0]
          rw [hsplit]
          let gTrunc : PowerSeries R :=
            PowerSeries.mk fun j => if _hj : j < n + 2 then invCoeffs f uInv j else 0
          have hgTrunc0 : PowerSeries.constantCoeff gTrunc = 0 := by
            rw [← coeff_zero_eq, PowerSeries.coeff_mk, dif_pos (by omega : 0 < n + 2),
                invCoeffs_eq, invStep]
          have hcongr_sum : ∑ k ∈ Finset.Ico 2 (n + 3),
              PowerSeries.coeff k f * PowerSeries.coeff (n + 2) (g ^ k) =
              ∑ k ∈ Finset.Ico 2 (n + 3),
                PowerSeries.coeff k f * PowerSeries.coeff (n + 2) (gTrunc ^ k) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
            congr 1
            exact coeff_pow_congr_lt hg0 hgTrunc0 (n + 2) (fun j hj => by
              simp [g, gTrunc, hj]) k hk2
          rw [hcongr_sum]
          have hgn : PowerSeries.coeff (n + 2) g =
              -uInv * ∑ k ∈ Finset.Ico 2 (n + 3),
                PowerSeries.coeff k f * PowerSeries.coeff (n + 2) (gTrunc ^ k) := by
            rw [PowerSeries.coeff_mk, invCoeffs_eq, invStep]
          rw [hgn]
          have hcancel : PowerSeries.coeff 1 f * (-uInv) = -1 := by
            rw [mul_neg, hmul_u]
          calc PowerSeries.coeff 1 f * (-uInv * ∑ k ∈ Finset.Ico 2 (n + 3),
                  PowerSeries.coeff k f * PowerSeries.coeff (n + 2) (gTrunc ^ k)) +
                ∑ k ∈ Finset.Ico 2 (n + 3),
                  PowerSeries.coeff k f * PowerSeries.coeff (n + 2) (gTrunc ^ k)
              = (PowerSeries.coeff 1 f * (-uInv) + 1) *
                ∑ k ∈ Finset.Ico 2 (n + 3),
                  PowerSeries.coeff k f * PowerSeries.coeff (n + 2) (gTrunc ^ k) := by ring
            _ = 0 := by rw [hcancel, neg_add_cancel, zero_mul]
