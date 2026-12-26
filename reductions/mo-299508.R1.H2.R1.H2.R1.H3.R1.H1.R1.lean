import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The prime count handles the small primes. For the remaining primes, partition by
a logarithmic bin and by the value modulo the window-dependent modulus. Equal
values within a bucket are distinguished by the rank of their large prime factors.
A collision with distinct values gives one of the two signed shift hypotheses.
-/

namespace OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1

open Filter Real
open scoped Topology

open OMA.R_mo_299508_R1_H2_R1_H2_R1 (one_lt_log_of_three_le)

private noncomputable def scale (k m : ℕ) : ℝ := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))

private noncomputable def cutoff (k m : ℕ) : ℝ :=
  scale k m * Real.log (m : ℝ) / Real.sqrt (Real.sqrt (Real.log (m : ℝ)))

private noncomputable def modulus (m : ℕ) : ℕ :=
  max 1 ⌊Real.log (m : ℝ)⌋₊

private noncomputable def frequency (k m : ℕ) : ℕ :=
  max 1 ⌊scale k m / Real.log (m : ℝ) ^ 3⌋₊

private noncomputable def endpoint (k m : ℕ) : ℕ := m + ⌊scale k m⌋₊

private noncomputable def cofactor (k m p : ℕ) : ℕ := endpoint k m / p ^ 2

private noncomputable def value (k m p : ℕ) : ℕ := cofactor k m p * p ^ 2

private def jumps (k m : ℕ) : Set ℕ :=
  let M := scale k m
  let h := ⌊M⌋₊
  let P := ⌊2 * M * Real.sqrt (Real.log (m : ℝ))⌋₊
  let Q := ⌊M / Real.log (m : ℝ)⌋₊
  let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
  let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
  {p : ℕ | let q := cofactor k m p
    p.Prime ∧ h < p ∧ p ^ 3 ≤ endpoint k m ∧ (m - 1) / p ^ 2 < q ∧
      P < p ∧ Q < q ∧
      ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
        (2 * uv.1 * p + uv.2 * q - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m))}

private def core (k m : ℕ) : Set ℕ := {p ∈ jumps k m | ⌊cutoff k m⌋₊ < p}

private def close (k m p p' : ℕ) : Prop :=
  p < p' ∧ (p' - p) * frequency k m < p'

private def paired (k m p p' : ℕ) : Prop :=
  close k m p p' ∧ cofactor k m p' < cofactor k m p ∧
    ¬ p ∣ cofactor k m p' ∧ ¬ p' ∣ cofactor k m p

-- Both counts use the smaller prime of a close pair with a nonzero shift.
private def upward (k m : ℕ) : Set ℕ :=
  {p ∈ core k m | ∃ p' ∈ core k m, paired k m p p' ∧
    ∃ j : ℕ, 0 < j ∧ modulus m * j ≤ ⌊scale k m⌋₊ ∧
      value k m p' = value k m p + modulus m * j}

private def downward (k m : ℕ) : Set ℕ :=
  {p ∈ core k m | ∃ p' ∈ core k m, paired k m p p' ∧
    ∃ j : ℕ, 0 < j ∧ modulus m * j ≤ ⌊scale k m⌋₊ ∧
      value k m p = value k m p' + modulus m * j}

private noncomputable def logBin (w p : ℕ) : ℕ := ⌊(w : ℝ) * Real.log (p : ℝ)⌋₊

private noncomputable def bucketCount (k m : ℕ) : ℕ :=
  (logBin (frequency k m) (endpoint k m) + 1) * modulus m

private lemma prime_le_endpoint {k m p : ℕ} (hp : p ∈ jumps k m) : p ≤ endpoint k m := by
  have hprime : p.Prime := hp.1
  have hcube : p ^ 3 ≤ endpoint k m := hp.2.2.1
  exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans hcube

private lemma close_of_bin {k m p p' : ℕ} (hp : 0 < p) (hpp : p < p')
    (hbin : logBin (frequency k m) p = logBin (frequency k m) p') :
    close k m p p' := by
  refine ⟨hpp, ?_⟩
  let w : ℝ := frequency k m
  have hw : 0 ≤ w := by positivity
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp'0 : 0 < (p' : ℝ) := by exact_mod_cast hp.trans hpp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hfloor : (⌊w * Real.log (p : ℝ)⌋₊ : ℝ) ≤ w * Real.log (p : ℝ) :=
    Nat.floor_le (mul_nonneg hw (Real.log_nonneg hp1))
  have hbin' : w * Real.log (p' : ℝ) < w * Real.log (p : ℝ) + 1 := by
    calc
      _ < (⌊w * Real.log (p' : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ _ := by
        have hbinR : (⌊w * Real.log (p : ℝ)⌋₊ : ℝ) =
            (⌊w * Real.log (p' : ℝ)⌋₊ : ℝ) :=
          congrArg (fun b : ℕ => (b : ℝ)) hbin
        rw [← hbinR]
        linarith
  have hratio := Real.log_le_sub_one_of_pos (div_pos hp0 hp'0)
  rw [Real.log_div hp0.ne' hp'0.ne'] at hratio
  have hmul := mul_le_mul_of_nonneg_left hratio hw
  have hsmall : ((p' : ℝ) - p) * w / (p' : ℝ) < 1 := by
    have hEq : ((p' : ℝ) - p) * w / (p' : ℝ) = w - w * ((p : ℝ) / p') := by
      field_simp
    rw [hEq]
    linarith only [hmul, hbin']
  have hlt := (div_lt_iff₀ hp'0).1 hsmall
  rw [one_mul, ← Nat.cast_sub hpp.le] at hlt
  change ((p' - p : ℕ) : ℝ) * (frequency k m : ℝ) < (p' : ℝ) at hlt
  exact_mod_cast hlt

private def largePrimeFactors (h n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => h < p)

private noncomputable def rank (k m p : ℕ) : ℕ :=
  ((largePrimeFactors ⌊scale k m⌋₊ (value k m p)).filter (fun q => q < p)).card

private lemma value_le_endpoint (k m p : ℕ) : value k m p ≤ endpoint k m := by
  simpa only [value, cofactor, Nat.mul_comm (endpoint k m / p ^ 2)] using
    Nat.mul_div_le (endpoint k m) (p ^ 2)

private lemma mem_largePrimeFactors {k m p : ℕ} (hp : p ∈ jumps k m) :
    p ∈ largePrimeFactors ⌊scale k m⌋₊ (value k m p) := by
  have hprime : p.Prime := hp.1
  have hp2 : 0 < p ^ 2 := pow_pos hprime.pos 2
  have hq : 0 < cofactor k m p := lt_of_le_of_lt (Nat.zero_le _) hp.2.2.2.1
  refine Finset.mem_filter.mpr ⟨?_, hp.2.1⟩
  exact Nat.mem_primeFactors.mpr
    ⟨hprime, (show p ∣ p ^ 2 by simp [pow_two]).trans
      (show p ^ 2 ∣ value k m p from dvd_mul_left _ _),
      (Nat.mul_pos hq hp2).ne'⟩

private lemma rank_lt {k m p : ℕ} (hk : 0 < k) (hm : 3 ≤ m) (hp : p ∈ jumps k m) :
    rank k m p < k + 1 := by
  let M := scale k m
  let h := ⌊M⌋₊
  let n := value k m p
  let F := largePrimeFactors h n
  have hpF : p ∈ F := mem_largePrimeFactors hp
  have hn : 0 < n := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpF).1).2.2
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hM1 : 1 ≤ M := Real.one_le_rpow hm1 (one_div_pos.mpr hk').le
  have hMle : M ≤ (m : ℝ) := by
    have he : (1 : ℝ) / (k : ℝ) ≤ 1 :=
      (div_le_one hk').2 (by exact_mod_cast (show 1 ≤ k by omega))
    change (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (m : ℝ)
    exact (Real.rpow_le_rpow_of_exponent_le hm1 he).trans_eq (Real.rpow_one _)
  have hh1 : 1 ≤ h := Nat.le_floor (by exact_mod_cast hM1)
  have hhm : h ≤ m := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ M by linarith)).trans hMle
  have hroot : M ^ k = m := by
    dsimp only [M, scale]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    rw [one_div_mul_cancel hk'.ne', Real.rpow_one]
  have hmpow : m < (h + 1) ^ k := by
    have hlt : M < (h : ℝ) + 1 := Nat.lt_floor_add_one _
    have hreal : (m : ℝ) < ((h : ℝ) + 1) ^ k := by
      rw [← hroot]
      exact pow_lt_pow_left₀ hlt (show 0 ≤ M by linarith) hk.ne'
    exact_mod_cast hreal
  have hnlt : n < (h + 1) ^ (k + 1) := by
    calc
      n ≤ m + h := value_le_endpoint k m p
      _ ≤ 2 * m := by omega
      _ < 2 * (h + 1) ^ k := Nat.mul_lt_mul_of_pos_left hmpow (by decide)
      _ ≤ (h + 1) ^ (k + 1) := by
        rw [pow_succ, mul_comm ((h + 1) ^ k)]
        exact Nat.mul_le_mul_right _ (by omega)
  have hpows : (h + 1) ^ F.card ≤ ∏ q ∈ F, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun q hq => (Finset.mem_filter.mp hq).2
  have hprod : (∏ q ∈ F, q) ≤ n := by
    apply Nat.le_of_dvd hn
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have hcard : F.card < k + 1 := by
    by_contra! hfail
    have hle := Nat.pow_le_pow_right (by omega : 0 < h + 1) hfail
    exact (not_lt_of_ge (hle.trans (hpows.trans hprod))) hnlt
  exact (Finset.card_filter_le _ _).trans_lt hcard

private lemma rank_strict {k m p p' : ℕ} (hp : p ∈ jumps k m) (hpp : p < p')
    (hv : value k m p = value k m p') : rank k m p < rank k m p' := by
  unfold rank
  rw [← hv]
  let F := largePrimeFactors ⌊scale k m⌋₊ (value k m p)
  have hpF : p ∈ F := mem_largePrimeFactors hp
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨hqF, hql⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqF, hql.trans hpp⟩
  · intro hEq
    have hp' : p ∈ F.filter (fun q => q < p') := Finset.mem_filter.mpr ⟨hpF, hpp⟩
    have hp'' : p ∈ F.filter (fun q => q < p) := hEq.symm ▸ hp'
    exact (Nat.lt_irrefl p) (Finset.mem_filter.mp hp'').2

private lemma value_lower {k m p : ℕ} (hm : 0 < m) (hp : p ∈ jumps k m) :
    m ≤ value k m p := by
  have hprime : p.Prime := hp.1
  have hlt := (Nat.div_lt_iff_lt_mul (pow_pos hprime.pos 2)).1 hp.2.2.2.1
  change m - 1 < value k m p at hlt
  omega

private lemma cofactor_strict {k m p p' : ℕ} (hm : 0 < m)
    (hp : p ∈ jumps k m) (hpp : p < p') :
    cofactor k m p' < cofactor k m p := by
  let h := ⌊scale k m⌋₊
  let q := cofactor k m p
  let q' := cofactor k m p'
  have hh : h < p := hp.2.1
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hp.2.2.2.1
  by_contra! hle
  change q ≤ q' at hle
  have hstep : (p + 1) ^ 2 ≤ p' ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hmul : q * (p + 1) ^ 2 ≤ value k m p' :=
    (Nat.mul_le_mul_left _ hstep).trans (Nat.mul_le_mul_right _ hle)
  rw [show (p + 1) ^ 2 = p ^ 2 + (2 * p + 1) by ring, Nat.mul_add] at hmul
  have hgap := Nat.le_mul_of_pos_left (2 * p + 1) hq
  have hn := value_lower hm hp
  have hn' := value_le_endpoint k m p'
  change m ≤ q * p ^ 2 at hn
  change value k m p' ≤ m + h at hn'
  omega

private lemma not_dvd_both {m h a b p : ℕ}
    (ha : m ≤ a) (ha' : a ≤ m + h) (hb : m ≤ b) (hb' : b ≤ m + h)
    (hne : a ≠ b) (hp : h < p) (hd : p ∣ a) (hd' : p ∣ b) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hl := Nat.le_of_dvd (show 0 < b - a by omega) (Nat.dvd_sub hd' hd)
    omega
  · have hl := Nat.le_of_dvd (show 0 < a - b by omega) (Nat.dvd_sub hd hd')
    omega

private lemma pair_conditions {k m p p' : ℕ} (hm : 0 < m)
    (hp : p ∈ jumps k m) (hp' : p' ∈ jumps k m) (hclose : close k m p p')
    (hne : value k m p ≠ value k m p') : paired k m p p' := by
  have h₁ := value_lower hm hp
  have h₂ := value_le_endpoint k m p
  have h₃ := value_lower hm hp'
  have h₄ := value_le_endpoint k m p'
  let h := ⌊scale k m⌋₊
  change value k m p ≤ m + h at h₂
  change value k m p' ≤ m + h at h₄
  have hdp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (mem_largePrimeFactors hp)).1).2.1
  have hdp' := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (mem_largePrimeFactors hp')).1).2.1
  refine ⟨hclose, cofactor_strict hm hp hclose.1, ?_, ?_⟩
  · intro hd
    exact not_dvd_both h₁ h₂ h₃ h₄ hne hp.2.1 hdp (dvd_mul_of_dvd_left hd _)
  · intro hd
    exact not_dvd_both h₁ h₂ h₃ h₄ hne hp'.2.1 (dvd_mul_of_dvd_left hd _) hdp'

private lemma shift_of_modEq {m h w a b : ℕ}
    (ha : m ≤ a) (hb : b ≤ m + h) (hab : a < b) (he : Nat.ModEq w a b) :
    ∃ j : ℕ, 0 < j ∧ w * j ≤ h ∧ b = a + w * j := by
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add hab.le).mp he
  exact ⟨j, by
    by_contra! h
    have hz : j = 0 := by omega
    simp [hz] at hj
    omega, by omega, hj⟩

private lemma collision_of_bucket {k m p p' : ℕ} (hm : 0 < m) (hp : p ∈ core k m)
    (hp' : p' ∈ core k m) (hpp : p < p')
    (hbin : logBin (frequency k m) p = logBin (frequency k m) p')
    (hmod : Nat.ModEq (modulus m) (value k m p) (value k m p'))
    (hrank : rank k m p = rank k m p') :
    p ∈ upward k m ∪ downward k m := by
  have hclose := close_of_bin hp.1.1.pos hpp hbin
  rcases lt_trichotomy (value k m p) (value k m p') with hv | hv | hv
  · exact Or.inl ⟨hp, p', hp', pair_conditions hm hp.1 hp'.1 hclose hv.ne,
      shift_of_modEq (value_lower hm hp.1) (value_le_endpoint k m p') hv hmod⟩
  · exact ((rank_strict hp.1 hpp hv).ne hrank).elim
  · exact Or.inr ⟨hp, p', hp', pair_conditions hm hp.1 hp'.1 hclose hv.ne.symm,
      shift_of_modEq (value_lower hm hp'.1) (value_le_endpoint k m p) hv hmod.symm⟩

private lemma core_bound {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m) :
    (core k m).ncard ≤ bucketCount k m * (k + 1) + (upward k m).ncard + (downward k m).ncard := by
  let C := core k m
  let A := upward k m
  let B := downward k m
  let S := C \ (A ∪ B)
  let w := modulus m
  let f := frequency k m
  let label (p : ℕ) := ((logBin f p, value k m p % w), rank k m p)
  have hw : 0 < w := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  have hC : C.Finite := (Set.finite_Iic (endpoint k m)).subset
    (fun p hp => prime_le_endpoint hp.1)
  have hA : A.Finite := hC.subset (fun p hp => hp.1)
  have hB : B.Finite := hC.subset (fun p hp => hp.1)
  have hinj : Set.InjOn label S := by
    intro p hp p' hp' he
    have hb := congrArg (fun x => x.1.1) he
    have hr := congrArg (fun x => x.1.2) he
    have hRank := congrArg Prod.snd he
    rcases lt_trichotomy p p' with hlt | hEq | hgt
    · exact (hp.2 (collision_of_bucket (by omega) hp.1 hp'.1 hlt hb hr hRank)).elim
    · exact hEq
    · exact (hp'.2 (collision_of_bucket (by omega) hp'.1 hp.1 hgt hb.symm hr.symm hRank.symm)).elim
  have hS : S.ncard ≤ bucketCount k m * (k + 1) := by
    let T := (Set.Iic (logBin f (endpoint k m)) ×ˢ Set.Iio w) ×ˢ Set.Iio (k + 1)
    have hT : T.Finite := ((Set.finite_Iic _).prod (Set.finite_Iio _)).prod (Set.finite_Iio _)
    have hle := Set.ncard_le_ncard_of_injOn label (t := T) (fun p (hp : p ∈ S) => by
      have hp_pos : 0 < p := hp.1.1.1.pos
      have hlog : Real.log (p : ℝ) ≤ Real.log (endpoint k m : ℕ) := by
        apply Real.log_le_log (by exact_mod_cast hp_pos)
        exact_mod_cast prime_le_endpoint hp.1.1
      exact ⟨⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg f)),
        Nat.mod_lt _ hw⟩, rank_lt hk hm hp.1.1⟩) hinj hT
    simpa [T, bucketCount, w, f, Set.ncard_prod] using hle
  have hsub : C ⊆ S ∪ (A ∪ B) := by
    intro p hp
    by_cases hab : p ∈ A ∪ B
    · exact Or.inr hab
    · exact Or.inl ⟨hp, hab⟩
  have hfinS : S.Finite := hC.subset (fun p hp => hp.1)
  have h₁ := Set.ncard_le_ncard hsub (hfinS.union (hA.union hB))
  have h₂ := Set.ncard_union_le S (A ∪ B)
  have h₃ := Set.ncard_union_le A B
  change C.ncard ≤ bucketCount k m * (k + 1) + A.ncard + B.ncard
  omega

private lemma jumps_bound {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m) :
    (jumps k m).ncard ≤ Nat.primeCounting ⌊cutoff k m⌋₊ +
      bucketCount k m * (k + 1) + (upward k m).ncard + (downward k m).ncard := by
  let P := (Nat.primesLE ⌊cutoff k m⌋₊ : Set ℕ)
  have hsub : jumps k m ⊆ P ∪ core k m := by
    intro p hp
    by_cases hlarge : ⌊cutoff k m⌋₊ < p
    · exact Or.inr ⟨hp, hlarge⟩
    · exact Or.inl (Nat.mem_primesLE.mpr ⟨by omega, hp.1⟩)
  have hfin : (core k m).Finite := (Set.finite_Iic (endpoint k m)).subset
    (fun p hp => prime_le_endpoint hp.1)
  have h₁ := Set.ncard_le_ncard hsub ((Finset.finite_toSet _).union hfin)
  have h₂ := Set.ncard_union_le P (core k m)
  have h₃ := core_bound hk hm
  have hP : P.ncard = Nat.primeCounting ⌊cutoff k m⌋₊ := by
    simp only [P, Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]
  omega

private lemma tendsto_scale {k : ℕ} (hk : 0 < k) : Tendsto (scale k) atTop atTop := by
  unfold scale
  exact (tendsto_rpow_atTop (one_div_pos.mpr (by exact_mod_cast hk))).comp
    tendsto_natCast_atTop_atTop

private lemma log_top : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma sqrt_scale_eq (k m : ℕ) :
    Real.sqrt (scale k m) = (m : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
  unfold scale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

private lemma tendsto_log_div_scale {k : ℕ} (hk : 0 < k) :
    Tendsto (fun m : ℕ => Real.log (m : ℝ) / scale k m) atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact ((isLittleO_log_rpow_atTop (one_div_pos.mpr hk')).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop

private lemma tendsto_bucket {k : ℕ} (hk : 0 < k) :
    Tendsto (fun m : ℕ => (bucketCount k m : ℝ) / scale k m) atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog_sqrt : Tendsto
      (fun m : ℕ => Real.log (m : ℝ) / Real.sqrt (scale k m)) atTop (𝓝 0) := by
    simp only [sqrt_scale_eq]
    exact ((isLittleO_log_rpow_atTop (one_div_pos.mpr (by positivity : 0 < 2 * (k : ℝ)))).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have heq (m : ℕ) :
      (Real.log (m : ℝ) / Real.sqrt (scale k m)) ^ 2 =
        Real.log (m : ℝ) ^ 2 / scale k m := by
    have hM : 0 ≤ scale k m := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [div_pow, Real.sq_sqrt hM]
  have hlog_sq : Tendsto (fun m : ℕ => Real.log (m : ℝ) ^ 2 / scale k m) atTop (𝓝 0) := by
    simpa only [heq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hlog_sqrt.pow 2
  have hInvL : Tendsto (fun m : ℕ => (2 : ℝ) / Real.log (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_top
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => by
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    (by simpa only [mul_zero, add_zero] using
      (hInvL.add (hlog_sq.const_mul 2)).add (tendsto_log_div_scale hk))
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
  let M := scale k m
  let L := Real.log (m : ℝ)
  let w := modulus m
  let f := frequency k m
  have hL1 : 1 < L := one_lt_log_of_three_le hm
  have hL : 0 < L := by linarith
  have hM : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  have hw : (w : ℝ) ≤ L := by
    dsimp only [w, modulus]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hL1.le (Nat.floor_le hL.le)
  have hf : (f : ℝ) ≤ M / L ^ 3 + 1 := by
    dsimp only [f, frequency]
    rw [Nat.cast_max, Nat.cast_one]
    have hq : 0 ≤ M / L ^ 3 := by positivity
    exact max_le (by linarith) (by linarith [Nat.floor_le hq])
  have hw0 : 0 ≤ (w : ℝ) := Nat.cast_nonneg _
  have hf0 : 0 ≤ (f : ℝ) := Nat.cast_nonneg _
  have hMle : M ≤ (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have he : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk').2
      (by exact_mod_cast (show 1 ≤ k by omega))
    change (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (m : ℝ)
    exact (Real.rpow_le_rpow_of_exponent_le hm1 he).trans_eq (Real.rpow_one _)
  have hEnd_le : endpoint k m ≤ m ^ 2 := by
    have hfl : ⌊M⌋₊ ≤ m := by
      exact_mod_cast (Nat.floor_le hM.le).trans hMle
    unfold endpoint
    have hsum : m + m ≤ m ^ 2 := by
      have hh := Nat.mul_le_mul_right m (show 2 ≤ m by omega)
      simpa [pow_two, two_mul] using hh
    exact (Nat.add_le_add_left hfl m).trans hsum
  have hEnd_pos : 0 < (endpoint k m : ℝ) := by
    exact_mod_cast (show 0 < endpoint k m by unfold endpoint; omega)
  have hlog : Real.log (endpoint k m : ℝ) ≤ 2 * L := by
    have hb := Real.log_le_log hEnd_pos (show (endpoint k m : ℝ) ≤ (m : ℝ) ^ 2 by
      exact_mod_cast hEnd_le)
    simpa [L, Real.log_pow] using hb
  have hlog_nn : 0 ≤ Real.log (endpoint k m : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ endpoint k m by unfold endpoint; omega)
  have hcount : (bucketCount k m : ℝ) ≤ ((M / L ^ 3 + 1) * (2 * L) + 1) * L := by
    unfold bucketCount logBin
    push_cast
    have hfl := Nat.floor_le (mul_nonneg hf0 hlog_nn)
    apply mul_le_mul _ hw hw0 (by positivity)
    linarith only [hfl, mul_le_mul hf hlog hlog_nn (by positivity : 0 ≤ M / L ^ 3 + 1)]
  calc
    _ ≤ (((M / L ^ 3 + 1) * (2 * L) + 1) * L) / M :=
      div_le_div_of_nonneg_right hcount hM.le
    _ = 2 / L + 2 * (L ^ 2 / M) + L / M := by field_simp

private lemma tendsto_cutoff_prime_count {k : ℕ} (hk : 0 < k) :
    Tendsto (fun m : ℕ => (Nat.primeCounting ⌊cutoff k m⌋₊ : ℝ) / scale k m)
      atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : Tendsto (fun m : ℕ => Real.sqrt (Real.sqrt (Real.log (m : ℝ)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp log_top)
  have hInv : Tendsto
      (fun m : ℕ => 2 * (k : ℝ) * Real.log 4 / Real.sqrt (Real.sqrt (Real.log (m : ℝ))))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hq
  have hSqrt : Tendsto (fun m : ℕ => Real.sqrt (Real.log (m : ℝ) / scale k m))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_log_div_scale hk)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => by
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
    (by simpa only [add_zero] using hInv.add hSqrt)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
  let M := scale k m
  let L := Real.log (m : ℝ)
  let D := Real.sqrt (Real.sqrt L)
  let X := cutoff k m
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hL1 : 1 < L := one_lt_log_of_three_le hm
  have hL : 0 < L := by linarith
  have hM1 : 1 < M := Real.one_lt_rpow hm1 (one_div_pos.mpr hk')
  have hM : 0 < M := by linarith
  have hD1 : 1 ≤ D := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hL1.le)
  have hD : 0 < D := by linarith
  have hDL : D ≤ L :=
    (Real.sqrt_le_self_iff.mpr (Or.inr (Real.one_le_sqrt.mpr hL1.le))).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hL1.le))
  have hXdef : X = M * L / D := rfl
  have hMX : M ≤ X := by
    rw [hXdef, le_div_iff₀ hD]
    exact mul_le_mul_of_nonneg_left hDL hM.le
  have hX1 : 1 < X := hM1.trans_le hMX
  have hX : 0 < X := by linarith
  have hlogM : Real.log M = L / (k : ℝ) := by
    unfold M scale L
    rw [Real.log_rpow (by positivity)]
    ring
  have hlogX : L / (2 * (k : ℝ)) ≤ Real.log (Real.sqrt X) := by
    rw [Real.log_sqrt hX.le]
    have hh := Real.log_le_log hM hMX
    rw [hlogM] at hh
    calc
      _ = (L / (k : ℝ)) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hh (by norm_num)
  have hpart1 : Real.log 4 * X / Real.log (Real.sqrt X) / M ≤
      2 * (k : ℝ) * Real.log 4 / D := by
    have hb := div_le_div_of_nonneg_left
      (mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hX.le)
      (by positivity : 0 < L / (2 * (k : ℝ))) hlogX
    calc
      _ ≤ (Real.log 4 * X / (L / (2 * (k : ℝ)))) / M :=
        div_le_div_of_nonneg_right hb hM.le
      _ = _ := by rw [hXdef]; field_simp
  have hpart2 : Real.sqrt X / M ≤ Real.sqrt (L / M) := by
    have hXL : X ≤ M * L := by
      rw [hXdef]
      exact div_le_self (by positivity) hD1
    have hh : X / M ^ 2 ≤ L / M := by
      apply (div_le_iff₀ (sq_pos_of_pos hM)).2
      calc
        X ≤ M * L := hXL
        _ = (L / M) * M ^ 2 := by field_simp
    have hrew : Real.sqrt X / M = Real.sqrt (X / M ^ 2) := by
      rw [Real.sqrt_div hX.le, Real.sqrt_sq hM.le]
    rw [hrew]
    exact Real.sqrt_le_sqrt hh
  have hpi := div_le_div_of_nonneg_right (Chebyshev.pi_le_log4_mul_div hX1) hM.le
  rw [add_div] at hpi
  exact hpi.trans (add_le_add hpart1 hpart2)

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Tendsto (fun m : ℕ =>
    let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    let h := ⌊M⌋₊
    let L := Real.log (m : ℝ)
    let w := max 1 ⌊L⌋₊
    let f := max 1 ⌊M / L ^ 3⌋₊
    let q := fun p : ℕ => (m + h) / p ^ 2
    let n := fun p : ℕ => q p * p ^ 2
    let P := ⌊2 * M * Real.sqrt L⌋₊
    let Q := ⌊M / L⌋₊
    let B := ⌊M * L / Real.sqrt (Real.sqrt L)⌋₊
    let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
    let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
    let C : Set ℕ := {p : ℕ | (p.Prime ∧ h < p ∧ p ^ 3 ≤ m + h ∧
      (m - 1) / p ^ 2 < q p ∧ P < p ∧ Q < q p ∧
      ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
        (2 * uv.1 * p + uv.2 * q p - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m))) ∧ B < p}
    ({p ∈ C | ∃ p' ∈ C, ((p < p' ∧ (p' - p) * f < p') ∧
      q p' < q p ∧ (¬ p ∣ q p') ∧ (¬ p' ∣ q p)) ∧
      ∃ j : ℕ, 0 < j ∧ w * j ≤ h ∧ n p' = n p + w * j}.ncard : ℝ) / M)
    atTop (𝓝 0)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Tendsto (fun m : ℕ =>
    let M := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    let h := ⌊M⌋₊
    let L := Real.log (m : ℝ)
    let w := max 1 ⌊L⌋₊
    let f := max 1 ⌊M / L ^ 3⌋₊
    let q := fun p : ℕ => (m + h) / p ^ 2
    let n := fun p : ℕ => q p * p ^ 2
    let P := ⌊2 * M * Real.sqrt L⌋₊
    let Q := ⌊M / L⌋₊
    let B := ⌊M * L / Real.sqrt (Real.sqrt L)⌋₊
    let r := Nat.sqrt (Nat.sqrt (Nat.sqrt h))
    let U := (Finset.Icc 1 r).product (Finset.Icc 1 r)
    let C : Set ℕ := {p : ℕ | (p.Prime ∧ h < p ∧ p ^ 3 ≤ m + h ∧
      (m - 1) / p ^ 2 < q p ∧ P < p ∧ Q < q p ∧
      ¬ (∃ uv ∈ U, uv.1 * uv.2 * h < p ∧
        (2 * uv.1 * p + uv.2 * q p - Nat.sqrt h) ^ 3 ≤ 27 * (uv.1 ^ 2 * uv.2 * m))) ∧ B < p}
    ({p ∈ C | ∃ p' ∈ C, ((p < p' ∧ (p' - p) * f < p') ∧
      q p' < q p ∧ (¬ p ∣ q p') ∧ (¬ p' ∣ q p)) ∧
      ∃ j : ℕ, 0 < j ∧ w * j ≤ h ∧ n p = n p' + w * j}.ncard : ℝ) / M)
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 k hk
  have hk0 : 0 < k := by omega
  change Tendsto (fun m : ℕ => ((jumps k m).ncard : ℝ) / scale k m) atTop (𝓝 0)
  have hu : Tendsto (fun m : ℕ => ((upward k m).ncard : ℝ) / scale k m) atTop (𝓝 0) :=
    h1 k hk
  have hd : Tendsto (fun m : ℕ => ((downward k m).ncard : ℝ) / scale k m) atTop (𝓝 0) :=
    h2 k hk
  have hSmall := (tendsto_bucket hk0).mul_const ((k : ℝ) + 1)
  have hsum : Tendsto (fun m : ℕ =>
      ((Nat.primeCounting ⌊cutoff k m⌋₊ + bucketCount k m * (k + 1) +
          (upward k m).ncard + (downward k m).ncard : ℕ) : ℝ) / scale k m)
      atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, add_zero, zero_mul,
      div_mul_eq_mul_div] using
      (((tendsto_cutoff_prime_count hk0).add hSmall).add hu).add hd
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => by
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hsum
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with m hm
  exact div_le_div_of_nonneg_right (by exact_mod_cast jumps_bound hk0 hm)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1
