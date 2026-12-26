import OMAStatements.S_mo_383557
import Mathlib

namespace OMA_Helpers
open NumberField Filter Asymptotics OMA.S_mo_383557

lemma tot (n : ℕ) : 0 < n → (Odd n → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; omega
  | one => intro _; simp
  | prime_pow p k hp hk =>
    intro _
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
    have h1 : 1 ≤ (q + 2) ^ m := Nat.one_le_pow _ _ (by omega)
    have h2 : q + 2 - 1 = q + 1 := by omega
    rw [h2, pow_succ]
    generalize (q + 2) ^ m = x at h1
    have h3 : x ≤ x ^ 2 := by nlinarith
    constructor
    · intro ho
      have hq : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | h
        · exact absurd (Nat.odd_mul.mp ho).2 (by decide)
        · exact h
      calc x * (q + 2) ≤ x ^ 2 * (q + 1) ^ 2 := Nat.mul_le_mul h3 (by nlinarith)
        _ = _ := by ring
    · calc x * (q + 2) ≤ x ^ 2 * (2 * (q + 1) ^ 2) := Nat.mul_le_mul h3 (by nlinarith)
        _ = _ := by ring
  | coprime a b ha hb hab iha ihb =>
    intro _
    obtain ⟨a1, a2⟩ := iha (by omega)
    obtain ⟨b1, b2⟩ := ihb (by omega)
    rw [Nat.totient_mul hab, mul_pow]
    refine ⟨fun h => Nat.mul_le_mul (a1 (Nat.odd_mul.mp h).1) (b1 (Nat.odd_mul.mp h).2), ?_⟩
    rcases Nat.even_or_odd a with h | h
    · have hb' : Odd b := by
        rw [← Nat.not_even_iff_odd]
        intro h'
        have := Nat.dvd_gcd h.two_dvd h'.two_dvd
        rw [hab] at this
        omega
      calc a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 := Nat.mul_le_mul a2 (b1 hb')
        _ = _ := by ring
    · calc a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul (a1 h) b2
        _ = _ := by ring

variable (K : Type) [Field K] [NumberField K]

lemma tors_le : Units.torsionOrder K ≤ 2 * Module.finrank ℚ K ^ 2 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Units.torsion K, orderOf μ = Units.torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [← IsPrimitiveRoot.iff_orderOf, ← IsPrimitiveRoot.coe_submonoidClass_iff,
    ← IsPrimitiveRoot.coe_units_iff] at hμ
  replace hμ := hμ.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp := Units.torsionOrder_pos K
  have h1 := Polynomial.cyclotomic_eq_minpoly_rat hμ hp
  have h2 := minpoly.natDegree_le (A := ℚ) (algebraMap (𝓞 K) K ((μ : (𝓞 K)ˣ) : 𝓞 K))
  have h3 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_cyclotomic] at h3
  have h4 : (Units.torsionOrder K).totient ≤ Module.finrank ℚ K := by
    rw [h3]; exact h2
  exact (tot _ hp).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 2))

lemma disc_pos : 0 < absDisc K := by
  unfold absDisc
  exact_mod_cast abs_pos.mpr (discr_ne_zero K)

lemma one_le_disc : 1 ≤ absDisc K := by
  unfold absDisc
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

lemma key : |Real.log (dedekindZeta_residue K) -
    (Real.log (classNumber K * Units.regulator K) - (1 / 2 : ℝ) * Real.log (absDisc K))|
    ≤ 12 * (Module.finrank ℚ K : ℝ) := by
  have hd := disc_pos K
  have hR := Units.regulator_pos K
  have hh : (0 : ℝ) < classNumber K := Nat.cast_pos.mpr (classNumber_pos K)
  have hw : (0 : ℝ) < Units.torsionOrder K := Nat.cast_pos.mpr (Units.torsionOrder_pos K)
  have hπ := Real.pi_pos
  have hdd : dedekindZeta_residue K = (2 ^ InfinitePlace.nrRealPlaces K *
      (2 * Real.pi) ^ InfinitePlace.nrComplexPlaces K * (classNumber K * Units.regulator K)) /
      (Units.torsionOrder K * Real.sqrt (absDisc K)) := by
    rw [dedekindZeta_residue_def, absDisc, Int.cast_abs]
    ring
  have hs := Real.sqrt_pos.mpr hd
  rw [hdd, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul hw.ne' hs.ne', Real.log_pow,
    Real.log_pow, Real.log_sqrt hd.le]
  have hr := InfinitePlace.card_add_two_mul_card_eq_rank K
  have hN : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hr' : (InfinitePlace.nrRealPlaces K : ℝ) + 2 * InfinitePlace.nrComplexPlaces K
    = Module.finrank ℚ K := by exact_mod_cast hr
  have hN' : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hN
  have hw1 : (1 : ℝ) ≤ Units.torsionOrder K := by exact_mod_cast Units.torsionOrder_pos K
  have hw2 : (Units.torsionOrder K : ℝ) ≤ 2 * (Module.finrank ℚ K : ℝ) ^ 2 := by
    exact_mod_cast tors_le K
  have l0 := Real.log_nonneg hw1
  have l1 := Real.log_le_log hw hw2
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at l1
  have l2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Module.finrank ℚ K by linarith)
  have l3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have l4 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have l5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)
  have l6 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  have l7 := Real.pi_lt_four
  have r1 : (0 : ℝ) ≤ InfinitePlace.nrRealPlaces K := Nat.cast_nonneg _
  have r2 : (0 : ℝ) ≤ InfinitePlace.nrComplexPlaces K := Nat.cast_nonneg _
  have m1 := mul_nonneg r1 l4
  have m2 := mul_nonneg r2 l6
  have m3 := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith) r1
  have m4 := mul_le_mul_of_nonneg_left (show Real.log (2 * Real.pi) ≤ 7 by linarith) r2
  push_cast at l1
  rw [abs_le]
  constructor <;> linarith

lemma rb_iff (eps c : ℝ) (hc : 0 < c) : ResidueBound K eps c ↔
    |Real.log (dedekindZeta_residue K)| ≤ eps * Real.log (absDisc K) - Real.log c := by
  have hd := disc_pos K
  have hk := dedekindZeta_residue_pos K
  have p1 := Real.rpow_pos_of_pos hd eps
  have p2 := Real.rpow_pos_of_pos hd (-eps)
  unfold ResidueBound
  rw [← Real.log_le_log_iff (by positivity) hk, ← Real.log_le_log_iff hk (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hd, Real.log_rpow hd, Real.log_inv, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma absorb (ι : Type) (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (S : Finset ι)
    (eps : ℝ) (h : ∃ c : ℝ, 0 < c ∧ ∀ i, i ∉ S → ResidueBound (K i) eps c) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, ResidueBound (K i) eps c := by
  obtain ⟨c, hc, h⟩ := h
  let f : ι → ℝ := fun i => |Real.log (dedekindZeta_residue (K i))|
    - eps * Real.log (absDisc (K i))
  obtain ⟨M, hM⟩ := (S.image f).bddAbove
  refine ⟨Real.exp (-(max M (-Real.log c))), Real.exp_pos _, fun i => ?_⟩
  rw [rb_iff _ _ _ (Real.exp_pos _), Real.log_exp]
  by_cases hi : i ∈ S
  · have : f i ≤ M := hM (by simpa using ⟨i, hi, rfl⟩)
    have := le_max_left M (-Real.log c)
    simp only [f] at *
    linarith
  · have h1 := (rb_iff _ _ _ hc).mp (h i hi)
    have := le_max_right M (-Real.log c)
    linarith

end OMA_Helpers

open NumberField Filter Asymptotics OMA.S_mo_383557 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_383557.main := by
  refine ⟨fun ι K _ _ S eps h => absorb ι K S eps h, ?_⟩
  intro K _ _ hN
  have hL0 : ∀ n, 0 ≤ Real.log (absDisc (K n)) := fun n => Real.log_nonneg (one_le_disc _)
  have hdiff : (fun n => Real.log (dedekindZeta_residue (K n)) -
      (Real.log (classNumber (K n) * Units.regulator (K n)) -
        (1 / 2 : ℝ) * Real.log (absDisc (K n)))) =o[atTop]
      (fun n => Real.log (absDisc (K n))) := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 12 (Eventually.of_forall fun n => ?_)) hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
    exact key (K n)
  have h1iff : IsEquivalent atTop
      (fun n => Real.log (classNumber (K n) * Units.regulator (K n)))
      (fun n => (1 / 2 : ℝ) * Real.log (absDisc (K n))) ↔
      (fun n => Real.log (dedekindZeta_residue (K n))) =o[atTop]
        (fun n => Real.log (absDisc (K n))) := by
    unfold IsEquivalent
    rw [isLittleO_const_mul_right_iff (by norm_num)]
    constructor
    · intro h
      refine (hdiff.add h).congr_left fun n => ?_
      simp
    · intro h
      refine (h.sub hdiff).congr_left fun n => ?_
      simp
  rw [h1iff]
  have hT : Tendsto (fun n => Real.log (absDisc (K n))) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    have hB : 0 < (|B| + 1)⁻¹ := by positivity
    filter_upwards [isLittleO_iff.mp hN hB] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (hL0 n)] at hn
    have h1 : (1 : ℝ) ≤ Module.finrank ℚ (K n) := by
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ (K n))
    have h2 := h1.trans hn
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h2
    linarith [le_abs_self B]
  tfae_have 1 → 2 := by
    intro h eps he
    obtain ⟨n0, hn0⟩ := eventually_atTop.mp (isLittleO_iff.mp h he)
    refine absorb ℕ K (Finset.range n0) eps ⟨1, one_pos, fun n hn => ?_⟩
    have := hn0 n (by simpa using hn)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hL0 n)] at this
    rw [rb_iff _ _ _ one_pos]
    simpa using this
  tfae_have 2 → 3 := by
    intro h eps he
    obtain ⟨c, hc, h⟩ := h eps he
    exact ⟨0, fun _ => ℚ, fun _ => inferInstance, fun _ => inferInstance, c, hc, fun n _ => h n⟩
  tfae_have 3 → 1 := by
    intro h
    rw [isLittleO_iff]
    intro eps he
    obtain ⟨m, k0, i1, i2, c, hc, h⟩ := h (eps / 2) (by positivity)
    have e1 : ∀ᶠ n in atTop, ∀ j, Real.log (absDisc (k0 j)) < Real.log (absDisc (K n)) :=
      eventually_all.mpr fun j => hT.eventually_gt_atTop _
    filter_upwards [e1, hT.eventually_ge_atTop (-Real.log c / (eps / 2))] with n h1 h2
    have h3 := (rb_iff _ _ _ hc).mp (h n fun j => ⟨fun f => by
      have h4 := h1 j
      unfold absDisc at h4
      rw [discr_eq_discr_of_ringEquiv (K n) f] at h4
      exact lt_irrefl _ h4⟩)
    rw [div_le_iff₀ (by positivity)] at h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hL0 n)]
    linarith
  tfae_finish
