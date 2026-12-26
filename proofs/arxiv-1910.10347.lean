import OMAStatements.S_arxiv_1910_10347
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_arxiv_1910_10347

variable {K : Type*} [Field K]

lemma base_monic (u : K) (R : Multiset ℤ) : (baseDenom u R).Monic := by
  unfold baseDenom
  exact monic_multiset_prod_of_monic _ _ (fun r _ => monic_X_sub_C _)

lemma unif_monic (u : K) (R : Multiset ℤ) (m p : ℕ) : (uniformDenom u R m p).Monic :=
  monic_prod_of_monic _ _ fun t _ => base_monic u _

lemma base_deg (u : K) (R : Multiset ℤ) : (baseDenom u R).natDegree = R.card := by
  induction R using Multiset.induction_on with
  | empty => simp [baseDenom]
  | cons a R ih =>
    have h : baseDenom u (a ::ₘ R) = (X - C (u ^ a)) * baseDenom u R := by simp [baseDenom]
    rw [h, (monic_X_sub_C _).natDegree_mul (base_monic u R), ih, natDegree_X_sub_C,
      Multiset.card_cons, add_comm]

lemma unif_symm (u : K) (R : Multiset ℤ) (m p : ℕ) :
    uniformDenom u R m p = uniformDenom u R p m := by
  unfold uniformDenom
  have h : Int.natAbs ((m : ℤ) - p) = Int.natAbs ((p : ℤ) - m) := by omega
  rw [min_comm, h]

lemma base_scale (u : K) (hu : u ≠ 0) (R : Multiset ℤ) (c : ℤ) :
    C (u ^ (c * (R.card : ℤ))) * (baseDenom u R).comp (C (u ^ (-c)) * X) =
          baseDenom u (R.map (· + c)) := by
  induction R using Multiset.induction_on with
  | empty => simp [baseDenom]
  | cons a R ih =>
    have h : baseDenom u (a ::ₘ R) = (X - C (u ^ a)) * baseDenom u R := by simp [baseDenom]
    have h' : baseDenom u ((a ::ₘ R).map (· + c)) =
        (X - C (u ^ (a + c))) * baseDenom u (R.map (· + c)) := by simp [baseDenom]
    have e1 : u ^ (c * ((a ::ₘ R).card : ℤ)) = u ^ c * u ^ (c * (R.card : ℤ)) := by
      rw [← zpow_add₀ hu]; congr 1; push_cast [Multiset.card_cons]; ring
    have e2 : C (u ^ c) * C (u ^ (-c)) = (1 : K[X]) := by
      rw [← C_mul, ← zpow_add₀ hu]; simp
    rw [h, h', ← ih, e1, mul_comp, sub_comp, X_comp, C_comp, zpow_add₀ hu, C_mul, C_mul]
    linear_combination (X * C (u ^ (c * (R.card : ℤ))) *
      (baseDenom u R).comp (C (u ^ (-c)) * X)) * e2

lemma base_mult (u : K) (hinj : Function.Injective (fun e : ℤ => u ^ e)) (R : Multiset ℤ)
    (e : ℤ) : (baseDenom u R).rootMultiplicity (u ^ e) = R.count e := by
  classical
  have h : baseDenom u R = ((R.map (fun r => u ^ r)).map (fun a => X - C a)).prod := by
    simp [baseDenom, Multiset.map_map]
  rw [← count_roots, h, roots_multiset_prod_X_sub_C]
  exact Multiset.count_map_eq_count' _ _ hinj e

lemma prod_mult (u : K) (hinj : Function.Injective (fun e : ℤ => u ^ e)) (f : ℕ → Multiset ℤ)
    (e : ℤ) (s : Finset ℕ) : (∏ t ∈ s, baseDenom u (f t)).rootMultiplicity (u ^ e) =
      ∑ t ∈ s, (f t).count e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← C_1, -map_one, rootMultiplicity_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul, ih, base_mult u hinj]
    exact ((base_monic u _).mul (monic_prod_of_monic _ _ fun t _ => base_monic u _)).ne_zero

lemma roots_eq (n k l : ℕ) : typeABaseRoots n k l =
    (Finset.Icc 1 (typeAMu1 n k l)).val.map
      (fun s : ℕ => 2 * (s : ℤ) + (Int.natAbs ((k : ℤ) - l) : ℤ)) := by
  unfold typeABaseRoots
  simp only [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton, Multiset.map_map,
    Function.comp_def, Int.cast_id]

lemma cnt (M a b t : ℕ) (e : ℤ) :
    (((Finset.Icc 1 M).val.map (fun s : ℕ => 2 * (s : ℤ) + (a : ℤ))).map
      (fun r => r + (b : ℤ) + 2 * (t : ℤ))).count e =
    if (e - (a + b)) % 2 = 0 ∧ 2 + 2 * (t : ℤ) ≤ e - (a + b) ∧ e - (a + b) ≤ 2 * M + 2 * t
      then 1 else 0 := by
  classical
  rw [Multiset.map_map, Multiset.count_map]
  change ((Finset.Icc 1 M).filter _).card = _
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨((e - (a + b)) / 2 - t).toNat, ?_⟩
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Function.comp]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    simp only [Finset.mem_Icc, Function.comp] at *
    omega

lemma pole (u : K) (hinj : Function.Injective (fun e : ℤ => u ^ e)) (n k l m p : ℕ) (e : ℤ)
    (hμ : 1 ≤ typeAMu1 n k l) :
    (typeADenom u n k l m p).rootMultiplicity (u ^ e) = typeAPoleOrder n k l m p e := by
  classical
  unfold typeADenom uniformDenom typeAPoleOrder
  rw [prod_mult u hinj, roots_eq]
  simp only [cnt]
  generalize typeAMu1 n k l = M at *
  generalize min m p = N
  generalize Int.natAbs ((k : ℤ) - l) = a
  generalize Int.natAbs ((m : ℤ) - p) = b
  rw [← Finset.card_filter]
  by_cases h : (a : ℤ) + b + 2 ≤ e ∧ (e - (a + b)) % 2 = 0
  · rw [dif_pos h]
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = Int.toNat ((e - (a + b)) / 2) := ⟨_, rfl⟩
    have : (Finset.range N).filter (fun t : ℕ => (e - (a + b)) % 2 = 0 ∧
        2 + 2 * (t : ℤ) ≤ e - (a + b) ∧ e - (a + b) ≤ 2 * M + 2 * t) =
        Finset.Ico (j - M) (min N j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [this, Nat.card_Ico, ← hj]
    split_ifs <;> omega
  · rw [dif_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    omega

end OMA_Helpers

open Polynomial OMA.S_arxiv_1910_10347 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_10347.main := by
  intro K _ u hu hinj
  refine ⟨fun R m p => ⟨unif_symm u R m p, unif_monic u R m p, ?_⟩,
    fun R c => base_scale u hu R c, ?_, ?_, ?_, ?_, ?_⟩
  · unfold uniformDenom
    rw [natDegree_prod_of_monic _ _ fun t _ => base_monic u _]
    simp [base_deg]
  · intro R m p hm hp
    obtain ⟨m, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have h1 : min (m + 1) p = m + 1 := by omega
    have h2 : min (m + 1 - 1) p = m := by omega
    have h3 : min 1 p = 1 := by omega
    unfold uniformDenom
    rw [h1, h2, h3]
    constructor
    · rw [Finset.prod_range_succ', Finset.prod_range_one]
      simp only [Multiset.map_map]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        congr 1
        refine Multiset.map_congr rfl fun r _ => ?_
        simp only [Function.comp]
        omega
      · congr 1
        refine Multiset.map_congr rfl fun r _ => ?_
        simp only [Function.comp]
        omega
    · rw [Finset.prod_range_succ, Finset.prod_range_one]
      simp only [Multiset.map_map]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        congr 1
        refine Multiset.map_congr rfl fun r _ => ?_
        simp only [Function.comp]
        omega
      · congr 1
        refine Multiset.map_congr rfl fun r _ => ?_
        simp only [Function.comp]
        omega
  · intro R m p hp
    have h1 : min m p = p := by omega
    have h2 : min (m - 1) p = p := by omega
    unfold uniformDenom
    rw [h1, h2]
    simp only [Multiset.map_map]
    refine Finset.prod_congr rfl fun t _ => ?_
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp]
    omega
  · intro n k l m p e hn hk hk' hl hl' hm hp
    exact pole u hinj n k l m p e (by unfold typeAMu1; omega)
  · intro n k l m p hn hk hk' hl hl'
    constructor
    · have h1 : typeAMu1 n (n - k) (n - l) = typeAMu1 n k l := by unfold typeAMu1; omega
      have h2 : Int.natAbs (((n - k : ℕ) : ℤ) - (n - l : ℕ)) = Int.natAbs ((k : ℤ) - l) := by
        omega
      unfold typeADenom typeABaseRoots
      rw [h1, h2]
    · have h1 : typeAMu1 n l k = typeAMu1 n k l := by unfold typeAMu1; omega
      have h2 : Int.natAbs ((l : ℤ) - k) = Int.natAbs ((k : ℤ) - l) := by omega
      unfold typeADenom typeABaseRoots
      rw [h1, h2, unif_symm]
  · intro n k m hn hk hk' hm h0
    have hp := pole u hinj n k k m m 0 (by unfold typeAMu1; omega)
    have hz : typeAPoleOrder n k k m m 0 = 0 := by
      unfold typeAPoleOrder
      exact dif_neg (by omega)
    have hne : typeADenom u n k k m m ≠ 0 := (unif_monic u _ m m).ne_zero
    rw [hz, zpow_zero] at hp
    have := (rootMultiplicity_pos hne).2 h0
    omega
