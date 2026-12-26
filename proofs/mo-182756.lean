import OMAStatements.S_mo_182756
import Mathlib

namespace OMA.P_mo_182756

open OMA.S_mo_182756

lemma deriv_foldF (t x : ℝ) : deriv (foldF t) x = 3 * x ^ 2 + t := by
  have h : HasDerivAt (foldF t) (3 * x ^ 2 + t) x := by
    unfold foldF
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    have h2 : HasDerivAt (fun y : ℝ => t * y) t x := by
      simpa using (hasDerivAt_id x).const_mul t
    exact h1.add h2
  exact h.deriv

lemma deriv2_foldF (t x : ℝ) : deriv (deriv (foldF t)) x = 6 * x := by
  have hfun : deriv (foldF t) = fun y : ℝ => 3 * y ^ 2 + t := funext (deriv_foldF t)
  rw [hfun]
  have h : HasDerivAt (fun y : ℝ => 3 * y ^ 2 + t) (6 * x) x := by
    have h1 : HasDerivAt (fun y : ℝ => 3 * y ^ 2) (3 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul 3
    have h2 : HasDerivAt (fun y : ℝ => 3 * y ^ 2 + t) (3 * (2 * x)) x := h1.add_const t
    rwa [show 3 * (2 * x) = 6 * x by ring] at h2
  exact h.deriv

end OMA.P_mo_182756

open OMA.P_mo_182756 OMA.S_mo_182756 in
theorem OMA.solution : type_of% @OMA.S_mo_182756.main := by
  intro n m lam mu t x c b q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hnz
    unfold morseIdx
    have hfilt : (Finset.univ.filter fun i : Fin n => -lam i < 0) =
        (Finset.univ.filter fun i : Fin n => ¬ (lam i < 0)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hnz i
      rcases lt_or_gt_of_ne this with hlt | hgt <;> constructor <;> intro h <;> linarith
    rw [hfilt, add_comm, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ i : Fin n, ((if lam i < 0 then 1 else 0) + (if ¬ lam i < 0 then 1 else 0))
        = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
      _ = n := by simp
  · unfold morseIdx
    have hcard : (Finset.univ.filter fun i : Fin (n + m) => Fin.append lam mu i < 0).card =
        (Finset.univ.filter fun i : Fin n => lam i < 0).card +
        (Finset.univ.filter fun j : Fin m => mu j < 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_right]
    exact hcard
  · intro lam' hnz y
    constructor
    · intro h; funext i
      have hi := h i
      have hne : 2 * lam' i ≠ 0 := mul_ne_zero two_ne_zero (hnz i)
      exact (mul_eq_zero.mp hi).resolve_left hne
    · intro hy i; subst hy; simp
  · intro ht
    rw [deriv_foldF]
    have hpos : 0 < 3 * x ^ 2 + t := by nlinarith [sq_nonneg x]
    exact ⟨hpos, ne_of_gt hpos⟩
  · rw [deriv_foldF]
    constructor <;> intro h
    · nlinarith [sq_nonneg x]
    · subst h; ring
  · rw [deriv2_foldF]; ring
  · intro ht
    have hpos : 0 < -t / 3 := by linarith
    have hsq : Real.sqrt (-t / 3) ^ 2 = -t / 3 := Real.sq_sqrt (le_of_lt hpos)
    have hrt_pos : 0 < Real.sqrt (-t / 3) := Real.sqrt_pos.mpr hpos
    refine ⟨?_, ?_, ?_⟩
    · rw [deriv_foldF]
      constructor
      · intro h
        have hx2 : x ^ 2 = Real.sqrt (-t / 3) ^ 2 := by rw [hsq]; linarith
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hx2
      · rintro (rfl | rfl) <;> (nlinarith [hsq])
    · rw [deriv2_foldF]; linarith
    · rw [deriv2_foldF]; linarith
  · intro hc hq
    have hweak : ∀ i, b i ≤ c i := fun i => by
      rw [hc i]; unfold morseExcess
      have h1 : 0 ≤ (if h : i.val < n then q ⟨i.val, h⟩ else 0) := by
        split_ifs with h; exact hq _; exact le_rfl
      have h2 : 0 ≤ (if h : 0 < i.val then q ⟨i.val - 1, by omega⟩ else 0) := by
        split_ifs with h; exact hq _; exact le_rfl
      linarith
    have htele : ∀ k : ℕ, (hk : k < n + 1) →
        ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k),
          (-1 : ℤ) ^ (k - i.val) * morseExcess q i =
        if hkn : k < n then q ⟨k, hkn⟩ else 0 := by
      intro k hk
      induction k with
      | zero =>
        have hfilt : (Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ 0) = {⟨0, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => Fin.ext (show j.val = 0 by omega), fun h => by rw [h]⟩
        rw [hfilt, Finset.sum_singleton]; simp [morseExcess]
      | succ k ih =>
        have hfilt : (Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            by_cases he : j.val = k + 1
            · exact Or.inl (Fin.ext he)
            · exact Or.inr (by omega)
          · rintro (rfl | h)
            · exact le_rfl
            · exact Nat.le_succ_of_le h
        have hnot : (⟨k + 1, hk⟩ : Fin (n + 1)) ∉
            Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k) := by simp
        rw [hfilt, Finset.sum_insert hnot]
        have hrest : ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k),
            (-1 : ℤ) ^ (k + 1 - i.val) * morseExcess q i =
            -(∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k),
              (-1 : ℤ) ^ (k - i.val) * morseExcess q i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hle : i.val ≤ k := (Finset.mem_filter.mp hi).2
          rw [show k + 1 - i.val = (k - i.val) + 1 by omega, pow_succ]; ring
        rw [hrest, ih (by omega)]
        simp only [Nat.sub_self, pow_zero, one_mul, morseExcess,
          Nat.succ_pos k, dite_true, Nat.add_sub_cancel]
        rw [dif_pos (by omega : k < n)]
        ring
    have hstrong : ∀ k : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k.val), (-1 : ℤ) ^ (k.val - i.val) * b i ≤
        ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k.val), (-1 : ℤ) ^ (k.val - i.val) * c i := by
      intro k
      have hdiff : ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k.val),
          (-1 : ℤ) ^ (k.val - i.val) * c i -
          ∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ k.val),
          (-1 : ℤ) ^ (k.val - i.val) * b i =
          if hkn : k.val < n then q ⟨k.val, hkn⟩ else 0 := by
        rw [← Finset.sum_sub_distrib]
        have heq : ∀ i, (-1 : ℤ) ^ (k.val - i.val) * c i - (-1 : ℤ) ^ (k.val - i.val) * b i =
            (-1 : ℤ) ^ (k.val - i.val) * morseExcess q i := fun i => by rw [hc i]; ring
        simp_rw [heq]; exact htele k.val k.2
      have hnn : 0 ≤ (if hkn : k.val < n then q ⟨k.val, hkn⟩ else 0) := by
        split_ifs with h; exact hq _; exact le_rfl
      linarith
    have heuler : ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * c i =
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * b i := by
      have hfull := htele n (Nat.lt_succ_self n)
      have hall : (Finset.univ.filter fun j : Fin (n + 1) => j.val ≤ n) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [hall, dif_neg (lt_irrefl n)] at hfull
      have hdiff : ∑ i : Fin (n + 1), (-1 : ℤ) ^ (n - i.val) * c i -
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ (n - i.val) * b i = 0 := by
        rw [← Finset.sum_sub_distrib]
        have heq : ∀ i, (-1 : ℤ) ^ (n - i.val) * c i - (-1 : ℤ) ^ (n - i.val) * b i =
            (-1 : ℤ) ^ (n - i.val) * morseExcess q i := fun i => by rw [hc i]; ring
        simp_rw [heq]; exact hfull
      have hsign : ∀ x : Fin (n + 1) → ℤ,
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * x i =
          (-1 : ℤ) ^ n * ∑ i : Fin (n + 1), (-1 : ℤ) ^ (n - i.val) * x i := fun x => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hle : i.val ≤ n := by omega
        have hpow : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - i.val) = (-1 : ℤ) ^ i.val := by
          rw [← pow_add, show n + (n - i.val) = 2 * (n - i.val) + i.val by omega,
            pow_add, pow_mul]; norm_num
        rw [← mul_assoc, hpow]
      rw [hsign c, hsign b, sub_eq_zero.mp hdiff]
    exact ⟨hweak, hstrong, heuler⟩
  · by_cases he : Even n
    · simp [he, he.neg_one_pow]
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      simp [he, ho.neg_one_pow]
