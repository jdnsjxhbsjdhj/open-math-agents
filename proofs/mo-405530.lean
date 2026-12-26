import OMAStatements.S_mo_405530
import Mathlib

namespace OMA.P_mo_405530

open OMA.S_mo_405530

lemma two_eq_zero_p : (2 : Polynomial (ZMod 2)) = 0 := by
  rw [← map_ofNat (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2)) 2,
    show (2 : ZMod 2) = 0 by decide, map_zero]

lemma add_sq_zmod2 (p q : Polynomial (ZMod 2)) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  calc (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
    _ = p ^ 2 + q ^ 2 := by rw [two_eq_zero_p, zero_mul, add_zero]

lemma coeff_one_add_X_pow (m r : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 2)) ^ m).coeff r = ((m.choose r : ℕ) : ZMod 2) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
    Polynomial.coeff_X_pow]
  by_cases hr : r ≤ m
  · rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < r), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjl : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hne : r ≠ j := by omega
    simp [hne]

end OMA.P_mo_405530

open OMA.P_mo_405530 OMA.S_mo_405530 in
theorem OMA.solution : type_of% @OMA.S_mo_405530.main := by
  intro n k HM HB Hrel _ _ _ _ _ _ iStar delta pair wM
  have h2k : (swRP (2 * k)).coeff (2 * k) = 1 := by
    unfold swRP; rw [coeff_one_add_X_pow]
    have hc : (2 * k + 1).choose (2 * k) = 2 * k + 1 := Nat.choose_succ_self_right (2 * k)
    rw [hc]; push_cast
    rw [show (2 : ZMod 2) = 0 by decide]; simp
  have hodd : ∀ j : ℕ, (swRP (2 * k + 1)).coeff (2 * j + 1) = 0 := fun j => by
    unfold swRP
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, add_sq_zmod2, one_pow]
    have hexp : ((1 + Polynomial.X ^ 2 : Polynomial (ZMod 2)) ^ (k + 1)) =
        ∑ i ∈ Finset.range (k + 2), (Polynomial.X ^ (2 * i) * ((k + 1).choose i : Polynomial (ZMod 2))) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, ← pow_mul]
    rw [hexp, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    have hne : 2 * j + 1 ≠ 2 * i := by omega
    simp [hne]
  refine ⟨mul_one _, ?_, ⟨h2k, by rw [h2k]; decide⟩, hodd, ?_, ?_, ?_, ?_⟩
  · intro hcomp
    have h0 : delta (iStar wM) = 0 := congrFun (congrArg DFunLike.coe hcomp) wM
    rw [h0, map_zero]
  · unfold swRP; simp only [coeff_one_add_X_pow]
    constructor <;> decide
  · unfold swRP; simp only [coeff_one_add_X_pow]
    refine ⟨by decide, by decide, by decide⟩
  · unfold swRP; simp only [coeff_one_add_X_pow]
    refine ⟨by decide, by decide, by decide, by decide⟩
  · have hpos_sum : ∀ (s : Multiset ℕ), (∀ x ∈ s, 0 < x) →
        (s.sum = 0 → s = 0) ∧
        (s.sum = 1 → s = {1}) ∧
        (s.sum = 2 → s = {2} ∨ s = {1, 1}) ∧
        (s.sum = 3 → s = {3} ∨ s = {2, 1} ∨ s = {1, 1, 1}) ∧
        (s.sum = 4 → s = {4} ∨ s = {3, 1} ∨ s = {2, 2} ∨ s = {2, 1, 1} ∨ s = {1, 1, 1, 1}) := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a t ih =>
        have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
        have iht := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
        simp only [Multiset.sum_cons]
        refine ⟨by omega, ?_, ?_, ?_, ?_⟩
        · intro h; have ht := iht.1 (by omega); simp [show a = 1 by omega, ht]
        · intro h
          by_cases ha2 : a = 2
          · left; have ht := iht.1 (by omega); simp [ha2, ht]
          · right; have ha1 : a = 1 := by omega
            have ht := iht.2.1 (by omega); simp [ha1, ht]
        · intro h
          by_cases ha3 : a = 3
          · left; have ht := iht.1 (by omega); simp [ha3, ht]
          · by_cases ha2 : a = 2
            · right; left; have ht := iht.2.1 (by omega); simp [ha2, ht]
            · have ha1 : a = 1 := by omega
              rcases iht.2.2.1 (by omega) with ht | ht
              · right; left; rw [ha1, ht]; exact Multiset.cons_swap 1 2 0
              · right; right; simp [ha1, ht]
        · intro h
          by_cases ha4 : a = 4
          · left; have ht := iht.1 (by omega); simp [ha4, ht]
          · by_cases ha3 : a = 3
            · right; left; have ht := iht.2.1 (by omega); simp [ha3, ht]
            · by_cases ha2 : a = 2
              · rcases iht.2.2.1 (by omega) with ht | ht
                · right; right; left; simp [ha2, ht]
                · right; right; right; left; simp [ha2, ht]
              · have ha1 : a = 1 := by omega
                rcases iht.2.2.2.1 (by omega) with ht | ht | ht
                · right; left; rw [ha1, ht]; exact Multiset.cons_swap 1 3 0
                · right; right; right; left; rw [ha1, ht]; exact Multiset.cons_swap 1 2 {1}
                · right; right; right; right; simp [ha1, ht]
    have hcard_eq : ∀ {m : ℕ} (S : Finset (Multiset ℕ)),
        (∀ s ∈ S, (∀ x ∈ s, 0 < x) ∧ s.sum = m) →
        (∀ P : Nat.Partition m, P.parts ∈ S) →
        Fintype.card (Nat.Partition m) = S.card := fun {m} S hS hmem => by
      classical
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun P _ => P.parts) (fun P _ => hmem P)
        (fun P₁ _ P₂ _ h => Nat.Partition.ext h)
        (fun s hs => ⟨⟨s, fun hx => (hS s hs).1 _ hx, (hS s hs).2⟩, Finset.mem_univ _, rfl⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcard_eq {{1}} (by decide) (fun P => by
        simp [(hpos_sum P.parts fun _ hx => P.parts_pos hx).2.1 P.parts_sum])]; decide
    · rw [hcard_eq {{2}, {1, 1}} (by decide) (fun P => by
        rcases (hpos_sum P.parts fun _ hx => P.parts_pos hx).2.2.1 P.parts_sum with h | h <;> simp [h])]; decide
    · rw [hcard_eq {{3}, {2, 1}, {1, 1, 1}} (by decide) (fun P => by
        rcases (hpos_sum P.parts fun _ hx => P.parts_pos hx).2.2.2.1 P.parts_sum with h | h | h <;> simp [h])]; decide
    · rw [hcard_eq {{4}, {3, 1}, {2, 2}, {2, 1, 1}, {1, 1, 1, 1}} (by decide) (fun P => by
        rcases (hpos_sum P.parts fun _ hx => P.parts_pos hx).2.2.2.2 P.parts_sum with h | h | h | h | h <;> simp [h])]; decide
