import OMAStatements.S_mo_385819
import Mathlib

namespace OMA_Helpers
open PowerSeries OMA.S_mo_385819

def step (k : ℕ) (l : List ℤ) : List ℤ :=
  List.zipWith (fun a b => a - b) l (List.replicate (k + 1) 0 ++ l)

def run (k : ℕ) : ℕ → List ℤ → List ℤ
  | 0, l => l
  | j + 1, l => run k j (step k l)

def comp : ℕ → List ℤ
  | 0 => 1 :: List.replicate 53 0
  | M + 1 => run M 26 (comp M)

def Rep (f : PowerSeries ℤ) (l : List ℤ) : Prop :=
  l.length = 54 ∧ ∀ n < 54, coeff n f = l[n]?.getD 0

lemma coeff_step (f : PowerSeries ℤ) (k n : ℕ) :
    coeff n (f * (1 - X ^ (k + 1))) = coeff n f - if k + 1 ≤ n then coeff (n - (k + 1)) f else 0 := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']

lemma rep_step {f : PowerSeries ℤ} {l : List ℤ} (k : ℕ) (h : Rep f l) :
    Rep (f * (1 - X ^ (k + 1))) (step k l) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [step, h1], fun n hn => ?_⟩
  rw [coeff_step, h2 n hn]
  have hl : n < l.length := by omega
  by_cases hk : k + 1 ≤ n
  · have h3 : n - (k + 1) < l.length := by omega
    rw [if_pos hk, h2 _ (by omega)]
    simp [step, List.getElem?_zipWith, hl, h3]
    rw [List.getElem_append_right (by simpa using hk)]
    simp
  · have h3 : n < k + 1 := by omega
    rw [if_neg hk]
    simp [step, List.getElem?_zipWith, List.getElem?_append, List.getElem?_replicate, hl, h3]

lemma rep_run (k : ℕ) : ∀ (j : ℕ) {f : PowerSeries ℤ} {l : List ℤ}, Rep f l →
    Rep (f * (1 - X ^ (k + 1)) ^ j) (run k j l)
  | 0, f, l, h => by simpa [run] using h
  | j + 1, f, l, h => by
    have := rep_run k j (rep_step k h)
    rwa [mul_assoc, ← pow_succ'] at this

lemma eta_succ (M : ℕ) : eta26 (M + 1) = eta26 M * (1 - X ^ (M + 1)) ^ 26 := by
  rw [eta26, Finset.prod_range_succ, mul_pow, eta26]

lemma rep_comp : ∀ M : ℕ, Rep (eta26 M) (comp M)
  | 0 => by
    refine ⟨by simp [comp], fun n hn => ?_⟩
    rcases n with _ | n
    · simp [eta26, comp]
    · have h : n < 53 := by omega
      rw [comp, List.getElem?_cons_succ, List.getElem?_replicate, if_pos h]
      simp [eta26, coeff_one]
  | M + 1 => by
    rw [eta_succ]
    exact rep_run M 26 (rep_comp M)

lemma stable_pow (M n : ℕ) (h : n ≤ M) (f : PowerSeries ℤ) :
    ∀ j : ℕ, coeff n (f * (1 - X ^ (M + 1)) ^ j) = coeff n f
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, ← mul_assoc, coeff_step, if_neg (by omega), sub_zero, stable_pow M n h f j]

lemma stable (M n : ℕ) (h : n ≤ M) : coeff n (eta26 (M + 1)) = coeff n (eta26 M) := by
  rw [eta_succ, stable_pow M n h]

lemma check : (comp 54)[0]?.getD 0 = 1 ∧ (comp 54)[1]?.getD 0 = -26 ∧
    (comp 54)[2]?.getD 0 = 299 ∧ (comp 54)[3]?.getD 0 = -1950 ∧ (comp 54)[4]?.getD 0 = 7475 ∧
    ∀ n < 54, ((comp 54)[n]?.getD 0 = 0 ↔ n ∈ ({9, 20, 31, 42, 43, 53} : Finset ℕ)) := by
  decide +kernel

end OMA_Helpers

open OMA_Helpers OMA.S_mo_385819 in
theorem OMA.solution : type_of% @OMA.S_mo_385819.main := by
  refine ⟨fun M n h => stable M n h, fun M hM => ?_⟩
  have key : ∀ n < 54, PowerSeries.coeff n (eta26 M) = (comp 54)[n]?.getD 0 := by
    intro n hn
    rw [← (rep_comp 54).2 n hn]
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih => rw [stable M n (by omega), ih]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := check
  refine ⟨by rw [key 0 (by norm_num), h0], by rw [key 1 (by norm_num), h1],
    by rw [key 2 (by norm_num), h2], by rw [key 3 (by norm_num), h3],
    by rw [key 4 (by norm_num), h4], fun n hn => ?_⟩
  rw [key n hn]
  exact h5 n hn
