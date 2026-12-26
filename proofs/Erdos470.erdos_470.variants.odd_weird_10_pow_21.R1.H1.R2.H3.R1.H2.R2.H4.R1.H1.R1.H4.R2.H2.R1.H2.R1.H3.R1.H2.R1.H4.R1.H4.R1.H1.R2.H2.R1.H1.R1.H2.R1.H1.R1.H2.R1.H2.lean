import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Shared rank-seven certificate helpers. -/

namespace FangRankSevenShared642359D6EA855807

namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  decide ((a.prime, a.exponent, a.fixed) = (b.prime, b.exponent, b.fixed))

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  slotsEqual a.slots b.slots && decide (a.next = b.next) && decide (a.remaining = b.remaining)

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

def mayBeOddPrime (n : ℕ) : Bool := !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  simp [mayBeOddPrime, hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

def checkTwoTailBandBlock (B : ℕ) : ℕ → Box → List Box → ℕ → ℕ → Bool :=
  checkBoundedBlockWithPruning fangOddSplit true B (twoTailPruning B)

theorem checkTwoTailBandBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkTwoTailBandBlock B fuel b cuts count value = true) : b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq] <;> rfl

end OddWeirdSubproblems

end FangRankSevenShared642359D6EA855807

namespace FangRankSevenLeaf99CCFD3581FC6FE0

open FangRankSevenShared642359D6EA855807.OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block0 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,4,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 80 0x806017d6f00820400083101070b010866010b2b0113730103020200070f01182301080b017901000627010618010c27010e11017702010000030200800302060003020610000e010100030202000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block1 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨73,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block0 (.nil))
      14 88 0x60a01756d0200083b01746d0082730201000009000c34010b42010504010202050004000806016d6c0082040006180103020302008003020609000501010a0e0101050081000000070005040103020203000a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block2 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 85 0x30201d17c00820302020a00082c01050d01070001050081060007450101a07b00820500080e0101990201000500050e0106060103020600030200800302060b001a01010003020504000704010200030205000600
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block3 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 117 0x302030203020600122c0101a7740300080b0101816e008203060005300103020503000c0101084801050401020100053801776b02000616010202050300052601020205000302696700820a00061c0167660082030200800302060b00071601030204030007040102000302040500100101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block4 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨71,2,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 72 0x8180100000003000c20010d2b01050100071d01072301071f0101877303000c1e010a1401020205000302746f00820a000606010302020003020200010600810c00150101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block5 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block3 (.cons rankSevenRaisedFivePackedV2component_08Block2 (.cons rankSevenRaisedFivePackedV2component_08Block1 (.nil))))
      22 98 0x302030203020407000760010401000960010302019976008207000649010700010300810600093601018d7500820500080f0101060081040005200100800302060003020302060b00120101050401030202030005040102020503000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block6 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,4,true⟩,⟨67,2,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 20 0x162001100201030202001f010100030202000500
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block7 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨67,2,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block6 (.nil))
      20 95 0x30202000806010701840191018600820500071101b97f02000e1101018775008205000c52017671008203020507001601010f4001060201030200000005000b26010a0a0106040105000302020205000202050b000a010100030202000500
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block8 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 72 0x90701019b7e00820500082c010a6401086c01187001111e010f4c010c22010d2c010516010a0a0103020600040006080100800302060003020609000e0101050401030202000400
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block9 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨61,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 88 0x610010106008101b10201000900090601094e011401010e270112019f28182f230e1c71040a0c0009300101ad02010005000516010a0a010302060004000608010080030206000302060000000302070f00190101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block10 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block9 (.nil))
      19 120 0xa080101bc0183008206000a4f010080020005018001b70201000400050e010c660100800302060500052101070000000005002063010629010000551001994a0226212701a50c0183250b020e140009290101b502010005000d060103020302060001060081018902010e00190101050401030202000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block11 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨61,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block10 (.cons rankSevenRaisedFivePackedV2component_08Block8 (.nil)))
      17 107 0x30201ac01800600094d01aa0180008201a50201000a00090e01133e01103801064a0105340101907c00820500062101018f7c008203020302060003020080030206120008010107040102010007040105000302030202000302040b000504010202050300100101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block12 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,4,true⟩,⟨61,1,false⟩,⟨83,2,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 87 0x30203d8019600820302020b000b36010a5d0102ad0200061c01029f0195008206000b300100000001ff05000e1c010c160101af02010005000b080100800302060003020302060b002801010003020500030202000900
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block13 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨61,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block11 (.nil))
      25 89 0x3020283018d00820800067e01000100081c01f10100061c0101e8018c008206000e380101d302000e1c010c160101990201000500090801030200800302060700220101050401030202030005040102020500000000000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block14 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 109 0x52a01084401054e01030100094c0101830201000500050401030100050b01008002000d5b012d4d1e065a0a163a0301ac02040c0e000601010704010701000515010700020207000000000900080d0103020200060f0169020103001312010504010202060300140101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block15 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 115 0x3a0180170a01db0906043a3703010c0f00060191010d018d01057d019901000828011a3201052e01eb0201000400052001140a010604010600030200800302060001b702460228180c0d0c112902170005130101af024701ce0c040420240206010a05020000000003020718002d0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block16 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block15 (.nil))
      24 91 0xa220105590105008103000b7f01bb0201000400141e01f502010004000f06010657010302060001bd02010800064101070100050901050d010106008101ad02010800270101051001030200800302060003020600000000001000
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block17 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block16 (.nil))
      26 99 0x30202000a2c0103cb021702ad02104f155f0501180a0503c902031400161c01000001fb02010007001306010302030206001c028f2f4f54444c120c2b016a24010e00000003020700000001bf2100050601b70201000001af02010900310101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block18 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,4,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],89,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 135 0x73301072701060180010587020f1d029a0240213106040404012b1008040401120502001a00051e010302008004000718010003d3030008200111260105490101fd02010005000514010c060103020600030200800302060073570a01a16d7132018518030a00001b00060901c102010300050f0101b102010000010600810a00350101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block19 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block14 (.cons rankSevenRaisedFivePackedV2component_08Block17 (.cons rankSevenRaisedFivePackedV2component_08Block18 (.nil))))
      14 140 0x30202d701a900820302058d0201000f000543010302048301a9008200000a00116701095f0106110109d3020005080109d204020005000704010600030203020600052601f70201030006180104d90226028c0f4f183d1a22080504d70203000003021600060a01049d02010400090101091601020200800302020206000202060000000000030202001600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block20 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨61,1,false⟩,⟨71,2,true⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 92 0x3020200082101018d0201000500050401030100095a017f0201000005000a4701372f0701c001b52c0901d403380a000000001200061701091301050801061b0103020703000a150102020080020206000202060b00160101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block21 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨61,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block19 (.cons rankSevenRaisedFivePackedV2component_08Block13 (.cons rankSevenRaisedFivePackedV2component_08Block12 (.cons rankSevenRaisedFivePackedV2component_08Block20 (.nil)))))
      18 131 0x20203027c680082030218a701b1008210000635010302020300090c0102020703000a17010747010a0101074b01020100064701051a0172600082030203020302040b0007350104010007040105000202625d0082020207000106008100006502010016000504010202060000000007000508010302020003020507000e0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block22 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨59,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 105 0x30201bd0400081801087001020100065d01b1018500820500073d01ab01830082030200800900060601030206000302008003020600010600811000120101050401060c01019c018004000513010704010500030201917f00820302020002020510000c0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block23 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨59,2,true⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block22 (.nil))
      23 122 0x30204f3019c008208000628010080020206050007018201050100067e0105180102ab019200820600076e0105040102020500030201df018b00820c0006560101d5018900820600080b01071d010606010302060300090f01010600810400052201008003020605001a010105040103020203000c0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block24 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨59,2,true⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 122 0x64e01030207d1040500054c0106a401b3008206000c300104eb02090e034a6c2701801006030a0504e9020314000f22010c510100000002a302010700063d010c06010c310101d70200050601cb0201000001c3024901eb075304391323050501030c05020019000908010302008003020607003a0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block25 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨59,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block24 (.nil))
      17 112 0x302018a72008203020af401b500820302020013000524010901810103020200072a0109370101930201000500070401060100073c010183020100000600082601730201000003020700061b010201000c1b0102020080020206000202060b000521010701001d010100030202000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block26 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨59,2,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block25 (.cons rankSevenRaisedFivePackedV2component_08Block23 (.nil)))
      21 106 0x302030204000a790101d102010400054c0102060200082201090d017b0100080d010202060073020100000202008003020610001101010f2a0107040105000302099c01a40082030202000302030203020015000b1601030202030005040102020503000a0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block27 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨59,2,true⟩,⟨61,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 91 0x30005040103020700000500081201a501000612010b38019d0201000003020700073e01053401104801061801052201092e0101970201000500091601061201060401060002020080030206000302060d00160101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block28 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,4,true⟩,⟨59,2,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 155 0x501c10182030210bb01ef00820302020003020a8d01ee00820000030209ff04011d001455010d4701ef02018a202a15034d174901bf27391008010e1300051f01b701000537018f022812650e1a1e2a01ac0210044c181007021005020017001008010a0e01c10100080e01051401a10100061401008003020600030203020600028102010000030201f001e700821a003d010100030202000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block29 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨59,2,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block28 (.cons rankSevenRaisedFivePackedV2component_08Block27 (.nil)))
      19 117 0x74a01082601d102432f0191221310022824441e0402010e0503cf02031700094401052a01039502000510018902010300061e0102ef0201040005520102060200072e010642010a290101ed0201000500050401030100050e01000001c70201000700050401020206030016010100030202000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block30 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block5 (.cons rankSevenRaisedFivePackedV2component_08Block4 (.cons rankSevenRaisedFivePackedV2component_08Block7 (.cons rankSevenRaisedFivePackedV2component_08Block21 (.nil)))))
      19 137 0x20201e26c05000a5801030204000400064c01040100050401020205000000000700054201755e0200063001020202000901010704010400020202020600083d01755f0082030205ff018f00820c0006060103020200030202020600020b000913016702010004000504010302060300060101050601020000030005040103020403000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block31 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 68 0x3026e6b040005080190019900820500076201810197008205000a1c010c160101b902010005000b0801008002000a0601030203020605001e0101050401030202000400
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block32 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 105 0x3027b6e00820302038c01a100820e0007019901ef019e00820500072701095e0102cd027b5a1c0f18041473651602010c0502cb0203001600182401cf0201000400050801080e0106060103020600030200800302060001a502011000270101050401030202000400
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block33 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨53,2,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block32 (.cons rankSevenRaisedFivePackedV2component_08Block31 (.nil)))
      19 108 0x30205d401ab0600062d016f02010000020200800202060c000801010f180102ac019904000618010f2c01e201930300061801072801082401cb01910300051401050401020100061001a0018d030008100105000302018a018600820a0008040103020203001e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block34 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 107 0x8430101af0201000006000d7c010725015d340b141c491e212c0d0a0b000d0101061701051f01070100061101030202000632010c3a01061a0102020600040006200103020700000001890201000002020080100006040106000302020206000202060b00160101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block35 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨73,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 96 0x806010b3801080c01ef02010300091001d1010006100108620102b702010005001008010b37010000028704000c25010501db580101d90a0701ec512202010c1000071a0101f1020100000302008003020600030203020613002e0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block36 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨53,2,true⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block33 (.nil))
      18 96 0x30209b201c30600063e010c0201030202000a010110480102010005040102010005400108ed01b8008203020209000b0b0100020200800202060800051b01070100060a010106008104000d0101050801030202000302050700080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block37 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 96 0x53a01820302030006018501000002df024e566a06241e020206018a20050c05020016000e38010613010b3001070f01020206000106008100000a00090e01030202020600020200800302060d00220101000302020400050401030205000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block38 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨53,2,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block37 (.cons rankSevenRaisedFivePackedV2component_08Block36 (.cons rankSevenRaisedFivePackedV2component_08Block34 (.cons rankSevenRaisedFivePackedV2component_08Block35 (.nil)))))
      17 117 0x30201927f008203021cda01dd00820f000657010a9801da00820600085a01030206030009230105a3025e1c073513180e7a0404481810060201100505a1020300000302008003020622000c01010d2101030202020600020700050b0105040103020600000500070a010302020300060101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block39 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 64 0x2020080040008280101d5024c0b1b353a51170118010a050210000a25010612010504010b1b01061701090c0103020600020200800302060b001a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block40 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨61,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block39 (.nil))
      25 106 0x30202000c380103b90218150a54293130420606392d0624180a020112050200190006040107120102c502010005000504010a1a01028302010400051201f302010004000918010000000001e1020108000a15010201000b0f01070601030203020605002e0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block41 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 147 0x501af0182030218dc02b900820302020003020a9102b70082000003026c8704011d000601bf011891040100000e8508000508010e84040200050010080109150106dd020005080106dc040204000a1f01059902081402038f080102018d08010a050595020315000c1a010b1401c702010000030200800900070601020600030203a102ab00820b0035010100030202000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block42 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨53,2,true⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 102 0x5270182030209ea02d500820302020c000644010d4f0107550105180100000200053101af01000812010201000512010000028102010007000c2101081301051901090801020200800302060003020202060d00300101000302020400050401020205000400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block43 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨53,2,true⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block42 (.cons rankSevenRaisedFivePackedV2component_08Block38 (.cons rankSevenRaisedFivePackedV2component_08Block41 (.cons rankSevenRaisedFivePackedV2component_08Block40 (.nil)))))
      28 93 0x26b9020000020226b80402000c00070401060100053201020200800400060c0102020a83040106000a52010729018203020ab101fc0082030202000d00140201030202001b01010b1601030202030005040102020503000a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block44 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩],55,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block30 (.cons rankSevenRaisedFivePackedV2component_08Block29 (.cons rankSevenRaisedFivePackedV2component_08Block26 (.nil))))
      28 85 0x20205927905000c0f01019b6800820500066a0103020203001e3e018203020aaa01ca0082030202000d00120201030202001b01010712010302020300050401020205030006010105040102020400000000000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block45 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 144 0x302039701b10600051c010601b601071801020100051001028a01ac04000614010a6e0101d301a100820600075201c8019e0082030200800900080e010606010302060003020080030206000106008101a7020114001301010808010c1401b3019b0300111401a601970082030205000900081001030201970196008203020400030202000202051300160101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block46 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,4,true⟩,⟨47,2,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 107 0x302018b790082030206bc01bd008203020200030205bf01ba00821b000a220112650102d102001041010c0601062d0107010008390101e10215751b4337572e1a021602010c0502000001d502010019001108010302008003020607003401010003020400030202000900
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block47 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨47,2,true⟩,⟨97,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 109 0xd400106080102010006390103a5027b7f510b0452019a0202010a0503a3020314001444010836010a52010295020100000283022c1e311206120957365901010c0502000001f50201001f00100801090e0101d502010000030200800302060003020302061300360101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block48 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block47 (.nil))
      13 124 0x302019d7d008203021ede01c900820f0006019b0107f501c5008206000815010dfb02000508010dfa0402000003070006520115620102027b6f008206000611017b02010000030207000627010a2f01080f010b190102020080040006040106000302020206000202060b000e010105080103020200030204000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block49 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block48 (.cons rankSevenRaisedFivePackedV2component_08Block45 (.cons rankSevenRaisedFivePackedV2component_08Block46 (.nil))))
      14 94 0x302079501bd0600065b017502010300062c01123001020100074401020100053c0108100102020080030206000302060b0006010107080102010007180103fe01b3008206000604010201000508010302040003020507000e0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block50 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 81 0x30208cd01ee00820302020b000614010528010700000001ad0600081401020100092201019d0201000500090e01030202020600020200800302060d00180101090c010302020003020500030204000c00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block51 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block50 (.cons rankSevenRaisedFivePackedV2component_08Block49 (.nil)))
      19 104 0x30208dc01d9008203020200000001c423047671300619167336240c0501011020000930010197020008140102020600020207000000018b02010000020200800302060003020202061d00100101050c010302020300050801030204000202050700080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block52 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨47,2,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 58 0x202008004000819010001000a2e010612010604010601000d180102020700000001950201000002020080030206000302061700160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block53 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨47,2,true⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block52 (.nil))
      19 79 0x302070002020700000001d11a3f505b0b200e02010a1600134b0101e702000627010201000a2d010518010506010202060300070c0101990201000003070005060102020302060500220101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block54 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨47,2,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 137 0x30209ad02aa00820800072c010501d1011cdb040100000ef70800050d010ef6040200000aab08000508010aaa04020005000d08010c510105df0218081b0a784f217709010a0505dd020313000a0e0104cb02010005000526010b1801d30100050601a10201000400090601060801008003020600030202f202a200820e003d010100030204000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block55 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block53 (.cons rankSevenRaisedFivePackedV2component_08Block54 (.nil)))
      20 94 0x539018203021aa202b00700051001056001020203f40188008203020a00073a01051601039702010005000504010302060300073001062a010001000d1a0102b1020100050005040102020603000c010105080103020200030204000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block56 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 126 0x53001820302030400052501020213b104010007000652010d660106420102020200064501028b0200084601020100052401053201e7020903184f063b18080402670348010e050213000a22010302020300111c0101a302010005000908010202008003020607002e0101070c0102010005080103020400030205000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block57 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 49 0x52e0182030208e302ee0082030202000d001a020103020200330101050c01030202030005080103020400020205000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block58 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨47,2,true⟩,⟨59,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 104 0x5b7022d03470a27234204190b01901808050e0505b302030019000c30010822010730010302020006290102b30200143c0103020203000a3601080c01df02010300082b0101d30201000001c90201000b000d080103020600020200800202060b00340101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block59 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block57 (.cons rankSevenRaisedFivePackedV2component_08Block56 (.cons rankSevenRaisedFivePackedV2component_08Block55 (.cons rankSevenRaisedFivePackedV2component_08Block51 (.nil)))))
      30 89 0x3020302139a03fe008203020c0007450182030203000a5c010aba01a7008202020800074a01074201099a02810082030202000a00100201030202001f0101050c010302020300050801030204000202050700100101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block60 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨47,2,false⟩,⟨53,2,true⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 132 0x4000701a0018200000204000b2a0105ff020c2e0814100e0118018603704404010e0505f9020318000930010c54010b2a0103890200050601e50100050601cb01000b1e01081601050e010522019301000c0e0101fb020100000202008003020600030202020600020201e101da00821c003d01010003020400030202000900
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block61 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩],47,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block44 (.cons rankSevenRaisedFivePackedV2component_08Block43 (.cons rankSevenRaisedFivePackedV2component_08Block59 (.cons rankSevenRaisedFivePackedV2component_08Block58 (.cons rankSevenRaisedFivePackedV2component_08Block60 (.nil))))))
      27 112 0x302050300062f010533010785048d008209a1080005080109a004020000020200800202060d000f75010622010501000569010202050300093801020202020c95018a08000c0f0101df7400820500080a01060601020203020200030208002901010504010302040300060101000100
      (by decide) ⟨23, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block62 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨43,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 145 0x30201ba01a60600050801c201aa0082030201b001a200820d000a7d0102020500030201ae01a500820c00062b0103020200063d0101a90201865752257c5201010805020f0014630101b70201f74502018c3228050201010a0502000001af020118000e39010106008101a7020108000d2501070801081901000003020705000d010105040103020203000a0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block63 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 63 0x806010c35010512010a01010e3d010c12010606010c270101dd0201000001d102010a00060901070100050101090801030200800302060700220101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block64 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 112 0x30201be019c0600050801b601b800820302020800051401125d010c4f010106008101ed02010000000013018902c765481f1146020924040c1b00093b0101df0201000001d5024f6f12018a2b401037100108010c0502001a0011080103020080030206070028010100030202000500
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block65 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block64 (.cons rankSevenRaisedFivePackedV2component_08Block63 (.nil)))
      25 72 0x30202000b06010f2e01050e01f90201000001eb020109000508010600810000000001df0201000c000d06010302030206000105008101c502010e002b0101050401030202000400
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block66 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block65 (.cons rankSevenRaisedFivePackedV2component_08Block62 (.nil)))
      15 112 0x302028a01b50600084201029b01b80082030200800302060d000550010600030201d701b000820a00084f010302050300092a01070c01ee01af0082050006160101fb01b30082030201de01ab0082000f00070801050100050a01030203020400030202000202050d00100101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block67 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨107,1,false⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 122 0x3020cb201d600820800067b0106f901dc00820302080010120100800200080e0106060103020600030200800302060002cf0201000002b5021726377a1f019570120c030a050223000528019e01cf008205001b0101081a01070c01010600810400050a01020600000000000302020a00050401030205000400
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block68 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨103,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 126 0x8019e016f4c1801893054250f38090a060c0e00087301060081000002ef07000b0c01d10201030008540102b902401430155a4a5301080502000f001008010b3b010700000002870600082701062d015101c3260217010468680412070c0e00091c0101f102010000030200800302060003020302061300280101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block69 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨103,2,false⟩],107,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 94 0xc210105d102511740461148512304790a0505cf0203001400120601052701060002fd02751c18180186186b011a5217020c0502000002db0201000002c11f000814010302028d040006080101f702010000030203020a003d0101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block70 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨103,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 141 0xf54018c3601b359370e01ae0201020c12000821010251018e018637524701831173490a000000001300053c0108750103c90200060a01000003990400060e0101050081000002f50800091c010e390105008102b105000a23013a01ce28315f246d471531264701010e1000071d010295020100050007060103020302060001f702010a00300101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block71 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨103,1,false⟩],107,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block69 (.cons rankSevenRaisedFivePackedV2component_08Block68 (.cons rankSevenRaisedFivePackedV2component_08Block70 (.nil))))
      16 115 0x3020200065f01330295631d019001270464190718020202031013000d3101089b0200050801089a04020005000906010c28011b70010e4a011028010005a5020f019e153e0504042e021c04010c0505a102030018000f0c0100800302060006000606010302060003020607001a0101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block72 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨103,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 119 0x302008004000c0601087f01cc672549018e060202030a0b000b7b01039f02010400091f01f7027801872f40020e310f08380612040301011005021600050c0100000002d902010008001008010a0e019d01000c0e01028502010000030200800302060003020302060000000302071900370101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block73 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 76 0x95301051a010e3501018d020100000600114701050901070100060d01082a010001000b3201030202000614010a1c0102020080040006040106000302020206000202060b000a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block74 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block67 (.cons rankSevenRaisedFivePackedV2component_08Block66 (.nil)))
      22 119 0x3020200071801050401020100056f01048101cb0082060006670104c201d0008203bd0202e20198352c2f0a1c21080503bb0203001a00050801080e01060601030206000302008003020600029f020100000302028a01c500821a000b01010b1a010302050300070401020003020505000a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block75 : (⟨[⟨3,2,true⟩,⟨5,4,false⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨101,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 111 0x30208e801e4008203020200030206f801ea0082140008150106c7020005080106c604020400093e010b360103020603000a28019b0248112e522a464a482e0101010c0502000002f50201000002d7020100000302008003020600030202b101dc00822f0027010100030202000500
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block76 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 124 0x3020203000533012501ad2801cd2c15018a0759120f040c10000a2601a301000668010752010548010c5e01072701a90241225c651e031a0191080301010c0502000014000925010600810300062e0101a1020100000007000518010714010202060002020600018f0201000d000504010302060300100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block77 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨97,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 173 0x302070300061701d7023201c101151a1716510805020e0008760103a5025d111d2e3040103e12010a0503a3020300001916387a019024310b0c0605020c2300073701000002ff02010007000d08010c490125082e1370033c2401840c600c0c010e00000003020700363238491051783c3a0101010c240009420102b702010005000e0e01091e010302030206000106008101fb0201000001eb02010000030200800302061d00300101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block78 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨97,2,false⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 112 0x3020a810401000900120601083801ef0100053c01b902532101e9601848180102090a0101010e0503b702030000038f02437433490a51437701010a0502290006100106000200050e01c1020100000500060201030202810201000001f102010000030203021200450101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block79 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨97,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 102 0xc410104f102010000516a60019804093f1c01400a1200076b01049d0200052e01e10201af3c1b640f67541a0a010a0503df0203001400141e01f5020100040012060107120102a102010000028d0201000b00050601060003020302030208003f0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block80 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨97,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 116 0x200071001067b01e30100063901056f01b3026e5b7d671026030a19050a0503b102030013000d08010c1c0102d7020104000f3c010f2e011602aa23045d390936482d03010c0e00050f0107000000028f0201000000000c00050e0106060103020600030200800302060b00340101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block81 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block78 (.cons rankSevenRaisedFivePackedV2component_08Block77 (.cons rankSevenRaisedFivePackedV2component_08Block79 (.nil))))
      15 75 0x30215ef040005080115ee0402000500094601135001052a01008000000000030208e90401000d00050c010c16010a0a010302060004000608010080030206000302060900180101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block82 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block76 (.nil))
      13 92 0x19d020100050006420109220101970201000001910201000b00084601053c01115001050e01008002000a28010202070002020700000001950201000f00091601061201060401060002020080030206000302060d00140101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block83 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block74 (.cons rankSevenRaisedFivePackedV2component_08Block73 (.cons rankSevenRaisedFivePackedV2component_08Block71 (.cons rankSevenRaisedFivePackedV2component_08Block72 (.cons rankSevenRaisedFivePackedV2component_08Block75 (.nil))))))
      17 124 0x20201990201000003020a00072301051d01137601020100094601020206000106008108000d5d01050401020205000302029001ae00820302030228b201dd0082001700094101030202000819010302000006d5060005080106d404020000030200800302060d00120101060a010504010302020300060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block84 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨89,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 106 0x1d90200061001070100081201c30100061201020100092a0101c10200061801074c010542010552018f0201000003020302060a00150101061201081c0101af020100050005160106040106000302040006040106000202008003020600018502010e001b0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block85 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block84 (.nil))
      25 126 0x20201c101810600070185018203020ea0028e0082090006019d0107cf029600820600124b010c3d010799020000030207980402000005eb023d590188126204192f1604100402010e0505e70203000004fd0201002c00130801008003020600030203ca028300820e002501010504010302020300050401020205000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block86 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨83,2,true⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 113 0x87c0101050081000001e5021e0d2202297f0c4b120330250c0502000003021c0007540109130101060081000000030209000637011a5b01080f01081901000100062a010604010600030204000604010601000914010202070000000195020100000202008003020613001a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block87 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block86 (.nil))
      24 198 0x50186018203020ea602b0008209000601f701088102bb00820600072c01050186011dbb040100000f910800050d010f90040200000ab708000508010ab6040200050010080109200105e1020e02b323040511620f120e35150c0505dd020300000302008003020600030204cc02a2008228001201011a5701020202a4018800820302000002b102010011000704010600020201050081000000000289020b1a2024783008700713220b01010e05020000030207250011010105080103020200030205000800
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block88 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 121 0x20202000d019b01064601054201000002a50400085b01091a01070e01095d010d3d010f13120957612f0108000000030207000506202c302401a2121c234e0321040e20000b3c0101bf0201000500052001050a01051001060401060003020202060008000608010080020206000202060900200101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block89 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 156 0x302000002ff020100000a000734010508010202070003020707000b01930102d90200056a01bb0201000005000d500105560102910239261f34025c6140076004010c050212000a200101d5022b183e0c0e02261347010a0502000001cd020100001800080a0102020200060401060003020400050a01ad020100000202060001a9022d2901143a1004042e240e1503010e05021d00230101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block90 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block88 (.nil))
      20 142 0x2d30201a9063871117d010c22030a0502001200050401067b01070100065d01050081030006510102b5026c033806045b31050805020000029d022b193f6512384c1e12130a050220000618010a3901053b01f90100071f01051b01000003020700020207090008280101bf02010000030206000202030d00090601030202020600019f02010a00250101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block91 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block90 (.cons rankSevenRaisedFivePackedV2component_08Block89 (.nil)))
      24 120 0x30202030005580102020200083f0102f102018a6914481326041714040a030c050200000316000a3701072501321b663a0912018306237f42180c070e0000001300072901dd02010000030600050601020203030009060103020202060000000302070b00060e010106008101a7020108002d0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block92 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block91 (.nil))
      18 197 0x65101020211cd0401060008670108850200057a0108840402000500050401030100053a0100800200064801069702100f6d0201901d0705161b36241806060110050693020300000302020200800000000004ad0201002b000504010202060300060a01d7020103000604010302020008270103b102060c0c0520181b44080908010c050212000636010301000832010c3001f9020100000a155c17140c0517520901010c000000031600060c0105040102020703000b0f0102e1020104000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block93 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],273,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 175 0x1f0471918032e101f06060619111c082a03041200000003020700000004b3020121000b3c016c4b0c50471746140e68030c0c00074d01049d02000d4f01d7024b1e11135019261140110a05020f000a350115081040183a1e19213f0a0000000b3e03451b010183062717102409040e1e0009520103c902000d2101a70209253605019031150a08090a05020000039f02010017000b0e010c0801030200800302060002f902010c00370101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block94 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],191,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block93 (.nil))
      28 115 0x30200800400081f0124f1020005080124f004020005000e018101050e01000003020bff040700054f01000008d1040005080108d004020400073e01193801070001ad2e350b4541060c01840d0a0f000b340106a7020100000302080016080100800302060003020302060b00340101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block95 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨73,2,false⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      41 101 0xa6601030207b504050005100108520104f502010400051701d90207796a3a4646282418190a0504d702030000030204831800070801f30100071d01cb02273e094a660f091818480190010c0502000003c1020100001a00060201030202004f0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block96 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨73,1,false⟩],187,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 91 0x3023fb10400050d013fb00402000014dd080005080114dc0402000500130601051a0100010006320103020aff04010600062001061c0106a10237180190011c490e1c48310a05069d020300000302030203021c00370101000100
      (by decide) ⟨93, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block97 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 127 0x30203020000060006200108300116d704010005000526010d8702000926011720010000030208b10401000003020c001308010b4401052001a90201934b2927281202141a0f27010c0505a513000c1e01058702122c1c01910c303e2258090a050583020300000302008003020600030204a4038900822600410101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block98 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block87 (.cons rankSevenRaisedFivePackedV2component_08Block85 (.cons rankSevenRaisedFivePackedV2component_08Block83 (.cons rankSevenRaisedFivePackedV2component_08Block82 (.cons rankSevenRaisedFivePackedV2component_08Block81 (.cons rankSevenRaisedFivePackedV2component_08Block80 (.nil)))))))
      28 114 0x20202fe018e0082020202020500020205000302028101b30082030203020de501ed00822400076601051e01000003020dc104010009000508010e0e010708018003020600030600053f0104a50202843501142b40570104050a0504a3020314001b01010904010302020300100101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block99 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨71,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 79 0xa1a01053401af02010004000a34010928010000066401b60204190e3a3a252f020c10000b010109060103010009060103020202060001bb020100000106008100000001ab020117002b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block100 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨71,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block99 (.nil))
      23 135 0x302000004c3025a2801821a0713301101970d0a0504c10203001a00054a0100800000000003bb0800085601053801052a010700020207050009680102df0273240f0a1435151404010a050210000a28010b2c010d1a01060001d70201000700060801070e01030206000302020206000202008002020600000000010600811900290101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block101 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block98 (.cons rankSevenRaisedFivePackedV2component_08Block92 (.cons rankSevenRaisedFivePackedV2component_08Block96 (.cons rankSevenRaisedFivePackedV2component_08Block94 (.cons rankSevenRaisedFivePackedV2component_08Block95 (.cons rankSevenRaisedFivePackedV2component_08Block97 (.cons rankSevenRaisedFivePackedV2component_08Block100 (.nil))))))))
      19 163 0x701cc018203020de103bc0700055301056201020013dd020000020213dc040200000f00065101060006b5020100000800070188010e6c010704010500030201da01cf008203022acc038a0082030202000302021900064601a491040100050007060103020302060500052f0110df040100000aed02000003020aec040211001501010b1801020200800202020206000202060d00070a010302020300060101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block102 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 85 0x85101064d010504010e53010c1c01061f01850201000001f50201090005010105040103020703000601010d2a010c1e01051201020206000202060001cb0201000002020080030206000302061900260101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block103 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 149 0x38f02018b191f7301a5051e0402010a1000075901050a0102df02000e550102a3020100000202060900051001010500810000029908000631010700000002870600050601f70201000001f1020f065626234c32112001ae0b1400063401051c01e50100061001060003020202060001d70201000003020302060001c90268501809172d0417280404010c050226002d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block104 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block103 (.nil))
      17 120 0x22ff020005080122fe04020000060005360105280103020200065c010fa70200050d010fa60402000009fd020000020209fc040211000c29010202060002020600068b0201a5461d1c34010f018712130a0506850203001e00070401060003030007080102020703000b0f0103ad02010400130101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block105 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨61,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 189 0x2bb02000873010105008102af0201000049390c26150b1d45180606019018060502101c0007560129010622221c0c023d531e0801a6020a01101200097c0102990200052b0189021a18052908103404102c04010c0502000002811500072c0108620101e902010000020206090005520107000202070500093a01d702010300083d012e0f33271d424e6d1d1614031b070e0000001e2b02160f01c901830b320701010c21000d190101d3020104000508010302060300260101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block106 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨61,2,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 103 0xf3f01083901091f0102c9020100000105008102af020100000011000746010c440107200103020202060001f3024d1933442a1a70100e0203020c05021800081e013f3e0189733272047404010a000000031000080f0103020302060002020800310101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block107 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block105 (.nil))
      18 124 0x20300072701064d0102021fd5040100000f850a00051f010f840402040014690107d5020000020207d4040a000a3c010508010302070002020707000d480103e50200052401bd02541c4c1d2f1e061326105d0805020e050213000b0e0183020100040007040106000302020206000202060b001c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block108 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block104 (.cons rankSevenRaisedFivePackedV2component_08Block102 (.cons rankSevenRaisedFivePackedV2component_08Block107 (.cons rankSevenRaisedFivePackedV2component_08Block106 (.nil)))))
      19 115 0x80c010201000506010651010000000004ab020108000f01010755010202008004000737010545010bbb0401000000000a8b0a000508010a8a04020400064001091a01090e010604010601001022010504010202070300051601038302010000020200800302060003020611001c0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block109 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],615,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 162 0xe01a1012f1e303f4a1b52060608086206010e0f000701b00106ed0200061501ec04020004000a2501d7010005080106d604020400094501123d01b9023c35480256080222220208010c0506b702621b77019c0825130b01050a0506b50205000006a728000816010c1c01068f0201000500050e0106060103020600030200800302060005e50210140d5b05262208019c0404010c0505e3020322003f0101000100
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block110 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],503,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block109 (.nil))
      32 119 0x70e011170010700400b4a1724700861173f16170c010e1100090101060a0109cb0401000500063001f30401000400055401052201d90401000400182801053c0108810401000003020800160801008003020600030203020600010600811000050a019f0100060a0103020791040106003d0101000100
      (by decide) ⟨251, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block111 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],411,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block110 (.nil))
      29 125 0xa1601066501169504010005000c1f010012d9030005080112d804020005000b6f010c67017a316b2b5d215604180612010c000612014d6e180d2b291b6f660a08070c0d000f4d0103020ebf040106000a15010de302000508010de204020005000514010c060106080100800302060003020302060b00380101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block112 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨61,1,false⟩],367,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block111 (.nil))
      23 152 0x302030258d9060005080158d8040300060701e9010005080132e804020400066e01030100050f011cb704010400050701e5010005080119e40200067c01070101210180010febab03000544010febaa047d0b052c1c0d282310192f010c050100030207f5d50404001c000906010b08010b1901000025ad040005080125ac04020000030200800302060003020302061300200101000100
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block113 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨59,2,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 147 0x302000004b70201b14e4d0b112d0417181501030c050217000c0191010601000c018501085a0107680102cd020f36051717522101037306010c050200000000152b3a1f620f12123636022002250e250006010107380102b302000506019f01000b1e01081601050e010202060001f5020108000a0f0101060081000000020200800302060003020202061400360101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block114 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨59,2,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 98 0xf4501093f01039302010000040b4f018c01bc2e01802253020a1400080c01ef0201030008490102d10200091801071201030202020600029908000b0c018102010000030203020600020201e702392e29164b412301ba0805021c00370101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block115 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block101 (.cons rankSevenRaisedFivePackedV2component_08Block108 (.cons rankSevenRaisedFivePackedV2component_08Block112 (.nil))))
      11 128 0x51f01820302189a06be008209000a170101e6b806ba00820700050101075f010302030300050d010a2d01050601051d01020267d304010007000745012ba302000002022ba204020b00050101051e01020205b201ab0082080006120106eb03f900820302030204000302020003020413000504010202050300060101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block116 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨53,2,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 127 0x508010f018201064c010700000003d30233030c32370c0828010c17230d010e16000d4801930201f03c24181d0c2510020606010b010e050391020317000d26010a2001bb02074001183e6b171817020a0502001000090e0103020203000708010c1401029d020100000202030206000202008002020613003a0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block117 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,2,false⟩,⟨53,2,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      38 113 0x806010301000a460102000004eb020501e30c25493c173c0c010a0504e915000b1a01ff0249230a364e2b1101d9080503fd020300000302031600080601050c01060002f904000d0e01cf0201000003020202030a00050101029d025e74340c0f2205620e0f0a05021000490101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block118 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨53,2,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block116 (.nil))
      19 125 0x303000716010504010512010604010600020200800202060003020202008000000000020207b3040100000302000005fd0221252a111d018e042c02030a0505f9020300000302070002020700136210234d01af1b1135030a4a000f2401058902140f120561094215240804010c05058702031500170101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block119 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block115 (.cons rankSevenRaisedFivePackedV2component_08Block113 (.cons rankSevenRaisedFivePackedV2component_08Block114 (.nil))))
      17 123 0x20207ba01cf00820800061f01078505f100820600052d01820302019eed089e00820a000867010302030300053f014a3f0c2e6a6c040c6101830c010c0e000d120106a9040104000b0101091601061201060401060002020080030206000302060d000a0101051001030202030005040102020500000000000800
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block120 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨47,2,true⟩],281,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 151 0x501890107380102020703000701a30104d50274260e1404141308220b30190c050212000a0e01048102010005000b4901070100056f0103f102000d2501cb02231e5f321b372e03080503c9020300000106008103bf0201001b00060e0106320107080103020600020200800800051c01930247161b15250b18400527040602010e050200140007060103020202060500380101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block121 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨43,1,true⟩,⟨47,2,true⟩],193,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block120 (.nil))
      29 116 0x20201ecb9040109000c2d01063d0106490110c304010000030200000ae10c000508010ae00402000500060e0105160113380105040103020703000b3f01020207af0401000002020a000910010708010302060002020080020206000302020206000106008104f302011a00390101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block122 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨43,1,false⟩,⟨47,1,false⟩],49,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block121 (.nil))
      33 124 0x2020aa20380008227b30c0005210127b20402000500060c01051b01060003020302060002020ed902000002020ed80402000003020202031c00052d015a1904554c036a12036c750804010e0f000756010a1e01020207a70401000008000501010206e803ab0082070035010105080103020200030205000800
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block123 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨41,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 87 0x30201dc01bb00820800074801d001b6008203020700140801030200800302060700120101080801092801030201c001b200820800081801020100050c0101b401b00082030205000302040003020211000c0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block124 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨41,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 104 0x302058801da008208000701c301ae01d4008205000708010e69010f4c0102df02180b150b0f194a0a601402030c0502000002c31600062401130801090e0101ff020104000c0f0107420100800302060003020302060b0034010109080103020400030202000800
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block125 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block124 (.cons rankSevenRaisedFivePackedV2component_08Block123 (.nil)))
      32 150 0x30203a601cf0600111401e401c8008203020508000b01ac0102a601c50400111401fb01bc008205000801880102020500030201f701c000820c0006780101e701bb008201e70212184d655c021672080571030c0502000003021c00140801030200800302060000002e02d8253b301e3e01e824010a1700090d0101c102010400190101090801030204000302020700160101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block126 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨103,1,false⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 115 0x30206e70288008200000a000e3c010a62010000030207c704010000068b020c59205f085a06018c3c3806030c05068502030000030224001308010a0e01d701000d0e01950100121a0102d90201000002bd0201000003020080100006060103020600030202a9028500820c003f0101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block127 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block126 (.nil))
      13 79 0x302018f018b008203021c850290008203020213000b6201020203020400072901051f01143301091601061201060401060002020080030206000302060d0013010105080103020200030204000800
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block128 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block127 (.cons rankSevenRaisedFivePackedV2component_08Block125 (.nil)))
      13 98 0x30206e601fc0600095a01020600020200800302060000000d00072601084201061a01062601c701f60300082601000000000302040700051c01020100071c01020100051401068c01ed0082060006040102000302050003020409000c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block129 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨41,2,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 135 0x3020787029f0082080008250111e3020000030211e204020b000601d3010ba70403000524011008010c1c01058d020104000f4b01103d01b1024d3767150201912f1810090a0503af1100051901870201832c581e11321601c20e0208010c05038502030017000b0e01060801008003020600030202dc029b00820e003d010100030204000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block130 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 97 0x202020006120101c9020100000302080009550106090106018801186801061e01052801051a0107000202070500053e0101c502000c28010612010604010601000d1201019102010000020200800302060003020611001a010100030204000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block131 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 94 0x30207bd02cc00820302020003020e000501010614010201000514010000000001f702010009000c24010b160101ab0201000500090801020200800302060003020202060d00220101050c01030202030005080103020400020205000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block132 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,2,false⟩,⟨83,2,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 120 0x30207b8038100820800052d01064b010a3101fd020335691235393448150f241808050e0502fb0203001700065401051e01067d01084b0102b702010005000e28010c12010001c70201000600060801070e01030206000302020206000202008002020611002f0101000302050003020400030202000d00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block133 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 41 0x302078d03b6008208001c020103020200330101050c01030202030005080103020400020205000800
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block134 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨73,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 144 0x302000004bf0201a811372a0b4331010d1f12090c05021700064501114f010d2f012260410197035a3003180903010c000000030207140009640102990201000500052001050a01051001060401060100073201082e010202060001d1020100000106008101c70242181d0b380c04043e0e181404010e050200000302020206000202008003020631002c0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block135 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block134 (.nil))
      29 127 0x63a0139302e01922a0204620f1f2d2310010e1000076801058302170a22430247600c1b0920050c050581020300000318000a1e01080c01a9020100000302030800056701030100080601070f0101d9020104000516010302020300090601030203020605002c010107120102020080020206000202060b00060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block136 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block133 (.cons rankSevenRaisedFivePackedV2component_08Block131 (.cons rankSevenRaisedFivePackedV2component_08Block128 (.cons rankSevenRaisedFivePackedV2component_08Block130 (.cons rankSevenRaisedFivePackedV2component_08Block129 (.cons rankSevenRaisedFivePackedV2component_08Block132 (.nil)))))))
      27 121 0x30100060182010661018203021bb002a8008209000a0401020100075801078a028f00820302020000000c00090e01030202020600020200800302060001f301ba600d042810230190020a070c000000020207000000018b02012b00110101050c010302020300050801030204000202050700140101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block137 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨71,2,true⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 79 0x84f0106db020005080106da040204000924010c49010b590102cf020100050011330103020203000b2d0101ed020104000b280103020203000f080103020600020200800202060b00380101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block138 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 49 0x30204fc0492008208002202010302020201cf01c800820a003d0101050c01030202030005080103020400020205000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block139 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨61,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 123 0x64a0103d3020b563b2d2713055806030a0e000676010701000b7a0103a10201000003020209000a0801081e0105160102010005280107010005480102b502000c1201010600810297020108000a240103020202060001f90201000001eb02352c6331350c02050805020000020200800302062300300101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block140 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨61,2,false⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 101 0xc9902000002020c980402000c0010390109330104930200053301d5023d28372d0441360604030a0503d302031200053f010806010e1e01d101000a0c0102af0201000003020302060b00050f010600028b02010600050901030202020400410101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block141 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block138 (.cons rankSevenRaisedFivePackedV2component_08Block136 (.cons rankSevenRaisedFivePackedV2component_08Block135 (.cons rankSevenRaisedFivePackedV2component_08Block137 (.nil)))))
      16 135 0x30205f603f400820dd90a000557010dd80402040012760105010007310105010006590182030211d404ce00820302020c0005330106aa03e60082030203f486049d00820f000c3901020100051d014aa10401000500050401020206000302030700050f0106e9020000020206e804020b000901010508010302020003020407000a0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block142 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 134 0x50196018202020000020266b9040a000a60010c66010b3c0105f702280d2e01044b010184240c73420c0505f50203000004fd0201000003020221000a0801081601050e0102020600039f06000c0e0102eb020100000202008003020600030202020600020202b801fc00821c00350101050c01030202030005080103020400020205000800
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block143 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block142 (.cons rankSevenRaisedFivePackedV2component_08Block141 (.cons rankSevenRaisedFivePackedV2component_08Block139 (.cons rankSevenRaisedFivePackedV2component_08Block140 (.nil)))))
      20 97 0x55a0182030201a7da0f89008203020200020208e201e40082160006520100000000020208d10401000b000a0c01071601060401060003020202060008000608010080020206000202060900160101050801030202000302040700060101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block144 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],763,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 106 0xe55010ab702000508010ab60200091d010b380109f70200061501f601000c150109db020300052001da04020300142001020100072001099b02001a20010000020208f10401000900090e010302020300050801008003020600020208c107dd00820e00410101000100
      (by decide) ⟨381, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block145 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],645,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block144 (.nil))
      37 122 0xd2f010f4a010fb1040100000ecf08000508010ece0200091d010b48010dd102000508010dd002000b55010b250102010005470102020c8f040100000bf50a00061b01f40402000003020202060a000922010bad0200060d01ac040200000b9707000508010b9604020000020200800302060d00460101000100
      (by decide) ⟨322, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block146 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩],523,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block145 (.nil))
      35 141 0x47c10200050d0147c0040200002d9d0800052f012d9c020008600128bd0401000500192b011cfd02000531011cfc0402000003020209000a0801082d0105250102010009250114f7020300050a01f60100063a0102021487040106000a1b0103020202060011f7080005080111f6040300050d0100800302060010e5020000020210e404021100430101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block147 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨41,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block143 (.nil))
      25 125 0x202040006220102024a9b04b800820302050b001001810106560182000002020500071d0105150102020600118906000508011188040204000a12010000020209e30401000002020080030f000906010302020206000202059d02ce00820e001b0101070c01020100050801030204000302050700080101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block148 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 94 0x30201ea01d2008208000635010b6601060081000400066501062e01055f01125d01050e01053501ff0201000400060601051f01060003020400080101112601080e0101d902010000030200800302060d000e0101050401030202000400
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block149 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 61 0x30202000506010c240107350102d10201000500081201af02010004000606010512010600028b0201000001fb02010000030203021200270101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block150 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 157 0x30202d801e000820302020b000551010f0801090e0102a902000c270101da02130101d501dd130c482e0d020c1000095f01028d0201000003020080030206000302030206001801882301fc031536422d3e0c020c00000001ba01930518517b4f294814160501010e3700092c0101f10201000001a1515317023077234317131701010e16000532010700000001e30201080027010100030202000500
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block151 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block148 (.nil))
      19 189 0x30202b501dd0600050801c201e80300051e019a01d603001326019201d80300052601a201e20300052601fd01d103000b4c01081e018001d40300054c018c01db0300051e01ed01cd008205000a6e0102010005220101d901cc0400050801dc01cd0082030201cc01c600820d00082c0105010007240101d101cb008206000a180100800302060500070101081c0103020302060003020800082101010600810005000504010302020001030081030205000202050f001a0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block152 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 109 0x30203d5027a02be180620093b0b04010a050213000731010e3701b80309247d2271080536154808010e0f0009450102ed0201000500081201c502010004000606010520010600029d0202166e4f05672830300602010c050200000289020100000302030220002b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block153 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 109 0x302038c01e700820302020b000557010901a4018b02010004001008010a1f01bf0201fe37380305440c082117180403020e050214000a0e01029f0201040010230101ff02010400060d010700010600810600073e0100800302060003020302060b0030010100030202000500
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block154 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block153 (.cons rankSevenRaisedFivePackedV2component_08Block152 (.nil)))
      23 93 0x30203020700000002e10201000d0010080105120105390106008102a3020107000a2101028902018a10201b05080c0d0402191c020101011005020000030200800302060003020302060001ed02012b00270101050401030202000400
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block155 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨151,1,true⟩],157,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 112 0x90e01a9020103000a7d01038302010005001008010b26014e201d1b0321570c0c3741010c0d000a2901b901000e48012c5e151921180201971512240b01010e1000093501029b02000c1f0103020200061901030207030006130101ed02010000030200800302060d002c0101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block156 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨151,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 111 0x3020200052301e902050e202e2110182e0a400e0101010e0503e7020300170005280106730103b702010005001008010d28010000000002db06000812010732010002b70300121a0102910201000001ff0201000b00050e0106060103020600030200800302060b00340101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block157 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block155 (.nil))
      26 183 0x30270018b0d05154d34065208160a18090e12000901ab0104e1020839423037330711481810090c0504df02030000049502011b000d4601083a01930201cf750c0c203c1c192f04240701010e05021400081d0102e3021c267e0445185f01100502020c0502e1020300160006060105350106006b257477296b0b0131420d1f01010e110007240102b302010000029d02096f021c01ef392d322d050a05020000030203021d002a010106080103020200050101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block158 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block154 (.cons rankSevenRaisedFivePackedV2component_08Block151 (.cons rankSevenRaisedFivePackedV2component_08Block150 (.cons rankSevenRaisedFivePackedV2component_08Block149 (.cons rankSevenRaisedFivePackedV2component_08Block157 (.cons rankSevenRaisedFivePackedV2component_08Block156 (.nil)))))))
      29 134 0x30203020405000b260104d801f10400050801cf01fd0082030203fa01e800820d000a200102020500030203ea01ed00820c000814010b7e010776010f0801091c0102910258123a2504141028580602010c05021200060e01051401f902010000030200800302060003020302060001e1020117002301010504010302020300100101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block159 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 123 0x10018e010481020190051b0d3741033d08090a0f000e2801070100053b0103b502583d2d12011e100b1e092914030c0302100502160010350101a012252f18155c07312f120402010e100007520102ef020100000106008102cf0c000e2401141e0102ad02010005001108010302008003020607003a0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block160 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨127,1,false⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 134 0x3020200062b0133b9020005018a0133b8040300070e0113af0200060e010639010ca30403000e4b01093f0137726c1722472d060d01a0045844010e10000d5401030206a5040500081201073a0104f70201000500060601052301060003ef020a1a01302d3413019874050a050200000302000003b702010000030203022300330101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block161 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 108 0x30209d7040100000000030207c1041100071e01144c0104df02000d0e01f70100131a019d0201000002f5020109000c3401030206030011260102cd020f01ae2135024202050e020a0502cb02030015000b0801008003020600030202a9029600820e00410101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block162 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block159 (.cons rankSevenRaisedFivePackedV2component_08Block160 (.nil)))
      17 140 0xa5b010a590109e1020300056601e00402000007b7020800056701b604020000068b026b52311a0d080c25141b220b03010e0506851a00066e011301010d0a01060401060100084401090e0109870200080e01000003020781040108000520010005e702019b1f090b10122e080830100804010103100505e3020300000302008003020624001e0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block163 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block158 (.cons rankSevenRaisedFivePackedV2component_08Block162 (.cons rankSevenRaisedFivePackedV2component_08Block161 (.nil))))
      15 139 0x30201c201a90082030211950297008210000a71010080030206000e8902000003020e88040211000d010108040107380107d2029000820600062c0104e0029f008206000506010944010896028500820600082b010f1401051e01080801030205000302020000000a00091301051701030203020405000811010302060002020302060900120101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block164 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block163 (.nil))
      16 142 0x302030203020407000701a60104010005040102010005440108b702c60082060007018e01a802db008270e90700050d0170e80402000019ed080005080119ec04020000030211b602b700820e001252010202010500810600073f010a25010302020300051f010f1c01020200800302060002020302060d000e0101050801030202000302050700060101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block165 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 56 0x202008004001139010a1901103701020200800400050a010510010604010600030300050a010606010202060002020607001c0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block166 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨103,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 78 0x62e0102b30201000006000e3e01053a018b0201000005000a260106340101d10201000001c90201000b00060e010510010604010600030300050601020202020600010600810a00200101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block167 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],253,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 128 0x70801052d010c06010b2f01eb0201890f044d13070a6c0b00054e010b0e01d901000b1401074b0103a302000c120101060081039706000c390102fd02250c2f1e47092d1308090a050200006701b61701461a1804090b031e3e020e00000003020700000002f502010000030200800302060003020302063e00380101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block168 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],177,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block167 (.nil))
      25 121 0xc190139e7020005080139e602000e590106200110b1040104000c4301083d01008000000000030208c30401000d0009040103020703000b560106d7020005080106d604020005000b0e010b0801092101010600810599022d242c25144a1a082e090a050595020300000302008003020620002e0101000100
      (by decide) ⟨88, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block169 : (⟨[⟨3,2,true⟩,⟨5,6,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 102 0x302030204000815012e8902000508012e880200122501000003020ce90401000009870c00050801098602000e2b0114250106c5020005080106c40402000500130801008002000a060103020302060004c102010000030204af02f6008214003f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block170 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block165 (.cons rankSevenRaisedFivePackedV2component_08Block166 (.nil)))
      19 88 0x3020200116a01d501001c6a0101a9020100050021640102830212240b32793a301d29030a0502001100050401091e01070c0101b9020100000302030900050c010302060003050005060102020202060500200101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block171 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block164 (.nil))
      21 104 0x30208e202e30082080007019c01bf02ef0082030232d802d100820d00074a01071a010a08010d4a01094401019f020104001b0101071e010a0a01020200800302060002020302060003020202061300120101051001030202030005040103020500000000000800
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block172 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨101,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 70 0x2f3020100000307000a23010611010c3c01030100050601020203030009060103020202060001af020901ab0452440197040e21050a0502000001a702011e00250101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block173 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨101,1,false⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block172 (.nil))
      21 140 0x202030208ed038b008203020200030205ab03850082030239d702f400821e00080195011501854c3b0e28018b061d070a0d00072801000002a5020106000a3901093b01082701055901070019010a1009065953313612010c0f000b0101051401030100050c0103020600030202020600020200800202061100200101000302020400050401020205000400
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block174 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 97 0x20202000c6d014f5d6d021a111a01080900050101052f01c3020100040007490100800200112f010a0f01052f01052001050a01051001060401060003020202060008000608010080020206000202060900090d0101a302010400230101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block175 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨97,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 127 0x2f902010000060011690105270102bd020104000b4301aa34513022028c01971d080b00050b010202070003020600074a01ef0201000001e5024d0a1f0c24018c041e060190180606010e0502001c00060e01051001060401060003020202060700050a0101bd020100000202060900070b0101a902010400270101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block176 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block175 (.nil))
      24 136 0x91401b701000518010a1e01070c0101f5020100000302030900055b010301000506010653010202060000000001b30201000001ad02011100290101052801053e01dd02010004000504010202060003020185091b603e16090187210201010c000000020207002005114a32331b27273238090c0000002c00080c0103a302010400070101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block177 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 118 0x71401074f0104ad02000c0e01049b02000d4101ed020199010640010f40080805280310080603100503eb02030000383801bf363011141a231a0e070c00000003020700000003df0201003700050e010e24010a16010106008103ad02010009000906010c08010302008003020607003c0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block178 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block177 (.nil))
      30 140 0x30200000dc906000508010dc804020005000e3f011421010008cd030005080108cc04020005001008010b3501062f0103020600000001da4e1218171a270e1a5806060c010e16000a2d01b302010000030200800302060003020700020181460f096c3c022614060402010e21000b1e010591024e191709111f240749010a05058d02031300310101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block179 : (⟨[⟨3,2,true⟩,⟨5,6,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 127 0x501a101820302239103a60082030202000302031000050e01048eab040100001d8b09000508011d8a040204000c28010b08010d43010cfd04010005001008010521010a060103020302060006ef020900051201ee04020000030200800302060c0005480106b704010000030205ec03a500820e0037010100030202000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block180 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block176 (.cons rankSevenRaisedFivePackedV2component_08Block174 (.nil)))
      22 74 0x2f102010005000504010c4a0102cf0201000002b30201000b00050401072201051601060100070c0101d1020100000307000506010202030300090601030202020605002b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block181 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block173 (.cons rankSevenRaisedFivePackedV2component_08Block171 (.cons rankSevenRaisedFivePackedV2component_08Block170 (.cons rankSevenRaisedFivePackedV2component_08Block168 (.cons rankSevenRaisedFivePackedV2component_08Block169 (.nil))))))
      23 116 0x5330182030224c602f70082090008019401064d0125fd040100001181080005080111800200184d0101bae9030005090101bae8040400060701b1010005080114b00200071b01050d0109bf0401000007a1080005080107a004020000030203020a002101010504010302020300060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block182 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨89,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 114 0x83e010c6b2c3f01e40c520c622407060c0e000b760105e70236794f441d710212050902030c0505e3020300000318000d220103010007220102bd02000a2e01020100082801062201051c01000001e30400050601d70201000001cd02010000030203020600030202021500350101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block183 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block182 (.nil))
      27 112 0x20200800400052001051201000003e704000c67010c34010601000a1c0183020e44170136161418180e4e050c05021100073501050c010302060003020202060900052101020206000106008100000001bb0d00060c010700000001b302010000020200800302061100320101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block184 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨83,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 111 0x302000006a906000c30010b32010b670106160107010005670102c7020104000c45010302060003020207000b410133340d3f3a6a5e26130f03010c00000003020700000001e91800050601dd020100000106008100000b000d080103020600020200800202060b00340101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block185 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨83,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 93 0x619010eed02000002020eec04020000030e000a1e01083601ab0201000400093001030100080601052c01060002970201000002850201000001f70201001300070601030203020600020201d702010000030202021200420101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block186 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block181 (.cons rankSevenRaisedFivePackedV2component_08Block180 (.cons rankSevenRaisedFivePackedV2component_08Block179 (.cons rankSevenRaisedFivePackedV2component_08Block178 (.cons rankSevenRaisedFivePackedV2component_08Block183 (.nil))))))
      24 174 0x20201ec01960082030208af04990082030204ff03ba0082030201e28703f2008221000a290100000ab102000002020ab004020d000514010200800000000005ab02010b0009018001050401020205030005260108340124830200050d0124820402000010cd080005080110cc04020000060006020103020000030209db0401000003020e000c0101102001030206000302060006140118a1040104000d01010504010302020300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block187 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨71,2,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 127 0xa5f01070185010a5b010901820103bf02010400061b0103930201170f1c0c3903305a0618010c050391020300000106008102f102150e01b4591708011404010a0502ef02032f00091e01081601050e010202060002ad06000c0e0102910201000002020080030206000302020206130006090102020703003f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block188 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨71,2,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 172 0x302020300095c0102026d260604112f137b02d603060402010e12000b0199010591020188140a352616019108192f24010c05058d020300180005260104b30200066101000003f30400091c01061601052a0106000302000002ff0201000003020302060002d3020e2d7944791225401016020d0c050200000302020202a7026c02071b295017180404040190180d0e0502000002930201000002020202028b01f500825100350101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block189 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block186 (.cons rankSevenRaisedFivePackedV2component_08Block185 (.cons rankSevenRaisedFivePackedV2component_08Block184 (.nil))))
      17 144 0x20203d001d80082080005018901820100112001071c0102fc01bf0082030203020302040d00076e0104010005040102010005210107c204c00082030204a703da0082030201cde604f3008217000c3d01020202b801ad008200000302000000000c9512000508010c9404020000020200800202060002020611000c01010508010302020003020507000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block190 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨61,1,true⟩],235,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 127 0x2020080040007400110018501ff02010004000f1601070c010d3a01020100060a01052c0102020600020206001f4b283b26580c0102010a00001500083501bd02010000020200800302060003020600300a0303032d1d2004018f01575d120f0201011200000000290005040103020700000002b702010a00230101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block191 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨61,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block190 (.nil))
      21 146 0x202008004000868010503643305105d094e070189250c0000000302071400052f01020206b504010000000006a1022740060a23081d0404010a05069d0203001e00156d0104f502001a3d0103ed024940090d0a1a140a08010a0503eb0203001400051e01070002020700000003b70201000d00091601061201060401060002020080030206000302060d00240101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block192 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨61,2,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 133 0x2020703000501860103ef02010005000a0c01061e010a2401a90201000400090c010302060300071e010201000706010202060003020700000002db0c000a440101ba5e1e110d060338096f0b00061f01147e0d163c018353031e070a000000441d051f5f251837115b01010c1c000b160102d10201000003020302060b00340101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block193 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨61,2,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block192 (.nil))
      23 176 0x3020202008000000800060a0114d70401000500050e01108102000c0e010b9b040100000600062d01020208e1040100000209000557010a290107f9020000020207f804020b000838010000010600810000030207000202070f000d5d0105f3022b018f042718201b1204010a0505ef02030000030203020600030202020600020207002606124a061436580a08593710150e35000b1b0104b702771e15231206314302030a05021000230101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block194 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨61,1,true⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 95 0xb0c010712010202020206000493020100000202030206000302030202020202039d1c00060801039102010400051a01e902110c03362841181c04601709180601021005020000030202e102010000030221003b0101000302000000000700
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block195 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,2,false⟩,⟨61,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block194 (.nil))
      24 217 0x20201b2c10700070e01053c011f990200083c0111c7020005080111c604020000020700092b010f890200082b010ec50200051a010ec4040200000600051001e501000a280100000202098b0600060e01070a01f104010000000002020893040100000302060003020202060002020302070002020722000b620105f702081d020e16023e3a482808010c0505f5020300000302070008080a01d7200c5b0b2a1e06010c00000033018b0c587f1f020108360007210101050081040006160104fd02090b042945020506195d0a05021000230101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block196 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨61,1,false⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block191 (.cons rankSevenRaisedFivePackedV2component_08Block193 (.nil)))
      14 130 0x302020200800600080e0135fd04010400060101061901020100056201060044bf040005080144be0402040006450106350131c70401000015990800050f0115980200061c01138d0200050d01138c040200000cf7020900050c01f60402030006250102020c9504010007000d0c0102020080030206000302060b00160101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block197 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block196 (.cons rankSevenRaisedFivePackedV2component_08Block195 (.nil)))
      24 104 0x4000a2901000002021ccb040108000813010cdb0200051b010cda0200061b0103010005060102020600030207b5020000020207b404020000030205fd021e0801d6655c1e1a0324010a0505f9020300000202030203020532002a010100030202000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block198 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨59,2,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 113 0xc2d0107410105018f0104af0239500b6f10010b0804010a0504ad02030014001008010a2e010706010202060003020700000003af0c000c0e0103a102000d2b01f70201310a333c0a740301010a0502f5020312000b0e01ed02010000020200800302060002d7020111003d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block199 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨59,2,true⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block198 (.nil))
      20 125 0x71e0105160102010005160106390112cf040104000c190100000aa304000508010aa2040204001052010202070300071d01020206c1040100002d054a11182b2312019c060e050c160009310105af023c0f04060b0e6412083517170d080203100505ab02030000020200800302060003020202062800240101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block200 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block197 (.cons rankSevenRaisedFivePackedV2component_08Block189 (.cons rankSevenRaisedFivePackedV2component_08Block187 (.cons rankSevenRaisedFivePackedV2component_08Block188 (.nil)))))
      19 117 0x20204b101fa008200000a00061e0102020302040500076301040100070401050002030006450182030203020200000002021bcf04010000031200050601020203020605000501010e1f0106000302000007ef020000020207ee04020012000b1601030202030005040103020503000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block201 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨53,2,true⟩],391,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 185 0x5ad02690f3e010e0a17310b0b1a010c0505ab13000e01a001095401ef0206034f05063f0813186c08050c050211000a590122019f16212903060c01904503010c0000000202070001060081000004d702010000030224000908010c4a01af023a0a0c0a120402741e2e2c0202010e0504ad14000c210104a502125e0e650104063105071d1404010e0504a3020300180005080103020600020200800202060004870201000002020302060003020202061d00420101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block202 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨37,1,true⟩,⟨53,2,true⟩],313,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block201 (.nil))
      26 132 0x30207000202030208000a019b0109f7020005080109f602000841010647010700010600810600061b01020208910401000076514447023141012102190c0c150009590107db020005080107da0402000500060e0112260107120107000000069d0201000900070601030202030007080103020600020200800202060b00300101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block203 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨37,1,false⟩,⟨53,1,false⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block202 (.nil))
      26 110 0x20205c503a9008200090005250102e09204e300820700066a010b08010922010201000706010201000b2f0114f3040104000e190111af020005080111ae040204000a160103020000000002020ae3040100000202008003020615002a0101000302020400050401030205000400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block204 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block61 (.cons rankSevenRaisedFivePackedV2component_08Block122 (.cons rankSevenRaisedFivePackedV2component_08Block119 (.cons rankSevenRaisedFivePackedV2component_08Block118 (.cons rankSevenRaisedFivePackedV2component_08Block117 (.cons rankSevenRaisedFivePackedV2component_08Block147 (.cons rankSevenRaisedFivePackedV2component_08Block146 (.nil))))))))
      27 171 0x20206ed05940082020201c6df0abc00820314000d0e0102010005400102020080030206070017018b0104010007018701040100075f0109ad028400820302020900066d0102060200050e010ee90401000002020800063b010a8504010000321f23018c71485744135802010c140005160162180301fa2d5701a52b05180c0804010e11000f1501020207dd04010600050101111c0103020203000504010302050300100101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block205 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 92 0x30202be02ab0082080007300108120102030202ce02b80082090008120103bb02e00400232601ee02d00300132601070801091201de02cd00820302000000000302020e000508010302050003020200010300810c00170101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block206 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨241,1,false⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 147 0x3020302020500051c0104aa02d9008206000801d70107a6038b0082030700053a011708010a2001020100051a0193020c587d49030d3e0210010a0d000c1c01038702223f19117a401008060101010c050212000b2501d34a281e22173517531503010c0d000558010700000002e106000c12010106008102d902010000030200800302061100320101050401030202000400
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block207 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block206 (.cons rankSevenRaisedFivePackedV2component_08Block205 (.nil)))
      25 135 0x302048f02ca0600115001a802c00300051401061801063c018a02bb0300111401f102b70300081401050100086601e202b30082030202000900080a01050c01000202050400051e01030202e902bc0082080008360103ec02e500820302000003020c00080e0102c302010000030200800302060d000e010105040103020203001c0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block208 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨223,1,true⟩],241,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 185 0x4ed020d060e1a142c60301e030a0504eb020d013e291801b3260224050a0504e902050024001808010b46010740010501960103d10237230673120c2a1018201c050c050212000b1c01c302300601ab4026022c0d080503c1020311000914010749010391020104000a1c010387020218743a333d3317020202010c05020000030200800302061b0005250102ef0201000054476818160211019b49310a00000003020700000002e702010000010600812500370101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block209 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨211,1,true⟩],259,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 137 0x708010f019701049102000e0183010701000501950103fb02000d6d01bd025b0d0e0b454d204701090c000d2f01610a2c01ad242371440d0c0a00000003020700000003b1020d2d7b101162460a08010a050225000b2401930216554d511a0808230914080601020e05020000038b0201001a000b0e010c08010302008003020607003c0101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block210 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨211,1,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block209 (.nil))
      19 113 0x3020bd303c0008203020a000629012e0901ad066e20593d15040a0c00061801083a010d6c01030207d1040106000c48010302060300103a01050401030207030009320105e10201914825493108050b110d220a06010e0505dd0203001900090801030200800302060700200101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block211 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block207 (.cons rankSevenRaisedFivePackedV2component_08Block208 (.nil)))
      15 107 0x302020006280112320106dc02ee008206001042010b8303a700820302000003020c000a0e010c080103020080030206000000000b000f48010b2e01af02d700820500072201071a010302020002020500030204ba02d100821000060401020003020505000e0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block212 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨193,1,true⟩],283,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 123 0x3b01820834019049070604030a00000003020713000514010000058d04000b1201053c0104ab02000c0e01049702000e2e010700000003eb023b500857361006200d10080602010e050200000106008103dd0201002300050e010e22010d1a01ad02010004000906010c08010302008003020607003e0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block213 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨193,1,false⟩],199,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block212 (.nil))
      30 124 0x30203020400083d010000030217d50401000900052f010db102000508010db002000e2f011729010008c3030005080108c20402000500180801093c010302030206000b018157011a0b5057180c78010c140009270105af020963192410183b0f360402030c0505ab02030000030200800302061e00360101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block214 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block211 (.cons rankSevenRaisedFivePackedV2component_08Block210 (.nil)))
      19 98 0x30202cf02890600075c018203023ecc0384008209000b5e01070e01040100054c010202050300050601020100051601000003020af304010009000b0e01060801008003020600030207d8038000820e0011010109040103020203000a0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block215 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨181,1,true⟩],313,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 166 0x1060081058f02663f0d580d040c2b0c0202010c05058d17000c4c0104cd020751321737121c0e14020e030c0504cb0203000001d92e300115010e31250b2301d818010e28000701890104bb024c056f1a1026202808010a0504b9020313000658011a34010106008103f5021f6a241a0191070405080503f30203000003021a001124010a0e01c70201000400050e0106060103020600030200800302060b00400101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block216 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨181,1,true⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block215 (.nil))
      30 119 0xa0e01172601055d010dc9040100050018080109330103020302060043130b530e1d0a026a690c6c0c010e15000954010783020300053301820402030009120105210106c90403000b2501422601af3d490b010b013b310d0c00000003020700000005ab02010000030200800302062400380101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block217 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block214 (.cons rankSevenRaisedFivePackedV2component_08Block213 (.nil)))
      21 93 0x30203020500060009060105250102d4eb020400055301d4ea040204000648011c9d04010005000b0e010e080100800302060003020ce603a400820e001201010e16010bc203f10082030700080f010504010302020300060101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block218 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block217 (.cons rankSevenRaisedFivePackedV2component_08Block216 (.nil)))
      20 149 0x30202ed02ad06000a26014efa03c304000c2601050100081e01ef02a30300075601820302348d03b0008209000c01870102020503000506010201000758010606010c08010302008003020607000524011d8b040100000302128303c500820e00080101122f010b91049f008203020800061d0103020000209f0200000302209e040e000c130105040103020203000a0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block219 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨163,1,true⟩],375,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 84 0xd24010a5c01f301000e2001112e01c10100082e010c06010302060300113601010600810489020108000a1c01048102470d33730f0822030c0408090c0502001300090801030200800302060700420101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block220 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨163,1,true⟩],309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block219 (.nil))
      22 158 0x85101361d01870d08412e0309482a070c0e00061e01051a012e6f4630010a057f0804482404060201101100082c01080101091a0108bf040104000c3d01070100071c0103020793040100000181293c0d2901bd2d0501190a150009500106e9020005080106e804020005000b0e010c0801030200800302060005d102101508341069151a08400c050c0505cf0203000003020302062400280101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block221 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block220 (.nil))
      28 121 0x3020302020006000502010203f4c3048d008208000c01b6010aac058a00820600082e011708010b1c010616010644010fb7040104000a1901030200000db506000508010db4040200000302008003020600510190550b3060080c0a1317240c010e1e000d3201098d040104002b0101050401030202000400
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block222 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨157,1,true⟩],403,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 116 0xe39010599022b3205295710040b012f01081b1d1c0202011205059519000e6f011a69010106008104cf0201851b171f100c018f0302010a05020017000a1601c7020100040011330104a5024d237f0320014e0210010a0504a302030014000b0e010c0801030200800302060700420101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block223 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨157,1,true⟩],315,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block222 (.nil))
      29 129 0xa4e015d05382317124f11020548180e0b0e0f000b019901098b0200050801098a04020005000504010302070300097a0108c7020005080108c604020400065d011126010b4701030206e104010007000906010b080109210105df021d3318150c043d0b150f2c0404010e0505dd02030000030200800302062000360101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block224 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block223 (.nil))
      24 110 0x519018203020302020007000502010203c0f104af008208000c019d010a8905a100820600081e010708010b1c010c16011cc902000e160106570116ab040104000c190100000cc104000508010cc004020000030200800302060003020302061300280101050401030202000400
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block225 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨151,1,true⟩],423,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 123 0xa14011a790105b70217164a1c073c250c50110a0505b311000b220105680105a90201b20b04150205352e48090a0505a502030015000d3201053801fb025f3d210c02353c300e020d040c05020012000b0e010e080100800302060003020302060004c70e00080a0104b302010000010600810a00410101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block226 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨151,1,true⟩],319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block225 (.nil))
      32 118 0x30200000ceb06000508010cea04020400050e010559010be502001659010e290107010005610108d3020005080108d204020000030208000e28010c20010000030207850401000900050e01060601030206000302008003020600069f02496213051d23180840110a05069d02031f003d0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block227 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],149,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block224 (.cons rankSevenRaisedFivePackedV2component_08Block221 (.cons rankSevenRaisedFivePackedV2component_08Block218 (.cons rankSevenRaisedFivePackedV2component_08Block226 (.nil)))))
      22 144 0x610010202050004000801b3010616010302030275e704da00820a000c01850109c005ae00820600082d01056f01e39d02000b12010516014fc1020014160114f502000c16010302020006300111f704010000030200800302060d001d0101072201071e0102ff02b800820600051d0182030250bd03d900820000000c00050801030205000302020700100101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block228 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨127,1,true⟩],691,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 118 0x30200000400062d0108ab02001b5601e10100062501e0040200082901d50401000400103101b70100063101b60100073101000100052301ad040103000c23010c1d01078302000508010782040200050009080103020080030206000800050801e504010000030206d906c600820d003f0101000100
      (by decide) ⟨345, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block229 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨127,1,true⟩],579,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block228 (.nil))
      34 117 0x186f010aed0200061d01ec0100051d01056b01050d01cd040100000ab107000508010ab002000e2d01030206000400051501e301000c440109b7020005080109b604020400092f0111270108fd020300050a01fc040200000000030208d90401000e00090801030200800302060700420101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block230 : (⟨[⟨3,2,true⟩,⟨5,4,true⟩,⟨17,4,true⟩,⟨31,1,true⟩,⟨127,1,true⟩],465,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block229 (.nil))
      33 98 0x102b0117c7020005080117c604020400174b010e3501051d0110c3040100000ec9020900051001c80402000003020700082a010e8504010005000b0e010608010080030206050005140108150103020cab0401000003020302060d003c0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block231 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block227 (.cons rankSevenRaisedFivePackedV2component_08Block230 (.nil)))
      23 176 0x3020df007a100820302030202bdf607c2008200000016000d019f0105018b0105460105df970437130d3d3414692602110a050100030202efcb040319000631010c06010b080109150127cd020005080127cc040300050d0100800302060022d1020000030222d0040211001701010f5c0103020203000d1a014ede068b04000d1a01062c0182030252ae05b100820302020c00090e01030203020400030205000302020002020511000e0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block232 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨31,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block231 (.nil))
      18 127 0x1000d019d010710010a6f01063b0107018301073d0106510105390135c828aa008200000302030216f2e51bd700821300063b01060601083e01278112d300820600093401053001030202000824010400020300052001050100061f0182030237f80bd600820302020002020302020003020500020219001f0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block233 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block204 (.cons rankSevenRaisedFivePackedV2component_08Block203 (.cons rankSevenRaisedFivePackedV2component_08Block200 (.cons rankSevenRaisedFivePackedV2component_08Block199 (.nil)))))
      27 134 0x2023be9d00494ca00820302020f000860018202020302050600056b01030100066b01ae02d100820000019b9b0a00051a01019b9a040200000302030206000302020206000ff91500050d010ff8040200000ac108000508010ac0040200000202020209bf02fe0082100005010115200103020203000504010202050300140101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block234 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 117 0x20202dc01e70082030900060c01b101e10300090c019b01dc0082020600054d01028101db04000a4d0101fd020100000600103f0103020703000f01010c2a01ec01d40300062a01020201e301d30082020200800302060003020202061500091401020201db01d000820302050b00180101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block235 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨157,1,true⟩],163,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 154 0x18839572f03252d03261317020d000875010202070003020707000901a30103cd02010005000d018501087501056d01e902080b05140708084d4818140202010e05020014000a5701c10100123b01352e01916f09280c0b3f21030a0c000f0006100101060081000002990201000003020700000002870201001700090e01030202030007080103020600020200800202060b00320101000100
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block236 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨151,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 157 0xd019c010a0194010501ad01010600810000038d08000c66013605061d0701a90a0101981606010c000000021300064001dd024618250f08201c2c1c18100602010e05021300113001af0201000024285f091d242b0d1e1508250c12000a3801990201000400090e01030202030007080103020600020200800202060004660d150c1c076025010a000000030207000000028102012400330101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block237 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block234 (.cons rankSevenRaisedFivePackedV2component_08Block235 (.nil)))
      27 113 0x20203d401f20082000000000202038d01eb008214000530010a0801052001053401cd02280d2b5d2b29270512070a040201010110050215000a0e0102ab02001227010289022001ae0a1811014a1705010a0502000001f702010000020200800302060003020202062600320101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block238 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨127,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 136 0x1a83b0816485222040b2b05020c000000030207000a4201a8050a0e0b016a1b0b18070624000a700103af0200092801064001102a01085a01f9020100040010080108380105300102020600030202020600000028380c201e2701800c010401a40b01010e1d00091f0102b90201000002020080030206000106008102b302011600310101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block239 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨127,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block238 (.nil))
      25 176 0x30200000000020228bf04010c0006110111cb020005110111ca04020000030200000bc50c000508010bc404020400073f010a0801052f01020206030006780102070200096c01068b0245060216122b0510340543050c05068513000e2d0107000202070500073d0104e70215371f3920101b11280c160b0c0504e5020300000202008003020600030202020600018d018e0232211d07330806040101010e3600090d0103e502010400290101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block240 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block237 (.cons rankSevenRaisedFivePackedV2component_08Block236 (.nil)))
      18 175 0x8330114f5020005080114f40402000002020cbf029e00820000100009240107200106080100800202060002020aff029100820e00050101050401030100050c010add028d0400061001060c0105ff01fc008202020500020204e001f900820191241f051c081f0a0258010c180d0e0000000302072800092d01010600810400092501d10201000002019b5f0f4e0f180c0e0a030603010e0000000202071b00090d010489020104001b0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block241 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨29,2,true⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 114 0x30206e104a200820302079a03f80e0014200105e3048000820302058e03db0c000a2001052201061e01ec03e700820302048803c50b00061e01071a010202020302048603d60082030203be03b61100061201060e01030203ea03cf00820302020003020200020203021400450101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block242 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨29,2,true⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block241 (.nil))
      31 136 0x937018305870082030201e4c505cd0c000d3601051201092a0109060102020500030208bc04db00820302719704d91200131e01b804d50082030235e204cc0b00121e0108a404bd0082030210f204a00c00131e01fc04b7008203020dac04960b00061e01060601061401078b04a80082030208a103ff0082030202000302021500380101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block243 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨29,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block242 (.nil))
      28 173 0x8160148ab1b930400121601628813a90400133d01085601f105890082020600065601f704f3008202060007019a010527019a8a0b840400092701050101052901074a0105f705d30400053101b48708f204000a3101020207d904ba008203020500020207f004b400821400063e0106f605b30400051901cd87078e04000c190107cc05a00082030201d8e506af00820f00070a01050c01020003020202050003020302050d00340101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block244 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨103,1,true⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 149 0x81d0104c50201d3080f2a0722090404120e000e200105350104b1025763150814130f08010602010c050200130009350103ff025508750f022e280118080a0503fd020300000106008103f10201001e00050e011b3501bd0236180a5601010e084e1e070104010e0503bb0203000003021a0005160102020200070801030206000202008002020600039702011000410101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block245 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨103,1,true⟩],211,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block244 (.nil))
      30 171 0x83d011fd50401000500052f010fcf02000508010fce04020400072c01064401152e0100000000020209af0401000b00100801084701053f010202060003020202060051240e36227f1d08100c30130c17000a4f01d90224290f0978021a14141408030d060201100505d7020300000202008003020600254b02343413610f30152412060c180d100000001814182a6a1e020a1a482418240d0e4500090d0105b302010400330101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block246 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨29,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block240 (.cons rankSevenRaisedFivePackedV2component_08Block239 (.cons rankSevenRaisedFivePackedV2component_08Block243 (.nil))))
      20 168 0x20201e28702fc090006160105280107160127a102f00400065201063601050100055c012c8102db00820302050900050a0103020503000f0601082201060c01020206c205f100820202050003022ab21ffd00820302020000001a0014470106003bbb0400050d013bba0402000014b50800050d0114b4040200000cd902000002020cd80402000003020202088802a800821d00121901020200800202060700180101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block247 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨97,1,true⟩],349,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 112 0x174401db020a432b2e2826142236090a0504d902019d3b182e40020401341007022a02020110050425000750010c4a010b1c01049902000b20010b2601020206000106008103f30201000d0009140103e302010000030202090005080100800302060002020202060b00420101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block248 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨97,1,true⟩],265,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block247 (.nil))
      26 203 0x2020080040006060102010005190100000a8904000508010a880200102501030207030009730109950200050801099402000c1b0103010005700106f70200061501f601000c150106c9020005080106c804020400066901030206005b430774142a0a0c0f301502180a020110000000241f2428141124200b2c09090e19180d10000000002d00061a01dd02773c19070c122c1810090a05020000020207140005250105c3020a12072928283c351807101004050e0505bd020300000202008002020620002e0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block249 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨29,2,true⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block248 (.nil))
      17 82 0x507019702000002023a960402000003020302020210a203d3008218000c0101061c010201000f260102020600030200000000020220cf04010011001108010202008003020607001c010100030202000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block250 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,4,true⟩,⟨29,4,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      38 35 0x53001820100120c0102020303000b0801030100050401030202020400490101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block251 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨29,4,true⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block250 (.nil))
      43 122 0x2020ef407ce008208000572018203020504000710011a8003cc04000610010202000002021b8503940a00053201000302020400050c011f8702a7008203020800081e0104df01f90400050801d401f200820202038d01eb0082030e00070101028201db00820302020201e401d3008203021200530101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block252 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩,⟨29,2,true⟩],31,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block249 (.cons rankSevenRaisedFivePackedV2component_08Block246 (.cons rankSevenRaisedFivePackedV2component_08Block245 (.nil))))
      31 151 0x2022cc11bd5008208000845014e9212bb0082020221f8d10f9300820f000701a40106170192b4089c040012290101b4df069a05000612010301000716015a9804d60400101601020224d303aa00820302020b0005040102020500000032f90800050d0132f80402000013990200000202139804021100052e01020302020202020ac5039900820d001e210103020203001e0101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block253 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩],73,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 104 0x302020300060f01a4780200073f01050f0101836f008205000a22017d6f00820400064001786d00820400061f010812010644016d6c00820302020003020a000c1d010e12010302030204000c1d0103020200020204000302020205000302041100120101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block254 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 51 0x100201030202001601010a1c0102026f5900820302050003020302050002021200090101000302020400050401020204000400
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block255 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 119 0x30205e701a800820302020000000e000c2b01049d0201000500051701080b01000002000b0e01060801008003030005480101e901a4008206000c01011847010302020300050e0106000183020100000302060002020080020206000302070001031a00090b0101060081040013010100030202000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block256 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨61,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block255 (.nil))
      18 121 0x3020302040500082501c4018300820202625d00820b00054001060f019d7a02000d3f01bc01830300063e0103020080030206070006120101a10180008206000801010c2801726b008203020207000526010302019a7e00820302030201937c00820011000b040102000302050002020509001e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block257 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨59,2,true⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 110 0x20201a56b0500064c010202018f650082030800064101c501a903000545010508010080030206000202730201000002026c6800821300104001061a01665b00820202050003020a00050e01d001880300060e010202030201a80182008203020200030202021200250101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block258 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block254 (.cons rankSevenRaisedFivePackedV2component_08Block253 (.cons rankSevenRaisedFivePackedV2component_08Block256 (.nil))))
      21 101 0x302030204050005040102010005320107390106000302040005540102026967008206000901010c14010504010302050300050101070e01020202645a0082000000000b00080c0108080102020302030202070018010105040103020403000a0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block259 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨53,2,true⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 127 0x20201cd770500085b0101b2710300065a01030202cf01bc0600055c010708010302060002020080020206000000000202796d00820202018a7400821c00144e010622017e650082020500050a016a6000820302050700050e01028b019d0400060e010202030201ed01960082030202000302020203021400290101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block260 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block259 (.nil))
      22 99 0x20201ee01880082020205000302029c01ce008214000814010a850201040005500107080103020600040008160101f302010000020201ae018300820202008002020600020201d3018a00821e00150101090a01020100060101050401030204000400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block261 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨47,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 120 0x20201a07205000a1d01020201876d0082030205000b00060a016c650200061601072001d401b8008202027b6f09000a3c01073401061601ae01b200820302020009000612010301000506010202050003020600060c0101c6019d0082030204000a000a0601030203020200010300810a002d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block262 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block261 (.nil))
      27 132 0x202029001ab0600073f01063001f601990300072001062f01020100087e01060c0101eb01870400060f0102020500020201e27f00820b00065b010500030202b201d400820302020d000708010302060004000e12019a7c00820202008002020600000000020201bc018800821700170101050801030202000302040700140101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block263 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨43,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 99 0x30201897900820202797300820d00070e01063601061c0105320102b501b8008206000514019a01b303000832010c060107220102050002020500030201ae01a500820302030201a501a00082001a00050401030202000103008108001f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block264 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 93 0x30204ac01ed008203020302030208e901e400821400092401050a0101a102010400061601030202000f0101051e0100800200061a010700000001950201000900090e01030202020600020200800302060d0014010100030202000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block265 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨43,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block264 (.cons rankSevenRaisedFivePackedV2component_08Block263 (.nil)))
      18 131 0x30201a50192008201c30201000002027c6f1200052001b3018103000a4f010a17010194018000820202018c7600820302020002020500030204cc01dd0082031e0005340106060105080109340105a301d6008200000009000e2e010510010301000a2701050a0100800302060003020202060b000b0e0103020203000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block266 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨43,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 81 0x2020302000500084d01052401000002a502010600062501092b01061701052b010302070001060081000000000c00051401030100050c0103020600030202020600020200800202061100220101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block267 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],77,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block266 (.nil))
      30 89 0x20100053c01073801063a01060004af020100000202060b00051b0100000302070002020709000a0101060b01060f0100010005140105060102020600030201d502010000030203020202020201a902011800390101000100
      (by decide) ⟨38, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block268 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 76 0x3020000000006000c2c010c5101072c010383020104000f3301050e010201000b2d0103020703000701010a22010d0801030206000202008002020600000000010600811300350101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block269 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨43,2,false⟩,⟨61,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 73 0x3020000020206001fe10a000718010506010202060300050c01060003e5040007170105010102af0201040005180102890201040006090102020000000302030209003d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block270 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨43,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block265 (.cons rankSevenRaisedFivePackedV2component_08Block267 (.nil)))
      18 143 0x3020302040006000571010701a101057301800302060002020080020206000d00066501c3018b0082020202f7019f0b000864010f5e01060401052a0103dc02b100820302030231da02f300821000073c0107360102020202050002020500030201a6019c008202020000000202018f770082020201d30188008226000c1301030202000302050700120101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block271 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨43,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block270 (.cons rankSevenRaisedFivePackedV2component_08Block269 (.cons rankSevenRaisedFivePackedV2component_08Block268 (.nil))))
      23 139 0x20201ed01bb008202025af402841000092601050401030100092601020201fd01a80082020219ce01cf0082100007730105040102020503000619018203023be305dd008209000859010825012bb90200080c0106000fa9020106000537010203020300052e010301000a2d010d140102020080020206000009000b0e0103020203000a0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block272 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨41,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 136 0x30202af01d300820202736a00820202008002020600020201c3018700821e00060196010b22010a5001c401cd0082020201a401810b000a26010612010301000b2e01070c018701b803000628010c0601030202030009060102020500030201b801a90a000a1001030201ab01a60082030204000302020002020500010300811800310101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block273 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨41,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block272 (.nil))
      24 169 0x20201f701b006000736010b460101e701aa0082020208d001e400820e0013018201f1019b03000d018201e0019200820500055e01070190010a160106e9020006160101cb018e0082020200800202060004bf0201000002020080030206000302020206000202038101ae00822a001501010508010302020300081f01d3018303000a1e01020201b27d0082030205000b00060b01018e740082030204000202050c001c0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block274 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,6,true⟩,⟨37,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 148 0x30203a401f90600063601298b028b008200000800156c010a0601020500030202cf01e40900061c0103a701e504000f1c01b701e00300071c01df01de0300071c01081801a401dc00820500051401b601d90082000007000a260108200102000202030201e601d00082030201da01cb1200061201060e01030201d101ca008203020200030202000103008114002d0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block275 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 76 0x3020302040008620101d10201000003020302020202020e00220101050a01008002000929010815010e260102020080030206000202030206000302020206000106008118001b0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block276 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨37,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 66 0x3020200074001080101081901091f01090b0100000200051401030100050c010302060003020202060002020080020206000106008101a302011a00250101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block277 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨37,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block276 (.nil))
      27 71 0x3020385029d00820302030250c8038b0082120008640103020200060f0100010005140105060102020600030201ef020100000302030202020202140038010100030202000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block278 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨37,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block277 (.cons rankSevenRaisedFivePackedV2component_08Block274 (.cons rankSevenRaisedFivePackedV2component_08Block275 (.nil))))
      21 164 0x632010c9702010400052f01c1018a0082020207bb01b7008200000f000a2d01050100066601072901051301020201a8018100820202049601aa00821000060101091f010a3d0180710082020202a5019800820c00061e010201000534010394029500820302030254ac02e10082000000001400061601072f0182020201dd019207000c1601020205000202019e018d0082030202000302050003021600270101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block279 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨37,1,true⟩,⟨61,1,true⟩],197,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 97 0xd1d01056301052a0103b70200092a01063e01070801082201020206030007300102ff02010005000b0e010302060300091f0102010005060103020202060000000302070b0006160102020080030206000106008102b702011000390101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block280 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨37,1,true⟩,⟨61,1,false⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block279 (.nil))
      22 56 0x3020200082f0131e30200080a01139102010005000f1f01081701050f010202060003020600050c010202008003020607002f0101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block281 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨37,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block280 (.nil))
      25 55 0x3020302030202020ec70c0006080108f3020104000542010205f70201000004fd020100000202030211002d010100030202000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block282 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block262 (.cons rankSevenRaisedFivePackedV2component_08Block260 (.cons rankSevenRaisedFivePackedV2component_08Block258 (.cons rankSevenRaisedFivePackedV2component_08Block257 (.cons rankSevenRaisedFivePackedV2component_08Block271 (.cons rankSevenRaisedFivePackedV2component_08Block273 (.nil)))))))
      29 156 0x20227f007de00820a00064801040100072a010536010501ac0101e101c40082030204000302050d001275018202024ebb03800082090006100105010005700103020503000864019101b9008205000f1401ef0201030005480107080103020600020200800202060001a5020100000202018c7600820202019979008220000b0101132001030202000005000504010202040300120101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block283 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,6,true⟩,⟨31,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 97 0x302030201e901dc0082030230aa038a100010240107d002eb04000c100105e102db04000a1801050401051a0103d902c804000c1a01051801020202030202c502ad0082030202000f000606010302020003020200010300810c003f0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block284 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨31,1,false⟩],107,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block283 (.nil))
      29 122 0xd1a010542010302040004000a3e010201000620010b2e0122db06c604001c5a01020202020505000a1601b004a703001216012cf9048304000f40018203022daf03e60700062a010c0601071a01020500030201e701e40082030220a903a70082030202000302021a001d01010c0e01020202000b0101000100
      (by decide) ⟨53, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block285 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block282 (.cons rankSevenRaisedFivePackedV2component_08Block281 (.cons rankSevenRaisedFivePackedV2component_08Block278 (.nil))))
      22 116 0x65e01000002021ada0aa10800051201091601379203f600820600095601053001020201c801c3008202022fb002d00e000a34010202050300060a0112420182020201d201a20082020244a001e10082000000000302021800060401110e01030203020405000504010202050300240101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block286 : (⟨[⟨3,2,true⟩,⟨5,3,false⟩,⟨17,6,true⟩,⟨29,2,true⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      46 40 0x20205ad03db00820800070c010704010201000b1801020100130201030202020400590101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block287 : (⟨[⟨3,2,true⟩,⟨5,2,true⟩,⟨17,6,true⟩,⟨29,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 70 0x2024b9602a5008203020a00081e0104d001f80400050801cc01f000820202038701ea0082030e000601010201ff01da00820302020201e201d2008203021300310101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block288 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩,⟨29,2,true⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block287 (.cons rankSevenRaisedFivePackedV2component_08Block286 (.nil)))
      40 90 0x134e010f18014d8003c804000518010d220102021fe0039106000544010b14010728010b0a0105000200060e0103020200061a01060601051e0182020204b004850082030a0006010102058803ea0082030209004d0101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block289 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,6,true⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block285 (.cons rankSevenRaisedFivePackedV2component_08Block284 (.nil)))
      23 78 0x2020ba40a990600080c0111cb09ee008206000606011326010c2201051001040002020505000d1801030100050c010c1801050c010d10010202050300060c0182020203020206002c0101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block290 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,8,true⟩],53,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 52 0x302020300074901018964008203020208000a3601074a010301000a31011b3e01080401161601020203020205001a0101000100
      (by decide) ⟨26, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block291 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,8,true⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 85 0x100a010301000b0a010500020008160113c801bf0400071601083c018202020f9e0198070008110103020200050d0197790200060d0102020202018074008203020200030202100007020103020200450101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block292 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,8,true⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 75 0x20207a104d8008203020302040d0005280105000302020205070006130182030204000202030800051c010b36010804010506010302030204000f25011518010302020300140101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block293 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,8,true⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      39 91 0x91801cf04dc00820500060a010302050300064d018202020500000002020ee602a70d0006180108060103010005010102d7019c0400060e010202020201f6019500820302020003020211000702010302020204004b0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block294 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,8,true⟩,⟨31,1,false⟩],33,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      37 57 0x60601053801820100062e01080c01030202000808010614010200030202050007020103020202020203070013140102020200350101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block295 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,8,true⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block294 (.cons rankSevenRaisedFivePackedV2component_08Block293 (.cons rankSevenRaisedFivePackedV2component_08Block292 (.cons rankSevenRaisedFivePackedV2component_08Block291 (.cons rankSevenRaisedFivePackedV2component_08Block290 (.nil))))))
      31 61 0x70a0182020203040011420102020400030203020500020b000702010301000d1e01050601090401030202000523011d200103020203001c0101000100
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV2component_08Block296 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,true⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block233 (.cons rankSevenRaisedFivePackedV2component_08Block232 (.cons rankSevenRaisedFivePackedV2component_08Block252 (.cons rankSevenRaisedFivePackedV2component_08Block251 (.nil)))))
      18 104 0x100072201061c010901010604010528010401000501010a58010a260102022f901e90008208001146018202020202050600073201071001050401030205000400081001020201e401d000820000020203020200030204130005040102020503001a0101000100
      (by decide) ⟨14, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV2component_08Block297 : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,false⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV2component_08Block296 (.cons rankSevenRaisedFivePackedV2component_08Block289 (.cons rankSevenRaisedFivePackedV2component_08Block288 (.cons rankSevenRaisedFivePackedV2component_08Block295 (.nil)))))
      11 51 0x2020202000500062a01051a010fce0ddb0082020218900dc200820e0009010105040102020400000500050401030203000400
      (by decide) ⟨14, rfl⟩ (by decide +kernel)
end

theorem rankSevenRaisedFivePackedV2component_08_closed : (⟨[⟨3,2,true⟩,⟨5,2,false⟩,⟨17,4,false⟩],29,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankSevenRaisedFivePackedV2component_08Block297

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem proofOfStep : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  change rawFangClosedBelow [(3,2,true),(5,2,false),(17,4,false)] 29 4 (10^21)
  exact box_closedBelow_iff_raw.mp rankSevenRaisedFivePackedV2component_08_closed

end FangRankSevenLeaf99CCFD3581FC6FE0

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  FangRankSevenLeaf99CCFD3581FC6FE0.proofOfStep
