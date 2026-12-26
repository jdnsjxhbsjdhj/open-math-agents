import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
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

namespace FangRankSevenLeaf9DD2AC5BB457E307

open FangRankSevenShared642359D6EA855807.OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block0 : (⟨[⟨3,4,true⟩,⟨5,1,true⟩,⟨29,2,true⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 32 0x601011544011316010614010d16010704010400020202020600110101000100
      (by decide) ⟨16, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block1 : (⟨[⟨3,4,true⟩,⟨5,1,true⟩,⟨29,6,true⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 34 0x60101142601161c010e18010c10010e120102020400020202020800130101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block2 : (⟨[⟨3,4,true⟩,⟨5,1,true⟩,⟨29,4,true⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 35 0x60101142601181c01153001051a010d16010704010400020202020600130101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block3 : (⟨[⟨3,4,true⟩,⟨5,1,true⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 70 0x601010f4001051201010200810000000008000e3a01083801093401071c01080101081c01010600810400081401060e010202020005010105040102020403000a0101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block4 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨73,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 115 0x202018c6d05000a64017308260e606a0e3550640c0c0802025018020102141500091a017d0100063301786e00820202766c00820a001a460108130179020100000202746c008202020080020206120005090171020100000106008109000f0101081001070401020002020500020203000a00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block5 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block4 (.nil))
      19 120 0x60601063901040100087d01077501700100050d010714016d68008202026b6800820a0012440101d5320135290d1f110622044003040e100005270107000106008100006d0201000002026a670082020200800202061a000b220102020303000704010201000508010202030002020507000c0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block6 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨71,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 108 0x20202937a008207000672010c0801092301a902160720127b094747024404010c05020000020201a17c00821a00080e01019902010000020200800a00063d01018c7a008205001701010f2201061c01071201020600020206000000000a0005080102020200020203000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block7 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block6 (.nil))
      15 71 0x20200030008620107740101b47403001a35010198700300161801786b0082020206000a1401050100051001020205030007040102000202030500120101050401020204000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block8 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 142 0x2026d6900820600062701103a01010100164601084a016f01000e6601008002000862016d022405074f1132030a3b060a05020000001200115d0102020200065301062d012b0363472542051830180501060a15292302121300051101070000006b020107000a200102020600010600810000020200800202060002020615000801010002020300020202000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block9 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block8 (.nil))
      18 139 0x62d0101826f0300054f010001830300063f017f70008202027c6f00820a001256010000561c2513160e5d12482301010c0f00072c010106008100007f07000613017a6e00820400080d017502010000020200800202060000000010000d3c0102020303000504010b1c010714010201000510010103008102020200020205000202030f000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block10 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block9 (.nil))
      22 176 0x60601066601040100085601074e0101a974008205000a019b0134370182303d2b28253b1e36250c0e000b1f010193020104000545018e7600820202018a7400820b001a7c010924018d024435280b252f143319010a05018b02030000020201887400821b00082601010600810183021c22162f61080f0c0802020805072f0301021205020000020200800202060002020202062b001601010810010704010200020205000202030900060101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block11 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨67,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      11 95 0x5250107510101a7020e013d061f3d0c332e02440202010e0501a30203000002021b000c4a0110540112240107000202070500073001020201a104010007000516010a0a010202060004000608010080020206000202060900100101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block12 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨67,1,false⟩,⟨73,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block11 (.nil))
      16 205 0x202066b145a0901bb0307152135020c1000060a010600810300075f01db02010004000504010d01bf010601840105018001570205356b11040203122d0402030e00000003018a060706650c0c12240a090c000000084d055d051d6b4703031c200f250e32000c1a010401000608010105008102020707000b5e0101b3020005080101b20402000002020800063301353518065912543c300501010c00000002020700000001a702091d2b113311042a4c4402030c0501a30203002c000d0601020202020605001c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block13 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨67,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 100 0x2020200073401b101000677010a7901084301164101054301af02122a023e0401830408182004340c0a0201100502000002021a000832010185020104001201010a0e0101a90201000500050e0106060102020600020200800202060b00140101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block14 : (⟨[⟨3,4,true⟩,⟨5,8,false⟩,⟨41,2,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 87 0x20202ce018000820202020b000e49010d3301070002020700010508000a370101bd0201000500051701080b0100000200050e010606010202060002020080020206000106008110002301010002020300020202000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block15 : (⟨[⟨3,4,true⟩,⟨5,6,false⟩,⟨41,2,false⟩,⟨67,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block14 (.cons rankSevenRaisedFivePackedV4component_13Block13 (.nil)))
      19 78 0x20202020400092d01a1020103000a1f0101eb0241571e600c7112043e0501070c0501e902030016000704010601000d040102020703000d110101bd020104001101010002020300020202000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block16 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨67,1,false⟩,⟨71,2,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 101 0x20205d3018400820202020b0005760105cd0403000522010b0801082a0107390101d3020006160101ca018600820600080e0101bb02010000020200800202060d000536010600020201a1018400820a001f01010002020300020202000202020202000f00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block17 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨67,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block10 (.cons rankSevenRaisedFivePackedV4component_13Block15 (.cons rankSevenRaisedFivePackedV4component_13Block12 (.nil))))
      20 173 0x67701057b01074d0102020700244e143f01ab1b0c020203032e12220601101600061f01122302800d1f275a152101020c0d000801010a1d018b0100050801028a040204001c69015a54008202020600065901008002020400083f01210e50241d0e27490a1a351221040e000000132363095c12060a1f3c1b510c1f00060101050401020207030005110157020100040005040102020603000801010508010202020002020300000000000c00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block18 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩],69,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block7 (.cons rankSevenRaisedFivePackedV4component_13Block5 (.nil)))
      17 83 0x20202020300010208000540010750010c14017a670200061e0102020000000006000f1c01027866008202020500010600810000000002020314000704010200020203050005040102020403000a0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block19 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 95 0x202716e00820600062001202e010632010a1601073a01055601123a01063001050c01091e01020206030007140100800202060002020600000b00072201020203030007040102000202030001060081020203000202051100060101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block20 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 112 0x202020203000202080006320173300d2b406005018d79030a0000001e470b6e411701130c2f0a1901010e1e000919017f01001a2301080b017d02010004000937010c35010d1501052d017b0401000002020080020206000d0006060102020600020206070010010100020203000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block21 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block20 (.nil))
      16 108 0x202018272008207000638010d6501010100287301060101052f0185021843065b01bc135001080c000632010634010e3c01081c0101810230302204031b280b0c0430010c050200000202008002020600020202020621001001010002020304000b04010200020203000600
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block22 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 171 0x62f0101a1790300056b010001a302010500055a019d7b0082020201977900820b0012018d016c1c030c3904630e3f1b01010246021d050312001400070601095101019b026d16093f0510270a03090c2e0302110007250101967800820202008009000524018d021629090e35061c3b402308010f010e05020000020200800202060002020202060001060081270011010100020203040007040102010005080102020300020205000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block23 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨83,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 175 0x20201e1040005018e010200020009018a01bb02010300057501b50181008205000a2b0101a77f008205001c01a6010a68010700041c25192348020d030290150b04010e12000b610101b1022b2501152502760c0802020e1c061801100501ad170006260101ab7f00820500081f0101a102020440281d2e1a28204402030c05019d0203001600050e0106060102020600020200800202060b001a0101081001070401020002020500020203000a00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block24 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 76 0xc2c011c260e08056b3712063011080c0d00090101052f01d104010300172f010d19010199020005080101980402000002020080020206000e000606010202060002020607001a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block25 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block24 (.nil))
      17 132 0x2020200072f01134b033b0a5a0b0402481d0105010110100006019b01060081000001df0700066201de01001762019f023c1005753709053d0e020a05019d02031200296701081f01db010005080101da04020400072c010d260101d827180106262201810d030a0d00071801019d0201000500070601020202020605001e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block26 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨61,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 118 0x202020005018b01e9010006018b010c710101a502313160302f121109632309100c010e05020015000553011801010c2d010700010600810000000001e10210221022161f30200b03021f01110e0501df020321000f1c01090e01019f020100000202008002020600020202020613001c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block27 : (⟨[⟨3,4,true⟩,⟨5,8,false⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 87 0x2025551008202020589018d008202020211000b47010b3f010711010b49010501010200800300071a0100000001e1020107000f1901080b01063e0100800202060002020202060b003001010002020300020202000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block28 : (⟨[⟨3,4,true⟩,⟨5,6,false⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block27 (.cons rankSevenRaisedFivePackedV4component_13Block26 (.nil)))
      27 151 0x202020204000712010601c801f1040103000b3101e102092d064e290b353b1b76020c0b020e0502dd0242161227780e071b0e3c180c37120e05040027000504010541019501000835010701000a73018302450c0e0413434d060217090e02010e0502810203000002021a00071801ef02010004000c0601050c01060001a702010000020202020c002f01010002020300020202000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block29 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block28 (.cons rankSevenRaisedFivePackedV4component_13Block25 (.nil)))
      20 169 0x20202000601df010a1e01051c018001000901c301af040103000e1d01052701bf010005080102be0402000500070401060002020400055e0106008103000b6a01ff040100001507010501b1042a0603042f190c13000551010700071628160e2134144402221c080101010101120000001f0501aa070d1d180402062a1701010e2800060101090801010500810202070700131a0101ef040104001301010002020300020202000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block30 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block23 (.cons rankSevenRaisedFivePackedV4component_13Block22 (.cons rankSevenRaisedFivePackedV4component_13Block21 (.cons rankSevenRaisedFivePackedV4component_13Block19 (.nil)))))
      22 102 0x2025a5600820600141001050101020402000b2c010401000849010741017a7000820202786e008202027a6f00820011000c2d0102796f0082770201000002020080020206000106008116000701010810010704010200020205000202030900140101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block31 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,false⟩,⟨61,1,false⟩,⟨71,2,true⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 127 0x202020203000c093c1d0e082341083c070201020e00000002170b4a035e090e163711010c2500070e010105008102020707000941017d0100061901020206030007130107000106008100006b09000e28011e4739040d018e050e42350b0f01010e100009150161020100040005040102020603000e010100020203000500
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block32 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block31 (.nil))
      25 96 0x50e01850193008205000670010b08010a2401af010006160101f8019500820600090e018102010000020200800202060c000536010600020201d2019300820a001f0101000202030400070a0106040102010005080102020300020205000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block33 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 159 0x50a01071401097b010500810300096d0109019a010189020005080101880402000500050e01020202000d290129270248100405063a230f03010e00000011000638017102010300054e01074a0100801a0180500138120a132406530908020e00000000160005040102020700010400810202070b000725016902192707290c0402040229021706010e0567020300160005040102020603000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block34 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 97 0xf018e0105040102020700281e09132d3902060619171601020e13000972010299020005080102980402000500233b0101bb020005080101ba0402000500050c010c16010a0a010202060004000608010080020206000202060900200101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block35 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨61,2,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 119 0x501010204000300082f012b35222c01ae1f44063c0a02010c0e00070e01070100090101050801af0100182401070100074801020201c304010007001306010202020206002202300a0b4708056c0d3b120c660b0210000000195f012c400c7702247b070d0c2700090d01019d02010400250101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block36 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨61,1,false⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,1⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 132 0x2021f3201843d5403201804020706590b0101101400097101057301123a01f1040100000195462c102a15570106163d1001020e15000513011860011d07019f0748181002010c0e000d0101053a01eb040100001a01195507018801192c0102010c13000a1601020700020202020708000c01010002d1020000020202d0040200000e00
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block37 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block36 (.cons rankSevenRaisedFivePackedV4component_13Block35 (.cons rankSevenRaisedFivePackedV4component_13Block34 (.nil))))
      30 94 0x2020200101d01070100061d01070100111d010000000004870600050801048604020005000504010b20010500810300050801ab0401000400142501c3010005080101c20402000500130601020202020600010600810a00370101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block38 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 145 0xa5001060000003315097052300d0b181206221a060502100000000019000751012716060e1c3b3957483c0204061e141006011213000d780102b30201000500183f01a60719103b0155103b2a07070c0000000202070001060081000001c50201001f00050801080e01060601020206000202008002020600019f0206137d3a170f1f0601020a05021c00230101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block39 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨61,2,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 62 0x2020200071d01cf021839150b40402d4a361c0a350c0502cb02030015000c0601050c01060001d10201000008000701010201a502010500250101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block40 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],83,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block39 (.cons rankSevenRaisedFivePackedV4component_13Block38 (.nil)))
      27 124 0x20209df040108000a150104e9020005080104e80402000500050401084901080401020207030011680102f7021b0d3b5e020d20062a1e02110c0502f502031500090c01c902010004000c0601050c01060001cf0201000008000701010201a5023b470b5226011c6708151f1503010e05021500330101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block41 : (⟨[⟨3,4,true⟩,⟨5,8,true⟩,⟨41,2,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],97,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 71 0x20202020400061901120101052601081a01052a01082701b5020103000c2101101b01060101050801080e01060601020206000202008002020600019f020110002b0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block42 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block33 (.cons rankSevenRaisedFivePackedV4component_13Block37 (.cons rankSevenRaisedFivePackedV4component_13Block40 (.cons rankSevenRaisedFivePackedV4component_13Block41 (.nil)))))
      15 167 0x2025d54008202021299019a00820e00062e01080801062801008002000b2401151c010b0193010d018f010515010b018101018f5f00820202070006700107010105040102020700791c1554231d0202020d142502220201100000006901133208333501180405020c2500071801644d2635010a2104041559071d0c04031011000a01010512010195020100050005040102020600000000070005080102020200020203000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block43 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block18 (.cons rankSevenRaisedFivePackedV4component_13Block17 (.cons rankSevenRaisedFivePackedV4component_13Block16 (.nil))))
      18 76 0x5010102030200093a01070a01051301070002020705000520016b0100060f01080d015d020100040005040102020603000a0101070c01020100050801020203000202050700080101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block44 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 103 0x202018004000547010183730300146c017d7300820202766f08000c24017a73008204000d26010510017a720082020200800202060002020202061100080101050c01071201071601726f008204000604010201000508010202030002020507000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block45 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block44 (.nil))
      18 150 0x20201af7f0082020201b07d00820e000e01af01050100074a01050002020192770082020202000d000f4101018f02000e5b010655017f7700820400155501053901018e7600820500082801441b0421023c6c09046205020c0d00052c010700010600810000018902010000020200800202060002020202061b00060101091801020203030007040102000202030500080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block46 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,false⟩,⟨59,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 142 0x2020200087101060100055501059f02000655010601000b5101361206592204370f470e0b0d0c0d000c01ab01ab0100060801aa0402000002020297019400820d00071a01063a01083801fd0100113801092a011b6b2c0c580f5c17074b03180c010e0f00050801070100074c0101ad04010000020200800a000a06010202020206050030010100020203000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block47 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨59,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block46 (.nil))
      22 99 0x20207a8019500820202020b000b4a010d4201c902010000020201fa019700820d00091e019302160368252f0503261a40040448010e05020014000b0e01060801008002020600020201b6019500820e00210101000202030400050401020202000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block48 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨59,2,true⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block45 (.cons rankSevenRaisedFivePackedV4component_13Block47 (.nil)))
      16 151 0x2020200065c01082f010c026a2f0b24071a11490a00000d000721016d020c2702332b4d281d130301020c05021100051301070f010700000065020100080005040102020603000901010b2c0108240184018c03000508018f018903000d3401020000000002020308000c280107200101dc01860082020201fe01830082020203110007040102000202050002020309000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block49 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨59,2,true⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 281 0x202070300065b01a9022f473c011702082e050f081e04010101100501a7021203204922250d1f021a1806010302011005042a000a018a016e27153b19252d142820040b000501b00125162c091c3508040225153101010e0f000810010500810202070600094701019b021c27380c02181a1404010a050197021801042b194a18040d050a05019502050000020226000826010311018c1301513d2426262c0303010e10000973017d01000c260101a6120913363a51281428392012250e100007230100007102010006000504010202060012284d04080e2d03481a0a010c000000020207000e5b011026032202020d104e01010e00000018363e2864040f0313200f4e02060a01103b000d10016502010300170101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block50 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨59,2,true⟩,⟨67,1,false⟩],97,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 178 0x50101020080000000000700050c01d30100050c010501a401038d04010400054b01db01a30082000007000a4701010189341813406118060604271c190a01010112140005140110060b3f21476c660501222f1b010e0f000c010105200102ed0401000500172801053101db04010004000508010e0e0106080100800202060002020700000001ad020000020201ac0402000001a5024f01445c0127092402221e2504010e0501a3020330002d0101000100
      (by decide) ⟨48, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block51 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block49 (.cons rankSevenRaisedFivePackedV4component_13Block50 (.nil)))
      22 121 0x20207cb01a50082020202000c00060183010c1a0104a10200061a0102a901a7008206000712010644019b04010004000b0e0108490106410101ea01a400820600110101172f011bf502000508011bf404020000020206000202008002020611000c01010b0e01020203030005080102020200020203000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block52 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨59,2,true⟩,⟨61,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 229 0x202020008018d0149484702475906062b0f02133f060102100000000015000a3301c7010005080101c60402000002020800085001126b041a0513710b01010b040237350333011200000000170006400199022d3f390e170c0d1e080f1e0903010e05019702020182020c2d06041314101e0d080301011005042900091a010504010202070300053a010189020100000600083c017702010300081d01730203011141166c0d17010b061220050e05710203000002020202061c000928010202008002020600020206006f020e0a171920071415330201020c056d02031f001b0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block53 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨59,2,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 81 0xb3901000687030005080106860402000500172801053d01c10401000400103b010f250101e7020300050a01e6040200000000020201d90401000002021100140801020200800202060700360101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block54 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,false⟩,⟨59,2,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block52 (.nil))
      16 137 0x2020202030500051601122875124a020203323332070c000542010f7b0105430197040103000d57010d4b01014d0d180c170818410a190d0c00000f00103f0185020000020202840402000000000e312a0435554d25123623070b010e1d0006010109040102020703000601010b180101df0401000500050401020206030008010100020203000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block55 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨59,2,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block54 (.cons rankSevenRaisedFivePackedV4component_13Block53 (.nil)))
      21 156 0x202079001bb00820202020014830e00050801148204020400054701e701bd00820500081201057901f70401000400050e010606010508010200800202060002e50248082966011b6431070808010c0502e102031c00054c01c801bb03000652011f4e01072001083a010b990200060c010000020207cd040100000a0008010102de01ba008206001701010002020304000704010200020203000600
      (by decide) ⟨31, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block56 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩],61,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block43 (.cons rankSevenRaisedFivePackedV4component_13Block42 (.cons rankSevenRaisedFivePackedV4component_13Block32 (.cons rankSevenRaisedFivePackedV4component_13Block30 (.cons rankSevenRaisedFivePackedV4component_13Block29 (.nil))))))
      22 93 0x2026859008202020202030b00050e01020202020605000735010080020007010105040102020700391a29602f124714352015020c11000b2b0165020100040005040102020603000801010508010202020002020307000c0101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block57 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 147 0x202019f7f05000501a001b0018203000d019f0108018101a6018203000801870101937c0300103c010a2e01018501820082060013340105120101a001800082020200800a0006060102020600020200800202060b000c0101050c01071a01071e010186770082020201937d0a00111b0107130101897c008205000604010201000508010202030002020507000c0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block58 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,2,true⟩],89,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block57 (.nil))
      20 202 0x20201d9019006000528018d018e008205000e01f3010501000768010500020201ce018700820a00065c0101b0018400820600097e01c702190927017c527a2c160410090c050211000f54010b46010191018700820600197b0105240101c5018500820600071201055f0101bb0401000500050e01060601020206000202008002020600018d02241f200f051911410830070f02010e05018b0203019931123f051a11011402020c05018902053500110101071601020203030007040102000202030500060101000100
      (by decide) ⟨44, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block59 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨53,2,true⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 129 0x202020006270105cb020005080105ca02000801850104a701ad00820600061601071c01000000020203f5040109000f29010b1b0107000000028706000642018604020004000514010906010f2c010106008101c70600060d01c60402000001bd070005080101bc04020000020202020600020200800202061300360101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block60 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨53,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block59 (.nil))
      20 160 0x202088601af00820202020b00082f0105018a01079304010400055c01b601b00082050008150104d1020005080104d00402000500050e0106060105080102008002020600029d021c191b306d022f190f39281808010e05029b021c07153d0b3f0108192501444b020e050400000202028a01af008238001701010f2101020215e3040005080115e20402000002020609000601010002020300020202000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block61 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block60 (.nil))
      17 141 0x20202000601a101082501063a01018b023c031c202402250a160322030c050189020315000b11010600817d020100000800084701010500810202070700053f016f0221081f051b18101f111701010c056d0208010a1a0910022f190c0b1701010e056b0205000002020202062c00052201008002020600020206090016010105080102020200020203000800
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block62 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,2,true⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 180 0x20202d601b5008202020a000601c3011257140220190e10080b240c0439352410010101140000001e600c2a090361094a4312040c25000601010504010202070300096c0101c10217212f030618420802023513180602020102120501bf0203000002021f000b0801090d01750201000002020080020206006f0221030e3a2b2921033d0b22030c056d02120c4011032a29150421260b01010e05043000190101070c0102010005080102020300020205000800
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block63 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨53,2,true⟩,⟨67,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 187 0x601810101a7022a3f262217070402020442090f0604010101120501a302031b00051a010716010700010600810600054601930201000400050401055c010728213f0d0b08020203222321030110000000140537080e142321010b570606010e000000053527101f3a4a26082e000932010105008102020707000722017f01000a0b017902010000020207000618010c35010e1f017702171e10350309030401083f010c0502000002020080020206000202061e00180101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block64 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨53,2,true⟩,⟨67,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 105 0xb410105018f0109f904010400092b01115f0107010005740103810200050801038004020005001042010f2c010106008102850600061501840402000001f5020800052801f4040200000202070014080102020080020206000000020201cb04011000390101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block65 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨53,2,true⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block64 (.nil))
      19 155 0x20207dd01c40082080006710102f101c00082060008150110ab020005080110aa04020400092001057c01060100081201063401b3040103000538018002020600020202dc01c40b000c60011a5601020100050b010000000028f1060005190128f00414b9020100020214b804040e00050701e701000508010de60402000006000501010205c001c3008207001101010002020300020202000900
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block66 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,2,true⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block65 (.cons rankSevenRaisedFivePackedV4component_13Block63 (.nil)))
      16 137 0x202020203002e012a020b23720b2c5e040603010e000017000504010a5c010d2601fb040100000500086301082e01010600810400080101053b01e70401000073085f1e17580248080000000012000a0a010523010700020207000007000b210101dd020005080101dc040200000202020206000202060f000a010105080102020200020203000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block67 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨53,2,true⟩,⟨61,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 162 0x2522141d150c0e0a020d530b01010e0000001d0c133076105b16210d16122d0a0e21000910010105008102020707000d3801019b04030005100105360106008101930201000002020b000c6001106a010e3a01018f021c031b09030924100402020d231304021005018b0203070b03012809121c18181818010e0501890205002d000516010a0a010202060004000608010080020206000202060900160101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block68 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨53,2,true⟩,⟨61,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block67 (.nil))
      17 192 0x2020200066d01038b040104000c018d01000002e10400063e01e0040200000301150101be251407062004031200067f0120080b4d0239060402252d090d050e0f000a0101061b01c30100060801c20402000536010b770105040102020703000c3a01db02065c021c43080e211321030501010e05021300054301073f0107004c1e080e05641e182e3e24130c0f000b310101b9026f232e180d160a02191806040248180402050101140501b50203001e000504010202060300120101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block69 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨53,2,true⟩,⟨61,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 116 0xf61010e4b010527015d6f14052532651047250a0b000b01820103a1020005080103a0020006410107010007450100000200050801f901000641011308010a2b019f0202000516019e040203000a160101060081000002020285040100000202008012000a060102020202060500360101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block70 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,2,true⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block68 (.cons rankSevenRaisedFivePackedV4component_13Block69 (.nil)))
      15 158 0x20206df01e50082080007019201e201d30082099707000508010996040204000953010b4b01058e01e5008200000800184d0108df020005080108de0402000500053e0105aa01e4008206000c220100800202060002070007390106df02000a3901103f0106350101060081000004e5020900050a01e404020300070e01d3040100000500080c01048f0401040005010105080102020200020203000800
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block71 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,2,true⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 158 0x202020202fa01da0082020217d601f4008212000701cb01061f010007a7030005080107a602000c4b01086a010080020007019a01b704010004000e58010b4201070100051b01000001b3040005080101b2040204000a23010106008101a1020d1a45021f22421f040c180d0c05019d0203001a00050e0106060102020600020200800202060b002c0101070c0102010005080102020300020205000800
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block72 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,4,true⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 125 0x54d01940082020200800202060001dd0201001000050601060002000539018e6d008204000a0101122f0165540082020203000800073301e5018d030005320102018666008200000009000508011036010c2a0101987a03000c1501060f01018777008202020200020203000202020205000202051600260101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block73 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,4,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block72 (.nil))
      22 97 0x901010201000d01010638019f66008204000652010500020201d8019b008204910c00060e0100800200050c01c3020100040005060106000202020206000521010191770082050019010105080102020200020203070006010100020204000500
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block74 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨53,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block73 (.cons rankSevenRaisedFivePackedV4component_13Block71 (.cons rankSevenRaisedFivePackedV4component_13Block70 (.cons rankSevenRaisedFivePackedV4component_13Block66 (.cons rankSevenRaisedFivePackedV4component_13Block62 (.cons rankSevenRaisedFivePackedV4component_13Block61 (.cons rankSevenRaisedFivePackedV4component_13Block58 (.nil))))))))
      23 102 0x20202c301a200820202020205e2019f008212000c1a0105010102010600810500070101103e01072a010290019a0400050801fb0197008205000a1a0102020080020206000000000b00090c0102020200020205000202030b001a0101050401020204000400
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block75 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 114 0x202029b019b00820800063e0101bb018c04000c48010e660101c7019b00820600177c01051a0101da019700820202028a019800820e000a24010c1e01010600810000020201bd0401000d000b0801008002000a0601020202020605001e0101081001070401020002020400020203000a00
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block76 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,false⟩,⟨47,2,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 111 0x202020201f5019c00820202038101a00082120007290109040102020703000a018101db010005080102da0402000500182b01d50100062b01d40402000400050801080e0106060102020600020200800202060001a9020000020201a8040217002701010002020400020203000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block77 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block75 (.nil))
      19 133 0x20201ca040007018401b8019b03000a01a001177401aa01870300052801e8019403001d28019e01840300052801d001920300152801071c01018301800400052401a4018f00820202020800073a01050100092a010508018800820202018d018700820b000c1201010600810005000d0c0102020400020203000202020b00160101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block78 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block77 (.cons rankSevenRaisedFivePackedV4component_13Block76 (.nil)))
      24 158 0x202029401a200820202069d01ad00821000082701074301060081710201060009620117018c010501000b7c010500020203a301a300820a0006700101df019500820600082201038302481c2a19018c041f10511c061904010e0502ff0203001900050e0106060102020600020200800202060001e302010000020201d701a200821a001501010814010b04010200020204000202030900080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block79 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block78 (.nil))
      20 98 0x20202be01ae00820202128c01ba008210000e5c010202625c00820600080d017b020103000a1d0173026c03230d17130a0e1629150803020e05020000020200800202061c001201010d100102020200020205000202040002020300000000001400
      (by decide) ⟨40, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block80 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨47,2,true⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 148 0x31025270a012006091825035d0d0e000000020d1038134a160e251032060c1f00080c010600810300084701019702000666019604020300082101018f0204401610050f440d0202093f180804011005018b0203000002021d000c4b011049011225010700020207000000018b0a00050801018a0402000002020080020206000e00060601020206000202060700120101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block81 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨47,2,true⟩,⟨73,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 135 0x506010e350109150103810200050801038002000677010701000a5001df0100065001130801093a013c022a38544c41184b01200402070e00000021710e790b5e1e1f111e06010c1f000b41010202028f04010600061501051b01f90100061b01f804020005130100800202060002020202060001e1020000020201e004021700330101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block82 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,false⟩,⟨47,2,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block80 (.nil))
      15 130 0x202020203000202080008080106390100800202060001970800064e016f6900820202018d7500820b00070101136b01082701290b1a185814062e3104020190120e000c2a01d10100072a0107260107003a650223361f160a127f050e06010e110009160101b3020100050005040102020603000c01010002020400020203000900
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block83 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block82 (.cons rankSevenRaisedFivePackedV4component_13Block81 (.nil)))
      19 125 0x202088701e000820800075601ba01c60082050007120105380107b704010400066d010c060106400103c401e000820007002257010202ae01b40082020225f001dd0082000002020614000919010202000005e1060005080105e004020000020200800202060d00120101081001070401020002020400020203000a00
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block84 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨71,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 162 0x20202cc01cc008202020202020d00051a0101a36c00820202000002ef0b00060801ee04020004000b6d010c65010106008101a5020192231632301719012e1c04050c0501a318000c33011e145f422f660f18330a01020c0d000733010197020802474f12044a10120301010c0501950203001600050e0106060102020600020200800202060b002201010b1001020100050c010202040002020300020205000c00
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block85 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨47,2,true⟩,⟨67,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 123 0x52501084301ad02092405391d400a020642180903010e0501a702030017000906010a68012a0e51071f0b71211521450501010e00001100073201018302010400130101103c010504010202070300073001020201a504010007000516010a0a010202060004000608010080020206000202060900120101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block86 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨47,2,true⟩,⟨67,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block85 (.nil))
      16 208 0x202000004950600061101940402000400057501048b0200051101048a02000801c80103dd020005080103dc040204000522010206020007240107010008018201080101077201029704010400054e01064a010d5343018014020b2a01230603060301101100064d010a4901060081000400084b01e302452905110b14240f071e400105020e0501df02030017000504010202060004074306013f070d79030c5f49010e00000000170005040102020700010500810202070b0007120101b9020000020201b804020b00130101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block87 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨47,2,true⟩,⟨67,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 107 0xa018101147901000002020393040108000b1501e30100062f01e20100123c015d0a620e5905011d2802180d0c0d00074a0102b30200060d01b20100050d019d0100062b019c04020004000b0e010d08010200800202060002850200000202028404021200370101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block88 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨47,2,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block87 (.nil))
      25 158 0x20207c9028400820800073e01d901d800820500185f0107eb0283008206001701ac01053901029b01bc008202022eaf0280008234a9100005390134a8041a9f02010002021a940404000f000508010e0e0107080180020206000202000005cf020000020205ce0402000017750e386511550401020a0000000025000504010202070300102401e1040103001d0101000202040002020300020202000d00
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block89 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block88 (.cons rankSevenRaisedFivePackedV4component_13Block86 (.nil)))
      20 96 0x2020202030500081101064401080801064e0100800202060001b9020900053c010184720082020201aa7e00820c001501010b20010202020006140105910401000500050401020206000000000700090c010202020002020400020203000c00
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block90 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 91 0x202020012180101fb01c5008206000d6b010514010301000914010c910200061c010c0801020200800202060001fb02010000020201a07e0082020201e2018b00821d00190101071201080c010202020002020400020203000c00
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block91 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,false⟩,⟨47,2,false⟩,⟨59,2,true⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 129 0x202020201da018200820a000d62010c1a010a3201bb01000b3201055001151e330919012b4130043702591101011011000f018801028902000e3a010c340156476d1915031312223d1d020c0d00050c010700010600810600064e0101b304010005000b080100800202060002020202060b003001010002020400020203000900
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block92 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨47,2,true⟩,⟨53,2,true⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 111 0xc190106b3020005080106b2040204000c160106360104a70401000500173e0151210f183832231b522512010c0d00090101053e019304010004000508010b0e010f2601050e01cd04010000010600810000020201c3040100000202020206000202008002020620003a0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block93 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨47,1,false⟩],55,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block90 (.cons rankSevenRaisedFivePackedV4component_13Block89 (.cons rankSevenRaisedFivePackedV4component_13Block84 (.cons rankSevenRaisedFivePackedV4component_13Block83 (.cons rankSevenRaisedFivePackedV4component_13Block79 (.cons rankSevenRaisedFivePackedV4component_13Block91 (.nil)))))))
      30 89 0x55601c001f600820202359202dd0b000d3001106601075a0102cb01b70082020223e301c600820e000e3a0102027461008206000d01010201001701010b1001020100050c0102020400020203000202050b00140101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block94 : (⟨[⟨3,4,true⟩,⟨5,6,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 69 0x20201b3019700820800063c013a5a010901010201a70201050011010105120100800200080e0106060102020600020200800202060b001201010002020300020202000900
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block95 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block94 (.nil))
      16 88 0x202020006019301050601133b01019f0231301e052b110714013b08020c05019d02031500050101114c010c2e010d2c010f0c0100800202060006000606010202060002020607000e010109080102020300020202000800
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block96 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block95 (.nil))
      17 95 0x60801054a01a401950300094a01aa019700820202008002020600020202020612000701011a36010a08010199019100820600061601019e01940082000700050c010c1801080c010103008102020300020202000202050f00100101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block97 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨107,1,false⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 142 0x20202de01ab0082020201cb019400820202039101ab008218000a01960105010102038201ae0082000002020b00101201008002000b0e01073601020200800202060001bd020100002a2e4168012f180c1201181d36010e1d00053a01070001060081000001b3020100000202020206130024010100020203040007040102010005080102020300020205000800
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block98 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨103,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 95 0x1a0180010a45010287020300055701860402000400050c010c4d01110a010a2d01052301070002020700000001c7020b00050a01c6040200000000020201bd0401000002020202060015000608010080020206000202060900260101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block99 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 106 0x2020202040004c1080005080104c0040200000600113e01fd062e0f0703201c5001a010030c0e0005090101050200065801050801b10100093401122e010a0e01dd04010000010500810000020201d104010012000d0601020202020600010600810a002f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block100 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 153 0x2020200070e0110019d019f024f14104b140430100415050b0b0301011005029b024e061b10592a0c061b0708010c05040027000d6c010906010750011e721b150927413618091a2401010e0000007903010a01877929013b0606170d180c01102400093b0101d30201000001c902010a0a601c142724142404050c0501c70203000002021f000c0801020200800202060700300101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block101 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block100 (.nil))
      29 113 0x202020204000b060107340113013013590205510a4e10030c0d0008018201d1024d050f25381f1576400202041a26040201021205021700062a0106010007240101ed0201000001e10201892020124503380805305b060c0501df020300001e0007010102010035010100020203000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block102 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block99 (.cons rankSevenRaisedFivePackedV4component_13Block98 (.nil)))
      26 169 0x2020202030500145e018901bf2111131211397b0903190c0e000501b40107005701830f2a29060f4b1c5e02030c10000a0199018d0241072c1f110113045f36040c02010e05028714000f4a010d3e0101cb0204130730280b3d01393e08110c0501c7020300000106008101c102270f4c0b453c0c0123180c010c0501bf020300000202340006380102020603002201010b1401008002020600020206090008010100020203000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block103 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block97 (.cons rankSevenRaisedFivePackedV4component_13Block96 (.nil)))
      26 139 0x20202000632010401000801950107018d0101ea01a404000508019c018c0082020201e901a40082000e000b730101f601a7008201db0201000b00050801080e010606010202060002020080020206000106008101ad0201000001a5020a260a75341d1a0424180c010c0501a302032b001b010108100107040102000202050002020309000a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block104 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨101,2,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 136 0x20200030005760104cb04010400092301100185019d0202000572019c04020004001070010f5a0127545d230201ab080313202e090c0e0007530101d3020100000342035f06125a223812382e05020e00000002020700000001c70248011b0e180348300c04044008050e0501c502030000020239000c0801020200800202060700300101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block105 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block103 (.cons rankSevenRaisedFivePackedV4component_13Block102 (.cons rankSevenRaisedFivePackedV4component_13Block101 (.nil))))
      28 78 0x20203ec01af00820202020b00050c010a1c010d16019f02010004000b0801008002000a060102020202060500092e0101bf01af008206002501010002020304000f040102000202030000000800
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block106 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨97,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 88 0x177001174e011804019b01b81c15242a19060a0000000011000504010202070300054c0101e10200060d01e00402000001d5070005080101d404020000020208001c0c010608010080020206000202060900240101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block107 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨97,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 98 0x814010000000002020687040900166901c30100060801c2040203001a4a0101e702153146260a19230c300705010b010e0501e5025d0f0109170378090c032d09010f0e0501e30205000001d9020100310013060102020202060500360101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block108 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨97,1,true⟩],111,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 181 0x64b01222624122c03015f03065d0606070e000000581c4d0e053e041001045a020601012100055a01000100075601010600810400076501f50100060801f4040203001b60010500810300053a01ff0401000061433523040186420b01011303311b0901101700074d0138141901b707320f14106605020c0e00060101083801ef0401000400130601020202020600011b1f0b4178252e3148180d0c1300050801070100050b01020201c7040106002f0101000100
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block109 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block107 (.cons rankSevenRaisedFivePackedV4component_13Block106 (.nil)))
      18 139 0xc280106810200050f01068004020000000005cd0a0005080105cc04020005000516010a0a0102020600040006080100800202060002020600031c012a01870d2511301508080c180007300106171d48290602221e061e120c0a0201100006160122722547032a1b01100109510a081102101100070e010701000b1101020202b704010600150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block110 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨97,1,true⟩],109,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 169 0xd32010504010202070300074b0102d90201000500100185010f6f013023013e1801cf231d040b0a0000000a15232133421f07100c0c250b120601102000097a0101f102431d012a0130101b041503080d040e0501ef0203000046311901981b1e102017020a2500073f0101060081000001e30201000002020e001408010202008002020600052b0f6b1a01b515060b3705020c00000002020700000001bf02012300310101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block111 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨97,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 138 0x20202000613010df902000508010df802000936010d3001061f1c01e6685121251130011622010e100007650103a5020005080103a404020005000b0601060100062201950201000002830201c82f0e093b0c1c0b214602010c050281020300001d000701010201d502672e483d0e386038300107110c0501d302030000020202021c003f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block112 : (⟨[⟨3,4,true⟩,⟨5,8,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 90 0x20208e801b900820202020b00051a01080e0107a10201000500172101000002000508010b0e01091a0100800202060001f30201000001e502010000020202020600020201d101b9008220002f01010002020300020202000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block113 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block109 (.cons rankSevenRaisedFivePackedV4component_13Block108 (.cons rankSevenRaisedFivePackedV4component_13Block112 (.cons rankSevenRaisedFivePackedV4component_13Block111 (.cons rankSevenRaisedFivePackedV4component_13Block110 (.nil))))))
      13 153 0x20202000601ae0107f90200062901f80100062901087401061d01060401060100055e0107970200050801079604020400054d01800202060400167201050601030100054e010401000521010dbb02000a3a010186156024390105070b3312090c0e00073b01082801098102000002020980040200000d00050801ed040100000202060002020202060e001001010002020300020202000900
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block114 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block113 (.nil))
      16 184 0x5010102030200070b017701000613010c53017901000c3e0175021418080f053208010402212603010e057102030000145111242a0d461c06030d4241011101102800054701070000007102010700092b010b6401730254020f25061e0e041135130d040e02010102120502000019000a1701010100083b010202008002020600020206006f02160b02032305031815040a056d020a240c0511020324070107020c056b02052d000b010105080102020200020203000800
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block115 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨89,2,true⟩],115,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 133 0x20207005a0d1101800330481e0204292b090e0101100000180006480109019c0103cd020005080103cc0402000500104f010f39011001a22d0e222f0646244a12130c0e0005080107000200070a01a5040100000500050801910402000528011308010a120106008101df05000c0e0101cf02010000020200800202060d00340101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block116 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨89,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block115 (.nil))
      15 138 0x202049701cd00820800074601a601b200820000020268d70452bf020100020252bb0403170012760108d801cd00820600147c010701010204e1030005080104e00402000500053f0103c201d200820600120101061901071f01001685030005080116840402000500050e0106060102020600020200800202060b001201010002020300020202000900
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block117 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨89,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block116 (.nil))
      17 128 0x20201857000820202020a00051201030100051601070a0105160107000202070500073501018702010400081d0101850215133533380917120a3b02010c05018302030016000933010c31010e11017d0201000002020080020206000d00060601020206000202060700120101070c0102010005080102020300020205000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block118 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨83,2,true⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      13 167 0x253510036702261f1507080201010e11000a0101060186010944010a5d0101970211123204441a080904010a05019502031300082d0156080707019005030d6303120b030c03010201120000160005420101060081000001950201000002020e000c5501105301122f010700020207000000018b021e27010119060c0f2d180c010c0501890203000002020080020206002700060601020206000202060700120101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block119 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨83,2,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 143 0x70e010e32010d1201038102000612010701000a5101df0100065101130801093b01091c15240a043c557b120190010c00000012131f0452104e121002016506010e20000b4e010202028f04010600061501051b01f9010005080101f804020000020200800202060002020202060001e102018718521c0e1e270305082d030c050e0501df02032c00330101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block120 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨83,2,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block119 (.nil))
      14 111 0x20204b101e00082020202a201bf00820202659c01e000821800107201020209bf040005080109be0402000006000701010203f901e6008207001437010601000919010202000005e5020700052201e404020000020200800202060c00120101000202050002020300020202000d00
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block121 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block117 (.cons rankSevenRaisedFivePackedV4component_13Block114 (.cons rankSevenRaisedFivePackedV4component_13Block105 (.cons rankSevenRaisedFivePackedV4component_13Block104 (.nil)))))
      20 155 0x20203a001b40082020201f1019c0082020205cb01b400820019000b018c010000020206d3040100000a0008010102cd01b8008206000801011258012e3a2d0201062f175c1d10030c00000f00072d017102010000010600810000360e1f18011c103023132c135a1208180301120000000022000504010202070000006b02010900050101090c0102020200020205000202030b000c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block122 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 209 0x1cb020123281f460a0e1c430710030c0501c7020315000a6101072d100725042d03060605680c0d00077101260244021f390959080a05020c0d00090101056e01bf0401000001b7021408172116080e0d590204010c0501b50201292d14361a0e0c03451e070c05042800053401073001082a010a05086a2247430510033a410312090603011200000002020700000001a7020120000a3101018f0200052401018e0402000001060081018b02200a04160d152301021461070a0601011005020021000504010202060300160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block123 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 170 0x1bd02000c3d01161813250562400b0507060f03010e0f00056a0107007830431302019e0f04080c0009480101b30201000001ab020100000c000a6a01091d019f02061737080608646209020a05019d0203000014000926018702010300147401020202000d3b01af010005080101ae0402000500091e010e0e01081001060401008002020600020206000185025f0103020f0c03040104023001020e05018302032100150101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block124 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],91,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block123 (.cons rankSevenRaisedFivePackedV4component_13Block122 (.nil)))
      18 174 0x2c12020f321e02292516080201020e0000000013000908010105008104000531010a2f01d90100062f01d8040203000a019701070a01051f0107000202070500097c0101c3020005080101c2040204000a49010700000001c702023314051805043f042066070c0501c5026e03070538270811018f1410090c0501c102019103010e1d180203040b01ac04080404051005060040000c0601070c0101930201000002020202060b00200101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block125 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 133 0xc2f011e0e250708456612120402010c0d00093e01038b0200050801038a0402000500055d011247011c0306023d05060184010b060630021502101200090101050e01cf04010000010600810900050801b504010004000d0a01160c0100800200060401060002020700000002990a00060801980402000002020202060a00280101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block126 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨73,2,false⟩],169,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 106 0x103c01020207030009018a0103f10200061301f001000a130103010006510103a80200122c010700000002e70600060d01e60100050d01c90100060801c80402000400120601081301a90100060801a80402000400070601020202020600010600810a00350101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block127 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block125 (.nil))
      23 117 0x20200800400110a01174801050f01ab0100067a0107870200050d0107860402000005f7020900050c01f60402030008520105df04010000020208001c0c01060801008002020600020206002622030d030f2402462a65020c1700050901010600810400060c01020203c704010600250101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block128 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨73,1,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 92 0xb3001076f01039902000511010398040200050005290102f30200060801f2040203001a2601010500810400050801c904010004001406010202020600029f0700050801029e04020000020207000000029902011000350101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block129 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨73,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block128 (.nil))
      24 133 0x845010627010dbd02000508010dbc0200067901126a18103b212d0a045c06030c0d00070e010001000d6f0109b304010005001206010f3d01101826291b501e2e150c0c600e08020110110005090101050081040008220104d7020005080104d60402000002020202060b0005040102020703000b1101020203f104010600230101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block130 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],179,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 172 0xa01db0102020491040106000c1b010700000003c1060005080103c004020005000556010b4801f702210441052f2c39200c050a0502f5020e0c044006263f20022e0f020c0504000002d7021a0f20411f58171f0315010602010e0502d102033900074e011748011b041914013d4a6708360c0646020403100000004a1d2614336c11360641070302020e2300092c0102b30201000002020800140801020200800202060700380101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block131 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨73,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      41 127 0x70101050f0105dd04010400050701cb010005080104ca040300073b0103d3020300050a01d2040200055801020203a1040106000b2001ef0202181c2b1d023118281f020e487715051005020000170008010102b902041a01f00e0545210f1004043d0a020e0502b70203000002b3020100000202020224004f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block132 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block130 (.cons rankSevenRaisedFivePackedV4component_13Block131 (.nil)))
      20 123 0x202020204000559010523011cd3040100000ef50800051c010ef404020400132e010545010cd7040100000600053b0181040103000616011001010736010e300105110109e1020005080109e00200061101000007b7040005080107b604020000020208000c080102020080020206070024010100020203000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block133 : (⟨[⟨3,4,true⟩,⟨5,6,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block132 (.nil))
      24 79 0x55c018202020dd4028e00820202020c00050a010506010f1a0109f50201000007c10201000002020e0016080100800202060002020493028e00820e00250101000202030400050401020202000400
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block134 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block124 (.nil))
      19 158 0x5010102030200070e010e6c01075201e9040100002605171723391138032c11062412000f1c010254070b0f033117121520060c010e0f000b1601070100110101053b01af0100075101074d010080020207000a6a112f1e10250732215a1212010e1500050901010400810400071b01970100060801960402000002020202070a000b1c0101f3040100050005040102020603000c010100020203000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block135 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block134 (.cons rankSevenRaisedFivePackedV4component_13Block133 (.cons rankSevenRaisedFivePackedV4component_13Block127 (.cons rankSevenRaisedFivePackedV4component_13Block126 (.cons rankSevenRaisedFivePackedV4component_13Block129 (.nil))))))
      22 75 0x2020202030500051201040000000400084001072e010c2801090e0108bb0200060e0106340106d30401000500070601020202020605002001010002020304000704010200020203000600
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block136 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨71,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 125 0xc5501061733130b022a13160e4c1206060601100000000c2125062e12120c031f0e1e12030e0210250007650101060081000001c10225061706042a103c0c0602010c0501bf02031b000636010a0a01070c010d2001018f02032f1a1c0a0102021920020e0c0502000002020080020206000202061f00160101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block137 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨71,2,true⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block136 (.nil))
      23 154 0x2020202008000000800051901ef040103000c19010000029b04000650019a0402000400050401065601070100062b01f70100062b01f604020000105a20097807141b2b0c3518020f0a041016000d600101db020300051001da0402000400094101020201d704010600072b010d2501019b026703031f042402110c1e053d08050e0501970203001800070601020202020605002a0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block138 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block135 (.cons rankSevenRaisedFivePackedV4component_13Block121 (.cons rankSevenRaisedFivePackedV4component_13Block120 (.cons rankSevenRaisedFivePackedV4component_13Block118 (.nil)))))
      22 109 0x20201e77a00820700066b01075d0107550106530101ad7500820202070800073c010700013e5c0236241a06141237242112020c0403121500060e0106008103000a2f0101b30201000500050401020206000000000700090c0102020200020205000202030b000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block139 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨67,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      17 164 0x1f7020104000b01b401065a01075601000100054c0101e70401000001d902010a00052801072401096401c5022843320201150c0e04070d24122510000d64014a0e6c030405152624020a00000002020700000001a3021601082a2a05090a24270a05020000019f020b3b07271a1e04022a032d0b01040102103a000c1e01019702460658010607101f051f080802010e050200150005040102020603001a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block140 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨67,1,true⟩],103,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      19 188 0x2020200117d01f9040100003f557726030501033703092924110101100000180007570101e9020324182b610d0741010807050f010e0501e5020317000c018901094601d101000c38016d40026b2e05020b5c030f1510030e0000000013000504010202070300073f01020201ab0401000001a70a000c390101a814012a010936021b2b240321130e00000001bf121001c2140257010c15020d0c2200092001019d02010005000504010606010202060002020607001a0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block141 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block139 (.nil))
      17 122 0xe0197010d033a0b0d1218050303020301010e0f0009670101dd020300056401dc0402000400051001126201185401061704291d2104240e12030201010e0000001a0a261d0c0c050103030a29040b06011023000b30010202019d0401000002020a000c100106040100800202060002020609001c0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block142 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨67,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block141 (.cons rankSevenRaisedFivePackedV4component_13Block140 (.nil)))
      19 137 0x631010e01d819160139032d38040a00000e00050401020207030005730106010105080187040103000731010f2b010700000001b3026f0224074028290919252e0d01010e0501ad0203001c000906010642010202060300140101092c0101060081028d020e01a30a1101061c46060402010c0502870203001b000504010202060300080101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block143 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨67,1,false⟩],85,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block142 (.nil))
      14 202 0x202008002022156280862240503010801010c1300067e0105460108180103a304010400070e01f301000801be01053901d70401000400050401020206000120364902023533240c044a2403250f10000000010600811c00052e01082401b90100062c01b80100062c01331f018b03213a1701110606010c000f00091901061101a50100062d01a401000c2d011e04021d12170238021f060303010e0f000a23018d0200000202028c04020a000501010504010202070004000a1001020201fd04010600090101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block144 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨67,1,false⟩],73,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block143 (.nil))
      15 227 0x20006019c0106270177c302000a310164cf020005660164ce0432b1020100020232a704040e00060a0126e304010400070e01b104010000000600072501149b04010400051d0105190101af0f060f1c030f5f0f09040202010e1000050801020207000005000b4e0112c9020005130112c8040204000838010cf302000508010cf20402000500090e01060100074f0100800202020237313702591535280e3402010c13000b3d0105810200050d0105800402000004970800051101049604020400061a0103df020005080103de040200050005040102020603000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block145 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 127 0x106008103ef0600063b01ee04020004000c16010f2f010c230108170103a9020005080103a8040300065c010206000300130801092001050e01e304010000010600810900052a01d9040103000a2a013a1a05150303018a03033f06010c0e00071b0102d1020005080102d004020000020200800202060d00340101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block146 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block145 (.nil))
      21 150 0x170c010f7e01000007f3020500055101f2040203000e6101300103143e2b122a0408470706010e00000017740e01820e1f0308040d0a1e000828010341060201165b0c050106012f0f0306011212000710010701000f420105ef04010000020200800a000a0a01060401060002020700271118010d3901043555060c240c120501011219000d1301020204b5040106001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block147 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨67,2,false⟩],225,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 119 0x183c0109041801aa07263c03019815250501010e11000508010700000300062201d304010004001206010b1d0103810200051d01f70100060801f601000a2b01050801eb04010300081b01010600810000000002cb0a00060801ca040200060b0102060002c5020000020202c404020e003b0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block148 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨67,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 168 0x20c390c192542540c0401060549071704031200000001a67e07090e091308054813010c24000757010105008100000000059d0a00050801059c02001c51017e2a2e096a1e47123e10040601020e000000124c21012c12023e1c0f11370104080110230009570104a3020005080104a20402000500120601092501070100050101050d01b50401000003a7070005080103a6040200050005060106000202020206002f0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block149 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨67,1,false⟩],155,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block146 (.cons rankSevenRaisedFivePackedV4component_13Block147 (.nil)))
      25 117 0xb06011737010a9302000508010a9204020400071401096e0107830401040007780109720102010009260105850200050801058404020400083b0104ab020000020204aa04020b0026010106060100000000020233fb041a81020100020219fd040300000202020206000202061f000a0101000100
      (by decide) ⟨77, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block150 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],229,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 216 0x1658011a4b1d2805151e1640246606240c120710000000191515293e262c031f111206093903020101122700090c01070100070101052c01e704010000020207001308010943010106008100000202038f0401000003830259171b06282a0404011c031c00085401ff0206121f0a1f11321e441209200804040110050415000b1f01f702160f27360d2d154708102e030c0502f512000d2301d50204010d4b07210f112e46240806010101100502d102030000020200800202060002cd021c155c0419080f30182408050c0502cb02033700370101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block151 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],161,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block150 (.nil))
      24 137 0x20202001308010b16010669010bb9040104000c1901000007d1020500052a01d001000c650102020202060001400613052a072906060606053d030410001800062e017f304001162102030e05413c0c1b0917010606011415000d3101020205ab040100000202070b0005190104c7020005080104c604020000020200800202060d002a0101000100
      (by decide) ⟨80, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block152 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨67,1,false⟩],161,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      38 92 0x202020232d3060005080132d2040300060701e101000508010fe0040200000600081c0108ad0200082e0106c9020010120105910200061c01061a01050a01f9040100000000020203e5040100000f00050101020100490101000100
      (by decide) ⟨80, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block153 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block149 (.cons rankSevenRaisedFivePackedV4component_13Block148 (.nil)))
      26 103 0x2020202030500050c0104000000040009060113220110f70408bf020100020208bb04030e000c180108650109dd04010005000b06010600020202024e32241a222012082606181408050e15000d180106a5020000020206a404020b0025010100020203000500
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block154 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block144 (.cons rankSevenRaisedFivePackedV4component_13Block153 (.cons rankSevenRaisedFivePackedV4component_13Block152 (.cons rankSevenRaisedFivePackedV4component_13Block151 (.nil)))))
      19 169 0x564018202020cc102c3008209000a70011008010601b7010080020206000bd5026e31261f2910204814050a050bd1020f4d11200f15280d03018010230902020110050400000202089302c30082000038001e30010632010000020210ef0401000002020c000f01010c4101073d01020202000631010501010721010285cf040182eb02010002020182e7040300120005040102020600000000070005080102020200020203000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block155 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 245 0x20202c104010800140194010e2b58093a530d0603325501170201011011000752010295022943075c06071618310402010c10000b560105700101d70401000001cf08000d6e013301560c02010102481e2d06032f3d18150602010116160007019d0101c10205380725080818201e040204243e06011005021600053001072c0108260176175021151937010e0d1c1103070e0f000a5001ad02010004000504010202060001a90247030402170e0d09021d1f0802030e0501a7020b0803042a0638030824180804010e0501a302050000184418510310022313120c070c00000002020700000001a302014a00230101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block156 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 111 0xf6b01330225010c0a0207032f030b020e0e0009019f0102c3020300054001c204020004000510011036011a4401055301cb0401000400051e01008002001c1c0108100106040100800200060401060002020202070002020700000001a3020000020201a204021900230101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block157 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨61,1,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 178 0x10600810000020202df040b000d6201092301ab02052003410c1a38030947031602060502100502a5020318000c35010a700101e50200067c01e40402000001db020100000b00091801cd02010300052901072501081f0101b702386506060805242f070902010c0501b5020300160005040102020600071b4c1024047f1f69091a0412010e0000000017000504010202070300050101050d01b10401000001ab020000020201aa04021000230101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block158 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨61,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 99 0x82d0101c3041178134d3107113b080202010e1000050a01086a01020203b10401000700142501f30100062501f2040200040012060107240101bb0200061101ba040200000105008101b30b0005080101b20402000002020202060b002a0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block159 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block156 (.cons rankSevenRaisedFivePackedV4component_13Block155 (.cons rankSevenRaisedFivePackedV4component_13Block158 (.cons rankSevenRaisedFivePackedV4component_13Block157 (.nil)))))
      14 131 0x10600810400054701b504010300095a010d1c01010165061d111201092d300402010e000011000d4e010913018501000613018401000a52010389020005080103880402000500050401020206000000092265510b0f03383c1c0f0306010e00001700080801060a010207020007120102e1020000020202e004020b000b0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block160 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block159 (.nil))
      16 212 0x64b01000042890400051d014288042185020100020221840404000f00052c01000014b9040005110114b802000801ca010c8b02000508010c8a040204000c3b01008002020205000701a70108a9020005350108a8040200000600051601bf01000c350105a904010005000704010600020201030081000004c7020d00050a01c6040200071c010495040100000600091a01f90401000002020700070c01d30100060c01052f01bd040103000501010504010606010202070002020707000d1801038f0200000202038e04020b000d0101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block161 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 144 0x8150104990200050801049802000c3b01694c200d14031804083612010c000e00051001086e01eb0100066e010700000003df020700052801de0402000400080e01165301063301ad0401000053100402452a0188070121150c06010e0000002b371515290402141b0d0c010c25000b2801020203a50401000002020a000c0801020200800202060700340101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block162 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],235,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block161 (.nil))
      26 123 0x202008004000a180106440108c704010005000d0a010202060004000b0801094a013901280905043c0c191d12010c0d000e2201d901000522011e2711342f3c06061e060804190e0000000012000a1a01b10100181a01058f0401000002020080020206000202071100070d01020204ab040106002b0101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block163 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],311,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 132 0x51001064901f101000a490104b5020300053601b40402000001cc180c24170d3b1007351e2004030e0000002a0f19019d1a19241f5804060101010e2800070101062c0104a30200092c01122601060a01e3040100000500051f01d904010300071f010d190103b9020005080103b80402000500070601020202020605003e0101000100
      (by decide) ⟨155, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block164 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨61,2,false⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block163 (.nil))
      27 144 0xc32017c5d223011041b340c1e02010c0d000c4801073c010c8504010005001206010847010b20291622091f220a621e1812120c06481210020116160005070102010009530107890200052701078804020000010500810a00051901cb040103000e190106990200050801069804030005110102020600020500050f01058b0200000202058a04020b00310101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block165 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨61,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 148 0xb270105018f0114a7020005019d0114a6040a9502010002020a930404000f0012060107018101050101021b2c334a1704011c21120c4612090e10000e010107200109a30401000002020e2411392405212a6d04093b14060205101900071401030f3d740d2024040445130d0c0d0005070112270108bd020005080108bc04020005000506010600020202020600250101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block166 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block162 (.cons rankSevenRaisedFivePackedV4component_13Block164 (.cons rankSevenRaisedFivePackedV4component_13Block165 (.nil))))
      16 149 0x601aa010197e7044bf706000531014bf3040304001c44017e0100061d017ee2043fb505000555013fb1040400000600063b0118e3020005080118e2040204000a1c011069010614010c39010080020006180117fb040c8702010002020bfd04030e0005110100000002020dbd0406df0202000d000516010a0a0102020600040006080100800202060002020609001a0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block167 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],313,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 138 0x3062364110090b2402226a030c0d000701a80105830200050801058202000c7f0104c3020300050e01c204020004000559010000020204b104010800095c01172d0103ef0200063101ee040200000500052701e304010004000b2f010c27010106008103c1060005080103c00402000500050e0106060102020600020200800202060b00400101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block168 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],251,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block167 (.nil))
      22 156 0x806010b08010b5e0108720107ad020005740107ac0402000001904f19250120291a09183c041203150008480114035d1a1205084048304705080d0e0f000f0101053501eb01000c5d0102024d1c2b230c0d2f0c65011e272d010e1100073701082a0106b5020005080106b4040204000a28016011287117301a0e0b0106070c0d000b1a010202059d04010000020200800202060f00260101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block169 : (⟨[⟨3,4,true⟩,⟨5,6,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block168 (.nil))
      23 138 0x6130164c7020005080164c602000622010620010ecd0200050d010ecc040200000cdb080006018701da040200000500050101077f0122790166f503bd00820600056f01a0c70401d0ad020100020201d0a3040300001cd514000508011cd404020005000b0e010f08018002020600020200000cf302000002020cf2040214001f010100020203000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block170 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block154 (.cons rankSevenRaisedFivePackedV4component_13Block138 (.cons rankSevenRaisedFivePackedV4component_13Block137 (.nil))))
      16 112 0x202020204c602a50082020202b501df00820202399802a400821a00084e01080601020100050601030100052a010818010aff04010400060e0107b5040100050009180106a7040100000202020206000202060f00060101070c01020100050801020203000202050700080101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block171 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨59,2,true⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      22 95 0x223b0101f5020300053801f40402000400050c0113160107420106080100800200073601062201bb0401000026181f1044050d122513100c17020e1400050801070100051601020201b3040100000202020206000202061100260101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block172 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨59,2,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 117 0x20205ad040100000a00061701000004bd040005080104bc020018390107000235070660474508750d18130c0f00095c01029902000608019801000f36010e2a01d10100061101d0040200000105008101c70b0005080101c60402000500070601020202020600010600810a002d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block173 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨59,2,true⟩],313,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 124 0x7c7020005080107c602000c1f01050d01bb0401000006990700050801069804020400095501172d01050d01990401000005870700050801058604020005000b28010c2001052301c90401000400050e01060601020206000202008002020600049d0e000608019c040200000202048b03d800820d00410101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block174 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨59,2,true⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block173 (.nil))
      29 140 0x20203e802e1008208000501a3018202025fba03fd008209000b01c40105260134d0049c008206000c51015cd5042eb302010002022eaa0403000002021200130801091f010eb702000531010eb6040204000669010cc902000b12010557010b99040104000a150108850200050801088404020000020200800202060d003201010002020300020202000900
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block175 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩,⟨59,1,false⟩],61,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block174 (.cons rankSevenRaisedFivePackedV4component_13Block172 (.cons rankSevenRaisedFivePackedV4component_13Block171 (.nil))))
      23 128 0x20202000601a001050192010723010c9d0401000006000a3501000006e5040005550106e404020400070e01fb040103000a570104d304010000020200800a00060401060100050401020207002d13573c0510011101010a0f00111c0103b9020300051a01b804020300130101070c0102010005080102020300020205000800
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block176 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨53,2,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 126 0x154201062201a7040100005f34010917101106220221180c0113000a62010508019301000662011f0c010d400117331c01132a0b120602046b06020e000000313f322a040803101227051005070e2100090101051901df040103000e190101d1020005080101d00402000002020080020206000202061100280101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block177 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨53,2,true⟩],113,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 113 0x81701000004ed040005080104ec02001b3a010a5e01df0100060d01de0100050d01c30100060801c2040203000d4c010c4001062a01fd01000a2a012c5623021224321222083535011f1201101100050801070100051801020201e9040100070007060102020202060500380101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block178 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,false⟩,⟨43,1,false⟩,⟨53,2,true⟩],55,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block176 (.cons rankSevenRaisedFivePackedV4component_13Block177 (.nil)))
      19 111 0x2020202030000000800071a010a01910111710100189502000002021894040c8d02010002020c8a04041600104a011440010b1a02043e3f49320e040c070c00000f0005040102020703000c3e01d30401000400090c0106080100800202060002020609001e010100020203000500
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block179 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,1,true⟩,⟨47,2,true⟩],181,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 95 0x20207030008019c01061601ef01000c160108660103a702001c3201070000000400070a01e50401000400063401c704010004000f1601100c010c1801050801a70401000002020202060002020080020206000106008117002d0101000100
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block180 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨47,2,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 139 0xe610107010005380103b90200064001b8040200003e3e5006066d041808040d033401490906060c0114000000300b2e790101870408030103020c2b00060101052b010000038d0400050801038c02001c29010106008102df0600060801de0402000400120601071d01050d01ad0401000002a70700060801a60402000002020202060a00380101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block181 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨41,2,true⟩,⟨43,2,false⟩,⟨47,2,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block180 (.nil))
      24 177 0xa3701086d0113bd0409e1020100020209de04030e000a5b010bfd02000508010bfc0402000500120601075101152252170369240606063403060f2030010612000000292e1a050b0534461831510404030101102700050101061d010c5901059f0200050801059e040200000202020206003834022842033867030a440939090601100000002e0211070d07011b7106553504010e2f00071701010600810400060c01020204a104010600250101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block182 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block175 (.cons rankSevenRaisedFivePackedV4component_13Block170 (.cons rankSevenRaisedFivePackedV4component_13Block160 (.cons rankSevenRaisedFivePackedV4component_13Block166 (.cons rankSevenRaisedFivePackedV4component_13Block169 (.cons rankSevenRaisedFivePackedV4component_13Block178 (.nil)))))))
      18 182 0x8260101bc018c008202023ded01c700820e000b67010d73013bdd07f804000a73011ed108f90082060007080107019601060059b3020000020259b2042ce902010002022cd904040000020249bb06ef008221000a0101143d01050100072d010501000620018202020ace03a500820900051b01062c0189b203a500820007000c3401050e010510010b2201020202000616010080020202020600020206000000000f000508010202020002020307000a0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block183 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨41,1,false⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block182 (.cons rankSevenRaisedFivePackedV4component_13Block181 (.cons rankSevenRaisedFivePackedV4component_13Block179 (.nil))))
      28 110 0x20204000601b30101da01b3008202021fc2028900820e00070197010c160116350105110108b5020005080108b40402000002020800065a0106cf04010000020208001c0c010608010080020206000202060900240101090c01020202000202050002020300000000001000
      (by decide) ⟨22, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block184 : (⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨29,2,true⟩,⟨31,2,false⟩],1051,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      47 12 0x3101010201005b0101000100
      (by decide) ⟨525, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block185 : (⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨29,2,true⟩,⟨31,1,false⟩],883,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block184 (.nil))
      47 12 0x2f01010201005b0101000100
      (by decide) ⟨441, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block186 : (⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨29,2,true⟩,⟨31,1,false⟩],711,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block185 (.nil))
      47 12 0x3101010201005b0101000100
      (by decide) ⟨355, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block187 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,true⟩],1485,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 53 0x50101093d010dca0ce204000c10010db30cdb04001216010cfd0cce00820600080e01060101060401020002020400410101000100
      (by decide) ⟨742, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block188 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,true⟩],1363,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block187 (.nil))
      34 77 0x6140111ec0dc7040010140110c10da704000a1801060101051201de0d9703000e12010fc40d9204000f1201fd0d870300061201070e01020edf0cff0082020202000202020e003e0101000100
      (by decide) ⟨681, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block189 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,true⟩],1233,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block188 (.nil))
      29 128 0x2021d980ed00600080c010dcb0bad0400061801080101064e0117cc0e9604000918019e0b8a0300080c0117970e900400080c010c8f0b8704000a1a0116da0e8b0400091c01fe0b8303000610010501010215ab0dfa0500091801cc0af90300080c01148f0df40400080c010b9d0af600820202020002020c00370101000100
      (by decide) ⟨616, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block190 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,true⟩],1119,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block189 (.nil))
      31 122 0x2024dd30f0500096c0113930c8a04000c3601349b0fbd0400080c01118c0bee04000a1a012cb00fa30400080c0110940bdf04000e360123c70efb0400091801e90bc70300080c0121ef0eec0400080c010ec20bbe0400061201070101021ec20ed70500060c0102020def0bb200820202020b00380101000100
      (by decide) ⟨559, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block191 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,true⟩],1021,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block190 (.nil))
      30 148 0x61d01ce11b40300080c0121a10cfc0400061101081f01e611990300080c011ee50cec04000a1f01051b01cfa010f10400080c011af50cd604000b1b01d0ae10d80400080c0119ae0cc804000b1b01c1e510aa0400080c0116bc0cae04000a1b01019b8d109f0500080c0115eb0ca704000612010701010255e10ff50500060c01020213cd0c8f00820202020b00360101000100
      (by decide) ⟨510, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block192 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨31,2,true⟩],2349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      48 12 0x2f01010201005d0101000100
      (by decide) ⟨1174, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block193 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨31,2,true⟩],2141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block192 (.nil))
      47 12 0x3301010201005b0101000100
      (by decide) ⟨1070, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block194 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨31,2,true⟩],1951,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block193 (.nil))
      47 12 0x3301010201005b0101000100
      (by decide) ⟨975, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block195 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨31,2,true⟩],1743,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block194 (.nil))
      47 12 0x3101010201005b0101000100
      (by decide) ⟨871, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block196 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨31,2,true⟩],1559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block195 (.nil))
      47 12 0x3301010201005b0101000100
      (by decide) ⟨779, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block197 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨31,2,true⟩],1375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block196 (.nil))
      48 12 0x3101010201005d0101000100
      (by decide) ⟨687, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block198 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨31,2,true⟩],1187,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block197 (.nil))
      47 12 0x3301010201005b0101000100
      (by decide) ⟨593, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block199 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,2,true⟩,⟨31,2,true⟩],1009,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block198 (.nil))
      47 12 0x3301010201005b0101000100
      (by decide) ⟨504, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block200 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],939,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block191 (.cons rankSevenRaisedFivePackedV4component_13Block199 (.nil)))
      26 72 0x70e010743011e6001020202000400062301a312c50300080c0140f40dcb04000c2301061d0101cea911f10500080c0129890d9d0082020202000a00050101020100310101000100
      (by decide) ⟨469, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block201 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],865,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block200 (.nil))
      20 178 0x53201c6ae159b04000c32010686f90efb05000f3201f107db03000b3201c58214ff04000c3201178a9d0eed008207000d5d01f207d40300055d01067401c9a21497040005650107540100800202060004949d020000020204949c04028acb0201000202028a8e0404000002020396d50eb900822a000e450106230107d607ba00820600080601050002020400050f01cca313a600820202020002020202018fb50dfe008200000202021a00220101000100
      (by decide) ⟨432, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block202 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],775,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block201 (.nil))
      24 158 0x55001b5c819e204000c50011aeffa118d05000f5001c908c300820500071201c308b203000f4401b908a303000b4401beb217ce04000644010001000521012cf485108f05000f4401b2089b03000f4401aa088c03000a320101c38716960082020202000b000501010213fd9a0fb800820800062701020202000202089007f600820c00060601020205000202089107ef00820202050f002c0101000100
      (by decide) ⟨387, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block203 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block202 (.nil))
      26 125 0x91001165401a38a1f9304000a220133b68a13a805000f5401a5c81ebc04000a320117a5ce13860500093201105e01062201aad81cd204000a220109e7f912a90500092201052c0101add51c8d00820202020a00050d0110d2ed128c0082000000000202020e000b100102020200090a01820202050400300101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block204 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],631,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block203 (.nil))
      23 140 0x2026da635b506000625012bfbaa1a8605000925010d390176b830c200820000020212c3bc18e90f001362011a580182a62af104000a22012efe8d17a1050009220106360189cb27f704000a36012ff9da16ae05000936010a0a01062c018202020500020202020192ef24ab00820202021300050d0116fae115980082000000000202020e00260101000100
      (by decide) ⟨315, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block205 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],601,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block204 (.cons rankSevenRaisedFivePackedV4component_13Block186 (.nil)))
      34 96 0x20253fd37bc0600061f011491ab1e800500101f0159d837990400061f0123ddc81d8a0500091f01071b015eea36f600820000020229d3fd1c9e00820000001400050401092f01820100070a0105060105000200190101020100410101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block206 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block205 (.nil))
      22 106 0xa1d011ce2da2eb605000d1d010b43011e94cf2be505000943010f18010606011a5801061f012389cc24850500091f01071b013b8838ce008200000202248af922cb00820000000002020218000d0e0105000202020500140e0182020202000202050800260101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block207 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],439,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block206 (.nil))
      32 91 0x20202000c1001091a010b4301294701054f010cc49176af00820700071201091801050100074101150e01062d01820100061f0105000202020205000800060d01188b87399c00820000000a000504010202020300360101000100
      (by decide) ⟨219, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block208 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,2,true⟩,⟨31,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block207 (.nil))
      32 33 0x90a01262601203001101a011010010d0a010202020002020507003c0101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block209 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨97,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 89 0x20201f80400081001077701e401910300056101050c010a1f011419010908010202008002020607001a0101050401060c0101c3018b0400061601060601020205000202019001870082020202000202051300100101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block210 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],91,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block209 (.nil))
      13 84 0x20201c8018b0600082e0104010009060108220104000003000d300101ae018604000616010606010202050002020184018100820202020002020513000b17010202000002020400030100810c000d0101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block211 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨83,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 94 0x2027d6d0400065c01064001039d01ad040005060166008202026a6700820000000c000508010716010a3801e301a4008205000626010401000b0601050100091601019d018f00820600080a010202020204000202020900220101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block212 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨79,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 54 0x130101020100170101132c0101b2760300080b0101887100820202050002020202050e000c0101000202020400050401020204000400
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block213 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨73,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 100 0x20207d901c100820800087e010d2f010a2101e90209018a280a1e051c1f080404330d0a06011005020000020200801c00100601053901062a0101e901bb008206001901010d2401050101020602000a1201020080020206060008010100020202000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block214 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,4,true⟩,⟨73,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 99 0x2020bfb01cd00820202020b00051e010712010501850115a504010400062b0112310103cb0201c31938120a10050532040e030c05020014000514010c06010508010200800202060002a502010b000530018f01c60082050027010100020202000500
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block215 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨73,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block213 (.nil))
      22 125 0x20202ec01c000820202796f00820202766e0082000016000b1001b201b503000c1601071001eb01ac0300061001064e0101dc01a4008206000532010645018001000906010534010600020201ad01a000820a000e2f01020202030007100101a201940082020205000a00060601020202000202050700200101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block216 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨73,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block215 (.cons rankSevenRaisedFivePackedV4component_13Block214 (.nil)))
      15 101 0x20203ab01da06000b2701051501957800820400085c01018f0200065b01018677008205000f3501070401050002020400050f010c1801152d01051b010a0d017d02010000020200800202060002020202061200080101090c010202020300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block217 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨73,1,false⟩],75,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block216 (.nil))
      20 90 0x20202020400020205090007610103b501ea008206000a2a0108350101b302010000020201aa7e00820d00070b01062b0100800200060601020206000202018c7d00820b00150101050801020202000202050700080101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block218 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨71,2,true⟩],79,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 104 0x202028b01870600090c01e101820300080b0101a97b0300084401049501d300820202018a740b00063d010711011332010f2c017f710082020205070005100177700082020200800202060b00051201060100091f01090c010707010501010201002d0101000100
      (by decide) ⟨39, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block219 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨71,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block218 (.nil))
      23 77 0x20203c60292008208000a34010b2c0107530181019200820500080b01000002000b0e01060801008002020600020201a6019000820e001d010107080102000000000500050401020204000400
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block220 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨67,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 92 0x2020b9801db008208000677010c018b010c160104fd02010005000908010867010b4901053401c702010300052e01ae01d3008205001b01010e3401050801111801050a0100800202060002020202060b000a010100020202000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block221 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨67,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block220 (.nil))
      21 139 0x20202ce01bd008202027b730082020278720082000016000a16010710018101b30300061001075001ac01b6008205000858010a0801008002020605000544010600020201db01b100820a000c0101053e01081001b1019a03000c1001019f019400820202050900071a010604010500020201ab01a300820202000d000504010202020300220101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block222 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨67,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      12 74 0x202020204000a640101970200062a010c44010c01010612010518019501000718010001000c1201060001930201000700050e0106060102020600020200800202060b00140101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block223 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨67,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block221 (.cons rankSevenRaisedFivePackedV4component_13Block222 (.nil)))
      22 112 0x2020ac901ea00820202020b0005200100000202060008810201000b00050801080e0106060102020600020200800202060003c302011000082801f101e2008205001e0101052001071c0102e901c904000507018f7700820202018a7600820000020202000202051400080101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block224 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨67,1,false⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block223 (.nil))
      18 127 0x202039601f4008208000c29010a6701d9018903000b6701c901000e6701076101aa01870300086101125b010501000b5701039101e4008206000501010201000d360101b8018200820600080e0101ad0201000002020080020206000202019c01800082160007010109140102020203000504010202050300080101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block225 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨67,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      18 39 0xd12019d020103000a1d01141f010514010c060102020600020200800202060b00200101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block226 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨67,1,false⟩,⟨73,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block225 (.nil))
      20 53 0x2020200071501144b010001002a4e01090c01ad02010004000c0601050c01060001c3020100000800070101020100250101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block227 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨67,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block224 (.cons rankSevenRaisedFivePackedV4component_13Block226 (.nil)))
      21 104 0x51e018202020987038200820202020c00073c011fba02ed008206000c6001080e0107ad02000c0e0104930201000500070401060100053a010804010202070300101801d7020103000d010107180102020200020202020409000504010202050300060101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block228 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block227 (.nil))
      24 87 0x20203870205000550010808010c320103ab02010400055601b101a000820500090e01d502010004000b0e01060801008002020600020201d1019e00820e001d0101051001020202030005040102020500000000000800
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block229 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 103 0x20201c201a20600051001083801af019b00820500070a01060601055a010500020201e401ba0800071c01d501b403000f1c01cd01b50300071c01c101b003000e1c0101be01b100820202020201b301ad008200110008040100020202020206001c0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block230 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,4,true⟩,⟨61,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 98 0x2020acd028400820202020b000521013ea702000508013ea604020005000b0801008002000a060102020202060005db0201000004eb020625443138310810400e02010c05020000049d02010000020203f301fa00822e0021010100020202000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block231 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block229 (.nil))
      22 120 0x20202ba01c60600050701967e0082020201927c008200000d00071a01052601040100071001029a01bc040008100105000202049401d20082020202000e000501010200800300080e010606010508010200800202060002bb02010b00051c01a201cb008205001301010504010202020300100101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block232 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨61,1,false⟩,⟨97,1,false⟩],99,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 93 0x2020200073b01c30201000400090601095901061a010e01010c1c01052201bd0201000005000501010201000801010a1201051c01b90201000400050e0106060102020600020200800202060001060081018b02011400190101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block233 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block231 (.cons rankSevenRaisedFivePackedV4component_13Block230 (.nil)))
      15 97 0x20202d601d20600050801b201830082020201ad018100820000020205120005580102020500020206000806010a2601018502010400110101050a010080020006060102020600020200800202060b00080101070a010202020300060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block234 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block233 (.cons rankSevenRaisedFivePackedV4component_13Block232 (.nil)))
      20 147 0x20202e201ef008202890a0006160101ea019000820600080e0101e502010000060010440101be018d008206001570010704010500020209f3029a0082020202000e0005010102008003000606010202060002020080020206000a8d0237751b5a04072d040e0b0a0502000007d102010000069b02010000020205c7028e008232001701010504010202020300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block235 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨61,1,true⟩,⟨73,1,true⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 78 0x202008004000b20010003e303000c58010a25010b270105090107000000000500062f010c060102020603000c1b0101bb020100000106008101b3020100000202008002020617002e0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block236 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨61,2,false⟩,⟨73,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 50 0x2020200060c0104a902010005000c0601080c0195020100040005060106000202020206000b0b01020202002f0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block237 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨61,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block236 (.cons rankSevenRaisedFivePackedV4component_13Block235 (.nil)))
      32 88 0x11e702090c233c7006192d05270c010c0511e10203001600050401081e010746010a0901000002000c0601050c010600028f0201000008000701010201cb0300050601c10201000001b90201000002020d003d0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block238 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨61,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block234 (.cons rankSevenRaisedFivePackedV4component_13Block237 (.nil)))
      23 106 0x20207a403f3008208000501010201a0b603f00600076001080401053c0104000202050500086201ef028003000f1301028d019900820600080b01000002000b0e01060801008002020600020201b9019600820e001901010508010202020002020507000a0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block239 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨61,1,true⟩,⟨67,1,true⟩],127,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      24 79 0xf263818181042080603090606010e11000a3b01083101f5020103001449010b3b010b0d0111380107270101060081000000000800110801020200800202060000000202070d002d0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block240 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨61,1,true⟩,⟨67,2,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 67 0x60c010c8d02010005000c0601070c0103970200081b0106000203000614018f0201030005190101ef0201000006000501010201d102010000020209003b0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block241 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨61,2,false⟩,⟨67,1,false⟩],101,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 55 0x2020200060c010cff020104000715010d0f01000002000b06010600020204000b17010501010201d302010000020209003d0101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block242 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨61,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block241 (.cons rankSevenRaisedFivePackedV4component_13Block240 (.cons rankSevenRaisedFivePackedV4component_13Block239 (.nil))))
      16 102 0x20205a90489008202020194da05c500820202020015000501010201000654011ceb02000508011cea0403000724010b2e01000983022838020805330c04261404110c05020014000516010a0a0106040106000202008002020609001c010100020202000500
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block243 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],63,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block228 (.cons rankSevenRaisedFivePackedV4component_13Block219 (.cons rankSevenRaisedFivePackedV4component_13Block217 (.cons rankSevenRaisedFivePackedV4component_13Block212 (.cons rankSevenRaisedFivePackedV4component_13Block211 (.cons rankSevenRaisedFivePackedV4component_13Block210 (.nil)))))))
      27 52 0x20202e701a106000b0e0193019a030006120107010102018b01870082020202000000000e00171a010202040300160101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block244 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨59,2,true⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 128 0x20201be01880600084a01048a02960082020201b0018700820e000a0e010608010080020206000202018e018600820e000c6601073a01a001830300080c010195018000820202050900050e0103e201de04000614010a0101028301c30400090c01e601be0300080c0101d301ba008202020200020202020e00350101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block245 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨59,2,true⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      21 74 0x20202df02ca00820bff02010c00056c01f401ba00820500080e0106a30200111c010a0e01c7020100000202008009000706010206000202028a01b600820b0023010100020202000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block246 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨59,2,true⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block245 (.cons rankSevenRaisedFivePackedV4component_13Block244 (.nil)))
      23 101 0x202039a01c10600090c01e901a90300090c01c701a00300080c01028501960082020205000202048e029e0082020201d3018c00821a00080e0101db02010005000b0e010608010080020206000202019b018b00820e001215010202020300160101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block247 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨59,1,false⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block246 (.nil))
      23 109 0x94f01a801e70082138907000508011388040204001a660104fe01f1008206001b720182020203a101d200820000020201d5cb040112000c19010c1301000002000b080100800200070601020600020202cb01cd00820b00170101090a01020100060101050401020204000400
      (by decide) ⟨30, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block248 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨53,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 117 0x20201c701920600090c01b9018f0300080c010199018a0082020205000202048d02961000081401082a0103a301f10400080c01038401ea0400090c01e901e403000a1201050e01f201d50300060e010202020201d801ce00820202020d001f01011018010202018c0187008208000f0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block249 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨53,2,true⟩],81,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block248 (.nil))
      22 143 0x20202f301bc0600080c0102c301b00400097401cb02bf00820202028501a10b000b7401fb020100000500176601e101000f6601c601a20300086601186001020201ec019b008202020500020203f402b50082020201da019800821c000a1c010202060300090e0101c7020100000202008002020600020201b1019a00820017001316010202020300120101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block250 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨53,2,true⟩],61,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block249 (.nil))
      21 142 0x202038f0281008202022a9f02bc00821200075201095e01039401ea0400065e01080e01126a0106e9020006480105cb0281008206001b68018401dd03000b680182020202ef01d600820900080e01078302010005000514010c0601060801008002020600020203a801de00820e00070101112001020202000202038201c600820202050f00100101000100
      (by decide) ⟨30, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block251 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 103 0x83c0103e302a004000d1001e2029a03000c100103d0029504000c2201133201ed028703000c1601071001cc01fe0300091c01090601062a01028c01f304000c100101f901ed0082020204000a0006060102020200020205000202010300810e00390101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block252 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block251 (.nil))
      15 109 0x20201fd01a506000d1001eb01a20300062001060c0101c2019c0082020205090007580103be02ba00820600110a010a420100020203000a4201081e010195018a00820202008002020600020201c701a2008216000501010504010c06010202040002020507001a0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block253 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block252 (.nil))
      21 84 0x20202ac01af00820202050b000a6e01820202029601ab008209000a1c010c1601038102010005000b0801008002000706010206000202028901be00820b00190101050801020202000202040700060101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block254 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨47,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block253 (.nil))
      29 152 0x20202eb01f2080006640133c1020006640114a702b3008206000f01ac01082001f101e00300062001060c0102e901d50082020205090008018401ba01c60082050006780105010006530182020202c601b600820000020229c30410000d1c010c160103f302010005000b080100800200070601020600020202bb01ca00820b001d0101050801020202000202040700120101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block255 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],49,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block247 (.cons rankSevenRaisedFivePackedV4component_13Block243 (.cons rankSevenRaisedFivePackedV4component_13Block242 (.cons rankSevenRaisedFivePackedV4component_13Block238 (.cons rankSevenRaisedFivePackedV4component_13Block250 (.nil))))))
      28 99 0x20202f5028a008208000776010704010400020202b502ac008208d302010e00052c01f001b7008205000a1901050e0106060102020600020200800202060b000724019801b200820500090101131e0102020203000504010202050300120101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block256 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,2,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 44 0x20202000b060105180106010006050107110101f302010000020208000d0d01020202020400320101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block257 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      16 87 0x20201a0019300820202028f01b6008200001200071201f201b00082050006060102020500020201bc01a700820202050f00052b01bb0100102b01071d0101ab020104000e160101b302010000020208001d0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block258 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 110 0xe4a0104a802d40400061c0104cc02c304000e1c01048102c600820600052601eb02b60082000007000d2c010b0601050100051a01039302b50400050801e602a703000a18010a010102ad02a00400061001070c01a2029d00820202020002020200010300811100330101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block259 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block258 (.nil))
      24 149 0x501cd01820100077e010a7a01fd02ee00820500076e01ad039d0300073d01909c03d00400111e01b403950300061e01649503b604000a1f01075501ca038e03000631010188de03a105001330010606010524010500020205d802f908000624012dfd02f2008200000800052201071e0106180105ab02ed0082020202020bd302dc00820011000504010202020300280101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block260 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],113,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block257 (.cons rankSevenRaisedFivePackedV4component_13Block256 (.cons rankSevenRaisedFivePackedV4component_13Block259 (.nil))))
      26 118 0x83e0101e801aa00820202049201cd00820e00061e0106280104ad03c300820202020278da058d00821000071c010a0e01820202050002020200000a00073b011239010b2b0107380101f10201000002020700000001e302010000000014001108010202008002020600010600810c002f0101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block261 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,true⟩,⟨103,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 81 0xc44010c0601063001070100053c0100000003000c10010381020104000609010701000501011008010912010106008102a306000d0e018902010000020200800202060002020202061200390101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block262 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,2,false⟩,⟨103,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      31 61 0x50601051b01060004a50201000003e302010c00113401050b010d2001751009071d045818493f1b0302010e0f000d13010501010201003b0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block263 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,true⟩,⟨97,1,true⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      28 103 0x202070300061001060e01f3020100040009260103bf02010005000d08010e21010701000601010f3c010f2e0101060081029502010000028302113103250b100c1f11140c0201020e0502001f00050e0106060102020600020200800202060b00340101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block264 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,2,false⟩,⟨97,1,true⟩],149,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 78 0x2020202060006af0201000005a50201000004c914000c35014b081d4b0517491e1a5d2b210c00000010000a2501081301c30100050601ab0201000005000601010b0b0102020200410101000100
      (by decide) ⟨74, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block265 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block260 (.cons rankSevenRaisedFivePackedV4component_13Block261 (.cons rankSevenRaisedFivePackedV4component_13Block262 (.nil))))
      16 189 0x901ad01a301bf0082020209c101e60b000801b3010501000801af01090187013cf20ccc00820600060199010dbd0201826c02223816082b280d100501030e050dbb02231a072a0c381e0810082f311006020110050db90205002e00070601064c01000002000f2401052301020200800400062e0100000787020106000a01010724010501010508018301b40082020202020600020212ee01d8008200000000020202000202051e00050a0102020202040002020509000e0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block266 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block265 (.cons rankSevenRaisedFivePackedV4component_13Block263 (.cons rankSevenRaisedFivePackedV4component_13Block264 (.nil))))
      23 92 0x20221d7149a008202020a00080601094301115101138f0200050801138e04020400060601050a01000f9b0201000600050801080e0106060102020600020200800202060b0005310107010029010105080102020200000000000800
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block267 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],309,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 67 0x80e0104a702010400091b0107530103f70201000500072501080e011720010106008100000007000518010c0801020200800202060000000202070d003d0101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block268 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,true⟩,⟨73,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block267 (.nil))
      28 83 0x1330010009810214041102113508240513100202010e05020000020219001308010a3b010f390105f3020100000106008105c902010e00091301091501050a0100800202060000000202070b00390101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block269 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨73,1,false⟩],75,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block268 (.nil))
      29 129 0x579010a15011789020005080117880200065f0106120109e90201000008f7020100000c00050101020100300101063f0100001bf704000508011bf604020000020200000ed30213203a061025090b070e02010c050ed1022517050f1622010a110401080c050ecf02050031000706010202020206050014010100020202000500
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block270 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],419,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 74 0x729010509010700000000050008100101060081059f02010009000b2401081c01052201ed010020220104bd0201000500130e0106060102020600020200800202060b00400101000100
      (by decide) ⟨209, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block271 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,true⟩,⟨67,1,true⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block270 (.nil))
      27 63 0x8650109ad02000b4a010b26010f1e010007a10201000006fd0900061c010b0801090e01068d02010000020200800202060002020202061300340101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block272 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨67,1,false⟩],69,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block271 (.nil))
      33 123 0x1000570010501c20105110106010009220143e30200050d0143e204020000288b0800050801288a0402040009120105018e011ce70403000f12010ea702000e120100000ceb020100000202008002020600100005010111240109ff024a160b2510080407070524030a110e050214002f010100020202000500
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block273 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨43,1,true⟩,⟨61,1,true⟩],521,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 196 0x83d0111d30219060b330107280403410c0202010e050200000fb7022007081f400304021907010402030e050fb5020300000eeb020133001a44010cfb02106206041a26060602030a050cf9020300000cc9021e31010a0329101403250a150c050cc70203002b001008010f31010b87020100000ae70250150d07050e0d0201020231010e0804040112050ae5020321000c2201020206000a93027e1e021b022c0913021e1d010c050200000202008002020600020209e206d100822800410101000100
      (by decide) ⟨260, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block274 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩,⟨61,1,false⟩],63,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block273 (.nil))
      34 63 0x617010c210101a8e104010006000b28010b2001050186012ed90401000500192201140e0106080100800202060002020202060b0040010100020202000500
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block275 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨43,1,false⟩],45,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block274 (.cons rankSevenRaisedFivePackedV4component_13Block272 (.cons rankSevenRaisedFivePackedV4component_13Block269 (.cons rankSevenRaisedFivePackedV4component_13Block266 (.nil)))))
      21 106 0x20237a60a9f0082020202000e000d2c01a30290008202026eed03c20b000d4e01082401020502000a2201bc01e90082020235fa02b30b00082201050100081e01061401bf01d90082020274f20290008200000000020202140005040102020503001e0101000100
      (by decide) ⟨22, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block276 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      36 67 0xf3201e1029703000d1001c8028f03000f24010b060105010006120192028500820202040009000a1401080e010e080106010102000202010300810800450101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block277 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block276 (.nil))
      26 76 0x62e01160a01040002000f34010501010e4c01062801090c010622010606010516010500020202d202ad0800061601070601020200020202d602a400820202040002020212002e0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block278 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block277 (.nil))
      24 142 0x202028801bd06000d10018a01b90300060186010770018001b303000d4a01c4019f008205000a0801008002020605000542010600020203a101db00820a000c70010b3c01b0019a0300051001082c019f0193008202020508000a2c0109260101fb01c104000c100101df01bc008206000604010401000506010500020202020400010600810c002b0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block279 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨41,1,false⟩],73,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block278 (.nil))
      25 190 0x55301ff04da008205000f72019602800300062001060c01029d01f40400056201084a01a401e300820500063e01050100085201d1008273930500050d0173920402000018bd080005080118bc0403000560010e9202ab00820600116601085e019101c80082020205000202040c00054801029901c4008206000606010202020206000be70201000008c70239203c321908082905260c1402030e05020000020206e7029200822a000f0101050801020202000202040700180101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block280 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,false⟩,⟨181,1,false⟩],183,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      14 75 0x202031f2001a019330112021d021f01010e12000833019b0100061101090f0101ed02010400061c0117010105150100800200071101020200800202060002020202060d00100101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block281 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      20 53 0x20202000f08010a0e01af01000d0e019302010000020200800202060002020202060001f50201000001e702011d00250101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block282 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block280 (.nil))
      18 78 0x20202bb01df0600090c019701da03000918018501d50300080c0101dc01cd008202020509000511010501010a16010202008002020600010600810c0007010105040102020503001a0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block283 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      25 69 0x2020202070500070101100801080b010c36011b4a2a063c35201d11020a0b000520010700000002a502010800161401020200800202060002020202060d002e0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block284 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block283 (.nil))
      23 40 0x4b90200081e0107050100010006100102bf0200050601a7020100000202020209002b0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block285 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨151,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      26 61 0xa01011008010a0e01e301000e14010700000002bd020108000f1e01100101050e010606010202060002020080020206000106008110002f0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block286 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block285 (.nil))
      25 96 0x69102010000059902010a000914010d2d01050101020100084701bf020182372823065e1808400f07030c050212000632012401010a2a0102020202070500051b0103f9020d362f1108080813170e0c01010101011005021600090101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block287 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨127,1,true⟩],195,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      30 58 0xe1d01094d0102ff020104000c21010b08010b3701100801091c0102020202060500050c01070100091001020200800202060700380101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block288 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨127,1,false⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block287 (.nil))
      23 74 0x2020200072601050a010ff50200080a010ac30200070a0100088102010006001008010e1c010a1a01f90201000002020080020206000202071000090d01048902010400250101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block289 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block286 (.cons rankSevenRaisedFivePackedV4component_13Block284 (.cons rankSevenRaisedFivePackedV4component_13Block282 (.cons rankSevenRaisedFivePackedV4component_13Block281 (.nil)))))
      33 82 0x20201bd01ab008202023de602920082000000130007100108160104000200060c0104f001f3008202020500020b00051001061501d502010300060d0102a9020104000509010202020204003f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block290 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨37,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      35 75 0x202020206a303da08000c100105d303d504000b1801093d0104a303bb04000c1001048a03b7040012160103c203a800820600080e01080101020002020200010300810a003f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block291 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨37,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block290 (.nil))
      32 124 0x52e010c0601051c010501000601940182020249f6058807000a2001060101053201e602cc008202024cf204b40b000d1801e302c9008202024be104a80b000f1a01db02c5008202021b8c049c0b000e1a0102bc02b8008202020aa203f70c00061201070e010208eb03ef0082020202000202020e003a0101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block292 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨37,1,false⟩],131,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block291 (.nil))
      31 116 0x1000701aa0102020203000d4a01063a0118a611ba0400081e0120d1118f008206000c440127f10e03000d2801183e0137c0098e04000c1c010c38013ede07cc04000922010706010202020205050009160145d906a104000f1601820202488605d70082020202000202021000380101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block293 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨37,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block289 (.cons rankSevenRaisedFivePackedV4component_13Block288 (.cons rankSevenRaisedFivePackedV4component_13Block292 (.nil))))
      33 94 0x202020204000202050900091e0101d101c600820202459102ca0082000f00070a01020205000000060008390107320102021dc50401000008000501010208fd030006080106b902000b0d01048d02010000020202020a003f0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block294 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      29 70 0x812010106008104bd06000d0e01ef0100080e01054201e1020103000920010516010701001201010b0e010608010080020206000202020206000389020110003a0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block295 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block294 (.nil))
      28 88 0x20200000eab020c0d1e4a09060804020101010c05021600062c0109e502000e3001142a01063c0106290106f3020100050013080100800202060002020202060b0009140104f50201000000000202070b00390101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block296 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],315,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 116 0x81e0104db023a01021647211211080502000004c712001155010f470100000003f502240820480602031e1c0f04010c05020016000e2a010b14010700000003cf0201000900050e0106060102020600020200800202060003b3020f111113440408031e27040301010e05022000410101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block297 : (⟨[⟨3,4,true⟩,⟨5,2,true⟩,⟨29,4,true⟩,⟨37,1,true⟩,⟨97,1,true⟩],243,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block296 (.nil))
      25 130 0xf08010544010806010600020204000b1401ed0100057e01055a0108310107a30210130111180b0b033011010402030e050214000a22012f5851011604213c0f0a0a0b0009450106e502000c24011d14111b2d026708091809040c00000002020700000005bd02010000020200800202062300070b0105a1020104002b0101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block298 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨37,1,false⟩],99,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block293 (.cons rankSevenRaisedFivePackedV4component_13Block295 (.nil)))
      14 108 0xa73011eac0390040005730107770102010007730159890200050801598804020400060e010c32010712010526014ab3040100000202008002020600020202020613000d0101071801082001820202479202e8008200000000020202100005040102020503000a0101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block299 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨37,1,false⟩],39,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block298 (.cons rankSevenRaisedFivePackedV4component_13Block297 (.nil)))
      30 127 0x2020287b60182b50082020215be0f8d1000080c011fc50dd3008202020509000538010401000d28013bce05c50400051201091601439804a500820202020900050401020205000000020700065501052a01020226a304010007000b0e010f08018002020600020200000ec50201000e001b1e0102020203001a0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block300 : (⟨[⟨3,4,true⟩,⟨5,3,true⟩,⟨29,4,true⟩,⟨31,1,true⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      47 12 0x3101010201005b0101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block301 : (⟨[⟨3,4,true⟩,⟨5,4,true⟩,⟨29,4,true⟩,⟨31,1,true⟩],775,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      46 64 0x80e010a0c010c3c01060e01050a018607f40300070a018507f10300060a01088307e3008202020800060c0107fd07d300820600050101020100590101000100
      (by decide) ⟨387, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block302 : (⟨[⟨3,4,true⟩,⟨5,4,false⟩,⟨29,4,true⟩,⟨31,1,true⟩],631,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block301 (.nil))
      44 33 0x608011e1c01081201141001060601050c01820100050101020100550101000100
      (by decide) ⟨315, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block303 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨31,1,true⟩],557,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block302 (.cons rankSevenRaisedFivePackedV4component_13Block300 (.nil)))
      44 31 0x61a011a2401100a0109250182020202000500190101020100550101000100
      (by decide) ⟨278, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block304 : (⟨[⟨3,4,true⟩,⟨5,3,false⟩,⟨29,4,true⟩,⟨31,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block303 (.nil))
      44 36 0x81001102201020202000400121401090101020100190a01820202020400560101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block305 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩,⟨31,1,false⟩],101,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block304 (.nil))
      43 92 0x60e01000100065c010a0a01050101080c010da10aaf0082020205000a000808010637010612012b9e1ce8008202022ff61cc70082020210000c1201060c01020202030005050102020203002f010112140102020200110101000100
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block306 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,6,true⟩],75,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      15 25 0x61201101c01141401020202000202020208001b0101000100
      (by decide) ⟨37, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block307 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,6,true⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      23 45 0x737018202020cf8019707000e1d0101957803000a0c017f7400820202020008000701010201002b0101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block308 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,6,true⟩,⟨61,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      27 61 0x8140110ae01bd0400061401073b018202020ded01a907000a1201050e01be018403000a0d01019c7f0082020202000900090101020100330101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block309 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,6,true⟩,⟨47,1,false⟩],49,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      34 59 0x20204e804c00082020208d80495008202020202041500062d01820202040005000620011b01010201002301010f120102020203000e0101000100
      (by decide) ⟨24, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block310 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,6,true⟩,⟨43,1,false⟩],63,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      33 83 0x20208c7040500050c010000020209e5038e08000a1201050e019f01ee03000a0e010cfa01de0400052c010001000601010a2201102801020202bb01b9008208000901010201b001a5008207003f0101000100
      (by decide) ⟨31, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block311 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,6,true⟩,⟨41,1,false⟩],43,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      41 52 0x60601053c0182020206aa04a400820202020208b704800082000015002101010201002901011316010202020300120101000100
      (by decide) ⟨21, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankSevenRaisedFivePackedV4component_13Block312 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,6,true⟩,⟨37,1,true⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.nil)
      32 89 0x20208f402fa06000536010001000a01010a2801165601020209a10299008202020a00081e0103f701ef00820202039401e80c00050801de01e20300060e01050a01ed01d300820202020201d401cc00820f003d0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block313 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,6,true⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block311 (.cons rankSevenRaisedFivePackedV4component_13Block309 (.cons rankSevenRaisedFivePackedV4component_13Block308 (.cons rankSevenRaisedFivePackedV4component_13Block307 (.cons rankSevenRaisedFivePackedV4component_13Block306 (.cons rankSevenRaisedFivePackedV4component_13Block310 (.nil)))))))
      32 70 0x20204cb04bb0082020205de04b1008210000840010736018201000630010202040300072001061a017e7002000a0c016e6c00820202020008000501010201003d0101000100
      (by decide) ⟨19, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block314 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,4,true⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block299 (.cons rankSevenRaisedFivePackedV4component_13Block275 (.cons rankSevenRaisedFivePackedV4component_13Block255 (.cons rankSevenRaisedFivePackedV4component_13Block254 (.cons rankSevenRaisedFivePackedV4component_13Block279 (.cons rankSevenRaisedFivePackedV4component_13Block305 (.nil)))))))
      21 99 0xa460105000202239a14b000820a00085c01658e07b300820600074a010501011e6e010e50010942010510010b220105140102e502880082020270ac02f900820000001100080801000100060c0102ea01f90082020204000202050d00220101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block315 (hcut04 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],31,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut04 (.cons rankSevenRaisedFivePackedV4component_13Block208 (.nil)))
      27 63 0x100092e01095c018201000720010810010562010202040002020507000a0c010202000202050600270601020100091f0116180102020200150101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block316 (hcut01 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,true⟩,⟨5,2,false⟩],31,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons rankSevenRaisedFivePackedV4component_13Block183 (.cons rankSevenRaisedFivePackedV4component_13Block74 (.cons rankSevenRaisedFivePackedV4component_13Block56 (.cons rankSevenRaisedFivePackedV4component_13Block55 (.cons rankSevenRaisedFivePackedV4component_13Block51 (.cons rankSevenRaisedFivePackedV4component_13Block48 (.cons rankSevenRaisedFivePackedV4component_13Block93 (.cons rankSevenRaisedFivePackedV4component_13Block92 (.nil))))))))))))
      33 167 0x20201bd01800082080005370182020236ff04920700053c01052a0101f00191008202020409000f018201040100087e010766010601820102d3019c008202020800065a01018d02090b430d013a24250701031622050e05018b02022f2c04060741150902232522010e0501890205000002022e000c08010202008002020607000e0101070c010201000508010202030002020507000a01010504010202040300180101000100
      (by decide) ⟨15, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block317 : (⟨[⟨3,4,true⟩,⟨5,1,true⟩],29,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block3 (.cons rankSevenRaisedFivePackedV4component_13Block0 (.cons rankSevenRaisedFivePackedV4component_13Block2 (.cons rankSevenRaisedFivePackedV4component_13Block1 (.nil)))))
      19 32 0x153c01051e01080c011236010f01010201001d01010504010202030000000600
      (by decide) ⟨14, rfl⟩ (by decide +kernel)

  private theorem rankSevenRaisedFivePackedV4component_13Block318 (hcut01 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,true⟩,⟨5,1,false⟩],25,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkTwoTailBandBlock_closes (B := 10 ^ 21) (.cons rankSevenRaisedFivePackedV4component_13Block317 (.cons (rankSevenRaisedFivePackedV4component_13Block316 hcut01 hcut02 hcut03) (.cons (rankSevenRaisedFivePackedV4component_13Block315 hcut04) (.cons rankSevenRaisedFivePackedV4component_13Block314 (.cons rankSevenRaisedFivePackedV4component_13Block313 (.cons rankSevenRaisedFivePackedV4component_13Block312 (.nil)))))))
      26 48 0x20202000c2401000002001b2e018201000b010102088d03ab0082020209002301010d04010202030300060101000100
      (by decide) ⟨12, rfl⟩ (by decide +kernel)
end

theorem rankSevenRaisedFivePackedV4component_13_closed (hcut01 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨31,1,false⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨37,1,false⟩],39,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩],43,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,4,true⟩,⟨5,2,false⟩,⟨29,2,true⟩],33,4⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,4,true⟩,⟨5,1,false⟩],25,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankSevenRaisedFivePackedV4component_13Block318 hcut01 hcut02 hcut03 hcut04)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem proofOfStep : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  change (rawFangClosedBelow [(3,4,true),(5,2,false),(31,1,false)] 33 4 (10^21) ∧
    rawFangClosedBelow [(3,4,true),(5,2,false),(37,1,false)] 39 4 (10^21) ∧
    rawFangClosedBelow [(3,4,true),(5,2,false)] 43 5 (10^21) ∧
    rawFangClosedBelow [(3,4,true),(5,2,false),(29,2,true)] 33 4 (10^21)) → rawFangClosedBelow [(3,4,true),(5,1,false)] 25 5 (10^21)
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  exact box_closedBelow_iff_raw.mp (rankSevenRaisedFivePackedV4component_13_closed hcut01 hcut02 hcut03 hcut04)

end FangRankSevenLeaf9DD2AC5BB457E307

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  FangRankSevenLeaf9DD2AC5BB457E307.proofOfStep
