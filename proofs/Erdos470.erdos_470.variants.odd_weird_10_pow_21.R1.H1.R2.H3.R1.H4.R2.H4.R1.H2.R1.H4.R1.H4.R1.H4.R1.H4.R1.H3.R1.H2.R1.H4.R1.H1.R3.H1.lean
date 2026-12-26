import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3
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

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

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

open scoped BigOperators

def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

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
namespace OddWeirdSubproblems
private def cofactorEffectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 13 missing 0 + 1

def buildCofactorCover8192 (fs : Coordinates) : CentralCoverData :=
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 8192 ds
  let low := cofactorEffectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private theorem oddPrimesBelowThirtyThree {p : ℕ} (hp : p.Prime) (hlt : p < 33)
    (h2 : p ≠ 2) :
    p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  have checked : ∀ i : Fin 33, i.val.Prime → i.val ≠ 2 →
      i.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide
  exact checked ⟨p, hlt⟩ hp h2

theorem fangSupportPrefix_of_divisibility {n next : ℕ} {ps : List ℕ}
    (ho : Odd n) (hnext : next ≤ 33)
    (hvalid : ps.all (fun p => decide (p.Prime ∧ 3 ≤ p ∧ p < next)) = true)
    (hdiv : ∀ p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
      p < next → (p ∣ n ↔ p ∈ ps)) :
    n.primeFactors.filter (· < next) = ps.toFinset := by
  ext p
  rw [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hmem, hlt⟩
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have h2' : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
    exact (hdiv p (oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) h2') hlt).mp hd
  · intro hmem
    obtain ⟨hp, h3, hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid p hmem)
    have hp' := oddPrimesBelowThirtyThree hp (hlt.trans_le hnext) (by omega)
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (hdiv p hp' hlt).mpr hmem, ho.pos.ne'⟩, hlt⟩

theorem pseudoperfect_of_fangSupportPrefix {n next remaining : ℕ} {ps : List ℕ} {head : Slot}
    (root : Box.ClosedBelow
      ⟨head :: ps.map (fun p => ⟨p, 1, false⟩), next, remaining⟩ (10 ^ 21))
    (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hproper : ∀ d ∈ n.properDivisors, d.Deficient)
    (hfirst : Slot.Fits head (head.prime, n.factorization head.prime)) (hnext : 2 < next)
    (hcard : n.primeFactors.card = ps.length + 1 + remaining)
    (hsorted : (head.prime :: ps).Pairwise (· < ·))
    (hprefix : n.primeFactors.filter (· < next) = (head.prime :: ps).toFinset) :
    n.Pseudoperfect := by
  let tailPrimes := n.primeFactors.filter (next ≤ ·)
  have memSmall (p : ℕ) : p ∈ head.prime :: ps ↔ p ∈ n.primeFactors ∧ p < next := by
    rw [← List.mem_toFinset, ← hprefix, Finset.mem_filter]
  have memLarge (p : ℕ) : p ∈ tailPrimes.sort ↔ p ∈ n.primeFactors ∧ next ≤ p := by
    simp only [tailPrimes, Finset.mem_sort, Finset.mem_filter]
  have hsort : n.primeFactors.sort = (head.prime :: ps) ++ tailPrimes.sort := by
    apply n.primeFactors.sortedLT_sort.pairwise.eq_of_mem_iff
    · refine List.pairwise_append.mpr ⟨hsorted, tailPrimes.sortedLT_sort.pairwise, ?_⟩
      intro p hp q hq
      exact ((memSmall p).mp hp).2.trans_le ((memLarge q).mp hq).2
    · intro p
      rw [Finset.mem_sort, List.mem_append, memSmall, memLarge]
      constructor
      · intro hp
        by_cases hlt : p < next
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, Nat.le_of_not_gt hlt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  let xs : Coordinates := (head.prime :: ps).map (fun p => (p, n.factorization p))
  let ys : Coordinates := tailPrimes.sort.map (fun p => (p, n.factorization p))
  have hcoords : primeCoordinates n = xs ++ ys := by
    rw [primeCoordinates, hsort, List.map_append]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun x hx => (primeCoordinates_prime_pos hx).1, primeCoordinates_pairwise n⟩
  have hslots : List.Forall₂ Slot.Fits
      (head :: ps.map (fun p => ⟨p, 1, false⟩)) xs := by
    apply List.Forall₂.cons hfirst
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp
    have hmem := ((memSmall p).mp (List.mem_cons_of_mem head.prime hp)).1
    have hp' := Nat.prime_of_mem_primeFactors hmem
    have he : 1 ≤ n.factorization p :=
      hp'.factorization_pos_of_dvd ho.pos.ne' (Nat.dvd_of_mem_primeFactors hmem)
    exact ⟨hp', rfl, he, by simp⟩
  have htail : TailFits next ys := by
    apply tailFits_of_sorted hnext _ _ (List.pairwise_append.mp hvalid.2).2.1
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ((memLarge p).mp hp).2
    · intro x hx
      have hmem : x ∈ primeCoordinates n := hcoords.symm ▸ List.mem_append_right xs hx
      exact ⟨(primeCoordinates_prime_pos hmem).1, primeCoordinates_odd ho hmem,
        (primeCoordinates_prime_pos hmem).2⟩
  have hlength : ys.length = remaining := by
    have hlen := primeCoordinates_length n
    rw [hcoords, List.length_append, hcard] at hlen
    have hxs : xs.length = ps.length + 1 := by simp [xs]
    omega
  have hnumber : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod ho.pos.ne'
  by_contra hno
  exact root xs ys ⟨hslots, htail, hlength⟩ hvalid (hnumber.symm ▸ hn)
    (hnumber.symm ▸ ⟨ha, hno⟩) (hnumber.symm ▸ hproper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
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

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

private theorem prefixCoverFromCofactorData8192 {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCofactorCover8192 pre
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

set_option maxHeartbeats 0 in
theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromCofactorData8192 hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkRankNineCofactorBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
        (cofactorPalettePruning (twoTailPruning B)) fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_105Block0 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,true⟩],317,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 2225 0x611cf0101d3faf1fdf9028f8cd89eb564cddca2ed019fdfc2c3a901a6d5f9a99501e1e7dfc9d137a8e3ce8972bac9eec54c8c87ffcd01879deea08901fdc1bae18117f0d8c4fd1ee78faae959f8f5cba501d09cc28c9d028baea8acd90198c5f79ed701d3d7ddbf932998e1c3cb64aac7e4876ba0fec9f301a6b2e4eaaf029cd6b1aba73785cf8fa310d78da0ab4be8f3c0e701c28cc081df01fd9ea6a29b028494dd88871ec3faec830194e7c7acfb01cff9adcdb721dc81e0935cede880cf01d391b4c1c7028ea39ae283029599d1c7ef2fc8efabeb01a5ecbbece301e0fea28d9f01bacfe09ea701f5e1c6bee34ba2cac39b0186b4b0e3d7018daae7c9c301c8bccde9ff1dfdd1eeb7598fb88ef3028789cfbdb121b8eda1ad0197dcb9e2a501d2eea082e101d9e4d6e8cd0294f6bd89896ab7c18dc101a5c9a7adfd7f9ae5bf8501baaccbdfc10fedcfe3f94affb684b551f5eceaa1018d87d38add0283ab9fcbd51ddabdafd101cbd4d4de8f0286e6bafecb5ca7bf83830197b9a5a3bf019eafdc89ab01d9c1c2a9e72f82c6ae9f6a94accedb02988ec3fd9932bde1e19501a8e1aea28d01e3f394c2c9718ae3b4c701ac9cc9d58339b498c7814f5ac30fd50302008905a6dcfe9f39d1dcc7fb3f9aabaeb310b7facb8f4ff497e1db2191e6feb726dab5e4ef5b85b5aecb128dc4e6b946b8c4b0954c819396cd1d9ee2b3a95cdaffc9f52df8cee6d133c19dcd8904deece9e52bdb94b6ed60869480c902c1b2ba8136ecb283dd139b9eeda947c69eb7854d8eed9dbd1eacbcba9938c1fc9f8709dfcbbbe30fa89aa29b43d399ebf7208286d5c354ad869f9f59f5d585d72b93a4a2b345a8e487a116c6b3a3fd1c8f828ab550ba81d49107c2918bff3bed90d5db5682d0bac92757b40fb8058a000601ce015cb69fe0e51eabd1ff9906fec291c12ddc8085b525df9e9df94cbcdc91ed358fcca4955bed8a98893ce7e3a7a363c5a19b974c9891adbf0e8dc3cbf30690e1e4b72cee9fd8ab15c18fead33c9ecddec762b2f689df24a8a8a8930cfb98babb33d8d6aeaf2bdbf4c6f352b9b2bae73b8ca2cd8f61e9e0c18342e4b9d09d04d9ebeed15294e7d6b9148a99f4ed0c8db88db132eaf681a51bbde693cd429ba487c12395fd96db49f3bb8acf32c6ab9cf759a3e990eb3a9ec2a08560fc8093f941f6d9a3932753c40fa701c8000b078601eef891c88b02b7ffcb9fff0185baf8c0e701cec2b298db01f7948cc19f02c09bc69993018dd6f3b9fb01d6dead91ef0287cc82b3c70bfff5fcbb019e8ee9aca301e796a38497028fe7fdacdb149bf0f5cf01a6aae4a5b701efb29dfdab71cc97e1e501bad3d1b9d9088efedac15196b8b2b579e892daf901c2efccb2ed10aaf9d3d559b2b3abc9018aa088cda101d3a7c2a59520e2efc5fd69eaa99df10192bc83c6b501dbc3bd9ea928feeabf917286a4978501bbc7eaa4990284cfa3fc8d528ad19cf5019b928af4e901c3e3e59dad028ceb9ef5a15aa6cc968901a3ae85edfd01d49bdb8fd5029da394e7c96adec288b101b3e5fbe0a501dcb7d688e902a5bf8fe0dd72fabd81c501bc81f6d9b93e9bf0bdf30187a3aa95e70299b29dc5cf1de6918ec346b7ebb787018fbfa58efb02a1ce98bee326828c87d756efe1a9af019ff79b81a302b2868eb18b36ba81f9ff5f8bdca2c301a89395fab702baa289aa9f3ed5fcf3930285c3bce6cd09f7b0afc1019c86a3dfa901e58dddb79d028ddfb7dfe11293aba8d501a4a29ed8bd01eda9d8b0b16fc3d294eb01b8cb8becdf0686b98dc74f8df2e5bb0295fbb2d8f51aafa6a1e901e19ce695a34f48f60ee203c0000b0784011b078001168cabc6c512dbfdfcb90bfba2e8a108caf59e955ccbe29799599bb4cd8d52bad9b8f54f8aabeee91af8ecd48317c8bf89f710e7e3f5df0db7b6abd361b8a3a4d75e87f5dacb57a79ac6b353f6ecfca724d1eeeeff21a1c1a4f31ac0e690db1790b8c6cf069ed4d49302eea78a8761809ce1af5dcfef97a329beaffcbd268e82b2b11fada79e991bfcf9d48d0b8b95e1d107dae897c57a8d83ad62bcb0a4e12eaaf189fb2afac3bfef2499e8abd720e9bae1cb51caccb2a54e9a9ee8991a88dfcdb32755ed0fa601c7000601ce0119e5f6968714f69c8ea30b96e7fedb06a78df6f754c9f1dca34fda97d4bf45fae3c4f7418b89bd930baac9b39106baefabad63ace1a8855ebd87a0a1468ec4f9ad419eeaf1c937bfb6e28132cfdcda9d558595f9c55095bbf1e146b687e29941c6addab52997ebb3c124a891abdd1ac8dd9c9515d98394b146c9e996cf41da8f8eeb37fadaffa3338b80f7bf1adcbed0cb15ece4c8e70c8db0b99f079dd6b1bb388ebcb3d9339ee2abf529bfae9cad24cfd494c955c0ba96e750d0e08f831af0a085812752850f950302008901cc000603ed0101d2acf58ea901bf97f4caa50198edf3c29d0185d8f2fe9925eff0aa8512daefe68102b6f3b5acb902a3deb4e8b517b8adaffd04a3acebf902a8bbf2b2b10295a6f1eead01b5bdef9a9901a2a8eed6957bfeedce8d68e9ed8a890284c0d08fa701f1abcfcba301cb81cec39b01b7eccdff975883cbab8344eecae6ff1ec4c9def70bafc99af349cc88b0fb36b787ecf7108d86e4ef02c7baccefab01e7d1ca9b9701d4bcc9d79301ae92c8cf8b019afdc88b871ea5bfc2e30b90befedf02afa984c597029c9484819301bcab81acff01a99680e8fb0182ebffe0f36fd6ff9cef01adf3beb2f7019adebdeef374b4bce6eb619fbca2e701b6b9ced302b8e3ffd98f0292b9fed18701ffa4fe8d8350b99ac3e13da499ffdd16fa98f7d503e598b3d101eebedcadfd01dba9dbe9f901b4ffdae1f101a1eada9ded01e08799b3f501ccf298eff101a6c897e7e90193b397a3e533ca94cfd120b5948bcd02c4cdd9d28502b1b8d98e810182ccf5c4df6fb7f580db498df3f8d335f8f3b4cf02a0d2b7aefb028dbdb6eaf701e793b5e2ef01d3feb59eeb2592d1d5c911fdd191c502b69696d7fd02a3819693f97495b2cad76180b286d301fcd7958bf14f47d00ed10302008903c300052e01192c01070801050701040003030303030700180101000100
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block1 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,true⟩],281,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block0 (.nil))
      38 3259 0x519e8010519de0130bceed3d33bb4e4adff05a3ea90d7109bdfeb8346f3acaedf05eabcb78b1bdaa7ebe326d29dc68f068de5caa51185dba4d126f5c6d9a931edbcb3d51cc4a3a5b127bc98ffdd3dac84b4b548a3fa8ee149b19edbc908a8aee3f51e989a98cd29908ff2f913e6f6e4d51edeecbf8134ced7f3d93fc6cdce851f8295d29b29fa8bacc73fe9f6e19f4ae1ecbbcb35b8d3ada740b0c987d30a9fceeaab1597c4c4d740d3f29aed4bcbe7f59915baedd7f120b2e3b29d4bef9188b30ae6a190df36a2cee6f5277f9811d101c800060a920134ecb0a5b926bce2e6bd09ddc7e8c548e9ebe2897be8a79d40888ca0e123a8f1a2e914f9a3e3ed0de1bd84af4cede0fdf3308ec5fffb21def8c0ff27ace6bed318fd98ffd749d9efba9f3baaa1fba30d87c7fadb4c93ebf49f2fb4d0f6a7218583b7ab26d2f1b4ff18a3a3f68348fffab0cb3ad0acf1cf33b8c692912588f8d39508a9ddd59d47b681cee14d83efccb53ed4a28db921f5878fc113c5b9d0c50cadd2f1874bb9f6eacb2edadbecd320ab8eadd71993a7ce990ae3da8f9d03cbf3afdf2775ff11bb030200894d90a5f4eb01d8c2d2f4df0a84df86c70195b78c86bb76bef8a0ff0f9ffea9f333b3b1b2db01bee5deb2cf01c99c9cf9a761fda3829b018690d68b831ef1dc93f701f2caefa5bb018babf5aeaf01afbfa8b79748a0aec08b018df9c5808526dacb88f94aedfe91e101d6a0ab91d501b7a897ac9950899db58d749cd0bdf50cfdd6c6e917b4958dc101a2e6c28db501c6f9f5969d5fdafb9f9140e2e7b9d501cc9594b9c901f0a8c7c2b1018989cdcba51cfadc9fb901a8ad899fad01ccc0bca89565a1c2b18946a9aecbcd01d1dbdbcbc1039de7dda9018ed094dd9d019986d3a3f531e7d9ace955fb8cb5d101e1adb9b5c501c2b5a5d0895b96abd8fd7fa9dee1e5188ae4ead95de3fbaad301e996a8aac71ad8b4bcaf01a68ae1bca3018792cdd6e71ff3d3dfdb448786e8c301cfb9b3e8b701d9eff2af8f72d0f8b8830196e4abc0eb2fc5b1c9df10cd9de4a3019bffcae49701c092fdecff58f483f5f3019ecd9ab5ed37aea0bee15bc1d3c7c901e6f480c7bd01c7fbece28160dcf2eaf50184f0a5f3dd1dd1abfcd163aac2bccb01eedcefbcbf209efbcea701abd1a8ce9b01f1aabf8e95018a8bc5978901cfe4dbd7834f6eff118c0302008901e498c2fa8901f0c0a5a1c5128d9fc5fd1eb581edb95bfbedb2e568a3cfdaa10180f394a999018d9af6d0d542c58ccedd4eeceef69967bcb3c59173e495eccd01b1ab81b1f901bdd2e3d9b501d6a2a8a8ad01e2ca8acfe901e8ddfbe3c701f585de8b8316d2d8afbb22fabad6f760c1a69ca36ce988c3df0185b8cd92d70191e0afba93478ac5b89b53b2a7dfd76c81ecaecf78a9ced68b01b5f0ba9bb701c2989cc2f301dae7e191eb01e78fc3b9a701f1e8edb6c3078e85b3bf1fddca82b72c85aca9f369cc97ef9f75f3fa96db018ec3bee5d3019aeba18d8f5095b78b975cbd99b2d3758cde81cb0181b4c0a98701befbabeeb301cba38e95ef01e3f2d2e4e701f09ab58ca301f6aea6a0810bd3be9cfd24a382ebf530cae593b16e91d0d8dd7ab9b38099019388f7cf91019fb0d9f6cd54daeff4d56182d29c9179d296eb890185f9f992c501c3c0e4d7f101cfe8c6ffad01e8b88bcea501f4dfedf5e103f194deff1098f786bb28e8bbd5b335909dfcef72d789c29b7efeebe9d70197ceb0b8cf01a3f692e08b01aa8a83f3e901b6b1e69ba501cf81aaea9d01dba98d91d901e1bcfea5b701ede4e0ccf301f3f8d1e0d14f69f010f808c0000501cc01ac9d9a8f0dadefa8ab21b193c4e32bb2e5d2ff08d7d3e18b12d9a5efa726dcca8bdf30de9c99fb0badaf84c915af8192e529b2a5af9d33b3f7bdb910d8e5cbc51adab7d9e12edddbf69938dfae84b51bafd2d9bd25b1a4e7d939b4c9849143b69b92ad20db89a0b92adcdbaed53edfffcb8d48e1d1d9a923b0e4c3f72db2b6d29341b5daeecb4bb7acfce728dc9b8af332dded998f46e191b5c750e2e3c3e32bb1f6aeb135b3c8bccd49b6ecd98553b8bee7a12e87d1d1ef3889a3e08b12d8b6cad927669e10d901c7000601ce0131d1a7c7b512c7d2c5a92ad2e0e0d10bc98bdec51cd5d3938953eab6b0bd15d78caca54cebefc9d93da78588d31e9db086c736a8bea1ef179ee99fe328abb0d4a709a1dbd29b21ace9edc302a394ebb754d2c08b8f35c8eb89834dd3f9a4ab2ecaa4a29f3fd6ebd6e320cd96d4d738d8a4efff19cecfedf30a89e5aced419ec8caa1038b9ec6893aa081e3bd4bacc998812ca2f495f544ae82b19d25a4adaf9115dfc2ee8b4cf4a68bbf0ee0fc87a745f5dfa4db36b0f4e3d517a79fe1c907e2b5a0c32761d910c60302008901cc00060cae0101b5fa9a95bb509df99def019ac0f9c1d734e4d8ca8b63ceb89a8f0293cdd9b5c3489597c6ab01f894b8e1df01d4d2b6b6b76ef695beeb01b99995e2d353bcf4eb870182a6d4bb8b1ccab3c3bf66edb3e7a7019192efdb5990e3bdb502899084d8e93dd7c2e9d101edd6e4858506e581c28901b6e4a2ddbd028187a381a5019bab8289d977e8ffdeb1128cdee6e55cafdf8acd028caf80a68125bd9de38501d5bcbefeb90a83fd8fa101ba839eaad501b599b8a0a94fbd97a8dd0199e097ccc53483f6d4f962edd6a4fd0292ecf7c0b147b4b5d19901f7b3d6eccd01d3f1d4c1a56e95b3c9d901b8b8b3edc152dc92f5f50181c5f2c5f91be9d1cead668cd1f29530b0fac958b081c8a30288afa2e3d73cf6e0f4bf01ecf6828ff306849fccf701b683c0e8ab0280a6c18c93019acaa094c777889de99f11abfcf1d35bcefd95bb028bce9eb0ef24dcbbedf301d4dbdd89a709a39b9a8f01b9a2bcb5c30291a28d839d01abc5ec8bd101f5e8ecafb901908ccbb7ed01bef6ab87f1599a8a90a501a3bd8ab48d3de0e9bcc10195e0ba8a9b30849992cf7aa799b6b714caf8beeb6ccac98cc506eea894f95eedf8e2d34f55a50ffc030200892ce09588ab4bc4edadb72bc8aad7cf4aad82fcdb2998d5f69747fdae9ba32880ebc5bb46e5c3eac727b4f6ad8d4699ced299269d8bfcb14581e4a1bd23edb79af942d28fc08522d5ccea9d41baa58fa91cdeb8f6d13bc3919bdd1bc6cec5f53aaba6eb811996f9e4bd37fbd289c917ff8fb3e136e3e7d8ed17b39a9bb33697f2c0bf169bafead73580888fe313ebdb899f32d0b3aeab12d3f0d8c331b8c8fdcf1287fbc09530ecd3e5a110f0918fb92fd4e9b4c510a49bf78b2f88f49c970fd8a6dedd27538d0ff2030200891dfba1cd913de1d0c6f51eadafb3fd3e93deade11f91cb81d53ef7f9fbb91fc3d8e8c13faa87e2a54f9d9f9f971082cf92bb4fcfad868310b4dcf9a750b3c8d3db1198f8c6ff50e5d6bac711cb86adeb52e09bbce313c5cbb0875392a9a3cf13f7d996f353f6c4f1a714dbf4e4cb54a8d2d893158e82cbb725819a88a944e7c9828d25b3a7ef954599d6e8f92697c3bced45fdf2b6d126c9d1a3d946b0809dbd56a397daaf1788c7cdd356d5a5c19b17bad5b4bf27adecf1b147949beb955787b3a8872750960fe20302008961c2e7e0fd01ced8ba9ea9018694b2ebc101f3aa85a8ed01cfb7c980c919ddef90b501f489948b8d3eafba9af90188b1df92a101f5c7b1cfcd01ad83aa9ce5029a98fcda9101f6a6c0b1ed40cce6c1d9029af88bbcb1659eb1cc9d0ab1c4d49377c79791bf2f838fded7019c98e29c8378a6a5f3df01e5bbf8b18b019cf7f0fea3028a8dc3bbcf31a0bc85b7019eb68ec2e355f2878ffb01c387d9cda7019f959da583028caaefe2af01c3e6e8afc70e8d8ebfb37efeaae7ff01ec93fda5ab01a3cff5f2c30290e5c8afef01ecf38c87cb3799b297b70291c4d7928f5beafda1fb01a5eda299a3029382f4d6cf01cabeeda3e714e593b3d30293e283b8ef5e88a9c8db15c4a295f30182d9f4d39f27ed87db95019582da98c14cbed2e5d901b9d4a5a3850195e1e8fae10282f7bbb88d01bab3b485a504d9da95914edbff8cb901bbf1d1c9e573adca96fd01e0c39cd4a901bcd0e0ac8506f786bbf101e1a2abb6c92bc8d1c6b501f3cb90fbeb3df1b78bd702989cdc86af62c382969b3ed0c5edf701abe698aba363a290f8bb01d0b7e3b5e775caf6bddd01e2e0c8fb89019a9cc1c8a10287b29485cd01acc5a78dc30299daf9caef01beee8cd2e54f4de20fcd030200892dc6a5d68552e3abdfb93ba6a19ee160c3a7a89556e698b0991a8c87e68d02cefda5b527ec83aee93abac6b3c35fd7ccbcf7489ac1fc9f0bc0b1b29301e3a2ba972780a8c3cb0fc39e82f334e0a48ca754a387eebf17c8f7a4b30bece3db25a8f2ed8f1bcbe3f59340e8e9fec729abdfbdef4ec8e5c7a36197a8cbfd24bd9881f10d808dc199329d93cacd28c084d2d14ddd8adc8536a0809bad5bbd86a4e10c94b2d5fb31b1b8dfaf19f4ae9ed73f91b4a88b51dff7ace51585e6e2d927d4a9e7b3274bbe0fc3030200890303030be30031010114200107010103040003030500130101000100
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block2 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,true⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block1 (.nil))
      41 3860 0x1e8e93e6b33cf7a6ebff37aa85b9b712f3d181a326c2a1a1df028bece9cb3fde92f4e31ba7debccf098cc4a0c527f5d7a69122a8b5f3c94191c8f99511c0d1dbf130a9e4e1bd2adcc3aef506a68ef6e122a8ecd2c94191ffd8953bc4dea5cd178ea9edb92adcfa8df506a6c5d5e159a4a3991fc2b7a8e50da79d8cdb2c90b092a726c38edfdf028cdaa7cb15dbaac88734c4bdcdd32ef79c9b8b0ac0e7e2f73bc59584cd178ee0ccb911c1bf99f130aad29fbd1e8fb883b33cf8cb88ff2addb0ecf527019f8812e0030200891fc0efbef537e8e4aec168b8ce8dd90180e0c2fda52f92a383e147ba97f3ad788a81d2c50190b1f6c2914eb58a8db966dcfefd850197ace8dc9d01afd4ddcbe95e86bdd2a576aeb2c1f101a6fe9ca18901bfa69190d565ef97b4db7e978ca4a701aee6f683bf01c78eeaf38b75c0caf9c7018de8bfe99301beb8a9c8ab0bcab690b70194e3b2839f01ad8ba6f2eb12c5a8aac32aed9d9a8f01a4b4e5c88b01bcdcdab7d72296dbefaf3abed0defb27b5fef8e73fddf3e8b370adddc7cb0188d5d2b7973787b2bdd34fafa7ad9f7fff918cb70198a785fc8356aa99c7ab6ed28eb6f7019fa1f8968f01b7c9ed85db65fbcd8c977ea3c1fbe301aef3abdafb01c79ba0cac76de4a6eecd01868c9bde9901b6dc85bdb103ee9285bd7db5dab3b90195ddcfa38501c6adb9829d13bfc5caa9019cd8c1bd9101b580b6acdd1abab7e4b532e2acd48101aca9f581fd01c4d1e9f1c92a8beba9a142b3e098ed01b492cee4b301a4dbacbf31f4c58bd74a9cb9fba301c3e482a99f10f68ef1ab41c5f8d0c359ededc08f36f3e49518dee8d3e149aed2b2f961d6c7a2c5089fcdc6cb20c7c2b6970192a6b181dd4f0198c612d704fb00080daa0111a8f181fd128bf9f49113d28bd8b914b594cacd18a4c185b11987c9f7c51acddbdbed1bb0e4ce811be2a9878b1cc5b1f99f1e8bc3ddc71eeecccfdb22ddf98abf23c181fcd3258793e0fb25ea9cd38f30d59991a731b8a283bb32feb3e7e333e1bcd9f737d0e994db38b3f286ef39fa83eb973add8cddab3b8ed196b53bf1da88c93db7ebecf13e9af4df85428aa199e942edaa8bfd44b3bbf0a54596c4e2b945c8899bc346ab928dd747f1a3f1ff48d4ace4934985f19d9d49e8fa8fb14a9abec8bb270181f911e901c900060a8b012ca1c6c5b745cff7f3d32cc2a7fceb45f0d9ab872d83eaebd346b29c99ef2da4cca38746d2fdd1a32db4fcfee146e3aeacfd2dd5deb69547848fe4b12e97a1a4fd47c5d2d3992eb882dcb147e6b48acd2fdbe9f1b5498a9b9fd12ffccba8e949aafcd78530be8e97d149ecbfc5ed30deefcf854a8da0fda130efa0aadf4a9dd1d8fb319081e2934abeb390af31d1c4d0fb4afff5ff9731f2a688af4ba0d7b6cb3282d6e4894bb18892a532a3b89bbd4bd1e9c9d932b3e8f7974be29aa5b332c499d2f12778c711d40302008912afb5dce504d4e59df101d6e0d99dc901c98688ded50184c0f6a49176e6a5e59d5bb184e7b54dd6b4a8c17ba2e2b5a96dc891f6b55292f0f8cd44b8a0b9d901edb4a2fcd501dfd9d2bde101c4a4b1bff901b6c9e1818538fbeea2eb2ba19de3f70febfce68f0291aca79b01ab8daeea97019db2deaba30181fdbdadbb74a2eceec701a1ef9afbaf019494cabcbb78dfa9bed36b84d8ffdf26bfc6c59b18e4f686a701eaf0ea85ff01dd9699c78b018694dfaef778ba8ef0835d84edf29b4faa9db3a70ae58af8e301eacbcfb7af01cf96aeb9c701c1bbddfad301c6f789fb01e1adbbc8c701c5f89acadf01b89dca8beb73d8b7d1a765fde792b34ac8c694cb3cedf5d5d701ace197f4fd019f86c7b6890183d1a6b8a175f6d5f9ad31b1c3bee923d6f2fff508a1d2828d01e88896c0d92893afd0811ab8df918d01ecc4d390e501deea82d1f1019aa4f097ad018cca9fd8b97194fedad163baae9bdd01d3add0bb8301c5d2fffc8f01aa9ddefea7019cc38ebfb357fdfc84ef4aa3abc5fb2eee8ac8932193ba899f019186dca8c50183ac8be9d167f6eaebe95a9c9aacf501ca8fbccc9b01bcb4ec8da73ee6f9af8d4f71b311a303020089228b9be9c70c96b0e3cb01d293a59ff301bc9eba99f74ed6a2fc8b38e1b7f68f0cf7e1ea9701e8e9c1acbb01a7ecb1a1930191f7c69b97668df08f9f50998589a301d4b7b8b3d701bec2cdaddb0192d8f7a1e37ce48c9be771e9d6d8e95bf4ebd2ed308b95c6f51a96aac0f9019eb4ddebad0188bff2e5b15cd69cd9b946e1b1d3bd05e4a1c89501e1d6818ab901b5ecaafec1019ff7bff8c532afa8dad91cbabdd4dd01e2b7b2918501ccc2c78b891fc081ef8d09cb96e99101cfc88ba5b901b9d3a09fbd4c8b8981d136969dfbd50aacc7efdd01e69ea7b28101a5a197a6d9018facaca0dd63c2d694e54dcdeb8ee901d1ec9eb99d01bbf7b3b3a101908ddda7a97a98f2a1ad6f9ebcdeaf59a9d1d8b32dbffbccbb17cb90c6bf019be9c3f0f30185f4d8eaf75a8b82deff449697d983039987cddb01df8ae78fff01b3a1918487019daca5fe8b2fe48ee09f19efa3daa301dfec9896cb01c9f7ad90cf01befcf7cdd101a9888cc7d57d9eb6bbdd67a9cbb5e101ebc7fee09501d5d393da9901a9e9bdcea10193f4d2c8a50188fa9d85a77385b1ffab479bdbf3b331a6f0edb726acbbaab910b7d0a4bd05bd9ae1bf4f6c95118f0302008930d9b3e2c123f8ca87a50ab6f6d0ed50d498f09110f088a885048f9ecce93dcbd790f130eaedb5d57bb2cae74798d4ea8b2dd781b3d320f697d8b73490938aeb27afa9afcf0dedd5f997018cec9dfb47bbc890b33adadeb59721998afedf14b8a1a3c327d29cd5f71af1b2fadb01afdfc4a347cd81e3c717ddc6f8d90afcdd9dbd44b995e1c537d8ac86a94af2a7b8dd3e91bdddc124cfeaa78917ef80cbed3afdd1dbbf2e9ce880a314db94c9eb07faaaeecf2b88fbfea11ea892a38541b6e3b2d72768b910f00a85000601ce0139a9a8c2fb32e9a2bdc725e996b2df1fa990adab539e8ffb874cde89f5d33fddfdeaeb399df7e5b735fdf4e2dd2fbdeedda922bde2d2c11bfddccd8d4ff2dc9ae949b2d695b53cb2ca8acd35f2c485992fa78da2a128e7879ced1be6fb928515a6f58cd1499bf4daad42dbeed4f935dbe2ca912f9bdcc4dd2bfbd9c28325bbd3bccf18bbc7b1e711fbc1acb345f0c0fa8f3fb0baf4db32b0aee9f32bf0a8e4bf28d0a5e1e522909fdcb1159093d1c90ed08dcc950bb08ac9bb04f084c48701d081c1ad2763e810dd0302008901cc000501010363a4c8c6d578c6b4b5a101a38a8c92b901b8abf8818512e8d1d6c1288abdc58d52ce95a2a567f08190f10181dda5c9d90196ff91b8a501c1c2e995bd01d6e4d5848931a1aed9c546c39ac8917186f2a5a90186a8de93f50983b3a1bb1ea59f908748e8f6ed9f5e8ae2dbeb01c8b3fe84e701ddd5e9f3b3028899c1d0cb0dceebebd727bc90a4bf3cddfc938b67a1d3f0a37cc3bfdeef01e6ecdb87eb01fc8ec6f6b716e5dd808f2c87c8eedb64adcaaac779cfb6999301a4938df6ab01b9b4f9e4f713f1d3bab32993bfa8ff53d797869768f982f4e30182e6a7adcb019888939c9701c2cbeaf9af01d7edd6e7fb32aab0bdb747cc9cac83728ff4899b0187b1dff7e70a8cb585ad1faea0f3f949f1f8d1915f93e4bfdd01c9bcffe8d901dedeebd7a50289a2c3b4bd0ed7edcfc928c59288b13de6fdf6fd68aad5d4957dccc1c2e101e7f5dcebdd01fd97c8daa917eedee4812d90cad2cd01bfd7e1b3d301d4f9cda29f01ffbda4ffb704f2cf9ac36f9beac3bf0184bdd6b28b01af81ae8fa301c4a399fdef46fdef8bb55c9fdafa810186e3b2d799019c859ec5e51edff3d3ab3481dfc1f701c6c8f6a2fd4f579210920302008917bb9afba555c4ced8d91ac5c7f3c158cefbd0f520daa1e3f9039adeb1ad23e4cedc9506a58ba9c9538ea0e0a335ceddadd75698cdd8bf38d98aa5f364b0b8f73eede496ab03eeddb19341f8918ec713a2be8a9f51abf1e7d316aceb82bb54b69edfef1cc1c4f2f35acaf8d0a71fcbf1eb8f028caeb8c34ef5c3ef9d31b680bcd151fff0e7b934c0adb4ed5894cad7f13ad587a5a55b9ef7d08d3ddfb49dc12effd2c49b11c08f91cf3289ffbcb714cabc89eb05eadab0c543f48e8df93594acb4d32754f310880302008939f19a8cff1f9fe7fa9b46fd8cd2f32cabdac08f0494e8e0bb46c3bfcbf711a0dba6af53cfb291eb46a6d988b92bd5a6f5d553b2cbcead38e199bbc910caa7dbf552f8fec7b11dd69aa1e90384e88f850291ce818d44c0a4ecc90f9dc0c78151cc97b2bd29b5a5d2e90ee3f3c08536c19898dd1befe685f90ec78cfcc750f5e3e8831bd2ffc2bb0181cdafd735eae4cea31b99b2bbbf42f6d7949728a5a581b31afccbf8812b99e59d2888bebdf50db78cab910eb3a1df42bd8a8d9b3594b183e92751f40ff803020089769982d5f344d4d6d3e701fea8e183af01cce4b581a301f1ebbbaac701c0a78fa8bb5d9eb7a4a32bda8ba29701ccb3caa08f019aef9e9e8337e6c699eb06a29a97df2ba9a0c1830296c1d6f2d701b3b8feeebf0181f4d2ecb301f7c0ee859d01c5fcc2839162f3e9fef931afbdfced56b6c4a69124f298a48501dec6a2d3cd01ad81f6d1c130fed39bd9029c9789cdad01b98eb1c9950187ca85c78901acd18bf0ad7b8cdfeea1188487ea8902839cbe9bdd01ddb3e2b09101abefb6ae8548e6dea9ed17a2b2a7e13ca9b8d1850ae58ccef901c4b996fec10192f4eafcb516f1c7c6cd028289fdf8a1019f81a5f4896dbcf9f1fd0192c4809ba160ffd49995029ad3dec8dd01e98fb2c6d141feebabdb10babfa9cf01ca8ec9d9970198ca9dd78b01bdd1a480af018c8cf7fea329849ffa8b02949cd6abdf019899b2f5f766d586f3eb03ccaeefd301eee4e5a1a70293ebebcacb01e2a7bfc8bf7f9ee7c4a74ddabbc29b01c3a6d6db850191e2aad8f92ed9d2d4e10299f28986b5229cacfbf9028db4e3adcd01aaac8ba9b578e7dfa7a901eeb3fac09301bcefcebe8759e6f6b9ef28a2cab7e3019deee5d0cd6caab9cec101e1f6d4e7ab4f4fba0fe3030200891ebc8db08b2fcda8f3d751efdffaef0392cee3db58e8d8b5d70a8bc79ec32cadfea5db3dbf99e9a74687e7cb8d5799838ed919cd8dbb912adea8fedd20c685f5f931d7a1b9c553f9d8c0dd059cc7a9c935b0efa6b146c28ae9fd08f69596b51a87b0da810fef8dd19d2180a994e943a2e09c8154b3fbdfcd5cfcc9c1b30e9fb8aa9f30c1efb1b741d38af58337bae7ec9f48cc83afeb0b808ddca31c91a99fef24d9f781d535eb92c5a1588dc9ccb909b0b8b5a511f986978b238aa1dad72bd2efbcbd274d900fd9030200890303030bdb00500101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block3 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,true⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block2 (.nil))
      46 3890 0x515dd01a3ced9b2f9018acaccc4f558c2b2e8ed3fbea5fae90184f4e2e6d56bf0d5f8d139e8bc9cc920e4afaec547c0f5ce8d2ebce8e08901beffcc968101a5fbbfa7fd28e6ff81e90fe2f293e501a0a5d5c9dd0187a1c8dbd919ba83dbd735f6edd30190f8daa3cb77f4cdb5c701bdab8aa1b301a4a6fdb3af729ee3d7a7599ad6e9a37ff79d88eb66f3909ae734eaf6bedf1be6e9d0db619da6bcc7489999cec31690fff2bb01bfd7f096b7018aa6d2d19371a2c5e38f3f9aac878726969f99836bccdc84ef52c8cf96eb20c0b5bae307bca8ccdf2e98eeeca71594e1fea301a5d7c5b49b018cd3b8c6970fbef8a08301b985e8c3ff0186fdcee7f76df9c1f9f311fcf9f101a9d8ed9ded77d0d3c1e55eccc6d3e101a48383bfcd018afef6d1c958f6dcf5c13ff2d087bd66cf96a7854dcb89b9811bc2efdcf902bee2eef547f59fdae12ef192ecdd01bfb3f6a2d501a6afe9b4d138c8a4b4cf1fc497c6cb01b086fafcc3019782ee8ebf19eeade8ab6aa0faa70191ad84b09f78a8f7c29b0ac1b2c29901b488a2e695018280898a8d68fbfc9c8901bddfb4ae8701a4dba7c08336f3e2c0814f01a68e138c0302008931ebd8d1810f85a3eaa50b9e9ec6ed2a9dce8a9141cef386c51ee8be9fe91b81b8fcb13a80e8bfd507dadbf7a726da8bbacb22f38697930cd1b0b717bdf6aceb36bda5f08f32d6a0ccd70fefebe5fb3784ab97f3149df6b19710b6f18ddf2fb6a0d1830581e1a3b7248190e6db209a8bc3a33f99bb86c70cf3aebe992bf2de81bd288bd8de8505a5a3f7a91cd6c8f3dd3bd5f8b78137eef393c91588beaced24c8968ebf01e1e1a7e33fe0c0aeab1cfa8bc7cf2cb9e3a9a109d3aec2c5199386a4972701a2cb12fa030200890a91e9ed977fdaf4d0db01a488c5a3e352ed8b93a74aacf2a8fb01bff5fd8cbf1dbf88ebc701938893cf8b03febeacc379c7c99087019df599e38f4cd9dfd2d34499c6e8a701b9e2d1cbeb17abddaaf3018cf4e88eb774e8cc9976bdf3afdd019aebc482e549d089f2a9418ff187fd01b6d8fbebc114a287cac90189eb92ae8d01c1c681ffc570aac7ef890194d898c29143bcdeb1d53afcc5c7a901b0c5d0aaed0e8edc89f50183d7e6edb901b59faafe9d6483f0ede10188b1c1c0e9379687b0ad2ed5eec68101a49ef9a9c501e88588cd77b18fec9101af8bffbdc95df0c5ad8d01829e9680953182dbefd928c2c385ad019e8bcde8f101c2b99ebbf9719de4abbd01ac82a9dd9f5ae6efcce37f94c09feb2df9868faf25b8eda583019b81f888c701bfafc8dbcf6e948ecb9301a5eefe9ccb54d3c48c8f798194df9727e5dacedb1fa5c1e4af0194eeccc7f301b99c9d9afb6880e38abf01a2e5a8bca151c9eeabe575f7befeed24dc84eeb11c9bec84850191e4f6e7c901b692c7bad164f78daa95019fdbd2dbf74ec098cbbb72ede99ec321d2af8e875cb6f4bfe90b9bbaafad45ffffe18f4f019bf612f208a700090dab01d094a9af2c85f19fcb348bcf948313dbd0929f03b78cf9ab2bece9efc733f2c7e3ff13c2c8e29b27ddb79da907adb89bc50fb3968ffd37e8f3869927c4afeda50794b0ebc10f9a8edff937cfebd6952792a18d9d06e2a28bb90ee7fffff1379ddcf68d26f999dd9906c99adbb50ecef8cfed3784d5c68902b9e889972aefc4ffb332f5a2f3eb12c5a3f28702a0e0d9932ad6bdcfaf32dc9bc3e712ac9cc28326c78afd9106978bfbad0e9ce9efe536d2c6e6810287d9a98f2abdb69fab3ed8a4dab9270184e9128201c800060a8c0134e9b2cd8d2ac6b1a7e11680aedd890bddadb7dd22c79aeb8118a499c5d503de96fafd43d489c3d13ec2c8f0fb349fc7cbcf1fd9c580f715b6c3dbcb2ca0b18eef21fdafe9c30db7ad9eeb0394abf9bf07dc81cad747d1f493ab338bf1c8d328e8f0a3a73fd2ddd6cb35afdcb19f20e9d9e6c716c6d8c19b11b597eec5079296c9993ce587ecc132c286c79549abf3fab93f88f2d58d2ac2f08ab5209feee5891b8eae92b310ebaced8746be9e90af3c9b9ceb833789dc98ad2ce6daf38127d59aa0ab277b9c11ec01c800050dc30181c189ffa722e9a1beab4dead3c0b301d7c3ee83b701ceeee9c6cb70978185cf019b98b387d73cc0cac6db018199a5d19322c1bd90974dc2ef929f01d79c89d5a301cec78598b76fef9cd7bb019af0ced9c33c98e698c70cecf1f8890196c68cbb8d01c1c7bebd9562efd5fc995a9ad1bfad01e3f3ec82b126c49b80b901b09db5c3bd0cc58dc9f501969ea88cf901c19fda8f8162c7f1ce8559f2ed919901e3cc87d49d269cb6d2a501aff5d195a90bf5c4edcd0195cedfb0d101c0d091b2d961f8a8f1dd59a3a4b4f101e2fcbef7f525ccedf5fd01afa688b9810bcde0bfb90195a6fb82bd01c0a8ad84c561d0c4c3c958fbc086dd01e2d4dac9e125a589c7e901aefea48aed7fd2afeaaf20fac7a9b34bfbf9abbb01d5d593eebf01cd808fb1d36ea8a6f0d70199a9d8f2df3ad1f0b1e37faacbbc9b20d2e2fb9f4bd494fda701d5adafc0ab01ccd8ab83bf6e80c2c2c3019981f4c4cb3aaa8c83cf0afe97e3910194d7b2a69501bfd8e4a89d6180fbe7a158abf7aab501e28591edb924d5c0ebc101aeaedbaec57f82e78e8720aafecd8b4bacb0cf9301d585cb929701a5d9d6f1d94781eeb0dd17d5fa909f4f73f411bc030200893f90e895dd01d9bbb7d7c934fbc18fa101cfa690d18d20d0f382a901bafbc2c49516bbcbfbed01b0e69bbdd901d09bd3c1c17dfbd89dad01c686acbb8573e6b196f101b1dbdeae8d5fbbe389f901a7c6b7a7d155a6bc83bd2c96beb1b301c6c18df39f228197aaf701bcabe6ece30dd6c99dff01a88198dfeb03c1a297c3019debf1d9af01bda1a9dd976b81aeb98301b38c82d6db60ec87b2c7019ee1b4c9e34cc1b9a5cf0194cc8dc3a742ac929f9306a1eae8df01a0ccbaaacb01e8d78ec8a30196b793a48f01d4acc0bbab01828cc5979701ca9799b4ef77f79e90db0197acd694c3458cdaf0af018d97af8e873af7b3e9f378ece1818f26cce5dcfb6ed7b9fad31cb7bed6bf01dff28beab5018dd290c6a101d5dce4e3f90183bce9bfe501c1b296d7816f929bb2ed01b79cefd0c564fcf4acb10184b2acb0993292b18c857a9d85a9dd27fd8a85c965f2b79ce513d2bbf8d15bdd9096a909bd94f29501ccf7e2868b7ad7e6e1f701c2e2baffcf70c2bfdbbb01aeb7ecf2d75c97f1cec301a4a2c5ec9b5282cac88728f2ccf5fd01c39d9cb7e91edda5efc101b987f5b1ad018ff7f7dfa33dd7fcbb8f14c7fee9854f6ec811a806ed0005058601f3919c9b43cfa6d8e701eee695ff09cafbd2cb3097e781c737f3fcbe9347aca7b7ab4f88bcf3f72aaa91f49d3286a7b0e941bed2aa81499ae7e6cd1ecee7d9c926aafd969535e3a88fad3dbfbdcbf9079893a4a10ef4a8e0ed1eacd3da852688e996d14cd5d4c5cd0398fec69912d1a9bfb11aadbefbfd46e7ffb8a34ec494f4ef0ce3d4b28714bfe9eed33b8cd59dcf42e8eada9b0188aa97b308e4bfd3ff359f8090a53cfb95ccf14cb3c0c68902f6eac6d52fb1ab82fb378dc0bfc712af95bfed276ae1118701c7000601ce01338fb5d2b934f99dcbbd38ccedbdc53ab6d5b6c943c7dd93dd45b1c58ce1498594fee94aeefcf7ed22bdef9baf24a7d794b327fba786bb29e58effbf32f696dcd334dffed5d738b3cec7df3a9db6c0e3019ae2ad9b0384caa69f06d89a98a708c28291ab11d389eebf13bcf1e7c31790c1d9cb18faa9d2cf43959fa89144ff87a19548d2d7939d4abcbf8ca10181c3b7b502ebabb0b906befba2c108a8e39bc532c3d8f18734adc0ea8b388190dc9339eaf8d59711b9eaf8d913a3d2f1dd3dbec8c79f27668310f50302008901cc000501010301c1efbaa3e301bbfaebce8d01effccfa7af03598910a9030300890a8dd3e72af3a289e326f9cff5db51e2e4abd71b8cd9b9c345f5edefbf41fc9bdbb71399b591b355b3fcecb126d196a2ad22d7c48ea54dc0d8c4a116eacdd28d41d3e288893dda8ff4810ef7a9a9fd4cefe59dc51e8cfed3c11a93acbfb944fcc0f5b50ea6b683a1398fcab99d3595f8a59506b391db9148cdd9b68f19eaf2ec8b15f1a0d88340dab58dff0a84aa9beb34edbed1e730f3ecbddf029185f3db44abcdced915c8e784d511cf94f0cd3cb8a9a6c92586f681c74ff08ab7c338bed792c12756e4109e030200893bc6ee8c8516acd1f8b926f7acc7a101dd90b3d558d7bcb3d933bda0a08d4487faeef51eeddedba90ca0d0d1c34285c7b3f752d0a282df2db685ef9329b19ef997049782e5cb14e1ddb4b34ac6d496e708d3a8d2bf3eb89fb4f34f82fa83db29e8ddf08f25e3f6fa9349dae6c71194b5b5af46f9ac97e334ac9e8dfd0f9281fab11fdcdcc99955c1d3abcd51bcecb5d12ca2d0a2853cedaaf0ed17d38edda1058680d3bb3aeaf7b5ef4bb5d284d7269bb5f18b13cea7e7a549b39ec9d936e690bff32753dc108e0302008901a480a3c1e13db5f6dabd0186ebb5c5f520a188ded14cc1d9ce9d01fcc1c5a0f92facebd2b101dfacd7a58d01b48edea1954dc4b1b9f10196f9f0a5a930afc3be855cd094add1028cd08080ad3fbba6b1e501efbb9284c130f0efb3ef01e0f0db86cb13dc81b88301c3dbed8adf01effcbdfaab0189b291938701d2e7cffebf6c9da3979b40ffaa93a301f0ff95e5ff23eabc97b701d3eaa7ea9302808af8d9df0199c0cbf2bb01e2f68addf37cabddf6cf619c9fd28b02919c8ba4e74487b1d69f01f4879da8fb09ddd5dec701b9ddc1b1a3028393809cdb019cc8d3b5b771aadab1bf0ae0adca9b5495ecb5d3028495d888af19ec90bdfb01c9ebfc90d70293a1bafc8f01acd78e94eb0284d783fe99019e8cd796f501e7c29682ad0180f7e99b8901ad98ba8ad546ce8da3b1019083cc8ee929b99fa7c50294e5beddcd01ae9b91f6a901f7d0d0e1e1019186a3fabd01bda6f4ea8956dcc882e501a09286ee9d39c7da86f90191c7cff0a72afda3898374b2e1f4bb0de8b58d973a8985fce301ea88f1cfbf1cf49880f701ccf483d3d30ea9e1838101bea9ccd5dd0287df8bc19501a194ded9f101f994d4c39f0192caa7dbfb01eaca9dc5a94f519b0ff90302008953eaf6db8913dfbdb8cd4f93d0b7d50f8897959945e583f0ed05d9caceb1418dddcdb90182a4aafd3ee28abbdf5cbc93fba33a8ae498ab57e4edd7ef30dc97d1c34eb6a191872c84f1ae8f49defaedd314d0b1fd8b32aabbbccf0ff98bd9d72dd395999b06cabf92ef24a4c8d2b301f398efbb1fcda2aeff5dad88bfe11da1cf9da558d5e29cad18caa8f9f14fa795d5c50f9bdcb3894acfefb2910ac4b68fd548a49ca0b70898e2fdfb43ccf5fd8303c1bcdac741a1a2eba90195e9c8ed3ef5cfd9cf274eea0fef0302008903030308c500580101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block4 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,true⟩,⟨211,1,true⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 3837 0x3032dffc3f29b0baaa5f0e737bcc0d9ff14e7a2d8cb11d88ef3c727e19ca8931b958bdbab319e998ff703c4b4b49d19cdc1e8e90d81b19c81238abed0cd1ffbaaebc93684b8a09529b8a7d3ad06e389d1f9208aeca4a13693f9d8ed29c7e98c8506f2cb8ad103e3b7a5cd19ecc4da990da0b48db123a9c1c1fd2eae889ca30bd8ea9aef37eb8584871595e782d31286d39dcf288fe0d29b1bc3d085b331ccddb9ff03f2f8dea519fc8692f10daff5c68923b982fad52ebdc9d4fb0be8abd3c716ecf2aded2701aacc14b601cb000609f0010c9bafecd10fc9e9abb516a6dca8fd19d595e7e12abdb5a1d52debeee0b934c8e1de8137f79b9ce539ceb7fc970392f1c1bb09efe4bf830d9e9dfde71e86bdb7db21b4f6f6bf2891e9f4872bc0a3b2eb20e0c8a8a3248f81e7872aebf4e4cf2e9aaea3b30598cde3e708c787a2cb0fa3faa09312d2b3def714a9d0bea917d889fd8d1eb4fcfad521e3b6b9b932cbd5f3ad35fa8fb29102ed82b699069bbbf4fd07f2d8d4af0ba192939311fe8590db15acbecfbf1783dbaef11ab294edd51c89b1cd8727019ea1149d01c9000503aa019484a994f310aedadbc773a2dcf2ef01a4dcddfec331dfc4aee76399c5babb10fdf88ce342b7f998b722a5caa7cf53dfcbb3a301c3fe85cb32fdff919f7590b586c301a6cab6929754aee8e4bf0185e8e9f093019ec5eab5fd1af09bfcd17de49e93f901af9e9f9fcd3ca185cff16ddb86dbc51bbfb9aded4cf9bab9c12ce78bc8d95ea18cd4ad0c85bfa6d53dbfc0b2a97fd1f6a7cd01b18bf7b3a15ef0aa85c90190aaab919d01b3c8ecf8912ff39ebee50192e7a0d68d0f91d29ce151a48892850182de899dd930c2bbf08161fcbcfbd541ea8e8aed73a48f96c12188c1e8e952c2c2f4bd0194d4f8e9e110ffaab0b573f3acc7dd01a5adadd3b108faded49b3ab4dfdfef019da8e1f79719d393bdeb5be5c9b38f018d9fcabee33b83fd918b6cbdfe9cdf4cabcfabf77de5d0b7cb2bca8389f35d848495c7019f96ba8aeb1bc0ebd1bf7eb4ede8e701afeeeef4bb13bc9ff5a544f6a180f901a7eaa398a12494d4def566a78ad4990197e18bdfed45c5beb29576ffbfbde9018fdcc083d30c86f1caa76efaf3e1cf01a0b4f4eda30482a5ee8d35bca6f9e14e99a7bfcb4f0194ef13e603a50005129801889ec7f1a15686def1bd01aa89da81b577f1f181d135adb1929d0395c892b95798c3a2b12580daa2cd47fdd0e3d515e5e7e3f169e8e2f3e937d0f9f48501adbf8794917ba79e94ad16f7cc94e5019d92b0a4c127ed959cef01ae87f9accb49d8a7ad8317c0bead9f018daecbcdab5b96e2cdc701af99ddddbf7d81f4dddb019ffeeb9ee36de7829eff09b7b09fb7018fd294af934d8dd4bfdf1af5ebbffb6ef8e6cff33ce0fdd08f1fbcfd83cb01a5d7e193a741a88f93df0f90a693fb0184feb3b48752e6cab4a301a6e9c5c49b74d1dcc4b70197ced385bf65b6ea85db01879886930187a1fc95ef44ddbca6bb12c5d3a6d766c8ceb6cf34b0e5b6eb77be97bed945a6aebef50199a9a9ceed6791c0cf8924cd80dfd501aae7e4efb146b892efe914a0a9f085379da0b18d0585b7b1a95988b2c1a126f0c9c1bd019cded6e1c96ac6ede1e506979be29d018cb1fff1f9178ce4eaa7019da7c8fa8338f7f6fabb06e08dfad77cce9b9ae34ab6b29aff019eb9adaaf76ca1c4ab9301afaef6b3817d978db39d18e7bbb3d5019f829fc3b129dd84bbdf01aff7e8cbbb3ad2cdc3e94f018e8013cf030200890a93b5c6f71dfbba86b306a79cbaab1a8fa0f9e73df390ec9312b6eee0cf3a86f7dfc70ecad5d4833890eb99a10cd4c98ddd34a4d28cd508e8b081912ccc9ff3bd018ffde7f928e086e6f13cc88ba6ad15c389a7f529ab8de7b111d6f09ba925bef4dae509febe82911de6c2c1cd0692a4f5c519faa9b581049c98af9f18849ceedb2fffa2d3149883e28f37fbf3d4bb0cbfd1c8f7348fdac7ef08d3b8bcab3299ce81c906ddabf6852eadb4f4fd02f192e9b92cb7a8aed77b86a3932ac19be8b12701898f13aa04f2000601cf013cb3b0f0ad379bf49e812cecfaf9a927d5bea6fd0de08f8ba108c8d2b8f53ec9d4a2dd39b297d0b136e6b9a79b31cefcd4ef27a083b0972288c6ddeb089397c28f02fbdaefe338fcdcd9cb33e5a0879f2bccca94f726b58dc2cb1c86949df316eed7cbc73da9a3beab3891e6ebff2de2edc7a728cbb0f4fb25ffd2cbe520e895f9b916b99cd4e111a1e082b537dcabf59932c4efa2ed2895f5fe9522feb9abe920b2db82d31b9b9eb0a710eca58bcf0bd4e8b9a309898a908d03f1cdbde101a5ef94cb27018384139501c9000a0f8b016eb69291c35ea6d7d5d73e87e2ddff2df8a8a29301acd2c08ff7019cc385d48b7ca490dcb36c94d6a0c759e3dff3df49d4a5b7f329b5b0c09b19a5f684af0198808df2930187f0d3b6a767d1debecf57c2a482e301b78ea4f1ad01a6feeab5c10186dff5bde976d0bb81fd268396d6e115f3dc9af501c4fca3bc9d01b4ece980b101a2bbf2d3c90192acb897dd728dc3a08561fe88e49911b0e4b8fd01a1a9fd9101b0a9f19eb901a09ab6e2cd79978e98816987d3dc9548e8dee4bd38d9a4a8d101b7b3bc96b501a7a481dac90187858ce2f176f5d2a78564c4dbfa9d54b5a1beb13496acc6d92486f28aed01a2e189f8d10192d1cfbce572b2dac58d62a3a089a101c1efa0f7eb01b1dfe6bbff0191c0f1c4a70181b1b788bb30e492dd9f20d4d8a1b335e3a9db01bfcde586ef01ad9ceeda87019d8db49e9b7ceebfa6c36cdf84ead71c91e0bfbb0c82a683cf01bb8aeda4f701aafbb2e98b3b9ff7bed52b90bd82e90af1c88b9101ca89c9e8a579bca5bd8969aceb819d498df689c538febbcdd90198cabcbca30188bb8280b7689c8d88df588cd2ccf301b7d8d3bbbd01a7c998ffd137edddd59b4f72b312c00302008910ab8bb1b326ebbad4df0e81f7bbb724c2a6dee309afcfcfbf1feffef2eb0786bbd9c31dc6eafcef28e782cec53fa7b1f1f126bdeed8c93cfe9dfbf521ebc6ecd138abf68ffd1fc2b2f6d53682e29a8113f4cfa8e92ab4fecc9511cbbbb2ed288bead6990cf993c6f523b9c2eaa10acfffd0f92190aef4a52cb0c6c5fb42f0f5e9a72a87b2cfff40c7e1f3ab25b58ae4873bf5ba87b3238bf6ee8b39cca691b744ecbde38d15c2cba6b942c3a9ed911399b7b0bd1eb9cf829334f9fea5bf409a95f795276fba12b30302008907a7e7bba90cdef1f1ad17cd86ddb51d849193b93897c5a1cd3dcecfd7d101c6eea09906fdf8d69d2d94b982ff32cbc3b9833db9d8a58b42f0e2db8f178ea0c5e31cc5aafbe727b3bfe7ef2ceaca9df331f7e5eeeb37aef0a4ef429d8590f75e99a3bb1bf1cdb1cf21a8d7e7d32c96ecd3db31cdf789df10eec1938116a5cbc9852193e0b58d26caeaeb9141de9ef9a51fb38be90b8dc7f7f110c4d2adf536db92dad73c929d90db0abbd9a305c1c68fa72bd886bc89318f90f28d10afdafbaf276bc312a10302008906aebae3f501cfabf0c8c101af85f2a0d9019ef2f38ce54e93f7a9a13e80f895ad1ddaf9edc50dc7fad9d104cebbbbb901cdcbf1a08501ada5f2f89d019d92f3e4a94cb3f880e53ca0f8ecf11bfafac5890be7fbb19503debbe79b01ccdbf1cbe701acb5f3a3ff019ca2f4908b4bc3f8acc73bb0f998d31b8afaf0eb0af7fbdcf701febcbedf01cafbf2a3ab01aad5f3fbc3019ac2f4e7cf49e3f9848b39d0f9f09719aafbc8af0997fcb4bb01d7cef2e6a701c7bbf3d2b301a795f5aacb019782f696d746a3fab3933690fb9f9f15eafcf7b705d7fde3c301d5eef3bdeb01c5dbf4a9f701a5b5f6828f0195a2f6ee9b44c3fb8ad734b0fbf6e3148afdcefb03f7febb8701d4fef3e9cd01c4ebf4d5d901a4c5f6adf10194b2f799fd43d3fbb6b933c0fca2c5139afdfadd0387fee6e901d39ef4c19101c38bf5ad9d01a2e5f785b50192d2f7f1c141f3fc8dfd31e0fcfa8911bafed2a101a7ffbead01d2aef4ecf301c29bf5d8ff01a1f5f7b1970191e2f89da34183fcb9df30f0fda5eb10cafefe8337ffea8f01d1bef598d501c1abf684e101a185f7dcf90190f2f8c9850188e9b8ff8b78d6b9eb9770ccfaa19d4f68a71289030200892bd99bf2bd41d3ece39124bbef99f93ab6c08acd168195e8f12bfbe6d9c50ee3e990ad24deba81810b9592e48b218fe3d4df03f7e68bc719f2b6fc9b3ecaac84ff0bb7ddcb9337acffacbb049ab0f2cf139a9ff1e72994f0e2bb0bfcf399a321f7c489f746cfb992db13bcead8ef3fb28cba970c9fbe80ab3be3b68df508d0e7d48934c689b5b101b3bafbc5268bb084a93c8680f4fd1eee83abe534e8d49cb91b9facffc33199fdf097148280a6ff29fcd197d310b3a9fadd26adfaebb10ce4d3cebb2765a011fe0302008901d0cbe4809901d698fdca9501dd80d0cd07aa9a9ac923ac9a8cb528f9b3d6b13493e6eaa939e180b4a5018899e6bfed018de78089e9019981b39de1019ececce7dd01bad0ccd9c901c09de6a3c501cbb899b7bd01d185b381b901d3ebffe6b701d9b999b0b304fd9cb6eb0acab680e726ccb5f2d32c99cfbccf37b482d0c73d819c9ac3018bba82a68b0191879bf087019ca1cf83ff01a1eee8cdfb01bdf0e8bfe701c3be8289e301ced8b59ddb01d4a5cee7d701daacb7b2f323a0efaf0bbdd483a7118aedcda32d8cedbf8f32da87898b3df4ba9d8343c1d3e6ff0191fab9f2c70197c7d3bcc301a2e286d0bb01a8afa09ab701c4b1a08ca301c9feb9d69f01d598ecea9701dae686b49301ddccd3999103c3bcd5cd0eddefe9c514ab89b3c130ad89a5ad35faa2efa94194d683a146e1efcd9d01959ad5d8e5019ae7efa2e101a682a2b6d901abcfbc80d501c7d1bbf2c101cd9ed5bcbd01d8b988d0b501de86a29ab10196bef1ef06e3d8bbeb11fe8bcfe317cba599df33cda58bcb399abed5c744b4f1e9bf4a828bb3bb4ce8d898b952b5f1e2b55dd0a4f6ad639dbec0a966848ba5a76bd1a4efa36eb7f1d4a14f60f311e70f81000901d6010501d1014df58ef6973babdfd1d316998188cb03cfd1e487489ec3b3b335d5948eef10c2b5c5e74ed7f5a4a345b39dd28132e9eeadbd0dd78fe4b54beccfc2f13fdcd28f9d2d93a2ead90880c4a1d1469684808d34afbb89d521e68be5914db29c9f893ae8ecfac52ed8efc6f11c8fc0a2ad47dbd0dca53592a1b7e12bedc9e5bf19a49ac0fb44f0aafaf332a6fbd6af2696fea2db13cdcefe973f99dfb88f2cd0b093cb23abd8c1a910e2a99ce53caeb9d6dd29e58ab29920c0b2dff70df783bbb304d2abe9912753be118e03020089030303030301d100580101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block5 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,true⟩,⟨199,1,true⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 4059 0x303368c84d8a520ead2a2d92ceeefe6c117cdbdb0f51ab4c682f9059393cdad1197b1919532bd818ac90cc8e6d8a32deeb6d1d703abd1e6bf24d1a1dff327b8aab1f71296f7fcab1e9b95c09308f9e38ac726d0afb69f11aefd80d31db39ac4bb0891e88eef0af8f0e0f32c9ec0daa701dbdbef8f2381abe8c333d493e59d1eb2e1afd12ab6fef3b91595ccbded17fcd58ff102dba2daa50edfc09e8d30859097c10a90f5e59b2bb6c5decf73e0f3b72299b0eceb32ec98e9c51dcae6b3f92e9dceb0d32701a7e714ea030200890188f7f5e9ef68cdd8f2d327f99f849b07cf828cff10eb9d8af3019bb0abe5d75adbf1f79f3ab1d5808376b0c2f0fb5686a5f9df15b1ec8ba7019ff6fae68b01a99395e3ff0188e8f8ece34894befeab27eaa2878f6d8ce9b4c14ce2ccbda50c8e92ceed0196d3a1a9d1019fefbca7c57fc59fb0a93ef0e5c1f11ec6c8cad55ac5b6bbcd3a9b99c4b101a4b68ba7f901848beeb0dd018da889aed16cfdecb7b52ca9b2c8fd0bff95d1e135b6d0c9e5158cb3d2c97fa7a5b6915efd88bef56899a3bce947ef86c5cd079accd7950191dfdbb1f922ef9dd0f102c580d9d56cdff2bd9d4cb5d5c68155d1f0c3f535a7d3ccd9019fc2c5b0a17f98a8b98519cbc494b701a490d2ef9b63bc9980e34391fc89c74cae9787bb2c83fa909f01969eebf3e775f4cefccb0784919bc30191c99ff6a750f4e687ef30cac990d339e6e48ec719bcc797ab0183d7b8faf363ad9c83d701a8cfe3b1890188a5c6b9ed47d18ccbb527a6efd49930c38ad28d1098eddaf17ab3dfbeb95a89c2c79d019fac89f4cf7f81ecfdb33eadb38efb1e839697df63a5ddc59142fbc0cdf501889e87fba74f019dec14b1030200890db9f6a4f57d8ff3978146d1e599709cced7a50194dad6b0e156b685d7ed0187e7b1f18549c2e1989147a6fbb2b90982aad9c53ab3d6f2dd01aa89d3e4e920cd8df3a50190a38ae5b113d9e9b3c90183afe6a5d5649dbdf99b25f8eda0a757aa99b9bf1985c8e0cb3dc3d0ba8701ad99cdac9330d0abfaab01a0a6a8ecb7019e8ac386df5fe5f2adeb0191979ec78352f2cdee8f77b0d5c7cb398c84eed76abdb187ef2c98e0aefb63e9ffd6e725c5aefdf356f6db978b18d28abe973d909297d301ace68f89df309cedd7f7019ff2eaca83019dd784e4ab5fb2b48bb70190e3e0a4cf52bf8fcbdb76fd97a59738d8c6cca36a89f2e5bb2be5a28cc70cd2f9e08d7ca8f6d29901addaa2ebb16fb5d292bd0193f3d9ebf955cf899385018780b5ac9d48dbe4d3a946bffeedd1089bae94dd39ccdaadf501a9a2d7a0811fe691aebd018fbc8ea0c912f2eceee10182c8e9e0ed63b6c1b4b32591f0dbbf56c39cf4d7189ecc9be33cdcd3f59f01acb2d0e7ab2fe9afb5c3019fbfaca7cf0180ad83fb954288b3a2a173b9dfbbb935958ee2c51682e6b68b0185d8e3a89766c6bafbdd4f0196c8149a030200890a8cc39bc307de86c5af03818d998752d0c2f330c486e28f2e95ca8bfb29b8d0dfd3278a9489bf088682f7b505d7c6a1a17accf4f93aa5f5ece52ebdc6be812c8f89e7ed27b290bbc52583d3e5b103f982af9901cac5d98538c7b1fadd3698f5a4c92ab0c5f5e52882899fd123a58ff3a920f6d39d9501f2c28b8b3b9deb82f736c0f1d6cf3492b580bb28aa85d1d725fbc8fbc3219ecfcf9b1ef092f9873bc5e7b4fd3997aadee934bab1b2c1328bf4dcad1387e3caa310d9a6f48f2daefbb085270191b213f409e9000601cf0121a09184f11cd7b3c3d513c5f8c19d0efd9b808134ef8ddaf530a6b099d92794f597a122cc97d68520a7e8f5b71bdf8bb49b12cdd0b1e30e84f2f0c733f6e5cbbb2fae888a9f269ccd87e721d3efc6cb1eb798d6c319eebb95a710dd8092ef0c94a2d1d3328695acc72dbdb7ebab24abfce8f31fe39fa7d71dbef0c78918f69385ed0fe4d883b50b9bfac299318ded9d8d2cc58fdbf123b3d4d9b91eeaf7989d1cc6c8b7cf17fdeaf6b30eecaff3fb0aa3d2b2df07ffa3d29103b6c690f5019297b0a727018af813de01c9000a0f84011f92e9b8ff6c9cdec1a342e78db7eb018ff182c08f018a8fd5b5c313d08fa3e701ade3f9b4af37a4b3a2d3019cbff294cb2680ac82ef01c0949693b749d4d081db43f3a2f78f0190fd97ffb367c7c6f5fb01b4d1bbfe9f79b1d8f5b102f292e3d5019d85fcf49d26c6b6e2c120e589d7f56deefee09944b9add6e10191c3a2df853395a6b6fd01809f9bbfa156e9cab5e901a3f3bfbe8d019e9292b3c127d2cca1e501c1e6b6b2ad4ba6f0a0d16aa5fcd49501b7aff1dcb9018dfaa0d38117badac1a511d9adb6d95ee3a2befd35add1b5c50182b7c6bde92489ca95e17193bf9e8547ddee94cd0194e7e39cf1018f86b692a518c6f080c901b2dada91913c9b93ffb57bb0f6c74e85a5feeb24cfd4f5b371d9c9fdd76bf89cf38b01b98291fbaf018fccc0f1f7198cfae09b7ea8b9d29307e8f3c0b701a1fcddd0ff2bbd97bfa325dbeab4d772e5dfbcfb49b08eb3c30196ba83bbe75b9aa0b2f901a8a495bb9d7eeec4b1e508aefea08902cdd195bd4fd7c69de126a1f594a973abea9ccd388c8793df018595fc9c835be0ab92cb01a8eaa09aef6dcabd928101bad4b29aa57fb4cf91b74f79a61386030200890ee5b9e2af13c0d0bccb1cf6fdf18321d294cb9f399a868eab3df59ce8c705bba0dcff0a96b7b79b0cc482e4a9119f99bec51ad5c6f2fd1fb0ddcd9936f8cf90a53bd3e5eac10399e9def907f580b995088194e89d0cdcabc2b91692d8f6f11aedefd18d32b5e194993790f7eeb540c7a5a2ed03b292bd8905dfddea970abaf4c4b313f1a1f8eb18ccb8d3873094aa969334efc0f0af3ea5eea4e70190dbbf8303bea6ec910899bdc6ad11cfeafae516ab81d58118d8cd828f1db3e3dcab1fe1af89b927769712f9030200892bb5b9f8dd0280c7adf134fef6be990bca83f3ad059de5b6911edcfcfea50ee7a1fbcd28a6b9c3e113cc809eab2d8b97e6bf1d95bce3e736d4d4abfb30a8b5eedf06f3c3a3f339f1f2b49b10bcffe9af26ed96fcc740acaec4db30b6d3c2830781e0f79755c2b9fb1a94da828f0a9efeffb723de96c7cb0f83dda29528c2f4eaa918cd99e7d1328cb1afe52be092f2c902aba0a7dd35a9cfb8850bf4dced993a8eaddae310d9bb8ff763e08d9f1aa2f7d5b305c8beaffd1f87d5f8910aad9cd2db27728112e706c000060580013afbeda3c130acd9d6e51b8eb2bdad10bf9ef0d120af88aa8515dff4dda941cdc3f13aee85b09535c6bbc9e72af7a7fd8b15d980e3d30b89ed96f71af9d6d0ab10aac383cf4087e7a39735b8d3d6bb2adbd896b3208cc4c9d70aee9db09f1f89e3c3108ef39cf705bfdfd09b359d83efe32acdf0a38725a6a6bcd91ad792effd05b8ebd6c53fe5a3c2e90ad9c1c39d0aadf6c12fe7d296892598bec9ad1ff0f4e2ff15a1e196a303b9fceb3aaff1e98f3588a882e12ab994b6852591cacfd7276bad12c20302008952af89fecd45978088f92ae6ec9dd11dcee2a7fd01aed895d2d901a1c08bdd8501878ff7f1dd79f7edfc890194a8c883f1018790be8e9d6ce0aaa2f55fc8a0ada11dcfeee0fd10b7e4eba901c989b5f78101bbf1ac81ad01b5a5a786c301a88d9d90ef018ddd89a5c70180c4ffaff33ecccde3cf31b4c3edfb1784b082d309eca68cff249d8094e71784f69f9301cfd6c7aaeb01c2bebdb5970180c68be8f373ae81f39f58fdee87f74be5e492a301a88ffc9faf019af7f2a9db0180c7debeb373afd4c8df31b7a2fcbb249f9986e709ef859bbf01cfd8e09ceb1787d5add309efcbb7ff01c2c19cc3d701b5a992ce8373b0e181df6698d78c8b4be8c3a0e33ed0b9ab8f3884b4b0a52aecaabad110bc96cfa903a48cd9d50194adc084b1018795b68edd6ce5a2a3b55fcd98ade179fdf2b5c96ce5e8bff552b5d4d4cd459dcadef903a59992d501c98ef4948101aedee0a8d901a1c6d6b385019afad1b89b018de2c7c2c773b2b3d79f669aa9e1cb24a1f895a71789ee9fd301cfdbbfabab01c2c3b5b5d701bbf7b0baed01aedfa6c5990194af92d9f101879788e49d0180cb83e9b373b2f9f3df6ce6f4f8f54f66df12ab04fa0007058c01b1fa8992e101a0c58ff5bd7ddb9dbaf56ca6a49dd1159dc68b9d03e8ccedf901ba97839cb101a8e289ff8d018e9591ce957ce098b0f159f6a5f6a948c1acd98501cad0f7afd101b99bfe92ad0196b28bd7e50184fd92bac17ca2d5ebef6aeddccecb4883ea948336cef0f6df01b8debbcdab01a7a9c2b0870184bfcff5bf738ad6d89b58bddea7a34788e589ff249ef2cfb712e9f9b2930194f9c488df0183c4caebbb60dad8b0f34fa5df93cf10f3ef9e8b01d8d79ee9e701b5edacaf9f01a4b8b391fb4dafd4ffc73bfadbe2a31990e9a7db07dbf08ab701c6a7a0c2bf01b4f2a7a59b019288b4ead30180d3bbcdaf29caddbafb1895e49dd701cec49acc8f01bd8fa1aeeb01b4b4e4e09901a2ffebc2f5018095f988ad6ee0ffeb8917d8a1d8d506a3a8bbb101bcd1dee9e901ab9ce5ccc50190cfed9bcd7f9af3fea95cb181c3e14afc88a6bd01cd8bd2fd8901bbd6d9dfe50198ece7a59d0187b7ee87f97eddb1b9a76da8b89c834abec5e1bb3989ccc49701bb99979ae301a9e49dfdbf0186faabc2f775c5b2a5d36ceaf5d7815bb5fcb9dd38cc89ff95279790e1f11ebcd4939f0d87daf5fb04ad9ea7a94f6184128903b3000501d20105058b011eecc1f8e32bccc68bcf458cceb1a705d6e2c69345b6f7a4af06818bb99b1fc193def32ca197f1df0cc6a1fc9519a6a68f8132e6aeb4d93fc6b2c7c53390d7a7e13ff0dbbacd0d9af3e2a519faf7f591348fd280f940efd693e50e99eebbbd1af9f2cea90ec497aec51ba49bc1b134e4a3e78941c4a7f9f521e9b284ab2ec9b697974889bebcef08d3d2d1db48b3e7aff708fdfbc4e322be83eabb2f9e87fda70fc39287dd1ca3969ac935e39ec0a142c3a2d38d22e8acddc32fc8b0f0af0fedbafae52758c211cf01c8000603ba0101adc1f2d4dd0183d1b2bfc92ff0b295a105fff2808d20a9a5d5a901e294d9ff95018eb3d9d4ed64c399bfd901ddaff4d4c101b3bfb4bfad5fdeb4958535edf3fff15097a7d58d26a6e7bff901bea1dbd4d10194b19bbfbd09cb8195b301cbb6b5bf9f77d5b594f74de4f4ffe3688ea8d4ff3e9de8bfeb01d698dcd4c301aca89cbfaf39b98395970fc8c3808301a7c3b794db7dd2f6ffc70197fcaad4e36e8beabfcf1aaaea95a701dc969ebf930199958794df6fa4c6ffcb1bc3c6d5a301ddaefaff8f0bfcba95ab01cde7eebf977a86ee94ef5096adffdb01c9838994c3019f92c8ffaf4bb1c8d58721c188bff33beabc958f11f9fbfffb01a9f4f094d3018084afffbf01e0fa8a94b501b789c9ffa163a8c9d4f939b889bfe553e1bd958129f0fcffed01c1ebf194c50197fbb0ffb1258c97d59901e6f7cbff85019396cbd4dd69a68bbfc90183cfbf94e559defeffd105fdfed5a901c7e9b2ff953d8398d58b1392d8bff701ab8dccd4cf01819d8cbfbb019bc6c094d771d5ffffc31df4ffd59b01dfe0b3ff8754fa99d4fd2b89d9bfe901c384cdd4c10199948dbfad0eadf395a301d099a7bf8f45b38d95854f53c911ac03020089030303030303bd00580101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block6 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,false⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block3 (.cons rankNinePacked7V6component_105Block4 (.nil)))
      29 1900 0xc0f8f0122dcf3a6830be29abfef09bf9dffc71e96faa5b302d6a8becf17ae84e4bb158b88a49329e2e4c9ff1ea5b896f507aadfb0e10587e2f0b919dfbf96a529f1a2bbc112f6c9d5ad10d3cd958525aba9baf115b6c1f8d92a8e9e9ec527eba1de9d10f0c8f8892182ac9da50a87d3b79107e4d6f6e91cbcb39cd510ff86e9cb25d6e38fb723b3e6cf8f0cb98de8fb1ccaf18e9705d098a88303ad9be7db1884f88dc70cc7cbdabd219fa880a91efcabc0810881d2d9ed2896dbb2e3119c82cccf05ded699c52702a0a717a601c9000801cf010cafeabfcd20b3ddbae119c690dac92dca83d5dd04fdaaba8119819db5951293d0d4fd2697c3d09118dee3e2bb2ce2d6ddcf25f589fdb70b83caa28b11aca3dcef25b096d8831ec2c9f7eb03d18a9cbf02c7a3d1d716cb96cceb0fddc9ecd323e1bce7e72a8a96a2cb0f98d6c79f08ab89e7871caefce29b0ef69cf4c522fa8fefd91c8cc38fc1019b83b49507c3dceef91bc7cfea8d14da8389f528ddf685891ba59697b333d6bc8728bbbcb2af0dc9fcd783119ce9ad14958fe4c106dcaff6eb2701f5d716bb01c700060bb10103036ae39dc6bf18c0dabae308adbbffab4abce0cfcf6ca5c8a9831a83859da709efe6e1ef4bff8bb2936faa9dee8b1d87dae2af0cf4bca6f74f83e0f79b70ecc8d0cf1eca85c4f30eb6e789bb50c68bd9df27b4ea93f169c48ee49559b0f0a8dd078ead9d8128f794f6b56b86b9c6d95af39b8ba108d0d7ffc52bfbeabbbd6e8b8f8be15df7f0d0a90bd5adc4cd2dbe959e816fcdb9eea55fba9bb2ed0d97d8a7913589eb8ad577998fdaf96785f19fc114e3ae93e536cc95ed9978dbbabdbd68c89c828516a5d8f6a939d0ebb2a17be09082c56bccf1c78d19aaaebbb13b939694e57da2bae5896d8f9ca9d11aecd99df501868d9fb48733eadca8ab23d7bdecf365e6e2bd970187cfca96cb35ad878aef2599e8cfb767a98d9fdb018ad49fdbd338b1dccff7289ebe94bf6aade2e4e3018c96cabe9739f487b2bb29e0e8f7836bf08dc7a742deec81b90184ee90d1dd74daf296a522b8af8ac944a196e3fd0186b0bbb4a1769d9cf8e923fad9ed8d018f9ba0839f3cf8dcf7c32ce5bebc8b6ef4e38caf45e3c1c6c10187f2e696e55ee1c4d0f74f01dd9b15f00302008977e780e4ed32d7d5db99408de4eeb10192d39f8b9d68b092a7f923a0e79ea530d6f6b1bd01839cb0cea949c2b5ae9104b38aa4bd11e999b7d564aed3d4c13a8bc6f19d018cd1818e8902b2aafae154f7e597cd32b08fd2e30184f5c9efcf0192abd982e74d9cadf99322f9a195ef75bedbb2db0182f4eac5f33de5bfbc9f048bc49c8756d0feb8f364878dcc8b1ef7e2c2b7018ca9bb85d3479a8ffbff54d09f8f970fc0f485c33f9792d58f0191dcccf1fb07bdf6ded35a83b0fbbf2fe0a4989b0182a5deb587018fdbedc89f4accc2becb10f2c79eb363b881bb9f70ee90ceb72bdee5c4e301bbd8e1bf548192feab61b7a291c31ca7f787ef0191b586e9c54ca5dbdff159dbeaf38914ccbfe9b50181fe98acd13ceeeda2fd4aa4fcb6950595d1acc16390bbb2e91e8190a9952bb79fbcad7dfcd9d99953d9ccf5f50ecaa1eca11c80b0ffb96ec5eb9ca54bfe95d7bb06eeeacde714a4f9e0ff66eab3fdeb3cc7a79ac7018f8ce1b7b304ee8ba48b57b3c5c0f734ebeffc8d0187b1aa98f90194e7b9ac914fd88ea2bd2d90b8ddd37fd5f2fabf5d8e9db5d54f01d5ac15d20302008916e39ee49526d186dac91388d1e2f122f6b9d9a50bd3b7e0a91bc19fd6dd07f8eadf8517e6d2d5b9068bc49eb315f9ac94e702b0f79d8f129edf93c32e9fe1ff870ae9c590fb2ac594fde3078ef88fd7188093f7af27edfbede314a5c6f68b2493aeecbf0cf0acf3c31cde94e9f70995dff29f1983c7e8d307a8b9b1cd1796a1a88103cdecb0a913bbd4a6dd2fbcd792a10c86baa4952be28a90fd08abeda2f129f4e3d0ab06bec6e29f269a96cf8702e3f9e0fb24acf08eb576d3a0a922bfc9cde32701d0e915be030200897bb6febda37aacfd92b77898fabcdf778ef991f371dcf2bbd770d2f190eb6ebeeebb936db4ed90a75ea8dab8bf5d9ed98dd35b8ad6b7fb5a80d58d8f54ceceb6f353c4cd8c8751b0cab6af50a6c98bc302a5d6fdcd019bd5d2e10199ffb5ee890198f5b4c39d0193c3aded810192b9acc2950190a5a9ecbd018f9ba8c1d101808f95e9e97f8594befd7cf191e9a57be790beb976b589e89d75ab88bdb1739785e7d9728d84bced45f2cde0a144e8ccb5b542d4c9dfdd41cac8b4f13c98c1ded53b8ec0b3e938fabdde9137f0bcb3a528e4a9dbbd27daa8b0d125c6a5daf924bca4b08d1f8a9dd9f11e809caf851bec99d9ad1ae298aec167d98991cb66cf87e6df64bb85918763b183e69b5dfefd8fff5cf4fbe5935ae0f98fbb59d6f7e4cf4acae58ce749c0e3e1fb47ace18ca346a2dfe1b740f0d98b9b3fe6d7e0af3dd2d58ad73cc8d3dfeb0189bfc4c2f50188b5c398890186a1c0c2b1018597bf97c57fe5b8c1a97edbb796bd7cc7b4c0e57bbdb395f92dbcc188832cb2bfdd972a9ebd87bf2994bbdcd3768bacbfdd7581ab94f12780b986fb4f01c8a215b40302008903030bb100130101213c01120a0107010103040200200101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block7 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,true⟩,⟨193,1,true⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 4469 0x7f6edf6e324f0e6948f29ef93858711f3c7d8d303f4d68e8f20eeceabbb25ecfb9cb30df1afefff1caeabfed504b2e0d2a109b18dc39926ab85e0c518ac94968130c8e9cd05aef5dac522a8edf7f110a7e4c4d92da1dce28532a089d2fd1aa4bea6c90ca5ccdc85299fc4f9b12e9df1eaa916a2a6bdf524dfa2cccb0ce3d7a09711e284918f2edbfcaebb20dd8ae3f708e1bfb7c30ddfeca8bb2ad9e4c5e704a19d8add219b95a8892699c299810e9df6eccd1cdaf2fba304dfa7ceef139ca3ddc52701ad83159303020089449df0ddc9019583bcdcc50190efbb81fd3bf5eda8b90184b3b5f2a52fb9e898e12ba5e6be997c8bb2bd955effa6c39d0a85d8e9d905f1d78f9156d7a38e8d019f94ebd7f94a9b9dfeb546879ca3ed0196ece8a2e96cb081b68717b6b3dcc313a2b281fb6487fe80f706e6acf2a357cbf8f19f53b7f796d701a49dc395d3018791b79bdb3297e9c2972e83e7e7cf7ee9b3e6cb21c7e2d7f772adaed6f36e99acfcab199fdfa2e716f5898ec367dad58dbf63c6d3b2f70ecd85d9b3578acea39f029180c9db01a3dc98c7d34ee2caee8f31d6bef4970182bc8af3937ea88998cb29aebbbf8771ec8488f31cf2b6afaf18deb4d4e769c480d3e33f8799e781018fece5e5fd018bd8e48bb536df96b1f17f9cdefbdd2aa391a299268f8fc7d176f4dbc6cd59e8cfccd504ef81f3915b8098c951c0cc97c50199fe94e1b14584c787ed40f0c5ada50191d691aca16799aabfbf129fdce5fb0e8bdb8bb35ef1a78aaf01cfd5fbdb52b5a1fad74ea1a0a08f019f86ec9f8b74ca85b2a91fd0b7d8e51bbcb5fe9d6ca281fd9941e59b90b70192cae78fb3688e80a2d14f01a2e014d9030200896ad79ae09329a4df84a74f9eb5b5af0debf9d9c318aceadfe77fd8fcecdb01a5d2d39de364a097c1f71cb6d8c7ef0183e2ead4e37df39d8b68aa85a9ff72eaf6b0a331b8bad4b757b29185bf15ffd5a9d3019e8585a4bd5cd2c9c8d10182cc9ff9d94199e49ded4bdad5a4910aa899c8a530a1eff9ad0197ce8286a14fe4c38c990eb287b0ad34abdde1b5019bd7efeea901a698e0f4cd64e6a598e1018adffbc9e949adbfedfd5c828cc4b11acfd0e8c540c9a799cd01a7f5b9a6c109d7dcc4857183eed0f90196fdc5828155cb89a6950de1caac8d758ddcb981019b87b2ea8959d4f78e9d6495e894c122e3acb8d548dd82e9dd07aac78df1018faff788db4dfdbbacef73f791ddf732c4d6828b3d85c788af01a4b1d995a321cce1ddcb0188f8f3eabf418fb4f0b701a8bbc6fdab25d6cfc5d3018d82e1d2c70197c3d2d8eb569196fcff7c8aedae873ad8b1d29b19ff93e4a50181aba5f19901a7a4fca2a165f2c0c6b570b3b1ccd92f80f5f0ed54facca1f513c890c689019bcdc0c0f35a9b84e587018094db968f3ee29fbaa31e8981ccad0185b593d9a164dbf5ebab4f019ba014c10302008934d8c2f3d51beab5d5892482e0a7b10b94d388e502d79b8ee923ddd2ffdd2bf5fdd2851387f0b3b923cb8cabf30adcff8da712f5a9dfcf33fbe1d0c32bbea9d6c712d09cb7fb1ae8c78aa301fab9ebd701b09f9caf22b6d78da32acf81dfcb11e0f4c0ff09a3bcc7832aa9f4b7f732c29f8a9f19d491ebd32a97ade48d11a9a0c5c119c1cb97e953bdf99d328acb8ee1199cbdf09521b4e8c2bd08c6dba3f11989f79cab1be9fddf08b494d08729baccc0fb09a3a9f5218fdb9ae931d2f793a3270195f4149b09df000601cf012bf7e0fdf735f69adf930efee2b7ab18fd9c98c710819194b319ffcaf5cf2dfcbeb88737faf899a31fbfff94e129beb8f5fd02c780ce950cc5baafb103c9afab9d0dc7e98cb921c4dccef12bc396b08d06d0bbc2b510cef5a3d124cbe8e6892ecaa2c7a525ce97c3912fccd1a4ad08d598fcc512d3d2dde1358d85c3bf049793babb189486fcf32292c0de8f1996b5d9fb2394efbb973791e2fdcf069bf0f4cb28d5a3daa932d3ddbbc50bdca593dd15dadef4f9389491dad7079e9fd1d329d7d2b7b127018fa1148501c9000a12ad012898c488b901adcc95c7b53cfec390ad04d7d9f4e966cac1a0952ea3d884d17bb0c0a8894389d78cc525d480f58d01ab87d2b4893ab9fffd81029396e1bd6485fe8ce92bdf94f1a578ebfd94dd40c593f99901839efcd8d74af893bd93019884fbe0cb5fde92c58703f6bf95f30189aa90d4ef18dcbe9de7019e908fdce30180dab9c5ab48b3d0a9e70195c0b8cd9f5d99cfb1db01b1fc82c70186e5cdc1c31697fb8abb019bcbccc9b77bd1b39ed343aaca838f0190b7b2a6c75890c98b8301ba83b0b6af0181dcc79aeb118ef4e3e30196c2c6a2df798cf08ba740e686efe3018df2ef939b55cc85f7d701b7beeda3837f988487bf0ecab1d0b70193fe838fb318fdb194b1019eb182d3ad2de3b09ca501b39781dba157afaeac8d1f88c590c96c95adb48133eec498bd16b8ee8185019becbfc0812b9eed88f901b0d2bec7f554eaeb98e11cc481fd9d69d0eaa0d531aa8185917483e9e4cf3bdd80c98b0188e9e8ecc350c2ffd0ff01b2b5e6fcab7a8efde0e709c1aba9df018ef4fce8db13f4aaedd90199a7fcacd528daa9f5cd01ae8dfbb4c9338da9b9c701b8c0faf8c33dc0a8fdc14f7d8913ac030200892c868989c92ebde5e58d33ad9f9c9535e4fbf7d902889e91ad04bffaecf109afb4a3f90be790ffbd0d82ffad9f0fbadc88e314aa95bfeb16e1f29baf22f8c1e58325b09ec0c72a9fd7f7cf2cd7b4d3930ef099a4cb11a7f6808f1697afb79718cf8c92db24e5dbdcaf279db8b7f32c8cf1eefb2ec4cecabf2fe0bcf8a1329899d3e53787d38aed39bfafe6b105e2d28085089aaedbc90d89e892d10fc1c4ee9510ddb39bf713958ff7bb1884c9aec31abca68a871bd894b7e91e8ff193ad1fabdfc18f2779ed139f03020089359c8698cb179eb5f2b71c96a9b0ef3f8bed95bb2afe83ec970d80b3c68311f8a784bb34edeae98705b5b8d0cd28aafcb5992da2eff3d10fa59fcdbd3c8acaaef91e8cfa88e52384edc79d05879da18927cec5d69109d0f5affd0ec8e8eeb531beacd3811db0c3a9dd40a6878ea904aae6c28127a0aaa6cd38db8c98f31addbbf2df1fd5afb19701d7df8b832ebd89ecbf10bfb9c6ab15b7ad84e338acf0e9af08f4bed0f52bea82b5c130e1f5f3f912e4a5cde5249f87c08b06a1b799f717dc998c9d2775c7138c03020089018880c6d08f349ffd80f353b7c0eddb01c6afcea9df01b0fe8cb4935d9dc2e4f77cb586d1df28d4bd82c33ca0c0f0fb01af98ceacff07d7bb8ec77acfc8cacb659e86d4ff11bdbd85e330d580f2cb01a3cd8eaecf79dce9c78125fc9ff7e54593e3e4cd01b88bf1a0d101a2daafab854ef9e5dbe96e91a9c8d11ab0dff9b52dfce3e7ed01a0f4f1a3f101c08cb590d96cabebc1bd56faa9cbf10399dffcd522b1a3e9bd0195a9b1a5c15d95afb4e509b4e5e5c928cca9d2b1019bc4b78eb5018692f598e932b2abc9cd51c9efb6b501c4c1fcf2b911b5a9d5d10184adb791d501a3c4fafebd4fe4b1afa13ab2efb9d501adaafcf5d905e9e9d7a178e1f793a54ef1d2abd701c1e9dfe7db1aa8ccc9a3018da0da85a777ef988fdb248ecec0bf43a692ada701b69e9fe9ab0391ccccc37689da88c70195a19df5af41c0d4a6932c8f92b0c7019f879feccb01be9ee3d9b36abe9a8a9740cdf5a2c901b3c682decd0c84efc0957efcfcfc9969cbbb86cd15eaf1b7b13582b5a49901a7fac2e09d7e8a9df8cf2aa9d4a9b349c198969b01bcb9a5d29f0192c980ead13ee8b79bb514f892b3e74f728512f30302008927c5c088a737e4e8c9e315b0d88cbb25d080cdf733f9e9d58301a6b0d69f21e581d9973284aa9ad33a93febbb107c0c5bccd27ff96bfc5389ebf818103d5c6c7ed13f4ef89a934b3c08ca101e0878dbd1cbe99e1a52cddc2a2e10aa9b1e5b91ac8daa6f528f2c3ae813991ebefbd16dddbb29526fd83f3d12f8cd894af3fac80d5eb1cf7f098c32d9798d9ff3bc181e18b08edc8e2a729ac99e59f39cbc2a6db41db96c7b90f87ddc8d52fc6aecbcd3fe5d78d890582c9edc715a1f2af831db1c6cfe1276ed812e7030200891d9b91db9b6cfcd4fcef3fe89c94b7018fc9dfb68b018582b186ef088cb4fce301a7cfbbc08b2ad9bfb5ff0187f9b0b2b70b83b4a8ab01aac6baebd32dd0bee1c7238990b2ab72ead3d3ff45d69aebc70195b7de8d9b56fce0889501a6dea3a9e979c9eac1b101c9abade38501bee3ffb3e941ee83a9dd14d9cac1a564bb8de2f901c1dafedfb144e582d5a517d0c9eced67b28d8ec15ceadedfa501accca280f97fb7e998c102c1ed8eb501cabffce2894dca80d7fd20b5c7efc570978b919965cfdce1fd01b5b1a083d101889ce79b990ba6eb918d68c6dc8dc501b8a89faf99018b93e6c6e10e9deabcd503d6bc8db953b7ffaf8d26a3c6c6d5768589e8a937ca8be3a30187abcf84f75a97969cbf01a9f8d9be93019fb1ab8ef722bbaf84eb01c1feb5c8934588b9be8701a2a8aababf25b2aeb0b301c4f5b4f3db47ffb8e9cf3db88abab3018d99cddc87608594f3cf01afe6d895a371abda909d01c18d9db1f10193f8e4c9b91782e8bfad0cbbba90915c9cfdb1e52f88c4c9ad7eea87eb8140af89e5fb019090cd87cf62fc949f9701b2ddd7c0eb74a2d9bbe501c4849cddb90185c99ed8b34f69f812cf0eef000603b4011c8199fca75bb2b2f2ab07bebd929346efd6889701b18fab8a8b1dea9cb3ef019cccce9ff709a7bfc9db35fefe8d9375b097839721bca1a2ff60edba998301cb8d8f9af737e880c4db01b6cab2b0e323a5a3dac742fdf095c90182af898bcd2ebb93abb56decaca1b905b5d9d78d44e6f2cd9101c3c9a4b99930a495e2fd5cfbd4a6b5019caced9cb948b8f7bca10187ea90b2a51fb3bde7f95ee4d6ddfd0af0e0fde54aa1f9f3e90190f79cc88d01d0a8b5be917cb4bfddf901bbe5d8d3fd53af8689d10192e09effd53eeca99fbd7e9dc295c101aaf580d8f917cff282dd0196b2a3eee5038d9598c96dacea9abd01acde8390c158ea8db0a901989ba6a6ad01b7f3f2e1af24cee48b9301a3b195f79b108c87a0ff7aabdca2f301b9dcf598f765e8ffb8df01a59a98aee301d1f1d6f29b3eccc89bff01bdaefa88872a89ebb1eb0194a9c0b3df0184b1ddc37fe6e3c9cb01bf97fcbfcf0c9aa1aeb14bcbbaa4b501caadec90bd3788ddbaa101a1a8b2bc950e83a3e5f9018ce5d5d28101cc96eec885199993b6e758caacaceb04d6b6ccd34487cfc2d763e09bfdd901a391b4f3dd01c2ea81aedf4f648612ad03ae000a058a013ffaf6ccf52d87d6c0e907a196a8d13e9fa6d88529d0b6d78916dd96cafd3ae886eea527f4e6e2991ebb96dc930bc7f6d0872fd2e6f3af1cdfc6e7a30890d6e6a73f8ee795db19a8a6fdc306b586f1b725ad87b68f12b9e7aa8336c4d7cdab23d1b7c19f0f82c7c0a34680d7efd7209a97d7bf0da6f7cbb303eda7c5ad3aebb7f4e11584f7dcc90291d7d0bd37b4988b8124c0f7fef548cbe8a29d35d8c896912c9ef8908b19abd883ff3db6c8a7a72ac3a89b9b2189d895950e96b8898904dce88383275ba211f201c8000603b80101bb93cc85ab33e69191ff09ddfbd9876783a193bb70989bdbff01cdbdc196b301a3b5abddbb1c87f0ea8f01bef49bb78737c6e0c3db0dbecb8ae36ae3f0c59773f8eb8ddb01d19e90c88f01a795fb8f971fe8c09beb4ebb92f98501abe0b8b3b90181d8a2fac101defdc8b4f503bfe2cfd960e5888a8d36dcf2d195019482988bc9529be2aae101afc187e5950185b8f2ac9d01e2de97e6d107a0b281b564c5d7bbe93abdc282f10197e2e7bda559dd818e9901b782a6c8cd018cfa918fd505ccd69ca90ee1d0e4ed6c86f69fa141fee0e6a9019fa486a0dd5dbdd0bff501bae2f5faa90190dae0c1b109ada5ce8512c2a096c96fe7c5d0fd45dfb0988501a384d5d2b901d1d7a8afd34aa9edbca720a1d883af7dc6fdbde30186dbf886a701e4819dc0db01b9f98887e332cbcd94b701d5b7f7e1af4e8abcee832482a7b58b0181a7ccefbf018abcc7b883038f8cc4d701bdd9d7b9bf36ac9cc69364feefa3ad01c2a494dde101989bffa4e910eec4b1bd1a83befa8177a8e4b4b54da0cefbbd01aac5f4b5f101d998c7938b51eb8c9fdf27e2f6e6e70185889ca19b01b3daeefeb52cadb48b895b8086e8a34f569611ce0302008903b6000601010301005a0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_105Block8 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block7 (.nil))
      37 2154 0x30353c611960082030356fc10a2008202f8e992b88d7cf0d2d2e103d3d88ca48901d7dfccbedd0589b5fffc81038dbdc096d505e4a4f9e7fd03e8acba82d102eab09a8ffb6eb7daaacf03c59f93fbf701c9a6d496cb04fafd87d3ef02ff84c7eec305d5ec81bfeb03d9f3c1dabf02cdbea9bfd751c5e9daab03a8ada3abd301acb4e3c6a704de8b9783cb02e292d79e9f05b8fa90efc703bd81d18a9b02bf85b197c5438cf1b2990399f4ab83c1019dfbeb9e9504cfd29edbb902d3d9def68d05aac198c7b503aec8d8e28902b0ccb8efb334d3f98a87038bbbb2dbaf018fc2f2f68311c6d383ad04e4a6ccba8103e6aaacc7ab276aad19f6030200890000030311bfb7fb0102dd9f18ff028b00081201129acd9f0102bb9818ae03030c000601d0012ad8a68cb70faac096f303c6b4ea8b13908fb2e70b91d3a1f31adbadeacf0ef7a2bde71ec0fd86c310ea8a8be120b3e4d4bd14cfd9a7d52499b3f0b11c9af7dfbd6d91e9f92080c6fbb104d2e185ed088592c8d517ceed91b10beae1e4c91bb4bcada513b6809cb122ffdae58d179bcfb8a526e5aa8181198eb7869f28d891cefb1cf486a29301c6a0accf24bfa4d9fb0991bee4b728a4f3f5ef0cf78e80ab2a97dbc3e90ee9f5cea50385eaa1bd12cfc4ea9904f8d1efb714c2acb89306ebb9bdb127028ccc17bf01c800080b9e017b8dfe80ad27cedb9bd908b5a688b13cdb93d9dd32ce9784b966f484d5e547dacfc2bd7c80bd93e929b3d9c2d15dd9c793fd3ec09280d572e5ffd28168d982fcdd1599e098897de5bbbae12aa698d68d44b98fbee378defd908f59c5c7fce70686a598930183deb8f8ef309f96949b1185e180f345abced29f7ac3fbb7872784d8d2b307eba3bf8b3c919190b7328494bb9366aa828cbf4790ccf9977bb6bacac35ef4c2f1cf0bb5a08cfb7480fbafd320c1d8caff16b4dbf5db4adac9c7872bc194b3df5fe782858b0d9a9eb3f341c08c859f22a6d6f1f756ccc4c3a34cbfc7edff0180e5b5bfab61cc80ac830e8cddc7af289fd4b0855cc5c281b13dac8cee8971d1fabfb567c4fdea911485db85bd7cd1b6a895299293c3c15eaac0a8a90aeb9dc3d573b6f8e6ad1ff7d681d915ead9acb54a90c6fde12af791eab95f9cffbbe579aff6a4bb25f0d3bfe706d79eacbf3afd8bfdeb30f08fa8c76595fcf9f345fcc7e6cb7aa2b5b7f70cd09beacd40f689bbf921dcd4a8d15682c1f9fd7095b8e2d31cd695fdff36e98ce6d54f01f1ec16f003930005088301a9f8b2b73addecd1db1ee190ca83569584e9a755cfc0f99b029ef0d29f7186d990e71dd688e9eb6fb68dc0c31c85bd99c708e191ef37bcd5b19336f791c1876eab85e0ab52aea9d8d30189e29df7f76089f5e4b90cd9a5bdbd7bc18dfc852890bdd58927caf9e4fd5efeee84a1438291fcc97ab6869bed41b1c6aca578e5bacbc95ce8dec3f109b88e9cf508f2caace940a6becc8d24a9e2c4b55bddd6e3d90480e7bbfd3bb4dbdba11fb7ffd3c956ebf3f2ed56a6b082e102f5dfdbe571ddc89aad1eacf7f3b1708cfcca891cdcaca38d5fd09bb53893c4bad937ce80cacd6f81f4e9f1538598e299018ab98d81bd60e0e4edff0db094c7837c97fd85cb28e7acdecf28a1e8eec35fd5dd8de743d981868f7b8cf5a5b34288b5b5eb79bca9d58f5dbfcdcdb70a8efda6bb09c9b9b6af40fdadd5d32580d1cdfb5cb4c5ed9f32dc9dd9e16a9091f9854e93b5f1ad0185c7aa90d1018581e6a0c531d195f9c915d4b9f1f14d88ae919523b085fdd75ae3fa9cfb3ee79e95a3769b92b4c74cc2eaa1890183f6dec0ad5a9eb6acef4f01e99f16d0030200891697fbafcf16d7a1eecb17d5eeecc3189595abbf1ad1d5e6ab1b90fca5a71c8fc9a39f1cceefe29b05b395ad8905f2bbec8506f188e9fd07b0afa8f909ecefe3e50aac96a2e10baae3a0d90bea89dfd512e0a4d19d139fcb9099149e988e9114ddbecd8d1799ff87f917d9a5c6f518d7f2c4ed19979983e901fbbeced702bae58dd303b9b28bcb03f8d8cac706b59985b306f4bfc4af07f38cc2a708b2b381a3208db3f5b120ccdab4ad21cba7b2a5228acdf1a10aeef3bc8f0bae99fb8b23899aef992701e4a616bb0302008946989884990fbed0cad52fefbaae8d0186f9ebcb89039dff81f55aa8b09ef17ad99a82a943ffd2c8e50b8dc5d3ed6297f6f0e90182c8e0d4a14bef999add55f7a5a8891f9dddeec53fcec7d1fd08f58098b934ba98e6f7018bc4ca83f31e91bb90eb759becade77fa3f8bb9348cab181cf68fb9ae58732a1d3abc3018793bf8d8b50b9f7d3c770eae1b6ff3a9199fdbb4499a68ae70dbfded1a32df0c8b4db0184faf9d1d710fe9aacb36888cbc9af0188b9b5ace751dfedf3a35be7fa80cf258eb2c78b45bf9caac30ee5d4f0ff63d7c0d2c72cfdf999834daee2fcbb16d59bc2f720dda7d0a377e7d8ed9f0ab4c9fa9761befb9793018d8493e5d156aaccac8d76dbb68fc54081eed6814a89fae3ad13b0b3a9e933e19d8da1018aebceaa9d51f9c1b5a51b9ff9fbe13bd0e3df9904f79ca5d50effa8b3816689d9cffd0186bac3b3b54fe0fbf9f17ba694c8af44cccd8eeb64fdb6f2a32ea3efb8df38abfbc68b01d2b48cc722839defff798dcf8cfb16eeef84f96df9a0a1f54691aeed57d0c2cbe9018395db9aa74cbc93e0e37881acafa14f01daf916b107fe000601d001030311de91aa8109c9ccd8a52d96a0a3ed2581dbd2913090e1a8c527fc9cd6e917d393b3b10fbecee1d525af9af0a71d9ad69ecb0cf1ccfb9304dd88a9b70fec8dffeb07d7c9ae8f2ba49cf9d7238fd8a7fb18dbd18df310c78cbc971e8398df2bff9bb6830398c49db72ef9dcbadb1ed0d397a316bc8ec5c72cacdad49924989682bd13ef8cdf850bdac88da916e9cde3dd0ed589928132a1dcddc92a8d988bed0c8887abbf03f3c2d9e327c096a5ab1fabd1d3cf01a6c0f3a12d87d990c50f82c8b0972701bac015ad03020089030301d000470101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block9 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block8 (.cons rankNinePacked7V6component_105Block6 (.cons rankNinePacked7V6component_105Block5 (.nil))))
      37 2331 0x3030303060004f1c39695cb029dd2d1d7d703dee1eecbef018af1aa8dfb01b99f9fb8b705ce9f80eac326bdf7eedb04bbbdd9a0e70391c5b781ed3dd4f2c3f901fee48fb8910693e3f0ea9d06c291e694d903eea1a1d6e505afb0becafd02dbbffa8d8906baba9ecab103e6c9da8cbd05a7d8f780d502d3e8b2c2e1038296a7ed9d2ea5e3afa901efb580a3c10684b4e1d5cd04dabcbfb6d30286cbfaf8df03c7db97ecf773ead3af8301a298c8d9bf05b798aa8bcb0fb7a18fe304a4b782c1ef02fabee0a2f526ce9be58101e7ddb8d99905fcdd9a8ba504d2e4f7ecab01fef4b3aeb754fc918fbd27748719c401ee000610a10103030000030304000303030328c2badbbf12ab85d69b0f92b5c3d322919ab6af05c8c58bfb18c7a9fed715aed9ec8f28adbedeeb08d6d7a0991bd5bc92f518bcec80ad02a5b6fb890ef2fbc8d521f1e0bbb11ed990a8e908c1dba3c51babc499cd05948f94a901fbbf81e114faa3f4bd21c7e8c2890bb0b3bce50897e3aa9d1b96c89cf924d5fad6a70ebec5d1830ba5f5bebb1ea4dab19701dc8586e314dae9f9bf11c299e6f724c0fed9d304ea979b8117e8fc8ddd14d0abfb9527cf90edf107f8a9af9f1af78ea1fb24b6c0dba92702b1d817fe01d5000801d1011490da8ed115d49cecb518dba2a7fd1a9ee585e121f0b2dad523b3f5b8b926bafaf48127febdd1e528e09f80d72aa3e1debb0189aba98302ccee86e70a9ebbdbdb0be1feb9bf0ee983f58710acc6d2eb25ddecf3e327a1afd1c72aa8b58d8f2bebf7eaf3079c89cee708dfccaccb0be6d1e8930daa94c5f70e8bf5f4e90fcfb8d2cd12d6be8e95149a80ebf91bebcec0ed1daf919ed120b696da9921f9d9b7fd22dbbae6ef249efdc4d327a683809b28e9c5ddff29cba78cf12b8ee9ead52bf0cb99c7270284c0179101c900080ba40145a587c9ab0184f4bef79f7894d5bb872be5b4d0fb51f59986bf05c5f89cb30184e4e6f89b38b5c68e8f6b95bc80e71ee69b96db1286b1dac351d5e988b777e5cdbdfb2bb6acd3ef1ed6c397d75ea5fac5cb7e8dd69cc531deb5b2b924fecbf6a164ce83a495018adde7d9d93eaec6efcd31ceddb3b5719e94e1a917ffb2bc8157cee9e9f54aef80addd018abeb7dbd124cfc3f995649efba78957bf91eaf10b8ff180e563e09baaf917b0fac0ed0ad19184d54aa0c8b2c970b0ace88d24818bfe8117a1a2c1e956f0d9efdd0189d0cfe2b53da1aef8a930c1c5bc917090fcea850aa28987c949f1c0b5bd3d91d6f9a57ce18ea79910ca91e6935099c9948743b9dfd7ef0183899785e31d9aa3a3a75ce9dad19b5089f1958303dad0aaf736bac69dcf7689fdcbc369aa948fab1cfaf3a59f438ad7dae30182da8f88d775faa5ccbf29cb84e2b349b2e0b9ad01898297e7a17ca2aeab892ff38dc0fd5682f1f6c109d3d18cb50188f2bfe89d3cc39efe915caafad58b0ffbd9eaff039bf0aee742eba7dcdb62d383b3d516a3e2c9c9368bbea0c34f01eac716c303020089569aa2dcb156f8e9f7cd58b5f8ae855994bfc9a15ceda3d1ad5dcbeaecc95f88f9a3815fe7c0be9d6a93a5bba56af1ecd6c16caefb8cf96d8dc2a89570e6a6b0a171c4edcbbd7381fc81f573e0c39d912ccae9e29f2da9b0fdbb2ee6bfb3f32fc586cf8f339dead79b33fcb1f2b735b9c0a8ef369887c48b40c3ecc19341a2b3dcaf42dfc292e743be89ae834796edb68f47f5b4d1ab49b2c387e34a918aa2ff68b5f1fefb6994b99a976ad1c7d0cf6bb08eebeb6f88f2f3f76fe7ba8f9371a4c8c5cb72838fe0e77caef4ddef7d8dbbf98b7ecacaafc37fa991cadf018381f5d2eb0183e0bcee8701859dcba4bf0185fc92bfdb3ee6b984e93fc580a08541828ed6bd41e0d5f1d945b9b9f9e5469881958147d58fcbb948b3d6e6d552dfbbe3dd53be82fef954fb91b5b155d9d8d0cd59b2bcd8d95a9183f3f55bce92aaad5cacd9c5c91597808ad715f5c7a5f317b2d5dcab18919cf7c71bea80ffd31cc8c89aef1e85d6d1a71ee49decc366d8bec2d167b785dded68f49494a569d2dbafc122bd81f4cf239bc98feb6b8fe9e5f94f01e29a16a40302008913c395cff92bd981d7fd2bd49bab8513b9c8f6892bc5e8a49d13ab95efa113a6afc2a92bbc9bcaad1faef2afef07949ffaf3078fb9cdfb1fa5a5d5ff078186c7931f96f2cf971f928ca29f06f7b9eda306d5edb2db1eebd9badf1ee6f38de706cca0d8eb1ed8c086ff06bdedd28306b987a58b1ecef3ad8f12c1ca92d12ad7b69ad52ad2cfeddd12b7fdb8e12ac49ce6f512a9cab1f912a4e485812abad08d851eada6f2c70692d4bdcb068dee90d31ea3da98d71296b0fe992aac9d869d1e9ef3ebdf2701ddb516900302008925a7f4c0df0190c0fbae8342c8d0f4cb1bccbbd7ef7d8a89dca3568df4bfc70895ca868f73aed0f3b308a3fbffab73bd82eccf25c4d8b3970190dddfa0bb6086919aef3989fbfe937da6edcedb56aad8b1ff42eccde3d11bf0b8c6f5608daa97bd399194fae108b9c6f59573d2cde2b925daa3a9810190f3aa96a525e8d5a29d019181dc8fc14389b1d6891c8d9cb9ad7dcaeabde156ced5a18508d6aae7cd73efb1d4f17df680a9b556f9eb8cd90981c0d3a1749ac7c0c543c2f9baf91cc6e49e9d60e3d5eee539e7c0d28960f287e88139f5f2cba57e92e49bed5796ceff9126bf80f9c50191d887e6e943dfddadb11ce3c890d509a5bdc2a774bec4afcb26c699f6930191dfa0e3b76187d2ddeb3a8bbdc18f7ea8af91d757ac99f4fb7eb6e18af357bacbee9709c2a1b4df74dba8a2834483da9cb71d87c4ffdb61a4b6d0a33aa8a1b3c726ea96e5990192839dd2bd448af399851d8eddfca97eccac80dd57d096e48109d7ecaac974f0f397ed61b2e8c9bf3ab6d3ace37ed3c4fdab57d7afe0cf4499a592a11d9d8ff5c509df85a7974f01d4ac1686030200890303030322edf5b7b732ad97bff31be8b9f4eb2ba7dbfda70dddc2efd31d9ce4f88f06d887ad871697a9b5c31df6fab9e12db69cc29d16f1bef79526b0e0ffd108e6c7f1fd18a5e9fab901e18cafb111a0aeb7ed148984beb523c8a6c6f10d83c8fbe91cc2eb84a534bbf3d2d10eb7f3ff8d2db6b8908507b2b8bcc10f9289c0df1ed1abc99b088ccdfe9317cbf086cf2fc4f8d4fb09c0f981b728bfbd92af02bbbdbeeb0a9b8ec38919dab0cbc50395d380bd12d4f588f91ab4c68d9729f3e895d331d3b999f12701b4f01583030200890cf100470101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block10 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,true⟩,⟨163,1,true⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 4257 0x3031e9fa5f6fd23b3eeb4d12ddcffaff9018ba0958d1af28ac9b12086d387852aafe482ad2fc4acc081199bbcf2cb1eb085b09f28d996abc72deddee99b15eea1c4ff1b82ea82d325abfafdfb2ac0c3bbcf0f93eae9e714a8b3a7bb1ed1c4a2e323e68ce0b70be6cfbc9b10fb97f9ef1ba4a8f59720b8f1b2eb0a9081e5b50fa4caa38919cddb9eb11ee2a3dc8506e2e6b7e90bf7aef5bd16a0bff0e51bb588aeb9058c98e1830aa0e19ed714c9f299ff19debad7d303b5cb8a9d08ca93c7f12487cbd2fb2701a9d015e701cb000a12870132f1dcb1f3018f82deebc706c5f3a4ef62d6f5dec34e9dd9a7e709ffa3c4bb21f1f09ae37e82f2d4b70184f5d393cf40d79db0a358c9ea86cb14abb4a39f01a0a1d089c35c839aa69773f5e6fcbf2fd7b199935ddff2b5fd19c1bcd2d131b489a8f9018dc58be2cd798befabf134edb9c8c54ce0869eed08c1d0bbc10fb4b0fad96bc5b3b4ad0183b8808ad53f99caa7a92ae0adf0cd0186f1b0aaa1019ee3fd80c95ac5c79d9d138ce6a1916f9de8dae5018790b5b18d42f1ffcde12eb8e39785018ac9e5d0d9028cfa8a815e9dfcc3d56590dd82ed20f2a79fc138e4f3f5e90194f5f6afbd0180bcd9f8e13c9ea495b55490f0ebdd0ff2bb88b13dfafca59b019a8bfedeef11cf9398976de095d1eb59a6f99b8f1588c3b7e32cfb908e8b01898c92c7df018ffef386f74be0bda3cb63d389f9f31fb4d496c70afbb7dfeb678cba99bf7eff86efe73ae0d18cbb68e992a9a524cadcc5f93cbda99ca10198ceabd5f50184958f9f993ff6d9bbed57e9a6929513caf0aee941d3b1cbd3019de4b485a715a7c8becf71b8caf8a3019fc18c958d5ba2d6b1e10189ab97cecb4f01948b1586030200890ffee2b3e31b909dfccf31b3958ea706c28ff7930896f983af13a8b4cc9b29cbabddf334dce7a6df04a384ab950fb4bff48125d7b785d930e8f2cec532bddbdae107ccd6c3cd1defcdd5a52981899e9122ee88f9f92dffc4c2e50e9ffaf4bd19b1b6bda91b869fc9c52697db92b106b891c48911c9cd8cf51792aaf1ab22a3e6ba9702c49cebef0dd5d8b4db0faac1c0f71abbfd89e330def49bbb05edef84a70bb6cce8dd16c888b1c92ceaffc3a101f9faac8d07c2d890c312d493d9af189cf1bde5270190a414f80302008928caff9ff923c99d94fd19c5d8ff8514c3f6f48932a9d29edd2da7f093e123a4abfde91ea2c9f2ed1be1d8edaf16dff6e2b30cdcb2ccbb07dad0c1bf25c0abec9320bec9e19716bb85cb9f11b9a3c0a3028f8c889b33fbefdedf29f8abc8e724f6c9bdeb0beddf86ff06ebfcfc8333d6fec7cb2ed59cbccf2c94abb7912792c9ac951d8f85969d188da38ba135f2feb5f530f19caaf926edd8958121ebf68a851fab8584c71aa9a2f9cb10a5dee3d30ba3fcd8d708e38bd39903e1a9c89d01a0b8c2df27018b9814e30302008918a682af850190f5e0e591329dd2fca902f1cc87f5668cf496f136e0eda2bd018084c4e49550d8bdefe159def2bc892ab2ebc7d573d6c389ad44aabc94f901a7c5e4a3f57899ddafc119c1cfc6d9019291adfce57abbaac2cb4b8fa3ce970194b2fb8fef6586f49bbb20a6b6fff70198f695b6833a9e87cd9b0af280d8e713f8b5a58f018cc893db9b2df085f2b301a6bfe4a8bf61dfa78cfb32b3a098c77bd6f7da9f4caaf0e5eb0196ea95bf9767be8ecae308e680e1fb0181b5df98873cd5a1fcc30da99b888f56ccf2c9e727a0ebd5b330a7a0a1db7b99ada74a9ef0eeff1af2e9facb7e8e9289c74ee28b9593019885e2d6eb68d9dbe2b75183d8a89d21d7d1b3e96afba8f5c13bcfa2818d019eeaca90896fbec39bd510e6b5b2ed0189b693e8f90192bcc8b5a16390c1c0ed04b8b3d8857d88928e9138a7d4f2cd08fbcdfe99529fa5bff122f39ecbbd0b9d9b91a30183ecf9c7af2594ebdec7019de4ca94d359848cf98f29d88684db72fbddc6b343cfd6d1ff2bf9d397e501a4c9b1cdf145f1a3e58916c59cf0d501a6eafee0fb77bef7ecc75fe8f4b2ad4f0187831409e3000515d20110ccd0e5cd2ad1bec1e12694ca95c907d2e88d9d18dded918132e2daed952ea5e6c0fd0fe484b8d14393b4bb1ac88190cf168b8ce4b7308ffac0cb08d4afdfef22d99dbc831e9ca98feb38a196ebff18f6e8b6d732fbd692eb2ebee1e6d30ffcffdea7218884e28b02c6a2d9df36cffe9287188e9c89db08edab85c522f298e1d91eb5a4b5c138ba9291d510fec7b0f92b83b58d8d26c6c0e0f50884ded8c931aabdb8f312e8dbb0c70eabe784af28b0d4e0c3198fe3dcad3394d1b8c123f3e0b4ab2701838814bb0302008907d7fed5a9669fbddce576aab8b89d27edf48c9901a6cba8cac5588ee49ec16899def9f919dd9acdf5018aa9f5cdfd3bedb1a1f94bf8abfdb101aabfeb84ed7c999c8fd92ddcd7e3d53de7d2bf8d019caf91c6c91eceedd6e77d96acdea3018da1a7b9db3ee4e38dd710be9498c36f85d39fff7f90cdfbb730d489cfb301a1a0e4cfbb52e4a0a3b762ef9afeef14b2d6d2eb0193908b919744d3c6e59354dec1c0cb06a1fd94c74cbccbd9e301ab848ae19f0e8b8289976cd2c190d33eabf29bbf019cf3b1a2fb01acfeabfeb35ec1e7d2af228abf9ef70180d1fea6b30190dcf981eb42a0b4d5e713f9e5e0d372c1a4e88f0182cc9fc3c7348fdb97c363b3badba114f6f6af9d2581f18ad50183c9b0929155a2e19cfd06e69cf0f916f197ccb175b8d6d3ed3981aea0b50197c8eda7f101a7d3e883a95997a3d7a52af0d4e2910189b893e9cd0199c38ec5854b86ca99817aaaa9dcdf2bede5b0db3bf8e08c93019ac09f93cf6c99d09ebb1ddd8bf2b72de886cdef018cafc5d5ab0ecfa1e5c96d96e0ed857da1dbc8bd2ee5979cb95e88f6e0970fccb2b4933ef091f7f14f7db714a104f0000603a5013dbbd085ed38e48baa992fb581f2f12addbd979d13a7e5ccf90ed0a0f1a505a197b9fd49d2dea9718cb297d16cb4edbbfd6385e484d55eae9fa98146f8c7dedd42a183838938f1f9cbe1349ab4f08d31eed2c2a32d978de6cf23e884afa71f90bfd3d307dae889af0383a3addb01abe0bbb2f301a788f6d79f65bfb4d48760e7eff8b357b8e6c18b52e1a1e5b73babca9b9336d485bfbf2da4fc889728cdb7acc31ad4d7bb8f15fd92dfbb0cce89a89307f6c4ccbf01a2cd8ebedb019df5c9e3870194c6c0abdf018feefbd08b4ea5b9ccf349cdf4f19f409eebb9f73bc7a6dea32491cf93ff1fba8ab8ab168b81818311b3bca5af0f87d9f7c50ab0959bf101818be4c901aeb5e8c5b501978090fb910192a8cc9fbd0188f9c2e8950184a1fe8cc142d8bc89a93e80f7add534d1edf6ad2ffaa99ad918c4d1d0b513ed8cf4e10abe83bdb905e6bee1e503badcb3fb01b0efb994e701a7c0afddbf01a2e8eb81eb018bb393b7c70186dbcedbf37dacc5a4cb78d580c8f776a99e9b8d71d1d9bfb968a2d0889163cb8bacbd619fa8fed35cc7e4a2ff5a9c81f5954f76bc13fc039f000501d201050db80123a9c0c1873da7eec98332e9d7e9fb0ead9382f713af93cce32dadc1d4df22efaaf5d73cedd8fdd32acfb6ca910692f1e38d3a8fcdf38515d3898c811ad589d5ed34d3b7dde92a95a0fee105d8dc97dd399ba2dca514deddf5a10aa0c79699249ef59e9529a0f5e88104e4b180fd38e18d90f514a4c8a9f10286a5f6af1c84d3feab11c6bd9fa32bc4eba79f30c6ebf18b0c8aa78a8701cc90aaff1bcabeb2fb09ac9bffb923aaca87b518ecb3a8ad32eae1b0a920ccbefce73acaed84e328accad1a1276c8913bc01c8000603b201019be89db5f901b3d7a5d5b52290babced39ffc2dca901b1aaebf9d507f4f8c1d137d38980c94fc291a0851b8b8da9cd32fa95c98962d8a688817ac7aea7bd30cddbeda948bce48ce5789af4cbdd019089fceb993baf838f97539e8baed30182fc9bedcb019aeba48d8750f1d1d2f368e0d9f2af0198beeab1a701b0adf2d0e37bf6eedaab0193e5f6f9e7029f8be19f1a8e9480db0191b9bd9e8701a9a8c5bdc317e1daa4fb2fd0e2c4b73be1ca999353d0d2b8cf0183aee2f7c7019b9deb978351a498dcef6993a0fcab0198f1b1bba301b0e0b9dadf7ca9b5e4a7019498be83e302d1d2eb9b1ac0db8ad70191ec84a88301a9db8cc7bf1894a1aef73083a9ceb3019ccdabc9f101b4bcb3e9ad22f5c8d0e53ae4d0f0a101b28ffa8dcd08da86d5c938b89794c150a79fb3fd1bf09bbdc533dfa3dd8163bdb49bf97bacbcbbb531b2ea81a149a1f2a0dd798082dfd50190ef8aff913c9491a38f548399c2cb0183e1aa81c3019bd0b2a0ff51d6dfe6eb69c5e886a70199a3f8c59f01b19380e4db5cb88788d974a78fa89501a4859fe78d01bbf4a886c96799aeaac77f88b6ca832aadbcee814f6684139503ac000603b20171fe99b8ef019ceef3fbd32ee79ea59b59d7f8e7ff6ca2b2d9f30197938d9cd7298bb7c69f53fc92898360eae59bfb018bdbbfdedf1dd3ea88a748c4c4cb8b5b8efebcff0185ffd8ffe317f883a9ab42e8ddec8f01ba95d0bbc1219da0a2a576fed5a7ed01a1efafead101b4b9e9dcc51bc1b9c3a971a2eec8f1019c93c98bd501a9829c9ecd1089ec85b165eba18af90190dbfbcddd01a3a6b5bfd10aae85a6b5608fbaabfd018b8094eee10186dbb3e4e501b1cc8ea7c943c4b8d1916eb59393f50180ffcd85e901abf0a7c8cd3de8d1f29568d9acb4f975c7ffc7f101a0b8da8ad532b184b49d5da1def7816fec98e8f5019adcf3abd92cd59dd5a157c5f898850b89e08bb735fabace9b018bdbefd3e301b6ccca96c705adf9acbb309ed3ef9f01868088f4e701b0f0e3b7cb01bddfb6cac324e786b1a77ac8bbb6ef01a5b995f9d301b883cfebc71f8b9fd2ab74ecd4d7f3019fddaf9ad753a1978e897e91f1d0ed108a9bfab53afaf6bd994dc5b0af8d78b68af1f10aaeb59bb9359f8fde9d01accc82adcf13d3d294b369b58799fb0194a5e1dcdf47e9c9d09172daa492f5269e8c86a74f63b5138503ac00060583011cd7f7f68332ddb6bfef1ba5a2dbc731aae1a5b318bff8a6cf2ec5b6f0bb178da38c932d92e1d5ff3895c0faf50ad7eecce136e2ebe0b909a599b2a533fdc1abc106bfeefdad32caec9185058d99e2f12bcdc28cd941d380d6c52a9aecf29d40a0abbc8927b5c2bda53dbb8187912682eda2e93c88abecd503c7fa99cb19cdb8e3b70295a4ff8f189ae3c8fb42f38bc29715b5b9948341c0b6a7db1482e3f9c71f85c39ebd358b81e8a91dd2ee848133d8accded3edb8bf2e3119db9c4cf1ca098e9c5275c9312dc0302008901cbb2c89c970191fa8ab3db1f898ee2e301b3ca97e8a762a9a9cbfb28f0ebe3bf0183f9b780c74ac0f9988b5e90b399c324d7f5b1877fe0c0ce8f46a882e5d301c380dbb7a70189c89dceeb16d7a1fdf301ab98ab83b7018ebc8c8f995583cea6dd01b08c99c3e576d3dbdba925b2edbefd01b9f3f6c4c14782faf3c90dcabd8b8d2199f78cc501b5db80928942ea84c19109b1c6d8d501868a9faaa94cd1e1c1ed01a7daacdef56ea1eef6b914cf93f59d01a9909cfae1369fa1a9e901cae0aaafad79bfbc93814086feaac5019b8fc9c7cd61d78bdf9175a6c5e0c93bee87f88d0196f6d395955dbe95acd90c9da790ad01a0deb095f12dedb4c4f901c2aebdcabd01a5d29ed69f6c99e0ede301c7a2ac8aeb018de9eea2af3cc98086830390c29dc75e998dbacf24e0cfd29338b089d3cb01ccf192d98f5a8097889720c7d99fdb019da0b1f1af63e7f488f301bef0bfa5fb0185b881bdbf68dbe2c9a12fa3a4e0e5018aabeffded50f3b295b101cdcc8ae785019493ccfec921a2d1add101b5e3dab395019987bbbef75fcefdd6bb01bad7c8f3c301819f8b8b8764c2ec96e92b8aaeaead0eae8fba8f4f59f312c8030200890303030303058600580101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block11 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block10 (.nil))
      44 2930 0x516ea018203031e871c9a0082030334f01bb7008203033ba618ec00821900050101034c9412b30082030303031fe1bce1dd04e0e1eaf117aadafe9920cfd7c7ed06bd97b7910fe29480e522ac8d948d07abb29da11e90dca2ab039081abbf15d9fabee71efef788bb04ecb6f7df0e91b3c1b320dbacd4db05dad1ddef1aef9ba3c7249497ed9b12b8b9c0831bddb689d701caf5f8fb0aeff2c2cf1db9ebd5f702b990df8b199ebae49522c3b7ade910e7d980d11a8cd5caa5249fecfa89099f92839d1be98b96c568b09fd917cddaa4e320f2d6eeb70f96f8c19f18bbf58af30afbc7cfbd14a0c4999106e096dddb2702be8419c801d300080b8d012f87f3beaf0fbcc1cb93438b87b0db23bfd5bdbf6b91af95b34bc5fda2970caf99bbdf5fc99194c370befcf7bb50f3cb849f11dce79de764f6def6cb39e38f82bf1a97dd8fa34de6a2f4eb2e9af181cf57e7ecee81389cbafae56beb80e0ad4c9fceed91218bfef98501c0cd85e9358f92ebb115c3e0f89526b9ccdb8d06ee9ae7f13abce0cdb91af1aeda9d62c388b29142f7d6bef503e0f2d8bd56faeab1a136c2b681a516f7848e894ac5c9f3d12afa9880b572cbf1d8a95380bfe58d13e9dbfed56783d3d7b9059495eeb158ae8dc7951997a9e0dd6cb1a1b9c1419dd1c5b521d29fd29955a0e5b7e135d5b3c4c55fa2afb0f73fd6fdbddb4099d7a353da91b08728c6c1bbfb08fb8fc8df3cc9d5aea71cfea3bb8b2df48f9e830ea8ddaae741f7a390af22abf19d9369fdcaf5874ab29981eb0b9bb59bb35eb5acf497159cff94c968b6f6edad29a09386f509d4e193d951a6baebcd31db88f8b165a9ceddf945de9ceadd6fab98d78f4fdfe6e3f310c982fdbb63e2fad69f1acaccf6d16de4c4cfb524cc96efe74f029eae18f2030200896fe39ba9fd36d3f9eaa939deefbbc14fcdfbed42ffd0af8909f0aeefb50cfba4c0cd4995bbd1b95ee1f389e125d2d1ca8d28ddc79ba564f7deac9131fea88eed6e98bf9fd971a3b4f0f1389493b19d56a19ef9d31d91fdb9ff209cf38b975cb78a9c8329bdd3fedf65d7eb8fcb68e2e0e0e32fd3bfa18f459ff6d9b70c90d599e30f9bcaeafb4bb5e1fbe718bcabdec354d6c2efaf57e1b8c0c71ed29780f3239da698ff5fb7bda9eb62c2b2fb8329b391bbaf6be393eecb32d3f2aef735dee8808f71f8ff90fb129bfdf8e34eb69589cf51c18adae718b1e99b935ae1ebceaf21d2ca8edb24ddbfdff360f7d6f0df09dba9e8d545f5c0f9c14980b6cad90ff1958b8552a197bea11991f5fecd1c9cebcfe558b782e0d16e83ba98f934f498d9a537ff8eaabd7499a5bba9419fef9e850890cddeb10b9bc3afc947b5dac0b565c2e688eb2cb3c4c9972fbeba9aaf6bd8d1ab9b38df9b8df774f9b29ee302daef9fbb3ef586b0a75d8291f8dd23f2f0b98926fde68aa16397fd9b8d0bfbd093834895e7a3ef66a2f2eca54f02949518cf0302008901cdd0a6e503cd84b4d907cbecd0c109cba0deb513c8a5a3f915c7d9b1ed19c6c1cdd51bc5f5dbc908dad9ffa30ada8e8d970ed8f6a8ff10d8aab6f31ad5aefcb71cd4e38aab20d3cba69322d2ffb48716f4edb09f18f4a1be931cf389d9fb1ef2bde7ef0199d6e6f303998af4e70797f390cf0997a79ec31e81f788dd2081ab96d1248093b2b925ffc7c0ad08a6e0bfb10aa694cda50ea4fce98d10a4b0f781258f80e19b278eb4ef8f03b7b1c4b705b6e5d2ab1aa1b5bcc51ca0e9cab909b5cdee9327028ea818b9030200891ec2fef4d3539e98f3a744e7859bcf01d4d7c5a319c1ca94c74e9ce4939b3fe5d0bbc374c0eaba970fbee0d4af4499fad38335e2e6fbab6abe80f9ff0abdabf4a33f98c5f2f730e1b29b9f65bccc99f307fcd1c49d3cd7ebc2f12ea0d7eb9962fbf1e9ed02fb9ce49137d6b6e2e5299fa38b8d5dfabd89e170e5faf8f92dd3cda2cd1f9cb9caf553f7d3c9c96be4c698ed28d298c2c11a9b84eae94ef69ee9bd52ddbeb8b10fcb90e2850193fd8aad35ef9789814ddc89d8a50ac9dc81f974808fffa130ede2a8f543d9a0988d46f2c1e169fda6bf8926eaf8e8dd3ed7ebb88173b385b6d564fbf1defd21e9c488d13c979187fb70f2ab86cf62bb97aef71fa8e9d8cb3795dca7ef6bf0f6a6c35db9e2ceeb1aa7b4f8bf2d92f2e7d761ee8ce6ab53b6f98ed310a4cbb8a72891be87cb5cecd8869f4eb5c4aec70ba396d89b25d0e3d7c55aabfdd6994bf4e9fec108e2bca89520cfaef7b955aac8f68d46f3b59eb503e187c8891e8ed4c7b352e9eec68744b2daeeaf01a0ad98831bcdfa97ad50a99496816ad6e195ab4f02839f18ae0b85000601ce01030323f4d1d5cb02c5c5ddd717cbb789ef228eafdffb2aeb86c0b709bbfac8c31ec1ebf4db2984e4cae702b49ca7ed0cf794fdf921fd86aa914dfab29d09aad192d913edc9e8e528f3bb94fd07c4af9d891797bae8b121dab3bebd0aeea09cd515b198f2e11e8defd39d28d0e8a9a911e4d587c11ca7cdddcd21c98a88d319fe90df159fefbcf71fe2e8938328bfbef3bf0790b2fbcb1c96a4a7e326d99cfdef08d4daf50acbcdb1811fd1bedd992a94b7b3a503c3ef90ab0e86e7e6b713a8a491bd2701dcea179e03020089030315bccad5b70101ccef1782030300891482f6eca30cc39da1b70189d2aa84df018292d0b9f35cd490c3d75594b6f8eb469583e3933ed5aa98a761e883f9bf5aa8aaaed34ba8f798fb43e99dce8f1eaaddd7f316eb848d8707ebd0f7af2bf7acc342d3aac3cd3b93d0f8e12c949de38924d4c4989d018ba4c49b810183e4ead09574e5b7babd6da5ddefd104a9f7d7e90188f8de85fd79f9aaf0a572b9d1a5b94cfb91af9d45bbb7e4b136bc84ced92efcab83ed13e5d1f9a10ca5f8aeb50189b58591dd0181f5abc6f15cb6ebd0d554f79285e945f7def0913eb885a5a561cadf86bd5a8b85bbd14b8bd2a5f943cbf8db8d1e8db8e4f116cddf9a8507ceac84ad0ed2b9c142b685d0cb3af6ac85df2bf6f8f08724b79fa59b018b879fa7ff0183c7c5dd9374c892c7bb6d88b8fccf048cd2e4e70188dbb992fb79dc85fda3729cacb2b74cddecbc9b459e92f1af369edfdbd72edf8690eb7186b9a7f569c6dfdd895ac7acc7b15387d2fcc52dc99386a92689b9bbbd178a86a5e50fcaacdaf951f1dff2834ab286a7973bb2d391bf33f2f9c6d3769aacdddd6edad392f124f3c6b0fb4f01c0da16c3030200891f90d29fb175e5fcf38d05ebb49fc55cc0def3a161f3c79dad29f6a2f3c948cea99dc110d184f3dd58e6e29be520e9bdf2813fc1c49bf907c49ff2950cf7889ca163ccb2effd0182a4b999f54aa794f0912ea8c2db9f0184fdedaefb1583a4dbb36bd8cfaf8f718bb7d99b398e93afb757e699d9af1fe8f5afcb67fed2d7d33081aeadef4ed9b4d7e716dc90ae831c8ef8d88f72e4a3abeb02e9dad8a359bf85abff4cd8a3d2fb14daffa99733b385d38f018a88b0a6eb68c9d3b757bdf4a7937695fad18b3e98d6a7a70186aeb3cfaf4eb18fa5cb6d8995cfc3358bf1a5df3abed9cfeb02c1b5a6872199bbcfff77eee6a3db5bf0948ee923f2efe58542caf68efd0acdd1e5991080ba8fa566d5e4e3810185adeb8cf94db0c6e39506f3d58ddd5dc8ffe1b97ca1868bb144a3e1e1cd49d6ca8bd911d9a5e1f530b1ac8bed018786d6dfc96b8884cad7338ae0a0f351e2e6caeb19e5c2a1871f98aacb9375edd59eef05f38ccba75cc8b79f8340c9e58a9108ccc0e0ad27a4c78aa57df9f1de8161fb9fc98f29fdfb9fab0dffa98ab94f01b7e916a90302008930aac185e703d9cceae30caca9e2db10d5d89ed726a4c0cac32acdef86bf02a6a9a7b706cfd7e3b308e4af81b10d8dddbdad15e0bab5a51a89e8f1a12fd8d19d8d0387dd82890bdab9fa811083e8b5fd1bccd0a6c51ff5fee2c128c8dbdab92cf28a96b511c6cfeba115effea79d1ec2db9f9522ec89db912580e0f98f29aa8fb58b0182c9d68305abf891ff1afae0bdeb1fa48ef9e727f6ebf1df2ca09aaddb2eb4f1cbd901e3fdb0d50ab6daa8cd0ee088e4c910f4e082c7159e8ebec317b2e5dcc12701b1c015ff0302008909e100550101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block12 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩],333,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 1097 0x1ae9a8e99728cde08ed34496ced9cb51fb85ff8735e980c4b343cdb7e9ef5f96a6b4e70bf2c3e4a343a8ecb281518da3d7bd0bcdf8acb519b2afd1f15ea8c48d9d0b84e1bcd926cdd087d134b287ad8d339fd9cdd5418490f3915cccffbe8909a99cedc54e9fb1a8f15c83e8cead16c4bda3a524a8f4c8e15bdf9d96bf08bbbac5fb2484a990f331e8e0b6af15d6dafbdb23bb92a1973f8480ec8f4ce8b891cb2396c6e9a930fafe8ee54cc3ecd9dd5aa8a3ff9930d6b2d6f73ebae9fcb314e8f8d4912759a20fcc01c8000601cc01099496bbcd07839daaa102e1ab87c950b1f69d58da898cc156c98ffb9552a79dd8bd5096a4c7914f8de7febb4cfceeed8f48dafccab746ca83b98b3bf5a5e2af39e4acd18335c2baaeab33b1c19cff15c4a1aa9713b3a898eb0f91b5f6930d80bce4e702abdf8e8b1ae5fcdf5ed7a8c7875cc6afb5db5bbdf2ed8559acf9dbd9558b87b98152fa8ea7d548a5b0d0f94694b7bfcd41f2c59cf53fe1cc8bc93ed98fc2f33cc896b1c738a6a48eef3695aafdc3358ceeb4ed32fbf5a3c131f3b8daeb2755a70fbb0302008901ca000605bb01029fd68bd7e301f4f1ddb5f7019fa980f29f74c4d2d0b301dccae7f99701b1e6b9d7ab5c9ddd93d331b9aef1e756b4a0bbff2bcff29a9302948392a8bb01e99ee486cf13a8fcddb302a6c0cb8dc701d0f7eec9ef01a693c0a8830190e1a9978d65fcfaf5a110b49eb1c902a3cbece1dd4dd685b8c122f1d796d5028ba4f7a4fd01e0c0c983910285bbbacda901dad78cabbd01858eafe7e55aaa81c5f901c2b096eedd0197cbe8ccf142838c8999179edde7ad01b0f3e0e7e101868fb2c5f530c6d6829d05e2a7e0b16de8bd899543848ee7a902abb7aef5d10280d380d3e502a5cdf29dfd01fae9c3fc9101a5a0e7b8b97abcb996cd01e2c2cebfb101b7dea09dc56295c3d9ed37b195b88121fefea78b02b596ccd79f01dfcdf093c701b4e9c1f1db029cefd79abf01f28ba8f8d3019cc2ccb4fb71de9e938f0196d98fdda76bf4e1bbbb16ac84f7e302a9c3d3a7f753cdebfedb28e9bddcef02919cddeb9701e6b8afc9ab01d18698b8b501a6a1ea96c950d98dd2f125f4dfb185018dfaf4d9e96396c6b7fd0dcde9f4a502a0e5b8a4b9028bb3a193c301e0cef2f1d7018b8696adff60a1e88c934aefd0fb9d208ba2d9b10ad98bc8bb4f4abc0ef60302008969cdfe97d3409ed7fbff58cdc784d72f9ea0e98336ccd8dedf0d9db2c38b25cca1cbe367aab6f08f52d2e3e2a529a3bdc6d141d2accfa918a386b3d51fd1bea9b161afd3cddd0ed18796b550af9cbae124dcaef7c966bac49bf513dbf7e4cd55ba8d88f95ce8c4fed533b99ee3814be88debd922b8e7d0850de194c29b4fbfa9e6c767ee98ef9f3ebef2d3cb45edaac9a71cbe84add334ecf3b6ab0bbdcd9ad761f3b5cced38c48fb19950f2feb9f127c3d89e9d12ec8590b354ca9ab4df3ff2c7a6f52748c70eec03020089058d000b3401172c010c080104000200060101030100160101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block13 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 2368 0x43bba8ba894a8bc5facd04f8ffdcd50bc99d9d992cdab0dfed33aacea0b140cb89a1b9479ba6e1fd21a9f4f2df27fa92b3a3359acdb4ab3beaeaf4ef0ac8fd98c311999ad9871eb9d5da8f2589f39ad32fba8f838b368aacc3cf43aae7c4d749fb85859b18d997a8ef1fa9b4e9b32cc9efeabb339a8daaff0da8dbbbe113f8f8fca52199b3fdad27e9d1bdf148fae580c54fcb82c1890ab8bca3911188d9e3d53dcaa993b7449ac6d3fb51bb81d58305d89df6c73299eda6a938ea8ae6ed12f8d8f7cf276ef610f70302008928f8c5cd9b1ae9acdfcf0280d4fef6b701f2c5e688eb01abf9e9e4ef019dead0f7a30181cc9f9c8b73bd86aebf01aff2aea29701a1e395b4cb0185c4e3d9b377b5caebe730e9cec7eb22dab5da9f06bc83ff8701fab6ef83bb01f3afa2ccd501e5a089df8901c981d883f101baf2bf96a574a6c2f2a96697aa84dd49f8f8a9c53be9dfbbf9789f87afd16a8feec2854df1bce6ed3fe2a3f9a101fba0abc7a501ed9192d9d901d0f2e0fec101c2e3c890f5018488d4e7c975f9bbf9fd59db8a9ee54bcbf1b19904fff58d9d01f8fae091d101dcdcaeb6b901cecd95c8ed08f8b9cac501fcf3a4cef901e0d4f2f3e101d2c5da8695018bf9dde2997deac4f4cd61cc9399b553bcfaabe94cb5adf5833ea69587b72287e3ac9f13f8cabed301cfb6d28cd701c1a7b99f8b01a58987c3f30196f9eed6a701d3af96c9ff01c59ffddcb301a981cc819b019af2b393cf54a6b6efd346979e828729f8eca6ef1be9d3b9a314e28782bd06d2ee94f101ecbec0abd901deafa7be8d0197e3ab9a910189d492acc56db5e0d1ad5fa6c7e3e1589efbacfb4a8fe2bfaf2df1b0e4971fe297f6cb18dacbbfe50acbb2d29903c3e69bb34f68ac10c9030200897090848f99018481dec59501abe593b18d01bfd6ede7891cb0adf9f530a288aff15885bd9be96bf797d1e57bd085caad018fc1e080a901b7a594eca101cb96efa29d27f0afb5893be289eb8563c5bed6fd77b7998cf90284dfc8a5b711f29ee0b339d5d3ccab4dc7ae82a701b0fff2909301c4f1ccc68f01ecd581b2870280c6dbe88309c0c5e5cb1db2a09bc74595d587bf5987afbdbb01bcbff3cba701d0b1ce81a301f89582ed9b05a7d9a89720c0c8dbf334b2a391ef5c95d7fde77087b2b3e301d3bff6c1cf01e7b1d0f7cb08b681e8c31ca7dc9ebf2c80ca97873ff2a4cd8367d5d9b8fb7bc7b3eef701defff7fce301f2f1d2b2df13f683a3d727e7ddd9d301b5908cf29101c981e7a88d01f0e59c94850284d6f6ca8161b0b6dced75a29192e9019d85c5fee101b0f7a0b4dd01c0d08eada501d4c1e8e3a101fca59dcf9909b7f48a956cf0b898810180e292cdfd01a8c5c7b9f501bcb7a1eff14380cd8daf56f2a7c3ab7ed5dcafa30192c7b6e59f01f5fffaf38b0392d1ae872af68699ff3ee7e0cffb01cc908fe8b901e081ea9eb501869b8fad14f7f5c5a901a2a0a4dde701b691ff93e33cdbaab1a14f63c410b6030200894fb9c0f1ff49e4ddf0db3ebb97ee9338e6b4ecef1cbec5e6bb16e9e2e5970bc09ce2cf05ebb9e1ab308c88f7d92ab7a5f6b51f8ddff3ed19b8fcf2c957a78f9a9551d2ac98f146a8e696a940d48395854bc79ab18d45f2b7afe93ac8f1ada134f48eabfd18cc9fa5c912f7bca4a507cdf6a1dd01f993a0b92c99e2b6e726c4ffb5c31b9bb9b2fb15c6d6b1d753b4e8d9a34de085d7ff42b6bfd5b73ce1dcd4930cecaabcc10797c7bb9d568482e6d550af9fe5b120b9edcddf1ae58accbb4585d9e2e927608e10980a85000601cd0147a1ddb5c54586ec97f940d189dce13eb698bf9533afe2ab993194f18dcd2cdf8ed2b52ac49db4e929b6e4e683279bf3c8b722e6918d9f20cb9fefd315c4e9dbd713a9f8be8b0ef49682f30cd9a4e5a749bdf4f7ff47a383dab342eda19f9b40d2b081cf35cbf9edd333b188d0872efba694ef2ce0b4f7a32bd2fca8bd29b88b8af12582a8cfd922e7b7b28d17e1819e9115c69080c51190adc5ad0ef5bca7e10de883d8fb0bcd92bbaf0797b0809704fcbee2cb03ef8693e501d494f69946dca7b3275bec10860302008901cb00050101030284c2a390eb01ce97a3e0df61c1a580c72b96a5d0bb42f1ad99ff0cc6ade9f301c7a2b3c3db0190f7b493cf028eb3caa0a701d888caf09b6bb2cc90833587ccdff74ce2d4a9bb16b7d4f9af01d193dad397019ae8dba38b7fd39bcb8549a89c9af9028484a1f4e101cdd9a2c4d501e5b4aa8e9901af89aade8d42b3abfdf50c88accde90189c4c2dac15399c3aab5028df5c9849d01d7cac9d49101efa5d19dd501b8fad1edc94ca4d38db115f9d3dda5019da790f9b966fc91c9ad02a1d897a39501ebad97f3890283889fbccd01ccdda08cc16087a1aca929dca1fc9d01a798b888f570edb8d8e90497b9f8d101f59ebf82c5028cf9c6cc8901d6cec79bfd69f8c8bbe533cdc98bd918b889b3d30289bf8ebdc7019ce98fddaf66be90ada37e9997f6e747ee98c6db0282ca9ea0c301cc9f9ef0b722a9b0c38f0293b0b5cd8301a6dab6eceb70afb7bcdf01888abf86a351dfbfd697028cbbc5afff01d690c5fff301bafb86a7ed0184d086f7e117fa8897c90289818da1bd02a0dc94eb8101eab195baf57ddb96dadd47b097aad12c9ad7d2cb029da1dcdcbf01b0cbddfca77aa0decc9b5f8b9ef49528e09fc4890dcadfec834f50970fbe030200891ab4e59bdb3ce5e1aaa71e87d887bf40b8d4968b25adbddf8747deb9edd32980b0caeb4bb1acd9b72ae9ea80dd4d9ae68fa92ebcdcecc150edd8fb8d35e2c2c4895893bed2d539b5b5afed5be6b1beb94bd3f3cae10ac4ee99ad4fa6e6b6c50e97e1859156cccc8e8d15bdc6dcd95a9fbef9f11990b9c8bd5c88f8afe31af9f2feaf5fdbeb9bc71ecce5ea9303c1cfb38f25f2cbc1db0794c29ef329c5beadbf08fdfbd4e52baef7e3b10cd0eec0c92f81eacf950ebaa7f6bb30eba4858710a3e1acad274e8f0fb4030200893ecf8ffca10b8981fcc50983e7c08d3ac4db83b102f4988ae534b58bce8932aff191d163f0e4d4f54a8dddd58716c7cfd5ab14c2b598f34683a8dc970eb2e5e3cb3ff3d9a6ef3deebeeab70aa8b0eadb618af986d32dc4eb86f72bbfd0cabf5d80c48de325b081959756f0f4d8bb54ebda9c8321a5cc9ca707c2c59cb93983b8dfdd36fe9ea3a503b890a3c930eeceedfd62afc2b1a160aaa7f4e92ce499f58d138192f59f44c286b8c342bcebfc8b0ef6ddfcaf5a9ad8bfc126d4cabfe50cf1c3bff7274baf0fa50302008903030306da002e0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block14 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨283,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 3663 0x303030313cc98bfb10896be8c953abab5cddd2f84db9ac13f87c3c2b533d1e98f991ce6b4a8e111b0d9f5c5309dc2eff724e7e8bcdb0dfcb3d6a302c6d9a38712c9c1cafb0793e797df39b7ded9a72e8284a68b20b0eba98314fb90f5e7479f88b7af3be9ae849302dcea848740b6bbf8eb29cb8792b31e95acdf973d8295d9c931ccbba6ad1ae186bff50fabac8cd91fae94b4cd13f8ba81b1469cb1c2f93ae6d78fdd10c493e28f058eb9aef337b2b0f0bb2bfcd6bd9f01da938fd13fb3e584b51591a1d6e72701849f11fd01cd000508b301a68480efcb5688c6e6bf0192f3d5fea742f89bf59b6cd3809bdf1cd7c692d359c2d5aabb09c79ba1af01d6d3829e870186d7c894fb01c3c2d7ace373c79da3d7019da281ca9b4da6c7c18f018a91d6d8f73a969ccfeb0180c9c1a0a530ce8797996db996af811dbddca5f54798c0ccb901d3ff89edad348895db9501c0eedefc8901b198c2cee1619d88c5d5019e8897ddbd4e8cddd4b177e7c1faf527ec87f1e964d79789d114dbdd80c535d4c281d901c2bb8ba2cd22c49790b501afaae0b1a901d985c4d7ed01898a8acee101c5f599e6c975f9dfddbd66a3c3b09516a889a789539398bef10397deb5e52cf2c2dca901b9d98bfd9d19e297eb8501a6c8e18bf9109a82b2b3019d80cbd3a701d9ebdaeb8f0189f0a0e28301b3cb8588c763cfcaffbb01a0bada97a350bfa08e9740e983e0ef01cdcfcd81e32dd8d8efcb01babfa290bf07b8838d8301949eccadf701d189dbc5df01818ea1bcd301c7c1c68d8d77c68c848101b4b19b9be964b5e192dd018e90c5b9a13e958bb0957b809ac7fd2b84e0bef171b8858fab21bccb869f5ea7da9e870eaca094fb54dfc4e5b504e48adca94b97aface34f0181df11f603b000050a8101a2fbed9341b08fbbbf28c3e1a4971c8dca98c328c281b89f1c8beaaccb039fbc95a341accfe3cf15efeef0e509b9d7e5913b90d4a7e92edabd9c953b8ef4bbf12ed8ddb09d15ecaf98f509b6988da13b89d4f8892ed3bdecb515e78fd58d09b0f8c9b915e5afe99509af98ddc13b8695a0992ecffe94c503939da1db41a0b0f08728b482d8df1bfdebcd8b28b2a2ece71bfc8be193038fddc9eb419cf1989715e090a5ad09a9f999d93b80f5dcb12ecaded0dd038dfdddf3419b91ac9f15deb0b9b5277ad811e7030200896bc6a68bb958f9afedb533dfc3b1ad2192cd93a901adc7f2e995019afafccb9175e1908f89639499f185489597b8cd35c8a19ac910aeb4dec101e797b3acbd018a96e496a977c9edf8a552b081bc9d3fe38b9e9901ab97cac5970198cad4a79373b0e7eb8b60e3f1cd8703e3a2b6f301dacca184ef01b5b2b4c8e701a2e5beaae30187e6bbf2ab7599c5d4a74fffd9989f3db2e2fa9b01c9e888d08701b79b92b283019281a5f5fb7fb4afd7f741849eccd32eb7a8aecf099dbbf2c701e086bac0c3018385ebaaaf70b8f58cab4b9f88d0a338d292b29f1dd38ff9e70b8699dbe301cfa2a28bdb01bcd5abedd75fd4dcd7c34d87e6b9bf27edf9fdb715a183dfb30180d5c386b16e88cce8ad48eee0aca536a1ea8ea101c2d78fe48d01b08a99c689018af0ad8a8178a3b6ebfd5da4b4b3c54ad7be95c125bdd1d9b912f0dbbbb5019fa68191a1018cd98af39d67bf9eb79554f2a8999101c0a6e7c08f01add9f1a28b0188c084e68375f38ec7ff18f2bfb1eb06a5c993e701cac1d1c3df01b7f4dba5db39f3a5e0d927a6afc2d5028cc386cd01d8f5c1d4c95af48c8fc748a795f1c301b3dbd598c14f73b411b704f900050dac01e587c0b4c37dd2f5c1d7019cbbcfddff358784eb930ba3eeb0f70191c193c08b01b0a9eddcb348f5a2e9c73380aaaddf01b99dcfbcf301d886a9d99b70d1dee6af46eec8ac9301cd8bedbba701ebf4c7d7cf0184bffce4e301c7cecfacad609a84b9c17f82ded5e917ce93e2fd01dbbcedaae17488a2b7f50192f0fcd49d2bbcb1e1b115c7b9a5c9019be4deb4dd01bacdb8d1855398edde9929b5d7a3fd01afd2fcb39101cebbd6cfb967878bdccd018cdced9c8125a8a2a9954490fcc5bd01caaea1d4d101a0cb8b9ab53996c0a7c957ff9ac3f101de9cbfd38501c8a7c7979d60f2fca4b17fdbd6c0d918a78bcded01dc95e595d174e19aa2e50193c9f4bf8d2c95a9cca16fa3fc93eb07efb1a0ff26d88bbda701acf5b0ccbb0183929a929f1bddcf9fb33ac6a9bbdb01c0e3cecaef01aaeed68f8743ba8b9c9b62a2e5b8c301e8c08ac7d701bedcf48dbb57a8a99acf769183b6f70edcb8c48b51eb8b8bd501d888b09ae9099f9ab591018fbcbfc4a565d9a98a8901ebf6ce999d1d8db8b3c501a3aaddc2d901e6b9b08aa37f84e597b7019dedbfb3df36b8f4c0f379c7c788bd1292fc95d155a1cedd9b4f6e8a11a3030200893abfebc3c51c8feeb5f930f796eee112c799e1951de5edc59950fd938bcd149d98f0b547b4beb6e90fb8eec68342d0948cb705f099f19f3987bfb7d344a6939bd725f6968e8b3addbec6f31cadc1b9a70af2979eff3e89bce5b301a9c2ca9b34c0e890cf3fdfbbf4d321afbee7873696e79fef17e6ea92a331b2bcf5bd1382bfe7f127e9e8a0d909b9eb938d14d8bef79147efe4bdc50b8feaa2ad3ea78fe8e106abbff7fb39c2e5beaf4eaa8df7972ffa90e9cb49c5e3cce52b95e6bf9944e1b9a2b3276aa6118304fe000601cd0122ab8e80e746ff97b2e33dac8990db0f84f1bcd720b2deaac34586e7dcbf3bb3d9bab70d8cc1e6b31fb6c6bfb1448acff1ad3ab7c1cfa50c90a9fba11dbe96e98d4292a09b8938bf91f9810a97faa4fd19cdb7bcc53ea1c0eec134ceb2ccb906a79af8b517d587e6a13ca991989d32d682f69504aeeba29116d8effb8f3bacf9ad8b31d9eb8b8303b2d3b6ff14e0c0a4eb39b4c9d6e72fe1bbb4df01baa3e0db13e4a8b9d938b8b1ebd52ee5a3c9cd3e8bf5c912e890cec737bc9a80c349e69ed9c12765ca10f00302008901cb000501010301de81ab85a90187ae9e93e501e59dd2ccdd018ecac5db9901f3d6a1dbc5019d8394ea8101faf2c9a2f901a49fbcb1b513eac0ebfd01c8ad8296b91b86e8b3b101cfc9a9dded29bfb7c29901de81f8ecd530dbdf89cd01e59ea0b48934a9f2eda701e8ecb497e33bc69ab4db01f088dbdf9749fee9c3c301fec1aaedff519b918af70285ddd2b5b375a8d6effb1ed5c9feb77cc4feb7af25f1f1c5eb018afdcdc69734aac0d4d3019299f58dcb3bc6e89c8701f7a69ef5a301a0d39283df01fec2c6bcd701a7efb9cb9301e5c7afbf01b6a888d9fb0981eef6f301bdc4b0a1af2d8fb4dbf701e1d1f686b334abdca3ab01e8ee9dcde742e4abb29301f7a6ecdccf4a80d2f9c701fec394a4834dcee6dda1028291a887dd54eb8ea4d50289adcfcf9163a3ddb3bd0cd0d0c1f96ac084faf113ecf889ad018ecdcadff537fabdeeb10195e9f2a7a93f96e5b5e501a4a2c1b6914dcfb4c4cd01abbee8fdc554ebdc8c8101af8cfce19f58b9efefdb01b6a9a4a8d35fd697b78f01c4e1f3b7bb6e8ee6c5f701cbfe9afeef75ab8e8dab01cfccaee2c978f9a1f18501d6e8d6a9fd018095c9b8b901dab6ea8dd70183e3dd9c9301de84fdf1b14f58d710a503020089269fe6a2f909d4febffd2abec7fa850df3e0978932fc8ba89d16b1a3c5a1379aecffa91ad0859cad0caad1aaef49df82c7f310c9b381fb4dfde49eff1986f6b09356bba7cd971da5d8879f5af0a4a332bfc0badb15f4d8d7df36dea291e71a93baaeeb3f9be5bfff22d0fddd8343bac7978b26efdfb48f18caabc2d155fedcdfd51ce98d99dd1ea5b6e125a6d0c7f508dbe8e4f929c5b29f810cfacabc8558d4afcac73c89c7e7cb02f3f8a1d340a8a9bed73282f5cd9915b88dea9d0792d9f8df2756b3109a05870005058901c3d8a49b24c89eb4e732d1aad5ff39d5f0e6cb01b9b887c708bdfe989316c78ab9ab1dcbd0c9f7218df3d29d2892b9e2e9369bc684813da08c94cd0583d3b5c90c8899c6951a91a5e7ad2195ebf7f928a2aaaea12fa6f0beed3daffce08544b4c2f0d10c988a91cd139cd0a29921a5dcc3b128aaa2d3fd2becc5dca332f18becef40fa988e8747fede9ed30fe2a5bfcf16e6ebd09b24eff7f1b32bf4be81ff2fb6e18aa536bba79af144c4b3bc894bc8f9ccd54f8b9cd4fb568fe2e5c759d285eded2753ad108a0302008901f5ec8affbf01fa8bb5f5e30282ca8be2ab0286e9b6d8cf049ccdca8308bbf8c0a710faceacef1599f9a39350d0d29b8b54effd91af5daed2fdf761cdfdf49b76ead4c3cf7b89ffb9f30183c8d5a6bb0187e8809cdf0295ecb5c6f102a2a0df950ae0f6cbdd0f80a1c281249cf891b528bca387d930faf8f4a1359aa3eac570d0fce2bd74f0a7d8e17daefdc5a90181cea8bbcd0196eaff8b81019b8aaa81a501a3c8ffeded01a7e8aae4913e83caf7d542a2f5edf94ae1cbdac14f80f6d0e5649dcda09968bcf896bd70fbce8385759af8f9a901b0d1d1f1a101b4f0fce7c501bdafd2d48d01c1cefdcab101d6ebd499e501db8aff908901e3c9d4fcd101e7e8fff2f55e83f5bf8762a3a0b5ab6ae1f6a1f36f81a1989701849df7e7cb0188bda2ddef0190fbf8cab701959ba3c0db01d0d1fcb8d301d4f1a7aef701ddaffd9bbf01e1cfa891e301f6ebfee19701fb8ba9d7bb0283c9ffc4830287e9aabaa77e84a086b90182a3cafcdd018ae2a0e9a5018f81cbdfc901a49ea2aefd01a8bdcda5a101b0fca391e901b59bce888d2bb6c3d49f2fd5eecac33894c4b78b3cb3efadaf01cab8a4d7c101ced7cfcde544f2c599f74f50ee0ff5030200891db4f0c4973fc0dacfd325bd9ad0cb47c984dc8735cdeee9b357d9d8f4ef3dd698f5e701c6eeeba312cce3f18134d8cdfcbd1ad58dfdb53ce0f888f12ae5e2969d4cf1cca1d932ee8ca2d154f9f6ae8d5b97dee0d51f88b4d6910584f4d7892790dee2c51595c8eff137a1b2fbad1d9df2fca53fa9dd87e150afd28dbf14a0a882fb58b7fc99f31ca8d28faf0aadbc9cdb2cb9a6a89712b5e6a98f34c1d0b4cb45c7c5baa909b89bafe54dcfefc6dd11c0c5bc9922c6bac1f744d2a4cdb355d899d391274ebe0feb0302008903030306d700440101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block15 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 4702 0x1ef2d089f117d6ea95d5099f9ead9d0283b8b9811ed1938ef517b5ad9ad908fde1b2a101e1fbbe851ec0b4d1b717a4cedd9b08ed82f4e301d19d80c71e9ef7d6bb178391e29f08cbc5f9e701afe085cb1ddbfde0c316c097eca70888cc83ef6ce68fd31dbac0e5c7169edaf1ab07e78f88f34ba994d71da9e2a889168dfcb3ed07d6b0cbb53acad7991d88a5ad8d15ecbfb8f107b4f3d0b9198ddc9d1cf7c6efcf15dbe0fbb307a49592fb08af9edf1ce6e8b29115cb82bdf532a9bbd1a72701a5b11301c300050893013df7c5c0a701ade4a6cfab06c9a8a1b376b689b0b75ba78e89cb07d9cef2cf23f8f0ead70193e5d1f9db0196869f9c9342b8e085975ed881fd9f0b8ac2e6a301b3b5e7e5b75fe8a8cebb7c87cac6c328ba8bafc760b0bbf7890ce2fce08d29829ed8950198eeffe7997de084c0ad2a92c5a9b146b1e7a1b901b69ec8b0bd01b8bf95d2f564f1d6bbf9018190f8b4812dc3b99d8512b4bdf6990182a19f859d019ec0c0fda54af381e6a901a5a2a8e4cd51d4e9cdd16df48bc5d91aa6ccaedd01c2d1f1adf16f84b296f5018ba3d48efd37d694f88139f6e29ab901a9e3c3a9bd02c8c4fbc572b5a68ac957a6aae3dd03d8ebcce11ff88dc4e9018fe4eed3ed04a0fef5af748de084b30190ad81fcbb3cdfc2e5bf21d0c7bed30191bda8cdd701addccac5df5a8f8baee35cafd8d19b08e299ba9f2581bbb2a70194ee9cc1ab79dfa19abf2691e283c342b183fbcb01b29de58acf26d9f5ac910196c6d6bb9501b2e5f8b39d5f98b99ca14489bdf5b501b3f69f84b90cdba0d6c17cc881e5c501b4beb2ad8760f0f3968b7d90958e9329c2d5f79761b986bed90debc7a7dd45e1f7ef9f4f019ece13860302008903ad000510b801a0cac5bf4491fa909b10ab8ae1d31a9cbaacaf0489d9ddfb0dfb89a8d721dde8be8f2bcf9888eb30c7efee993ab99fb8f506d2b08aad10c3dfd58941facdcad504a2aed1b118858de6e921f6bdb1c51d96babfcd2787ea8aa93aeac99fe144dbf8eabd2ec9989c8938bac7e6e504d3d8b89d0ec58882f913bddfe8a71daf8fb3833191eec8bb3b839e939724f0bdc4e32ee1ed8fbf42c4cca4f704ecadabd309e585918113d6b4dbdd27b993f19531aac3bbf136a39ba19f4094caebfb458da2d1a92701878e1296030200896ae7da8518f2d8bdd14982ba84e9618aaae8b501a4dbb9b119accc9cfd49bcade49561c49ec7e10298c2f8891aa0b3dbd54ab095a2ed62b88686b902d2b6d7b51adaa7bb814aea89829962f1f9e5e502efb0c78b1af7a1aad74b8782f1ef638ef3d5bb03a9a4a6b71bb1958a834bc0f6d19b63c8e7b4e7049d8be58f1ca4fcc8db4cb4de8ff364bccef3bf04d6ffc4bb1cdef0a8874ceed1ef9f64f6c2d2eb06f8c2a1971f80b384e34f9094cbfb679885afc707b2b680c31fbaa6e48f4fca88aba767d1f98ef308a69dbf9b20ae8ea2e750bdefe9ff68c5e0cdcb08e0919ec720e882829350f7e3c9ab68ffd4acf708fd8b8e9d2184fbf1e95194ddb981699cce9ccd09b6feedc921beefd19551ced198ad69d6c1fbf90aaae6aca122b2d78fed52c2b8d7856acaa9bad10ae4da8bcd22eccaef9952fcacb6b16b849d99fd0b81d3fba32389c4deef5399a6a6876ba19789d30bbbc7dacf23c3b8be9b53d39a85b36bdb8ae8ff0bd8c1caa523e0b2adf153f093f5896bf884d8d50bf5bbb9fb23fdac9dc7019c87e69fed4f0184c6128f030200890981b6a2bd0a9086d5d10cada7bbf90dbbf7ef8d138589eef11493daa28516b0fb88ad17bfcbbbc13cc3e6e1cb3dd2b794df3fefd7fb8740fea8ae9b46c7baadff47d68ae19379c5aebb028895e1cf11d4fbade712e3cbe0fb1580ecc7a3168fbcfab71bd8cefa9b1ce79fadaf1f84c093d7209390c6eb4597abecf546a5fca08948c39d86b15887a0c506a199a0a907afe9d3bd09cd8ab9e50adbdaecf92fdff6938330eec6c697338be7acbf349ab7dfd310a4ececdd11b3bd9ff136b7d8c5fb277dac1206a6000615e501bada99f4b761b9cfaafb0193b792b6833a96c7ecc744f183b99b01d08f918ddf1dcdfbfae701a8ec89cfab3dddaee0e301c8fbbcb5a716baa7a2af01a1d8b4f6f301acb2f0c3c75392a5fa8b01858fe985932bef9ebbd701e3ddd1b4f9018abd86ebbd01bcbac9f6c56399ffad896df4baf9dd14d3f0b0a146d1b3bba901d1efc18fed66e0e6a1a50dc09bd7e93fbddee2f101cadbecb7b501d5b6a884897c95ddbacd01ae93a0c5d554f2d5fc9951a5e897fd01dcc3f5ecc12a82e0d9c901b5a0eeae8d01bffba9fae166dadfb1a50198d8a2bcad3fb7d7f2f101b8e7d5a2a95fc78ad8ed0191c4cde3f538a4839ab942febee78d01ce9cccbbd11bdbb7a8d901a6f9c4fd9d7aa99fd8bf2188d58f835386989a8b01dea4a5eecf04c0899da3018fde96f1e701c1dbd9fcef68bb8fb3b301e1eb8ce2eb0188cac299af01bac885a4b761a7badafb6c81f6a7cf12e1abde9344deeee99b01cffcfcbddf01a3acd799814a8c8ccfc57c89cfdacd22e98591912dc3c0dde501b8e1ceb2a906a0b99fb10191bec6f3f564eea1cf970bcdd785db3dcb9a90e301c8e9a7e5a7019c9982c0c942f8b7f78d16a892d2af4f75f311cf03b200050da901a3a4c2d08d4ec79ec9b9018ddbf5d99138fed1d2bd62cadbeb990dedb7e4c54d828ef49d01e0f48a8ac901c9e6adbeb1758989b7dd01b49de0c7b55fc0bcc0e101898cc6d9bd34afa2d2e973c3f9e2c11ee6d5dbed68dfd3a7831482afa0af539786b08701e78981c6b32885ecc28f01bbf7e7d8bb12bd9fcb9301a6af9ae1bf018fa1be95a73ac49a8ed379d8f19eab24fbcd97d74ec7d7b0b301e2b9d2c6df38ff8ab9b701ccf185cfe301dca593f1ef0187c7efeb9b01c6dcc6faf371ffa2f49f019bcbad8cfb46ee8986a7018682e095ff31a5bc8fab1a97dfc39301ae89dad9bf04cf92cc970198c18de2c301c28d97fb9f6daff3f4cb01acc4cb84a357e7a6fdcf01a1e0a4c8e54d8380c291018c97d7d1e937bab3cb956186bde3f10ca999dd9d4bbdf0ecf501dfafec83a101c8a28fb78973c4ebb0b501b2d9c2c08d5dfc9eb9b90187c8a8d29532eb84cbc171ffdbdb991da2b7d4c5679bb59fdb12be91998751d2e8a8df01e5c4e3bf8b26c1cebae701bab3c9d19310f981c3eb01a4eafcda970694db88ad019a86d69ed901d99badaeb10184be89a7dd01ceb786f2f379d9e2ec9f01c3d2e0b7b54f70bc1103b1000506dc014bc0b68eeb17aabc87f74ed480fe8f1abe86f79b0590ba9ad720e59cd5e308a48589fb23f8e7c58731e398e2cd4db7fb9dd934f6e3d1f160e9cafd3b9df9b0b90787ffa9c53eb1c49fdd0a9bca98e94e93bacc9119fdc0c59d01bca8f9b51d918bb4c107e3bed7fd23b8a193890af789c7a126cbec82ad34b69d9ff320a398ff37c9e88f9703b3ee88a33df0fdeddf09db83e6eb4184c8dd830ceeced68f1ad8fff3d536ade2aee11deccae2f939c1ad9e8547abdebbcb1395e4b4d7218095d29d276ccd119a01c6000601ce0110e4e6eea91ea9c286ed39b2f8b7f546f7d3d0b939b4a7b48d46f982ccd110e7c4e6d91eac9fff9d258ecdcbbf32d3a8e4834ddcdf958b0a86c696cf4dde8e91a30a87f592e72591abc3ef32d686dcb34de29b85eb0a8c8287af2595b8b8b732da93d0fb2596e7b4cf32dbc2cd934de4f8fe9b0a8edfffdf10f18dcc811eb5e8e4c539bf9f95cd4783faae9139c0ce91e54785a9aaa910f3ebc4b11eb8c6dcf5259af4a99732dfcfc1db4de985f2e30a92ecf4a710f59ac0c91eb9f5d98d259ca3a5af2767e411870302008901cc00050101033af4858ec701c2eca5a2cb01cd99d5b4d34fcee5b2d701eca1e5eaeb6ed6f5e8ef7984a5faf70280fcc68efb43f786f7b301cbefa78bb701d69cd79dbf58d1e79bc301f5a4e7d3d777d9f7d1db018287a7e3e304bcb7e1e701cb9a8ff6e94dcf9ff4ed57fcd086f501dff4f09af97784e0bd8d01fefd80d19103e7a0cd99018bdfc0e19d01d49d91dfd556d2a1ddd960ffd1efe101e8f7f283e5018087e2a5f902bcf2a3fd0ceaa2b6850194e2c2ca8901e6a395b1ad68d8a5afb17385d5c1b901fafdf5d5bd01928de5f7d114c2f5f5d51ef0a687dd01a6e8c69be101efa6979a9971dba7989d7c88d7aaa5028480f7bea9019b90e7e0bd1dc5f7dec127f3a7f0c901afebc884cd71869083cf01f8feb097d30283abe0a9db0185e0f0a7df1cf0e0c9f301a4e980ddf701af96b0efff31cbc0ee837a8991ecbb028281b280bf06ebd1fcc7018ee3f290cb25f3e2b2df01adec82c6e301b899b2d8eb3acec2d6ef0281ac9aebf10183e1aae9f5018e8edafbfd10c3eafa8101ad96ebb2952fcbfbb09939f9abc2a101c1f1cbd6a501838c93d5a705c1a3d3ab0feed3e5b30197e6f3f9b75981bbf8b901e0f9dc8cbd01a294a48bbf4f5acd10bb03020089208c86a0f71898e29fb308b29a9cab3ef69ae7318aacd393299788d1cf19b0c0cec711bd9ccd8339c9bfeca131d69beadd21efd3e7d519fcafe6914ac7e69ebd42d4c29cf932edfa99f12afad698ad14b8c8c2f50cc5a4c1b154eac6fea94cf7a2fce525b6eef5911dc3caf3cd0ddd82f0c505e9deef812df6828e9f2682de8cdb169c9689d30ea8f2888f3ef4a8c0bb378184bef7279abcbbef1fa798baab47b3bbd9c93fc097d8852fd9cfd4fd27e6abd3b94ff2cef2d747ffaaf19317ffe3d0b12758a310b00302008921a3e992b531c197b5a951fbf3fb9108dda089853485a2c910d1b3c5bd318c908ba541a9beae991cda94b5932cf7c2d8874db29f9def0493cbabe355a6b2daa70c87dee89b2cc2bbae833cdfe9d0f713c6eafacf23e4999dc3449ef5e3ab54bca4869f4c93899fe302f4b5add723af91f3bf33ccc096b30efd969dad1f9ac4c0a13fd5a186894ff2cfa8fd47c9b4c2c157e6e2e5b51ee5bd969d2f82ebb9910ab3c1c08b1ad0efe2ff3b8bcca8e74ba8facbdb26d9d0d2d536f6fef5c912a7d4fcc327559410a006d1000505850186befcb8d1478488e7ed01da8386d9a5019ac89388c16f96b687cd2fdbc2b6e901c2dac0a8a101839fccd7bd40c5a9a5c5018ab5d4e1019489b3c69954cebff5b5299ce2f4c101fbd6d4b6dd7ce0ed95953da5f9c4b11dc8bfdbff01f082b19e9b718cc9fcd331d1d6abef069ff9aafb01d8d9eaed9759e483cbcf1aa98ffaeb01e9c3d1dbf301aa88de8b8f2b92f6e9c701fdcce8abe301d29b8baaef0192e097da8b13eab0b8c301e6a4a1fadf5dd0abb5db1e95b7e4f701b194b5d6af71d9c285cb46a7e584d706ecf1b3f30199ebefa5ab5ab0fbd4c717d6d8a2cf01ea90c9e4eb6b9ae2c3a32bdfeef2bf2e91f1cb01d2e883b3e753f29c929f14b7a8c1bb0286ced3ec8901c793e09ba5489df8f9dd08e385a8f901efa68dbb8501afeb99eaa130f5b2c8d90283afa48af501c0d580d8fd01819a8d889902a4a5e6d101d4de97a8ed01a9acbaa7f969f1c6d79501fcf0c4c8cd01bdb5d0f7e9019dd8978fb75e9da3bed301f19ca1b08b01b1e1addfa70186afd0deb346f4dd8dcf01d9f3daff87019ab8e7aea37adbadc5f13ba0b9f58d01ce9fb7e6c5018ee4c495e16f878aadaf2fcc96dccb0feedcf4994f52ce108b0302008953a7f6daf91ac4d7d5fd059acb8b8528d3ddc58921b8d6e99d44f1e9a3a12fc7dcd8a95380ef92ad36cf9fcfef5a88b289f344dea5befb0bfb86b9ff04dfffde93289992989712ef85cd9f36a89887a359baa2f8db20d783f3df0bacf7a8e72ee689e2eb27cb8386ff4b8495c18335da88f68b59939bb08f3ce1cbedd103feace8d54af0d1dcdd128db2d7e10af2abfbf52eabbeb5f91981b1eb813cbac4a5852088f4e2c743c2879ccb2e97fad1d351d18d8bd7359fbdc99958d8d0839d3ca780c0df27509810800302008901b4b7cfada501d7e79fa2f104b0cbfd8927e09bf2d501d8ceabbed101fbfdfbb49d28c7a88eb54bf6f8848106e5f0d0a92a95c0c5f570f4e0b18d0194a4b0a6d92afccce1d54eac9cd7a101958bbcc2b901b8bb8cb88501ca92f4b2eb01edc2c4a8b71a8bf182cf3dbbc0f89b01eea9d0c4970291d9a0b9e33ea2cd93fb61d29d89c71cc195d5ef3ff0e5cbbb0186d085b6d301a9ffd5ac9f40d7f1e79b6487c1dce701aae6e1c7ff01ce96b1bdcb01f5c9bebdf70298f98eb3c345c2bb8ddb68f28b83a70299e09acfa322f9f7b3ef69d9979f87018d88e794d347f7dfe0fb6ba7afd6c701b286cfc1df01d5b69fb7ab6c8ebbf2a7018fbe8be7f301d69dabd38b01f9ccfbc8d7028ba4e3c3bd14bec0a8895b9de093a17ecdb088ed15a5ccc3e938d59cb9b57fb4bca4cd01a2e48c9a995dd384e6c1018182d4dc8d01c7e1f4c7a501eb91c4bcf10181e9e0f7ed01a599b0edb901ebf8d0d8d1028fa8a0ce9d06ea95b8832a99e5adcf70f98598e70194a8d58eb32b80f1c9af4eb0c1befb01958fe1aa9301b8bfb19fdf01ca97999ac501edc6e990911a9095eaa93dbfe5dff54f97cddadb72c79dd0a701849f85cb8d4f4cdf0fec0302008903030308c2004e0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_105Block16 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 4766 0x19a869f86931f81f09ee7019fabb7a08f24a788b8e301a9f5e7d4872ef1b8ecdb01af9affee833496d186d70ebbe6c7ef4ed0ca88c313e0fee1eb53f5e2a2bf1eabaf95e35ec092d6b723d0c7afdf63e5aaf0b30183efdcd0dd08ebade9b1018994f4ead90e90c683ad0193dfa59ed118daf6b7a5019984bdb8cd1e808ed1a101b3beb6bab938ba87d38d01b8e3ced4b53ddf9fed890894ece0ad48a9d0a1810dba84faa94dcee8bafd57c2d7e5f10197d7bba6c55ce7efffed019cfcd3c0c167b2a0b3e501a7c783f4b96cd7b8cde101acec9c8eb5018791b1cfcd0c8d82e8a1018cb6c9e9c911b29b829d019780fa9dc11bfccbb695019ca692b7bd21a1e3d09141ac95b0bb0181c0f8f18f46d1adcab70186e6918b8b519bddfeaf0191b0c1bf8356c0f698ab0196d5d9d8ff70faef9a9701b18fd2daeb76a087b49301b6b4eaf4e70180eab7e88b05e68980df01868fd082870b8ba19adb2b95d2fb856baab6bbd930baeb958170cfced5d53b859bc8f97b99ff89cd40aab3e2f50180bf97a3c901a0c9c983f325c59a9cc701a5eee19def2aeab2b6c34af4e496ed018b89c7d7c101ab93f9b7eb4f01acda13bc0302008929dfabe2eb0df6f699f715cc87908f3989cdcf9b2ccbb9f2d710e384a9e318b8959ffb3bf5dbdf870eaec2f6cd31ec89b5d939c19aabf11dd8e4e2fd119ad186b934d897c5c53cada8bbdd20c4f2f2e916f2eda6913ab0b3e59d02dfc8d3b5269d8f92c119defbb5fd3d9cc1f58905cbd6e3a129899da2ad3ae880c1f31effcaf8ff26d4dbef970aeca6a6a33dd48ed1df21ebd988eb29c0e9ff830dd8b4b68f1fb797d5d503cee28ce10ba3f382f92ee1b9c285019aa0d9cb24d7e798d736b6cab89d2701a98613aa0302008968a9f4d59d26849d9b8960d793b6e11eb1bbfccd51b1d0f9e90f8bf9bfd549deefdbad07b998a19923c189c38101a0b9d798ed1beea8a4c50198e6f5fab10cc8e5e7cd0189c1b3bdb904f684c9910181eed29efd60dbe6c1f31eb68f87df598985a3b716e3ade9a349e3c2e6bf07bdebacab4290e1c88301bf89af9def1bf2fbafd70198ebc985c314a09a919b019198e7e78704fad7d4a30181f3a5aa8f01bcc69bc5e77aa0c48bd351bfca9b9f0f99f2e18b49ece8fce307c791c2cf3ac7a6bfeb01b7bff495d732f4c5a1af01afed92f79b0cd6df89830189cfacdeef0583fdeac70181fccbc0b301b4fce0bdcf72d78983bb01ada9ff9f936b84a7e4ff49f1bc87f507cbe4cde1429edae9b901bf97a8bfa532f998acc101aff1e682ad2ba6b78e8501a89f84e3f10588d0f5d90182819ecbc501bcd494e79d7aaebdad8901adaed2aaa56b88faf09101a5dbf18be963b699d1d542a3adf4cb01bf9bfbcab73ad0ccd68f01b7c99aabfb2bab8a999701a8a3d7ef8323d8a8fadb01a0d0f6d0c77fbe8af3bd3d98b3b9a977eba9d58135c5d29aed14b2e6bde30191abb493cf7098c8b6c54f01a29013a108ad00080dbd0105e986c5a53bb298dad91abcdbc5c10a81fcfaf543e485c5f933a9a6fbad12b3e9e69501f98b9bc91cddd4a6a30ca2f5dbd731b1a9a6bf20f6cadbf314d4e2c6f7049a83fcab29a8b7c79318edd8fcc704c2ff889f3a8c919dd31996d488bb08dbf5bdef42bdfe88f332839fbea7118de2a98f5383dec31bb7cce99d0afcee9ed1308ba1e9b91fd0c39eed13aedb89f102f3fcbfa52882b08a8d17c7d1bfc132ac9aca9b21f1bbffcf7bfeeab736c590ffeb0ba5e9aac540eefbbff915cfd3ead327018a8d12b0030200894dbcdcfe8761e8d5b28b018ac0c69a93019eecbece97319095baab45bc8deeaf6e93fed6b70182bff78abb01cbef89caf30ce2fee6f735baefceff49e6e8838301afc2c2879701c3eebabb9b198ea88ba32dbaa0bfa701a1ac9ea5a901b5d896d9ad0af884a9b51fa3fcddb90184ffd6e1cd0199abcf95d101c283bffdd902f7b599dd4ca6c7da9560d2c08e990189aab0f6a1019dd6a9aaa52ffa8096b944a5f8cabd6cfde9b2c50181a9e1e6c975d39ddbed0189ff968ff101b2d786f7f901c782ffabfd59a6d698916dd2cecc950196aabfb49d01aad6b7e8a120cdc790d934f9bfc4dd5dd1b0ace571fda8e0e904a0ffccfd18ccf8818141a4e8e98955d0e19d8d01c9c2df838f0ab6d49f93338ec5879b47babdbb9f01ad9697bfb301c1c28ff3b716e1fdc3bf2b8df5f7c374bd88b7fb0188e980ebff01b1c0f1d48701c5ecea888b5890c0f49f6cbcb9a8a3019594aa90ab01a9c0a2c4af49fa9d92b15ea695c6b50186fe86aebd019ba9fee2c12dcdd5ced541f9ce82d96ad1beeae17efdb79ee51fb7b1ece733e3aaa0eb5cbb9b88f370e793bcf711a18e8af925cd86befd0199bf84a4ff4f0187be12a80302008945f38edaef2581dac78b2acf93f7c309dddfe3df3bb7c088eb1ac68bf5872093c5a5bf46d2b2e9db3699d8dfe915a8a4cc851af5ddfcbd41b4cbc0d92bde8a8de50aecd5fa8110ba8faab936f8fceed516e6ece9dd3da5daadf942f393deb12281dfcacd0cab9e97d932ea8bdbf538b7c58cad17c690f8c9078db6eed72dcca4b2f33399dde3ab12a8a9cfc7448289f4d32390d5e0ef28de8f91a707ecdafdc33ee4a2cbd11df2eeb7ed23c0a7e8a502cef3d4c139c6bba2cf18d5878eeb089cad84f92701808f129906c7000503bb01c3bcbf90cd01bbe6ea8cf901acbbc085d101a4e5eb81fd7eb9c1efd976e3ecec8567b8c2e4dd5fe2ede18901d3fb82fdf101cca5adfa9d01bcfa83f2f501b5a4aeefa1018ef885dcfd0187a2b0d9a977f786d28170a1b1cead01dc9aa4f4c301d4c4cff0ef01c599a5e9c701bdc3d0e5f3019797a7d3cf018fc1d2cffb018096a8c8d378c0d3c4ff0d91ad91e705bbd88e9301d5d7e9d6eb01ce8294d39701a7d5ebc0f301a08096bd9f0190d4ecb5f70188ff97b2a32e8eb4ecaf26b8dfe8db178db5e1b30fb7e0dddf01c8d2f39bbb01c0fd9e97e701b1d1f490bf01a9fc9f8ceb3eccf8d9d336f7a3d5ff27cbf9ced71ff6a4cb8301d991b788df01d1bbe2858b01c290b7fde301babae2fa8f46ec9ad0a53f96c5ccd12feb9bc5a92895c6c1d501e99dafb101d9db83fbdd01caafd9f4b501c2da84f0e157aadebdc94fd589b9f540a9dfb2cd38d48aaef912a7e19cd50ad28c998101daee9de1d901d398c8de855fca80b49b57f4abb0c748c981a99f40f3aca5cb1ac78393a712f1ae8fd303c68488ab01dbb7ead4d767e9a2aaed6093cda79950e8a39ff14992ce9c9d01b58bc1c2b301adb5ecbedf39e7a494f54f78c211e803b600050f920185fbfde0ab01aafcfec2c50184edeefe970372fa11d303030089048bd895c91b8999f18d49849da89511f3c8d3d936d8faedad4dd6bcc8f12dc3a9cff944c0ebabbd28f8c1819f3ff682dce31fe2efe3eb36e0b1bfaf0db7cda98324b58f84c704a1fc8bcf1b9fbde79324c3fca8cb3bc1be848f1baeab8b9732abece6db098388d0af2080caabf34dfbcde2fb16eaf98ebf49b0e594a112a090bfe5409b93f6ed098abfa2b12deff1bc8544edb397c924daa09ed13bd7e1fa95208fb7cff7378cf9abbb16f9e6b2c32df7a88e8712aefde3e929acbfbfad0de495958f276f8011b201e2000601cc0116a5b6b0d3169280ff23b290c9d70da2ec9a833dcbc4fbdf27bca0cc8b4ad89f94e334c8fae58f01e484f9a53b8fa7f1d10ef0df92a9489c828ad5298a93c4b112faef94dd3696edddb52087c9ade1289be9b2c9128cc582f535a8c3cbcd1f999f9bf907b0d5d539b2d3ce810d948aeed946bfade78513dab7fb9b4d85daf3c720e792949f0ad7ede4cb3b80c6c6a724f1a296d3488da0dfab31fdfcafd74ed3cdebed38c4a9bc990ca5e0dcf145d183d59d12ec8de9b34c97b0e1df19b2baf5f5276a8a119f0302008901ca00050101035cf3d9effd0ebdfde2e971c397d8c1238dbbcbad019ae293a9c94cacb79cb501afb1d1928d60fbf584f916ceb48ce101c889aa8fcd2b9df1f5a501dcd8e7f89154bcedc6ad068791b999698cabaef11ad6cfa1dd73b48aa39324feae95ff018883c88bd739cdebfec301b1a2c3dcdf62ece7cfcb01c5f281c5a377bca5b88f2d8ee4bff701dec9dac2e341dea2a8bb01f39998aba76afd9df9c31cc7c1ecaf7fccdbe2873196ffd4f301a0b4eb89bf51ff8efcab01b584a8f28366cecce4ef01dea3a4c38b018fedc8b5f701f2f2e2abcf01a4bd869ebb5a8fc5a6a30bd9e9998f6edf838ee720a9a781d30197fdfedfef49c8a2d2db01accdbcc8b35e97e0bb9f01b6f59bbcd568bfbfafc101cbc4d9a5997d8efd988501f4e3d4f6a101a6adf8e98d09c2c0cee501bafdb6d1d170cff5d9b9229a99cca501859fb3c1fd36e9d7b4e901aebeaf93856088d385f101c38decfbc974d890eeb501cdb5cbefeb7effefe2d701e28589d8af0193cfadcb9b0bb3b399b701bceea99ca32082f181fb01d1bde784e72aaacff69d01dbe5c5f9893efa8ddee101f0b583e1cd49a1ecd38301fadce2d5ef53c9cbc7a54f5cce10d203b200050be2019cad9a8d44f5add4e11bf6b6ca8907b6fb84dd4daac9aa8138eb8de4d50fec96d9fd51c59794d147a5b9b1fb32e5fdeccf09e786e1f74bc0879ccb3b9b99c1ef26dbddfcc353f5a2f1eb3fb5e7acbf2386d9e1d70ec79e9cab3be0e391d327a1a7cca716fcb9f1cb02bcfeac9f2fd6c3a1c71b9787dc9b10f7a9f9c552d0aab49929d1b3a9c11591f7e49504ed8a89b946c68ac48d1dc793b9b50987d7f4895580b691b340c0facc8717c283c1af0382c7fc834efba699ad3abbead481309c8cf1ab275a9d10c703020089479bfa83974ba686bad353ba9fa9cb57c4abe18714b1fcfeb318bc89b5ef20d0a2a4e724daaedca352c1ebb48156cbf7ebbd079ba3e2b50ba5b099f11fd7eeaf9d23e1fae6d92bf693d5d13080a08d8d11c8e19dd515d2edd5911de786c48921f192fbc536a3d190f13aadddc8ad42c1f6b7a546cc82eee11ceed2cebf20f8df85fb298cf7f4f32d9784acaf41c9c2c1db45d3cef9974de7e7e88f51f1f49fcb2894c3ffa92c9ed0b6e534b2e9a5dd38bcf5dd990edfc5bcf712e9d1f4b340d18ecc9127578610b70302008911fcf8a98b01ca8bb4a7ff22a89795e701dab6d394db42fed4ef9f01fb8d90ee9353a9f3dbfb028bb8afdaef01a5828dfbc75190bfb2bb01b5adace8a361bbde9f9701d683eac1db0182929bf8cf01e6af89aeb70192bdbae5ab68c4d3c0e514d384f7d978eff2adc124fea3e4b50199c6b086f945d4e1bded01a9f1cef3d5568080aac901fbc9e993a101a7d89aca95028bf587fffd01b883b9b6f120cbbb91b501d8d9f790a930f6d9fe9101e98595fd8509d3ffa89901c1e2bba78d19ff9e94f501d28dda93e93ad5dbeead01f2e497eda14b80fadb8902838fb6d9fd019cd994fad548e7c6b1c901ad84b3e7b15992e59ea501cddaf1c0e979e9a2f7dd01de8690adc5018a94c1e4b9609bdabff30caa8bf6e770c6f9accf1cd5aae3c301919db786873dabe8bcfb01a1c8d5f2e34dd787a9d701f3a0f092af019fafa1c9a30283cc8eff8b01afdac0b5ff18a2c290c301d0b0fe8fb728cde0fd9f01e0dc9cfc9301b6e3b5d7cd62f1e78ec101c78ed4c4a9739d85fb9d01e7e5929de10193f3c3d4d501f890b18abd01a49ee2c1b17aa5fb9ceb26b4acd3df018ad19a89c736dfcbc0bb0ce6e49bf501c4f5a09ae9019afcb8f6a34f54b810a10302008959caa5a3c33b80a683af5889f6ab8739bff78af3558998ba8f36bf9999fb53c8e9c1d334feeaa1bf25d9ead1b5078febb1a12499bbd8f905cfbcb8e52198dde88102cedec7ed1fd8aeefc5018eafcfb11896c4959953ea93dd8516d6959cdd52a9e4e4c913d5b7abe54fa986f3d1129588b3a94de8d7fb953ec3d8ab8b1ff9d98af73d83a9b2cf1eb9aa92bb3a82cbc1d71bb8cca1c338c29cc99b19f89da9870ad39dd8fd46a6eda0e90992eee0c144e6bea8ad35c1bed8a316f7bfb88f07d2bfe8852751fb109703020089018cf789f6e7019ce0d9bfeb01bcb3f8d1f301cc9dc89af707a3a5f08b178cf5b98f36e094cb9746c9e4949b10868dfad31fefddc3d73fc2fcd5df4faccc9ee3019ebcda8bf701aea6a9d4fb01cdf9c8e78301dde398b0875bd2e888c96bbcb7d1cd018b8fd6e3d5019af9a6acd901ea89b499ed01f9f383e2f105bbf2dcf915a5c2a5fd01f2ec9ca4b50282d5ebedb90e9edae7c11e88aab0c56d98b89dd97d8287e6dd019cd5a6f8e501acbef6c1e9028d94d4c48d08f3f3f59128c793879938b0e2d09d0187c0f0bdb10197aac086b501b6fddf98bd01c6e7aee1c10190a3d8c7f901a08da890fd01bfe0c7a38501cfca96ec890acff4c19d1ab9c48aa13a8ce39ca949f6b2e5ad01dbf0b2d5ef01ebda829ef3028bada1b0fb078cc0e1ff569ccecf9366869e98970185d9bdaa9f0195c38cf3a35effb6d9db6ee986a2df018ebca5b4e7019ea5f4fdeb01edb682eaff01fd9fd2b48308e8c1ae8b18d290f78f01aacc90e7d101bab5e0b0d501da88ffc2dd01e9f2cf8be124f8ace0f534e1fca9f954b59bbc81649eeb858501f698eaf5c7028682babecb11cba9b8d321b4f981d701b3aef8f29901c398c8bb9d41889893df4f4eb91083030200890303030be400520101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block17 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩],239,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block16 (.cons rankNinePacked7V6component_105Block15 (.cons rankNinePacked7V6component_105Block14 (.cons rankNinePacked7V6component_105Block13 (.cons rankNinePacked7V6component_105Block12 (.nil))))))
      46 1548 0x1e0a0106060103030303040030da85d7936ddde0fbe701e7e597c58f0f81fcbfe32aadcecd8767b1a9f1db01e1b8e0bb8308d5c5b5d71dd4e0b8ef5ad8bbddc301d4dff2a6eb0291e3cdcbbf17a8a9aee354ac84d3b701ceb3bb9cdf028bb796c1b314928de9dd5195e98eb101cb9d9fd7d90288a0fafcad0de5d6dfd14ae9b284a501c4f0e8cdcd0281f4c3f2a1018ce8cbb93e90c3f08d01b897fab9b501f59bd5de890290c7a7ebad37e48ce68101b1ebc3afa901eeef9ed3fd01f0e994b8f11885f9b3c501928daffced01cf918ba1c101eabcddaee511d9c2a9b9018be0f8f2e101c8e4d497b501dde3ef9acd0580d495a17f888adec901bc8be6839d01d7b7b890c10294bb93b59578dbd3d4bd01b5dfaef99101d4a19ccbbb0291a4f7f08f75c5b88fb701b2c993b48b01cdf4e5c1af028af8c0e6836f998185ab01ac9cdca9ff01c19bf7ad9701fe9fd2d1eb62c092f193019fc3ee95e701baefc0a38b01f7f39bc7df5c93dbe787019997b78bdb01b7d9a4de8501f4dd8082d958fdc0a2810196819bc6d501b1acedd3f901eeb0c8f8cd52d18997f5018fd4e4bcc901ae96d28ef301eb9aadb3c74fbaedd2ef018cbec8f7c301ab80b6c9ed01e88491eec10286c5ffc0eb4f5e8f0ffc0302008934e9e5f9f52089a39de955f3f1c9d14193aeedc538dcb5858923fbf2a8fd59e6c0d4e54585fdf8d93ad5dccad325f599eec75bdfe89aaf46ffa5bea33ec8abd5e729e7e8f9db26e3c1c34af1f4c9b746adc9ec8f31cd879083088c81d7eb52d792dfdf4aa098f7a335bfd69b970bfed0e2ff56c9e1eaf34c99c0bced37b8fde0e10df7f8a8c958c389b0bd508c8fc8813babccebf511eac7b3dd5cb5d8bbd15285b78dcb3da4f4b1bf13e3eef9a75eaf80819b53feded3953f9e9bf78934edfac983275af10fde0593000601ce013acee6d0f75194ee8db31da2f588ab33e8fcc4e743c999f5935a8fa1b1cf269da8acc73ce3afe98317c7afc8a12e8db784dd5b99c5fdd510e1c5bc9120c1e2ecbd3787eaa8f90395f1a3f119dbf8e0ad32b6c9b4f548fcd0f1b1158ad7eca92bd0dfa8e53bb0fcd99151f78495cd1e858b90c534cb92cd810faf92ac9f25f599e8db5381a8e1d308c9a8a08f18a9c5d0bb2eefcd8cf75bfbdc85ef11c3dbc4ab4da5e3a1c902ede2e0852ff9f1d8fd46bff995b921a3f8f4d737ea80b19312ce8090b12756ec0fcd0302008901cc000501010335e8aeff9901c889bc829501b4a297bc8d0e99e5f38978eca9e9f5028b8db6ecf101f7a692a6e9519de0dde501fef49fbfad58ebedf6a94584c9b0a101d7a5d6b39d09cedbde89019befe8e185018888c49afd029aa9d19df901c7a5b8b9b7219d86f0b30db5e2aaab019fd6efada7028aa9b3a49364a181db8f50b9dd958701e2daea98835887eaadcb01eaa8f7b0c701d6c1d2eabf30b9a1a1bb019b8be598a702adacf29ba30299c5cdd59b73bd9c8c9701b1f68ce1f30beddb98ef02b0aff59ee7018aa7c3d5e301f4fa87cccf4ef1d683cb3b8ab1bdc301cdabbec0bf42d8bed68701d4f9cbd98301c192a792fb1b89f5c9f70185dcb9c0e30297fdc6c3df028496a1fdd75e8df0b4d30b89d7d091019daae4d38d0189c3c08d85029be4cd90814e8dd2baed01e0aedfbde901ccc7baf7e126bf89aedd01d495c890a52e8d96c7a11aa5f2819901acc6ff8495029799c2fb81719191b1fd5da9ecebf501efcaf9eef1019cc6e18aaf02aee7ee8dab029b80c9c7a374f897fe9f01dfcadbf58b39c2aaac8725db85e5ff01b7fc92e8fb64f7fa84b901f7998787b501e3b1e2c1ad3da9b0f8a902a2ced6dfe77cc6a596e329c28cb2a14f4be90f88030200895de3adf6e92ac9f4afad2db18ea0b563b1e1d8f935e6dbf3cd02cda2ac9105b4bc9d993bb58fd5dd21e8b2f1ff57e986aac35ad0a09bcb27b6e6d48f6385edeee32fecb4a7a732d3ce98af68d4a1d0f3138cc9e8ab498d9da0ef4bf4b791f718dafdcabb54aa84e58f2190cb9dd323f7e58edb59f8b8c79f40abdbe3c10d92a29c850ff9bc8d8d45fa8fc5d118af89e0a54eafdd98e95196f789f11dfdbdc2b504b0e0ded73ab1b4979b3d98ce88a309ff94c0e759ccc4dd8926b38b95cd0ce6aeb1ef2749f00efd03020089030303059100580101000100
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block18 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨211,1,true⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 4226 0x1c78c93c97dac9f8d36b4b3ae9535ead3b9d932f9f3f3ad32b093fef1319cd495f930d2f4a1bd1588e0eb9f14bf80f6e313abc18deb12e1e199af0ff181d3830fa7a1dec70e93e1f5cf0dca82819305c1c3a2cb04f7e3ae8f03e4a3c597039ac3d0db29e48aaf36aacb8df335978ba4fb34cdabb0bf198397faa118b9b885e517a5f89ced16dc98a8b113ebb8e28513a1d8edc9128e9984d111c4b990952cc4ecd1f72bfb8cddbb2ae7ccf4c32a9ded80870ed3d9c9e90e89f9d5ad298aad978f2701b1af14e9030200896389f99ed336f18fe5a70183a5bfb0cf578cd5f7a31ef6c996c70197c3e29b9b3f928fa8c312f9a5ef973bb5ebc4af0f9d828b835bd1b1d6ab2fb8c89cff019c88bdfaa36fefd4c0f717be81ce9f01908b9ad2f379fee5f69d4de5fcbcf1019a9aac88996e81c2ceed35ebb5ee9109d2ccb4e55686fc808d29ee92c6e152aad89bf92691eee2cd72c69eadf546adb4f4c90e97a893ed0186e4c198c12eb2eea5e9029a84ecbd0382bce7b17bcfd5ec85239e82f9ad019beb9bfe8163d58f9da537bca5e3f90183f0d5afa157d7ebf5f5018094b1cb8d53fbc891e101a0aff7dd8974978ea3dd3c8181c3810fe89889d55c9cc7d4fd3083de9bd119f7a9befb0192c4c2c3cf3a92efd0f70dfa8697cb7ac9fbf4ef4eb192bbc3019ae5c286eb6eccd8cdbf0197899ea2d76af0b4e9ab12bee1f6d3018b8bfafba752f5ee9acb26dd84e19f7391b4acc746f8caf39b30ec9696c504d3acdd995187dca8c124eef2ef950191bee8ccb965a5ff938d0cf4aca0b50185c1c5a5896fb590c8b3439ca78f87018fd0d6daaf63b7eda1834dabb8c4ad2192cf8b810b869aaeab4f01ae8214e1030200892fbfbd83db0ff6a6aaa708b4edc5bf20bccbba8b29c1b7e58709f8a18bd302b6e8a6eb1abec69bb70ad9faeedd22e1d8e3a91ba09ffec133a7fdf38d04dbf5d0891ce3d3c4d515a29adfed2da9f8d4b930b0dfe0e110e7c987ad09a690a2c521adee97912ab2dac28d0ae9c3e8d903a88b83f11bafe8f8bd0bcb9dcbe323d2fbc0af1c91c2dbc73499a0d09305cd98ad8f1dd4f6a1db1693bdbcf32e9b9bb1bf1eb6d084e536beadf9b12efcf594c90fb3debb9537a087dcbb17d6f1838707f2a5d6ad2701a4c614d00302008933a7a49d9101aa86938aad3b85b5dce503c58786814ac1d8dc8d1381aa85a9529fea9be11adfbbc4fd78f6c1da8541b69383a10180d4d399d94994a4c2f5019090f6998158d0c7c29d0197ef87d8d560aed981f144cec1d6bf0d8e92ffdb4cacd3969314eca4bfaf5be8f695bb24a8c7bed763c787d58f2c86d8feab018a9ddf93b352ddb0bccf0191fbf0d3875abbc1fca301a1b893d2af69f7e4fbcb01a996a5928371d5f6bb9f679cfcc99b2fdccdf2b76efb8e88ef37badfb28b7eb7b1889746f782b1b3018695c2c7eb4ed593f18701acec9a868f75abebafab06ab8e81e37d89fceeff15e7b1818b018cc69feea71dc5c2c0df0194a4b1adfb78c49a82c94183ebabe50180a2abc29d48e1fcebb9018fdecec1c5589e9feae10197bce081995ffcb1aab50ff499fbbd0186d388e8d917d2abbb91018eb19aa8ad278ecebab9019dedbda7d52eecdffa8d01a5cbcee7a90189ebb7bbf752ab88e5930191c9c8fbcb5a899aa4e701a185ebfaf369c5bda48f01a8e3fdbac771a3cee3e355c3b7b8b11e8388e1cd5da1c8f88525e19aa1a10a8182f5ef0180dff1e38b64ffdab7d94f019ae414970302008914e8ec948b55c9e7bcff25d9b7c8e766bab2f1db47baceb29f01889bc9db9358ab99e6fb01998c958fef01acde92eec73c8ce7d1bb0c9cb7dda34cfdb386972dfdcec6db6edec9efcf3eee99fbb77fcf95a4ab47a6bfd5e5018887bafed958978b8ac10198f886b3b579f8a1f3f909a6f6d6ed018ae8eda8d51a97c28bc92de9bfeaa16ecabb93953eda8b9efd7fbb86c7f160bba288b501a19c9db1a971abedbd915ac2a08501aca1e6d9993bd0bbbc8d0be08bc7f54cc186f0e92dc1a2b1ad6ea29ddaa13eb1ede6897f92e98efd0192e4e6edd52293bbd0c901a3d5b2a2b133848785a51484a2c5e954e59deedd24f4edfac565d5e9a3b92dad93d4f36e8e8efde73e9ddf89cf7efedab2c35ffef5f38701a0dff19bfb70efc1a7e31e968ad713f093e9af54d18f92a324e0df9e8b65c1dac6ff46c1f687c30187a2f1b0b757b2c1bc9f019893bce5935feae796cd01a0cbe2bfc170dbb2cba90a87ae9d0192bcc9b4e121eb9e97d501a3ad94e9bd32dbe9ccb101abe5bac3eb3b948fa6df0ba3dfb2c74c84dadbbb13dc858cf554bd80b5e91c94aae7a34f0193d314800302008918b2d69bbd14fc8bfbd10e8ef7bbf90ad8ad9c8d36b892f8f13381c8d9852c94b499ad28dde9f9c108ca98abcb0593ce8bdf3b9792c88737e0c8a89b26cfd588ff23998ae9931cabf6a9bb18f5ac89cf25e9f5c7e722b3aba7fb1bc696e8a3188fccc8b706fed9a99b03c88f89af39cbd3c5d7369589a5eb1681b7d7f512caedb8890bddd8f8b108a78ed8c53486f4b5a930d0aa95bd29e395d5e526accbb5f90698f9e88302e2afc89738e5f484bf35afa9e4d3159bd896dd11e58df6f12ec295a4fb27018ec913db0ed7000601cf013bf2a3938f1797a99eab0bd8bc86e324f4c8e3ff2792fb928b02b8819da734f09ad7df1095a0e2fb1ce3a791c935ffb3eee52ac0c6d79d05e5cce2b90883ff90c521a08bede115e19ed6992efdabb3b51cbcb5e0bd35d8c2bdd92a99d5a69105bedbb1ad07dd8ddfb920f99abcd515baada58d2ed6ba82a93ba4c0b0f716c9c6bc930b8ad9a4cb24a6e681e726c598aff301ea9ebb8f34a2b7f5c70fc7be80e31c95c4afb135b1d18ccd29f2e3f5850597ea80a111e5f0aeef2b81fd8c8b37d083bad92701889f13c601c9000a0ef70101a39497d0810180c69ceddd3baaa7a99518dcacc6f1338eacafbd10c0b1cd990192dca1dcd1708ea6faad1ababbc2b501bfa4a6b4917a88b0efc957bab68da571ecb5f5f14f9ebb93cd0a82c5cf8501aeecb0c0e139e9c0a5cf179bc5c3ab0199b7b5d2e376e9baf0bf01919bbad98b6ecdbff6e729b1cab29f06e3cfcffb78c7c9ec8355f9cf89df10ddd9c59701b5c7c4b6f308c1decbbf01adabc9bd9b688fd3f8d345c1d996af2ecbf7a4eb0bfdfcc2c7018e99ecd1ff6bcbf1efdb0185fdf1d8a763aff6f6831e9481b1bb01c2fdeca3976daa80eb9f4adc8688fb05c090c4b301aaa9fbb68f01c4dbfb9edb01a28e80bcb75cf28af7ef3aa49095cb018cd985ceb96a8b8aec9524ef95a7cd02a19ac5a91cd39aadf501c1bd859fd17ca18fdb8959d394f8e503ffa9c0ed01a8e994b2c963cd9eee8140ffa48bdd5bb1a3f4a938e3a9928501baff99a1bd0198b19ebf9923aeaea48760b3c1e30182fca3d19b60aea8eef77ae0a8d7c35892adf59f12f6b8b0d701b7e0a3a2b342ddb387a1208fb8a4fd01a2aba8b4b57fddadd2910adabdb6ff01afc4a8a8db3ac1b88dc94f76f912ee030200892edfc7f4d136ff9cd6b504a7db99fd0cc7affbe135e5d7e4d53e85acc6b90badeb8a8113cdbfebe539a8dfdcd741c8b4bebb0ef0f382831790c7e3e740aeefccdb05b7d9aebf15f782f2871e96d7d3eb0ba4a4ace313c3f98ec72483a2d28f2ca2f7b3f312aab49ce71aca88fecb2b89b2c29333a987a3f715edbc94e91e8d90f6cd2eccbaba9536ec8f9bf91cf3cc84ed2593a0e6d135d2caaa993df29f8bfd20b6d3fcef28d6a8ded33995d2a29b41b5a783ff23f9dbf4f12c99b0d6d50edde5c7c72773f112e2030200891ea4fa94a325c1a8e98f33fa8692e73b96b4e7d31b8785b9ef22a3b48edb30dc91b8b337f8c08d9f19b88b8cd520d4b9e1c12f8d978b9936a9c5e085169a96b2a11db6c5878d2befa2b0e5338bd185d10fdeacfdb916fadbd2a525b3b8fbfd2ccfe7d0e90cc0b8a38513dce6f7f12295c4a1c929b1f2f6b50af1bdf5eb128deccad720c6c9f4af27e2f8c99b07d3c99bb70eeff7f0a31da8d599fb24c583eee70684ceee9d0da0fdc3891bd9daece122f689c1cd04b5d4c1830bd28395ef31aee6eba5276fe612cf06bf000504fb01cdcede92a701b4bec6dfab01829e97f9b3698e80c6b701bcae8ca1cb01a39df4eecf70fdc688d757edaed5db0199ece8c0930180dcd18d974ebca2a79f35ac8af4a30188cc96cfb76fbbff9cbb3d9bd0b6c3248bb983c77ffbedd78966ebd6a48d34cba7be951bbb908b996edb9be6ad55cb84b3b123aad5cdb90a9abe9abd4c99f884f53389e0d1f969b1ec8101b8ca9b93853af9a6949921e98ee19d01c0b9e0d5a501a7a9c9a2a901b5c78dbacd019cb6f687d16a96c7a1d95186afeedd01a4a6bbc9f1018b96a496f558f5f5b0fd3fe5ddfe810181e597e8b968d580b5bd36b4d1cfc51da4ba9cc970c4c5f7dd57b4aec4e12593ffdee90c83e8abed67f49cffaf4ee485ccb31cc3d6e6bb03b3bfb3bf56d3cb8ed33dc3b3dbd70ba384f5df01c383ee9ce33492a7ad9b1b828ffa9f01b9d2e1eea701a0c2cabbab22f1d5bcbf09e1be89c301a8b28ffdcb018fa1f8cacf1aa1acc4910191959195019fe1e7859d0186d1cfd2a10980dad3b501c0e1c3fab9018ec19594c175b0fde1c530b1db8701b8919b828b0185f0ec9c936ce0d4e99701c8d189bcd901afc0f289dd3ac0a6839f4f6cba12b70302008919cfbb9bbf3fd3f39c9b45b2ef9bd3258db39aaf10a5ef97fb36aaa798d73c89a3988f1be3e796eb0bd189969931d5c196f537b4bd96ad178f81958902a7bd92d528abf593b12e8af192e90de5b591c535fe998dcd15d8dd8ca91bb7d98be141bc918cbd2cd4cd8a890caf9188e5128e8d889d3892c588f927ffe788a707daab87830db9a786bb33bddf87971ed69b84e344dad385bf048fdb82f72a949383d31a81b583814085ed83dd45e4e9839525bfad81f115accf819f3bb18781fb2b9ea981a92769a312ab0302008901b4be969ab301a98381ba8701928cd7f9af0186d1c399834da9dbb7a741eec6d6fb2af89d96a31fbd88b5f75697f8cf8f4adce3eee333e6baae8b28aba5cddf01c69ad0ca8301badfbbe9d701a3e992a8ff0198adfdc8d30192d0b398bd0187959eb891709ef4f7b964e3e0978d2bbbf8b5b12080e3d585098aba94ad01d4e6b8928134aa95cd9928ef80eced11f8d7ac9506bdc2cbe901a4acedc88d0198f1d8e7e10181fbafa78976c09ac6dd4ef4ed94d143b9d8b4a52cc3aef3cd21889a93a101bef7c58fc501b3bcb0af99019cc686eec101918af28e9501c7e5e2a7ad01bcaacdc78101a5b4a486a90199f98fa5fd60d1a7c4a1559692e3f53e9fe9a39d32e4d4c2f12d878a92db21cbf5b2af0ad5cbf1d701d6b1c9efab019d89e28dcf0191cecdada37ad8a3eccb6f9d8f8c9f01a5f7ffa5b7019abceac58b0183c6c184b3788baca4873ee3c4c2ab33a8afe1ff1cb286a1a710f6f1c0fb0b99a790e501d6f5a58eb901bffefbcde101b4c3e6edb57b9bff8bd96fe0eaabad58eac0ead54dafac8aa947d1e1da933c96ccf9e725a0a3b98f19e58ed8e31487c4a8cd08ccafc8a102eee5988b4f64e0129408a9000701d5010701d2014cabcde29d10ed83f9b1359cd7dfd947b4c1d2ed06feebdad11996d5cde53dc6a9b48d0287dfcba131feeeb2eb4496d8a5ff1aeff8b0a72d87e2a3bb3aa8c0879f4cc0a9fab32399ca84db35b1b3f7ef4afbe3b0870fbd99c79b33ecedadc34684d7a0d705cf81a8bb17e6eb9bcf3c96bf81f757f5998b30cf8480d542e6edf3e919c08dfe912bd7f7f1a538f8d5d5894b90bfc89d21e9dfd2c53481c9c5d916a2a4d1a328ba8ec4b74ce9e2aadf11ab98c1f341a2a7a9bd05e3ddc0d135daeca89b2756e611b90302008901cb00060101030100580101000100
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block19 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨199,1,true⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 3844 0x16bfa5dcb10101aebc159e03030089019bb8c19ae501a0d4ae88b106dba3bbc90bf790a9952682b0cd912b9e9dbadd35d5f795f53af1e483c10183f7d881e9018993c4efb50193cb9ecacd0198e78bb8990ec1c7b49513ddb4a1e11e958dfcf923b0faeac525fef1a1ab2b9ade8ef735d2b7ea8f3aeea4d7db54f9c4fbd75a95b1e9a364cd8bc4bb69e8f8b2870ebe8888af13d9f4f5fb1e91ced19323adbbbedf3db8dbe2db42d4c8d0a74d8ca2abbf52a88f998b0183ed99feb701898986ec830193c0e0c79b0198dccdb4e70eb789b0e313d2f69eaf1e8acff9c723a6bce7936cacb0e5bb71c89dd3877bfff7ae9f01819be49beb019ba784bfe701a0c2f1adb306c9e6e0cb0be5d3ce970eb3ca84fd13cfb6f2c91e8790cde123a2fdbbad3dae9ddfa942ca8accf54d81e4a88d529dd195d9019ba3c5948101a0bfb281cd06c6a7b4e50be294a2b125edb4c6ad2b89a1b3f935c0fb8f913adce7fcdd3daadeb3c342c6cba18f4cfea4fca7529a91e9f36ca5b28def71c19efbbb7bf8f8d6d3018194e5c49f0183e2dbfb850188fec8e8d10193b6a2c3e90198d28fb1b5019ba085e89b01a0bbf2d5e701a389e98ccd4f01a48f14e40302008917eff2d8e701809f9e95eb02a3eb97f36ad396d4f77eb8e1928b3fbb87d38f68ecd9d19729ef80929b01a49db988d3659fdfc9d7018ed1b1c7df4fd3d888e363b9a2c5f724bbc986fb4ded9b85830eefc1c6870196ddd9e2c957e080a3cd018191d2a1d54293f8e2d955f9c39fed16fbe9e0f140adbbdef901afe29ffd7bde9b96b53ce0c1d7b9669293d5c12794ba96c53afa84d3d901a3a9b090dd25adfd92e5018ddda8cfe945df9dfe8d06e1c4bf91309396bd990198c2c1fa9d04fb87bbb16daab2f8b50196dc84f6bd57deabb7c12adfdfb1f901938f8aeefd1593d7f1857dc383ae890191a8cdeb9d52aaf4aca17bdcc6aaa93cdeecebad1da0808bef0185cfabc8f307d3f8cafb7083a487ff0183e8eec59344eb9586976e9ce7849f2f9f8dc5a302a0c1bfdb6acfecfcdf019481befae75583e5bbeb68e9aff8ff29ebd6ba83539da8b88b149fcef98f019c8de795d15d908dd6d50186c1dfd4dd47c48695e15ba9d0d2f51cabf793f945ddc9928106dfefd385018ece87efc74fd0aeb0cb798280aed33a84a6efd71ac5ba90990182f4e5cd9d63b5f8eddf4f019cc614cc030200890dc99bd4811dc689e7a5048899b5ed148587c9912abde1d1c50183838ce920fcdfb3b130f9cdc6d51c9c9ea4a72c998cb7cb12db9c869322d88a99b73990e4a1eb0fd685dd8f2fcfe283d7069583befb0ad6ecf31087c580973081a1a6df06c6c2e2831cff9ceab72cfc8afddb13be9acca323bb88dfc70eddd9bd991edac7d0bd059cd79f851599c5b2a92bd29fbadd0297c0f68122919d9cc9328e8bafed1db0dc8dbf2dadcaa0e313efd9efab23ecc882cf0f8f98e0a11f8c86f3c50aaed7d1972701979514a608aa000601cf012d95ab98bb0dd4a5c2870988c7899f23fdeea6eb35dbd8d2e7169ad2fcb311cef4c3cb2cc49be1971ce3d8f5fd37d98093c9338da1dae113cc9c84ad25aa86b0a905e980d9f5019da2a18d1c92c9bed936b6e1a58116f5dbcecd12a9fd95e52d9fa4b3b104c6e1ebad1fbc8988f91af0aad09135e5d1eddd26858f82c306c489ac8f01f8aaf3a71cedd290f32ecbbcbcef0f8ab6e6bb0abed8add325b3ffcb9f15d3bce08530c8e3fdd12bfd85c4e90cbbffeeb53791e9f79b17d0e4a0e707f0a1b5cd270190bb149001c9000a0eef0135b9eeaf9543cd97bfa15ff3e9dfb96e8792efc501b4e7e0c08106e8a0888d238ef2a8a531a29bb8b13b9df1d1d949b19ae1e565d7ed81fd73eb96928901bacbe3e2c50ccca3aad128f2f5cae937869edaf53e8ff3a2fb4ca39cb38768c9eed39f76dd97e3ab01aafbebe70fbea4fbf32be4f79c8b39f8a0ac9743f3f6c5bf52879fd5cb6eadf1f5e37cc19b85ef078eff8eab15a2a89eb731c8fabecf3fdca3cedb4fbbfd8ac75dcfa69ad379f5f8baeb018889a1caf712d785d3b320eaaee3bf3d918183d74ba4aa93e355a080ad8b63b3a9bd977fd9fbddaf018deda4edbb18bb88f5f726ceb2868342f584a69b5188adb6a7589281fead66a5ab8eb90182cbfdaed10190dfa6bedd1bad8ac79929c0b3d7a545e785f7bd53faaf87c95df685a0f16c89aeb0fd0188b080d1950196c3a9e1a121918de9dd2fa4b6f9e94bcb899a8159deb2aa8d60e886f2936efbb0829f018ba282a2b70199b5abb2c324838fbaff3296b8cb8b4ebd8aeba35cd0b3fbaf63da88c3b571edb1d3c1018e9483f3d9019ca7ad83e501a3b181cbeb01b1c4aadbf701b8cdffa3fd4f7e8f13b6030200897191d8a53d9eddd9d93799d9dcc1349797ddf5258acde4f922888be6ad1c8387e9951980c5eac917bfa4eba314bce2ecd70eb7deefbf0bb59cf0f33bd8e0f7f738d69ef9ab32d19afc932fced8fdc705abbd919f02a8fb92d33bd48595bb38d1c396ef29c4f99df326c2b79fa720bdb3a28f1dbaf1a3c31bf9d0a49d18f78ea5d112f28aa8b90fefc8a9ed62feb0f13d90cab2a5378bc6b58d348984b6c132c7e3b79b2fc5a1b8cf29c09dbbb726bddbbceb24fcbabdc521f9f8bef920b8d7bfd3277af013a904e9000501cc01c696cedf11f3a4febb2ecdc1ddf33cfad08dcf03febbc49b12abc9f3f72f85e6d3af3db2f5838b049acdfef912c7dcaed52fa1f98e8d3dcf87bde904d2f2f4b5138081a4912fda9e83c93e87acb3a505c3bcdfad13f0cb8f8930cae7eec13ef7f69e9d05fbe1d4e914a8f084c531838ce3fd3fb09b93d90697f48fc714c582bfa3319f9f9edb3fccadceb706d099858314fda7b4df31d7c494974084d2c3f306ecabbfe11599b9efbd31f3d6cef540a0e4fed10788bdfabf15b5ccaa9b1ccc93c2892776c5139601c7000604fe011bb1b1a0ab40c9b2d9b706a0d8a3cf2bb8d9dcdb1eabd4fe970197a7e3a3099afc81bb2eb2fdbac71fe8e6ed8d02d4b9d2990ad88df0b12ff08fa9bd22e38acaf905ceddb0850dd2b1ce9d32eab387a928d7d286d10bc3a4ebdd13c6f989f538defac3812bd1f5e4bd0ebdc8c9c916c19ce7e13bd99ea0ed2d8f87d3b30ffadab8bf17feaed6d73d96b08fe33089abb19f12f4fe96ab1af8d2b4c34090d3edcf31c6bda09514b29085a11cb5e4a3b941cde5dcc53383cf8f8b15efa1f49707a58ba6dd276fcf12f1030200890fe2afa9af5de5b5f6932eebb6a3db7ceebcf0bf6cfdc498b301bb80cae597018c86cb92df0f89c4f3c35cb3e18abb01aab6e7d79f7bbce884e701c9bfeed1cb01b9cef5f9bf3cd1efdaa30dd7f087eb5bdaf6d4cf0182dcb9fb8105dfb3dbe501a1e5c0f5ad24e8bad69114f7c1fe8562fac8cae93480c8f8b1018283cfc59504addef08d52b0e5bcf123b6e5eab971b9ecb79d61c8f3df9101afcbfaabf50180d1fad9bd03d4f4baa1019dd0c2b2a520d3bc938901bcd9c9acd13fdcc38db52febcab5a97deed1828d4ef4d1afd5019cf7d7fcb91fa1e7a7b16da4edf4953eaaeea1dd018cadf4eec17cbcfc96b501cac082e399019bc68390e11ec8fcf1c545cac097f70193cdc6e4db64d3c792a301b2d6cddf8701a2e5d586fb25e8cee7df01c1eedc81a744f1d5e28b01929bf1f983159eebd9e701b1a4f8f3af34a7f2d49324b6f9fc8772ba80c8eb43c080f6b30191c387c39701b8c4cae9c93bc7c4caad0ccdc4f7f55ad0cbc4d94adfd2eccd0198e2d9b9b169e8d9e6f901b7ebe0b3dd13ed96ee8f61f09dbaf332f69de8bb0180f9a4b59f01a7fae7dbd12afde1bcb551ffa4e2e74f6ae912d904f8000603b20101af9fd8c38b078f80e1ff58deedc7e70181c6e3fadb7cd5e5e59f01a5bddc98932694fae9fb4efcf19cef17c280a9c740a9f6dcbb0191f9e3c2a301bae1d9f59701b5f0dbdfdb0de083fecf5faff0e4b7018897e797ab348fbba6e55cf7b1d9d901aec79ebfc106b6c6deb501c5c8c8f92aadbefbed7bfdabe1d501a4e5a294c96daab1a1a1019692a7d49516e9c6a5fd3fd1bcd8f13ae0bec3b563c8b4f6a901b598a1dc910d87c9fb850ee7cf829937cfc5b58d01899fb29af501b287a8cde901ad96aab8ad0585d2d7a156d5bfbd897fbdb5effd4882c4fcd570eabbafc901c2baa895b11aa9d0b4a515b8d29ee93ea0c8d1dd018ff0b5b7c501b8d8abeab964cffff9f3018db7f6ace70e8f94fecf36f78bb1c332868d9c875aee83cefb01acbdf0b4e304ad98d3d7019deaf5f4af01c6d2eca7a347aa8af98b709281abff6ba18396c3019488f9c9b714e0989b9f3dc88ece9301bab8b0f1cd12a7d990c163f7c5f6a9018cdfbca99d0187eebe93e101b0d6b4c6d531add398bd5a95c9cbb1068d9ddaeb2ef5948ddf0180c580f3c701a9acf7a6bb55a4cbb5f57e8cc1e8e92a8495f8a34f64f212b703ac000a0589011799a9f5e13498f5a08524f4bbdccd41f48786f140aadfaaa51486dabcc904e2a0f99121e1eca3b530a1d1f8c703fdcd8aeb3dfce3dfb311d8def1d7108fb7958b2d8f82bfaf1deac8fbf73aea94a69b198ed1e693368e9d90b726e9e3ccff43e9aef7a342a0879ad715fc82acfb06d7c8e9c323d79493e73296f9e8f905f2f4fb9d3ff28bcfe513ce86e2891284df85bd2f84aaafe11fdff0eca93cdfbc96cd01fbd1d3df1efb9cfe830fd6e3bacb2cd6aee4ef3b9694ba810ef28fcca51db1f5a1b7275c8411fb01c8000603b7013cf8a8b8df22d2f1ac8301d0ea959ecb01b6c4de91ef3389cad2a318e493c5c701c6fbb7b88f01acd680abb31fac8f85ab0586d7f8cf01b39dfbeb970198f8c4debb15bdb19eef01ddfa8c9e9301a9af9e84db018f89e6f7ff0181f78bb1d167d1d4a4f53386e68bbd18e1aefee17888adcb955de2f6beb9299888a5810ef2d198a564aaf1fe9d4a85baf1c115baccd88901ddf7a7d7ad5abc9497e14096dd8b850bcbeef1cd01d488c9f0f12992bf97b50eed888ad901bd84abfda101a2def4f0c51fa3e1b0f904feaaa49d01b395ce96e50198f0978a890bc6a5e48101d48380e3a5019fb892c9ed018592dbbd9101d7c7fdc501ca94a2fce90195c9b4e3b17ba3fdd6d56e91a290a753ebeb83cb1fa0fcea9304fbc5ddb764a2c4a9eb49fd8d9d8f15b29f83d701ddeefa82fb50c588dcf3369fd1d09701d4e3b6df01ca91beb68346d6aaf6b72cb0f3e9db01dac897dca301c0a2e0cfc701b3908589990198eacdfcbd649fdfe38549faa8d6a901a9a1a7a2dd018efbf096815ab181fcc9408bcaefed32f8efa9bf18d3b89ce301c6eadc8fab01acc5a582cf019fb2c9bca101858d92afc577fab6e9974f56f211d80302008903b5000601010301005a0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block20 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,false⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block17 (.cons rankNinePacked7V6component_105Block18 (.nil)))
      31 1725 0x303158ef9b30102cc9218b00c0008120113bfa3d70102abe117e003030c000601d1010e85e5d4af25dcc6fecb27f8dde18312be93999f01bbf696ab1992d7c0c71baeeea2ff05f4a3db9b11dfd4b0a929b6b5dac52bd2ccbcfd169881f5990595e4f2a51cecc69cc11f88dcfef909ce92b7951993b1e89d03d8e7a0b905f4fe82f11dcbdfad8d0cc9c2aa9924a0a3d4b526bcbab6ed1181efef891ceda0c49707b2d5fcb309ceecdeeb21a5ce898710a3b1869327fa92b0af2a96a992e714dbdecb8320c78fa0910b8cc4d8ad0da8dbbae524ffbce58103d9c1c88f1bb0a2f2ab279bd3c7b92701ffb916f401c900080baf0102c2e689d54899e59fe144e7a09bf9018abe9fb2853acfd190c10180a6d0a6cd7cf48ba2e533eac788f11c88e3ee9961dfe384a55ead9e80bd15a3d9e6c95495cef5850b8c8adb9107d9c5d7a94db0c4edb5709c84b8bb2792c09ec723dffb9adf69b6fab0eb19c8ac8fa75f9faba5b35bece6a1cb12e3a287d70189e2829cff40d8be838b3da5f8ffa30182fcf895af338ea9f3eb78e5a989f775b2e4868f2ca99fec9b2e8dbab68773e4b9cc9370b1f4c8ab27a8b0aeb7669aa5bcf31d90e1a2ff19de9c9f975fb59bb5a347d3b89acb018daab7b0d70189f7f2acef40eeae92fb7fe0a3a1b736d6df87c333a49a83db78fb9999e70d8695b4ed52dd94caf94faacfc79106a18bad9d459380bbd9018ae9ffd1e50187b7bacdfd3eadf6b48926cc9399b16ca392afbd68f0cdabd51fe78991e15ed8fea09d15cfba86a9129cf582c157f3f498cd7adfb3e3d331d5efc9df2ea3aac5f773faa9dc83248bdbbabf69e2dad0cb66b095cce31da6d1b2ef409290fdf50185e99094810182b6cb909939ad86f6a55c98c6c1ab138f82a7b735fac1f2bd4f01e68116a70302008905afead2cf0df18ff2b31ef3dab1fb27b4ffd1df51fbb9f0d35abcdf90b76bbfa9cfff7480ceefe3599f8bfadb61e0b19abf72e2fbda877ba4a0f9eb13f78ee6df1cb8b486c32dbafec68b35fca3e5ef3a9cf6b5e142de9bd5c553e0e6958d5ca28bb4f10186e8c5d3e5018fa9eaf3c90eb8e9819116fa8ea0f5018e8c97dded04d9f0cbd115dcbb8b991e9de0aafd48e49ac9f151a5bfe9d562a88aa99d6ae9afc9811283c1ca851ac4e6e9e92bc7b1a9b13488d6c9955ecf90e8896790b687ed789380c7b50180d4a5e79965f2e2f2916eb48891f57fb6d2d1bd0187f7f7f1a120cae5de95298c8afdf93a8ed5bdc142cffadda546f0cdad974fb1f2ccfb60b4bd8cc368f5e2aca701c8d0999b0a89f5b8ff1b8cbff8c723cde598ab08eca2a3a311adc7c38722b09282cf2af1b7a2b355b7f1c1a75df996e18b6efbe1a0d377bd86c0b77bddd990a901849efeb08d03adfcbdd50befa1ddb936b5dbfcad3ef7819c914ff9cbdbd958baf0fbbd5cdbc3cbaf659ce8eb93769fb3aadb7ee0d8cabf018381ab9ab1018bc2d0ba95018fe3a38a874f01dde916880302008911abb98d8710f7f98a831090f983fb0fddb980f70ddbf8f1e30da8b8eedf0cc1b8e8d70c8df8e5d324c9ca899124968a868d23af8a808522fbc9fd8120fa89eded20c6c9eae91fdfc9e4e11fac89e1dd19db89b7a519a7c9b4a118c0c9ae99188d89ab95168bc99c8115d88998fd14f18992f514bdc98ff12cf99ab3af2cc5dab0ab2bdedaaaa32bab9aa79f29a9da988b28f69a9587288f9a8eff27dbda8bfb0eecc8e5b90eb988e2b50dd288dcad0d9ec8d9a925da99fce725a6d9f9e30cb7c8d3a12701d98f15f40302008947c4dc8ea13ba7e6cafd22edfbc4b516d18681916ec78fe4dd62aa9aa1b949f0af9af13dd3b9d7cd27c5a1ddd51ba8ac9ab102eec193e9018bd8a184c54ec7d5b49142aadff0ed29f0f4eaa51dd3ffa7816288ef9faf55ebf9dc8b3db28ed5c3319599929f01898ba2f5eb7ceeadb2c764b4c2abff5897cce8db4289b4eee335ecbfabbf1db2d4a4f71195dee1d3698be8c59f5ceef381fb44b587fbb3389892b88f028ac08dcb018af49ffea772bab4f7df669dbfb4bb298cf3e4871ceffea0e304b6939a9b018d9ff38af77791db90ff6af4e5cddb52bafac793469e8583ef098db9b3bb0191f799a49779bdae9dcf6da0b8daab1cced39ed910b1dddbb5018cfec888ed0180e1d2c5c943d186f59537b491b1f11efaa6aba912ddb0e8850191d5eea28d0185b8f8dee96cff8dd8a160e29894fd23d1ccc4c917b4d781a5019481c1aedd0187e4cbebb93792e6afe72af5f0ecc312bc85e5fb069f90a2d75e959a86a351f8a4c2ff39beb9bcb72da1c3f99371d6b3f1c165b9beae9d4cffd3a7d540e2dde4b1018597cddcdf78fad899bb28a8f2dde94f01d09d15ea03020089030303030baf00240101142001050101030400030303030700130101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block21 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨193,1,true⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 4703 0x7a8efceec30186a6d3e7d7019ed681d9ff0bb490f99348aac3d6f754c29ad08b6cf1c8c2b379899fbbc701849b9981df0190b2effaf309a8d6939b15c0ad8caf52b6dfea935eceb6e3a776fde4d5cf018395bbcee339c4c39ead45dc9a97c15e8bc889e96aa39f82fd07e08a86e113f7e0fff52ca78ef29d38bee5ebb143d0dfb1c94fe8b6aadd6897e49d8574afbb969911eca699fd1e83fd939136b3ab85b942cb81fecd57e997d8816480eed1957cb09cc3bd0188c7f3bcd12684dec0b5329cb5b9c94acbe3abf156e3baa58561f5b3eb9d6e8d8ae4b10186bcb8d6d90192d48fcfed3090fad3d13ca8d1cce554d7ffbf8d60efd6b8a1179ede87eb23b6b580ff3be5e2f3a747fdb9ecbb0184f3ecca9f01918bc3c3b30a81a9dbdb169980d4ef21aafa9b872dc2d1949b45f1ff86c35289d5ffd7018f8088ddbb019b97dfd6cf148dc5eef720a59ce88b768dec91d50182a5c38ae9019ad4f0fd9107b3809ca544a9b2fa8950c189f39d68f0b7e5c575888eded92bb796aea337ceeda7b74ffe9b99df5c95f292f312c4f9e2bd1edcd0dbd174c5a0859b4f01a99c158d030200890fa7fd87d13d89dd93ed0198cd9daca52484c9a1c166c2f5c7cd0194a4d5d3e94dbde1d5a17b9fc1e1bd72ceb2b0c501a0b092bce159c99ebe990187aafecab527bef6d9c155a0d6e5dd0eb9e2e7953c9bc2f3b101f798edff2fd8f8fa9b018b9cb992d316d3e587ef599291adfb0186f3f1ba97408cfdbbcf6deeddc7eb659dce96f30192ffaea38f4c98baa4c779fa9ab0e31a8e92bfef47eff2cc8b0188fecdc32eeaded9df0189c084d1db14f7b0c6f770baf0dfaf019e9cd0ebcb3eb0c8fad76c92a986f325abb588ab538d9594c74abc85e3cf789de5efeb31b6f1f1a35f98d1fdbf01a1d6fea3cb2d8eaa98e70188d1eab19f148996a6bb7c8fa0b88907c6ccada5638a8cc5dd0190ebecd1f930ffe4e1855ee1c4eda117fad0eed945dcb0faf53d8ba1c9fd6aed81d69924868dd7d151e7ede3ed0194a69a89f91fddc5ff957ba18697cd06d8b28ce96edebc9eb7019cc09caad355d9a8ac8b0183bb88b8a723cf80c7b351b0e0d3cf0ac9ecd58738abcce1a301a0b1d6f2f12be982e88d0187acc380c512e3eef5e17ae9f987af06a1a4fccb6ea7af8e994f01a1b514f5030200891f89d48b870ecd81d48325aee3abfb14f290f4f731f981ede321bcafb6df438ac8d727e1bed7d303d5d299912af486a88d09fae1ba85319995c98116c4fffbed0688adc4e91cea8f9ce10cadbce5dd04c8d4fba52be7898aa10aede49c99328c98ab9517b882de8106fbb0a6fd1ddd91fef50da0bfc7f120efd9cfaf10b38798ab2794e8f0a316d896b99f33df87b28b23a2b4fb8702a9908cff29c7c49bfb05bbd7ddb92cda8becb50be0e6fead32ff9b8da90ef3aecee73691e2dde31285f69fa127019bef14ce0891000710c00189e4c09d1889dba8b128dfc8fdd914dfbfe5ed228b91f8d10e8b88e0e51ee0f6b68d0ae0ed9ea11d8be8d4eb098bdfbcff19e1cd92a705e1c3fabb138d968d9f37e38cfab30fe2facadb34b8f1b7ef37e5f1838723e5e7eb9b34bbd5c0c320bbcca8d72de79ebbbb19e795a3cf2abd82f8f716bcf9e18b28e7f597d514e7ebffe925bdd9d59111bdd0bda51ee9a2d0890ae999b89d1bbf878dc507befdf5d919e9f9aca305e9f094b716bfdde9df02bfd4d1f314ead088bd6ac6f0d11395c2a79b270194f914b801c7000a12a5010187c8e3c7933ea4cddfe7629ccdd38f18f8b7ebe317c4a1eb870184e0b7c5db01a8d8b7b9835fb4a1d1d701a4bbf5b6ef5b97dfcfc37f8fdfc2eb35ebc9dbbf34b7b3dae301a1d3c9b5b70f8b9de6df7ca7b3c1b357d5a8cddd0eb192e6b132a992d9d9019fc5a8b4ad019e9192b3d154ecfccca578e4fcbfcd2fc0e6d8a174c8babdb92ba4a4d68d4f9ca4c9b505f88ee28904c3f8e1ad71e08ebc810195d88eafa94cb3f8c7fd01aeaede9cf1658ac8b5c5018982c8a8ed3fdeb2c1c13eaa9cc0e501abc6b29bb918fe86cce101869a9ca7b514e1c4cacd0181fddaa5a101a5f5da98c95cd1c4b19d5b9daeb0c111f998c99535f198bcbd01a38dae97917ebba3a3bb35978dbc8f598f8dafb70feaf7c88b0eb6e1c7af7bd2f7a283019fcaf795ab56a6e1adff019baeb59397528a9fabeb76829f9f932cde89b7e72ba9f3b78b0198c68991df05fdddc3877399f39ddb4ec7e8aa8505a3d2c2d9299bd2b6810196b7e890d5019583d28ff94bdfbca8cd6fd7bc9bf526b3a6b4c901e19bc0f36efdb19bc70192f5b18eef49d19ba7c324ff90b3ed01929ba68ec16dc99b9aeb4f01828513dc030200891bdba3dd832cd18cd2ef10fffefec721f5e7f4b339869581cf0cbf9eb7bb2eaaf0a39301e3f9d8ff28fd9df3f539f386e9e11ea1f995b92f97e28ba508ebafd8c119e198cead3bcceaba850f85f3eff10684b2e1d916fa9bd7c538e5edc39d0c9ef6f98923afa486a534a58cfc9118d3ffa7e929c9e89dd513a6acf8cb249c95eeb708cb889a8f19c0f18ffb30d19e9d97048aa7d38325f5f9bedb36ebe2b4c720c8a78fbd31be9085a915ed82b18126e2eba6ed10bfb081e321b598f7cf0b91ddd2c5277ed913cf030200891dfefcb8990ec7bf939d2e909dc8a51ed8e0a3a90ffb86e9bd43c9c4c1208ca7f9c910d4ead4cd2894f8c1cf18ddbb9cd338a699d1db28eedcacdf1a9182f2f30ad9c5cdf72aa2a482ff1aeae6de833cc0f0d4bb2d89b3afbf0e9ab8e5c73d9ad4bfcb2ebcfb85df1f85bde0e316c396eb2f96def0ef089f93def1379fafb8f518b0b4eefd08f8f7ca8138d2f78f95299bb9ea990aacbfa0a139acdafaa512b58fe8a702fdd2c3ab22c6b0f8b3138ef3d3b72acf81c0b91b97c49bbd32d7d288bf277a9d13bc0302008930f9c3a8e57ec89d88b15ad2dfcec901a8a1b9ae9501ae85989a913cc18180dd18cbc3c6f5669a9da6c129f6e08ae977c5b9eab553cffcb0cd01a19ed6909901a782b4fc9535be9de2e111c8e0a8f95f97ba88c50185fee6f8ab14bacfdef701afd8839e8f3e93ec84db43f7caf0d70191c6a4d0a36dd0e796bb01bb9fc0f6877efc83daaf0db7ecc0fb01a8d5a08093379188e6df3cf4e7d2db018ac3c1b2a766ce83f8bf01b49cddd88b70f6bd9eb701bec596fe83019acfd9c49b298bc2aae72eefa196e37cbdfaf6af58c8bdbcc701a697979c9369f3da80bb01b7c2b3e0870193ccf6a69f2288df8ceb27ecbdf8e775bb97d8b351c5da9ecb019f94b3fe9706e8eff4fd54b7c9d4c930c28c9ae17e90e5faad0183f4c4e6a912b0adccf501adcde18c8d3c89c9f2d901bef8fdd0814db4e6b6cd29bfa8fce5778e82dcb17cf1e1c8ad0badcaaef901a6cafdee913586e6d4dd5bee93c4c301a9bceda48f0185c7afeaa7148398d0f319e6f7bcef67b5d19cbb43c093e2d301918eedc29f01b7f69ab28546b28398d122bcc5dee9708b9fbeb50196f2ccae9b25aeb594e74c95e284cd4f76c913a209eb000504fd01cd97d9ad18bfd1f98101f6fabba916e9b4dafd3ef88bfca113bcfa9ef53da1eede9d11e6dd80f11c9ffa90db3192b4b0af1ac9dcf2d72fbc9792ab179da2b6cf2c8fdcd6a315c78598cb2ab9bfb89f0d97f382b7228aada28b0bc1d5e4b320b490848708959ba8ab1d87d5c7ff06befe8aa71bb1b8a9fb25ead5b9e53add8fd9b92494b89be13986f2bbb520e7fddfd935dab7ffad1f91e0c1d534849ae1a93ebdb7f1931382a693e73ce79ad38f11ac88f5e31be5a685cd30d7e0a5a13b90fdb58b27738b139603020089018baec2e2c93fefb59a856de5e3fbfd22a6d6b3b932d4a6aee501ac89e2d9a1158bc7c899018ec183f2d54694b7ba9d01bfc9f3e4d928cbd8d3d101a28194fe8d01b2aee4f9b966efd7b0f50194e68692ed49a6f8caa923c7b1e687019cfcee90c305fed2ffbb7fb48fa9f7018fe1dfa5a344a2d1dcdf729980bed726d9f2f69301a3a1f0b0db57e2e2e8970185d991ca8f3a9a8481cb4ac7d3fcf701c3fd90a7b32cfef596ab01a6b4b1c0e718edd9e0830192a3968abf01c099c4ecb774dab7a3f3018588879f9f39c8f9d6db67bfa8b8d31c809af08f0198c898aad74d898ae2937affb9c48b2fc0abfbc73fedfbf6f301b9a3b8a1af22a59d90a7019bdad9bae375fb92d6c12abc858dfd58b2b3eff50cf3a6a7b11da0f6a2dd0196d6b2cd9901c4cce1af91798dd3e6cd30e187ae9501aa96c3d8d11398a8c7c9018ccde4f285019cfbb4edb151bca7a4ed7fb2d686e533f3c8bea10e9481d9ff0187c9be84bb01b5bfece6b36a80df9def7aaeaf999b2eefa1d0d75ce5d0b2cf11a6c2ea8b01b0bbc5f8e964fcb8b0a50192f2e7929d47b3d9c9d921d492e5b7019b89cf8ff375aa88abd14f6e9312fe04f8000603b3012c83caa2cd7ee8a0e2f959dbaaf6d101acc081b6fd01b58aec9ed93d999ff285188caa85dd6af180c68931eceabcf10184d1c0fd9d5fc4cb90f501b2a9a1d1a101baf48cb8fd4382c08ca91df5caa08170daa0e0ad019a8ccc80c3229affd3ef01c7e4acd4c74ff2e0a7f358bdcb8fcf01aba2a1cffb018695abe3d30ea3dfb6ff019ff5ec9ae728849fee9302f7aa81eb55dc80c2975ea6eba9f301b18bc1ea9f018bfecbfdf7148cffd1a301abc8accfaf33d6e0a2db0ec9eab6b361aec0f6df69f9abdebb01bcde829ee70197d18cb2bf1fdfc085eb01b1b1cce9d339c080bcff14b38ad0d76797e191836fe2cbf8df01c2c7a2b98b019dbaaccce325c8e0a08f4efb8bc0a501a1dfe280d17cd2ec94a904e19fe7d50dac8acfb16090e18fdd3b83eba3b5018de8c1e3e154e4abdac901a7c9829af50182bc8caecd0acac081f91395aae9d565fa81aa8140ed8bbdd90193d1e1fe8501bd848d9e9b4592c0f1c72085cb859f72eaa1c5cb7bb58cada703c3c080d301a98ced81ab319ba0d4d75acdcbf4ed01adb2a2b5990188a5acc8f110b3e09c9d39e68bbcb3018ccae1fcdf01b5fd8d9cf54f688312db03ad000501d1010508c50137b5f3f5a7248ef68fa344cb98f99b31a49b939717ebc4cb8304c4c6e4ff2580e9cef711d9ebe8f32bcbbc90f118a4beaaed38e0e194e525b9e3aee10c818ce6cd3fe4adb6c91996b1eac105efb484bd13f6ccc8854fcee281218bf1cbf90de4f3e5f53bb6bbd3e1288fbdeddd01c1c2a1d535a4e2f1d1088c94e3cf3befb5b3cb15a1b9e7c301fabc81bf2fcc83efab1ca58689a73ce1a8f39f29baab8d9b43abfbb5993084fdcf9509b782838d3d9aa2d3891081d4c58743e4f5958316cca78781275ef3129f01c7000603be0101b9c381849901c8c38be7950ac7f3d28d19c7feb58964c8b4a3f573c8bf86f10191c8d4cce901a0c8dfafe50196cec8bead01a5ced3a1a901c3cee8e7a101d2cef3ca9d41d3fbde8950d486c1856ed49c86fd7dd4a6e9f9018594ac9bb7019494b6feb301b294ccc4ab01c194d7a7a73099dfbb933f99ea9e8f5d99ffe4876c9a8ac783629ff3d5cb719ffeb8c7018fa093febf019ea09ee1bb0da5a6f5a71ca5b1d8a33aa5c79e9b49a5d281971cb782c9f32bb78dacef49b7a2f2e758b7add5e301a3b7e3c4cf01b2b7eea7cb01d0b883edc303bce0f5bf01d5bdf7df8708c2d4e78326c2eaacfb35c2f58ff70180c3aafee3018fc3b5e1df01adc3cba7d701bcc3d68ad301c483dbbc9101d383e69f8d1588ce8a852488d8ed816f898edbed7e8999bee9019c89af84e101ab89b9e7dd01a18fa2f6a501b08fadd9a101ce8fc39f990194a0a7954c94d696815b94e0f8fd7994f6bef501889581a1f1018fd586d3af019ed591b6ab01bcd5a6fca301cbd5b1df9f3adab9f38b49dac4d68767dada9bff76dae4fefb7e9aeab0b9018d9af593b501ab9b8ad9ad01ba9b95bca901c1db9aede701d0dba5d0e301d89bab82a14f59cc11fb03b8000603b7014298b3bf8f05bdcfdcf36af4a2b0bb2e99bece9f01bcac8093937fd19cb0f7069bd4ecbf01a8ad8ba2a301d1e6ffa39b01958c9bc0ff1bd6d3fcc701bde88ab2ab6d8eb1df9f30b3cdfd830195eaa0d0cb598fbceeaf01aa989889a16dbdb4a78501d2f486facd019699a398b145bfcac5a508e4e6e3896e9bb9b6d131c0d5d4b55afac9d5ad1e9fe5f3910183d6b8c6d946fbd4e4bd01d58e96a9b10198b3b2c7951efdeb82dd01c18fa1b8c1019babc785c55ed0e3a3a901c487b5f6f10187acd294d536d2f9c1c901d8e4aff7ad5faee8b2f522d484d0d94c8df8d1d10fb394efb574e9e7c2fd388f83e0e101c6a1c5a5d50189c6e1c3b9109199ff8101b2a2d0b4e524bf91b7d701c6d0c7edbb4d9b80a98310c09cc6e7019ed2de8bdb61f7faa9bf01c7aeccfd87018ad3e99aeb01b48ddd9be377b2f9b9c701dce9cc8d8f01a08ee8aaf34fb58fd7e712daabf5cb7890fec9933bb69ae6f7018cbef681e94fe4929fcd01b59ae4f39578c08190f927e6a8bded01c9f7def3d150c297af9913e7b3ccfd64f08ee7ef2895ab85d3018dcbfdd99b50f199f6ff01a1f9f591f1659f91afd501b6a7eccac74f57a611ec03020089030303030303ba00580101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block22 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block21 (.nil))
      39 2757 0x3033ef517df0082030342d4168500824c81fce7ef329199f88b06acf4c5c8c3069383e2d8df0591cff4a9eb04f7df91ba8704c3fdcbdabf04aa8ce8eadb0185f1fedae96c819beb85389fd68bbd1eaef39bd905cbbff69ce505b1cf93ad8104fdedcdcdb904e3fceaddd501f9d282c0dd01dfe19fd0f901abffd9f1b101928ef781cd10db88d2d906a5af9792f505f1cdd1b3ad05d7dceec3c902b3c284b3d70299d1a1c3f301e5efdbe4ab01cbfef8f4c74acb8ac5d330daa7d5ef06abbdd3a6a70691ccf0b6c302edb286a6d102d3c1a3b6ed029fdfddd7a50285eefae7c10590998287cf04f6a89f97eb01d28db587f92758d41ab701f7000613c101030300000303040003030303209bd5f50102c7dc18eb030318000601d10115a9add2fd1dc9c6f49104e391a1b90d83aac2cd0cfdc0d3b1159dd9f4c525de8cb6ed04d7bdc3811dbafe9e8b25db97bf9f0cf4e1ecc71594fb8ddb158f919ebf1dafaabfd304c8f4ecfb0ce98e8e8f04b7b79fa70cd7d0c0bb1d988382e325b89ca3f725b2b2b4db04abe3c0ef14ec9683971d8cafa4ab0cc987eab514e9a18bc925a9d3cdf104a384da85049d9aeae90cbdb48bfd1cfde6cea5259dffefb914dad8b5c31cfaf1d6d70494bc83ff0cb4d5a593259896809d0491c78cb11cf587e7bb270297a217fa01c900080b960166e1eda0cf5ac5fae0b3428e95dffb35f2a39fdf7bb7f1d6d36f9bff96b756e49a95ff4ac8a7d5e32292efcadb15f6fd8abf018090a3828773f4b0c1eb36e8f480df2acd81c0c312959cc08b05f9a9ffef0182bcbbd7e176a0c997c55de8e4978d51ccf1d6f114c1b595e508a5c2d5c972bee8cd9166a2f68cf53dedbe81ed31d1cbc1d11999e6c1990cfdf480fd52c3c2b7f146a7cff7d52defeaf79d21d3f8b78137a0cdce852b84db8de912ccf68db106b183cd954bf6d284893fdadfc3ed27a2fac3b51b8788839975a2daf0916986e8aff550cf83afbd44b390efa107a7d4ae957ddcece5f965a587e5c1598995a5a552fb9c859746dfa9c4fb2ea7c4c4c3228bd284a767d1a0bb9b5bb5adfaff42fdc8fac736e1d6baab0eac9eafa30290abef876ca9d1e6cf608ddfa6b32382a2e5a716e6b0a58b0180ffd69cd374e3e3dcb76ed5eabca962b9f7fc8d4a8292fbd53de6a0bbb95ae3faad778ffcb2915ed897b1d952bca4f1bd4caeabd1af4092b9919327dad490db1bbee1d0bf15b0e8b0b10994f5f0950386fcd0874f01fbba17a90302008951a1899edd08c0b594c9018282fbeaa139a2a7e08d5e84e9cca915a495c29509a4e4e2ed4686888dd977ccaaa7c12eebd69dad22eca5be855fcdc8e8f10184b08ad58d3bcfb6caf92fd085ebd16cb1a996bd4880ff91b30184e2a2bc9f78e2f1dcf730829dd2e354e4dfbeff0c848bb4eb04dad5c33ce5fe80af6eaca09a9725cbcc908319cc9bb0db56adbedbc77b9080c7e332afacbdcf26affbdea763919f899335c0eaf6df72a28ea1cb66a2ddc2a31dc289b88f42a4cba4ab7f85eecf977386bdefef2aa5e9e5db5bec8bffc3138bb7f5af078c87968743edaac0f368cfecad8f1fef98a2fb13efe7c3d350d18aeebf2ca0e0e9b569828494a15d82d3b4f914a1ffaae53984c1978175e5e4c1ed69e6b3e2c52185dfd8b152cc81f29909ebade8850183adf4bddd3acda0b3c95fafe29fe516cf8e95d10acfddb6a947b180e1952380d6dc8b5fe1fa86f753e2c9a7cf0b81f59dbb2fe4b789d76cc5dab4c360c6a9d59b17e5d5cb8778f7a2fafd3096cef0e924979e91c160f8c1bcad3cc897b7a379a9bae28f54f990dd854f01f2c117890302008906da8bb28522f6aa81b90189cafea11da5e9cdd522fb98a7d91284e8e68d1daad7f3f50cb4a8b2a903f990d1c32095afa0f72bbb9eaedf1ac4eeed93209a9dc7970fa3ee85cb1ac9dd93b309d3add1e72bc9e9a1bf1ad3b9dff325f9a8eddb1582f9ac8f1ad8a8869309e1f8c4c71587e7d2af0491b890e328e8eec0fd17f2beffb12398ae8d9912a1fecbcd17f7ada5d10780fde48512a6ecf1ed01b0bdb0a12687f3e0bb1591c49eef20b7b3acd70fc183eb8b0785ec8aa523a28ad9d91ae6f2f8f32701edaf16f40302008920b6b2fbf33eacf3d5c77a99f588ef0fddd1f0c31cfbb1bee73af1f298bb76def3cbe30ca2d0b3b71685aec4cf33fbef9ea36fe8f0d1cb05accdb99f12caad87c330c0ede1976cadef94bf01f1cbfc9310ececa8fd2ee3ad82d16ad0aeb5f9148b9dcd0db1eaebf12ba8abc5c56795acf8ed01858bedd2c106bbe7f1d924b2a8cbad609fa9fed57e95ead8a90380e6b4cd20f7a78ea15ce4a8c1c97adae99b9d7a8cc2f5910fd09fdce54bbda1908d69b3e1e9e176d1c1b8850c959e9fd948829fd38165f8e0acd56fdbbebded059f9ba5c1418c9cd8e95f82ddb2bd6ca0bd80e101e499e8b53dd19b9bdd5bc7dbf5b16ac2fca29b06d989ef3bf3dabd9759ea9b96eb6787fae58f0184febbbee338b8d9808b56af99d9df6091f7eaf77e88b8c4cb31c2d685f34fb996dfc75cd6f6adeb7acdb787bf2e87d4c8e74bfe95a2bb5af9b5cfa578eff6a8f92caa93eaa14aa0d4c3f557beb4929975b4f4ebed28ef92ad9546e5d386e955e0f3b3d373d7b48da72791d1cecf458892a8a35483b2d58d71f9f3aee10180f593dbcb4f01e3d216e9030200890303030327e1cdb8eb2bd089d7f701b3d4ca8f05a290e99b18cabe84d71cb8faa3e32495f2e1fb2884af818729fbcd90cd2dea89afd903cdd4a1f107bc90c0fd1ae4bddcb91ed2f9fbc526aff2b9dd2a9eaed8e92eafccc09124db939d0881d3d1b50bf08ff0c11f98bd8bfd2386f9ab892ae3f1e9a12ed2ae88ad30c9cc97f302bedaeaff0a9bd3a9970e8a8fc8a321b2bce3df25a0f982eb2cfdf1c18330ecade08f6a9ea3d504d8dac2e10cb5d380f910a48fa085129badafcb1689e9ced7188187de9d2701c1f515e3030200893d91d0e2a901838bd6d2e57898e090dd27abe3de9957bffccac506d38098810192c78bf8f941da8fc6b5018c9cd49afd3bafd7e8b930bce1a6b176b6e796ed0fe3fde09955de83d0d54aeb8d8ecd0190e592ff891cfb93d4a762f599c4e35882a382db0795a6d09737a9bfbcc37da3c5acff72b0ceeaf721c3d2b8b36c86978cfb1b999adab710a6a498af56a0aa88eb0186b4c2f59735c7c6c2d32ad4d080cb70ced5f18773b59bdba322c89fa8df17d5a8e6d75dcfaed793018de3c7c3bf3cf6cb90fb3283d4cef377fddabfaf2bd99cf0f771d3a2e1b366e0ac9fab15f3afece74687c8d993018c81cec9cf01818ed887c730a1dbd583539edecda102b1e29add018ea5edfbd53db8f1c9916dcd8ab5bd1ce08e82f911ed97c0f157e79db1ad0bc2dfe2f551bce5d3b146c9ef91a9018cc3f581e525f18bcb916beb91bbcd60f89af9c5108b9ec7813388a1bf9f7982a7afdb6e8fb0edd31da2b4bb8f4db6cda7bb0193b0d397f70188bddcd5ef37d0e0a3ab5acde39bc909e0e6e9850195d4f2c9fd44e7f697b967e4f98fd716f7fcdd9339f4ffd5b14f01be9f15da030200891dc7c7e2c1128ec6c7e52e90eb9dad22d7ea82d11caf8b888510f689eda92cf8aec2f121bfada8951be2ecdae710a9ebc08b2cac9095d320f38efaf71acab080ab0f91aee5cf2b93d3bb971fdad2a0bb1899b6cbb30ce0b5b0d728e2da869f1da9d8ebc31780f9f0f70bc7f8d69b27ca9dabe31c919c918716b4dbc3d90afbdaa8fd26fdfefec51bc4fde3e9159c9ee99d09e39dcec125e5c2a4891aacc189ad14d080bbff0996ffa1a32599a3f6eb19e0a2dc8f1483e28ee108cae0f48502eea0a6d72701b3f315c80302008911d0004b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block23 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block22 (.cons rankNinePacked7V6component_105Block20 (.cons rankNinePacked7V6component_105Block19 (.nil))))
      38 2364 0x3030303060002eecef1acd9059a9ceb88dd03a9dba580e505d5a99edce9049ff48ca8fd03e4ccc58104db80bffd893ef180998d04f8c6d9e78f5cb79a839305b3d38dbb9b0197c3cdd79f06a9ebf4e3b3028ddcb4ffb71d9aeef7bf02c8e8e8d3c302c4d8f19bfb04f0a6eaf7ff02ffe5a4f08705abb39ecc8b03f5fe8c989f06a1cc85f4a304b18abfecab14fb8088af04ced0d9d6b132c199f2b50589dd8daabd6dcdcdc6c105fff5f4d2d501e3e6b4eed906bb82a8a6e1029ef2e8c2e510eb88d0e702bcb982aceb4bf7bca4f302f7c5b680f769bdd68ef903958bcfeafd018783eff8ff2762f71a8401eb000610c4010303000003030400030303031bc4fca30102bdeb18bb030318000601d10117add980db1fa2a2cfa704c18cb8bf0cb5d6878b09b29cdc8711a6e6aad3218ff9c7eb2984c396b717d9d3a3dd1fce9cf2a904ed86dbc10ce1d0aa8d09de96ff8911d2e0cdd521bbf3eaed29b0bdb9b918b1c7e9e120a691b8ad05c4fba1c50db9c4f0910ab68bc58d12aad593d92293e8b0f12a88b1ffbd18ddc28ce320d28bdbaf05f0f5c4c70de5bf93930ae285e88f12d6cfb6db22bfe2d3f32ab4aca2bf1989bcafe520fe85feb1069cefe7c90e91b9b69527b0f2f7bb04db9392871dfaccd3ad27028eed17cb01c9000809e40175eddbcdf923fd8bf1f506f28a99ed3bd7d89de936a7a2f1d56b8cf0f5d14e81ef9dc90182e7bda1c53df0cf998d72d69d9d8955cb9bc58103dacbe8fd018580b49ce9338fe4c0e51684e2e8dd4aeab0ecd9659d97eed713acc892d37cf7e49acb2b8794bec725d6df92b35abcad96af3db1abbea77296f9c2a32da08bb9eb6285d9bde744fad7e5df79e0a5e9db74aff0bdc722bfa0e1c305b49f89bb3a99ed8db743fc90b09378e1deb48f5bd6dcdc8709e68d808304b5d7d3ef399ba5d7eb1c90a3ffe350f5f283df0bff83fba740e4d1ffa323d9d0a79b58bf9eab97538ee8ff83019e99a2ff6ae9b5aaf718f8e5cef333abccd0f168919ad4ed4b8698fce57febe780e17abbb1d4cd28cae1f8c90bbfe0a0c140a5aea4bd018284ddfc8530948ea08113898cc7f947eedacbf542bea59fe177a3f3a3dd5a98f1cbd508a8a1efd122db88f1cf57c0d6f5cb3ab5d59dc36f9ba3a1bf69eaedf5ab17fa9e99a70181c5baa19f2fd4eac59b4a87d1c7997eed9fcb9561e29df38d0ff1ce97892aa4b599875f8a839d8379bcea9f814f01f3f016fc0302008934bfcca9fb31a8e895af2afb9fec9727e4bbd7cb17f2c6f0cf14dbe2dc830eae9ab2eb0b97b69e9f68aafab1f76594969dab5ee6cdf4935bcfe9dfc74bddf4f8cb48c790e3ff4299c8bae73f82e4a69b0182a0d1b5f57f89eda1a978dca4f89175c5c0e3c565d3cbfcc962bce7e7fd5c8f9fbee558f8bbaa992cb9c189f129a2dcf5a522f594cc8d1fdeb0b7c10fecbbd0c50cd5d7bbf906a88f92e10391aafe950abddee5e907a6fad19d79b2a8850187b58cc7b977c397e0bd74acb3cbf16dfeeba2d96ae8878e8d3ea98cede53b92a8d99934e4e0b08131cdfc9bb521dc87b4b91ec5a39fed1897daf6d51580f6e289589ee3f1e35587ffdd974edab7b3ff4bc3d39fb33bd1deb8b738bafaa3eb328db1fad32ef6cde68702b7d3c5df0188f3ade5930182c5e5bbfb7faf81a7af6fbd8cc0b36ca6a8abe765f8e082cf62e1fbee831cadaac9dd1996c6b59112e8fe8bf90fd299f7ad0189b2e3c4b101869bffafe57feeb786cd7cd7d2f28136a381cddb338c9db98f2cded58ff729c7f0fbab6ce5de8b8569cef9f6b9239aa8d2934f01eb9916dc0302008917bc928db50101e69b16c70303008973b9bcdab51ecfeb8dc101cba6fbd939b0b4b6e5378cb9cea16ef1c789ad51ed82f7c50189d290b2d14b8192bdf90182e69ff98565e1dbe79d10f88a9aa90ed48fb1e546b99cecf129b4d8db896199e696957d8cacf3db28a2dba6e70b9e9794ff4383a4d08b40dfa9e7c778c4b7a2d35bbff390eb06d6a1c3f754d482d79f018cb99092ab6fb4cc80c31acafab3cf18a6ffcb8b508c8d86973387c8f4af6aecd6afbb03e3ae9ea73bc8bbd9b31ec3f7c7cb56a98582d754858a9a93018bea97d59f6ee5d3c3b719fc81f6c367f9e389eb139091bcf70182daacb38f2df0dae69b2bccdffdd763b1edb8e346ada9a6fb7e92b6e2870db69eb7cd459babf2d92896e7e0f15ffbf59bfd5dd7fab3b908eea8e6c578b8c3dcdd23cef28fe971ccd3a3911ce381d69d018cad9cccb537c3caffc1359fd096fd6d84ddd289508099c0a10187e5a6fbad17898ed0f34eee9c8bff31e9d7fa9769cee5b5a367aaeaccdf12c198ffeb01828bb3f6832da1e2a98f4994a986d50180f9b6c1e163f4f2aff90f8ba0e3852afde7c0cb62e2f4fbd77ed5bbd99d4f01dce416bd0302008903030303028fb0e1fd12bff4e89133a0fcf4b91092b5cacd2ec5feb9b10bb7b78fc52c98bf9bed0989f7f28111a299f58b21d2ddfb9f0ef4dad7c71fa59edddb0a99dc9cbf1acaa0a2d307ec9cfefb189ce1858f2fc7ec9ba70cb9a4f1bb2d9aacfde30a8be5d3f728bfaec2db05b0e798ef2691efa5970383a7fbab0b9bc9feb51bcc8e84c908ee8ae0f1199ecee78504938ca5e914c3d0abfd01e5cd88a51296918eb91aaeb391c32adef797d71880f3f3ff28b1b7fa9330c9d9fd9d0dbb92d3b115d3b4d6bb2701bc8815b8030200890588d6c2cf0182fae0fab347e6f191fb2a9cf99ddf31e7a484d3149dac90b774c5bed3ff56fbc6dfe3018ba4bf88db6ddac794bf32c6d7ac8714fcdfb7eb1cc78a9edf019ab994d6c35fa5a4ee8b41dbacf9ef0180d4b295e1638abaa1c527f6cab98d0aacd2c4f111f6fdabe5018fe987e3c954d597fb91378ba086f56bb498afed4deaa0bbd112d6b0d3990190c8bb8afd019892e5f1f17ac8edfdd53fb4fe959d21eb86a18140f3e4e48523a9ecefe90183d1ffb3b1668887bf956dd2b2a6895088bab1ed14f4cac9b50192e6d581992bd3cafe910e89d389f56eb1e5cdbd50e7edd9a158b298c0953ae8a0cbf9019b90b38fc17dc6bb9ba52183be8b9703b9c696fb63e1d8dac34697e0e6a74de28bcd9b309893d8ff0190c0a69cc772f6aea8ab0be3a4a5a30189d5aedd874ec1bef4cf30f7c780b338c1f1e7a71af7f9f38b7ba08cb6d35dd694c2b7019397b2a97f85a1ea8d43f1b281d526a7ba8db92df1e4f4ad10a7ed809170cfffc3d9538687cfbd0191ff8cebaf74b594f79339a1a58edb1bd7ad9abf5ad0b2b6b13d86bac2957bffbfde874f01b8c115b0030200890ed300490101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_105Block24 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨163,1,true⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 4426 0xea197f4ff2493c18ddb2083f3e5930681fda3ef13d58bebbb29c7b5849725b7e7dbcf0bb5f19aab16af85e6d92ca1aeffb52891e1d6ed0e8feb95c91be2f9dd9501e1839bf12dc5d5cda913c3df8c8526cae1ca8d0cc8eb88e908b99de0a11eabc6f8fd2bfed5c0c911fcdeffa50ded91d6dd23dfbaefb92ed8cfbbe714d6d8fac310c78bd1fb26b9b4ead70498a3d8a31a8accf0ff15faffc8b72beda8e19306f29dd3c11ce4c6ec9d18d4f9c3d52ec7a2dcb109cc97cedf1fbec0e7bb2ab7d5b3e92701b0ae169e01c9000a12870139ba96c49120f396e9ad018a898cd7e571c28cfd8101918383db8d78bc8480a947ae84cae12ee784effd0bccf3c185018da9e98aa15c9be9d4d943d4e9f9f56395e0d8814acee0fd9d19c0e1c7d579e1ecf1018efa97a3bf76b397c8db45a59893932cde98b8af4c9f8f96bb33d88fbbd702ca90868f0184a785cfab618cf4a0b348c5f4c5cf17b7f59087019994ead9a31eb1ec93af05eaecb8cb6f80e2a78356b9e2cc9f05b2ae9a9b01878fa3e3b75681a4adef3dbaa4d38b5cfb9bb19744b49bd6b313a69ca0eb01958391ea8771e980bb8f59a280e0ab289481aae30fcd81cfff2f8df8ae8b16c6f8d3a77fdceec1df6795eee6fb5af2aef9c942abaf9ee5119dafe99d0192faa5b2b91897a6ecc50199f49cb5e168e69d8099509f9da5b52d858bf6bd14be8c9bd97dd4828a91658d82afad0184cdf98db96c86f9b2d53af8f9fd8d22b1faa2a9168ebab4f70197ebaffe9366ddb0c8cb4e96b0ede76dd7a7cbf35590a7f18f2482a8bbc70bbba8e0e30199bbde97b10180f4debccd4fe6df8785379fdfaca12afc9fbeef12b59fe48b0691dff6d94f0199fc15bb030200890e83b1a2e108c6c9b18531c8f0cdcd2c8c88dbf110dc81a3a50b9f99b1c925c9ce912ee4d8dcb52c86a4e3c726c9bcf1eb1bcfed8eb31693859cd72edef4e48b29a28cf2af1ea8bd8ef718ebd59d9b149de5932ed3acf3b723d9dd8fff1e9cf59ea302ecede5d731abfcf3fb26b2ad90c320f5c59ee71e9791a5f918daa9b49d0de0d9d0e508a3f1df8920efe1a6bd1bb2f9b4e110b9a9d1a90afcc1dfcd089e8de6df02e1a5f5832be3cd91cb26a6e59fef23c8b1a7811e8bc9b5a51bad95bcb72701968215ad04e900051792018981b0d33299bcb6ff30bab2c3d72fcaedca832b9d94e9df2aadcff08b28cec5fce327df81838f0cf5a78fa50c85e295d10aa6d8a2a909b793a8d50589bac8b10499f5cedd02baebdbb501cba6e1e12a95d0a8c929a68baef527c781bbcd26d7bcc1f922a9e3e1d521ba9ee8811fdb94f4d91eebcffb850481f6879b0392b18dc701b3a79a9f43e2a0cb30f9f8aea7308ab3b4d32eaba9c1ab2dbbe4c7d712d28ad3ed11e2c5da991083bbe6f10f93f6ed9d298e8be7b3289ec6eddf0db4ecf9f5270190dc15970302008947d2b5859743c0c8f6db3b9cf0d9e3378b84cba722b1e882fb1e9ffbf4bf15fca3d7c711eab7c98b79bbfa80c375aa8df2876d86b5d58f68f4c9c6d3549bacfea75089c0efeb47e5e8d2f343d3fcc4b70192b0dcbe99018e9ef0afdd0185fb9892e50181e9ac84a96d908fbbfd68fea3adc160dacb90c95cc8df828d22cef5b7c51ebd89a9891699b18c911287c4fdd5019ef9d4b7a9019ae7e8a8ed0192c4908bf5018eb2a3fdb90186a1ffae9d018290939fe179ecbb82e975dacef4ad6181b2ac815cefc69dc554cbee80cd50ba81f29116c098a7c912aeac998d0a8ad3fc9505f8e7edd90192eaf7a7ad018ed98b98f10186b5b2fbf90182a3c6edbd2fb4fae59f2ba38ed6e322ffb6b9eb1eedcaabaf0a94ade3830682c1d4c7019faa95b9cf019b98a9ab93619ebfe0cb5d8cd3d28f54e8fbb59750d78fa6db3bfdf2deaf37ec86cff32fc8aeb2fb2bb6c2a4bf7a93a29ea17681b68fe56dddddf2ed69cbf1e4b154f2d59c8550e0e98dc948bd90f0d144aba4e29501938884dbf7018ef698cdbb0186d2c0b0c30182c0d4a2872fd28899e92bc09c8bad7a9cfc858f4f018cb214fc030200892bb2ffddaf2b96f1cfcb2aded5b4832ac2c7a69f29b680e1ab2999f2d3c728e1d6b7ff28c5c8aa9b28b7c1a3a9289bb395c527e396f9fd27c788ec9926bac2a7a5269eb499c125e697fdf925ca89f09522c0c4af9d22a4b6a1b921ec9a85f121d08bf88d20c3c5b39920a7b7a5b51fef9b89ed1fd38cfc891fc585f5971fa8f7e7b31ef0dbcbeb1ed4cdbe871dc886f9931dabf8ebaf1cf3dccfe71cd7cec2831cc9c7bb911cadb9adad1bf59d91e51bd98f84811bcb87fd8f1baef9efab1ba0f2e8b9270188a314ef030200896ba09688e361fbf890f74fb3bca19f468f9ea9b317da88d2970eb5eadaab01a2a8aa80d30199848c88e71788e8faff0de4cb839301a1d78aa9bb0198b2ecb1cf69fdd6dab360d9b8e2c74e90fcf2ef44ecdefb830193b88dca8d018a93efd2a177cbb3e2c96ea795eadd3ff28093c136cde29bd52485a6abfd1ae188b4913fa0e0bca935fcc2c4bd23b486d4e51a8fe8dcf9019295ce9bdd0188f1b0a3f176a8f4b4996d84d6bcad3dad81b6e13488e3bef521c0a7cf9d189c89d7b10190a1ef96950186fdd19ea974b595aed16b90f7b6e5018fd0cfbefd0186acb1c79173e3f5d7b96abfd7dfcd3c8ac288b132e6a490c5209de8a0ed16f9caa98165c4f8f88b5ca0db809f49d89f90c740b48198db11feebc1bf08dacdc9d3019ccd8ceffb0193a8eef88f11adcbeaa70889adf2bb019bfbed98e30192d7cfa0f764a2b9c9db5afe9bd1ef48b5dfe2973f91c1eaab018ddcf0b9b50184b8d2c1c971f096d1f168cbf8da853a96e382e930f2c58afd1eaa899ba51585eba3b963d199f2c35aacfbfad747e4c08aff3ec0a29393018d8bd0e29d0183e7b2eab12bf7e6a3bb4f0182b514d409e6000603a90131ab8edb8f64c9a39ef31fdb81fcbb52f996c09f01a7e5b2e9932fd8fd82f7019695a68abf1e88f0a4a33e84e6b19b71a2faf4ff2cb4d9d2c75fd2ee96ab0994c0959f3cb2d4d98301a2eefde0cb2ae2c7faaf019a86f7b1a121fac1cb850188b6ead2cd10aab4ecb16596d195a50198b4e5d98953c6c4b6d10186e4d8fab501a6e0cf87ad2ed499a191019590c2a8d91d848cc2bd71f0a8ebb101a58ebdaf9560a09c8cdd0193beb0d0c114e9b489c54887c8cda90399a7aaf136b7bbeed5018ba3d897c91397a2b1ad79d3cbb8f501c795d2d921c38bdfd154e1a0a3b50ff2ff80fd439193c4e10197fdafedd51ff0fa87b90186ada38f810ea0eda8e57dc59cdfd705b8e6f9bb6bf5908183019f93a4c4e748d4f6c3db7bf38b87bf3784e9e5876aa2fea8eb018a9ef4b5e31292becfc778cee7d78f42b1f0f355aece99e70188cce2ddcb43dec1bb9376fcd5fef73af6bb8be96e94cfcfcd29a6aead955cc4c2f0f9068694efed39a4a9b3d1019fe0d2bb9927d49cd4fd0196f8cc8bef1eec96a5d30185a8bfad9b0d9c89c6ff7cc0b8fdf104b48397d573d8b2cec74f7b9614ae03a3000501d001050ee4012ae2caf1ed0cedfae3c10d908092e92ba6d5d0bd0df690a0e12c8ce5deb52caeeb8ddd0eba9affb13bcb98c49b1dd6c8b5ef1df8cde59703fdd6eb1ededdf38f6a8de4e3018c93948b1fa2e8d1df21918e9cf7039cbe8ecb03bec3bdf321d598fbc704a4d3cbeb22bba989bf22ddaeb8e704e8deaabb31f9dbefa514858be0f914a79190a132bde6cdf5158da19e9933a3f6dbed33c5fc8b9515d1abfce906d783f5d324edd9b3a7258fdee2cf079b8ed4a334ac8c998d16b7bc8ae107bd9483cb2770ae1301c500070d95010199dcf29cd305c999fda75194d98acf76fab8d1a379fddeccc7019fe3be939b31b5c5bac3579ba581973abfb7acaf60a596f38301abf0d680ab17dcfde0ff1ae0a3dca340c683a2f7018c91c2b09f01b1f7a1f6f30af0d9f49d30d6b9baf17ca1f8c89901a287d88eed01a58afe8a9110f7a5eae55cc2e4f88d0182a8c4bee165ccd6e9f9018bb2b6b0cd1d84bdd7f542ea9d9ec945edc399ed6bd3a2e0c101b79ee1ede9238b89cebd618b98efb10186f0f8b68518c2ffddad3ea8dfa48141ac859fa56791e4e5f901b2dda3f3a11ec9cbd3f501edddff8d27d3bdc5e1739efcd389019984dc99dd019c8882958107f4a9f5d553bfe982fd79a5c8c9d1018c98b8acfb01b1fe97f3cf43d09f9af769b5fee1cb6cb9a4dcef01929f84a3c323f18bcaeb49d6eb91bf2cfafdbcd752e0dd83ab019eac9c90d30a98c3f1a70d9be9eccb3381c9b39f7ecd88c0c701a4b2e8879b01b7a5d7eac52391ffcb996eddbed8c10194c39e9f950197c6c49ab903b2ebfb8d4efeab88b574e48acf890187d6fab2b301adbcd9f9873f8ee1a0af64f4c0e78377e7b0caad019dcd90918101b0bffff4ab4f6a8b13c603aa000603b0016f90b487e576f29ef1b10186b5f4c4c9018e97dfae9501b580f5be9131c0f7dd0ff596caf517d781b4c10184b0d8fae9018c92c3e4b5019bd699b7cd01a3b884a1990deffb819515d1e5eae12595bbbdf92cf7a6a7c5018f80ebb4ab0196e2d69df701a6a6abf18f01ae8896dadb18c08dbad720a1f8a4a32fe5cdf7bb37c7b8e18701a4a190a7af01ac82fb90fb01bbc6d0e49306f79c9ddf2de0b2addb35c29d97a74585f2eabf4ce7ddd48b12b0baddb71a92a5c78329d5fb9a9b31b7e683e758a0fc93e36082e6fdaf6fc6bcd0c777a8a7ba9327d0dfd0bb2fb2caba873ef6a08d9f46d88af6eb6dc1a186e775a38bf0b30184e6e1c3cb018cc8ccad9732a0f289fd3a82dcf3c949c6b2c6e151a89db0ad7891b3c0a97ff39ea9f5018fb6f3fd8d019798dee6d947c196fd814fa381e6cd5ee6d7b9e566c8c2a3b1018db1d8b3ad019593c39cf901a4d798f09101acb983d9dd5291a9b6c359f394a08f69b6e9f3a77198d4dcf3019881eaecef019fe3d5d6bb01afa7aba9d301b78996939f5ce1bbf08564c3a6d9d17486fcace97be8e796b521c18cf39b29a2f7dce7018bacbce9cd4f67af13b503aa000606b5010bacf5b3c13a8ceedce515d6f7efad03bbfcb8d12aaafce785189081b0a934d4ffa2f122ba83ec9519acc690e70791cada8b23d6c8ccd311bbcd95f738aacdc4ab268fd28dcf01d9dba09730b9d4c9bb35abe7cbb32390ec94d73fd5ea879f2dbaeed0c313aefa9ef70193fee89b1dd8fcdae30bbe81a48702b0c3c8d93190bcf1fd0cdac684c53bbabfade921aecafc9d0f93cfc5c12bd8cdb88919bdd281ad10b094a5ff3f908dcfa31ada96e1eb08bf9bab8f40acd2afe12e91d6f9852584999dd7275fe8138b030200893380a6889d48eb8c8a8974c0d88de1018aabbe8fcd31b0fec0e9479be4c2d572f1b0c6ad0188dc96c8992e92afb28143fd95b3ed6fd2e1b7c50185bdc7b9b12cc387eacd42adedecb96e83b9f0910183ee9ff1fd2bdbb486f341c69a88df6d9be68cb7018386cc8ea32a8c8cbfbf3ff6f2c1ab6bccbec5830181b7a4c6ef26edbdb0d73cd8a3b2c368adefb69b7e98d5b887259e95e9a33b88fbeb8f66dec7eee77cc9adf0d31d91d0849f32fcb6868b5ed28289e374bce88bcf1bc2a8bceb31ad8ebed75d82dac2af72edc0c49b18a3d9ae832e8ebfafef59e48bb3c76fcef1b5b316d4b1e6cf2cbf97e8bb5894e3ec936dffc9edff15ecde82f52bd7c484e157ad9088b96d97f68aa5149db6bbc12a889cbdad55dde8c1856bc8cec2f110fee7acd926e9cdaec552bf99b29d68a9ffb4890fafbfe5a5259aa5e79150eff1eae966dad7ecd50ec7ec81cb24b2d283b750889e878f65f38488fb0cf8c4ba9722e3aabc834eb8f6bfdb64a3dcc1c70c90f0d6bd21fbd6d8a94dd1a2dc8163bc88dded0ba99cf2e3219482f4cf018f91d4e1c54f5dbc12f70302008926bdebff9d2b93c59eb134bef7dcd93994d0fbed0df6aadbd112cc83fae51bf7b6b98d20cd8fd8a101d2ca89eb06a8a3a8ff0fd3d5e7a714a9af86bb2bd5eda29f30abc6c1b339d6f8ffdb3eacd29eef3d91cf978741e7a8b69b08c7f6b8c30d9dcfd7d724ca8df3bb299fe792cf32cb99d0f737a0f2f08b18a6ada1d51cfc86c0e926a7b8ff912afd929ea542a9d0ba8904b4c59d9d0ddff7dbc512b5d0fad93685efe8a33adbc987b701bc9789df0691f0a8f329e28f96bd2eb7e8b5d10fbda2e79b275b9c12ed03020089030303030306b8005a0101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block25 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block24 (.nil))
      43 3317 0x519ef018203031deb1bfc0082030325871bdd0f00080c01379e1a9200820600050101034d8311c80082030303033ffef688a54dcef38ff168eeed9f890887bdb6d54c97aedcd159e7abe49d06cff983b5149ff68b8164c8a085a903e0f09cf51f80eaac8d2cd0e7b3d902a9abe9d50ff9a8f1a12b99a380b938e9a088853fd19ecbeb4da19bd3b768c195e2cf07d9e5fa9b4be9d7a09759b9d4a7e306a2a1c6fb13f29ecec7649ac8c8ef03b398e0bb1ed392efd32ca38ff79f01fbd4ad9b0fcbd1b4e72aebcbc3ff38bbc8cbcb3ef5efd2f74cc5ecdac367e5e6e9db06feb781a74b8ea8a7a358dea5aeef05c6f2ce871396efd5d363bf99cffb02d7e9e7c71df7e3f6df2bc7e0feab01a0a5b4a70ef0a2bbf32a909ccb8b37e099d2d73ec89896bd4c98959e8967b88fada106d0dfc4ed4ae0d0eae958b0cdf2b505999b91cd12e99899996391c293c102aa92ab8d1dca8cbaa52b9a89c1f172cdf7ed0ec2caffb929e2c58ed137b2c2969d3e9ac0da834beabde1cf678ab7f0e706a38888b34ab2f9aeaf5882f6b5fb04ebc3d59312bbc0dcdf19a3bfa0c526f3bca8914293b6b7a94fe3b3bef556cbb282db649baf8aa76b83adce8d4f02a9de19b10302008953a9f8e4bf61a6a8e2e30caff4a5ab1aaca4a3cf609a949b836e96c499a719a08fdbef279cbfda93098bb6ce8b1787e6ccaf3380c6c8f740fcf6c79b15fbd284cf23f88282f33ff0e1ffbb4ded91fddf1cb3dfdff12ab08fde9546a8efdadd54a59fd98129a3fb96b537a0ab94d953998b91a16195bb8fc54384b283bd5180e281e16cf9c1fea90a86ddc2cd4ff4cdba815df0fdb8a508fac8faed16f6f8f9911fb6c290d52db2f28ef949abd28bc157a88289e52ca6ddc7993aa38dc5bd569bedc28564989dc0a9468794b4a15483c4b2c56ffca4af8d0d89bff3b152f7afeae560f3dfe9890bfdababd119f9dba9f559afbdc68767abedc4ab12b5b986f320b1e98597669fd8fccb03acf4c0ef1fa5d4bdb72da284bbdb0f90fbafd31d8dabadf739868baabf4782bba8e31c8196e69729fdc6e4bb45f6a6e18353f2d6dfa722b9a4c1b930b5d4bfdd4caeb4bca55aaae4bac92fa9bff7fd3da5eff6a1599ecff2e9679afff18d35e1cdd39f43ddfdd1c35fd6ddce8b6dd38dccaf3c99dbaec14a968bace518dcd98ef74f029f92198d030200890ef2d8fdf70683aed6b31ab9dbb9ab11cab191e70bb2defe9302c3b4d6cf16f9e1b9c70e8ab792831cdda2d7a113edf8afdd028fa3e0d51fb4faeb91199da8d7bd10adfeaff924e4ab92f11bf580ebad129db4d7f509ae8ab0b11de4b793a914f58cebe50eddbad89105ee90b0cd1aa4bd93c511b592ec812087feb19f1798d489db05b9ffbad322dfd6c58f1cc884b1bb13d8da89f701fa85baef1f9fdcc5ab07ddc6d8c925839de38513a4c993fd0ab59eecb919888ab1d71098e08a931eebcbcfb12702998718f60302008930f5b5e6b12ce798f2cd24cadf8b8520bcc297a10bf5b1d4ad07e794e0c972f1d6fd816ee3ba899d359ca5b4a5318e88c0c128f1ced8f924e3b1e595109ca1a2a10c8e84aebd03f1cac6f5738aa9d79171839b9d9f6cf4fea9bb64d8c4c1f360caa7ce8f4c83978b9b47f4fa97b73fd8c0afef3bcaa3bc8b02838ee793719bedf7af68ffb48fe764f1979c8350aa86d98f4c9be9e5ab43ffaffde33ff19389ff0ad0ee82fb06c2d18f9771cd93abcf6dbef6b7eb58f7e5f4f754e9c981934ccd8f99cb48bef2a5e70ef7ddd0ef0ae9c0dd8b02cd86f5c371e5e685df5d9ed5c2eb5990b8cf8750f3fee7bf4ce5e1f3db4aded3b9e946d0b6c6853eb3fcdebd3aa5dfead925decfa7e521d0b2b48119b3f8ccb915a5dbd8d54f85c387dd4af7a693f942daecacb13ecccfb8cd2a85bef5d925f7a281f51ddae89aad19cccba6c917c5bcecd713b79ff8f30b9ae691ab078cc99dc765ecb4ded361de97eaef59c1de83a755b3c18fc353acb2d5d14f9e95e1ed4781dbfaa542f3bf86c140ecb0cccf3cde93d8eb3ad7859ef94f028dc518eb0b9200060eb001030309af89f0d910a0c684dd1e83beace524f4fac0e91d8fceccfd24818ae18107c7aab1890eb8e6c58d26fff0fb8f03d4d4b79311b7ccdf9b18a988f39f10c3dcffb317b59993b7259891bbbf01ecf4f7c30de88ddffb14d9c9f3ff22bcc29c8729adfeb08b21c8d2bc9f28ba8ed0a30c80aea0ab12f1eab4af019c9c92b1088dd8a6b515f0d0cebd1ce28ce2c114fce0eed51bee9d82d929d195aae106a5f8e6e51eed839ce725debfb0eb09a4df80f310969b94f728dda5caf905b28986fd1df993bcff2701e5cd17d8030200890b92e4ff8310c5f0a4971bac86eebf20df9293d33bdecacdb74191d5f2cb4bf7ecbcf351aaf7e2871db893f49f22eb9f99b32dd1b5e3db3384c188ef4e83f9c2d353b784e7e75e9d9bb28f63d0a6d7a366a9eca9ed6bdcf7cf8176c38e99a97bf699bebd17b7d082a11ceadba7b527d0f1f1dd2d83fd96f178cf9b9f897e82a6c49d09aabb98c50eddc6bdd929dcfef7bd2f908a9cd139f6a0e6f93fa9ac8c8d1ddbf793c1238f82b8d52df59982fd33a8a4a8914ea7dce1f553dae887895ec0fed1b163f489f6c53081a688dd35b4b1adf1409ac7f89945cdd39dad60cd8bd791668096fca570e6adc6cd7699b8ebe178f2febeab7ea689e3bf09ce9eb7e70f81a9dcfb2a80e296df2fb3edbbf33a9a84869b3fcd8fabaf0bdaabbdc7118db6e2db1bf3cdad8321a6d8d2973ca6918bfb41d99cb18f4cbfb2fbb751f2bea0cb54cc83f39559ff8f98a964e5a5e2d16a98b187e505d9e7cbc90b8cf2f0dd15f389bb851ba694e0991dffdab2e323b2e5d7f72e98fca29f33cc87c7b336a5cd99fd3bd8d8bf913eb29e91db4f01e1a117cf0302008929fc99bf8b2aa3b2d3972af1e4fbaf14adc9bb01d8abadf701ffc4c28302cdf6ea9b02f58ffea70388dcc8ad03aff5dcb903fea884d104a5c198dd05e9befd990690d891a506df8ab9bd0786a3cdc90bab83e6f10bd29cfafd0ca0cfa3950cc7e8b7a10e8be69bdd0eb2ffafe90f81b1d8810fa8caec8d0fbc97b6930fe3b0ca9f10b1e2f2b710d8fc86c3129cf9eaff12c492ff8b1392c5a7a313b9debbaf13cdab85b513f4c499c114c2f6c1d914ea8fd5e514fddc9feb15a4f5b3f715b8c1fdfd2701d58117bc0302008921a0f483a104e0c1dbfd52c595e1b53684e3ba912ea8a0c9dd11e7eea2b95fccc2a7f1438c9080cd48b6f9d6d52bf6c7afb179db9bb4e95d9ae98dc555bea69d9138fdf3f5ed0186e2c7fba56aa295d48118cfa096af0182f4a6c38b49f3c1f4c32db38fcd9f25d6ccdceb09969ab5c756faeebaff3ababc93db3fe5a5e9e323a4f3c2bf7189c7c7f754c995a0d34cecd2b09f30aca088fb7e90f48eb361d0c1e78f07abf8bccb71d0fee9a738d09a9adf1c8fe7f3bb14b3a583877ed8abafe345d7c6e19b299794b9f72ec1fe8fff1281cbe8db5fe69fee9343a5edc6ef3bc9aad6bb1f88f8af976cedccb4cf50ad9a8dab0185bfdda3d968ffaafcb52ffec6aded13be9486c90be1d196957686d7c2f13d85f2f4a920c5c0cd8525f0aaa38d09aff7fbe95794cc81a13ad499d9fd32f7d6e9c916b7a4c2a5649bf8c7dd47dbc6a0b97cee89b6e760add78fc327acf2c0fb0aecc099d7038ffda9a36db583d5ff34b49f87b717f3ece0934d86aff6c130c5fdcf9d7eaad1d4d561ea9fadb11097a9efdf7abcb09cbb28e9badee94f01c8af16fb0302008977f1becdbb1796f7e4ef689caacfd707c1e3e78b48f282d48f71b4dc89c3399ceed6ab61dfc88bdf7490aaffb713b5e496eb64bb9781d303e0d099874590ef868b6dd3c8bbbf35bbdb88a75dfeb4bddb729fe198b511c59aafe962cacd9ad101f086b28543a0a59f896be2fed4bd33cb91a1a55c8dead6d96ebecdcab10de486e1e55ee9b9cccd0187ac9382813fbf91d1856881eb86b92fe9fdd3a158acd788d566fca6aea906a1dfc5dd57a792b0c57fe9ebe5f937fceab4fd60bfc3eab128a7d6b79950eaafeccd639b92e0a502c0cbf7d953c5fee2c17c88d897f5349bd6e6f95cdeb09cad24c6c2e9954d899c9ec961aac8f9a3508290d751d5b4fbbf7a988eb0f332ab8cfff75aede6b5ab22d5f982934b98d2b7c75dc9b5ab9f01868c8ee0d34df4a1adbb76b6fae2ef2ec9f9b1f3578cd2e7a71ef4e5b48f47b7bee9c35bd8ebc49d01849bc4f9d14c83d7c6b974c6b0fbed2cd9afcaf1559c8980a51d849bcd8d45c6f582c159e8a1dd9b0182aafb92cf4a938ddfb772d5e794eb0186f793efc5269ccd86f93abdf9e1d34f01bf9016e10302008925b7e9e38d0fedb891e113e4fcdb892da6f2f5dd1fcbcab7810a8198e5d50df8ddaefd27bad3c9d11cd5bae0fb078b898fcf0b82cdd8f724c4c3f3cb16e99bb4ef019ee9e3c30596aeaceb1ed8a4c7bf0b90dcdcd724d2d2f7ab28ca97c0d312ffe5efa705a4bdb0cb1ee6b3cb9f22ddf894c70d93c6c39b02aeaddac51bf0a3f5991fe7e8bec10a9db6ed952bceb69ab9168484c98d19fbc992b504b197c18928d8a6c4b3138df4f3871785b9bcaf01bb87eb8325e296eead1097e59d8105b2ccb4ab2701b8c716b70302008903030eb000530101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block26 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,true⟩,⟨157,1,true⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 4670 0x611fe01018881bdb0af76ecba8f9354c2b3ccdb43adb0abbf018295d7a3b37180d482974ed6cdbfdf3dc1ca9ec376be8b89bb65a987e89f42ff81a5e731e9fe84cb70d2a4fcbf5fbda1dba33d939b98eb2bfe97f7cf6ddcb1f6815cc7aed4e53a9da892ad2988a4f19167f0cbe98556dbc8c7e934b1c285b1239cbee4955c98ffcf8d4b83fcadf128d9f5ebb917c4f2ca9d56ad99c291459896a0f522ee8fdebd11d98cbda139929b81a527fd97e08905d3919dd101898fc59ab533a6b4f4a92291b1d38d0194b8e2aed50183a3df8db927cee8dab116b9e5b9950188e19694dd77cc92f3c121e382cdb510cdffac990182f5b087e171e0ace6c51eed8fc6f70dd88ca5db7fffbd81a36eeab9e0871981a9b9fb07eca698df7a93d6f4a768fed3d38b0da9dda0830190e6919ce76ebc8adaaf5da787b99307bdf79387018afaab8feb68d0a4cdb357bba1ac9704c8848cc9018884b889ad65dab1c6f554c5aea5d90193add59dcd018298d1fcb15feecbb9f94ed9c898dd0190b7e2978f7fa2def5f35cf8d8b3bb4be3d5929f018dc1ef90d17cacebefb529b9cecfe74f019fed15ef039f000506bd01f98991df10f6d8e5bb1afac0ccf306f890a0cf06fdafc39b2583c7d6f72f87afbeaf1b84ff928b2a888b9bf91685daefd52089c2d78d0c8792aae90c8cb1cdb52a92c9e191028de988c92094819ca5029dc6f0ad20a3df84892aa7c6ebc116a596bf9d16aab5e1e902a885b5c50cabed9cfd2ab285b0d907acc8fac725b2e18ea32fb6c8f5db1bb498c9b71bb9b7ec8307b787bfdf11baefa7972fc187baf30cbbcb84e12ac1e398bd02bd82bff520c39ad3d12fc6a6ddbf1bc3f6b19b2ac782bb8927019bdf1501c700050d88010cedd6eded13f683b5c12286dcc4e9298f898cbd19cc8ea1e120d4bae9b52ee593f8dd0380e6efb106c4fd939b0dcda9daef1bde82ea9722e6afb1eb13a3b4c78f1aabe18ee328bcba9e8b2fc4e6e5df2ce0a3aef77bf6a5cb0f8ccfb4f31694fbfcc706d28191eb0ddaadd9bf1beb86e8e722f3b3b0bb26b7c9d4a52dbff69bf908e3f5daa10feca2a1f529a7b79907b1d3feed15c2ad8e951ccad9d5e9208eeff9d327979cc1a702bb9bffcf09c3c8c7a30d87deeb8d14908bb2e117d4a1d6cb270196a015cb030200896ae0a5b9a971fd8797e50180b6cad4dd0187d3acb399108cc3d4c517a9a5b38125e2e8eff92cffcaceb5019292a2f8fd0199af84d7b90c91f6ddb113aed8bbed37bec194993edba2f2d54d94e6afcd54b1c88e8957fff8fda75f9cdadbe36dd69e98db74f2fff797019982e8cfc304c8f8f6ff1382bcb3f71a9f9e92b37fb1f6bcfb0186ced89bb70195889bd8af4eabffeb24de94d8972bfaf6b6d33ab4b9f3cb41d19bd28732bfa085a339dc81e3df4895c5a0d74fb2a6ff9373c28fd7bf7adef1b5fb018998b4f2f30190b596d1af59f19dc4f7618dffa3b36fc7c2e0ab76e4a4bee7019af48d979306ba9dbecf14f3e0fbc71c90c2da831fdef3c9a126fbd5a7dd35b598e4d53cd1fac39160e1e39bbd67fec4f9f976b888b6f17dd4ea95ad4790f188f54eadd2e7b15ce796a4a96483f882e5018893e0db91018fb0c2b9cd0293b4bfc509b0969e810cfec78d9f149ba8ebdb22d4eca8d329f1ce878f4e81b6dfbb559e98bdf763d7dbfaef6af4bdd9ab6ec2eec8c975dfd0a78501849993e3fd018bb5f5c2b9018f84a6b1d70196a18890930199efb8ffb14f0191e115af030200892497f4c3910488fdd4f52cd587debd0cc690f0a1099ab2a2951dc0b7a6f911d7c5bdc125fdcac2a515f68f8b972a9c948ffb1eb3a2a6c332d9a7aba72fadc8dd9b0f9ed1eeff03b5e085c717dbe58aab2de7c08ea30dd8c9a08701efd7b6cf1695dcbbb312e9fdeda7279082f28b1ba79188d32fcd968db71fc5dad6a933ebdfdb8d2882edf1d507f3f783b904c898b5ad18ee9dba910d85abd0d921abb0d5bd11a3f59eaf25c9faa39319e188b9db2e878dbebf1dffd287b132a5d78c95229e9bd58727018dbd15a1030200892fc8c1c9dd57e1b1adc907e3d8d8a12ffcc8bc8d58c9bf92a90180e2aef69530e4d6a0ed58fdc684d90a9c8286c132b4f1eaad0182e6d1b2850ad088f8f1339cffcf8d5bb5efb2f90bb896ddd133d186c1bd47ddbeb3b36ff6ae979f1ff8d5c1f74891c5a5e370debbfbff0198f7abdfeb48f9d38ac37192c2eeaf22b0fef0974ac9eed483019afbce9bdb22e585e2c74bb1fcb8e373caec9ccf23cd93c7a74be683ab937887b886df01a0a0a7eacb50a2cf95a378bbbef98f58fdb2ab28f1ed969779a3ccddef018d84a4db52daf8c3c37af3e8a7af2af68fd287538effb5f37bdbf68c8f03c5add2fb53f78d9ad37c8ffcfebf01909cb4f0b51885ecb7a168b7cbfef90190d0bbe2e518edfa9c814186e9ffed0191b8c9c7c519a2818eb16aeff5ad99019388e59185438b8cbbdd6ba3fc9fc90193f0f2f5e51bdaaabcd16c8c8a84a90194a4f9e8950881f9bd8b309ae9a0f70180ccc8e8cf08b680afbb3182f785d7599be6e9c3099e8e949b31b6fdf88745c3b5e9fd6ddca5cde91ddeccf8c145f7bcdcad5a83f4cea301829ce4b28f0196a99ca4854f0187b3158609db000603a9010abe8e83b141fa98fccd0bea8fec8543a69ae5a10ec293bdad45fe9eb6c90fee95a68147aaa09f9d16ca9eb1a54e86a9aac117f6a099f94fb2ab93951acea3eba1528aaee4bd1bfaa5d3f553b6b0cd911cd0a6c89f548cb1c1bb1dfca8b0f355b8b3aa8f20d4ac829b5890b6fbb72280adeaef59bcb8e48b28dcb6f6936098c1efaf2a88b8dee761c4c3d8832ce0bcb08f649cc7a9ab2e8cbe98e365c8c991ff40f4d7d1fb78b0e2cb9742a0d9bacf79dce4b3eb44f8dd8bf77cb4e8859346a4def4cb7de0e9ede74d80e7ffef0184bcf2f98b4eace9e8c30185e8f4e1df5184edb9eb0188c0f8b38752b0efa2bf0189ecfa9bdb5386f096e9018ac2fb908554b2f1ffbd018beefcf8d9578af5d0e5018ec780ca8158b6f7b9b9018ff382b2d55f9380c4dd0196cf8bbdf960bf82adb10197fb8da6cd639785fed9019ad390f7f564c387e7ad019bff92e0c9659988dbd7019cd593d4f366c58ac4ab019e8195bdc7699d8e95d301a0d9998eef6ac98ffea701a2859af7c36b9f90f2d101a2db9bebed6ccb92dba501a4879dd4c16da193cfcf01a4dd9ec8eb6df794c3f94f7ff114e003a3000501d2010512aa0104bce6fed32695b1e6ff2fd4d3cdd717bbaacc8312a0c597df33f990808b03c6bdfce3259f88e58f368bae99a51df28597d127b1a6fea90f97fdfcd509fd98c8b12bd5e3b0dd35958597b51cfbdc95e125c4d4fac90dababf8f516eacddfcd38c398c7f933a8b393d51b8f8a928124ceabf8d90cb582f7851da1a8ab9b0587ffa9c70ec7a1909f309febf8cb2b8586c4a712ebddc2d31caaffa9ab0491d6a7d714fdfbdbed36d6c6c49906a3f4c0f127fcbfa99d38e8e4ddb320cfbbdbdf31bbe18ff52774d4149d01c8000603b90101b0a49ebded01b18d87f59901b2dedae3f134f0e69d04c0fffaf905a9e9b2a506fbbca0fd07e4a5d8a9139fe9df911488d396bd15daa6859516c38fbcc11acf9ed19d1bb88888c91d89daf7a11df2c4aecd1ea6f98aa31f8fe2c1cf20e1b5b0a721ca9ee7d325d6adfcaf26bf97b3db2890eaa2b328f9d3d9df34b597e0c7359e8197f336efd486cb37d8bdbdf73be4ccd2d33ccdb689ff3e9f88f8d73f87f2b08360d1d58d8f61babec4bb638c91b39363f4faeabf688189ff9b68e9f3b6c76abbc6a59f6ba4afdccb76dff3e3b377c8dd9adf799ab089b77a8399c0e37e8fa8d5bf7ef8928ceb0180c9e4fbc30181b2ceb2ef0181e7838ec50182cfecc5f10184a1bfb4c901858aa8ebf5018996b880d10189ffa1b7fd018bd0f4a6d5018cb9ddde810197f5a1e4e90198de8b9c95019aafde8aed019b98c7c299019fa4d6d6f501a08dc08ea101a1df92fcf901a2c7fcb4a501a2fcb18ffb01a3e59ac7a701a5b6edb5ff01a69fd6edab01aaabe6828701ab94cfb9b301ace6a2a88b01adcf8bdfb701ae83c0bb8d01aeeca9f2b901b0bdfce19101b1a6e698bd01b1db9af49301b2c484abbf01b2f8b987954f6e9213f503b3000603ab0137d68cbedb50deae9b8f0182eef1d3f7019bf793b0ab63e1b596af7ce9d6f2e301aefa9aabcb12c3b59fff06b8ffddd71fc1a1ba8b51d1e4f2f36ada86cfa732c4a8b5ab4bccca91df7ddd8dcac70196e5afa6fb01a3a9c0959506f2db89c939839ec2b1528bc09ee519f5e284e932fe83e19d658ec79a857e96e8f6b9728cb3b491018b94d590c507e691e1ad20eeb3bde1019e97dc8be501e0f7809933f1bab9814cf9dc95b50fd299f28928dabbcebd5aeaff87a573f3a0e3d93bddc2c9dd54e5e4a6910186f6a7def9019ffec9bbad0193f493f98501acfcb5d5b929cdf2a6a142d69482d50ac0b5e8d923c8d7c58d55d99afdf56ee1bcdaa97ba5cdc8c30194adefa4f710ffabf5df2a87cdd29301a7b0f6a0970afa9194cb3d8ad4cdb35692f6a9e74a88c0e7bf6390e2c3f30195a1a5fcdb01aea9c7d98f7693e9bf93018f9c8b9bc70bedc7ecaf24f5e9c8e331b9fab6fd4ac29c93b17cd2dfcc990195db81a8cd5dc5a38ed176cdc4eb8501a8de88a3ed0ca7a398a118ebb486bb31f3d5e2ef6484999bd77d8cbaf88b0189d0cbe6a501a2d8edc2d901af9cfeb0f34f6ba813e403a5000609f50112b6a0ff0be7d989db23929edb932ee7c1c3ef2ac794ffbb369cb7e8970efca2e9cf1ad1c5d2ab0196e9ded90cec8cc7b52496d298ed2febf581c92bcbc8bd9537a0eba5f11080d6a7a91bd5f99085039fd0da8d0ef4f3c2e9269fb994a131f4dbfcfd2dd4afb8c939a9d2a1a51289bda2dd1ddee08bb904a48497e70ff9a780c327a3ecd1fb32f98fbad72ed8e2f6a33aae85deff138df0e0b71ee393c99305a8b7d5c110fddabe9d28a8a08fd533fdc2f8b11ac2e784df269889edbb0cddadf9e92763bc13ba030200891cc1cb8aa323f38ab2b732d68982df3a87c8aaf35eff84f3d766b0c49beb7593c2ec937cc58294a72589a492bf2cbae3bad33b9de28afb42cfa1b38f67c6ddfbf36ef89da4877ddb9bf4af01858cdb9cc329ad90d6cd30decffee13fc1cecf8946f38df79d6beacac081739c89e8950181ff88b8bd0189b0c7e0d131f4e9dee939a6a986fd4889a7d7a54fbae6ffb974b2a3c89d7be3e2f0b1018ac6e1c0d90191f8a0e8ed43849befa14ab5db97b55998d9e7dd60ca998ff10185c1d5d8d5018cf39580e9019bd693d19101a387d2f9a54bcbf4f7bd52fdb49fd161e0b2eff96991f2988d018e89aee0f10195baee898501a49decd9ad01abcfac81c14fefe1bbcb57a1a0e3df66849fb4876db5dedc9b0192ad9ba4ff0199dedacd9301a8c1d99dbb01aff398c5cf58b7bac3e75fe8f9ebfb6ecbf8bca375fdb7e4b7019af4f4ad9b01a2a6b3d5af01b189b2a5d701b8baf1cdeb5cdba787f5648ce6b08972efe580b17aa1a4a8c5019f98e0f1a901a6caa099bd01b5ad9ee9e501bcdede91f960ff93cc8368b0d2f4977793d1c4bf7ec590ecd322e5c6a6dd2a9785cef1018da88fbcfb4f618513a5030200892dffa9e3a314aece808f21a093abe707cfb7c8d307e1e6bcef2ea487cbdb3b95ccf7b321c4f1949f34e681dbd51b95a5f8c12886eba4990eb68fc1850ec8beb5a1358adfc48d01e9a7fde528abc98cd102a0b4dab928e2d5e9a535d49b94fd1c83bfb1e91c95eea68502c592c2f10fb6d7eec935f8f8fdb509878cd2eb2fc9ade1d73cbaf38daf22ea97aa9b22fcc69eb709abeabba3169dafe6fb3cdfd0f5e70fede4cb9d36b085da89038ece93e129d0efa2cd3cf1ffea8323a1a486ef36c2b4cea5275eda139b030200894981f3f0d7019ca4a9969b7f9fd8c7a30ef8d2d2e72891e6dabb7bb49bffff5eafcbb18701b1d280d6cb01a9fb87c88339d481d3c71ccfb184cf6ff1e6aa9301898afab1e718e3f4bdab01bfa8df88b34f81d993f778d2f3e6d908abedf29d01aef0d8bda53ec9d2c8e957e2e6d0bd01ab859bf681018e80cba7891dd9c5b2cd1682cca48569a581c9c94ca0b0fad1019fc2e6a09501b8dbfaa7e948b4f4b3ad2bb0a3e4b57ed2d989f914abb8b8dd67cdeddea14ac99d8fa9019debd2b4ed01b784e6bcc146dde0c88529d98ff98d7cfbc59ed175a4cc908904fdc69bcd01abc2b0e6d53b9baaf29954b4bef9ed01a7d6f49fb1018ad2a3d0b91aab9ddbfd43fcb8aedf01979eedd4a37a9a9d85ab09f39790ef238cab98c376aee0be8759aa8fef8f01acccc594d301a4f5cc868b34cec691cf17c9f5c2d76aecaae89b018485beefef13deb8fbb301baa3a3c6bb49fc9dd1ff73cdb8a4e103a6b2b0a501a9eb9cfbad39c49786f152ddab8ec501a5ffe0b4890188fb8fe59118d489f0d542a5a4c3b70195c7d9e8fb78c3899a83089c83a5c731ed9df8a901858fd39ded01aee0edf0cf4f5cb9138703020089030303030309f8005a0101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block27 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block26 (.nil))
      44 1709 0xc0601000000000400060a0123a81bc40400080c013ba417e60082060005010103498f129e008203034eae10d70082030351c20fe80082030352de0fb60082030303030bbc9f8fe725b0a8f1e307eac6cddb21ded0afd74795c9c31abb9fabbf25ccb7fbb716e9c6e9b30fb88ea0b1559d8ead0be6b5dea525dabfc0a104c384da8d1eb78ebc8971ac98811ae5b5f9fd17afecc1c508ccfbafc113de93ffb904fba2edb50cbae2fba126aeecdd9d08e98ab99522dd949b911babdbd28f0cc8eac08b17da83908308f791fdff10b6d28beb01d3e0f9e70ce4f9c9df26d983abdb1fa7cae2d910c4d9d0d51bd5f2a0cd0cf3818ec905c1c8c5c71fb5d2a7c3188499dec12701eeb0189201e9000609c90122a7b3a6b522d7e686a923b8cbc69123e8fea68525dafc85c9268baee5bd26ec94a5a5279cc7859927b4e0b59327e593958728c5f8d4ef28f6abb4e301ad9d8fa701ddcfef9b02beb5af8302eee88ef70894aecdcf08c4e1adc309a5c6edab09d5f9cd9f0bc7f7ace30bf8aa8cd70cd98fccbf0d89c2acb30da1dbdcad0dd28ebca10eb2f3fc890ee3a6dbfd10d5a4bbc11185d79bb511e6bcdb9d1296efbb9112af88eb8b12dfbbcaff13c0a18ae713f0d3eadb1488ed9ad514b99ffac914d1b9aac32701dd9317f4030200896d8aff939f07aed8a6c33fd2c2d98b5be4b7f2af66cfe5eae373befe873997a9b0cf55a99ec9f359d9b399eb75eba8b38f2ca0f6dfd748b2ebf8fb539e99f1af6fb08f8ad325e5ddb79b41f7d2d0bf5080cd9d916c92c2b6b522c890e2fd3eda85fca149c5b3f4d565d7a98df91c8cf7bac1389eecd3e53ccf81a3dd58e0f6bd810f96c4e9c92ba8ba82ed3693e7fba152a5dd94c508dbabc18d24eda0dab115ebe9b0f531fddeca996aa1c8fce104c5a290850fb0d088b92bc2c5a1dd63e6afd4a57ff8a4edc902ba9db7c11ecc92d0e556effd83ad7381f29cd17deda095851890f9a8a950b4e3daf16cc6d8f4957acfd3c0e714f3acd48b4d979786d369a98c9ff77494ba98ab0eb893abcf46dbfdde9762edf2f7bb679e87c7b301c1e0dad739e5cb8d9f55f7c0a6c360e2ee9ef77cf4e3b89b33aab1e4e34fbca6fe875dc5a1cad979d796e3fd308ce590c54c9edaa9e9578a88a29d739bfdbbc129d1cbe88945e3c181ad53ecbbcdff6ffeb0e7a326b3ff93eb42c5f4ad8f50ceeef9e16ce0e493857ae9dedfd74f01d08317b30302008964a1b2bf85299bd1c9d137aadf97e90180bfcddbb561d88882b126d2a78cfd34e1b4db957df6a39ee15cc5b3898921bfd293d52fcedfe1ed78e3cea5b959fc88ccb51ef6a7d7812d85b5a599769aa3e8e558d7b3ae8b1dd1d2b8d72be0e086ef74f5cecabb568e88f1b71b88a7fc832997b5ca9b72aca48de750fbb3f88f15f5d382db2484e0d0f36d99cf94bf4eb289bbbb13aca8c68721bbb6949f6ad0a4d7eb41c3b58c9706bdd496e314cce1e4fb5de1d0a8c73efa8acfc303f4a9da8f1283b7a8a75b98a5ebf339e7b5d69b0182fca499e70cf0e2aeff5685d0f2cb379e8b99c70180b2f9dd930aa7b7f2ab53bca6b5f735f9b5fb9d7f8ea4bee90982e2d4815297d197cd33b08bbec97cc4fa829506b9b897ad4fcea6daf92e9db6c5a177b2a588ed01a6e39e854abbd1e1d12bd48c88cd74e8facc990182f8889ab147f2a7a4fd2aafb6eaa373c4a5adef0181d3b2fc8746cdd286d327e68cadcf70fafaf19b7f8a88bfb34484a7c9ff26c1b78fa56fd6a5d2f17de5b3a18942dfd2abd5259ce1f0fb6eb1d0b4c750eedff9ed4f01c6b71798030200892c96edffb301cbc5a4df0794b7a3b709f8f0a2e317ef8d9fbf1ad3c69eeb209cb89dc32380f19cef24b38ddcc52797c6dbf12ce0b8dac902958ffff5108bacfcd112efe5fbfd18b8d7fad51b9d90fa8114ebcd96e917d08696951d98f894ed1ffdb1949943ecb6f503a8a5b6a108f197b4f90bd5d0b4a50d87ecf3fb0feca5f3a715b597f1ff1899d0f1ab268fedee8728f4a6edb3018db7928b03f1f091b705a48cd18d0888c5d0b90dd1b7cf9110b5f0cebd11e88d8e9314ccc68dbf15fee2cd952701bfce16ed0302008903031ad5f9c3c113f2c7e7e506abe4b0ad2ddca5bfd10bebacf5850587fb99a925d58accf11ef1d8f19504b686cde72be6c7dd8b1e9fe4a5d317bcb2c9f723dfaceaab1cfbfb8ecf0fb597d79708d1e5fbbb068a93cdb32dbad4dcd71ff3f1a59f1990bfc9c325b3b9e9f71ed0888e9b1189a4d6e30aa5f2fb871dfe93c2d9179ae1e6fd09d3feafc502f0ccd3e90f93c6f49d08b09598c128fda4cc892299f2f0ad07dea0ccff7aeef1a321c7fea4eb1ae4ccc98f28faa5e127d9bbb5850d9de991d72701b78d16d4030200890b9400550101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block28 (hcut07 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],153,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut07 (.cons rankNinePacked7V6component_105Block11 (.cons rankNinePacked7V6component_105Block9 (.nil))))
      28 113 0x66e01060601053d01820303209c1caa0082030325831c98008203033e9a188a0082030351f211a70082030357c70ff5008203032b00315a01060601052a010600030345eb14e7008203034fc212a1008203035390119e00821a0006040100000303040003030303040b002e0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block29 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨149,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 254 0x303030306000303000003030fc4b6b31a9692df0fe1c4b71ab3a0e3109be0bf1aedbceb10b8eec31b8acaef10c7b5c51b9991f110e4c3c91bb69ff5119edfd11bf0bbfd11bbedd51c8dca8112cdb3e91d9f909512eac1ed1dbc9e9913a4ddf51df6baa113c1ebf91e93c8a513d0b2fb1ea28fa713edc0ff1ebf9dab14a7dd871ef9b9b314c4eb8b1f96c7b714d3b28d1fa58eb914f0c0911fc29cbd14ff87931fd0e3bf158dce952702e4f319a2030201b0000612010c9ebbd10102c28d18d0030300890e000d6201153a0106dfd2c10102d0cd18c50a000812012185dacd0102afe417f5030300890e0017220109080105010103040200140101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block30 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨149,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block29 (.nil))
      23 110 0x50601066c01000303298c1bfb0082030332ac1bd60082030336d41bc5008203034dc912ae1f000a3e011e50010303379a1bb6008203033bcc19970082030351e011a2008203030000030304000303030306e7b6b70102cc8f1980030300893200050101030402002a0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block31 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨149,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block30 (.nil))
      22 89 0x856011cea1bf40400080c0130841b990400080c0146c813c004002c5a01030303030605000632018203031f8e1c8d0082030335ed1baa008203033ca618ad1700080c014ce312900082060005010103040200280101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_105Block32 (hcut07 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],151,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNinePacked7V6component_105Block28 hcut07) (.cons rankNinePacked7V6component_105Block27 (.cons rankNinePacked7V6component_105Block25 (.cons rankNinePacked7V6component_105Block23 (.nil)))))
      27 111 0x65e0106060105310182030327cb1bf5008203033d9917fe0082030343c815b31700080c01538510b800820600275c01060601052e010600030331ab1be3008203033ab719ef008203033ecd17ee0082030354c810d1008203030000030304002a0005010103040200320101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block33 (hcut06 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨127,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],127,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut06 (.cons (rankNinePacked7V6component_105Block32 hcut07) (.cons rankNinePacked7V6component_105Block31 (.nil))))
      30 59 0xc060103030303050006000c40011e8a1ba00400224001060601080801000000000400080c0133bf1add0082060007010103040200380101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block34 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨113,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 77 0x672010c0601000000000400183a010622010523018203031cf719c00082030320c819a80082030322b1199d008219001f420105060106000200120a01080801050101030402002a0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block35 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block34 (.nil))
      30 57 0x938010f3201110801071e010a0a010001000b060106000200080a0105010103040200300101050e0103030303050003030400000000000e00
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block36 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨101,1,false⟩],191,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 87 0x30302000f1601060801086401075c01060003030005000f0a010622010501010319b217e6008203031cc917d0008203031ea117c6008217000b220107120121d017af008206000a0a0103030303040500380101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block37 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨101,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block36 (.nil))
      28 62 0x50a010d20010601000c6e01095e010601000c26010c04010d0a01000100060601052e010601001a01010f180103030303050003030409000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block38 (hcut05 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨127,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩],91,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut05 (.cons rankNinePacked7V6component_105Block35 (.cons (rankNinePacked7V6component_105Block33 hcut06 hcut07) (.cons rankNinePacked7V6component_105Block37 (.nil)))))
      18 300 0x802b40103000200071c010810010a02a0010a0a01050286010500030305000783c997d10c80f0cb95b510ecf884c0fd09df92bbeee10ca9bbe5f3d5059bd69da1b90a87ddd6cd8102f9f88dfae512bad7f4a1d70bacf2abcfbb1098f9e4fb83098b949ca8e70bd5bdc6addb04c7d7fddbbf09b3dfb7878702a5f9eeb4eb1192dbb595e30a84f5ecc3c70ef0fda5ef8f07e397dd9cf30aadc187a1e7039fdbbecfcb088be2f7fb937dfdafa8f710bedd95cfe909b0f7ccfdcd0e9cff86a995078f99bdd6f909d9c2e7dbed02cbdd9f89d107b7e4d8b59929ff8fe2fd0feadef689ef08dcf9adb7d30dc980e6e39b06bb9b9e90ff02f4a8b9e7f10eee95bbe5d50ba7a2d7bcc72701c801a7019c019503020089030301fc00060f010303030304000303040900180101000100
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block39 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨83,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 504 0x2f99b280bcb138998d92e7d511aa8ed2f7bd1aa9e9e5a2e10eb9fcdcb4b517b9d7eedfd929b98e93b6a132b8e9a5e1c536f8d6eef7970789fd9cdbdb1989b3c1b2a322898ed3ddc71699a1caef9b1f98fcdd9abf3198b381f18701a9d9afd5cb0dc8ebe7a68316c8c6f9d1a728c7fd9ea7ef31c7d8b0d39325d7eba7e4e72ed7c6ba908b07e8c7fa9ff310e8a38ccb9715a890d5e0e91ea7ebe88c8d30a7a28ce2d538c8bac7992db790969fcd36b6eba8caf10fc7ece8dad918c7c7fb85fd1d87b5c49bcf268790d6c6f33886c6fb9dbb0897eda981ff0cd7daf297d115d7b684c2f51a97a3cdd8c7270ba802fe01f20302008901f4000f01e8010501f4012ca0e5f1f722ecc2a7b31083fb92ab06cfd7c7e706e9cf90932cd4d582cf19ec8dedc710b7eaa38323adad9ca119f989d1dd0790c2bcd52cfbc8af912d95bff7bd23e19cacf910f8d597f107c4b1cdad11c6bbf0f5089298a6b124c8facea91b94d783e51baececc9111faab81cd2eb18da9c524fce9df8108d3839b9f2ebe898ddb1bd5c1f8d312a19eae8f12bb95f6bb0986f2abf725bdd4d3ef1c89b189ab2efef482c925cad0b88512e289a2fd09ade5d8b91ca3a8d1d712ef85879325e4c880b12759a90edd08850302008900000001d10006060105120106000200050a010526010000030303030407001c0101050401030305000400
      (by decide) ⟨42, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_105Block40 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨79,1,true⟩],399,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 41 0x303030304000600080c010c2e010b21011540010d2301820100141801080101030100140101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block41 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨79,1,true⟩],349,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block40 (.nil))
      34 45 0x30302000838011644011942010906010303040004000c1401080801070b018203030303030600400101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block42 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨79,1,false⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block41 (.nil))
      36 48 0x30303030605001120010814010a1c010620010d0e01050c010401000d08010300000003030303040900440101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block43 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨79,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block42 (.nil))
      24 307 0x3030003000e0e010001000c30010a34010d02c3010a0a01070c010b180108029f010b08010303030306050011028b01088aa088b1a10693d18b83c502a6b390a88d2fe492fab102d3bceee7e55cedf1ba8908e4b3c5b0d106ede4c882f50beceef0d58709f69ff3a7ab068981f8cbf30492b2fb9e9706b68bd78bcb04bfbcd9ddef529edf82b70ad0b3b0a6db07bda8f2cad305c6d9f59cf701d9bbfac1bf0bd7d0cbe5e30286c5d981970ff6dbd3bb0897bcafca8306a0edb29ca70b9ff7daeeb909a9a8ddc0dd05bc8ae2e5a503c5bbe5b7c905e994c1a4fd03f2c5c3f7a105a7c99be90a83bc9ac08d038de2f4c09f019793f792c3099ed9cb898b07a88acddbaf32b1a7dbc10ab0c5f8ffe503baecd2fff72702e101dc01b901a80302008903030303040003030401fa001c0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block44 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨73,1,false⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 50 0x3030003000b2801073601072a010910010b0a0108160100000200070801070b0103030400030303030309004a0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block45 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨73,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block44 (.nil))
      31 322 0xb4e010a0a01050c01060003030600000008000602d101090e010710010716010510010303000004000602ad010000000003030407001a010111028d010198d8edfcd705d991a3c7f303d7ccafcc8b089884e597a708d5b3b2eaf30293b689a3ef11f195a88704d2a9caf3a301b1aaf68fe105f1e3abdafd03f09eb7df9508b0d6edaab108ee85bafdfd02ac8891b6f92ac39dbb9104eafbd386ad01e2cf86b5f506a387bc819104a1c2c885a908e1fafdd0c5099fa9cba49102ddaca1dd8d5be7ade1a5059c9fe3acc101fba18ec8ff06bbd9c4949b04ba94d098b308facd85e3cf09b7fbd3b79b02f5fea9f09774b9b5f4af05b4f1ebbfcb0293f396dc8906d4abcca7a504d2e6d8abbd09939f8df6d905f2a0b993970ab2d8eedeb30791da99faf12702fe01e401be01ab0302008903030303040003030401fc00100101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block46 (hcut05 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨127,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩],73,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNinePacked7V6component_105Block39 (.cons (rankNinePacked7V6component_105Block38 hcut05 hcut06 hcut07) (.cons rankNinePacked7V6component_105Block43 (.cons rankNinePacked7V6component_105Block45 (.nil)))))
      23 94 0x63201093c010d2401176801050401060a01000100103001d4cc86870dafb4eba904babca3e30372fd0f9807d603030089001a0006060105120106000200050a0105220100000303030304070018010105040103030503000e0101000100
      (by decide) ⟨36, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block47 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨67,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 314 0x30303030600030306000000000d000a02e401070601061601050401061001070f010602b8010000030303030307002c01010b0286014ae2a49fa507b485f7df9966bdbfba8107cfe192f9f5019df3f5efb9088797c9afad01b9cf918a9508a2f2e4ca8906cfc0d6c0e303a8dcbaae9706eb9bf1dbbf03c4b7d5c8f307a2d2a890f703fbee8bfeab07beadc3abd30497c9a7998708c8f5cbb19f05a291af9ed308e4d0e6cbfb05bdeccab9af099c879d81b305f5a380eee709b7e2b89c8f0690fe9c89c304bdcc8e809d0196e7f1edd104d9a7a99af901b2c38d88ad0590dddfd0b101e9f9c3bde505acb8faeb8d0285d4ded8c132a2d0cf9b079bc6a48f8f4dfdebe9f707b7a1bfa9eb05e3efb1a0c502bd8b958df969d98784d32703a001ee01c301af0302008903030303040003030401fb000a0101000100
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNinePacked7V6component_105Block48 (hcut05 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨127,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩],55,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNinePacked7V6component_105Block46 hcut05 hcut06 hcut07) (.cons rankNinePacked7V6component_105Block47 (.nil)))
      24 319 0x702d7010702f1010401000902810107c2cf9dc7fb19b091a703b6e1d5c9bf059285e8a5cb04bce0c5dfa7069884d8bbb330f2fde0eb028c9790bcf702f9e999eafd04d58dacc789088bd5d1ffa1499fe4c8cd0991d4c2958901cf9ed4deb50585e6fa96cd06e18b8cf2d90385f792c3e104e19ba59fed0897e3cad88555addda1b108badb8d01dbaccdb7990591f4f2efb106ed9985cbbd07daeb8ef9c318b5a1c2ef03cefdc6fb8705aaa1d9d79304d4fcb790ef06b0a0c9ecfb498eef92b302a4b381eebf0392858b9cc504eda99df8d108a3f1c3b0e961bbd5fa9501cf8ddfa89b03aab1f284a7049883fbb2ad2703c901fa01c901b30302008901ed000654010303040300092201071c010b16010601000c01010e1401060601050e010601000704010000030303030407001a010105040103030503000e0101000100
      (by decide) ⟨27, rfl⟩ (by decide +kernel)

  private theorem rankNinePacked7V6component_105Block49 (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩],13,7⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩],19,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨19,1,false⟩],21,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩],25,6⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨127,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩],11,7⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons hcut04 (.cons (rankNinePacked7V6component_105Block48 hcut05 hcut06 hcut07) (.nil))))))
      19 120 0xae1e5d1aa01c9eacae90b92949f8f04babba6860413ff02f001b90180030300892100053801092e010defe993f007cb8e9e9401c996ddb70c83ef81ba040c8502ad01a87a0303008920000510010001000c3001052201081201090e010400030304050005100105010103050003030506001e0101000100
      (by decide) ⟨5, rfl⟩ (by decide +kernel)
end

theorem rankNinePacked7V6component_105_closed (hcut01 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩],13,7⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨17,1,false⟩],19,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩,⟨19,1,false⟩],21,5⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,6,true⟩,⟨7,1,false⟩,⟨11,1,false⟩],25,6⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,1,false⟩,⟨23,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut06 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩,⟨127,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut07 : (⟨[⟨3,6,true⟩,⟨7,1,true⟩,⟨11,2,false⟩,⟨23,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,6,true⟩,⟨7,1,false⟩],11,7⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNinePacked7V6component_105Block49 hcut01 hcut02 hcut03 hcut04 hcut05 hcut06 hcut07)

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3.H1 := by
  change (rawFangClosedBelow [(3,6,true),(7,1,false)] 13 7 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,false),(11,1,false),(17,1,false)] 19 5 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,false),(11,1,false),(19,1,false)] 21 5 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,false),(11,1,false)] 25 6 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,true),(11,1,false),(23,1,false),(103,1,false)] 105 4 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,true),(11,2,false),(23,1,false),(127,1,false)] 129 4 (10^21) ∧
    rawFangClosedBelow [(3,6,true),(7,1,true),(11,2,false),(23,1,false)] 159 5 (10^21)) → _
  intro hcuts
  rcases hcuts with ⟨hraw01, hraw02, hraw03, hraw04, hraw05, hraw06, hraw07⟩
  have hcut01 := box_closedBelow_iff_raw.mpr hraw01
  have hcut02 := box_closedBelow_iff_raw.mpr hraw02
  have hcut03 := box_closedBelow_iff_raw.mpr hraw03
  have hcut04 := box_closedBelow_iff_raw.mpr hraw04
  have hcut05 := box_closedBelow_iff_raw.mpr hraw05
  have hcut06 := box_closedBelow_iff_raw.mpr hraw06
  have hcut07 := box_closedBelow_iff_raw.mpr hraw07
  intro n hn ho ha hp h3 hc h5 h7 he
  have hfit : Slot.Fits ⟨3, 6, true⟩ (3, n.factorization 3) := by
    rw [he]
    unfold Slot.Fits
    decide
  refine pseudoperfect_of_fangSupportPrefix (head := ⟨3, 6, true⟩) (ps := [7])
    (rankNinePacked7V6component_105_closed hcut01 hcut02 hcut03 hcut04 hcut05 hcut06 hcut07) hn ho ha hp hfit (by decide) hc (by decide) ?_
  apply fangSupportPrefix_of_divisibility ho (by decide) (by decide)
  intro p hm hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hlt <;> simp [h3, h5, h7]
