import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For valuation 6 with no factor five, partition by the next prime powers.
The excess is a multiple of the gcd of each prefix and its divisor sum.
Discard prefixes for which every such multiple below 147 is represented
by a subset of divisors. Bound the last two primes simultaneously.

Adapted Maurizio Parton’s coordinates and residue criterion with Codex
(building on #15985), and @eljot1994’s evaluator with Claude Code in
#357250. This partition and the two-prime checker use direct kernel checks.
-/

namespace OddWeirdTinyCase3Coordinates

open Finset

private abbrev Coordinates := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

private def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

private def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

private def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

private def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

private def tailUpper : ℕ → ℕ → ℚ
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

theorem tailUpper_nonneg {p : ℕ} (hp : 1 < p) (r : ℕ) : 0 ≤ tailUpper p r := by
  induction r generalizing p with
  | zero => simp [tailUpper]
  | succ r ih => exact mul_nonneg (limitingIndex_nonneg hp) (ih (by omega))

theorem tailUpper_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (r : ℕ) :
    tailUpper q r ≤ tailUpper p r := by
  induction r generalizing p q with
  | zero => simp [tailUpper]
  | succ r ih =>
    exact mul_le_mul (limitingIndex_antitone hp hpq) (ih (by omega) (by omega))
      (tailUpper_nonneg (show 1 < q + 2 by omega) r) (limitingIndex_nonneg hp)

theorem tail_prod_upper {p : ℕ} {xs : Coordinates} (hp : 1 < p) (h : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ tailUpper p xs.length := by
  induction xs generalizing p with
  | nil => simp [tailUpper]
  | cons x xs ih =>
    rcases x with ⟨q, e⟩
    obtain ⟨hpq, _, hq, _, _, ht⟩ := h
    simp only [List.map_cons, List.prod_cons, List.length_cons, tailUpper]
    exact mul_le_mul ((index_le_limitingIndex hq.one_lt).trans (limitingIndex_antitone hp hpq))
      ((ih (show 1 < q + 2 by omega) ht).trans
        (tailUpper_antitone (show 1 < p + 2 by omega) (by omega) xs.length))
      (coordinate_prod_nonneg xs) (limitingIndex_nonneg hp)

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

private def PrimeCoordinates (xs : Coordinates) : Prop :=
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


end OddWeirdTinyCase3Coordinates

namespace OddWeirdTinyCase3Coordinates

open Finset

private def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

private def tailMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => p * p
  | p, r + 2 => p * tailMinimum (p + 2) (r + 1)

theorem tailMinimum_mono {p q : ℕ} (h : p ≤ q) (r : ℕ) :
    tailMinimum p r ≤ tailMinimum q r := by
  induction r using Nat.twoStepInduction generalizing p q with
  | zero => simp [tailMinimum]
  | one => exact Nat.mul_le_mul h h
  | more r ih₁ ih₂ =>
    exact Nat.mul_le_mul h (ih₂ (by omega))

theorem tailMinimum_le_number {p : ℕ} {xs : Coordinates}
    (h : TailFits p xs) (rep : LastRepeated xs) : tailMinimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [tailMinimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,hq,hprime,hodd,he,ht⟩ := h
    cases xs with
    | nil =>
      have hx : p^2 ≤ q^e :=
        (Nat.pow_le_pow_left hpq 2).trans (Nat.pow_le_pow_right (by omega) rep)
      simpa [tailMinimum, number, pow_two] using hx
    | cons y ys =>
      have first : p ≤ q^e := hpq.trans (Nat.le_self_pow he.ne' q)
      have rest := (tailMinimum_mono (p:=p+2) (q:=q+2) (by omega) (y::ys).length).trans (ih ht rep)
      exact Nat.mul_le_mul first rest

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem index_one_le {p : ℕ} (hp : 0<p) (e : ℕ) : (1:ℚ) ≤ index p e := by
  have pos : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  rw [index,le_div_iff₀ pos,one_mul]
  exact_mod_cast powerSum_ge_pow p e

theorem coordinate_one_le {xs : Coordinates} (h : ∀ x ∈ xs, 0<x.1) :
    (1:ℚ) ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.prod_cons,one_mul] using
      mul_le_mul (index_one_le (h x (by simp)) x.2)
        (ih (fun y hy => h y (by simp [hy]))) (by norm_num : (0:ℚ)≤1)
        (index_nonneg x.1 x.2)

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

theorem index_mono_exponent {p : ℕ} (hp : 0<p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpow : (0:ℚ)<(p:ℚ)^e := pow_pos (by exact_mod_cast hp) _
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  rw [index,index,powerSum_succ_mul]
  push_cast
  rw [pow_succ,div_le_div_iff₀ hpow (mul_pos hpow hpq)]
  nlinarith

theorem index_antitone_base {p q e : ℕ} (hp : 0<p) (hpq : p≤q) :
    index q e ≤ index p e := by
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  have pp : (0:ℚ)<p := by exact_mod_cast hp
  have qq : (0:ℚ)<q := lt_of_lt_of_le pp hpq'
  have asSum (p e : ℕ) (hp : (0:ℚ)<p) :
      index p e = ∑ j ∈ range (e+1), (1/(p:ℚ))^j := by
    induction e with
    | zero => simp [index,powerSum]
    | succ e ih =>
      rw [sum_range_succ,←ih]
      dsimp [index]
      rw [powerSum_succ_mul]
      push_cast
      have hp0 : (p:ℚ)≠0 := ne_of_gt hp
      rw [one_div_pow,pow_succ]
      field_simp
  rw [asSum p e pp,asSum q e qq]
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le pp hpq') _

private def tailNum : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => p*tailNum (p+2) r

private def tailDen : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,r+1 => (p-1)*tailDen (p+2) r

theorem tailDen_pos {p : ℕ} (hp : 1<p) (r : ℕ) : 0<tailDen p r := by
  induction r generalizing p with
  | zero => simp [tailDen]
  | succ r ih => exact Nat.mul_pos (by omega) (ih (by omega))

theorem tailUpper_eq {p : ℕ} (hp : 1<p) (r : ℕ) :
    tailUpper p r = (tailNum p r:ℚ)/(tailDen p r:ℚ) := by
  induction r generalizing p with
  | zero => simp [tailUpper,tailNum,tailDen]
  | succ r ih =>
    rw [tailUpper,ih (by omega)]
    simp only [limitingIndex,tailNum,tailDen,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,
      div_mul_div_comm]

end OddWeirdTinyCase3Coordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search (3^4*7^1) (powerSum 3 4*powerSum 7 1) 9 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdTinyCase3Coordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdTinyCase3Coordinates

namespace OddWeirdTinyCase3Coordinates
open Finset
private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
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

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 := by
  have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, hthree, hodd.pos.ne'⟩
  let tail := n.primeFactors.erase 3
  have htail (p : ℕ) (hp' : p ∈ tail) : 5 ≤ p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
    have hmin := (Nat.prime_of_mem_primeFactors hmem).one_lt
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    omega
  have hlo : ∀ p ∈ tail, 3 ≤ p := fun p hp' => (show 3 ≤ 5 by decide).trans (htail p hp')
  have hn3 : 3 ∉ tail := Finset.notMem_erase _ _
  refine ⟨tail.sort.map (fun p => (p, n.factorization p)), ?_, ?_⟩
  · rw [primeCoordinates, ← Finset.insert_erase hp, Finset.sort_insert (· ≤ ·) hlo hn3]
    rfl
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact htail p ((Finset.mem_sort (· ≤ ·)).mp hp)

end OddWeirdTinyCase3Coordinates

namespace OddWeirdTinyCase3Coordinates
open Finset

theorem lastRepeated_of_max {xs : Coordinates} {q e : ℕ}
    (ho : xs.Pairwise (fun x y => x.1<y.1)) (mem : (q,e)∈xs)
    (max : ∀ x∈xs, x.1≤q) (rep : 2≤e) : LastRepeated xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    cases xs with
    | nil =>
      have h : (q,e)=x := by simpa using mem
      simpa [LastRepeated,←h] using rep
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
      have rest : (q,e)∈y::ys := by
        rcases List.mem_cons.mp mem with eq|h
        · have a := head y (by simp)
          have b := max y (by simp)
          rw [←eq] at a
          omega
        · exact h
      exact ih tail rest (fun z hz => max z (by simp [hz]))

theorem powerSum_three (a : ℕ) : 2*powerSum 3 a+1=3^(a+1) := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [powerSum_succ_mul,pow_succ]
    omega

end OddWeirdTinyCase3Coordinates






namespace OddWeirdTinyCase3Intervals

open Finset

private def represented (D : Finset ℕ) (u : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = u

private def central (D : Finset ℕ) (L : ℕ) : Prop :=
  ∀ u, L ≤ u → u + L ≤ ∑ d ∈ D, d → represented D u

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: rest => let bits := subsetBits rest; bits ||| (bits <<< d)

theorem represented_of_testBit {D : List ℕ} (distinct : D.Nodup) {u : ℕ}
    (hit : (subsetBits D).testBit u = true) : represented D.toFinset u := by
  induction D generalizing u with
  | nil =>
    change (1 : ℕ).testBit u = true at hit
    have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst u
    exact ⟨∅,empty_subset _,sum_empty⟩
  | cons d rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with without | ⟨le,withHead⟩
    · obtain ⟨S,sub,total⟩ := ih nodup without
      rw [List.toFinset_cons]
      exact ⟨S,sub.trans (subset_insert d rest.toFinset),total⟩
    · obtain ⟨S,sub,total⟩ := ih nodup withHead
      have freshS : d ∉ S := fun h => fresh (List.mem_toFinset.mp (sub h))
      rw [List.toFinset_cons]
      refine ⟨insert d S,insert_subset_insert d sub,?_⟩
      rw [sum_insert freshS,total]
      omega


end OddWeirdTinyCase3Intervals

namespace OddWeirdTinyCase3Residues

open OddWeirdTinyCase3Intervals Finset

private def prefixDivisors (n : ℕ) : List ℕ :=
  (List.range 147).filter (fun d => decide (0<d ∧ d∣n))

private def closed (n s : ℕ) : Bool :=
  let g := n.gcd s
  let bits := subsetBits (prefixDivisors n)
  decide (74≤g) || (decide (3<g) && (List.range (146/g+1)).all fun k => bits.testBit (g*k))

private theorem singleDivisor {b g E : ℕ} (bPos : 0<b) (hi : E<147) (pos : 0<E)
    (large : 74≤g) (base : g∣b) (excess : g∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  obtain ⟨k,eq⟩ := excess
  have one : k=1 := by
    by_contra! h
    have two : 2≤k := by
      by_contra! lt
      have zero : k=0 := by omega
      simp [zero] at eq
      omega
    have bigger := Nat.mul_le_mul large two
    omega
  refine ⟨{g},?_,by simpa [one] using eq.symm⟩
  exact Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨base,bPos.ne'⟩)

theorem closed_sound {n s b E : ℕ} (checked : closed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  let g := n.gcd s
  have base : g∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  simp only [closed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with large | ⟨gPos,table⟩
  · exact singleDivisor bPos small pos large base divides
  · change (List.range (146/g+1)).all (fun k => (subsetBits (prefixDivisors n)).testBit (g*k)) = true at table
    obtain ⟨k,rfl⟩ := divides
    have kBound : k≤146/g := (Nat.le_div_iff_mul_le (by omega : 0<g)).mpr (by
      change g*k<147 at small
      rw [Nat.mul_comm]
      omega)
    have inRange : k ∈ List.range (146/g+1) := List.mem_range.mpr (Nat.lt_succ_of_le kBound)
    have hit := List.all_eq_true.mp table k inRange
    obtain ⟨S,sub,total⟩ := represented_of_testBit (List.nodup_range.filter _) hit
    refine ⟨S,?_,total⟩
    intro d mem
    have recorded : d∈prefixDivisors n := List.mem_toFinset.mp (sub mem)
    have dvd : d∣n := (decide_eq_true_eq.mp (List.mem_filter.mp recorded).2).2
    exact Nat.mem_divisors.mpr ⟨dvd.trans prefixDivides,bPos.ne'⟩

end OddWeirdTinyCase3Residues


namespace OddWeirdTinyCase3Terminal

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => powerSum p e + p^(e+1)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1) = p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1) = powerSum p (e+1)+p^(e+1+1) := rfl
      _ = p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _ = p*(powerSum p e+p^(e+1))+1 := by ring
      _ = p*powerSum p (e+1)+1 := rfl

private def Tiny (cap b s q e : ℕ) : Prop :=
  b*q^e < cap ∧ 2*(b*q^e) < s*powerSum q e ∧ s*powerSum q e < 2*(b*q^e)+147

private theorem large_excess_mono {b s q e d : ℕ} (positive : 0 < q) (order : e ≤ d)
    (large : 2*(b*q^e)+147 ≤ s*powerSum q e) : 2*(b*q^d)+147 ≤ s*powerSum q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using large
  | succ k ih =>
    have exp : e+(k+1) = e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    have scaled := Nat.mul_le_mul_right q ih
    have bound : 147 ≤ 147*q := Nat.le_mul_of_pos_right _ positive
    calc
      2*(b*(q^(e+k)*q))+147 ≤ (2*(b*q^(e+k))+147)*q := by
        simp only [add_mul,Nat.mul_assoc]
        exact Nat.add_le_add_left bound _
      _ ≤ s*powerSum q (e+k)*q := scaled
      _ ≤ s*(q*powerSum q (e+k)+1) := by
        rw [mul_add,mul_one]
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          (Nat.le_add_right (s*powerSum q (e+k)*q) s)

/-- Start at exponent two. Stop as soon as the size cap fails or the excess is positive. -/
private def checkPowers (cap b s q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, e =>
      if cap ≤ b*q^e then true
      else if 2*(b*q^e) < s*powerSum q e then decide (2*(b*q^e)+147 ≤ s*powerSum q e)
      else checkPowers cap b s q fuel (e+1)

theorem checkPowers_sound {cap b s q fuel e : ℕ} (positive : 0 < q)
    (check : checkPowers cap b s q fuel e = true) : ∀ d ≥ e, ¬ Tiny cap b s q d := by
  induction fuel generalizing e with
  | zero => simp [checkPowers] at check
  | succ fuel ih =>
    intro d later tiny
    by_cases capEx : cap ≤ b*q^e
    · have large := capEx.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right positive later))
      exact (not_lt_of_ge large) tiny.1
    · by_cases goes : 2*(b*q^e) < s*powerSum q e
      · have large : 2*(b*q^e)+147 ≤ s*powerSum q e := by simpa [checkPowers,capEx,goes] using check
        exact (not_lt_of_ge (large_excess_mono positive later large)) tiny.2.2
      · have step : checkPowers cap b s q fuel (e+1) = true := by simpa [checkPowers,capEx,goes] using check
        by_cases same : d=e
        · subst d
          exact goes tiny.2.1
        · exact ih step d (by omega) tiny

private def lastPrime (b s : ℕ) : ℕ := 2*(s-b)/(2*b-s)+2

theorem lastPrime_eq {b s q : ℕ} (low : b ≤ s) (high : s ≤ 2*b)
    (given : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2) : q = lastPrime b s := by
  have converted : (lastPrime b s : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 := by
    unfold lastPrime
    push_cast [Nat.cast_sub low,Nat.cast_sub high]
    rfl
  exact_mod_cast given.trans converted.symm

/-- Advance the current number and its divisor sum by one exponent. -/
private def checkPowersRec (cap q s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, t =>
      if cap ≤ n then true
      else if 2*n < t then decide (2*n+147 ≤ t)
      else checkPowersRec cap q s fuel (n*q) (t*q+s)

private theorem checkPowersRec_eq (cap b s q fuel e : ℕ) :
    checkPowersRec cap q s fuel (b*q^e) (s*powerSum q e) = checkPowers cap b s q fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    have nextN : b*q^e*q = b*q^(e+1) := by rw [pow_succ,Nat.mul_assoc]
    have nextSum : s*powerSum q e*q+s = s*powerSum q (e+1) := by
      rw [powerSum_succ_mul]
      ring
    simp only [checkPowersRec,checkPowers,nextN,nextSum,ih]

private def checkTerminal (cap b s p : ℕ) : Bool :=
  let q := lastPrime b s
  decide (q < p) || checkPowersRec cap q s 44 (b*q^2) (s*powerSum q 2)

theorem checkTerminal_sound {cap b s p q e : ℕ} (check : checkTerminal cap b s p = true)
    (low : b ≤ s) (high : s ≤ 2*b) (qEq : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2)
    (lowerPrime : p ≤ q) (exponent : 2 ≤ e) : ¬ Tiny cap b s q e := by
  have eq := lastPrime_eq low high qEq
  unfold checkTerminal at check
  rw [← eq] at check
  simp only [checkPowersRec_eq,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with tooSmall | powers
  · exact (not_lt_of_ge lowerPrime tooSmall).elim
  · have positive : 0 < q := by
      rw [eq,lastPrime]
      exact Nat.zero_lt_succ _
    exact checkPowers_sound positive powers e exponent

end OddWeirdTinyCase3Terminal

namespace OddWeirdTinyCase3Arithmetic

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

private theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

private def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

end OddWeirdTinyCase3Arithmetic

namespace OddWeirdTinyCase3Floors

open OddWeirdTinyCase3Coordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdTinyCase3Arithmetic.primeTest p then p else advance fuel (p+1)

private theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

private theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((OddWeirdTinyCase3Arithmetic.primeTest_true p).mpr prime)
      exact ih (by omega)

private theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

private def minimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (advance 32 p)^2
  | p, r+2 => let q := advance 32 p; q*minimum (q+1) (r+1)

private def ceiling : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*ceiling (q+1) r

theorem minimum_mono_length {p : ℕ} (positive : 1 ≤ p) : Monotone (minimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero =>
    have qpos := positive.trans (advance_ge p 32)
    simpa only [minimum,one_pow] using Nat.pow_le_pow_left qpos 2
  | one =>
    have near := advance_ge (advance 32 p+1) 32
    have after : advance 32 p ≤ (advance 32 (advance 32 p+1))^2 :=
      (Nat.le_succ _).trans (near.trans (Nat.le_self_pow (by decide) _))
    simpa only [minimum,pow_two] using Nat.mul_le_mul_left (advance 32 p) after
  | more r _ ih =>
    simpa only [minimum] using Nat.mul_le_mul_left (advance 32 p) (ih (p:=advance 32 p+1) (by omega))

theorem minimum_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) (rep : LastRepeated xs) :
    minimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [minimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    cases xs with
    | nil =>
      have product := (Nat.pow_le_pow_left lower 2).trans (Nat.pow_le_pow_right prime.pos rep)
      simpa [minimum,number] using product
    | cons y ys =>
      have base := lower.trans (Nat.le_self_pow positive.ne' q)
      have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest) rep
      exact Nat.mul_le_mul base tail

theorem ceiling_nonneg {p : ℕ} (positive : 1 < p) (r : ℕ) : 0 ≤ ceiling p r := by
  induction r generalizing p with
  | zero => simp [ceiling]
  | succ r ih =>
    have qpos := positive.trans_le (advance_ge p 32)
    exact mul_nonneg (limitingIndex_nonneg qpos) (ih (by omega))

theorem prod_le_ceiling {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ ceiling p xs.length := by
  induction xs generalizing p with
  | nil => simp [ceiling]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

theorem feasible {m s p : ℕ} {xs : Coordinates} {C : ℚ} (mPos : 0 < m) (pPos : 1 < p)
    (cover : (s:ℚ)/m ≤ C) (fit : TailFits p xs) (rep : LastRepeated xs)
    (size : m*number xs < 10^21) (abundant : 2*(m*number xs) < s*divisorSum xs) :
    m*minimum p xs.length < 10^21 ∧ 2 < C*ceiling p xs.length := by
  refine ⟨(Nat.mul_le_mul_left m (minimum_le fit rep)).trans_lt size,?_⟩
  have positive : 0 < m*number xs := Nat.mul_pos mPos (number_pos (tail_primes fit))
  have ratio : (2:ℚ) < ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast positive)]
    exact_mod_cast abundant
  have rearranged : ((s*divisorSum xs:ℕ):ℚ)/((m*number xs:ℕ):ℚ) =
      (s:ℚ)/m * (xs.map fun x => index x.1 x.2).prod := by
    rw [coordinate_index_eq]
    push_cast
    rw [div_mul_div_comm]
  rw [rearranged] at ratio
  exact ratio.trans_le (mul_le_mul cover (prod_le_ceiling pPos fit)
    (coordinate_prod_nonneg xs) (le_trans (by positivity) cover))

private def possible (base p r : ℕ) (upper : ℚ) : Prop :=
  base*minimum p r < 10^21 ∧ 2 < upper*ceiling p r

private instance (base p r : ℕ) (upper : ℚ) : Decidable (possible base p r upper) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem firstPrimeBelowNineteen (r : ℕ) (rLo : 5 ≤ r) (rHi : r ≤ 12) :
    ¬ possible (3^8) 19 r (3/2) := by
  interval_cases r <;> decide +kernel

theorem afterFiveBelowOneHundredFive (r : ℕ) (rLo : 4 ≤ r) (rHi : r ≤ 13) :
    ¬ possible (3^5*5) 105 r (15/8) := by
  interval_cases r <;> decide +kernel

theorem boundSecondPrime (p r : ℕ) (pCases : p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17)
    (rLo : 4 ≤ r) (rHi : r ≤ 11) :
    let cutoff := if p=7 then 47 else if p=11 then 31 else 29
    ¬ possible (3^8*p) cutoff r ((3/2)*(p:ℚ)/(p-1)) := by
  rcases pCases with rfl | rfl | rfl | rfl <;> interval_cases r <;> decide +kernel

theorem specialPairLength (r : ℕ) (rLo : 3 ≤ r) (rHi : r ≤ 11) :
    possible (3^8*17*23) 25 r ((3/2)*(17/16)*(23/22)) → r = 7 := by
  interval_cases r <;> decide +kernel

theorem specialPairThirdPrime : ¬ possible (3^8*17*23) 31 7 ((3/2)*(17/16)*(23/22)) := by
  decide +kernel

theorem specialPairImpossible (a b c : ℕ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (size : 3^8*17^a*23^b*29^c*minimum 31 6 < 10^21)
    (abundance : 2 < (3/2)*index 17 a*index 23 b*index 29 c*ceiling 31 6) : False := by
  have excludes (a0 b0 c0 : ℕ) (ha : a0 ≤ a) (hb : b0 ≤ b) (hc : c0 ≤ c)
      (large : 10^21 ≤ 3^8*17^a0*23^b0*29^c0*minimum 31 6) : False := by
    exact size.not_ge (large.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha))
        (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc))))
  have aSmall : a ≤ 2 := by
    by_contra! h
    exact excludes 3 1 1 (by omega) bp cp (by decide +kernel)
  have bSmall : b ≤ 2 := by
    by_contra! h
    exact excludes 1 3 1 ap (by omega) cp (by decide +kernel)
  have cSmall : c ≤ 2 := by
    by_contra! h
    exact excludes 1 1 3 ap bp (by omega) (by decide +kernel)
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals
    first
    | exact abundance.not_ge (by decide +kernel)
    | exact size.not_ge (by decide +kernel)

end OddWeirdTinyCase3Floors

namespace OddWeirdTinyCase3Floors

open OddWeirdTinyCase3Coordinates

private def numerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * numerator (q+1) r

private def denominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * denominator (q+1) r

theorem denominator_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<denominator p r := by
  induction r generalizing p with
  | zero => simp [denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem ceiling_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    ceiling p r = (numerator p r : ℚ) / denominator p r := by
  induction r generalizing p with
  | zero => simp [ceiling,numerator,denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [ceiling,numerator,denominator]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)] <;> rfl

end OddWeirdTinyCase3Floors

namespace OddWeirdTinyCase3Floors

private def encodedAdvances : ℕ := 3191625899939981136322454631748419334970917974506736574612983370178193977180316812787976688361892203146826282547449566601237215519168548374386683986351410594246259041121277553776543614676147861983572849396882957225696403213078033900601724017588416118087027517633111768191950734066320479457603099103851293676033297127083704932050177099802495045704163485761763530689597527492571039449919010766292961213442506238901305382749968191918150216368681407441160353745903501121333304440922561516675446816816340987786730079781180766964051102891873232044308343197117818737724411904283879287784282348372704147310924898002130280660216044620948028370320944927170764284921758026975504426010964334919836093549803816800716531037651880919521199481947762079018442382984163559382449317971546686795680806606428611315329915833458761406074432668596550864685543662426377033924760229771272852677240689761123636706199990503145825684750324642252531871762161692943033346688180245916746927623476475798360689874775086762598150635357794252980780728464747741668622827104147474666806212222535700624144631309950898997052824903437944370757470172802943932193612781031804565991559021350898103088121474206549514838227124359365079418430352575673032762014869985921921435158173540578157847318414599326319831566840541138818358987531435208764160557243893568432748560648733536231330542902921304017647770750550935048655787982039293862675053401083272952212467721132966399142165839252874688241656038780232145835483835555884030312328496915496788277591286968855450297186788870957225188263908663855268119592359019536436894758291327802631678557987586903350854065089027466882006639617364450450038471548389601535327409089085956217628639482327957473119021120226339051702972138093564257192972813700722784176915414096961320971856797608432835468445089428283676195502871178353955178391364100130591232549176684680747986529006278912770429618405340817970907196346367770820679272711332359516871679731404343398543020420372881850172609919125705991267982040246152488447235809729234441984568282197709326325245057792603681629111078023457221366579960091297371520731497362572140565008431817190879448281923218454861994318379920707062658787611324717625453955606795881526006623170764896070833153499092386555780282576003788358354130478817295290077791903899733564144501186777822775874311737682711752467251979011724055525121318046672217823458788119585782085484285733663049957682401471491878177901719302236821414108704703136061888870929746091154493018935504335702359275662892903556217272445469456011320285679791990695068251062492956821815628917585976830916156630569826988996034376833897290139013583779254605085550299226133625675010192011094047968016689340279763218129277334974264078249733827801751985163962075761622913979256079766459183446695020730676708174822123921655997166937905205707997100022919895533306833391941382717557095952686906663386539523901990743705227517833372735952518943312076177625014010432364590603918333941628919719170855935655385045358218291038988959118784896024102902242133346570130982742449637442067858455281772728083564501966378679617505148086494935408403269004230805247236301980564419246719060268749797349868210980116197477524876738336554782402778529049099351234365311139526068582580985116312358916565990947915065959096133117532227666375531650156660741940002698049355997566684093244777297777735898213442696576979619575130536800323461138970841090

private def tableAdvance (p : ℕ) : ℕ := (encodedAdvances >>> (11*p)) % 2048

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tableChecked :
    (List.range 1024).all (fun p => decide (tableAdvance p = advance 32 p)) = true := by decide +kernel

private def cachedAdvance (p : ℕ) : ℕ :=
  if p < 1024 then tableAdvance p else advance 32 p

private theorem cachedAdvance_eq (p : ℕ) : cachedAdvance p = advance 32 p := by
  unfold cachedAdvance
  split
  · rename_i small
    exact decide_eq_true_eq.mp (List.all_eq_true.mp tableChecked p (List.mem_range.mpr small))
  · rfl

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdTinyCase3Arithmetic.primeTest p = true := by
  change (if OddWeirdTinyCase3Arithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdTinyCase3Arithmetic.primeTest p = true
  by_cases test : OddWeirdTinyCase3Arithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdTinyCase3Arithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdTinyCase3Arithmetic.primeTest_true]
  · exact OddWeirdTinyCase3Arithmetic.primeTest_true p

private def cachedMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (cachedAdvance p)^2
  | p, r+2 => let q := cachedAdvance p; q*cachedMinimum (q+1) (r+1)

private def cachedNumerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; q*cachedNumerator (q+1) r

private def cachedDenominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; (q-1)*cachedDenominator (q+1) r

theorem cachedMinimum_eq (p r : ℕ) : cachedMinimum p r = minimum p r := by
  induction r using Nat.twoStepInduction generalizing p with
  | zero => rfl
  | one => simp [cachedMinimum,minimum,cachedAdvance_eq]
  | more r _ ih => simp only [cachedMinimum,minimum,cachedAdvance_eq,ih]

theorem cachedNumerator_eq (p r : ℕ) : cachedNumerator p r = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedNumerator,numerator,cachedAdvance_eq,ih]

theorem cachedDenominator_eq (p r : ℕ) : cachedDenominator p r = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedDenominator,denominator,cachedAdvance_eq,ih]

end OddWeirdTinyCase3Floors

namespace OddWeirdTinyCase3Arithmetic

open OddWeirdTinyCase3Coordinates OddWeirdTinyCase3Floors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdTinyCase3Terminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdTinyCase3Terminal.Tiny (10^21) b s q e

/-- The first `r` remaining factors belong to the base. The last factor is repeated. -/
private def Search (n s p r : ℕ) : Prop :=
  ∀ xs : Coordinates, xs.length = r → ∀ q e : ℕ, 2 ≤ e →
    TailFits p (xs ++ [(q,e)]) → ¬ Candidate (n*number xs) (s*divisorSum xs) q e

private def Power (n s p e r : ℕ) : Prop :=
  ∀ a, e ≤ a → Search (n*p^a) (s*powerSum p a) (p+2) r

private theorem last_repeated (xs : Coordinates) {q e : ℕ} (rep : 2 ≤ e) :
    LastRepeated (xs ++ [(q,e)]) := by
  induction xs with
  | nil => simpa [LastRepeated] using rep
  | cons x xs ih =>
    cases xs with
    | nil => simpa [LastRepeated] using rep
    | cons y ys => simpa [LastRepeated] using ih

private theorem samePowerSum (q e : ℕ) : OddWeirdTinyCase3Terminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdTinyCase3Terminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdTinyCase3Terminal.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.2.1
  simp only [Nat.mul_assoc] at actual
  exact (not_lt_of_ge total) actual

private theorem number_le_sigma (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [number_cons,divisorSum,List.map_cons,List.prod_cons] at ⊢ ih
    exact Nat.mul_le_mul (powerSum_ge_pow x.1 x.2) ih

theorem close_high {n s p r : ℕ} (bound : 2*n ≤ s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  have le := Nat.mul_le_mul bound (number_le_sigma xs)
  simp only [Nat.mul_assoc] at le
  exact (not_le_of_gt candidate.2.2.1) le

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdTinyCase3Residues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdTinyCase3Terminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.2.1
  have cap : total<twice+147 := candidate.2.2.2.2.2.2
  have basePos : 0<base := by have := candidate.2.2.1; omega
  have intoBase : a∣base := first.trans (dvd_mul_right _ _)
  have gNum : g∣base := (Nat.gcd_dvd_left _ _).trans intoBase
  have gSum : g∣sigma := (Nat.gcd_dvd_right _ _).trans (second.trans (dvd_mul_right _ _))
  have gTwice : g∣twice := dvd_mul_of_dvd_right (gNum.trans (dvd_mul_right _ _)) _
  have gTotal : g∣total := gSum.trans (dvd_mul_right _ _)
  have positive : 0<total-twice := by omega
  have small : total-twice<147 := by omega
  exact candidate.1 (OddWeirdTinyCase3Residues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdTinyCase3Residues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdTinyCase3Residues.closed n s=true) : Power n s p e r := by
  intro a _
  exact close_common check (dvd_mul_right _ _) (dvd_mul_right _ _)

private theorem prefix_index (n s : ℕ) (xs : Coordinates) :
    ((s*divisorSum xs:ℕ):ℚ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem close_low {n s p r : ℕ} (positive : 1 < p)
    (bound : s*numerator p (r+1) ≤ 2*n*denominator p (r+1)) : Search n s p r := by
  intro xs count q e repeated fits candidate
  let tail := xs ++ [(q,e)]
  have length : tail.length = r+1 := by simp [tail,count]
  have hn : 0<n := by
    by_contra! h
    have zero : n=0 := by omega
    have absurd := candidate.2.2.1
    simp [zero] at absurd
  have denom : 0<n*denominator p (r+1) := Nat.mul_pos hn (denominator_pos positive _)
  have upper : (s:ℚ)/n * ceiling p (r+1) ≤ 2 := by
    rw [ceiling_eq positive _, div_mul_div_comm]
    have pos : (0:ℚ) < n*denominator p (r+1) := by exact_mod_cast denom
    rw [div_le_iff₀ pos]
    exact_mod_cast (show s*numerator p (r+1) ≤ 2*(n*denominator p (r+1)) by
      simpa only [Nat.mul_assoc] using bound)
  have ratio := prod_le_ceiling positive fits
  change (tail.map fun x => index x.1 x.2).prod ≤ ceiling p tail.length at ratio
  rw [length] at ratio
  have limit := (mul_le_mul_of_nonneg_left ratio (show 0≤(s:ℚ)/n by positivity)).trans upper
  have actual := candidate.2.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdTinyCase3Terminal.powerSum q e at actual
  have full : 2*(n*number tail) < s*divisorSum tail := by
    simpa only [tail,totalNumber,totalSigma,Nat.mul_assoc] using actual
  have nTail : 0<n*number tail := Nat.mul_pos hn (number_pos (tail_primes fits))
  have excessive : (2:ℚ) < ((s*divisorSum tail:ℕ):ℚ)/((n*number tail:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast nTail)]
    exact_mod_cast full
  rw [prefix_index] at excessive
  exact (not_lt_of_ge limit) excessive

private theorem prefix_high_mono (n s p : ℕ) {e a : ℕ} (order : e≤a)
    (bound : 2*(n*p^e) ≤ s*powerSum p e) : 2*(n*p^a) ≤ s*powerSum p a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using bound
  | succ k ih =>
    have exp : e+(k+1)=e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    calc
      2*(n*(p^(e+k)*p)) = (2*(n*p^(e+k)))*p := by ac_rfl
      _ ≤ (s*powerSum p (e+k))*p := Nat.mul_le_mul_right p ih
      _ = s*(p*powerSum p (e+k)) := by ac_rfl
      _ ≤ s*(p*powerSum p (e+k)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem close_power_high {n s p e r : ℕ} (bound : 2*(n*p^e) ≤ s*powerSum p e) :
    Power n s p e r := by
  intro a order
  exact close_high (prefix_high_mono n s p order bound)

theorem close_power_size {n s p e r : ℕ} (positive : 0 < p)
    (bound : 10^21 ≤ (n*p^e)*minimum (p+2) (r+1)) : Power n s p e r := by
  intro a order
  have advanced := Nat.mul_le_mul_left n (Nat.pow_le_pow_right positive order)
  exact close_size (bound.trans (Nat.mul_le_mul_right _ advanced))

theorem close_power_low {n s p e r : ℕ} (positive : 1 < p)
    (bound : s*p*numerator (p+2) (r+1) ≤ 2*n*(p-1)*denominator (p+2) (r+1)) :
    Power n s p e r := by
  intro a _
  apply close_low (by omega : 1 < p+2)
  have hp : (1:ℚ) < p := by exact_mod_cast positive
  have hp0 : 0<p := by omega
  have h := index_le_limitingIndex (p:=p) (e:=a) positive
  unfold index limitingIndex at h
  rw [div_le_div_iff₀ (pow_pos (by exact_mod_cast hp0) _) (sub_pos.mpr hp)] at h
  have geom : powerSum p a*(p-1) ≤ p*p^a := by
    exact_mod_cast (show (powerSum p a : ℚ)*((p-1:ℕ):ℚ) ≤ (p:ℚ)*(p:ℚ)^a by
      rwa [Nat.cast_sub (by omega : 1≤p),Nat.cast_one])
  have le : (s*powerSum p a*numerator (p+2) (r+1))*(p-1) ≤
      (2*(n*p^a)*denominator (p+2) (r+1))*(p-1) := by
    calc
      _ = (s*numerator (p+2) (r+1))*(powerSum p a*(p-1)) := by ac_rfl
      _ ≤ (s*numerator (p+2) (r+1))*(p*p^a) := Nat.mul_le_mul_left _ geom
      _ = (s*p*numerator (p+2) (r+1))*p^a := by ac_rfl
      _ ≤ (2*n*(p-1)*denominator (p+2) (r+1))*p^a := Nat.mul_le_mul_right _ bound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right le (by omega : 0 < p-1)

theorem close_terminal {n s p : ℕ} (check : OddWeirdTinyCase3Terminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdTinyCase3Terminal.checkTerminal_sound check current.2.1 current.2.2.1.le
    current.2.2.2.1 lower repeated current.2.2.2.2

theorem split_power {n s p e r : ℕ}
    (fixed : Search (n*p^e) (s*powerSum p e) (p+2) r)
    (higher : Power n s p (e+1) r) : Power n s p e r := by
  intro a order
  by_cases equal : a=e
  · subst a
    exact fixed
  · exact higher a (by omega)

theorem split_prime {n s p r : ℕ} (odd : Odd p)
    (skip : Search n s (p+2) (r+1)) (take : p.Prime → Power n s p 1 r) :
    Search n s p (r+1) := by
  intro xs length q e repeated fits candidate
  cases xs with
  | nil => simp at length
  | cons x xs =>
    rcases x with ⟨p',a⟩
    obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
    by_cases same : p'=p
    · subst p'
      have size : xs.length = r := by simpa using length
      apply take prime a positive xs size q e repeated rest
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
    · have separated : p+2 ≤ p' := by
        obtain ⟨u,hu⟩ := odd
        obtain ⟨v,hv⟩ := odd'
        omega
      exact skip ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

theorem split_jump {n s p r B : ℕ} (oddB : Odd B) (bound : 2*n*B ≤ s*(1+B))
    (after : Search n s (B+2) (r+1)) : Search n s p (r+1) := by
  by_cases high : 2*n ≤ s
  · exact close_high high
  · intro xs length q e repeated fits candidate
    cases xs with
    | nil => simp at length
    | cons x xs =>
      rcases x with ⟨p',a⟩
      obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
      by_cases inside : p' ≤ B
      · let k := 2*n-s
        have eq : 2*n = s+k := by dsimp [k]; omega
        have boundary := bound
        rw [eq,Nat.add_mul,Nat.mul_add,Nat.mul_one] at boundary
        have gap : k*B ≤ s := by omega
        have step := (Nat.mul_le_mul_left k inside).trans gap
        have initial : 2*(n*p'^1) ≤ s*powerSum p' 1 := by
          calc
            2*(n*p'^1) = s*p' + k*p' := by rw [pow_one,← Nat.mul_assoc,eq,Nat.add_mul]
            _ ≤ s*p'+s := Nat.add_le_add_left step _
            _ = s*powerSum p' 1 := by simp [powerSum,Nat.mul_add,Nat.add_comm]
        have size : xs.length = r := by simpa using length
        apply close_power_high initial a positive xs size q e repeated rest
        simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
      · have separated : B+2 ≤ p' := by
          obtain ⟨u,hu⟩ := oddB
          obtain ⟨v,hv⟩ := odd'
          omega
        exact after ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

private def terminal (n s p : ℕ) : Bool :=
  OddWeirdTinyCase3Residues.closed n s || OddWeirdTinyCase3Terminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdTinyCase3Terminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdTinyCase3Terminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
    have prime : q.Prime := fits.2.2.1
    have result := (primeFast_true q).mpr prime
    simp [←eq,result] at composite

private inductive State where
  | scan (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

private def State.Closed : State → Prop
  | .scan n s p r => Search n s p r
  | .power n s p e r => Power n s p e r


open OddWeirdTinyCase3Coordinates OddWeirdTinyCase3Floors ArithmeticFunction Finset

private theorem noFiveBase {b q e : ℕ} (three : 3 ∣ b) (noFive : ¬ 5 ∣ b)
    (prime : q.Prime) (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card) :
    ∃ ys : Coordinates, primeCoordinates b = (3,b.factorization 3)::ys ∧
      4 ≤ ys.length ∧ TailFits 7 (ys++[(q,e)]) ∧
      PrimeCoordinates ((3,b.factorization 3)::(ys++[(q,e)])) := by
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  obtain ⟨ys,coords,minimum⟩ := primeCoordinates_three oddB three
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul oddB.pos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have baseCard := primeCoordinates_length b
  rw [coords,List.length_cons] at baseCard
  have slotsLo : 4 ≤ ys.length := by omega
  have inBase (x : ℕ×ℕ) (mem : x∈ys) : x∈primeCoordinates b := by rw [coords]; simp [mem]
  have lower x (mem : x∈ys) : 7≤x.1 := by
    have five := minimum x mem
    have xOdd := primeCoordinates_odd oddB (inBase x mem)
    have neq : x.1 ≠ 5 := by
      intro eq
      have divides := (Nat.mem_primeFactors.mp (mem_primeCoordinates.mp (inBase x mem)).1).2.1
      exact noFive (by simpa only [eq] using divides)
    obtain ⟨k,hk⟩ := xOdd
    omega
  have qLarge : 7≤q := by
    cases ys with
    | nil => simp at slotsLo
    | cons x ys =>
      have mem := inBase x (by simp)
      have below := largest x.1 (mem_primeCoordinates.mp mem).1
      exact (lower x (by simp)).trans below.le
  have sorted := primeCoordinates_pairwise b
  rw [coords] at sorted
  have suffixOrder : (ys++[(q,e)]).Pairwise (fun a z => a.1<z.1) := by
    refine List.pairwise_append.mpr ⟨(List.pairwise_cons.mp sorted).2,by simp,?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact largest x.1 (mem_primeCoordinates.mp (inBase x hx)).1
  have factors (x : ℕ×ℕ) (mem : x∈ys++[(q,e)]) : x.1.Prime ∧ Odd x.1 ∧ 0<x.2 := by
    rcases List.mem_append.mp mem with left | right
    · have h := inBase x left
      exact ⟨(primeCoordinates_prime_pos h).1,primeCoordinates_odd oddB h,(primeCoordinates_prime_pos h).2⟩
    · rw [List.mem_singleton.mp right]
      exact ⟨prime,oddQ,by omega⟩
  have fit : TailFits 7 (ys++[(q,e)]) := by
    refine tailFits_of_sorted (by decide) (fun x mem => ?_) factors suffixOrder
    rcases List.mem_append.mp mem with left | right
    · exact lower x left
    · simpa only [List.mem_singleton.mp right] using qLarge
  refine ⟨ys,coords,slotsLo,fit,fun x mem => ?_,List.pairwise_cons.mpr ⟨?_,suffixOrder⟩⟩
  · rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.prime_three
    · exact (factors x rest).1
  · intro x mem
    rcases List.mem_append.mp mem with left | right
    · have low := lower x left
      omega
    · rw [List.mem_singleton.mp right]
      omega

theorem prefixTinyImpossible {b q e v : ℕ} {allowed : ℕ → Prop}
    (branches : ∀ r : ℕ, 4≤r → r≤11 → allowed (r+2) → Search (3^v) (powerSum 3 v) 7 r)
    (value : b.factorization 3=v) (lower : 3≤v) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (count : allowed (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (noSubset : ¬∃ S⊆b.divisors,∑ d∈S,(d:ℤ)=(sigma 1 (b*q^e):ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 147) : False := by
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  obtain ⟨ys,coords,slotsLo,fits,_⟩ := noFiveBase three noFive prime largest repeatPower odd many
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^v*number ys=b := by
    simpa only [coords,number_cons,value] using numCoordinates
  have cardinal : (b*q^e).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e≠0) prime,Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have exactCount : (b*q^e).primeFactors.card=ys.length+2 := by
    have baseCard := primeCoordinates_length b
    rw [coords,List.length_cons] at baseCard
    omega
  have allowedHere : allowed (ys.length+2) := exactCount ▸ count
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 13≤ys.length+1 by omega)
    have huge : 10^21≤3^3*minimum 7 13 := by decide +kernel
    have scale := Nat.pow_le_pow_right (by decide : 0 < 3) lower
    have final : 3^3*minimum 7 13≤b*q^e := by
      calc
        _ ≤ 3^v*(number ys*q^e) := Nat.mul_le_mul scale (minTail.trans right)
        _ = _ := by rw [← Nat.mul_assoc, num]
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  rw [value] at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdTinyCase3Terminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨?_,?_,?_,?_,bound,?_,?_⟩
    · rintro ⟨S,sub,total⟩
      apply noSubset
      refine ⟨S,sub,?_⟩
      have order : 2*(b*q^e) ≤ sigma 1 (b*q^e) := by
        exact_mod_cast (show 2*((b*q^e:ℕ):ℤ)≤(sigma 1 (b*q^e):ℤ) by omega)
      rw [← Nat.cast_sum,total,← sumMul,Int.ofNat_sub order]
      push_cast <;> rfl
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdTinyCase3Terminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdTinyCase3Terminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdTinyCase3Arithmetic

namespace OddWeirdTinyCase3Arithmetic
open OddWeirdTinyCase3Coordinates
open OddWeirdTinyCase3Floors OddWeirdTinyCase3Residues

/-
A faster evaluator for the same certificates, with its own soundness proof.
Cheap bounds run first, the divisor table uses odd divisors only, and small
primes are read from a bitmap. Written with Claude Code.
-/

private def fbits (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | f+1, d, b => cond (Nat.beq (n%d) 0) (fbits n f (d+2) (b ||| b <<< d)) (fbits n f (d+2) b)
private def fall (g b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => cond (Nat.beq ((b >>> (g*k)) % 2) 1) (fall g b k) false
private def fclosed (n s : ℕ) : Bool :=
  cond (Nat.ble 74 (Nat.gcd n s)) true (cond (Nat.ble (Nat.gcd n s) 3) false
    (fall (Nat.gcd n s) (fbits n 73 1 1) (146/(Nat.gcd n s)+1)))
private def fadv (p : ℕ) : ℕ := cond (Nat.ble 1024 p) (advance 32 p) ((encodedAdvances >>> (11*p)) % 2048)
private def fmin : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => Nat.rec ((fadv p)^2) (fun _ _ => fadv p * fmin r (fadv p+1)) r
private def fnum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => fadv p * fnum r (fadv p+1)
private def fden : ℕ → ℕ → ℕ
  | 0, _ => 1
  | r+1, p => (fadv p-1) * fden r (fadv p+1)
private def fterm (n s p : ℕ) : Bool :=
  OddWeirdTinyCase3Terminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdTinyCase3Terminal.lastPrime n s)))
private def fsimple : State → Bool
  | .scan n s p r => Nat.ble (2*n) s || (Nat.ble (10^21) (n*fmin (r+1) p) ||
      ((Nat.ble 2 p && Nat.ble (s*fnum (r+1) p) (2*n*fden (r+1) p)) || fclosed n s))
  | .power n s p e r => Nat.ble (2*(n*p^e)) (s*powerSum p e) ||
      ((Nat.ble 1 p && Nat.ble (10^21) ((n*p^e)*fmin (r+1) (p+2))) ||
      ((Nat.ble 2 p && Nat.ble (s*p*fnum (r+1) (p+2)) (2*n*(p-1)*fden (r+1) (p+2))) || fclosed n s))
private theorem fbits_sound {n : ℕ} (nPos : 0 < n) : ∀ (f d b : ℕ), 0 < d →
    (∀ u, b.testBit u = true → ∃ S ⊆ n.divisors, (∀ x ∈ S, x < d) ∧ ∑ x ∈ S, x = u) →
    ∀ u, (fbits n f d b).testBit u = true → ∃ S ⊆ n.divisors, ∑ x ∈ S, x = u := by
  intro f
  induction f with
  | zero =>
    intro d b _ inv u hit
    obtain ⟨S,sub,_,total⟩ := inv u hit
    exact ⟨S,sub,total⟩
  | succ f ih =>
    intro d b dPos inv u hit
    have weaker : ∀ u, b.testBit u = true →
        ∃ S ⊆ n.divisors, (∀ x ∈ S, x < d+2) ∧ ∑ x ∈ S, x = u := by
      intro v hv
      obtain ⟨S,sub,small,total⟩ := inv v hv
      exact ⟨S,sub,fun x hx => (small x hx).trans (by omega),total⟩
    rw [fbits] at hit
    cases test : Nat.beq (n%d) 0 with
    | false =>
      rw [test] at hit
      exact ih (d+2) b (by omega) weaker u hit
    | true =>
      rw [test] at hit
      refine ih (d+2) (b ||| b <<< d) (by omega) ?_ u hit
      intro v hv
      simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq] at hv
      rcases hv with old | ⟨le,new⟩
      · exact weaker v old
      · obtain ⟨S,sub,small,total⟩ := inv _ new
        have fresh : d ∉ S := fun h => (lt_irrefl d) (small d h)
        have dvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true test)
        refine ⟨insert d S,?_,?_,?_⟩
        · exact Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd,nPos.ne'⟩) sub
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · omega
          · exact (small x hx).trans (by omega)
        · rw [Finset.sum_insert fresh,total]
          omega

private theorem fall_sound {g b : ℕ} : ∀ {m : ℕ}, fall g b m = true → ∀ k < m, b.testBit (g*k) = true := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
    intro check k hk
    rw [fall] at check
    cases test : Nat.beq ((b >>> (g*m)) % 2) 1 with
    | false => rw [test] at check; exact absurd check (by simp)
    | true =>
      rw [test] at check
      by_cases same : k = m
      · subst same
        have bit := Nat.eq_of_beq_eq_true test
        rw [Nat.testBit_eq_decide_div_mod_eq,← Nat.shiftRight_eq_div_pow]
        exact decide_eq_true bit
      · exact ih check k (by omega)

private theorem fclosed_sound {n s b E : ℕ} (checked : fclosed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  have nPos : 0 < n := Nat.pos_of_dvd_of_pos prefixDivides bPos
  have base : n.gcd s∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  rw [fclosed] at checked
  cases large : Nat.ble 74 (Nat.gcd n s) with
  | true => exact singleDivisor bPos small pos (Nat.le_of_ble_eq_true large) base divides
  | false =>
    rw [large] at checked
    cases tiny : Nat.ble (Nat.gcd n s) 3 with
    | true => rw [tiny] at checked; exact absurd checked (by simp)
    | false =>
      rw [tiny] at checked
      have gPos : 0 < n.gcd s := Nat.gcd_pos_of_pos_left _ nPos
      obtain ⟨k,rfl⟩ := divides
      have kBound : k ≤ 146/n.gcd s := (Nat.le_div_iff_mul_le gPos).mpr (by
        rw [Nat.mul_comm]; omega)
      have hit := fall_sound checked k (Nat.lt_succ_of_le kBound)
      obtain ⟨S,sub,total⟩ := fbits_sound nPos 73 1 1 (by decide) (by
        intro u hu
        have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hu
        subst eq
        exact ⟨∅,Finset.empty_subset _,by simp,by simp⟩) _ hit
      exact ⟨S,sub.trans (Nat.divisors_subset_of_dvd bPos.ne' prefixDivides),total⟩

private theorem fclose_common {a b n s p r : ℕ} (check : fclosed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdTinyCase3Terminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.2.1
  have cap : total<twice+147 := candidate.2.2.2.2.2.2
  have basePos : 0<base := by have := candidate.2.2.1; omega
  have intoBase : a∣base := first.trans (dvd_mul_right _ _)
  have gNum : g∣base := (Nat.gcd_dvd_left _ _).trans intoBase
  have gSum : g∣sigma := (Nat.gcd_dvd_right _ _).trans (second.trans (dvd_mul_right _ _))
  have gTwice : g∣twice := dvd_mul_of_dvd_right (gNum.trans (dvd_mul_right _ _)) _
  have gTotal : g∣total := gSum.trans (dvd_mul_right _ _)
  have positive : 0<total-twice := by omega
  have small : total-twice<147 := by omega
  exact candidate.1 (fclosed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem fadv_eq (p : ℕ) : fadv p = advance 32 p := by
  rw [← cachedAdvance_eq,fadv]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,cachedAdvance,if_neg (not_lt_of_ge large)]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    simp only [cond_false,cachedAdvance,if_pos small,tableAdvance]

private theorem fmin_eq (r p : ℕ) : fmin r p = minimum p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    cases r with
    | zero => simp only [fmin,minimum,fadv_eq]
    | succ r => simp only [fmin,minimum,fadv_eq] at ih ⊢; rw [← ih]

private theorem fnum_eq (r p : ℕ) : fnum r p = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fnum,numerator,fadv_eq,ih]

private theorem fden_eq (r p : ℕ) : fden r p = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [fden,denominator,fadv_eq,ih]

private theorem fterm_sound {n s p : ℕ} (verified : fterm n s p = true) : Search n s p 0 := by
  simp only [fterm,Bool.or_eq_true] at verified
  rcases verified with arithmetic | common | composite
  · exact terminal_sound (by simp only [terminal,arithmetic,Bool.or_true,Bool.true_or])
  · exact fclose_common common (dvd_refl _) (dvd_refl _)
  · exact terminal_sound (by simp only [terminal,composite,Bool.or_true])

private theorem fsimple_sound {st : State} (verified : fsimple st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | size | ⟨positive,low⟩ | common
    · exact close_high high
    · exact close_size size
    · exact close_low positive low
    · exact fclose_common common (dvd_refl _) (dvd_refl _)
  | power n s p e r =>
    simp only [fsimple,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,fmin_eq,fnum_eq,fden_eq] at verified
    rcases verified with high | ⟨positive,size⟩ | ⟨positive,low⟩ | common
    · exact close_power_high high
    · exact close_power_size positive size
    · exact close_power_low positive low
    · intro a _
      exact fclose_common common (dvd_mul_right _ _) (dvd_mul_right _ _)

/- Skip composites before splitting. The table need not return an actual prime:
it suffices that the next possible prime is at least the returned bound. -/
private theorem advance_search {n s p r : ℕ}
    (after : Search n s (fadv p) (r+1)) : Search n s p (r+1) := by
  intro xs length q e repeated fits
  apply after xs length q e repeated
  cases xs with
  | nil => simp at length
  | cons a xs =>
    rcases a with ⟨t,k⟩
    rw [fadv_eq]
    exact ⟨advance_le fits.1 fits.2.2.1 32, fits.2⟩

private theorem coarse_minimum (p r : ℕ) : p^(r+2) ≤ minimum p (r+1) := by
  induction r generalizing p with
  | zero => exact Nat.pow_le_pow_left (advance_ge p 32) 2
  | succ r ih =>
    have hp := advance_ge p 32
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul hp ((Nat.pow_le_pow_left (hp.trans (Nat.le_succ _)) _).trans (ih _))

/- At the penultimate prime, bound all higher powers by size before
computing the last prime. For this test even q ≥ p + 2 is enough. -/
private def lastPowers (n s p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, a =>
    let x := n*p^a
    let y := s*powerSum p a
    decide (10^21 ≤ x*(p+2)^2) || decide (2*x ≤ y) ||
      (fterm x y (p+2) && lastPowers n s p fuel (a+1))

private theorem lastPowers_sound {n s p fuel a : ℕ} (hp : 0 < p)
    (verified : lastPowers n s p fuel a = true) : Power n s p a 0 := by
  induction fuel generalizing a with
  | zero => simp [lastPowers] at verified
  | succ fuel ih =>
    simp only [lastPowers,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at verified
    rcases verified with (size | high) | branch
    · exact close_power_size hp (size.trans (Nat.mul_le_mul_left _ (coarse_minimum (p+2) 0)))
    · exact close_power_high high
    · exact split_power (fterm_sound branch.1) (ih branch.2)

private def prefixHigh (n s p : ℕ) : Bool := decide (2*n*p ≤ s*(1+p))

/- In the final two slots, q and t are lower bounds for the two remaining
primes. The second is repeated. One table lookup per bound suffices for
both size and abundancy, and nearly always the size bound forces exponent 1. -/
private def pairs (n s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, p =>
    let q := fadv p
    let t := fadv (q+1)
    decide (10^21 ≤ n*(q*t^2)) || decide (s*(q*t) ≤ 2*n*((q-1)*(t-1))) ||
      (decide (Odd q) && pairs n s fuel (q+2) &&
       (if 10^21 ≤ n*q^2*(q+2)^2 then fterm (n*q) (s*(1+q)) (q+2)
        else lastPowers n s q 44 1))

private theorem pairs_sound {n s p fuel : ℕ} (hp : 1 < p)
    (ok : pairs n s fuel p = true) : Search n s p 1 := by
  induction fuel generalizing p with
  | zero => simp [pairs] at ok
  | succ fuel ih =>
    simp only [pairs,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with (size | low) | step
    · apply close_size
      simpa only [minimum,fadv_eq] using size
    · apply close_low hp
      simpa only [numerator,denominator,Nat.mul_one,fadv_eq] using low
    · have hq : 0 < fadv p := by
        rw [fadv_eq]
        exact (Nat.zero_lt_of_lt hp).trans_le (advance_ge p 32)
      apply advance_search
      apply split_prime step.1.1 (ih (by omega) step.1.2)
      intro _
      have h := step.2
      split at h
      · rename_i bound
        apply split_power
        · simpa only [pow_one,powerSum,Nat.zero_add] using fterm_sound h
        · exact close_power_size hq (bound.trans (Nat.mul_le_mul_left _ (coarse_minimum _ 0)))
      · exact lastPowers_sound hq h

private def automatic : ℕ → State → Bool
  | _, .scan n s p 0 => fterm n s p
  | _, .power n s p e 0 => decide (0 < p) && lastPowers n s p 44 e
  | 0, st => fsimple st
  | fuel+1, .power n s p e (r+1) => fsimple (.power n s p e (r+1)) ||
      (automatic fuel (.scan (n*p^e) (s*powerSum p e) (p+2) (r+1)) &&
        automatic fuel (.power n s p (e+1) (r+1)))
  | fuel+1, .scan n s p (r+1) =>
      decide (10^21 ≤ n*p^(r+3)) || fsimple (.scan n s p (r+1)) ||
      if prefixHigh n s p then
        let high := 2*((s/(2*n-s)-1)/2)+1
        decide (Odd high) && prefixHigh n s high && automatic fuel (.scan n s (high+2) (r+1))
      else if r = 0 then decide (1 < p) && pairs n s 1500 p
      else
        let q := fadv p
        decide (Odd q) && automatic fuel (.scan n s (q+2) (r+1)) &&
          automatic fuel (.power n s q 1 r)

theorem automatic_sound {fuel : ℕ} {st : State} (verified : automatic fuel st = true) :
    st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r =>
      cases r with
      | zero =>
        simp only [automatic,Bool.and_eq_true,decide_eq_true_eq] at verified
        exact lastPowers_sound verified.1 verified.2
      | succ r => exact fsimple_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r => exact fsimple_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      cases r with
      | zero =>
        simp only [automatic,Bool.and_eq_true,decide_eq_true_eq] at verified
        exact lastPowers_sound verified.1 verified.2
      | succ r =>
        simp only [automatic,Bool.or_eq_true,Bool.and_eq_true] at verified
        rcases verified with simple | branch
        · exact fsimple_sound simple
        · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r =>
        simp only [automatic,Bool.or_eq_true,decide_eq_true_eq] at verified
        rcases verified with (size | simple) | branch
        · exact close_size (size.trans (Nat.mul_le_mul_left _ (coarse_minimum p (r+1))))
        · exact fsimple_sound simple
        · by_cases upper : prefixHigh n s p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at branch
            exact split_jump branch.1.1 branch.1.2 (ih branch.2)
          · rw [if_neg upper] at branch
            by_cases last : r = 0
            · subst r
              simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at branch
              exact pairs_sound branch.1 branch.2
            · simp only [if_neg last,Bool.and_eq_true,decide_eq_true_eq] at branch
              exact advance_search (split_prime branch.1.1 (ih branch.1.2) (fun _ => ih branch.2))

private theorem advance_to {n s p q r : ℕ} (eq : fadv p = q)
    (after : Search n s q (r+1)) : Search n s p (r+1) := by
  apply advance_search
  rw [eq]
  exact after

end OddWeirdTinyCase3Arithmetic

open OddWeirdTinyCase3Arithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem length6 : (State.scan 729 1093 7 6).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 954261 1888704 19 3 (by decide +kernel)
  have h2 := power 16222437 32212896 139 1 2 (by decide +kernel)
  have h3 := power 16222437 32212896 149 1 2 (by decide +kernel)
  have h4 := power 16222437 32212896 151 1 2 (by decide +kernel)
  have h5 := power 16222437 32212896 157 1 2 (by decide +kernel)
  have h6 := power 16222437 32212896 163 1 2 (by decide +kernel)
  have h7 := power 16222437 32212896 167 1 2 (by decide +kernel)
  have h8 := power 16222437 32212896 173 1 2 (by decide +kernel)
  have h9 := power 16222437 32212896 179 1 2 (by decide +kernel)
  have h10 := power 16222437 32212896 181 1 2 (by decide +kernel)
  have h11 := power 16222437 32212896 191 1 2 (by decide +kernel)
  have h12 := power 16222437 32212896 193 1 2 (by decide +kernel)
  have h13 := power 16222437 32212896 197 1 2 (by decide +kernel)
  have h14 := power 16222437 32212896 199 1 2 (by decide +kernel)
  have h15 := power 16222437 32212896 211 1 2 (by decide +kernel)
  have h16 := power 16222437 32212896 223 1 2 (by decide +kernel)
  have h17 := power 16222437 32212896 227 1 2 (by decide +kernel)
  have h18 := power 16222437 32212896 229 1 2 (by decide +kernel)
  have h19 := power 16222437 32212896 233 1 2 (by decide +kernel)
  have h20 := power 16222437 32212896 239 1 2 (by decide +kernel)
  have h21 := power 16222437 32212896 241 1 2 (by decide +kernel)
  have h22 := power 16222437 32212896 251 1 2 (by decide +kernel)
  have h23 := power 16222437 32212896 257 1 2 (by decide +kernel)
  have h24 := power 16222437 32212896 263 1 2 (by decide +kernel)
  have h25 := power 16222437 32212896 269 1 2 (by decide +kernel)
  have h26 := power 16222437 32212896 271 1 2 (by decide +kernel)
  have h27 := power 16222437 32212896 277 1 2 (by decide +kernel)
  have h28 := power 16222437 32212896 281 1 2 (by decide +kernel)
  have h29 := power 16222437 32212896 283 1 2 (by decide +kernel)
  have h30 := power 16222437 32212896 293 1 2 (by decide +kernel)
  have h31 := power 16222437 32212896 307 1 2 (by decide +kernel)
  have h32 := power 16222437 32212896 311 1 2 (by decide +kernel)
  have h33 := power 16222437 32212896 313 1 2 (by decide +kernel)
  have h34 := power 16222437 32212896 317 1 2 (by decide +kernel)
  have h35 := power 16222437 32212896 331 1 2 (by decide +kernel)
  have h36 := power 16222437 32212896 337 1 2 (by decide +kernel)
  have h37 := power 16222437 32212896 347 1 2 (by decide +kernel)
  have h38 := power 16222437 32212896 349 1 2 (by decide +kernel)
  have h39 := power 16222437 32212896 353 1 2 (by decide +kernel)
  have h40 := power 16222437 32212896 359 1 2 (by decide +kernel)
  have h41 := power 16222437 32212896 367 1 2 (by decide +kernel)
  have h42 := power 16222437 32212896 373 1 2 (by decide +kernel)
  have h43 := power 16222437 32212896 379 1 2 (by decide +kernel)
  have h44 := power 16222437 32212896 383 1 2 (by decide +kernel)
  have h45 := power 16222437 32212896 389 1 2 (by decide +kernel)
  have h46 := power 16222437 32212896 397 1 2 (by decide +kernel)
  have h47 := power 16222437 32212896 401 1 2 (by decide +kernel)
  have h48 := power 16222437 32212896 409 1 2 (by decide +kernel)
  have h49 := power 16222437 32212896 419 1 2 (by decide +kernel)
  have h50 := power 16222437 32212896 421 1 2 (by decide +kernel)
  have h51 := scan 16222437 32212896 423 3 (by decide +kernel)
  have h52 := split_prime (n := 16222437) (s := 32212896) (p := 421) (r := 2) (by decide) h51 (fun _ => h50)
  have h53 := split_prime (n := 16222437) (s := 32212896) (p := 419) (r := 2) (by decide) h52 (fun _ => h49)
  have h54 := advance_search (n := 16222437) (s := 32212896) (p := 411) (r := 2) h53
  have h55 := split_prime (n := 16222437) (s := 32212896) (p := 409) (r := 2) (by decide) h54 (fun _ => h48)
  have h56 := advance_search (n := 16222437) (s := 32212896) (p := 403) (r := 2) h55
  have h57 := split_prime (n := 16222437) (s := 32212896) (p := 401) (r := 2) (by decide) h56 (fun _ => h47)
  have h58 := advance_search (n := 16222437) (s := 32212896) (p := 399) (r := 2) h57
  have h59 := split_prime (n := 16222437) (s := 32212896) (p := 397) (r := 2) (by decide) h58 (fun _ => h46)
  have h60 := advance_search (n := 16222437) (s := 32212896) (p := 391) (r := 2) h59
  have h61 := split_prime (n := 16222437) (s := 32212896) (p := 389) (r := 2) (by decide) h60 (fun _ => h45)
  have h62 := advance_search (n := 16222437) (s := 32212896) (p := 385) (r := 2) h61
  have h63 := split_prime (n := 16222437) (s := 32212896) (p := 383) (r := 2) (by decide) h62 (fun _ => h44)
  have h64 := advance_search (n := 16222437) (s := 32212896) (p := 381) (r := 2) h63
  have h65 := split_prime (n := 16222437) (s := 32212896) (p := 379) (r := 2) (by decide) h64 (fun _ => h43)
  have h66 := advance_search (n := 16222437) (s := 32212896) (p := 375) (r := 2) h65
  have h67 := split_prime (n := 16222437) (s := 32212896) (p := 373) (r := 2) (by decide) h66 (fun _ => h42)
  have h68 := advance_search (n := 16222437) (s := 32212896) (p := 369) (r := 2) h67
  have h69 := split_prime (n := 16222437) (s := 32212896) (p := 367) (r := 2) (by decide) h68 (fun _ => h41)
  have h70 := advance_search (n := 16222437) (s := 32212896) (p := 361) (r := 2) h69
  have h71 := split_prime (n := 16222437) (s := 32212896) (p := 359) (r := 2) (by decide) h70 (fun _ => h40)
  have h72 := advance_search (n := 16222437) (s := 32212896) (p := 355) (r := 2) h71
  have h73 := split_prime (n := 16222437) (s := 32212896) (p := 353) (r := 2) (by decide) h72 (fun _ => h39)
  have h74 := advance_search (n := 16222437) (s := 32212896) (p := 351) (r := 2) h73
  have h75 := split_prime (n := 16222437) (s := 32212896) (p := 349) (r := 2) (by decide) h74 (fun _ => h38)
  have h76 := split_prime (n := 16222437) (s := 32212896) (p := 347) (r := 2) (by decide) h75 (fun _ => h37)
  have h77 := advance_search (n := 16222437) (s := 32212896) (p := 339) (r := 2) h76
  have h78 := split_prime (n := 16222437) (s := 32212896) (p := 337) (r := 2) (by decide) h77 (fun _ => h36)
  have h79 := advance_search (n := 16222437) (s := 32212896) (p := 333) (r := 2) h78
  have h80 := split_prime (n := 16222437) (s := 32212896) (p := 331) (r := 2) (by decide) h79 (fun _ => h35)
  have h81 := advance_search (n := 16222437) (s := 32212896) (p := 319) (r := 2) h80
  have h82 := split_prime (n := 16222437) (s := 32212896) (p := 317) (r := 2) (by decide) h81 (fun _ => h34)
  have h83 := advance_search (n := 16222437) (s := 32212896) (p := 315) (r := 2) h82
  have h84 := split_prime (n := 16222437) (s := 32212896) (p := 313) (r := 2) (by decide) h83 (fun _ => h33)
  have h85 := split_prime (n := 16222437) (s := 32212896) (p := 311) (r := 2) (by decide) h84 (fun _ => h32)
  have h86 := advance_search (n := 16222437) (s := 32212896) (p := 309) (r := 2) h85
  have h87 := split_prime (n := 16222437) (s := 32212896) (p := 307) (r := 2) (by decide) h86 (fun _ => h31)
  have h88 := advance_search (n := 16222437) (s := 32212896) (p := 295) (r := 2) h87
  have h89 := split_prime (n := 16222437) (s := 32212896) (p := 293) (r := 2) (by decide) h88 (fun _ => h30)
  have h90 := advance_search (n := 16222437) (s := 32212896) (p := 285) (r := 2) h89
  have h91 := split_prime (n := 16222437) (s := 32212896) (p := 283) (r := 2) (by decide) h90 (fun _ => h29)
  have h92 := split_prime (n := 16222437) (s := 32212896) (p := 281) (r := 2) (by decide) h91 (fun _ => h28)
  have h93 := advance_search (n := 16222437) (s := 32212896) (p := 279) (r := 2) h92
  have h94 := split_prime (n := 16222437) (s := 32212896) (p := 277) (r := 2) (by decide) h93 (fun _ => h27)
  have h95 := advance_search (n := 16222437) (s := 32212896) (p := 273) (r := 2) h94
  have h96 := split_prime (n := 16222437) (s := 32212896) (p := 271) (r := 2) (by decide) h95 (fun _ => h26)
  have h97 := split_prime (n := 16222437) (s := 32212896) (p := 269) (r := 2) (by decide) h96 (fun _ => h25)
  have h98 := advance_search (n := 16222437) (s := 32212896) (p := 265) (r := 2) h97
  have h99 := split_prime (n := 16222437) (s := 32212896) (p := 263) (r := 2) (by decide) h98 (fun _ => h24)
  have h100 := advance_search (n := 16222437) (s := 32212896) (p := 259) (r := 2) h99
  have h101 := split_prime (n := 16222437) (s := 32212896) (p := 257) (r := 2) (by decide) h100 (fun _ => h23)
  have h102 := advance_search (n := 16222437) (s := 32212896) (p := 253) (r := 2) h101
  have h103 := split_prime (n := 16222437) (s := 32212896) (p := 251) (r := 2) (by decide) h102 (fun _ => h22)
  have h104 := advance_search (n := 16222437) (s := 32212896) (p := 243) (r := 2) h103
  have h105 := split_prime (n := 16222437) (s := 32212896) (p := 241) (r := 2) (by decide) h104 (fun _ => h21)
  have h106 := split_prime (n := 16222437) (s := 32212896) (p := 239) (r := 2) (by decide) h105 (fun _ => h20)
  have h107 := advance_search (n := 16222437) (s := 32212896) (p := 235) (r := 2) h106
  have h108 := split_prime (n := 16222437) (s := 32212896) (p := 233) (r := 2) (by decide) h107 (fun _ => h19)
  have h109 := advance_search (n := 16222437) (s := 32212896) (p := 231) (r := 2) h108
  have h110 := split_prime (n := 16222437) (s := 32212896) (p := 229) (r := 2) (by decide) h109 (fun _ => h18)
  have h111 := split_prime (n := 16222437) (s := 32212896) (p := 227) (r := 2) (by decide) h110 (fun _ => h17)
  have h112 := advance_search (n := 16222437) (s := 32212896) (p := 225) (r := 2) h111
  have h113 := split_prime (n := 16222437) (s := 32212896) (p := 223) (r := 2) (by decide) h112 (fun _ => h16)
  have h114 := advance_search (n := 16222437) (s := 32212896) (p := 213) (r := 2) h113
  have h115 := split_prime (n := 16222437) (s := 32212896) (p := 211) (r := 2) (by decide) h114 (fun _ => h15)
  have h116 := advance_search (n := 16222437) (s := 32212896) (p := 201) (r := 2) h115
  have h117 := split_prime (n := 16222437) (s := 32212896) (p := 199) (r := 2) (by decide) h116 (fun _ => h14)
  have h118 := split_prime (n := 16222437) (s := 32212896) (p := 197) (r := 2) (by decide) h117 (fun _ => h13)
  have h119 := advance_search (n := 16222437) (s := 32212896) (p := 195) (r := 2) h118
  have h120 := split_prime (n := 16222437) (s := 32212896) (p := 193) (r := 2) (by decide) h119 (fun _ => h12)
  have h121 := split_prime (n := 16222437) (s := 32212896) (p := 191) (r := 2) (by decide) h120 (fun _ => h11)
  have h122 := advance_search (n := 16222437) (s := 32212896) (p := 183) (r := 2) h121
  have h123 := split_prime (n := 16222437) (s := 32212896) (p := 181) (r := 2) (by decide) h122 (fun _ => h10)
  have h124 := split_prime (n := 16222437) (s := 32212896) (p := 179) (r := 2) (by decide) h123 (fun _ => h9)
  have h125 := advance_search (n := 16222437) (s := 32212896) (p := 175) (r := 2) h124
  have h126 := split_prime (n := 16222437) (s := 32212896) (p := 173) (r := 2) (by decide) h125 (fun _ => h8)
  have h127 := advance_search (n := 16222437) (s := 32212896) (p := 169) (r := 2) h126
  have h128 := split_prime (n := 16222437) (s := 32212896) (p := 167) (r := 2) (by decide) h127 (fun _ => h7)
  have h129 := advance_search (n := 16222437) (s := 32212896) (p := 165) (r := 2) h128
  have h130 := split_prime (n := 16222437) (s := 32212896) (p := 163) (r := 2) (by decide) h129 (fun _ => h6)
  have h131 := advance_search (n := 16222437) (s := 32212896) (p := 159) (r := 2) h130
  have h132 := split_prime (n := 16222437) (s := 32212896) (p := 157) (r := 2) (by decide) h131 (fun _ => h5)
  have h133 := advance_search (n := 16222437) (s := 32212896) (p := 153) (r := 2) h132
  have h134 := split_prime (n := 16222437) (s := 32212896) (p := 151) (r := 2) (by decide) h133 (fun _ => h4)
  have h135 := split_prime (n := 16222437) (s := 32212896) (p := 149) (r := 2) (by decide) h134 (fun _ => h3)
  have h136 := advance_search (n := 16222437) (s := 32212896) (p := 141) (r := 2) h135
  have h137 := split_prime (n := 16222437) (s := 32212896) (p := 139) (r := 2) (by decide) h136 (fun _ => h2)
  have h138 := split_jump (n := 16222437) (s := 32212896) (p := 19) (B := 137) (r := 2) (by decide) (by decide) h137
  have h139 := power 56133 104928 17 3 3 (by decide +kernel)
  have h140 := split_power (n := 56133) (s := 104928) (p := 17) (e := 2) (r := 3) h138 h139
  have h141 := split_power (n := 56133) (s := 104928) (p := 17) (e := 1) (r := 3) h1 h140
  have h142 := power 1066527 2098560 61 1 2 (by decide +kernel)
  have h143 := power 71457309 142702080 673 1 1 (by decide +kernel)
  have h144 := power 71457309 142702080 677 1 1 (by decide +kernel)
  have h145 := power 71457309 142702080 683 1 1 (by decide +kernel)
  have h146 := power 71457309 142702080 691 1 1 (by decide +kernel)
  have h147 := power 71457309 142702080 701 1 1 (by decide +kernel)
  have h148 := power 71457309 142702080 709 1 1 (by decide +kernel)
  have h149 := power 71457309 142702080 719 1 1 (by decide +kernel)
  have h150 := power 71457309 142702080 727 1 1 (by decide +kernel)
  have h151 := power 71457309 142702080 733 1 1 (by decide +kernel)
  have h152 := power 71457309 142702080 739 1 1 (by decide +kernel)
  have h153 := power 71457309 142702080 743 1 1 (by decide +kernel)
  have h154 := power 71457309 142702080 751 1 1 (by decide +kernel)
  have h155 := power 71457309 142702080 757 1 1 (by decide +kernel)
  have h156 := power 71457309 142702080 761 1 1 (by decide +kernel)
  have h157 := power 71457309 142702080 769 1 1 (by decide +kernel)
  have h158 := power 71457309 142702080 773 1 1 (by decide +kernel)
  have h159 := power 71457309 142702080 787 1 1 (by decide +kernel)
  have h160 := power 71457309 142702080 797 1 1 (by decide +kernel)
  have h161 := power 71457309 142702080 809 1 1 (by decide +kernel)
  have h162 := power 71457309 142702080 811 1 1 (by decide +kernel)
  have h163 := power 71457309 142702080 821 1 1 (by decide +kernel)
  have h164 := power 71457309 142702080 823 1 1 (by decide +kernel)
  have h165 := power 71457309 142702080 827 1 1 (by decide +kernel)
  have h166 := power 71457309 142702080 829 1 1 (by decide +kernel)
  have h167 := power 71457309 142702080 839 1 1 (by decide +kernel)
  have h168 := power 71457309 142702080 853 1 1 (by decide +kernel)
  have h169 := power 71457309 142702080 857 1 1 (by decide +kernel)
  have h170 := power 71457309 142702080 859 1 1 (by decide +kernel)
  have h171 := power 71457309 142702080 863 1 1 (by decide +kernel)
  have h172 := power 71457309 142702080 877 1 1 (by decide +kernel)
  have h173 := power 71457309 142702080 881 1 1 (by decide +kernel)
  have h174 := power 71457309 142702080 883 1 1 (by decide +kernel)
  have h175 := power 71457309 142702080 887 1 1 (by decide +kernel)
  have h176 := power 71457309 142702080 907 1 1 (by decide +kernel)
  have h177 := power 71457309 142702080 911 1 1 (by decide +kernel)
  have h178 := power 71457309 142702080 919 1 1 (by decide +kernel)
  have h179 := power 71457309 142702080 929 1 1 (by decide +kernel)
  have h180 := power 71457309 142702080 937 1 1 (by decide +kernel)
  have h181 := power 71457309 142702080 941 1 1 (by decide +kernel)
  have h182 := power 71457309 142702080 947 1 1 (by decide +kernel)
  have h183 := power 71457309 142702080 953 1 1 (by decide +kernel)
  have h184 := power 71457309 142702080 967 1 1 (by decide +kernel)
  have h185 := power 71457309 142702080 971 1 1 (by decide +kernel)
  have h186 := power 71457309 142702080 977 1 1 (by decide +kernel)
  have h187 := power 71457309 142702080 983 1 1 (by decide +kernel)
  have h188 := power 71457309 142702080 991 1 1 (by decide +kernel)
  have h189 := power 71457309 142702080 997 1 1 (by decide +kernel)
  have h190 := power 71457309 142702080 1009 1 1 (by decide +kernel)
  have h191 := power 71457309 142702080 1013 1 1 (by decide +kernel)
  have h192 := power 71457309 142702080 1019 1 1 (by decide +kernel)
  have h193 := power 71457309 142702080 1021 1 1 (by decide +kernel)
  have h194 := power 71457309 142702080 1031 1 1 (by decide +kernel)
  have h195 := power 71457309 142702080 1033 1 1 (by decide +kernel)
  have h196 := power 71457309 142702080 1039 1 1 (by decide +kernel)
  have h197 := power 71457309 142702080 1049 1 1 (by decide +kernel)
  have h198 := power 71457309 142702080 1051 1 1 (by decide +kernel)
  have h199 := power 71457309 142702080 1061 1 1 (by decide +kernel)
  have h200 := power 71457309 142702080 1063 1 1 (by decide +kernel)
  have h201 := power 71457309 142702080 1069 1 1 (by decide +kernel)
  have h202 := power 71457309 142702080 1087 1 1 (by decide +kernel)
  have h203 := power 71457309 142702080 1091 1 1 (by decide +kernel)
  have h204 := power 71457309 142702080 1093 1 1 (by decide +kernel)
  have h205 := power 71457309 142702080 1097 1 1 (by decide +kernel)
  have h206 := power 71457309 142702080 1103 1 1 (by decide +kernel)
  have h207 := power 71457309 142702080 1109 1 1 (by decide +kernel)
  have h208 := power 71457309 142702080 1117 1 1 (by decide +kernel)
  have h209 := power 71457309 142702080 1123 1 1 (by decide +kernel)
  have h210 := power 71457309 142702080 1129 1 1 (by decide +kernel)
  have h211 := power 71457309 142702080 1151 1 1 (by decide +kernel)
  have h212 := power 71457309 142702080 1153 1 1 (by decide +kernel)
  have h213 := power 71457309 142702080 1163 1 1 (by decide +kernel)
  have h214 := power 71457309 142702080 1171 1 1 (by decide +kernel)
  have h215 := power 71457309 142702080 1181 1 1 (by decide +kernel)
  have h216 := power 71457309 142702080 1187 1 1 (by decide +kernel)
  have h217 := power 71457309 142702080 1193 1 1 (by decide +kernel)
  have h218 := power 71457309 142702080 1201 1 1 (by decide +kernel)
  have h219 := power 71457309 142702080 1213 1 1 (by decide +kernel)
  have h220 := power 71457309 142702080 1217 1 1 (by decide +kernel)
  have h221 := power 71457309 142702080 1223 1 1 (by decide +kernel)
  have h222 := power 71457309 142702080 1229 1 1 (by decide +kernel)
  have h223 := power 71457309 142702080 1231 1 1 (by decide +kernel)
  have h224 := power 71457309 142702080 1237 1 1 (by decide +kernel)
  have h225 := power 71457309 142702080 1249 1 1 (by decide +kernel)
  have h226 := power 71457309 142702080 1259 1 1 (by decide +kernel)
  have h227 := power 71457309 142702080 1277 1 1 (by decide +kernel)
  have h228 := power 71457309 142702080 1279 1 1 (by decide +kernel)
  have h229 := power 71457309 142702080 1283 1 1 (by decide +kernel)
  have h230 := power 71457309 142702080 1289 1 1 (by decide +kernel)
  have h231 := power 71457309 142702080 1291 1 1 (by decide +kernel)
  have h232 := power 71457309 142702080 1297 1 1 (by decide +kernel)
  have h233 := power 71457309 142702080 1301 1 1 (by decide +kernel)
  have h234 := power 71457309 142702080 1303 1 1 (by decide +kernel)
  have h235 := power 71457309 142702080 1307 1 1 (by decide +kernel)
  have h236 := power 71457309 142702080 1319 1 1 (by decide +kernel)
  have h237 := power 71457309 142702080 1321 1 1 (by decide +kernel)
  have h238 := power 71457309 142702080 1327 1 1 (by decide +kernel)
  have h239 := power 71457309 142702080 1361 1 1 (by decide +kernel)
  have h240 := power 71457309 142702080 1367 1 1 (by decide +kernel)
  have h241 := power 71457309 142702080 1373 1 1 (by decide +kernel)
  have h242 := power 71457309 142702080 1381 1 1 (by decide +kernel)
  have h243 := power 71457309 142702080 1399 1 1 (by decide +kernel)
  have h244 := power 71457309 142702080 1409 1 1 (by decide +kernel)
  have h245 := power 71457309 142702080 1423 1 1 (by decide +kernel)
  have h246 := power 71457309 142702080 1427 1 1 (by decide +kernel)
  have h247 := power 71457309 142702080 1429 1 1 (by decide +kernel)
  have h248 := power 71457309 142702080 1433 1 1 (by decide +kernel)
  have h249 := power 71457309 142702080 1439 1 1 (by decide +kernel)
  have h250 := power 71457309 142702080 1447 1 1 (by decide +kernel)
  have h251 := power 71457309 142702080 1451 1 1 (by decide +kernel)
  have h252 := power 71457309 142702080 1453 1 1 (by decide +kernel)
  have h253 := power 71457309 142702080 1459 1 1 (by decide +kernel)
  have h254 := power 71457309 142702080 1471 1 1 (by decide +kernel)
  have h255 := power 71457309 142702080 1481 1 1 (by decide +kernel)
  have h256 := power 71457309 142702080 1483 1 1 (by decide +kernel)
  have h257 := power 71457309 142702080 1487 1 1 (by decide +kernel)
  have h258 := power 71457309 142702080 1489 1 1 (by decide +kernel)
  have h259 := power 71457309 142702080 1493 1 1 (by decide +kernel)
  have h260 := power 71457309 142702080 1499 1 1 (by decide +kernel)
  have h261 := power 71457309 142702080 1511 1 1 (by decide +kernel)
  have h262 := power 71457309 142702080 1523 1 1 (by decide +kernel)
  have h263 := power 71457309 142702080 1531 1 1 (by decide +kernel)
  have h264 := power 71457309 142702080 1543 1 1 (by decide +kernel)
  have h265 := power 71457309 142702080 1549 1 1 (by decide +kernel)
  have h266 := power 71457309 142702080 1553 1 1 (by decide +kernel)
  have h267 := power 71457309 142702080 1559 1 1 (by decide +kernel)
  have h268 := power 71457309 142702080 1567 1 1 (by decide +kernel)
  have h269 := power 71457309 142702080 1571 1 1 (by decide +kernel)
  have h270 := power 71457309 142702080 1579 1 1 (by decide +kernel)
  have h271 := power 71457309 142702080 1583 1 1 (by decide +kernel)
  have h272 := power 71457309 142702080 1597 1 1 (by decide +kernel)
  have h273 := scan 71457309 142702080 1599 2 (by decide +kernel)
  have h274 := split_prime (n := 71457309) (s := 142702080) (p := 1597) (r := 1) (by decide) h273 (fun _ => h272)
  have h275 := advance_to (n := 71457309) (s := 142702080) (p := 1585) (r := 1) (q := 1597) (by decide +kernel) h274
  have h276 := split_prime (n := 71457309) (s := 142702080) (p := 1583) (r := 1) (by decide) h275 (fun _ => h271)
  have h277 := advance_to (n := 71457309) (s := 142702080) (p := 1581) (r := 1) (q := 1583) (by decide +kernel) h276
  have h278 := split_prime (n := 71457309) (s := 142702080) (p := 1579) (r := 1) (by decide) h277 (fun _ => h270)
  have h279 := advance_to (n := 71457309) (s := 142702080) (p := 1573) (r := 1) (q := 1579) (by decide +kernel) h278
  have h280 := split_prime (n := 71457309) (s := 142702080) (p := 1571) (r := 1) (by decide) h279 (fun _ => h269)
  have h281 := advance_to (n := 71457309) (s := 142702080) (p := 1569) (r := 1) (q := 1571) (by decide +kernel) h280
  have h282 := split_prime (n := 71457309) (s := 142702080) (p := 1567) (r := 1) (by decide) h281 (fun _ => h268)
  have h283 := advance_to (n := 71457309) (s := 142702080) (p := 1561) (r := 1) (q := 1567) (by decide +kernel) h282
  have h284 := split_prime (n := 71457309) (s := 142702080) (p := 1559) (r := 1) (by decide) h283 (fun _ => h267)
  have h285 := advance_to (n := 71457309) (s := 142702080) (p := 1555) (r := 1) (q := 1559) (by decide +kernel) h284
  have h286 := split_prime (n := 71457309) (s := 142702080) (p := 1553) (r := 1) (by decide) h285 (fun _ => h266)
  have h287 := advance_to (n := 71457309) (s := 142702080) (p := 1551) (r := 1) (q := 1553) (by decide +kernel) h286
  have h288 := split_prime (n := 71457309) (s := 142702080) (p := 1549) (r := 1) (by decide) h287 (fun _ => h265)
  have h289 := advance_to (n := 71457309) (s := 142702080) (p := 1545) (r := 1) (q := 1549) (by decide +kernel) h288
  have h290 := split_prime (n := 71457309) (s := 142702080) (p := 1543) (r := 1) (by decide) h289 (fun _ => h264)
  have h291 := advance_to (n := 71457309) (s := 142702080) (p := 1533) (r := 1) (q := 1543) (by decide +kernel) h290
  have h292 := split_prime (n := 71457309) (s := 142702080) (p := 1531) (r := 1) (by decide) h291 (fun _ => h263)
  have h293 := advance_to (n := 71457309) (s := 142702080) (p := 1525) (r := 1) (q := 1531) (by decide +kernel) h292
  have h294 := split_prime (n := 71457309) (s := 142702080) (p := 1523) (r := 1) (by decide) h293 (fun _ => h262)
  have h295 := advance_to (n := 71457309) (s := 142702080) (p := 1513) (r := 1) (q := 1523) (by decide +kernel) h294
  have h296 := split_prime (n := 71457309) (s := 142702080) (p := 1511) (r := 1) (by decide) h295 (fun _ => h261)
  have h297 := advance_to (n := 71457309) (s := 142702080) (p := 1501) (r := 1) (q := 1511) (by decide +kernel) h296
  have h298 := split_prime (n := 71457309) (s := 142702080) (p := 1499) (r := 1) (by decide) h297 (fun _ => h260)
  have h299 := advance_to (n := 71457309) (s := 142702080) (p := 1495) (r := 1) (q := 1499) (by decide +kernel) h298
  have h300 := split_prime (n := 71457309) (s := 142702080) (p := 1493) (r := 1) (by decide) h299 (fun _ => h259)
  have h301 := advance_to (n := 71457309) (s := 142702080) (p := 1491) (r := 1) (q := 1493) (by decide +kernel) h300
  have h302 := split_prime (n := 71457309) (s := 142702080) (p := 1489) (r := 1) (by decide) h301 (fun _ => h258)
  have h303 := split_prime (n := 71457309) (s := 142702080) (p := 1487) (r := 1) (by decide) h302 (fun _ => h257)
  have h304 := advance_to (n := 71457309) (s := 142702080) (p := 1485) (r := 1) (q := 1487) (by decide +kernel) h303
  have h305 := split_prime (n := 71457309) (s := 142702080) (p := 1483) (r := 1) (by decide) h304 (fun _ => h256)
  have h306 := split_prime (n := 71457309) (s := 142702080) (p := 1481) (r := 1) (by decide) h305 (fun _ => h255)
  have h307 := advance_to (n := 71457309) (s := 142702080) (p := 1473) (r := 1) (q := 1481) (by decide +kernel) h306
  have h308 := split_prime (n := 71457309) (s := 142702080) (p := 1471) (r := 1) (by decide) h307 (fun _ => h254)
  have h309 := advance_to (n := 71457309) (s := 142702080) (p := 1461) (r := 1) (q := 1471) (by decide +kernel) h308
  have h310 := split_prime (n := 71457309) (s := 142702080) (p := 1459) (r := 1) (by decide) h309 (fun _ => h253)
  have h311 := advance_to (n := 71457309) (s := 142702080) (p := 1455) (r := 1) (q := 1459) (by decide +kernel) h310
  have h312 := split_prime (n := 71457309) (s := 142702080) (p := 1453) (r := 1) (by decide) h311 (fun _ => h252)
  have h313 := split_prime (n := 71457309) (s := 142702080) (p := 1451) (r := 1) (by decide) h312 (fun _ => h251)
  have h314 := advance_to (n := 71457309) (s := 142702080) (p := 1449) (r := 1) (q := 1451) (by decide +kernel) h313
  have h315 := split_prime (n := 71457309) (s := 142702080) (p := 1447) (r := 1) (by decide) h314 (fun _ => h250)
  have h316 := advance_to (n := 71457309) (s := 142702080) (p := 1441) (r := 1) (q := 1447) (by decide +kernel) h315
  have h317 := split_prime (n := 71457309) (s := 142702080) (p := 1439) (r := 1) (by decide) h316 (fun _ => h249)
  have h318 := advance_to (n := 71457309) (s := 142702080) (p := 1435) (r := 1) (q := 1439) (by decide +kernel) h317
  have h319 := split_prime (n := 71457309) (s := 142702080) (p := 1433) (r := 1) (by decide) h318 (fun _ => h248)
  have h320 := advance_to (n := 71457309) (s := 142702080) (p := 1431) (r := 1) (q := 1433) (by decide +kernel) h319
  have h321 := split_prime (n := 71457309) (s := 142702080) (p := 1429) (r := 1) (by decide) h320 (fun _ => h247)
  have h322 := split_prime (n := 71457309) (s := 142702080) (p := 1427) (r := 1) (by decide) h321 (fun _ => h246)
  have h323 := advance_to (n := 71457309) (s := 142702080) (p := 1425) (r := 1) (q := 1427) (by decide +kernel) h322
  have h324 := split_prime (n := 71457309) (s := 142702080) (p := 1423) (r := 1) (by decide) h323 (fun _ => h245)
  have h325 := advance_to (n := 71457309) (s := 142702080) (p := 1411) (r := 1) (q := 1423) (by decide +kernel) h324
  have h326 := split_prime (n := 71457309) (s := 142702080) (p := 1409) (r := 1) (by decide) h325 (fun _ => h244)
  have h327 := advance_to (n := 71457309) (s := 142702080) (p := 1401) (r := 1) (q := 1409) (by decide +kernel) h326
  have h328 := split_prime (n := 71457309) (s := 142702080) (p := 1399) (r := 1) (by decide) h327 (fun _ => h243)
  have h329 := advance_to (n := 71457309) (s := 142702080) (p := 1383) (r := 1) (q := 1399) (by decide +kernel) h328
  have h330 := split_prime (n := 71457309) (s := 142702080) (p := 1381) (r := 1) (by decide) h329 (fun _ => h242)
  have h331 := advance_to (n := 71457309) (s := 142702080) (p := 1375) (r := 1) (q := 1381) (by decide +kernel) h330
  have h332 := split_prime (n := 71457309) (s := 142702080) (p := 1373) (r := 1) (by decide) h331 (fun _ => h241)
  have h333 := advance_to (n := 71457309) (s := 142702080) (p := 1369) (r := 1) (q := 1373) (by decide +kernel) h332
  have h334 := split_prime (n := 71457309) (s := 142702080) (p := 1367) (r := 1) (by decide) h333 (fun _ => h240)
  have h335 := advance_to (n := 71457309) (s := 142702080) (p := 1363) (r := 1) (q := 1367) (by decide +kernel) h334
  have h336 := split_prime (n := 71457309) (s := 142702080) (p := 1361) (r := 1) (by decide) h335 (fun _ => h239)
  have h337 := advance_to (n := 71457309) (s := 142702080) (p := 1329) (r := 1) (q := 1361) (by decide +kernel) h336
  have h338 := split_prime (n := 71457309) (s := 142702080) (p := 1327) (r := 1) (by decide) h337 (fun _ => h238)
  have h339 := advance_to (n := 71457309) (s := 142702080) (p := 1323) (r := 1) (q := 1327) (by decide +kernel) h338
  have h340 := split_prime (n := 71457309) (s := 142702080) (p := 1321) (r := 1) (by decide) h339 (fun _ => h237)
  have h341 := split_prime (n := 71457309) (s := 142702080) (p := 1319) (r := 1) (by decide) h340 (fun _ => h236)
  have h342 := advance_to (n := 71457309) (s := 142702080) (p := 1309) (r := 1) (q := 1319) (by decide +kernel) h341
  have h343 := split_prime (n := 71457309) (s := 142702080) (p := 1307) (r := 1) (by decide) h342 (fun _ => h235)
  have h344 := advance_to (n := 71457309) (s := 142702080) (p := 1305) (r := 1) (q := 1307) (by decide +kernel) h343
  have h345 := split_prime (n := 71457309) (s := 142702080) (p := 1303) (r := 1) (by decide) h344 (fun _ => h234)
  have h346 := split_prime (n := 71457309) (s := 142702080) (p := 1301) (r := 1) (by decide) h345 (fun _ => h233)
  have h347 := advance_to (n := 71457309) (s := 142702080) (p := 1299) (r := 1) (q := 1301) (by decide +kernel) h346
  have h348 := split_prime (n := 71457309) (s := 142702080) (p := 1297) (r := 1) (by decide) h347 (fun _ => h232)
  have h349 := advance_to (n := 71457309) (s := 142702080) (p := 1293) (r := 1) (q := 1297) (by decide +kernel) h348
  have h350 := split_prime (n := 71457309) (s := 142702080) (p := 1291) (r := 1) (by decide) h349 (fun _ => h231)
  have h351 := split_prime (n := 71457309) (s := 142702080) (p := 1289) (r := 1) (by decide) h350 (fun _ => h230)
  have h352 := advance_to (n := 71457309) (s := 142702080) (p := 1285) (r := 1) (q := 1289) (by decide +kernel) h351
  have h353 := split_prime (n := 71457309) (s := 142702080) (p := 1283) (r := 1) (by decide) h352 (fun _ => h229)
  have h354 := advance_to (n := 71457309) (s := 142702080) (p := 1281) (r := 1) (q := 1283) (by decide +kernel) h353
  have h355 := split_prime (n := 71457309) (s := 142702080) (p := 1279) (r := 1) (by decide) h354 (fun _ => h228)
  have h356 := split_prime (n := 71457309) (s := 142702080) (p := 1277) (r := 1) (by decide) h355 (fun _ => h227)
  have h357 := advance_to (n := 71457309) (s := 142702080) (p := 1261) (r := 1) (q := 1277) (by decide +kernel) h356
  have h358 := split_prime (n := 71457309) (s := 142702080) (p := 1259) (r := 1) (by decide) h357 (fun _ => h226)
  have h359 := advance_to (n := 71457309) (s := 142702080) (p := 1251) (r := 1) (q := 1259) (by decide +kernel) h358
  have h360 := split_prime (n := 71457309) (s := 142702080) (p := 1249) (r := 1) (by decide) h359 (fun _ => h225)
  have h361 := advance_to (n := 71457309) (s := 142702080) (p := 1239) (r := 1) (q := 1249) (by decide +kernel) h360
  have h362 := split_prime (n := 71457309) (s := 142702080) (p := 1237) (r := 1) (by decide) h361 (fun _ => h224)
  have h363 := advance_to (n := 71457309) (s := 142702080) (p := 1233) (r := 1) (q := 1237) (by decide +kernel) h362
  have h364 := split_prime (n := 71457309) (s := 142702080) (p := 1231) (r := 1) (by decide) h363 (fun _ => h223)
  have h365 := split_prime (n := 71457309) (s := 142702080) (p := 1229) (r := 1) (by decide) h364 (fun _ => h222)
  have h366 := advance_to (n := 71457309) (s := 142702080) (p := 1225) (r := 1) (q := 1229) (by decide +kernel) h365
  have h367 := split_prime (n := 71457309) (s := 142702080) (p := 1223) (r := 1) (by decide) h366 (fun _ => h221)
  have h368 := advance_to (n := 71457309) (s := 142702080) (p := 1219) (r := 1) (q := 1223) (by decide +kernel) h367
  have h369 := split_prime (n := 71457309) (s := 142702080) (p := 1217) (r := 1) (by decide) h368 (fun _ => h220)
  have h370 := advance_to (n := 71457309) (s := 142702080) (p := 1215) (r := 1) (q := 1217) (by decide +kernel) h369
  have h371 := split_prime (n := 71457309) (s := 142702080) (p := 1213) (r := 1) (by decide) h370 (fun _ => h219)
  have h372 := advance_to (n := 71457309) (s := 142702080) (p := 1203) (r := 1) (q := 1213) (by decide +kernel) h371
  have h373 := split_prime (n := 71457309) (s := 142702080) (p := 1201) (r := 1) (by decide) h372 (fun _ => h218)
  have h374 := advance_to (n := 71457309) (s := 142702080) (p := 1195) (r := 1) (q := 1201) (by decide +kernel) h373
  have h375 := split_prime (n := 71457309) (s := 142702080) (p := 1193) (r := 1) (by decide) h374 (fun _ => h217)
  have h376 := advance_to (n := 71457309) (s := 142702080) (p := 1189) (r := 1) (q := 1193) (by decide +kernel) h375
  have h377 := split_prime (n := 71457309) (s := 142702080) (p := 1187) (r := 1) (by decide) h376 (fun _ => h216)
  have h378 := advance_to (n := 71457309) (s := 142702080) (p := 1183) (r := 1) (q := 1187) (by decide +kernel) h377
  have h379 := split_prime (n := 71457309) (s := 142702080) (p := 1181) (r := 1) (by decide) h378 (fun _ => h215)
  have h380 := advance_to (n := 71457309) (s := 142702080) (p := 1173) (r := 1) (q := 1181) (by decide +kernel) h379
  have h381 := split_prime (n := 71457309) (s := 142702080) (p := 1171) (r := 1) (by decide) h380 (fun _ => h214)
  have h382 := advance_to (n := 71457309) (s := 142702080) (p := 1165) (r := 1) (q := 1171) (by decide +kernel) h381
  have h383 := split_prime (n := 71457309) (s := 142702080) (p := 1163) (r := 1) (by decide) h382 (fun _ => h213)
  have h384 := advance_to (n := 71457309) (s := 142702080) (p := 1155) (r := 1) (q := 1163) (by decide +kernel) h383
  have h385 := split_prime (n := 71457309) (s := 142702080) (p := 1153) (r := 1) (by decide) h384 (fun _ => h212)
  have h386 := split_prime (n := 71457309) (s := 142702080) (p := 1151) (r := 1) (by decide) h385 (fun _ => h211)
  have h387 := advance_to (n := 71457309) (s := 142702080) (p := 1131) (r := 1) (q := 1151) (by decide +kernel) h386
  have h388 := split_prime (n := 71457309) (s := 142702080) (p := 1129) (r := 1) (by decide) h387 (fun _ => h210)
  have h389 := advance_to (n := 71457309) (s := 142702080) (p := 1125) (r := 1) (q := 1129) (by decide +kernel) h388
  have h390 := split_prime (n := 71457309) (s := 142702080) (p := 1123) (r := 1) (by decide) h389 (fun _ => h209)
  have h391 := advance_to (n := 71457309) (s := 142702080) (p := 1119) (r := 1) (q := 1123) (by decide +kernel) h390
  have h392 := split_prime (n := 71457309) (s := 142702080) (p := 1117) (r := 1) (by decide) h391 (fun _ => h208)
  have h393 := advance_to (n := 71457309) (s := 142702080) (p := 1111) (r := 1) (q := 1117) (by decide +kernel) h392
  have h394 := split_prime (n := 71457309) (s := 142702080) (p := 1109) (r := 1) (by decide) h393 (fun _ => h207)
  have h395 := advance_to (n := 71457309) (s := 142702080) (p := 1105) (r := 1) (q := 1109) (by decide +kernel) h394
  have h396 := split_prime (n := 71457309) (s := 142702080) (p := 1103) (r := 1) (by decide) h395 (fun _ => h206)
  have h397 := advance_to (n := 71457309) (s := 142702080) (p := 1099) (r := 1) (q := 1103) (by decide +kernel) h396
  have h398 := split_prime (n := 71457309) (s := 142702080) (p := 1097) (r := 1) (by decide) h397 (fun _ => h205)
  have h399 := advance_to (n := 71457309) (s := 142702080) (p := 1095) (r := 1) (q := 1097) (by decide +kernel) h398
  have h400 := split_prime (n := 71457309) (s := 142702080) (p := 1093) (r := 1) (by decide) h399 (fun _ => h204)
  have h401 := split_prime (n := 71457309) (s := 142702080) (p := 1091) (r := 1) (by decide) h400 (fun _ => h203)
  have h402 := advance_to (n := 71457309) (s := 142702080) (p := 1089) (r := 1) (q := 1091) (by decide +kernel) h401
  have h403 := split_prime (n := 71457309) (s := 142702080) (p := 1087) (r := 1) (by decide) h402 (fun _ => h202)
  have h404 := advance_to (n := 71457309) (s := 142702080) (p := 1071) (r := 1) (q := 1087) (by decide +kernel) h403
  have h405 := split_prime (n := 71457309) (s := 142702080) (p := 1069) (r := 1) (by decide) h404 (fun _ => h201)
  have h406 := advance_to (n := 71457309) (s := 142702080) (p := 1065) (r := 1) (q := 1069) (by decide +kernel) h405
  have h407 := split_prime (n := 71457309) (s := 142702080) (p := 1063) (r := 1) (by decide) h406 (fun _ => h200)
  have h408 := split_prime (n := 71457309) (s := 142702080) (p := 1061) (r := 1) (by decide) h407 (fun _ => h199)
  have h409 := advance_to (n := 71457309) (s := 142702080) (p := 1053) (r := 1) (q := 1061) (by decide +kernel) h408
  have h410 := split_prime (n := 71457309) (s := 142702080) (p := 1051) (r := 1) (by decide) h409 (fun _ => h198)
  have h411 := split_prime (n := 71457309) (s := 142702080) (p := 1049) (r := 1) (by decide) h410 (fun _ => h197)
  have h412 := advance_to (n := 71457309) (s := 142702080) (p := 1041) (r := 1) (q := 1049) (by decide +kernel) h411
  have h413 := split_prime (n := 71457309) (s := 142702080) (p := 1039) (r := 1) (by decide) h412 (fun _ => h196)
  have h414 := advance_to (n := 71457309) (s := 142702080) (p := 1035) (r := 1) (q := 1039) (by decide +kernel) h413
  have h415 := split_prime (n := 71457309) (s := 142702080) (p := 1033) (r := 1) (by decide) h414 (fun _ => h195)
  have h416 := split_prime (n := 71457309) (s := 142702080) (p := 1031) (r := 1) (by decide) h415 (fun _ => h194)
  have h417 := advance_search (n := 71457309) (s := 142702080) (p := 1023) (r := 1) h416
  have h418 := split_prime (n := 71457309) (s := 142702080) (p := 1021) (r := 1) (by decide) h417 (fun _ => h193)
  have h419 := split_prime (n := 71457309) (s := 142702080) (p := 1019) (r := 1) (by decide) h418 (fun _ => h192)
  have h420 := advance_search (n := 71457309) (s := 142702080) (p := 1015) (r := 1) h419
  have h421 := split_prime (n := 71457309) (s := 142702080) (p := 1013) (r := 1) (by decide) h420 (fun _ => h191)
  have h422 := advance_search (n := 71457309) (s := 142702080) (p := 1011) (r := 1) h421
  have h423 := split_prime (n := 71457309) (s := 142702080) (p := 1009) (r := 1) (by decide) h422 (fun _ => h190)
  have h424 := advance_search (n := 71457309) (s := 142702080) (p := 999) (r := 1) h423
  have h425 := split_prime (n := 71457309) (s := 142702080) (p := 997) (r := 1) (by decide) h424 (fun _ => h189)
  have h426 := advance_search (n := 71457309) (s := 142702080) (p := 993) (r := 1) h425
  have h427 := split_prime (n := 71457309) (s := 142702080) (p := 991) (r := 1) (by decide) h426 (fun _ => h188)
  have h428 := advance_search (n := 71457309) (s := 142702080) (p := 985) (r := 1) h427
  have h429 := split_prime (n := 71457309) (s := 142702080) (p := 983) (r := 1) (by decide) h428 (fun _ => h187)
  have h430 := advance_search (n := 71457309) (s := 142702080) (p := 979) (r := 1) h429
  have h431 := split_prime (n := 71457309) (s := 142702080) (p := 977) (r := 1) (by decide) h430 (fun _ => h186)
  have h432 := advance_search (n := 71457309) (s := 142702080) (p := 973) (r := 1) h431
  have h433 := split_prime (n := 71457309) (s := 142702080) (p := 971) (r := 1) (by decide) h432 (fun _ => h185)
  have h434 := advance_search (n := 71457309) (s := 142702080) (p := 969) (r := 1) h433
  have h435 := split_prime (n := 71457309) (s := 142702080) (p := 967) (r := 1) (by decide) h434 (fun _ => h184)
  have h436 := advance_search (n := 71457309) (s := 142702080) (p := 955) (r := 1) h435
  have h437 := split_prime (n := 71457309) (s := 142702080) (p := 953) (r := 1) (by decide) h436 (fun _ => h183)
  have h438 := advance_search (n := 71457309) (s := 142702080) (p := 949) (r := 1) h437
  have h439 := split_prime (n := 71457309) (s := 142702080) (p := 947) (r := 1) (by decide) h438 (fun _ => h182)
  have h440 := advance_search (n := 71457309) (s := 142702080) (p := 943) (r := 1) h439
  have h441 := split_prime (n := 71457309) (s := 142702080) (p := 941) (r := 1) (by decide) h440 (fun _ => h181)
  have h442 := advance_search (n := 71457309) (s := 142702080) (p := 939) (r := 1) h441
  have h443 := split_prime (n := 71457309) (s := 142702080) (p := 937) (r := 1) (by decide) h442 (fun _ => h180)
  have h444 := advance_search (n := 71457309) (s := 142702080) (p := 931) (r := 1) h443
  have h445 := split_prime (n := 71457309) (s := 142702080) (p := 929) (r := 1) (by decide) h444 (fun _ => h179)
  have h446 := advance_search (n := 71457309) (s := 142702080) (p := 921) (r := 1) h445
  have h447 := split_prime (n := 71457309) (s := 142702080) (p := 919) (r := 1) (by decide) h446 (fun _ => h178)
  have h448 := advance_search (n := 71457309) (s := 142702080) (p := 913) (r := 1) h447
  have h449 := split_prime (n := 71457309) (s := 142702080) (p := 911) (r := 1) (by decide) h448 (fun _ => h177)
  have h450 := advance_search (n := 71457309) (s := 142702080) (p := 909) (r := 1) h449
  have h451 := split_prime (n := 71457309) (s := 142702080) (p := 907) (r := 1) (by decide) h450 (fun _ => h176)
  have h452 := advance_search (n := 71457309) (s := 142702080) (p := 889) (r := 1) h451
  have h453 := split_prime (n := 71457309) (s := 142702080) (p := 887) (r := 1) (by decide) h452 (fun _ => h175)
  have h454 := advance_search (n := 71457309) (s := 142702080) (p := 885) (r := 1) h453
  have h455 := split_prime (n := 71457309) (s := 142702080) (p := 883) (r := 1) (by decide) h454 (fun _ => h174)
  have h456 := split_prime (n := 71457309) (s := 142702080) (p := 881) (r := 1) (by decide) h455 (fun _ => h173)
  have h457 := advance_search (n := 71457309) (s := 142702080) (p := 879) (r := 1) h456
  have h458 := split_prime (n := 71457309) (s := 142702080) (p := 877) (r := 1) (by decide) h457 (fun _ => h172)
  have h459 := advance_search (n := 71457309) (s := 142702080) (p := 865) (r := 1) h458
  have h460 := split_prime (n := 71457309) (s := 142702080) (p := 863) (r := 1) (by decide) h459 (fun _ => h171)
  have h461 := advance_search (n := 71457309) (s := 142702080) (p := 861) (r := 1) h460
  have h462 := split_prime (n := 71457309) (s := 142702080) (p := 859) (r := 1) (by decide) h461 (fun _ => h170)
  have h463 := split_prime (n := 71457309) (s := 142702080) (p := 857) (r := 1) (by decide) h462 (fun _ => h169)
  have h464 := advance_search (n := 71457309) (s := 142702080) (p := 855) (r := 1) h463
  have h465 := split_prime (n := 71457309) (s := 142702080) (p := 853) (r := 1) (by decide) h464 (fun _ => h168)
  have h466 := advance_search (n := 71457309) (s := 142702080) (p := 841) (r := 1) h465
  have h467 := split_prime (n := 71457309) (s := 142702080) (p := 839) (r := 1) (by decide) h466 (fun _ => h167)
  have h468 := advance_search (n := 71457309) (s := 142702080) (p := 831) (r := 1) h467
  have h469 := split_prime (n := 71457309) (s := 142702080) (p := 829) (r := 1) (by decide) h468 (fun _ => h166)
  have h470 := split_prime (n := 71457309) (s := 142702080) (p := 827) (r := 1) (by decide) h469 (fun _ => h165)
  have h471 := advance_search (n := 71457309) (s := 142702080) (p := 825) (r := 1) h470
  have h472 := split_prime (n := 71457309) (s := 142702080) (p := 823) (r := 1) (by decide) h471 (fun _ => h164)
  have h473 := split_prime (n := 71457309) (s := 142702080) (p := 821) (r := 1) (by decide) h472 (fun _ => h163)
  have h474 := advance_search (n := 71457309) (s := 142702080) (p := 813) (r := 1) h473
  have h475 := split_prime (n := 71457309) (s := 142702080) (p := 811) (r := 1) (by decide) h474 (fun _ => h162)
  have h476 := split_prime (n := 71457309) (s := 142702080) (p := 809) (r := 1) (by decide) h475 (fun _ => h161)
  have h477 := advance_search (n := 71457309) (s := 142702080) (p := 799) (r := 1) h476
  have h478 := split_prime (n := 71457309) (s := 142702080) (p := 797) (r := 1) (by decide) h477 (fun _ => h160)
  have h479 := advance_search (n := 71457309) (s := 142702080) (p := 789) (r := 1) h478
  have h480 := split_prime (n := 71457309) (s := 142702080) (p := 787) (r := 1) (by decide) h479 (fun _ => h159)
  have h481 := advance_search (n := 71457309) (s := 142702080) (p := 775) (r := 1) h480
  have h482 := split_prime (n := 71457309) (s := 142702080) (p := 773) (r := 1) (by decide) h481 (fun _ => h158)
  have h483 := advance_search (n := 71457309) (s := 142702080) (p := 771) (r := 1) h482
  have h484 := split_prime (n := 71457309) (s := 142702080) (p := 769) (r := 1) (by decide) h483 (fun _ => h157)
  have h485 := advance_search (n := 71457309) (s := 142702080) (p := 763) (r := 1) h484
  have h486 := split_prime (n := 71457309) (s := 142702080) (p := 761) (r := 1) (by decide) h485 (fun _ => h156)
  have h487 := advance_search (n := 71457309) (s := 142702080) (p := 759) (r := 1) h486
  have h488 := split_prime (n := 71457309) (s := 142702080) (p := 757) (r := 1) (by decide) h487 (fun _ => h155)
  have h489 := advance_search (n := 71457309) (s := 142702080) (p := 753) (r := 1) h488
  have h490 := split_prime (n := 71457309) (s := 142702080) (p := 751) (r := 1) (by decide) h489 (fun _ => h154)
  have h491 := advance_search (n := 71457309) (s := 142702080) (p := 745) (r := 1) h490
  have h492 := split_prime (n := 71457309) (s := 142702080) (p := 743) (r := 1) (by decide) h491 (fun _ => h153)
  have h493 := advance_search (n := 71457309) (s := 142702080) (p := 741) (r := 1) h492
  have h494 := split_prime (n := 71457309) (s := 142702080) (p := 739) (r := 1) (by decide) h493 (fun _ => h152)
  have h495 := advance_search (n := 71457309) (s := 142702080) (p := 735) (r := 1) h494
  have h496 := split_prime (n := 71457309) (s := 142702080) (p := 733) (r := 1) (by decide) h495 (fun _ => h151)
  have h497 := advance_search (n := 71457309) (s := 142702080) (p := 729) (r := 1) h496
  have h498 := split_prime (n := 71457309) (s := 142702080) (p := 727) (r := 1) (by decide) h497 (fun _ => h150)
  have h499 := advance_search (n := 71457309) (s := 142702080) (p := 721) (r := 1) h498
  have h500 := split_prime (n := 71457309) (s := 142702080) (p := 719) (r := 1) (by decide) h499 (fun _ => h149)
  have h501 := advance_search (n := 71457309) (s := 142702080) (p := 711) (r := 1) h500
  have h502 := split_prime (n := 71457309) (s := 142702080) (p := 709) (r := 1) (by decide) h501 (fun _ => h148)
  have h503 := advance_search (n := 71457309) (s := 142702080) (p := 703) (r := 1) h502
  have h504 := split_prime (n := 71457309) (s := 142702080) (p := 701) (r := 1) (by decide) h503 (fun _ => h147)
  have h505 := advance_search (n := 71457309) (s := 142702080) (p := 693) (r := 1) h504
  have h506 := split_prime (n := 71457309) (s := 142702080) (p := 691) (r := 1) (by decide) h505 (fun _ => h146)
  have h507 := advance_search (n := 71457309) (s := 142702080) (p := 685) (r := 1) h506
  have h508 := split_prime (n := 71457309) (s := 142702080) (p := 683) (r := 1) (by decide) h507 (fun _ => h145)
  have h509 := advance_search (n := 71457309) (s := 142702080) (p := 679) (r := 1) h508
  have h510 := split_prime (n := 71457309) (s := 142702080) (p := 677) (r := 1) (by decide) h509 (fun _ => h144)
  have h511 := advance_search (n := 71457309) (s := 142702080) (p := 675) (r := 1) h510
  have h512 := split_prime (n := 71457309) (s := 142702080) (p := 673) (r := 1) (by decide) h511 (fun _ => h143)
  have h513 := split_jump (n := 71457309) (s := 142702080) (p := 69) (B := 671) (r := 1) (by decide) (by decide) h512
  have h514 := power 1066527 2098560 67 2 2 (by decide +kernel)
  have h515 := split_power (n := 1066527) (s := 2098560) (p := 67) (e := 1) (r := 2) h513 h514
  have h516 := power 1066527 2098560 71 1 2 (by decide +kernel)
  have h517 := power 77856471 155293440 373 1 1 (by decide +kernel)
  have h518 := power 77856471 155293440 379 1 1 (by decide +kernel)
  have h519 := power 77856471 155293440 383 1 1 (by decide +kernel)
  have h520 := power 77856471 155293440 389 1 1 (by decide +kernel)
  have h521 := power 77856471 155293440 397 1 1 (by decide +kernel)
  have h522 := power 77856471 155293440 401 1 1 (by decide +kernel)
  have h523 := power 77856471 155293440 409 1 1 (by decide +kernel)
  have h524 := power 77856471 155293440 419 1 1 (by decide +kernel)
  have h525 := power 77856471 155293440 421 1 1 (by decide +kernel)
  have h526 := power 77856471 155293440 431 1 1 (by decide +kernel)
  have h527 := power 77856471 155293440 433 1 1 (by decide +kernel)
  have h528 := power 77856471 155293440 439 1 1 (by decide +kernel)
  have h529 := power 77856471 155293440 443 1 1 (by decide +kernel)
  have h530 := power 77856471 155293440 449 1 1 (by decide +kernel)
  have h531 := power 77856471 155293440 457 1 1 (by decide +kernel)
  have h532 := power 77856471 155293440 461 1 1 (by decide +kernel)
  have h533 := power 77856471 155293440 463 1 1 (by decide +kernel)
  have h534 := power 77856471 155293440 467 1 1 (by decide +kernel)
  have h535 := power 77856471 155293440 479 1 1 (by decide +kernel)
  have h536 := power 77856471 155293440 487 1 1 (by decide +kernel)
  have h537 := power 77856471 155293440 491 1 1 (by decide +kernel)
  have h538 := power 77856471 155293440 499 1 1 (by decide +kernel)
  have h539 := power 77856471 155293440 503 1 1 (by decide +kernel)
  have h540 := power 77856471 155293440 509 1 1 (by decide +kernel)
  have h541 := power 77856471 155293440 521 1 1 (by decide +kernel)
  have h542 := power 77856471 155293440 523 1 1 (by decide +kernel)
  have h543 := power 77856471 155293440 541 1 1 (by decide +kernel)
  have h544 := power 77856471 155293440 547 1 1 (by decide +kernel)
  have h545 := power 77856471 155293440 557 1 1 (by decide +kernel)
  have h546 := power 77856471 155293440 563 1 1 (by decide +kernel)
  have h547 := power 77856471 155293440 569 1 1 (by decide +kernel)
  have h548 := power 77856471 155293440 571 1 1 (by decide +kernel)
  have h549 := power 77856471 155293440 577 1 1 (by decide +kernel)
  have h550 := power 77856471 155293440 587 1 1 (by decide +kernel)
  have h551 := power 77856471 155293440 593 1 1 (by decide +kernel)
  have h552 := power 77856471 155293440 599 1 1 (by decide +kernel)
  have h553 := power 77856471 155293440 601 1 1 (by decide +kernel)
  have h554 := power 77856471 155293440 607 1 1 (by decide +kernel)
  have h555 := power 77856471 155293440 613 1 1 (by decide +kernel)
  have h556 := power 77856471 155293440 617 1 1 (by decide +kernel)
  have h557 := power 77856471 155293440 619 1 1 (by decide +kernel)
  have h558 := power 77856471 155293440 631 1 1 (by decide +kernel)
  have h559 := power 77856471 155293440 641 1 1 (by decide +kernel)
  have h560 := power 77856471 155293440 643 1 1 (by decide +kernel)
  have h561 := power 77856471 155293440 647 1 1 (by decide +kernel)
  have h562 := power 77856471 155293440 653 1 1 (by decide +kernel)
  have h563 := power 77856471 155293440 659 1 1 (by decide +kernel)
  have h564 := power 77856471 155293440 661 1 1 (by decide +kernel)
  have h565 := power 77856471 155293440 673 1 1 (by decide +kernel)
  have h566 := power 77856471 155293440 677 1 1 (by decide +kernel)
  have h567 := power 77856471 155293440 683 1 1 (by decide +kernel)
  have h568 := power 77856471 155293440 691 1 1 (by decide +kernel)
  have h569 := power 77856471 155293440 701 1 1 (by decide +kernel)
  have h570 := power 77856471 155293440 709 1 1 (by decide +kernel)
  have h571 := power 77856471 155293440 719 1 1 (by decide +kernel)
  have h572 := power 77856471 155293440 727 1 1 (by decide +kernel)
  have h573 := power 77856471 155293440 733 1 1 (by decide +kernel)
  have h574 := power 77856471 155293440 739 1 1 (by decide +kernel)
  have h575 := power 77856471 155293440 743 1 1 (by decide +kernel)
  have h576 := power 77856471 155293440 751 1 1 (by decide +kernel)
  have h577 := power 77856471 155293440 757 1 1 (by decide +kernel)
  have h578 := power 77856471 155293440 761 1 1 (by decide +kernel)
  have h579 := power 77856471 155293440 769 1 1 (by decide +kernel)
  have h580 := power 77856471 155293440 773 1 1 (by decide +kernel)
  have h581 := power 77856471 155293440 787 1 1 (by decide +kernel)
  have h582 := power 77856471 155293440 797 1 1 (by decide +kernel)
  have h583 := power 77856471 155293440 809 1 1 (by decide +kernel)
  have h584 := power 77856471 155293440 811 1 1 (by decide +kernel)
  have h585 := power 77856471 155293440 821 1 1 (by decide +kernel)
  have h586 := power 77856471 155293440 823 1 1 (by decide +kernel)
  have h587 := scan 77856471 155293440 825 2 (by decide +kernel)
  have h588 := split_prime (n := 77856471) (s := 155293440) (p := 823) (r := 1) (by decide) h587 (fun _ => h586)
  have h589 := split_prime (n := 77856471) (s := 155293440) (p := 821) (r := 1) (by decide) h588 (fun _ => h585)
  have h590 := advance_search (n := 77856471) (s := 155293440) (p := 813) (r := 1) h589
  have h591 := split_prime (n := 77856471) (s := 155293440) (p := 811) (r := 1) (by decide) h590 (fun _ => h584)
  have h592 := split_prime (n := 77856471) (s := 155293440) (p := 809) (r := 1) (by decide) h591 (fun _ => h583)
  have h593 := advance_search (n := 77856471) (s := 155293440) (p := 799) (r := 1) h592
  have h594 := split_prime (n := 77856471) (s := 155293440) (p := 797) (r := 1) (by decide) h593 (fun _ => h582)
  have h595 := advance_search (n := 77856471) (s := 155293440) (p := 789) (r := 1) h594
  have h596 := split_prime (n := 77856471) (s := 155293440) (p := 787) (r := 1) (by decide) h595 (fun _ => h581)
  have h597 := advance_search (n := 77856471) (s := 155293440) (p := 775) (r := 1) h596
  have h598 := split_prime (n := 77856471) (s := 155293440) (p := 773) (r := 1) (by decide) h597 (fun _ => h580)
  have h599 := advance_search (n := 77856471) (s := 155293440) (p := 771) (r := 1) h598
  have h600 := split_prime (n := 77856471) (s := 155293440) (p := 769) (r := 1) (by decide) h599 (fun _ => h579)
  have h601 := advance_search (n := 77856471) (s := 155293440) (p := 763) (r := 1) h600
  have h602 := split_prime (n := 77856471) (s := 155293440) (p := 761) (r := 1) (by decide) h601 (fun _ => h578)
  have h603 := advance_search (n := 77856471) (s := 155293440) (p := 759) (r := 1) h602
  have h604 := split_prime (n := 77856471) (s := 155293440) (p := 757) (r := 1) (by decide) h603 (fun _ => h577)
  have h605 := advance_search (n := 77856471) (s := 155293440) (p := 753) (r := 1) h604
  have h606 := split_prime (n := 77856471) (s := 155293440) (p := 751) (r := 1) (by decide) h605 (fun _ => h576)
  have h607 := advance_search (n := 77856471) (s := 155293440) (p := 745) (r := 1) h606
  have h608 := split_prime (n := 77856471) (s := 155293440) (p := 743) (r := 1) (by decide) h607 (fun _ => h575)
  have h609 := advance_search (n := 77856471) (s := 155293440) (p := 741) (r := 1) h608
  have h610 := split_prime (n := 77856471) (s := 155293440) (p := 739) (r := 1) (by decide) h609 (fun _ => h574)
  have h611 := advance_search (n := 77856471) (s := 155293440) (p := 735) (r := 1) h610
  have h612 := split_prime (n := 77856471) (s := 155293440) (p := 733) (r := 1) (by decide) h611 (fun _ => h573)
  have h613 := advance_search (n := 77856471) (s := 155293440) (p := 729) (r := 1) h612
  have h614 := split_prime (n := 77856471) (s := 155293440) (p := 727) (r := 1) (by decide) h613 (fun _ => h572)
  have h615 := advance_search (n := 77856471) (s := 155293440) (p := 721) (r := 1) h614
  have h616 := split_prime (n := 77856471) (s := 155293440) (p := 719) (r := 1) (by decide) h615 (fun _ => h571)
  have h617 := advance_search (n := 77856471) (s := 155293440) (p := 711) (r := 1) h616
  have h618 := split_prime (n := 77856471) (s := 155293440) (p := 709) (r := 1) (by decide) h617 (fun _ => h570)
  have h619 := advance_search (n := 77856471) (s := 155293440) (p := 703) (r := 1) h618
  have h620 := split_prime (n := 77856471) (s := 155293440) (p := 701) (r := 1) (by decide) h619 (fun _ => h569)
  have h621 := advance_search (n := 77856471) (s := 155293440) (p := 693) (r := 1) h620
  have h622 := split_prime (n := 77856471) (s := 155293440) (p := 691) (r := 1) (by decide) h621 (fun _ => h568)
  have h623 := advance_search (n := 77856471) (s := 155293440) (p := 685) (r := 1) h622
  have h624 := split_prime (n := 77856471) (s := 155293440) (p := 683) (r := 1) (by decide) h623 (fun _ => h567)
  have h625 := advance_search (n := 77856471) (s := 155293440) (p := 679) (r := 1) h624
  have h626 := split_prime (n := 77856471) (s := 155293440) (p := 677) (r := 1) (by decide) h625 (fun _ => h566)
  have h627 := advance_search (n := 77856471) (s := 155293440) (p := 675) (r := 1) h626
  have h628 := split_prime (n := 77856471) (s := 155293440) (p := 673) (r := 1) (by decide) h627 (fun _ => h565)
  have h629 := advance_search (n := 77856471) (s := 155293440) (p := 663) (r := 1) h628
  have h630 := split_prime (n := 77856471) (s := 155293440) (p := 661) (r := 1) (by decide) h629 (fun _ => h564)
  have h631 := split_prime (n := 77856471) (s := 155293440) (p := 659) (r := 1) (by decide) h630 (fun _ => h563)
  have h632 := advance_search (n := 77856471) (s := 155293440) (p := 655) (r := 1) h631
  have h633 := split_prime (n := 77856471) (s := 155293440) (p := 653) (r := 1) (by decide) h632 (fun _ => h562)
  have h634 := advance_search (n := 77856471) (s := 155293440) (p := 649) (r := 1) h633
  have h635 := split_prime (n := 77856471) (s := 155293440) (p := 647) (r := 1) (by decide) h634 (fun _ => h561)
  have h636 := advance_search (n := 77856471) (s := 155293440) (p := 645) (r := 1) h635
  have h637 := split_prime (n := 77856471) (s := 155293440) (p := 643) (r := 1) (by decide) h636 (fun _ => h560)
  have h638 := split_prime (n := 77856471) (s := 155293440) (p := 641) (r := 1) (by decide) h637 (fun _ => h559)
  have h639 := advance_search (n := 77856471) (s := 155293440) (p := 633) (r := 1) h638
  have h640 := split_prime (n := 77856471) (s := 155293440) (p := 631) (r := 1) (by decide) h639 (fun _ => h558)
  have h641 := advance_search (n := 77856471) (s := 155293440) (p := 621) (r := 1) h640
  have h642 := split_prime (n := 77856471) (s := 155293440) (p := 619) (r := 1) (by decide) h641 (fun _ => h557)
  have h643 := split_prime (n := 77856471) (s := 155293440) (p := 617) (r := 1) (by decide) h642 (fun _ => h556)
  have h644 := advance_search (n := 77856471) (s := 155293440) (p := 615) (r := 1) h643
  have h645 := split_prime (n := 77856471) (s := 155293440) (p := 613) (r := 1) (by decide) h644 (fun _ => h555)
  have h646 := advance_search (n := 77856471) (s := 155293440) (p := 609) (r := 1) h645
  have h647 := split_prime (n := 77856471) (s := 155293440) (p := 607) (r := 1) (by decide) h646 (fun _ => h554)
  have h648 := advance_search (n := 77856471) (s := 155293440) (p := 603) (r := 1) h647
  have h649 := split_prime (n := 77856471) (s := 155293440) (p := 601) (r := 1) (by decide) h648 (fun _ => h553)
  have h650 := split_prime (n := 77856471) (s := 155293440) (p := 599) (r := 1) (by decide) h649 (fun _ => h552)
  have h651 := advance_search (n := 77856471) (s := 155293440) (p := 595) (r := 1) h650
  have h652 := split_prime (n := 77856471) (s := 155293440) (p := 593) (r := 1) (by decide) h651 (fun _ => h551)
  have h653 := advance_search (n := 77856471) (s := 155293440) (p := 589) (r := 1) h652
  have h654 := split_prime (n := 77856471) (s := 155293440) (p := 587) (r := 1) (by decide) h653 (fun _ => h550)
  have h655 := advance_search (n := 77856471) (s := 155293440) (p := 579) (r := 1) h654
  have h656 := split_prime (n := 77856471) (s := 155293440) (p := 577) (r := 1) (by decide) h655 (fun _ => h549)
  have h657 := advance_search (n := 77856471) (s := 155293440) (p := 573) (r := 1) h656
  have h658 := split_prime (n := 77856471) (s := 155293440) (p := 571) (r := 1) (by decide) h657 (fun _ => h548)
  have h659 := split_prime (n := 77856471) (s := 155293440) (p := 569) (r := 1) (by decide) h658 (fun _ => h547)
  have h660 := advance_search (n := 77856471) (s := 155293440) (p := 565) (r := 1) h659
  have h661 := split_prime (n := 77856471) (s := 155293440) (p := 563) (r := 1) (by decide) h660 (fun _ => h546)
  have h662 := advance_search (n := 77856471) (s := 155293440) (p := 559) (r := 1) h661
  have h663 := split_prime (n := 77856471) (s := 155293440) (p := 557) (r := 1) (by decide) h662 (fun _ => h545)
  have h664 := advance_search (n := 77856471) (s := 155293440) (p := 549) (r := 1) h663
  have h665 := split_prime (n := 77856471) (s := 155293440) (p := 547) (r := 1) (by decide) h664 (fun _ => h544)
  have h666 := advance_search (n := 77856471) (s := 155293440) (p := 543) (r := 1) h665
  have h667 := split_prime (n := 77856471) (s := 155293440) (p := 541) (r := 1) (by decide) h666 (fun _ => h543)
  have h668 := advance_search (n := 77856471) (s := 155293440) (p := 525) (r := 1) h667
  have h669 := split_prime (n := 77856471) (s := 155293440) (p := 523) (r := 1) (by decide) h668 (fun _ => h542)
  have h670 := split_prime (n := 77856471) (s := 155293440) (p := 521) (r := 1) (by decide) h669 (fun _ => h541)
  have h671 := advance_search (n := 77856471) (s := 155293440) (p := 511) (r := 1) h670
  have h672 := split_prime (n := 77856471) (s := 155293440) (p := 509) (r := 1) (by decide) h671 (fun _ => h540)
  have h673 := advance_search (n := 77856471) (s := 155293440) (p := 505) (r := 1) h672
  have h674 := split_prime (n := 77856471) (s := 155293440) (p := 503) (r := 1) (by decide) h673 (fun _ => h539)
  have h675 := advance_search (n := 77856471) (s := 155293440) (p := 501) (r := 1) h674
  have h676 := split_prime (n := 77856471) (s := 155293440) (p := 499) (r := 1) (by decide) h675 (fun _ => h538)
  have h677 := advance_search (n := 77856471) (s := 155293440) (p := 493) (r := 1) h676
  have h678 := split_prime (n := 77856471) (s := 155293440) (p := 491) (r := 1) (by decide) h677 (fun _ => h537)
  have h679 := advance_search (n := 77856471) (s := 155293440) (p := 489) (r := 1) h678
  have h680 := split_prime (n := 77856471) (s := 155293440) (p := 487) (r := 1) (by decide) h679 (fun _ => h536)
  have h681 := advance_search (n := 77856471) (s := 155293440) (p := 481) (r := 1) h680
  have h682 := split_prime (n := 77856471) (s := 155293440) (p := 479) (r := 1) (by decide) h681 (fun _ => h535)
  have h683 := advance_search (n := 77856471) (s := 155293440) (p := 469) (r := 1) h682
  have h684 := split_prime (n := 77856471) (s := 155293440) (p := 467) (r := 1) (by decide) h683 (fun _ => h534)
  have h685 := advance_search (n := 77856471) (s := 155293440) (p := 465) (r := 1) h684
  have h686 := split_prime (n := 77856471) (s := 155293440) (p := 463) (r := 1) (by decide) h685 (fun _ => h533)
  have h687 := split_prime (n := 77856471) (s := 155293440) (p := 461) (r := 1) (by decide) h686 (fun _ => h532)
  have h688 := advance_search (n := 77856471) (s := 155293440) (p := 459) (r := 1) h687
  have h689 := split_prime (n := 77856471) (s := 155293440) (p := 457) (r := 1) (by decide) h688 (fun _ => h531)
  have h690 := advance_search (n := 77856471) (s := 155293440) (p := 451) (r := 1) h689
  have h691 := split_prime (n := 77856471) (s := 155293440) (p := 449) (r := 1) (by decide) h690 (fun _ => h530)
  have h692 := advance_search (n := 77856471) (s := 155293440) (p := 445) (r := 1) h691
  have h693 := split_prime (n := 77856471) (s := 155293440) (p := 443) (r := 1) (by decide) h692 (fun _ => h529)
  have h694 := advance_search (n := 77856471) (s := 155293440) (p := 441) (r := 1) h693
  have h695 := split_prime (n := 77856471) (s := 155293440) (p := 439) (r := 1) (by decide) h694 (fun _ => h528)
  have h696 := advance_search (n := 77856471) (s := 155293440) (p := 435) (r := 1) h695
  have h697 := split_prime (n := 77856471) (s := 155293440) (p := 433) (r := 1) (by decide) h696 (fun _ => h527)
  have h698 := split_prime (n := 77856471) (s := 155293440) (p := 431) (r := 1) (by decide) h697 (fun _ => h526)
  have h699 := advance_search (n := 77856471) (s := 155293440) (p := 423) (r := 1) h698
  have h700 := split_prime (n := 77856471) (s := 155293440) (p := 421) (r := 1) (by decide) h699 (fun _ => h525)
  have h701 := split_prime (n := 77856471) (s := 155293440) (p := 419) (r := 1) (by decide) h700 (fun _ => h524)
  have h702 := advance_search (n := 77856471) (s := 155293440) (p := 411) (r := 1) h701
  have h703 := split_prime (n := 77856471) (s := 155293440) (p := 409) (r := 1) (by decide) h702 (fun _ => h523)
  have h704 := advance_search (n := 77856471) (s := 155293440) (p := 403) (r := 1) h703
  have h705 := split_prime (n := 77856471) (s := 155293440) (p := 401) (r := 1) (by decide) h704 (fun _ => h522)
  have h706 := advance_search (n := 77856471) (s := 155293440) (p := 399) (r := 1) h705
  have h707 := split_prime (n := 77856471) (s := 155293440) (p := 397) (r := 1) (by decide) h706 (fun _ => h521)
  have h708 := advance_search (n := 77856471) (s := 155293440) (p := 391) (r := 1) h707
  have h709 := split_prime (n := 77856471) (s := 155293440) (p := 389) (r := 1) (by decide) h708 (fun _ => h520)
  have h710 := advance_search (n := 77856471) (s := 155293440) (p := 385) (r := 1) h709
  have h711 := split_prime (n := 77856471) (s := 155293440) (p := 383) (r := 1) (by decide) h710 (fun _ => h519)
  have h712 := advance_search (n := 77856471) (s := 155293440) (p := 381) (r := 1) h711
  have h713 := split_prime (n := 77856471) (s := 155293440) (p := 379) (r := 1) (by decide) h712 (fun _ => h518)
  have h714 := advance_search (n := 77856471) (s := 155293440) (p := 375) (r := 1) h713
  have h715 := split_prime (n := 77856471) (s := 155293440) (p := 373) (r := 1) (by decide) h714 (fun _ => h517)
  have h716 := advance_search (n := 77856471) (s := 155293440) (p := 371) (r := 1) h715
  have h717 := split_jump (n := 77856471) (s := 155293440) (p := 75) (B := 369) (r := 1) (by decide) (by decide) h716
  have h718 := power 1066527 2098560 73 2 2 (by decide +kernel)
  have h719 := split_power (n := 1066527) (s := 2098560) (p := 73) (e := 1) (r := 2) h717 h718
  have h720 := power 84255633 167884800 269 1 1 (by decide +kernel)
  have h721 := power 84255633 167884800 271 1 1 (by decide +kernel)
  have h722 := power 84255633 167884800 277 1 1 (by decide +kernel)
  have h723 := power 84255633 167884800 281 1 1 (by decide +kernel)
  have h724 := power 84255633 167884800 283 1 1 (by decide +kernel)
  have h725 := power 84255633 167884800 293 1 1 (by decide +kernel)
  have h726 := power 84255633 167884800 307 1 1 (by decide +kernel)
  have h727 := power 84255633 167884800 311 1 1 (by decide +kernel)
  have h728 := power 84255633 167884800 313 1 1 (by decide +kernel)
  have h729 := power 84255633 167884800 317 1 1 (by decide +kernel)
  have h730 := power 84255633 167884800 331 1 1 (by decide +kernel)
  have h731 := power 84255633 167884800 337 1 1 (by decide +kernel)
  have h732 := power 84255633 167884800 347 1 1 (by decide +kernel)
  have h733 := power 84255633 167884800 349 1 1 (by decide +kernel)
  have h734 := power 84255633 167884800 353 1 1 (by decide +kernel)
  have h735 := power 84255633 167884800 359 1 1 (by decide +kernel)
  have h736 := power 84255633 167884800 367 1 1 (by decide +kernel)
  have h737 := power 84255633 167884800 373 1 1 (by decide +kernel)
  have h738 := power 84255633 167884800 379 1 1 (by decide +kernel)
  have h739 := power 84255633 167884800 383 1 1 (by decide +kernel)
  have h740 := power 84255633 167884800 389 1 1 (by decide +kernel)
  have h741 := power 84255633 167884800 397 1 1 (by decide +kernel)
  have h742 := power 84255633 167884800 401 1 1 (by decide +kernel)
  have h743 := power 84255633 167884800 409 1 1 (by decide +kernel)
  have h744 := power 84255633 167884800 419 1 1 (by decide +kernel)
  have h745 := power 84255633 167884800 421 1 1 (by decide +kernel)
  have h746 := power 84255633 167884800 431 1 1 (by decide +kernel)
  have h747 := power 84255633 167884800 433 1 1 (by decide +kernel)
  have h748 := power 84255633 167884800 439 1 1 (by decide +kernel)
  have h749 := power 84255633 167884800 443 1 1 (by decide +kernel)
  have h750 := power 84255633 167884800 449 1 1 (by decide +kernel)
  have h751 := power 84255633 167884800 457 1 1 (by decide +kernel)
  have h752 := power 84255633 167884800 461 1 1 (by decide +kernel)
  have h753 := power 84255633 167884800 463 1 1 (by decide +kernel)
  have h754 := power 84255633 167884800 467 1 1 (by decide +kernel)
  have h755 := power 84255633 167884800 479 1 1 (by decide +kernel)
  have h756 := power 84255633 167884800 487 1 1 (by decide +kernel)
  have h757 := power 84255633 167884800 491 1 1 (by decide +kernel)
  have h758 := power 84255633 167884800 499 1 1 (by decide +kernel)
  have h759 := power 84255633 167884800 503 1 1 (by decide +kernel)
  have h760 := power 84255633 167884800 509 1 1 (by decide +kernel)
  have h761 := power 84255633 167884800 521 1 1 (by decide +kernel)
  have h762 := power 84255633 167884800 523 1 1 (by decide +kernel)
  have h763 := scan 84255633 167884800 525 2 (by decide +kernel)
  have h764 := split_prime (n := 84255633) (s := 167884800) (p := 523) (r := 1) (by decide) h763 (fun _ => h762)
  have h765 := split_prime (n := 84255633) (s := 167884800) (p := 521) (r := 1) (by decide) h764 (fun _ => h761)
  have h766 := advance_search (n := 84255633) (s := 167884800) (p := 511) (r := 1) h765
  have h767 := split_prime (n := 84255633) (s := 167884800) (p := 509) (r := 1) (by decide) h766 (fun _ => h760)
  have h768 := advance_search (n := 84255633) (s := 167884800) (p := 505) (r := 1) h767
  have h769 := split_prime (n := 84255633) (s := 167884800) (p := 503) (r := 1) (by decide) h768 (fun _ => h759)
  have h770 := advance_search (n := 84255633) (s := 167884800) (p := 501) (r := 1) h769
  have h771 := split_prime (n := 84255633) (s := 167884800) (p := 499) (r := 1) (by decide) h770 (fun _ => h758)
  have h772 := advance_search (n := 84255633) (s := 167884800) (p := 493) (r := 1) h771
  have h773 := split_prime (n := 84255633) (s := 167884800) (p := 491) (r := 1) (by decide) h772 (fun _ => h757)
  have h774 := advance_search (n := 84255633) (s := 167884800) (p := 489) (r := 1) h773
  have h775 := split_prime (n := 84255633) (s := 167884800) (p := 487) (r := 1) (by decide) h774 (fun _ => h756)
  have h776 := advance_search (n := 84255633) (s := 167884800) (p := 481) (r := 1) h775
  have h777 := split_prime (n := 84255633) (s := 167884800) (p := 479) (r := 1) (by decide) h776 (fun _ => h755)
  have h778 := advance_search (n := 84255633) (s := 167884800) (p := 469) (r := 1) h777
  have h779 := split_prime (n := 84255633) (s := 167884800) (p := 467) (r := 1) (by decide) h778 (fun _ => h754)
  have h780 := advance_search (n := 84255633) (s := 167884800) (p := 465) (r := 1) h779
  have h781 := split_prime (n := 84255633) (s := 167884800) (p := 463) (r := 1) (by decide) h780 (fun _ => h753)
  have h782 := split_prime (n := 84255633) (s := 167884800) (p := 461) (r := 1) (by decide) h781 (fun _ => h752)
  have h783 := advance_search (n := 84255633) (s := 167884800) (p := 459) (r := 1) h782
  have h784 := split_prime (n := 84255633) (s := 167884800) (p := 457) (r := 1) (by decide) h783 (fun _ => h751)
  have h785 := advance_search (n := 84255633) (s := 167884800) (p := 451) (r := 1) h784
  have h786 := split_prime (n := 84255633) (s := 167884800) (p := 449) (r := 1) (by decide) h785 (fun _ => h750)
  have h787 := advance_search (n := 84255633) (s := 167884800) (p := 445) (r := 1) h786
  have h788 := split_prime (n := 84255633) (s := 167884800) (p := 443) (r := 1) (by decide) h787 (fun _ => h749)
  have h789 := advance_search (n := 84255633) (s := 167884800) (p := 441) (r := 1) h788
  have h790 := split_prime (n := 84255633) (s := 167884800) (p := 439) (r := 1) (by decide) h789 (fun _ => h748)
  have h791 := advance_search (n := 84255633) (s := 167884800) (p := 435) (r := 1) h790
  have h792 := split_prime (n := 84255633) (s := 167884800) (p := 433) (r := 1) (by decide) h791 (fun _ => h747)
  have h793 := split_prime (n := 84255633) (s := 167884800) (p := 431) (r := 1) (by decide) h792 (fun _ => h746)
  have h794 := advance_search (n := 84255633) (s := 167884800) (p := 423) (r := 1) h793
  have h795 := split_prime (n := 84255633) (s := 167884800) (p := 421) (r := 1) (by decide) h794 (fun _ => h745)
  have h796 := split_prime (n := 84255633) (s := 167884800) (p := 419) (r := 1) (by decide) h795 (fun _ => h744)
  have h797 := advance_search (n := 84255633) (s := 167884800) (p := 411) (r := 1) h796
  have h798 := split_prime (n := 84255633) (s := 167884800) (p := 409) (r := 1) (by decide) h797 (fun _ => h743)
  have h799 := advance_search (n := 84255633) (s := 167884800) (p := 403) (r := 1) h798
  have h800 := split_prime (n := 84255633) (s := 167884800) (p := 401) (r := 1) (by decide) h799 (fun _ => h742)
  have h801 := advance_search (n := 84255633) (s := 167884800) (p := 399) (r := 1) h800
  have h802 := split_prime (n := 84255633) (s := 167884800) (p := 397) (r := 1) (by decide) h801 (fun _ => h741)
  have h803 := advance_search (n := 84255633) (s := 167884800) (p := 391) (r := 1) h802
  have h804 := split_prime (n := 84255633) (s := 167884800) (p := 389) (r := 1) (by decide) h803 (fun _ => h740)
  have h805 := advance_search (n := 84255633) (s := 167884800) (p := 385) (r := 1) h804
  have h806 := split_prime (n := 84255633) (s := 167884800) (p := 383) (r := 1) (by decide) h805 (fun _ => h739)
  have h807 := advance_search (n := 84255633) (s := 167884800) (p := 381) (r := 1) h806
  have h808 := split_prime (n := 84255633) (s := 167884800) (p := 379) (r := 1) (by decide) h807 (fun _ => h738)
  have h809 := advance_search (n := 84255633) (s := 167884800) (p := 375) (r := 1) h808
  have h810 := split_prime (n := 84255633) (s := 167884800) (p := 373) (r := 1) (by decide) h809 (fun _ => h737)
  have h811 := advance_search (n := 84255633) (s := 167884800) (p := 369) (r := 1) h810
  have h812 := split_prime (n := 84255633) (s := 167884800) (p := 367) (r := 1) (by decide) h811 (fun _ => h736)
  have h813 := advance_search (n := 84255633) (s := 167884800) (p := 361) (r := 1) h812
  have h814 := split_prime (n := 84255633) (s := 167884800) (p := 359) (r := 1) (by decide) h813 (fun _ => h735)
  have h815 := advance_search (n := 84255633) (s := 167884800) (p := 355) (r := 1) h814
  have h816 := split_prime (n := 84255633) (s := 167884800) (p := 353) (r := 1) (by decide) h815 (fun _ => h734)
  have h817 := advance_search (n := 84255633) (s := 167884800) (p := 351) (r := 1) h816
  have h818 := split_prime (n := 84255633) (s := 167884800) (p := 349) (r := 1) (by decide) h817 (fun _ => h733)
  have h819 := split_prime (n := 84255633) (s := 167884800) (p := 347) (r := 1) (by decide) h818 (fun _ => h732)
  have h820 := advance_search (n := 84255633) (s := 167884800) (p := 339) (r := 1) h819
  have h821 := split_prime (n := 84255633) (s := 167884800) (p := 337) (r := 1) (by decide) h820 (fun _ => h731)
  have h822 := advance_search (n := 84255633) (s := 167884800) (p := 333) (r := 1) h821
  have h823 := split_prime (n := 84255633) (s := 167884800) (p := 331) (r := 1) (by decide) h822 (fun _ => h730)
  have h824 := advance_search (n := 84255633) (s := 167884800) (p := 319) (r := 1) h823
  have h825 := split_prime (n := 84255633) (s := 167884800) (p := 317) (r := 1) (by decide) h824 (fun _ => h729)
  have h826 := advance_search (n := 84255633) (s := 167884800) (p := 315) (r := 1) h825
  have h827 := split_prime (n := 84255633) (s := 167884800) (p := 313) (r := 1) (by decide) h826 (fun _ => h728)
  have h828 := split_prime (n := 84255633) (s := 167884800) (p := 311) (r := 1) (by decide) h827 (fun _ => h727)
  have h829 := advance_search (n := 84255633) (s := 167884800) (p := 309) (r := 1) h828
  have h830 := split_prime (n := 84255633) (s := 167884800) (p := 307) (r := 1) (by decide) h829 (fun _ => h726)
  have h831 := advance_search (n := 84255633) (s := 167884800) (p := 295) (r := 1) h830
  have h832 := split_prime (n := 84255633) (s := 167884800) (p := 293) (r := 1) (by decide) h831 (fun _ => h725)
  have h833 := advance_search (n := 84255633) (s := 167884800) (p := 285) (r := 1) h832
  have h834 := split_prime (n := 84255633) (s := 167884800) (p := 283) (r := 1) (by decide) h833 (fun _ => h724)
  have h835 := split_prime (n := 84255633) (s := 167884800) (p := 281) (r := 1) (by decide) h834 (fun _ => h723)
  have h836 := advance_search (n := 84255633) (s := 167884800) (p := 279) (r := 1) h835
  have h837 := split_prime (n := 84255633) (s := 167884800) (p := 277) (r := 1) (by decide) h836 (fun _ => h722)
  have h838 := advance_search (n := 84255633) (s := 167884800) (p := 273) (r := 1) h837
  have h839 := split_prime (n := 84255633) (s := 167884800) (p := 271) (r := 1) (by decide) h838 (fun _ => h721)
  have h840 := split_prime (n := 84255633) (s := 167884800) (p := 269) (r := 1) (by decide) h839 (fun _ => h720)
  have h841 := split_jump (n := 84255633) (s := 167884800) (p := 81) (B := 267) (r := 1) (by decide) (by decide) h840
  have h842 := power 1066527 2098560 79 2 2 (by decide +kernel)
  have h843 := split_power (n := 1066527) (s := 2098560) (p := 79) (e := 1) (r := 2) h841 h842
  have h844 := power 1066527 2098560 83 1 2 (by decide +kernel)
  have h845 := power 1066527 2098560 89 1 2 (by decide +kernel)
  have h846 := power 1066527 2098560 97 1 2 (by decide +kernel)
  have h847 := power 1066527 2098560 101 1 2 (by decide +kernel)
  have h848 := power 109852281 218250240 151 1 1 (by decide +kernel)
  have h849 := power 109852281 218250240 157 1 1 (by decide +kernel)
  have h850 := power 109852281 218250240 163 1 1 (by decide +kernel)
  have h851 := power 109852281 218250240 167 1 1 (by decide +kernel)
  have h852 := power 109852281 218250240 173 1 1 (by decide +kernel)
  have h853 := power 109852281 218250240 179 1 1 (by decide +kernel)
  have h854 := power 109852281 218250240 181 1 1 (by decide +kernel)
  have h855 := power 109852281 218250240 191 1 1 (by decide +kernel)
  have h856 := power 109852281 218250240 193 1 1 (by decide +kernel)
  have h857 := power 109852281 218250240 197 1 1 (by decide +kernel)
  have h858 := power 109852281 218250240 199 1 1 (by decide +kernel)
  have h859 := power 109852281 218250240 211 1 1 (by decide +kernel)
  have h860 := scan 109852281 218250240 213 2 (by decide +kernel)
  have h861 := split_prime (n := 109852281) (s := 218250240) (p := 211) (r := 1) (by decide) h860 (fun _ => h859)
  have h862 := advance_search (n := 109852281) (s := 218250240) (p := 201) (r := 1) h861
  have h863 := split_prime (n := 109852281) (s := 218250240) (p := 199) (r := 1) (by decide) h862 (fun _ => h858)
  have h864 := split_prime (n := 109852281) (s := 218250240) (p := 197) (r := 1) (by decide) h863 (fun _ => h857)
  have h865 := advance_search (n := 109852281) (s := 218250240) (p := 195) (r := 1) h864
  have h866 := split_prime (n := 109852281) (s := 218250240) (p := 193) (r := 1) (by decide) h865 (fun _ => h856)
  have h867 := split_prime (n := 109852281) (s := 218250240) (p := 191) (r := 1) (by decide) h866 (fun _ => h855)
  have h868 := advance_search (n := 109852281) (s := 218250240) (p := 183) (r := 1) h867
  have h869 := split_prime (n := 109852281) (s := 218250240) (p := 181) (r := 1) (by decide) h868 (fun _ => h854)
  have h870 := split_prime (n := 109852281) (s := 218250240) (p := 179) (r := 1) (by decide) h869 (fun _ => h853)
  have h871 := advance_search (n := 109852281) (s := 218250240) (p := 175) (r := 1) h870
  have h872 := split_prime (n := 109852281) (s := 218250240) (p := 173) (r := 1) (by decide) h871 (fun _ => h852)
  have h873 := advance_search (n := 109852281) (s := 218250240) (p := 169) (r := 1) h872
  have h874 := split_prime (n := 109852281) (s := 218250240) (p := 167) (r := 1) (by decide) h873 (fun _ => h851)
  have h875 := advance_search (n := 109852281) (s := 218250240) (p := 165) (r := 1) h874
  have h876 := split_prime (n := 109852281) (s := 218250240) (p := 163) (r := 1) (by decide) h875 (fun _ => h850)
  have h877 := advance_search (n := 109852281) (s := 218250240) (p := 159) (r := 1) h876
  have h878 := split_prime (n := 109852281) (s := 218250240) (p := 157) (r := 1) (by decide) h877 (fun _ => h849)
  have h879 := advance_search (n := 109852281) (s := 218250240) (p := 153) (r := 1) h878
  have h880 := split_prime (n := 109852281) (s := 218250240) (p := 151) (r := 1) (by decide) h879 (fun _ => h848)
  have h881 := split_jump (n := 109852281) (s := 218250240) (p := 105) (B := 149) (r := 1) (by decide) (by decide) h880
  have h882 := power 1066527 2098560 103 2 2 (by decide +kernel)
  have h883 := split_power (n := 1066527) (s := 2098560) (p := 103) (e := 1) (r := 2) h881 h882
  have h884 := power 1066527 2098560 107 1 2 (by decide +kernel)
  have h885 := power 1066527 2098560 109 1 2 (by decide +kernel)
  have h886 := power 1066527 2098560 113 1 2 (by decide +kernel)
  have h887 := power 135448929 268615680 131 1 1 (by decide +kernel)
  have h888 := power 135448929 268615680 137 1 1 (by decide +kernel)
  have h889 := power 135448929 268615680 139 1 1 (by decide +kernel)
  have h890 := power 135448929 268615680 149 1 1 (by decide +kernel)
  have h891 := power 135448929 268615680 151 1 1 (by decide +kernel)
  have h892 := power 135448929 268615680 157 1 1 (by decide +kernel)
  have h893 := power 135448929 268615680 163 1 1 (by decide +kernel)
  have h894 := scan 135448929 268615680 165 2 (by decide +kernel)
  have h895 := split_prime (n := 135448929) (s := 268615680) (p := 163) (r := 1) (by decide) h894 (fun _ => h893)
  have h896 := advance_search (n := 135448929) (s := 268615680) (p := 159) (r := 1) h895
  have h897 := split_prime (n := 135448929) (s := 268615680) (p := 157) (r := 1) (by decide) h896 (fun _ => h892)
  have h898 := advance_search (n := 135448929) (s := 268615680) (p := 153) (r := 1) h897
  have h899 := split_prime (n := 135448929) (s := 268615680) (p := 151) (r := 1) (by decide) h898 (fun _ => h891)
  have h900 := split_prime (n := 135448929) (s := 268615680) (p := 149) (r := 1) (by decide) h899 (fun _ => h890)
  have h901 := advance_search (n := 135448929) (s := 268615680) (p := 141) (r := 1) h900
  have h902 := split_prime (n := 135448929) (s := 268615680) (p := 139) (r := 1) (by decide) h901 (fun _ => h889)
  have h903 := split_prime (n := 135448929) (s := 268615680) (p := 137) (r := 1) (by decide) h902 (fun _ => h888)
  have h904 := advance_search (n := 135448929) (s := 268615680) (p := 133) (r := 1) h903
  have h905 := split_prime (n := 135448929) (s := 268615680) (p := 131) (r := 1) (by decide) h904 (fun _ => h887)
  have h906 := advance_search (n := 135448929) (s := 268615680) (p := 129) (r := 1) h905
  have h907 := power 1066527 2098560 127 2 2 (by decide +kernel)
  have h908 := split_power (n := 1066527) (s := 2098560) (p := 127) (e := 1) (r := 2) h906 h907
  have h909 := power 1066527 2098560 131 1 2 (by decide +kernel)
  have h910 := power 1066527 2098560 137 1 2 (by decide +kernel)
  have h911 := power 1066527 2098560 139 1 2 (by decide +kernel)
  have h912 := power 1066527 2098560 149 1 2 (by decide +kernel)
  have h913 := power 1066527 2098560 151 1 2 (by decide +kernel)
  have h914 := power 1066527 2098560 157 1 2 (by decide +kernel)
  have h915 := power 1066527 2098560 163 1 2 (by decide +kernel)
  have h916 := scan 1066527 2098560 165 3 (by decide +kernel)
  have h917 := split_prime (n := 1066527) (s := 2098560) (p := 163) (r := 2) (by decide) h916 (fun _ => h915)
  have h918 := advance_search (n := 1066527) (s := 2098560) (p := 159) (r := 2) h917
  have h919 := split_prime (n := 1066527) (s := 2098560) (p := 157) (r := 2) (by decide) h918 (fun _ => h914)
  have h920 := advance_search (n := 1066527) (s := 2098560) (p := 153) (r := 2) h919
  have h921 := split_prime (n := 1066527) (s := 2098560) (p := 151) (r := 2) (by decide) h920 (fun _ => h913)
  have h922 := split_prime (n := 1066527) (s := 2098560) (p := 149) (r := 2) (by decide) h921 (fun _ => h912)
  have h923 := advance_search (n := 1066527) (s := 2098560) (p := 141) (r := 2) h922
  have h924 := split_prime (n := 1066527) (s := 2098560) (p := 139) (r := 2) (by decide) h923 (fun _ => h911)
  have h925 := split_prime (n := 1066527) (s := 2098560) (p := 137) (r := 2) (by decide) h924 (fun _ => h910)
  have h926 := advance_search (n := 1066527) (s := 2098560) (p := 133) (r := 2) h925
  have h927 := split_prime (n := 1066527) (s := 2098560) (p := 131) (r := 2) (by decide) h926 (fun _ => h909)
  have h928 := advance_search (n := 1066527) (s := 2098560) (p := 129) (r := 2) h927
  have h929 := split_prime (n := 1066527) (s := 2098560) (p := 127) (r := 2) (by decide) h928 (fun _ => h908)
  have h930 := advance_search (n := 1066527) (s := 2098560) (p := 115) (r := 2) h929
  have h931 := split_prime (n := 1066527) (s := 2098560) (p := 113) (r := 2) (by decide) h930 (fun _ => h886)
  have h932 := advance_search (n := 1066527) (s := 2098560) (p := 111) (r := 2) h931
  have h933 := split_prime (n := 1066527) (s := 2098560) (p := 109) (r := 2) (by decide) h932 (fun _ => h885)
  have h934 := split_prime (n := 1066527) (s := 2098560) (p := 107) (r := 2) (by decide) h933 (fun _ => h884)
  have h935 := advance_search (n := 1066527) (s := 2098560) (p := 105) (r := 2) h934
  have h936 := split_prime (n := 1066527) (s := 2098560) (p := 103) (r := 2) (by decide) h935 (fun _ => h883)
  have h937 := split_prime (n := 1066527) (s := 2098560) (p := 101) (r := 2) (by decide) h936 (fun _ => h847)
  have h938 := advance_search (n := 1066527) (s := 2098560) (p := 99) (r := 2) h937
  have h939 := split_prime (n := 1066527) (s := 2098560) (p := 97) (r := 2) (by decide) h938 (fun _ => h846)
  have h940 := advance_search (n := 1066527) (s := 2098560) (p := 91) (r := 2) h939
  have h941 := split_prime (n := 1066527) (s := 2098560) (p := 89) (r := 2) (by decide) h940 (fun _ => h845)
  have h942 := advance_search (n := 1066527) (s := 2098560) (p := 85) (r := 2) h941
  have h943 := split_prime (n := 1066527) (s := 2098560) (p := 83) (r := 2) (by decide) h942 (fun _ => h844)
  have h944 := advance_search (n := 1066527) (s := 2098560) (p := 81) (r := 2) h943
  have h945 := split_prime (n := 1066527) (s := 2098560) (p := 79) (r := 2) (by decide) h944 (fun _ => h843)
  have h946 := advance_search (n := 1066527) (s := 2098560) (p := 75) (r := 2) h945
  have h947 := split_prime (n := 1066527) (s := 2098560) (p := 73) (r := 2) (by decide) h946 (fun _ => h719)
  have h948 := split_prime (n := 1066527) (s := 2098560) (p := 71) (r := 2) (by decide) h947 (fun _ => h516)
  have h949 := advance_search (n := 1066527) (s := 2098560) (p := 69) (r := 2) h948
  have h950 := split_prime (n := 1066527) (s := 2098560) (p := 67) (r := 2) (by decide) h949 (fun _ => h515)
  have h951 := advance_search (n := 1066527) (s := 2098560) (p := 63) (r := 2) h950
  have h952 := split_prime (n := 1066527) (s := 2098560) (p := 61) (r := 2) (by decide) h951 (fun _ => h142)
  have h953 := split_jump (n := 1066527) (s := 2098560) (p := 21) (B := 59) (r := 2) (by decide) (by decide) h952
  have h954 := scan 20264013 39977568 21 3 (by decide +kernel)
  have h955 := power 385016247 759678720 79 1 2 (by decide +kernel)
  have h956 := power 385016247 759678720 83 1 2 (by decide +kernel)
  have h957 := power 385016247 759678720 89 1 2 (by decide +kernel)
  have h958 := power 385016247 759678720 97 1 2 (by decide +kernel)
  have h959 := power 385016247 759678720 101 1 2 (by decide +kernel)
  have h960 := power 385016247 759678720 103 1 2 (by decide +kernel)
  have h961 := power 385016247 759678720 107 1 2 (by decide +kernel)
  have h962 := power 385016247 759678720 109 1 2 (by decide +kernel)
  have h963 := power 385016247 759678720 113 1 2 (by decide +kernel)
  have h964 := power 385016247 759678720 127 1 2 (by decide +kernel)
  have h965 := power 385016247 759678720 131 1 2 (by decide +kernel)
  have h966 := power 385016247 759678720 137 1 2 (by decide +kernel)
  have h967 := power 385016247 759678720 139 1 2 (by decide +kernel)
  have h968 := power 385016247 759678720 149 1 2 (by decide +kernel)
  have h969 := power 385016247 759678720 151 1 2 (by decide +kernel)
  have h970 := power 385016247 759678720 157 1 2 (by decide +kernel)
  have h971 := scan 385016247 759678720 159 3 (by decide +kernel)
  have h972 := split_prime (n := 385016247) (s := 759678720) (p := 157) (r := 2) (by decide) h971 (fun _ => h970)
  have h973 := advance_search (n := 385016247) (s := 759678720) (p := 153) (r := 2) h972
  have h974 := split_prime (n := 385016247) (s := 759678720) (p := 151) (r := 2) (by decide) h973 (fun _ => h969)
  have h975 := split_prime (n := 385016247) (s := 759678720) (p := 149) (r := 2) (by decide) h974 (fun _ => h968)
  have h976 := advance_search (n := 385016247) (s := 759678720) (p := 141) (r := 2) h975
  have h977 := split_prime (n := 385016247) (s := 759678720) (p := 139) (r := 2) (by decide) h976 (fun _ => h967)
  have h978 := split_prime (n := 385016247) (s := 759678720) (p := 137) (r := 2) (by decide) h977 (fun _ => h966)
  have h979 := advance_search (n := 385016247) (s := 759678720) (p := 133) (r := 2) h978
  have h980 := split_prime (n := 385016247) (s := 759678720) (p := 131) (r := 2) (by decide) h979 (fun _ => h965)
  have h981 := advance_search (n := 385016247) (s := 759678720) (p := 129) (r := 2) h980
  have h982 := split_prime (n := 385016247) (s := 759678720) (p := 127) (r := 2) (by decide) h981 (fun _ => h964)
  have h983 := advance_search (n := 385016247) (s := 759678720) (p := 115) (r := 2) h982
  have h984 := split_prime (n := 385016247) (s := 759678720) (p := 113) (r := 2) (by decide) h983 (fun _ => h963)
  have h985 := advance_search (n := 385016247) (s := 759678720) (p := 111) (r := 2) h984
  have h986 := split_prime (n := 385016247) (s := 759678720) (p := 109) (r := 2) (by decide) h985 (fun _ => h962)
  have h987 := split_prime (n := 385016247) (s := 759678720) (p := 107) (r := 2) (by decide) h986 (fun _ => h961)
  have h988 := advance_search (n := 385016247) (s := 759678720) (p := 105) (r := 2) h987
  have h989 := split_prime (n := 385016247) (s := 759678720) (p := 103) (r := 2) (by decide) h988 (fun _ => h960)
  have h990 := split_prime (n := 385016247) (s := 759678720) (p := 101) (r := 2) (by decide) h989 (fun _ => h959)
  have h991 := advance_search (n := 385016247) (s := 759678720) (p := 99) (r := 2) h990
  have h992 := split_prime (n := 385016247) (s := 759678720) (p := 97) (r := 2) (by decide) h991 (fun _ => h958)
  have h993 := advance_search (n := 385016247) (s := 759678720) (p := 91) (r := 2) h992
  have h994 := split_prime (n := 385016247) (s := 759678720) (p := 89) (r := 2) (by decide) h993 (fun _ => h957)
  have h995 := advance_search (n := 385016247) (s := 759678720) (p := 85) (r := 2) h994
  have h996 := split_prime (n := 385016247) (s := 759678720) (p := 83) (r := 2) (by decide) h995 (fun _ => h956)
  have h997 := advance_search (n := 385016247) (s := 759678720) (p := 81) (r := 2) h996
  have h998 := split_prime (n := 385016247) (s := 759678720) (p := 79) (r := 2) (by decide) h997 (fun _ => h955)
  have h999 := advance_search (n := 385016247) (s := 759678720) (p := 75) (r := 2) h998
  have h1000 := split_jump (n := 385016247) (s := 759678720) (p := 21) (B := 73) (r := 2) (by decide) (by decide) h999
  have h1001 := power 56133 104928 19 4 3 (by decide +kernel)
  have h1002 := split_power (n := 56133) (s := 104928) (p := 19) (e := 3) (r := 3) h1000 h1001
  have h1003 := split_power (n := 56133) (s := 104928) (p := 19) (e := 2) (r := 3) h954 h1002
  have h1004 := split_power (n := 56133) (s := 104928) (p := 19) (e := 1) (r := 3) h953 h1003
  have h1005 := power 56133 104928 23 1 3 (by decide +kernel)
  have h1006 := scan 1627857 3147840 31 3 (by decide +kernel)
  have h1007 := power 47207853 91392288 31 1 2 (by decide +kernel)
  have h1008 := power 1746690561 3472906944 173 1 1 (by decide +kernel)
  have h1009 := power 1746690561 3472906944 179 1 1 (by decide +kernel)
  have h1010 := power 1746690561 3472906944 181 1 1 (by decide +kernel)
  have h1011 := power 1746690561 3472906944 191 1 1 (by decide +kernel)
  have h1012 := power 1746690561 3472906944 193 1 1 (by decide +kernel)
  have h1013 := power 1746690561 3472906944 197 1 1 (by decide +kernel)
  have h1014 := power 1746690561 3472906944 199 1 1 (by decide +kernel)
  have h1015 := power 1746690561 3472906944 211 1 1 (by decide +kernel)
  have h1016 := power 1746690561 3472906944 223 1 1 (by decide +kernel)
  have h1017 := power 1746690561 3472906944 227 1 1 (by decide +kernel)
  have h1018 := power 1746690561 3472906944 229 1 1 (by decide +kernel)
  have h1019 := power 1746690561 3472906944 233 1 1 (by decide +kernel)
  have h1020 := power 1746690561 3472906944 239 1 1 (by decide +kernel)
  have h1021 := power 1746690561 3472906944 241 1 1 (by decide +kernel)
  have h1022 := power 1746690561 3472906944 251 1 1 (by decide +kernel)
  have h1023 := power 1746690561 3472906944 257 1 1 (by decide +kernel)
  have h1024 := power 1746690561 3472906944 263 1 1 (by decide +kernel)
  have h1025 := power 1746690561 3472906944 269 1 1 (by decide +kernel)
  have h1026 := power 1746690561 3472906944 271 1 1 (by decide +kernel)
  have h1027 := scan 1746690561 3472906944 273 2 (by decide +kernel)
  have h1028 := split_prime (n := 1746690561) (s := 3472906944) (p := 271) (r := 1) (by decide) h1027 (fun _ => h1026)
  have h1029 := split_prime (n := 1746690561) (s := 3472906944) (p := 269) (r := 1) (by decide) h1028 (fun _ => h1025)
  have h1030 := advance_search (n := 1746690561) (s := 3472906944) (p := 265) (r := 1) h1029
  have h1031 := split_prime (n := 1746690561) (s := 3472906944) (p := 263) (r := 1) (by decide) h1030 (fun _ => h1024)
  have h1032 := advance_search (n := 1746690561) (s := 3472906944) (p := 259) (r := 1) h1031
  have h1033 := split_prime (n := 1746690561) (s := 3472906944) (p := 257) (r := 1) (by decide) h1032 (fun _ => h1023)
  have h1034 := advance_search (n := 1746690561) (s := 3472906944) (p := 253) (r := 1) h1033
  have h1035 := split_prime (n := 1746690561) (s := 3472906944) (p := 251) (r := 1) (by decide) h1034 (fun _ => h1022)
  have h1036 := advance_search (n := 1746690561) (s := 3472906944) (p := 243) (r := 1) h1035
  have h1037 := split_prime (n := 1746690561) (s := 3472906944) (p := 241) (r := 1) (by decide) h1036 (fun _ => h1021)
  have h1038 := split_prime (n := 1746690561) (s := 3472906944) (p := 239) (r := 1) (by decide) h1037 (fun _ => h1020)
  have h1039 := advance_search (n := 1746690561) (s := 3472906944) (p := 235) (r := 1) h1038
  have h1040 := split_prime (n := 1746690561) (s := 3472906944) (p := 233) (r := 1) (by decide) h1039 (fun _ => h1019)
  have h1041 := advance_search (n := 1746690561) (s := 3472906944) (p := 231) (r := 1) h1040
  have h1042 := split_prime (n := 1746690561) (s := 3472906944) (p := 229) (r := 1) (by decide) h1041 (fun _ => h1018)
  have h1043 := split_prime (n := 1746690561) (s := 3472906944) (p := 227) (r := 1) (by decide) h1042 (fun _ => h1017)
  have h1044 := advance_search (n := 1746690561) (s := 3472906944) (p := 225) (r := 1) h1043
  have h1045 := split_prime (n := 1746690561) (s := 3472906944) (p := 223) (r := 1) (by decide) h1044 (fun _ => h1016)
  have h1046 := advance_search (n := 1746690561) (s := 3472906944) (p := 213) (r := 1) h1045
  have h1047 := split_prime (n := 1746690561) (s := 3472906944) (p := 211) (r := 1) (by decide) h1046 (fun _ => h1015)
  have h1048 := advance_search (n := 1746690561) (s := 3472906944) (p := 201) (r := 1) h1047
  have h1049 := split_prime (n := 1746690561) (s := 3472906944) (p := 199) (r := 1) (by decide) h1048 (fun _ => h1014)
  have h1050 := split_prime (n := 1746690561) (s := 3472906944) (p := 197) (r := 1) (by decide) h1049 (fun _ => h1013)
  have h1051 := advance_search (n := 1746690561) (s := 3472906944) (p := 195) (r := 1) h1050
  have h1052 := split_prime (n := 1746690561) (s := 3472906944) (p := 193) (r := 1) (by decide) h1051 (fun _ => h1012)
  have h1053 := split_prime (n := 1746690561) (s := 3472906944) (p := 191) (r := 1) (by decide) h1052 (fun _ => h1011)
  have h1054 := advance_search (n := 1746690561) (s := 3472906944) (p := 183) (r := 1) h1053
  have h1055 := split_prime (n := 1746690561) (s := 3472906944) (p := 181) (r := 1) (by decide) h1054 (fun _ => h1010)
  have h1056 := split_prime (n := 1746690561) (s := 3472906944) (p := 179) (r := 1) (by decide) h1055 (fun _ => h1009)
  have h1057 := advance_search (n := 1746690561) (s := 3472906944) (p := 175) (r := 1) h1056
  have h1058 := split_prime (n := 1746690561) (s := 3472906944) (p := 173) (r := 1) (by decide) h1057 (fun _ => h1008)
  have h1059 := advance_search (n := 1746690561) (s := 3472906944) (p := 171) (r := 1) h1058
  have h1060 := split_jump (n := 1746690561) (s := 3472906944) (p := 39) (B := 169) (r := 1) (by decide) (by decide) h1059
  have h1061 := power 47207853 91392288 37 2 2 (by decide +kernel)
  have h1062 := split_power (n := 47207853) (s := 91392288) (p := 37) (e := 1) (r := 2) h1060 h1061
  have h1063 := power 47207853 91392288 41 1 2 (by decide +kernel)
  have h1064 := power 47207853 91392288 43 1 2 (by decide +kernel)
  have h1065 := power 47207853 91392288 47 1 2 (by decide +kernel)
  have h1066 := power 47207853 91392288 53 1 2 (by decide +kernel)
  have h1067 := power 47207853 91392288 59 1 2 (by decide +kernel)
  have h1068 := power 47207853 91392288 61 1 2 (by decide +kernel)
  have h1069 := scan 47207853 91392288 63 3 (by decide +kernel)
  have h1070 := split_prime (n := 47207853) (s := 91392288) (p := 61) (r := 2) (by decide) h1069 (fun _ => h1068)
  have h1071 := split_prime (n := 47207853) (s := 91392288) (p := 59) (r := 2) (by decide) h1070 (fun _ => h1067)
  have h1072 := advance_search (n := 47207853) (s := 91392288) (p := 55) (r := 2) h1071
  have h1073 := split_prime (n := 47207853) (s := 91392288) (p := 53) (r := 2) (by decide) h1072 (fun _ => h1066)
  have h1074 := advance_search (n := 47207853) (s := 91392288) (p := 49) (r := 2) h1073
  have h1075 := split_prime (n := 47207853) (s := 91392288) (p := 47) (r := 2) (by decide) h1074 (fun _ => h1065)
  have h1076 := advance_search (n := 47207853) (s := 91392288) (p := 45) (r := 2) h1075
  have h1077 := split_prime (n := 47207853) (s := 91392288) (p := 43) (r := 2) (by decide) h1076 (fun _ => h1064)
  have h1078 := split_prime (n := 47207853) (s := 91392288) (p := 41) (r := 2) (by decide) h1077 (fun _ => h1063)
  have h1079 := advance_search (n := 47207853) (s := 91392288) (p := 39) (r := 2) h1078
  have h1080 := split_prime (n := 47207853) (s := 91392288) (p := 37) (r := 2) (by decide) h1079 (fun _ => h1062)
  have h1081 := advance_search (n := 47207853) (s := 91392288) (p := 33) (r := 2) h1080
  have h1082 := split_prime (n := 47207853) (s := 91392288) (p := 31) (r := 2) (by decide) h1081 (fun _ => h1007)
  have h1083 := power 56133 104928 29 3 3 (by decide +kernel)
  have h1084 := split_power (n := 56133) (s := 104928) (p := 29) (e := 2) (r := 3) h1082 h1083
  have h1085 := split_power (n := 56133) (s := 104928) (p := 29) (e := 1) (r := 3) h1006 h1084
  have h1086 := power 64384551 127592448 109 1 1 (by decide +kernel)
  have h1087 := power 64384551 127592448 113 1 1 (by decide +kernel)
  have h1088 := power 64384551 127592448 127 1 1 (by decide +kernel)
  have h1089 := power 64384551 127592448 131 1 1 (by decide +kernel)
  have h1090 := power 64384551 127592448 137 1 1 (by decide +kernel)
  have h1091 := power 64384551 127592448 139 1 1 (by decide +kernel)
  have h1092 := power 64384551 127592448 149 1 1 (by decide +kernel)
  have h1093 := power 64384551 127592448 151 1 1 (by decide +kernel)
  have h1094 := scan 64384551 127592448 153 2 (by decide +kernel)
  have h1095 := split_prime (n := 64384551) (s := 127592448) (p := 151) (r := 1) (by decide) h1094 (fun _ => h1093)
  have h1096 := split_prime (n := 64384551) (s := 127592448) (p := 149) (r := 1) (by decide) h1095 (fun _ => h1092)
  have h1097 := advance_search (n := 64384551) (s := 127592448) (p := 141) (r := 1) h1096
  have h1098 := split_prime (n := 64384551) (s := 127592448) (p := 139) (r := 1) (by decide) h1097 (fun _ => h1091)
  have h1099 := split_prime (n := 64384551) (s := 127592448) (p := 137) (r := 1) (by decide) h1098 (fun _ => h1090)
  have h1100 := advance_search (n := 64384551) (s := 127592448) (p := 133) (r := 1) h1099
  have h1101 := split_prime (n := 64384551) (s := 127592448) (p := 131) (r := 1) (by decide) h1100 (fun _ => h1089)
  have h1102 := advance_search (n := 64384551) (s := 127592448) (p := 129) (r := 1) h1101
  have h1103 := split_prime (n := 64384551) (s := 127592448) (p := 127) (r := 1) (by decide) h1102 (fun _ => h1088)
  have h1104 := advance_search (n := 64384551) (s := 127592448) (p := 115) (r := 1) h1103
  have h1105 := split_prime (n := 64384551) (s := 127592448) (p := 113) (r := 1) (by decide) h1104 (fun _ => h1087)
  have h1106 := advance_search (n := 64384551) (s := 127592448) (p := 111) (r := 1) h1105
  have h1107 := split_prime (n := 64384551) (s := 127592448) (p := 109) (r := 1) (by decide) h1106 (fun _ => h1086)
  have h1108 := split_jump (n := 64384551) (s := 127592448) (p := 39) (B := 107) (r := 1) (by decide) (by decide) h1107
  have h1109 := power 1740123 3357696 37 2 2 (by decide +kernel)
  have h1110 := split_power (n := 1740123) (s := 3357696) (p := 37) (e := 1) (r := 2) h1108 h1109
  have h1111 := power 1740123 3357696 41 1 2 (by decide +kernel)
  have h1112 := power 1740123 3357696 43 1 2 (by decide +kernel)
  have h1113 := power 1740123 3357696 47 1 2 (by decide +kernel)
  have h1114 := power 1740123 3357696 53 1 2 (by decide +kernel)
  have h1115 := power 1740123 3357696 59 1 2 (by decide +kernel)
  have h1116 := power 1740123 3357696 61 1 2 (by decide +kernel)
  have h1117 := power 1740123 3357696 67 1 2 (by decide +kernel)
  have h1118 := scan 1740123 3357696 69 3 (by decide +kernel)
  have h1119 := split_prime (n := 1740123) (s := 3357696) (p := 67) (r := 2) (by decide) h1118 (fun _ => h1117)
  have h1120 := advance_search (n := 1740123) (s := 3357696) (p := 63) (r := 2) h1119
  have h1121 := split_prime (n := 1740123) (s := 3357696) (p := 61) (r := 2) (by decide) h1120 (fun _ => h1116)
  have h1122 := split_prime (n := 1740123) (s := 3357696) (p := 59) (r := 2) (by decide) h1121 (fun _ => h1115)
  have h1123 := advance_search (n := 1740123) (s := 3357696) (p := 55) (r := 2) h1122
  have h1124 := split_prime (n := 1740123) (s := 3357696) (p := 53) (r := 2) (by decide) h1123 (fun _ => h1114)
  have h1125 := advance_search (n := 1740123) (s := 3357696) (p := 49) (r := 2) h1124
  have h1126 := split_prime (n := 1740123) (s := 3357696) (p := 47) (r := 2) (by decide) h1125 (fun _ => h1113)
  have h1127 := advance_search (n := 1740123) (s := 3357696) (p := 45) (r := 2) h1126
  have h1128 := split_prime (n := 1740123) (s := 3357696) (p := 43) (r := 2) (by decide) h1127 (fun _ => h1112)
  have h1129 := split_prime (n := 1740123) (s := 3357696) (p := 41) (r := 2) (by decide) h1128 (fun _ => h1111)
  have h1130 := advance_search (n := 1740123) (s := 3357696) (p := 39) (r := 2) h1129
  have h1131 := split_prime (n := 1740123) (s := 3357696) (p := 37) (r := 2) (by decide) h1130 (fun _ => h1110)
  have h1132 := advance_search (n := 1740123) (s := 3357696) (p := 33) (r := 2) h1131
  have h1133 := power 56133 104928 31 2 3 (by decide +kernel)
  have h1134 := split_power (n := 56133) (s := 104928) (p := 31) (e := 1) (r := 3) h1132 h1133
  have h1135 := power 2076921 3987264 41 1 2 (by decide +kernel)
  have h1136 := scan 2076921 3987264 43 3 (by decide +kernel)
  have h1137 := split_prime (n := 2076921) (s := 3987264) (p := 41) (r := 2) (by decide) h1136 (fun _ => h1135)
  have h1138 := advance_search (n := 2076921) (s := 3987264) (p := 39) (r := 2) h1137
  have h1139 := power 56133 104928 37 2 3 (by decide +kernel)
  have h1140 := split_power (n := 56133) (s := 104928) (p := 37) (e := 1) (r := 3) h1138 h1139
  have h1141 := scan 56133 104928 39 4 (by decide +kernel)
  have h1142 := split_prime (n := 56133) (s := 104928) (p := 37) (r := 3) (by decide) h1141 (fun _ => h1140)
  have h1143 := advance_search (n := 56133) (s := 104928) (p := 33) (r := 3) h1142
  have h1144 := split_prime (n := 56133) (s := 104928) (p := 31) (r := 3) (by decide) h1143 (fun _ => h1134)
  have h1145 := split_prime (n := 56133) (s := 104928) (p := 29) (r := 3) (by decide) h1144 (fun _ => h1085)
  have h1146 := advance_search (n := 56133) (s := 104928) (p := 25) (r := 3) h1145
  have h1147 := split_prime (n := 56133) (s := 104928) (p := 23) (r := 3) (by decide) h1146 (fun _ => h1005)
  have h1148 := advance_search (n := 56133) (s := 104928) (p := 21) (r := 3) h1147
  have h1149 := split_prime (n := 56133) (s := 104928) (p := 19) (r := 3) (by decide) h1148 (fun _ => h1004)
  have h1150 := split_prime (n := 56133) (s := 104928) (p := 17) (r := 3) (by decide) h1149 (fun _ => h141)
  have h1151 := advance_search (n := 56133) (s := 104928) (p := 15) (r := 3) h1150
  have h1152 := split_jump (n := 56133) (s := 104928) (p := 13) (B := 13) (r := 3) (by decide) (by decide) h1151
  have h1153 := scan 617463 1162952 13 4 (by decide +kernel)
  have h1154 := power 6792093 12801216 17 1 3 (by decide +kernel)
  have h1155 := power 6792093 12801216 19 1 3 (by decide +kernel)
  have h1156 := power 6792093 12801216 23 1 3 (by decide +kernel)
  have h1157 := power 6792093 12801216 29 1 3 (by decide +kernel)
  have h1158 := power 210554883 409638912 37 1 2 (by decide +kernel)
  have h1159 := power 210554883 409638912 41 1 2 (by decide +kernel)
  have h1160 := power 210554883 409638912 43 1 2 (by decide +kernel)
  have h1161 := power 210554883 409638912 47 1 2 (by decide +kernel)
  have h1162 := power 210554883 409638912 53 1 2 (by decide +kernel)
  have h1163 := power 210554883 409638912 59 1 2 (by decide +kernel)
  have h1164 := power 210554883 409638912 61 1 2 (by decide +kernel)
  have h1165 := power 210554883 409638912 67 1 2 (by decide +kernel)
  have h1166 := scan 210554883 409638912 69 3 (by decide +kernel)
  have h1167 := split_prime (n := 210554883) (s := 409638912) (p := 67) (r := 2) (by decide) h1166 (fun _ => h1165)
  have h1168 := advance_search (n := 210554883) (s := 409638912) (p := 63) (r := 2) h1167
  have h1169 := split_prime (n := 210554883) (s := 409638912) (p := 61) (r := 2) (by decide) h1168 (fun _ => h1164)
  have h1170 := split_prime (n := 210554883) (s := 409638912) (p := 59) (r := 2) (by decide) h1169 (fun _ => h1163)
  have h1171 := advance_search (n := 210554883) (s := 409638912) (p := 55) (r := 2) h1170
  have h1172 := split_prime (n := 210554883) (s := 409638912) (p := 53) (r := 2) (by decide) h1171 (fun _ => h1162)
  have h1173 := advance_search (n := 210554883) (s := 409638912) (p := 49) (r := 2) h1172
  have h1174 := split_prime (n := 210554883) (s := 409638912) (p := 47) (r := 2) (by decide) h1173 (fun _ => h1161)
  have h1175 := advance_search (n := 210554883) (s := 409638912) (p := 45) (r := 2) h1174
  have h1176 := split_prime (n := 210554883) (s := 409638912) (p := 43) (r := 2) (by decide) h1175 (fun _ => h1160)
  have h1177 := split_prime (n := 210554883) (s := 409638912) (p := 41) (r := 2) (by decide) h1176 (fun _ => h1159)
  have h1178 := advance_search (n := 210554883) (s := 409638912) (p := 39) (r := 2) h1177
  have h1179 := split_prime (n := 210554883) (s := 409638912) (p := 37) (r := 2) (by decide) h1178 (fun _ => h1158)
  have h1180 := split_jump (n := 210554883) (s := 409638912) (p := 33) (B := 35) (r := 2) (by decide) (by decide) h1179
  have h1181 := power 6792093 12801216 31 2 3 (by decide +kernel)
  have h1182 := split_power (n := 6792093) (s := 12801216) (p := 31) (e := 1) (r := 3) h1180 h1181
  have h1183 := power 6792093 12801216 37 1 3 (by decide +kernel)
  have h1184 := scan 6792093 12801216 39 4 (by decide +kernel)
  have h1185 := split_prime (n := 6792093) (s := 12801216) (p := 37) (r := 3) (by decide) h1184 (fun _ => h1183)
  have h1186 := advance_search (n := 6792093) (s := 12801216) (p := 33) (r := 3) h1185
  have h1187 := split_prime (n := 6792093) (s := 12801216) (p := 31) (r := 3) (by decide) h1186 (fun _ => h1182)
  have h1188 := split_prime (n := 6792093) (s := 12801216) (p := 29) (r := 3) (by decide) h1187 (fun _ => h1157)
  have h1189 := advance_search (n := 6792093) (s := 12801216) (p := 25) (r := 3) h1188
  have h1190 := split_prime (n := 6792093) (s := 12801216) (p := 23) (r := 3) (by decide) h1189 (fun _ => h1156)
  have h1191 := advance_search (n := 6792093) (s := 12801216) (p := 21) (r := 3) h1190
  have h1192 := split_prime (n := 6792093) (s := 12801216) (p := 19) (r := 3) (by decide) h1191 (fun _ => h1155)
  have h1193 := split_prime (n := 6792093) (s := 12801216) (p := 17) (r := 3) (by decide) h1192 (fun _ => h1154)
  have h1194 := split_jump (n := 6792093) (s := 12801216) (p := 13) (B := 15) (r := 3) (by decide) (by decide) h1193
  have h1195 := power 74713023 140822120 17 1 3 (by decide +kernel)
  have h1196 := power 74713023 140822120 19 1 3 (by decide +kernel)
  have h1197 := power 74713023 140822120 23 1 3 (by decide +kernel)
  have h1198 := power 2166677667 4224663600 41 1 2 (by decide +kernel)
  have h1199 := power 2166677667 4224663600 43 1 2 (by decide +kernel)
  have h1200 := power 2166677667 4224663600 47 1 2 (by decide +kernel)
  have h1201 := power 2166677667 4224663600 53 1 2 (by decide +kernel)
  have h1202 := power 2166677667 4224663600 59 1 2 (by decide +kernel)
  have h1203 := power 2166677667 4224663600 61 1 2 (by decide +kernel)
  have h1204 := scan 2166677667 4224663600 63 3 (by decide +kernel)
  have h1205 := split_prime (n := 2166677667) (s := 4224663600) (p := 61) (r := 2) (by decide) h1204 (fun _ => h1203)
  have h1206 := split_prime (n := 2166677667) (s := 4224663600) (p := 59) (r := 2) (by decide) h1205 (fun _ => h1202)
  have h1207 := advance_search (n := 2166677667) (s := 4224663600) (p := 55) (r := 2) h1206
  have h1208 := split_prime (n := 2166677667) (s := 4224663600) (p := 53) (r := 2) (by decide) h1207 (fun _ => h1201)
  have h1209 := advance_search (n := 2166677667) (s := 4224663600) (p := 49) (r := 2) h1208
  have h1210 := split_prime (n := 2166677667) (s := 4224663600) (p := 47) (r := 2) (by decide) h1209 (fun _ => h1200)
  have h1211 := advance_search (n := 2166677667) (s := 4224663600) (p := 45) (r := 2) h1210
  have h1212 := split_prime (n := 2166677667) (s := 4224663600) (p := 43) (r := 2) (by decide) h1211 (fun _ => h1199)
  have h1213 := split_prime (n := 2166677667) (s := 4224663600) (p := 41) (r := 2) (by decide) h1212 (fun _ => h1198)
  have h1214 := advance_search (n := 2166677667) (s := 4224663600) (p := 39) (r := 2) h1213
  have h1215 := split_jump (n := 2166677667) (s := 4224663600) (p := 31) (B := 37) (r := 2) (by decide) (by decide) h1214
  have h1216 := power 74713023 140822120 29 2 3 (by decide +kernel)
  have h1217 := split_power (n := 74713023) (s := 140822120) (p := 29) (e := 1) (r := 3) h1215 h1216
  have h1218 := power 2316103713 4506307840 37 1 2 (by decide +kernel)
  have h1219 := power 2316103713 4506307840 41 1 2 (by decide +kernel)
  have h1220 := power 2316103713 4506307840 43 1 2 (by decide +kernel)
  have h1221 := power 2316103713 4506307840 47 1 2 (by decide +kernel)
  have h1222 := power 2316103713 4506307840 53 1 2 (by decide +kernel)
  have h1223 := power 2316103713 4506307840 59 1 2 (by decide +kernel)
  have h1224 := power 2316103713 4506307840 61 1 2 (by decide +kernel)
  have h1225 := power 2316103713 4506307840 67 1 2 (by decide +kernel)
  have h1226 := scan 2316103713 4506307840 69 3 (by decide +kernel)
  have h1227 := split_prime (n := 2316103713) (s := 4506307840) (p := 67) (r := 2) (by decide) h1226 (fun _ => h1225)
  have h1228 := advance_search (n := 2316103713) (s := 4506307840) (p := 63) (r := 2) h1227
  have h1229 := split_prime (n := 2316103713) (s := 4506307840) (p := 61) (r := 2) (by decide) h1228 (fun _ => h1224)
  have h1230 := split_prime (n := 2316103713) (s := 4506307840) (p := 59) (r := 2) (by decide) h1229 (fun _ => h1223)
  have h1231 := advance_search (n := 2316103713) (s := 4506307840) (p := 55) (r := 2) h1230
  have h1232 := split_prime (n := 2316103713) (s := 4506307840) (p := 53) (r := 2) (by decide) h1231 (fun _ => h1222)
  have h1233 := advance_search (n := 2316103713) (s := 4506307840) (p := 49) (r := 2) h1232
  have h1234 := split_prime (n := 2316103713) (s := 4506307840) (p := 47) (r := 2) (by decide) h1233 (fun _ => h1221)
  have h1235 := advance_search (n := 2316103713) (s := 4506307840) (p := 45) (r := 2) h1234
  have h1236 := split_prime (n := 2316103713) (s := 4506307840) (p := 43) (r := 2) (by decide) h1235 (fun _ => h1220)
  have h1237 := split_prime (n := 2316103713) (s := 4506307840) (p := 41) (r := 2) (by decide) h1236 (fun _ => h1219)
  have h1238 := advance_search (n := 2316103713) (s := 4506307840) (p := 39) (r := 2) h1237
  have h1239 := split_prime (n := 2316103713) (s := 4506307840) (p := 37) (r := 2) (by decide) h1238 (fun _ => h1218)
  have h1240 := split_jump (n := 2316103713) (s := 4506307840) (p := 33) (B := 35) (r := 2) (by decide) (by decide) h1239
  have h1241 := power 74713023 140822120 31 2 3 (by decide +kernel)
  have h1242 := split_power (n := 74713023) (s := 140822120) (p := 31) (e := 1) (r := 3) h1240 h1241
  have h1243 := power 2764381851 5351240560 41 1 2 (by decide +kernel)
  have h1244 := power 2764381851 5351240560 43 1 2 (by decide +kernel)
  have h1245 := power 2764381851 5351240560 47 1 2 (by decide +kernel)
  have h1246 := scan 2764381851 5351240560 49 3 (by decide +kernel)
  have h1247 := split_prime (n := 2764381851) (s := 5351240560) (p := 47) (r := 2) (by decide) h1246 (fun _ => h1245)
  have h1248 := advance_search (n := 2764381851) (s := 5351240560) (p := 45) (r := 2) h1247
  have h1249 := split_prime (n := 2764381851) (s := 5351240560) (p := 43) (r := 2) (by decide) h1248 (fun _ => h1244)
  have h1250 := split_prime (n := 2764381851) (s := 5351240560) (p := 41) (r := 2) (by decide) h1249 (fun _ => h1243)
  have h1251 := advance_search (n := 2764381851) (s := 5351240560) (p := 39) (r := 2) h1250
  have h1252 := power 74713023 140822120 37 2 3 (by decide +kernel)
  have h1253 := split_power (n := 74713023) (s := 140822120) (p := 37) (e := 1) (r := 3) h1251 h1252
  have h1254 := scan 74713023 140822120 39 4 (by decide +kernel)
  have h1255 := split_prime (n := 74713023) (s := 140822120) (p := 37) (r := 3) (by decide) h1254 (fun _ => h1253)
  have h1256 := advance_search (n := 74713023) (s := 140822120) (p := 33) (r := 3) h1255
  have h1257 := split_prime (n := 74713023) (s := 140822120) (p := 31) (r := 3) (by decide) h1256 (fun _ => h1242)
  have h1258 := split_prime (n := 74713023) (s := 140822120) (p := 29) (r := 3) (by decide) h1257 (fun _ => h1217)
  have h1259 := advance_search (n := 74713023) (s := 140822120) (p := 25) (r := 3) h1258
  have h1260 := split_prime (n := 74713023) (s := 140822120) (p := 23) (r := 3) (by decide) h1259 (fun _ => h1197)
  have h1261 := advance_search (n := 74713023) (s := 140822120) (p := 21) (r := 3) h1260
  have h1262 := split_prime (n := 74713023) (s := 140822120) (p := 19) (r := 3) (by decide) h1261 (fun _ => h1196)
  have h1263 := split_prime (n := 74713023) (s := 140822120) (p := 17) (r := 3) (by decide) h1262 (fun _ => h1195)
  have h1264 := split_jump (n := 74713023) (s := 140822120) (p := 13) (B := 15) (r := 3) (by decide) (by decide) h1263
  have h1265 := power 5103 8744 11 5 4 (by decide +kernel)
  have h1266 := split_power (n := 5103) (s := 8744) (p := 11) (e := 4) (r := 4) h1264 h1265
  have h1267 := split_power (n := 5103) (s := 8744) (p := 11) (e := 3) (r := 4) h1194 h1266
  have h1268 := split_power (n := 5103) (s := 8744) (p := 11) (e := 2) (r := 4) h1153 h1267
  have h1269 := split_power (n := 5103) (s := 8744) (p := 11) (e := 1) (r := 4) h1152 h1268
  have h1270 := scan 66339 122416 15 4 (by decide +kernel)
  have h1271 := scan 14660919 28802736 19 3 (by decide +kernel)
  have h1272 := power 249235623 491246664 71 1 2 (by decide +kernel)
  have h1273 := power 249235623 491246664 73 1 2 (by decide +kernel)
  have h1274 := power 249235623 491246664 79 1 2 (by decide +kernel)
  have h1275 := power 249235623 491246664 83 1 2 (by decide +kernel)
  have h1276 := power 249235623 491246664 89 1 2 (by decide +kernel)
  have h1277 := power 249235623 491246664 97 1 2 (by decide +kernel)
  have h1278 := power 249235623 491246664 101 1 2 (by decide +kernel)
  have h1279 := power 249235623 491246664 103 1 2 (by decide +kernel)
  have h1280 := power 249235623 491246664 107 1 2 (by decide +kernel)
  have h1281 := power 249235623 491246664 109 1 2 (by decide +kernel)
  have h1282 := power 249235623 491246664 113 1 2 (by decide +kernel)
  have h1283 := power 249235623 491246664 127 1 2 (by decide +kernel)
  have h1284 := power 249235623 491246664 131 1 2 (by decide +kernel)
  have h1285 := power 249235623 491246664 137 1 2 (by decide +kernel)
  have h1286 := power 249235623 491246664 139 1 2 (by decide +kernel)
  have h1287 := power 249235623 491246664 149 1 2 (by decide +kernel)
  have h1288 := power 249235623 491246664 151 1 2 (by decide +kernel)
  have h1289 := power 249235623 491246664 157 1 2 (by decide +kernel)
  have h1290 := power 249235623 491246664 163 1 2 (by decide +kernel)
  have h1291 := scan 249235623 491246664 165 3 (by decide +kernel)
  have h1292 := split_prime (n := 249235623) (s := 491246664) (p := 163) (r := 2) (by decide) h1291 (fun _ => h1290)
  have h1293 := advance_search (n := 249235623) (s := 491246664) (p := 159) (r := 2) h1292
  have h1294 := split_prime (n := 249235623) (s := 491246664) (p := 157) (r := 2) (by decide) h1293 (fun _ => h1289)
  have h1295 := advance_search (n := 249235623) (s := 491246664) (p := 153) (r := 2) h1294
  have h1296 := split_prime (n := 249235623) (s := 491246664) (p := 151) (r := 2) (by decide) h1295 (fun _ => h1288)
  have h1297 := split_prime (n := 249235623) (s := 491246664) (p := 149) (r := 2) (by decide) h1296 (fun _ => h1287)
  have h1298 := advance_search (n := 249235623) (s := 491246664) (p := 141) (r := 2) h1297
  have h1299 := split_prime (n := 249235623) (s := 491246664) (p := 139) (r := 2) (by decide) h1298 (fun _ => h1286)
  have h1300 := split_prime (n := 249235623) (s := 491246664) (p := 137) (r := 2) (by decide) h1299 (fun _ => h1285)
  have h1301 := advance_search (n := 249235623) (s := 491246664) (p := 133) (r := 2) h1300
  have h1302 := split_prime (n := 249235623) (s := 491246664) (p := 131) (r := 2) (by decide) h1301 (fun _ => h1284)
  have h1303 := advance_search (n := 249235623) (s := 491246664) (p := 129) (r := 2) h1302
  have h1304 := split_prime (n := 249235623) (s := 491246664) (p := 127) (r := 2) (by decide) h1303 (fun _ => h1283)
  have h1305 := advance_search (n := 249235623) (s := 491246664) (p := 115) (r := 2) h1304
  have h1306 := split_prime (n := 249235623) (s := 491246664) (p := 113) (r := 2) (by decide) h1305 (fun _ => h1282)
  have h1307 := advance_search (n := 249235623) (s := 491246664) (p := 111) (r := 2) h1306
  have h1308 := split_prime (n := 249235623) (s := 491246664) (p := 109) (r := 2) (by decide) h1307 (fun _ => h1281)
  have h1309 := split_prime (n := 249235623) (s := 491246664) (p := 107) (r := 2) (by decide) h1308 (fun _ => h1280)
  have h1310 := advance_search (n := 249235623) (s := 491246664) (p := 105) (r := 2) h1309
  have h1311 := split_prime (n := 249235623) (s := 491246664) (p := 103) (r := 2) (by decide) h1310 (fun _ => h1279)
  have h1312 := split_prime (n := 249235623) (s := 491246664) (p := 101) (r := 2) (by decide) h1311 (fun _ => h1278)
  have h1313 := advance_search (n := 249235623) (s := 491246664) (p := 99) (r := 2) h1312
  have h1314 := split_prime (n := 249235623) (s := 491246664) (p := 97) (r := 2) (by decide) h1313 (fun _ => h1277)
  have h1315 := advance_search (n := 249235623) (s := 491246664) (p := 91) (r := 2) h1314
  have h1316 := split_prime (n := 249235623) (s := 491246664) (p := 89) (r := 2) (by decide) h1315 (fun _ => h1276)
  have h1317 := advance_search (n := 249235623) (s := 491246664) (p := 85) (r := 2) h1316
  have h1318 := split_prime (n := 249235623) (s := 491246664) (p := 83) (r := 2) (by decide) h1317 (fun _ => h1275)
  have h1319 := advance_search (n := 249235623) (s := 491246664) (p := 81) (r := 2) h1318
  have h1320 := split_prime (n := 249235623) (s := 491246664) (p := 79) (r := 2) (by decide) h1319 (fun _ => h1274)
  have h1321 := advance_search (n := 249235623) (s := 491246664) (p := 75) (r := 2) h1320
  have h1322 := split_prime (n := 249235623) (s := 491246664) (p := 73) (r := 2) (by decide) h1321 (fun _ => h1273)
  have h1323 := split_prime (n := 249235623) (s := 491246664) (p := 71) (r := 2) (by decide) h1322 (fun _ => h1272)
  have h1324 := advance_search (n := 249235623) (s := 491246664) (p := 69) (r := 2) h1323
  have h1325 := split_jump (n := 249235623) (s := 491246664) (p := 19) (B := 67) (r := 2) (by decide) (by decide) h1324
  have h1326 := power 862407 1600152 17 3 3 (by decide +kernel)
  have h1327 := split_power (n := 862407) (s := 1600152) (p := 17) (e := 2) (r := 3) h1325 h1326
  have h1328 := split_power (n := 862407) (s := 1600152) (p := 17) (e := 1) (r := 3) h1271 h1327
  have h1329 := power 16385733 32003040 43 1 2 (by decide +kernel)
  have h1330 := power 770129451 1536145920 379 1 1 (by decide +kernel)
  have h1331 := power 770129451 1536145920 383 1 1 (by decide +kernel)
  have h1332 := power 770129451 1536145920 389 1 1 (by decide +kernel)
  have h1333 := power 770129451 1536145920 397 1 1 (by decide +kernel)
  have h1334 := power 770129451 1536145920 401 1 1 (by decide +kernel)
  have h1335 := power 770129451 1536145920 409 1 1 (by decide +kernel)
  have h1336 := power 770129451 1536145920 419 1 1 (by decide +kernel)
  have h1337 := power 770129451 1536145920 421 1 1 (by decide +kernel)
  have h1338 := power 770129451 1536145920 431 1 1 (by decide +kernel)
  have h1339 := power 770129451 1536145920 433 1 1 (by decide +kernel)
  have h1340 := power 770129451 1536145920 439 1 1 (by decide +kernel)
  have h1341 := power 770129451 1536145920 443 1 1 (by decide +kernel)
  have h1342 := power 770129451 1536145920 449 1 1 (by decide +kernel)
  have h1343 := power 770129451 1536145920 457 1 1 (by decide +kernel)
  have h1344 := power 770129451 1536145920 461 1 1 (by decide +kernel)
  have h1345 := power 770129451 1536145920 463 1 1 (by decide +kernel)
  have h1346 := power 770129451 1536145920 467 1 1 (by decide +kernel)
  have h1347 := power 770129451 1536145920 479 1 1 (by decide +kernel)
  have h1348 := power 770129451 1536145920 487 1 1 (by decide +kernel)
  have h1349 := power 770129451 1536145920 491 1 1 (by decide +kernel)
  have h1350 := power 770129451 1536145920 499 1 1 (by decide +kernel)
  have h1351 := power 770129451 1536145920 503 1 1 (by decide +kernel)
  have h1352 := power 770129451 1536145920 509 1 1 (by decide +kernel)
  have h1353 := power 770129451 1536145920 521 1 1 (by decide +kernel)
  have h1354 := power 770129451 1536145920 523 1 1 (by decide +kernel)
  have h1355 := power 770129451 1536145920 541 1 1 (by decide +kernel)
  have h1356 := power 770129451 1536145920 547 1 1 (by decide +kernel)
  have h1357 := power 770129451 1536145920 557 1 1 (by decide +kernel)
  have h1358 := power 770129451 1536145920 563 1 1 (by decide +kernel)
  have h1359 := power 770129451 1536145920 569 1 1 (by decide +kernel)
  have h1360 := power 770129451 1536145920 571 1 1 (by decide +kernel)
  have h1361 := power 770129451 1536145920 577 1 1 (by decide +kernel)
  have h1362 := power 770129451 1536145920 587 1 1 (by decide +kernel)
  have h1363 := power 770129451 1536145920 593 1 1 (by decide +kernel)
  have h1364 := power 770129451 1536145920 599 1 1 (by decide +kernel)
  have h1365 := power 770129451 1536145920 601 1 1 (by decide +kernel)
  have h1366 := power 770129451 1536145920 607 1 1 (by decide +kernel)
  have h1367 := power 770129451 1536145920 613 1 1 (by decide +kernel)
  have h1368 := power 770129451 1536145920 617 1 1 (by decide +kernel)
  have h1369 := power 770129451 1536145920 619 1 1 (by decide +kernel)
  have h1370 := power 770129451 1536145920 631 1 1 (by decide +kernel)
  have h1371 := power 770129451 1536145920 641 1 1 (by decide +kernel)
  have h1372 := power 770129451 1536145920 643 1 1 (by decide +kernel)
  have h1373 := power 770129451 1536145920 647 1 1 (by decide +kernel)
  have h1374 := power 770129451 1536145920 653 1 1 (by decide +kernel)
  have h1375 := power 770129451 1536145920 659 1 1 (by decide +kernel)
  have h1376 := power 770129451 1536145920 661 1 1 (by decide +kernel)
  have h1377 := power 770129451 1536145920 673 1 1 (by decide +kernel)
  have h1378 := power 770129451 1536145920 677 1 1 (by decide +kernel)
  have h1379 := power 770129451 1536145920 683 1 1 (by decide +kernel)
  have h1380 := power 770129451 1536145920 691 1 1 (by decide +kernel)
  have h1381 := power 770129451 1536145920 701 1 1 (by decide +kernel)
  have h1382 := power 770129451 1536145920 709 1 1 (by decide +kernel)
  have h1383 := power 770129451 1536145920 719 1 1 (by decide +kernel)
  have h1384 := power 770129451 1536145920 727 1 1 (by decide +kernel)
  have h1385 := power 770129451 1536145920 733 1 1 (by decide +kernel)
  have h1386 := scan 770129451 1536145920 735 2 (by decide +kernel)
  have h1387 := split_prime (n := 770129451) (s := 1536145920) (p := 733) (r := 1) (by decide) h1386 (fun _ => h1385)
  have h1388 := advance_search (n := 770129451) (s := 1536145920) (p := 729) (r := 1) h1387
  have h1389 := split_prime (n := 770129451) (s := 1536145920) (p := 727) (r := 1) (by decide) h1388 (fun _ => h1384)
  have h1390 := advance_search (n := 770129451) (s := 1536145920) (p := 721) (r := 1) h1389
  have h1391 := split_prime (n := 770129451) (s := 1536145920) (p := 719) (r := 1) (by decide) h1390 (fun _ => h1383)
  have h1392 := advance_search (n := 770129451) (s := 1536145920) (p := 711) (r := 1) h1391
  have h1393 := split_prime (n := 770129451) (s := 1536145920) (p := 709) (r := 1) (by decide) h1392 (fun _ => h1382)
  have h1394 := advance_search (n := 770129451) (s := 1536145920) (p := 703) (r := 1) h1393
  have h1395 := split_prime (n := 770129451) (s := 1536145920) (p := 701) (r := 1) (by decide) h1394 (fun _ => h1381)
  have h1396 := advance_search (n := 770129451) (s := 1536145920) (p := 693) (r := 1) h1395
  have h1397 := split_prime (n := 770129451) (s := 1536145920) (p := 691) (r := 1) (by decide) h1396 (fun _ => h1380)
  have h1398 := advance_search (n := 770129451) (s := 1536145920) (p := 685) (r := 1) h1397
  have h1399 := split_prime (n := 770129451) (s := 1536145920) (p := 683) (r := 1) (by decide) h1398 (fun _ => h1379)
  have h1400 := advance_search (n := 770129451) (s := 1536145920) (p := 679) (r := 1) h1399
  have h1401 := split_prime (n := 770129451) (s := 1536145920) (p := 677) (r := 1) (by decide) h1400 (fun _ => h1378)
  have h1402 := advance_search (n := 770129451) (s := 1536145920) (p := 675) (r := 1) h1401
  have h1403 := split_prime (n := 770129451) (s := 1536145920) (p := 673) (r := 1) (by decide) h1402 (fun _ => h1377)
  have h1404 := advance_search (n := 770129451) (s := 1536145920) (p := 663) (r := 1) h1403
  have h1405 := split_prime (n := 770129451) (s := 1536145920) (p := 661) (r := 1) (by decide) h1404 (fun _ => h1376)
  have h1406 := split_prime (n := 770129451) (s := 1536145920) (p := 659) (r := 1) (by decide) h1405 (fun _ => h1375)
  have h1407 := advance_search (n := 770129451) (s := 1536145920) (p := 655) (r := 1) h1406
  have h1408 := split_prime (n := 770129451) (s := 1536145920) (p := 653) (r := 1) (by decide) h1407 (fun _ => h1374)
  have h1409 := advance_search (n := 770129451) (s := 1536145920) (p := 649) (r := 1) h1408
  have h1410 := split_prime (n := 770129451) (s := 1536145920) (p := 647) (r := 1) (by decide) h1409 (fun _ => h1373)
  have h1411 := advance_search (n := 770129451) (s := 1536145920) (p := 645) (r := 1) h1410
  have h1412 := split_prime (n := 770129451) (s := 1536145920) (p := 643) (r := 1) (by decide) h1411 (fun _ => h1372)
  have h1413 := split_prime (n := 770129451) (s := 1536145920) (p := 641) (r := 1) (by decide) h1412 (fun _ => h1371)
  have h1414 := advance_search (n := 770129451) (s := 1536145920) (p := 633) (r := 1) h1413
  have h1415 := split_prime (n := 770129451) (s := 1536145920) (p := 631) (r := 1) (by decide) h1414 (fun _ => h1370)
  have h1416 := advance_search (n := 770129451) (s := 1536145920) (p := 621) (r := 1) h1415
  have h1417 := split_prime (n := 770129451) (s := 1536145920) (p := 619) (r := 1) (by decide) h1416 (fun _ => h1369)
  have h1418 := split_prime (n := 770129451) (s := 1536145920) (p := 617) (r := 1) (by decide) h1417 (fun _ => h1368)
  have h1419 := advance_search (n := 770129451) (s := 1536145920) (p := 615) (r := 1) h1418
  have h1420 := split_prime (n := 770129451) (s := 1536145920) (p := 613) (r := 1) (by decide) h1419 (fun _ => h1367)
  have h1421 := advance_search (n := 770129451) (s := 1536145920) (p := 609) (r := 1) h1420
  have h1422 := split_prime (n := 770129451) (s := 1536145920) (p := 607) (r := 1) (by decide) h1421 (fun _ => h1366)
  have h1423 := advance_search (n := 770129451) (s := 1536145920) (p := 603) (r := 1) h1422
  have h1424 := split_prime (n := 770129451) (s := 1536145920) (p := 601) (r := 1) (by decide) h1423 (fun _ => h1365)
  have h1425 := split_prime (n := 770129451) (s := 1536145920) (p := 599) (r := 1) (by decide) h1424 (fun _ => h1364)
  have h1426 := advance_search (n := 770129451) (s := 1536145920) (p := 595) (r := 1) h1425
  have h1427 := split_prime (n := 770129451) (s := 1536145920) (p := 593) (r := 1) (by decide) h1426 (fun _ => h1363)
  have h1428 := advance_search (n := 770129451) (s := 1536145920) (p := 589) (r := 1) h1427
  have h1429 := split_prime (n := 770129451) (s := 1536145920) (p := 587) (r := 1) (by decide) h1428 (fun _ => h1362)
  have h1430 := advance_search (n := 770129451) (s := 1536145920) (p := 579) (r := 1) h1429
  have h1431 := split_prime (n := 770129451) (s := 1536145920) (p := 577) (r := 1) (by decide) h1430 (fun _ => h1361)
  have h1432 := advance_search (n := 770129451) (s := 1536145920) (p := 573) (r := 1) h1431
  have h1433 := split_prime (n := 770129451) (s := 1536145920) (p := 571) (r := 1) (by decide) h1432 (fun _ => h1360)
  have h1434 := split_prime (n := 770129451) (s := 1536145920) (p := 569) (r := 1) (by decide) h1433 (fun _ => h1359)
  have h1435 := advance_search (n := 770129451) (s := 1536145920) (p := 565) (r := 1) h1434
  have h1436 := split_prime (n := 770129451) (s := 1536145920) (p := 563) (r := 1) (by decide) h1435 (fun _ => h1358)
  have h1437 := advance_search (n := 770129451) (s := 1536145920) (p := 559) (r := 1) h1436
  have h1438 := split_prime (n := 770129451) (s := 1536145920) (p := 557) (r := 1) (by decide) h1437 (fun _ => h1357)
  have h1439 := advance_search (n := 770129451) (s := 1536145920) (p := 549) (r := 1) h1438
  have h1440 := split_prime (n := 770129451) (s := 1536145920) (p := 547) (r := 1) (by decide) h1439 (fun _ => h1356)
  have h1441 := advance_search (n := 770129451) (s := 1536145920) (p := 543) (r := 1) h1440
  have h1442 := split_prime (n := 770129451) (s := 1536145920) (p := 541) (r := 1) (by decide) h1441 (fun _ => h1355)
  have h1443 := advance_search (n := 770129451) (s := 1536145920) (p := 525) (r := 1) h1442
  have h1444 := split_prime (n := 770129451) (s := 1536145920) (p := 523) (r := 1) (by decide) h1443 (fun _ => h1354)
  have h1445 := split_prime (n := 770129451) (s := 1536145920) (p := 521) (r := 1) (by decide) h1444 (fun _ => h1353)
  have h1446 := advance_search (n := 770129451) (s := 1536145920) (p := 511) (r := 1) h1445
  have h1447 := split_prime (n := 770129451) (s := 1536145920) (p := 509) (r := 1) (by decide) h1446 (fun _ => h1352)
  have h1448 := advance_search (n := 770129451) (s := 1536145920) (p := 505) (r := 1) h1447
  have h1449 := split_prime (n := 770129451) (s := 1536145920) (p := 503) (r := 1) (by decide) h1448 (fun _ => h1351)
  have h1450 := advance_search (n := 770129451) (s := 1536145920) (p := 501) (r := 1) h1449
  have h1451 := split_prime (n := 770129451) (s := 1536145920) (p := 499) (r := 1) (by decide) h1450 (fun _ => h1350)
  have h1452 := advance_search (n := 770129451) (s := 1536145920) (p := 493) (r := 1) h1451
  have h1453 := split_prime (n := 770129451) (s := 1536145920) (p := 491) (r := 1) (by decide) h1452 (fun _ => h1349)
  have h1454 := advance_search (n := 770129451) (s := 1536145920) (p := 489) (r := 1) h1453
  have h1455 := split_prime (n := 770129451) (s := 1536145920) (p := 487) (r := 1) (by decide) h1454 (fun _ => h1348)
  have h1456 := advance_search (n := 770129451) (s := 1536145920) (p := 481) (r := 1) h1455
  have h1457 := split_prime (n := 770129451) (s := 1536145920) (p := 479) (r := 1) (by decide) h1456 (fun _ => h1347)
  have h1458 := advance_search (n := 770129451) (s := 1536145920) (p := 469) (r := 1) h1457
  have h1459 := split_prime (n := 770129451) (s := 1536145920) (p := 467) (r := 1) (by decide) h1458 (fun _ => h1346)
  have h1460 := advance_search (n := 770129451) (s := 1536145920) (p := 465) (r := 1) h1459
  have h1461 := split_prime (n := 770129451) (s := 1536145920) (p := 463) (r := 1) (by decide) h1460 (fun _ => h1345)
  have h1462 := split_prime (n := 770129451) (s := 1536145920) (p := 461) (r := 1) (by decide) h1461 (fun _ => h1344)
  have h1463 := advance_search (n := 770129451) (s := 1536145920) (p := 459) (r := 1) h1462
  have h1464 := split_prime (n := 770129451) (s := 1536145920) (p := 457) (r := 1) (by decide) h1463 (fun _ => h1343)
  have h1465 := advance_search (n := 770129451) (s := 1536145920) (p := 451) (r := 1) h1464
  have h1466 := split_prime (n := 770129451) (s := 1536145920) (p := 449) (r := 1) (by decide) h1465 (fun _ => h1342)
  have h1467 := advance_search (n := 770129451) (s := 1536145920) (p := 445) (r := 1) h1466
  have h1468 := split_prime (n := 770129451) (s := 1536145920) (p := 443) (r := 1) (by decide) h1467 (fun _ => h1341)
  have h1469 := advance_search (n := 770129451) (s := 1536145920) (p := 441) (r := 1) h1468
  have h1470 := split_prime (n := 770129451) (s := 1536145920) (p := 439) (r := 1) (by decide) h1469 (fun _ => h1340)
  have h1471 := advance_search (n := 770129451) (s := 1536145920) (p := 435) (r := 1) h1470
  have h1472 := split_prime (n := 770129451) (s := 1536145920) (p := 433) (r := 1) (by decide) h1471 (fun _ => h1339)
  have h1473 := split_prime (n := 770129451) (s := 1536145920) (p := 431) (r := 1) (by decide) h1472 (fun _ => h1338)
  have h1474 := advance_search (n := 770129451) (s := 1536145920) (p := 423) (r := 1) h1473
  have h1475 := split_prime (n := 770129451) (s := 1536145920) (p := 421) (r := 1) (by decide) h1474 (fun _ => h1337)
  have h1476 := split_prime (n := 770129451) (s := 1536145920) (p := 419) (r := 1) (by decide) h1475 (fun _ => h1336)
  have h1477 := advance_search (n := 770129451) (s := 1536145920) (p := 411) (r := 1) h1476
  have h1478 := split_prime (n := 770129451) (s := 1536145920) (p := 409) (r := 1) (by decide) h1477 (fun _ => h1335)
  have h1479 := advance_search (n := 770129451) (s := 1536145920) (p := 403) (r := 1) h1478
  have h1480 := split_prime (n := 770129451) (s := 1536145920) (p := 401) (r := 1) (by decide) h1479 (fun _ => h1334)
  have h1481 := advance_search (n := 770129451) (s := 1536145920) (p := 399) (r := 1) h1480
  have h1482 := split_prime (n := 770129451) (s := 1536145920) (p := 397) (r := 1) (by decide) h1481 (fun _ => h1333)
  have h1483 := advance_search (n := 770129451) (s := 1536145920) (p := 391) (r := 1) h1482
  have h1484 := split_prime (n := 770129451) (s := 1536145920) (p := 389) (r := 1) (by decide) h1483 (fun _ => h1332)
  have h1485 := advance_search (n := 770129451) (s := 1536145920) (p := 385) (r := 1) h1484
  have h1486 := split_prime (n := 770129451) (s := 1536145920) (p := 383) (r := 1) (by decide) h1485 (fun _ => h1331)
  have h1487 := advance_search (n := 770129451) (s := 1536145920) (p := 381) (r := 1) h1486
  have h1488 := split_prime (n := 770129451) (s := 1536145920) (p := 379) (r := 1) (by decide) h1487 (fun _ => h1330)
  have h1489 := advance_search (n := 770129451) (s := 1536145920) (p := 375) (r := 1) h1488
  have h1490 := split_jump (n := 770129451) (s := 1536145920) (p := 49) (B := 373) (r := 1) (by decide) (by decide) h1489
  have h1491 := power 16385733 32003040 47 2 2 (by decide +kernel)
  have h1492 := split_power (n := 16385733) (s := 32003040) (p := 47) (e := 1) (r := 2) h1490 h1491
  have h1493 := power 16385733 32003040 53 1 2 (by decide +kernel)
  have h1494 := power 966758247 1920182400 149 1 1 (by decide +kernel)
  have h1495 := power 966758247 1920182400 151 1 1 (by decide +kernel)
  have h1496 := power 966758247 1920182400 157 1 1 (by decide +kernel)
  have h1497 := power 966758247 1920182400 163 1 1 (by decide +kernel)
  have h1498 := power 966758247 1920182400 167 1 1 (by decide +kernel)
  have h1499 := power 966758247 1920182400 173 1 1 (by decide +kernel)
  have h1500 := power 966758247 1920182400 179 1 1 (by decide +kernel)
  have h1501 := power 966758247 1920182400 181 1 1 (by decide +kernel)
  have h1502 := power 966758247 1920182400 191 1 1 (by decide +kernel)
  have h1503 := power 966758247 1920182400 193 1 1 (by decide +kernel)
  have h1504 := scan 966758247 1920182400 195 2 (by decide +kernel)
  have h1505 := split_prime (n := 966758247) (s := 1920182400) (p := 193) (r := 1) (by decide) h1504 (fun _ => h1503)
  have h1506 := split_prime (n := 966758247) (s := 1920182400) (p := 191) (r := 1) (by decide) h1505 (fun _ => h1502)
  have h1507 := advance_search (n := 966758247) (s := 1920182400) (p := 183) (r := 1) h1506
  have h1508 := split_prime (n := 966758247) (s := 1920182400) (p := 181) (r := 1) (by decide) h1507 (fun _ => h1501)
  have h1509 := split_prime (n := 966758247) (s := 1920182400) (p := 179) (r := 1) (by decide) h1508 (fun _ => h1500)
  have h1510 := advance_search (n := 966758247) (s := 1920182400) (p := 175) (r := 1) h1509
  have h1511 := split_prime (n := 966758247) (s := 1920182400) (p := 173) (r := 1) (by decide) h1510 (fun _ => h1499)
  have h1512 := advance_search (n := 966758247) (s := 1920182400) (p := 169) (r := 1) h1511
  have h1513 := split_prime (n := 966758247) (s := 1920182400) (p := 167) (r := 1) (by decide) h1512 (fun _ => h1498)
  have h1514 := advance_search (n := 966758247) (s := 1920182400) (p := 165) (r := 1) h1513
  have h1515 := split_prime (n := 966758247) (s := 1920182400) (p := 163) (r := 1) (by decide) h1514 (fun _ => h1497)
  have h1516 := advance_search (n := 966758247) (s := 1920182400) (p := 159) (r := 1) h1515
  have h1517 := split_prime (n := 966758247) (s := 1920182400) (p := 157) (r := 1) (by decide) h1516 (fun _ => h1496)
  have h1518 := advance_search (n := 966758247) (s := 1920182400) (p := 153) (r := 1) h1517
  have h1519 := split_prime (n := 966758247) (s := 1920182400) (p := 151) (r := 1) (by decide) h1518 (fun _ => h1495)
  have h1520 := split_prime (n := 966758247) (s := 1920182400) (p := 149) (r := 1) (by decide) h1519 (fun _ => h1494)
  have h1521 := advance_search (n := 966758247) (s := 1920182400) (p := 145) (r := 1) h1520
  have h1522 := split_jump (n := 966758247) (s := 1920182400) (p := 61) (B := 143) (r := 1) (by decide) (by decide) h1521
  have h1523 := power 16385733 32003040 59 2 2 (by decide +kernel)
  have h1524 := split_power (n := 16385733) (s := 32003040) (p := 59) (e := 1) (r := 2) h1522 h1523
  have h1525 := power 16385733 32003040 61 1 2 (by decide +kernel)
  have h1526 := power 1097844111 2176206720 113 1 1 (by decide +kernel)
  have h1527 := power 1097844111 2176206720 127 1 1 (by decide +kernel)
  have h1528 := power 1097844111 2176206720 131 1 1 (by decide +kernel)
  have h1529 := power 1097844111 2176206720 137 1 1 (by decide +kernel)
  have h1530 := power 1097844111 2176206720 139 1 1 (by decide +kernel)
  have h1531 := power 1097844111 2176206720 149 1 1 (by decide +kernel)
  have h1532 := scan 1097844111 2176206720 151 2 (by decide +kernel)
  have h1533 := split_prime (n := 1097844111) (s := 2176206720) (p := 149) (r := 1) (by decide) h1532 (fun _ => h1531)
  have h1534 := advance_search (n := 1097844111) (s := 2176206720) (p := 141) (r := 1) h1533
  have h1535 := split_prime (n := 1097844111) (s := 2176206720) (p := 139) (r := 1) (by decide) h1534 (fun _ => h1530)
  have h1536 := split_prime (n := 1097844111) (s := 2176206720) (p := 137) (r := 1) (by decide) h1535 (fun _ => h1529)
  have h1537 := advance_search (n := 1097844111) (s := 2176206720) (p := 133) (r := 1) h1536
  have h1538 := split_prime (n := 1097844111) (s := 2176206720) (p := 131) (r := 1) (by decide) h1537 (fun _ => h1528)
  have h1539 := advance_search (n := 1097844111) (s := 2176206720) (p := 129) (r := 1) h1538
  have h1540 := split_prime (n := 1097844111) (s := 2176206720) (p := 127) (r := 1) (by decide) h1539 (fun _ => h1527)
  have h1541 := advance_search (n := 1097844111) (s := 2176206720) (p := 115) (r := 1) h1540
  have h1542 := split_prime (n := 1097844111) (s := 2176206720) (p := 113) (r := 1) (by decide) h1541 (fun _ => h1526)
  have h1543 := split_jump (n := 1097844111) (s := 2176206720) (p := 69) (B := 111) (r := 1) (by decide) (by decide) h1542
  have h1544 := power 16385733 32003040 67 2 2 (by decide +kernel)
  have h1545 := split_power (n := 16385733) (s := 32003040) (p := 67) (e := 1) (r := 2) h1543 h1544
  have h1546 := power 16385733 32003040 71 1 2 (by decide +kernel)
  have h1547 := power 1196158509 2368224960 101 1 1 (by decide +kernel)
  have h1548 := power 1196158509 2368224960 103 1 1 (by decide +kernel)
  have h1549 := power 1196158509 2368224960 107 1 1 (by decide +kernel)
  have h1550 := power 1196158509 2368224960 109 1 1 (by decide +kernel)
  have h1551 := power 1196158509 2368224960 113 1 1 (by decide +kernel)
  have h1552 := power 1196158509 2368224960 127 1 1 (by decide +kernel)
  have h1553 := scan 1196158509 2368224960 129 2 (by decide +kernel)
  have h1554 := split_prime (n := 1196158509) (s := 2368224960) (p := 127) (r := 1) (by decide) h1553 (fun _ => h1552)
  have h1555 := advance_search (n := 1196158509) (s := 2368224960) (p := 115) (r := 1) h1554
  have h1556 := split_prime (n := 1196158509) (s := 2368224960) (p := 113) (r := 1) (by decide) h1555 (fun _ => h1551)
  have h1557 := advance_search (n := 1196158509) (s := 2368224960) (p := 111) (r := 1) h1556
  have h1558 := split_prime (n := 1196158509) (s := 2368224960) (p := 109) (r := 1) (by decide) h1557 (fun _ => h1550)
  have h1559 := split_prime (n := 1196158509) (s := 2368224960) (p := 107) (r := 1) (by decide) h1558 (fun _ => h1549)
  have h1560 := advance_search (n := 1196158509) (s := 2368224960) (p := 105) (r := 1) h1559
  have h1561 := split_prime (n := 1196158509) (s := 2368224960) (p := 103) (r := 1) (by decide) h1560 (fun _ => h1548)
  have h1562 := split_prime (n := 1196158509) (s := 2368224960) (p := 101) (r := 1) (by decide) h1561 (fun _ => h1547)
  have h1563 := advance_search (n := 1196158509) (s := 2368224960) (p := 99) (r := 1) h1562
  have h1564 := split_jump (n := 1196158509) (s := 2368224960) (p := 75) (B := 97) (r := 1) (by decide) (by decide) h1563
  have h1565 := power 16385733 32003040 73 2 2 (by decide +kernel)
  have h1566 := split_power (n := 16385733) (s := 32003040) (p := 73) (e := 1) (r := 2) h1564 h1565
  have h1567 := power 1294472907 2560243200 97 1 1 (by decide +kernel)
  have h1568 := power 1294472907 2560243200 101 1 1 (by decide +kernel)
  have h1569 := scan 1294472907 2560243200 103 2 (by decide +kernel)
  have h1570 := split_prime (n := 1294472907) (s := 2560243200) (p := 101) (r := 1) (by decide) h1569 (fun _ => h1568)
  have h1571 := advance_search (n := 1294472907) (s := 2560243200) (p := 99) (r := 1) h1570
  have h1572 := split_prime (n := 1294472907) (s := 2560243200) (p := 97) (r := 1) (by decide) h1571 (fun _ => h1567)
  have h1573 := advance_search (n := 1294472907) (s := 2560243200) (p := 91) (r := 1) h1572
  have h1574 := split_jump (n := 1294472907) (s := 2560243200) (p := 81) (B := 89) (r := 1) (by decide) (by decide) h1573
  have h1575 := power 16385733 32003040 79 2 2 (by decide +kernel)
  have h1576 := split_power (n := 16385733) (s := 32003040) (p := 79) (e := 1) (r := 2) h1574 h1575
  have h1577 := power 16385733 32003040 83 1 2 (by decide +kernel)
  have h1578 := power 16385733 32003040 89 1 2 (by decide +kernel)
  have h1579 := power 16385733 32003040 97 1 2 (by decide +kernel)
  have h1580 := power 16385733 32003040 101 1 2 (by decide +kernel)
  have h1581 := scan 16385733 32003040 103 3 (by decide +kernel)
  have h1582 := split_prime (n := 16385733) (s := 32003040) (p := 101) (r := 2) (by decide) h1581 (fun _ => h1580)
  have h1583 := advance_search (n := 16385733) (s := 32003040) (p := 99) (r := 2) h1582
  have h1584 := split_prime (n := 16385733) (s := 32003040) (p := 97) (r := 2) (by decide) h1583 (fun _ => h1579)
  have h1585 := advance_search (n := 16385733) (s := 32003040) (p := 91) (r := 2) h1584
  have h1586 := split_prime (n := 16385733) (s := 32003040) (p := 89) (r := 2) (by decide) h1585 (fun _ => h1578)
  have h1587 := advance_search (n := 16385733) (s := 32003040) (p := 85) (r := 2) h1586
  have h1588 := split_prime (n := 16385733) (s := 32003040) (p := 83) (r := 2) (by decide) h1587 (fun _ => h1577)
  have h1589 := advance_search (n := 16385733) (s := 32003040) (p := 81) (r := 2) h1588
  have h1590 := split_prime (n := 16385733) (s := 32003040) (p := 79) (r := 2) (by decide) h1589 (fun _ => h1576)
  have h1591 := advance_search (n := 16385733) (s := 32003040) (p := 75) (r := 2) h1590
  have h1592 := split_prime (n := 16385733) (s := 32003040) (p := 73) (r := 2) (by decide) h1591 (fun _ => h1566)
  have h1593 := split_prime (n := 16385733) (s := 32003040) (p := 71) (r := 2) (by decide) h1592 (fun _ => h1546)
  have h1594 := advance_search (n := 16385733) (s := 32003040) (p := 69) (r := 2) h1593
  have h1595 := split_prime (n := 16385733) (s := 32003040) (p := 67) (r := 2) (by decide) h1594 (fun _ => h1545)
  have h1596 := advance_search (n := 16385733) (s := 32003040) (p := 63) (r := 2) h1595
  have h1597 := split_prime (n := 16385733) (s := 32003040) (p := 61) (r := 2) (by decide) h1596 (fun _ => h1525)
  have h1598 := split_prime (n := 16385733) (s := 32003040) (p := 59) (r := 2) (by decide) h1597 (fun _ => h1524)
  have h1599 := advance_search (n := 16385733) (s := 32003040) (p := 55) (r := 2) h1598
  have h1600 := split_prime (n := 16385733) (s := 32003040) (p := 53) (r := 2) (by decide) h1599 (fun _ => h1493)
  have h1601 := advance_search (n := 16385733) (s := 32003040) (p := 49) (r := 2) h1600
  have h1602 := split_prime (n := 16385733) (s := 32003040) (p := 47) (r := 2) (by decide) h1601 (fun _ => h1492)
  have h1603 := advance_search (n := 16385733) (s := 32003040) (p := 45) (r := 2) h1602
  have h1604 := split_prime (n := 16385733) (s := 32003040) (p := 43) (r := 2) (by decide) h1603 (fun _ => h1329)
  have h1605 := split_jump (n := 16385733) (s := 32003040) (p := 21) (B := 41) (r := 2) (by decide) (by decide) h1604
  have h1606 := power 311328927 609657912 47 1 2 (by decide +kernel)
  have h1607 := power 311328927 609657912 53 1 2 (by decide +kernel)
  have h1608 := power 311328927 609657912 59 1 2 (by decide +kernel)
  have h1609 := power 311328927 609657912 61 1 2 (by decide +kernel)
  have h1610 := power 311328927 609657912 67 1 2 (by decide +kernel)
  have h1611 := power 311328927 609657912 71 1 2 (by decide +kernel)
  have h1612 := power 311328927 609657912 73 1 2 (by decide +kernel)
  have h1613 := scan 311328927 609657912 75 3 (by decide +kernel)
  have h1614 := split_prime (n := 311328927) (s := 609657912) (p := 73) (r := 2) (by decide) h1613 (fun _ => h1612)
  have h1615 := split_prime (n := 311328927) (s := 609657912) (p := 71) (r := 2) (by decide) h1614 (fun _ => h1611)
  have h1616 := advance_search (n := 311328927) (s := 609657912) (p := 69) (r := 2) h1615
  have h1617 := split_prime (n := 311328927) (s := 609657912) (p := 67) (r := 2) (by decide) h1616 (fun _ => h1610)
  have h1618 := advance_search (n := 311328927) (s := 609657912) (p := 63) (r := 2) h1617
  have h1619 := split_prime (n := 311328927) (s := 609657912) (p := 61) (r := 2) (by decide) h1618 (fun _ => h1609)
  have h1620 := split_prime (n := 311328927) (s := 609657912) (p := 59) (r := 2) (by decide) h1619 (fun _ => h1608)
  have h1621 := advance_search (n := 311328927) (s := 609657912) (p := 55) (r := 2) h1620
  have h1622 := split_prime (n := 311328927) (s := 609657912) (p := 53) (r := 2) (by decide) h1621 (fun _ => h1607)
  have h1623 := advance_search (n := 311328927) (s := 609657912) (p := 49) (r := 2) h1622
  have h1624 := split_prime (n := 311328927) (s := 609657912) (p := 47) (r := 2) (by decide) h1623 (fun _ => h1606)
  have h1625 := split_jump (n := 311328927) (s := 609657912) (p := 21) (B := 45) (r := 2) (by decide) (by decide) h1624
  have h1626 := power 862407 1600152 19 3 3 (by decide +kernel)
  have h1627 := split_power (n := 862407) (s := 1600152) (p := 19) (e := 2) (r := 3) h1625 h1626
  have h1628 := split_power (n := 862407) (s := 1600152) (p := 19) (e := 1) (r := 3) h1605 h1627
  have h1629 := power 19835361 38403648 31 1 2 (by decide +kernel)
  have h1630 := power 733908357 1459338624 173 1 1 (by decide +kernel)
  have h1631 := power 733908357 1459338624 179 1 1 (by decide +kernel)
  have h1632 := power 733908357 1459338624 181 1 1 (by decide +kernel)
  have h1633 := power 733908357 1459338624 191 1 1 (by decide +kernel)
  have h1634 := power 733908357 1459338624 193 1 1 (by decide +kernel)
  have h1635 := power 733908357 1459338624 197 1 1 (by decide +kernel)
  have h1636 := power 733908357 1459338624 199 1 1 (by decide +kernel)
  have h1637 := power 733908357 1459338624 211 1 1 (by decide +kernel)
  have h1638 := power 733908357 1459338624 223 1 1 (by decide +kernel)
  have h1639 := power 733908357 1459338624 227 1 1 (by decide +kernel)
  have h1640 := power 733908357 1459338624 229 1 1 (by decide +kernel)
  have h1641 := power 733908357 1459338624 233 1 1 (by decide +kernel)
  have h1642 := power 733908357 1459338624 239 1 1 (by decide +kernel)
  have h1643 := power 733908357 1459338624 241 1 1 (by decide +kernel)
  have h1644 := power 733908357 1459338624 251 1 1 (by decide +kernel)
  have h1645 := power 733908357 1459338624 257 1 1 (by decide +kernel)
  have h1646 := power 733908357 1459338624 263 1 1 (by decide +kernel)
  have h1647 := power 733908357 1459338624 269 1 1 (by decide +kernel)
  have h1648 := power 733908357 1459338624 271 1 1 (by decide +kernel)
  have h1649 := scan 733908357 1459338624 273 2 (by decide +kernel)
  have h1650 := split_prime (n := 733908357) (s := 1459338624) (p := 271) (r := 1) (by decide) h1649 (fun _ => h1648)
  have h1651 := split_prime (n := 733908357) (s := 1459338624) (p := 269) (r := 1) (by decide) h1650 (fun _ => h1647)
  have h1652 := advance_search (n := 733908357) (s := 1459338624) (p := 265) (r := 1) h1651
  have h1653 := split_prime (n := 733908357) (s := 1459338624) (p := 263) (r := 1) (by decide) h1652 (fun _ => h1646)
  have h1654 := advance_search (n := 733908357) (s := 1459338624) (p := 259) (r := 1) h1653
  have h1655 := split_prime (n := 733908357) (s := 1459338624) (p := 257) (r := 1) (by decide) h1654 (fun _ => h1645)
  have h1656 := advance_search (n := 733908357) (s := 1459338624) (p := 253) (r := 1) h1655
  have h1657 := split_prime (n := 733908357) (s := 1459338624) (p := 251) (r := 1) (by decide) h1656 (fun _ => h1644)
  have h1658 := advance_search (n := 733908357) (s := 1459338624) (p := 243) (r := 1) h1657
  have h1659 := split_prime (n := 733908357) (s := 1459338624) (p := 241) (r := 1) (by decide) h1658 (fun _ => h1643)
  have h1660 := split_prime (n := 733908357) (s := 1459338624) (p := 239) (r := 1) (by decide) h1659 (fun _ => h1642)
  have h1661 := advance_search (n := 733908357) (s := 1459338624) (p := 235) (r := 1) h1660
  have h1662 := split_prime (n := 733908357) (s := 1459338624) (p := 233) (r := 1) (by decide) h1661 (fun _ => h1641)
  have h1663 := advance_search (n := 733908357) (s := 1459338624) (p := 231) (r := 1) h1662
  have h1664 := split_prime (n := 733908357) (s := 1459338624) (p := 229) (r := 1) (by decide) h1663 (fun _ => h1640)
  have h1665 := split_prime (n := 733908357) (s := 1459338624) (p := 227) (r := 1) (by decide) h1664 (fun _ => h1639)
  have h1666 := advance_search (n := 733908357) (s := 1459338624) (p := 225) (r := 1) h1665
  have h1667 := split_prime (n := 733908357) (s := 1459338624) (p := 223) (r := 1) (by decide) h1666 (fun _ => h1638)
  have h1668 := advance_search (n := 733908357) (s := 1459338624) (p := 213) (r := 1) h1667
  have h1669 := split_prime (n := 733908357) (s := 1459338624) (p := 211) (r := 1) (by decide) h1668 (fun _ => h1637)
  have h1670 := advance_search (n := 733908357) (s := 1459338624) (p := 201) (r := 1) h1669
  have h1671 := split_prime (n := 733908357) (s := 1459338624) (p := 199) (r := 1) (by decide) h1670 (fun _ => h1636)
  have h1672 := split_prime (n := 733908357) (s := 1459338624) (p := 197) (r := 1) (by decide) h1671 (fun _ => h1635)
  have h1673 := advance_search (n := 733908357) (s := 1459338624) (p := 195) (r := 1) h1672
  have h1674 := split_prime (n := 733908357) (s := 1459338624) (p := 193) (r := 1) (by decide) h1673 (fun _ => h1634)
  have h1675 := split_prime (n := 733908357) (s := 1459338624) (p := 191) (r := 1) (by decide) h1674 (fun _ => h1633)
  have h1676 := advance_search (n := 733908357) (s := 1459338624) (p := 183) (r := 1) h1675
  have h1677 := split_prime (n := 733908357) (s := 1459338624) (p := 181) (r := 1) (by decide) h1676 (fun _ => h1632)
  have h1678 := split_prime (n := 733908357) (s := 1459338624) (p := 179) (r := 1) (by decide) h1677 (fun _ => h1631)
  have h1679 := advance_search (n := 733908357) (s := 1459338624) (p := 175) (r := 1) h1678
  have h1680 := split_prime (n := 733908357) (s := 1459338624) (p := 173) (r := 1) (by decide) h1679 (fun _ => h1630)
  have h1681 := split_jump (n := 733908357) (s := 1459338624) (p := 39) (B := 171) (r := 1) (by decide) (by decide) h1680
  have h1682 := power 19835361 38403648 37 2 2 (by decide +kernel)
  have h1683 := split_power (n := 19835361) (s := 38403648) (p := 37) (e := 1) (r := 2) h1681 h1682
  have h1684 := power 19835361 38403648 41 1 2 (by decide +kernel)
  have h1685 := power 19835361 38403648 43 1 2 (by decide +kernel)
  have h1686 := power 19835361 38403648 47 1 2 (by decide +kernel)
  have h1687 := power 19835361 38403648 53 1 2 (by decide +kernel)
  have h1688 := power 19835361 38403648 59 1 2 (by decide +kernel)
  have h1689 := power 19835361 38403648 61 1 2 (by decide +kernel)
  have h1690 := power 19835361 38403648 67 1 2 (by decide +kernel)
  have h1691 := scan 19835361 38403648 69 3 (by decide +kernel)
  have h1692 := split_prime (n := 19835361) (s := 38403648) (p := 67) (r := 2) (by decide) h1691 (fun _ => h1690)
  have h1693 := advance_search (n := 19835361) (s := 38403648) (p := 63) (r := 2) h1692
  have h1694 := split_prime (n := 19835361) (s := 38403648) (p := 61) (r := 2) (by decide) h1693 (fun _ => h1689)
  have h1695 := split_prime (n := 19835361) (s := 38403648) (p := 59) (r := 2) (by decide) h1694 (fun _ => h1688)
  have h1696 := advance_search (n := 19835361) (s := 38403648) (p := 55) (r := 2) h1695
  have h1697 := split_prime (n := 19835361) (s := 38403648) (p := 53) (r := 2) (by decide) h1696 (fun _ => h1687)
  have h1698 := advance_search (n := 19835361) (s := 38403648) (p := 49) (r := 2) h1697
  have h1699 := split_prime (n := 19835361) (s := 38403648) (p := 47) (r := 2) (by decide) h1698 (fun _ => h1686)
  have h1700 := advance_search (n := 19835361) (s := 38403648) (p := 45) (r := 2) h1699
  have h1701 := split_prime (n := 19835361) (s := 38403648) (p := 43) (r := 2) (by decide) h1700 (fun _ => h1685)
  have h1702 := split_prime (n := 19835361) (s := 38403648) (p := 41) (r := 2) (by decide) h1701 (fun _ => h1684)
  have h1703 := advance_search (n := 19835361) (s := 38403648) (p := 39) (r := 2) h1702
  have h1704 := split_prime (n := 19835361) (s := 38403648) (p := 37) (r := 2) (by decide) h1703 (fun _ => h1683)
  have h1705 := advance_search (n := 19835361) (s := 38403648) (p := 33) (r := 2) h1704
  have h1706 := split_prime (n := 19835361) (s := 38403648) (p := 31) (r := 2) (by decide) h1705 (fun _ => h1629)
  have h1707 := split_jump (n := 19835361) (s := 38403648) (p := 25) (B := 29) (r := 2) (by decide) (by decide) h1706
  have h1708 := power 862407 1600152 23 2 3 (by decide +kernel)
  have h1709 := split_power (n := 862407) (s := 1600152) (p := 23) (e := 1) (r := 3) h1707 h1708
  have h1710 := power 25009803 48004560 31 1 2 (by decide +kernel)
  have h1711 := power 25009803 48004560 37 1 2 (by decide +kernel)
  have h1712 := power 25009803 48004560 41 1 2 (by decide +kernel)
  have h1713 := power 25009803 48004560 43 1 2 (by decide +kernel)
  have h1714 := scan 25009803 48004560 45 3 (by decide +kernel)
  have h1715 := split_prime (n := 25009803) (s := 48004560) (p := 43) (r := 2) (by decide) h1714 (fun _ => h1713)
  have h1716 := split_prime (n := 25009803) (s := 48004560) (p := 41) (r := 2) (by decide) h1715 (fun _ => h1712)
  have h1717 := advance_search (n := 25009803) (s := 48004560) (p := 39) (r := 2) h1716
  have h1718 := split_prime (n := 25009803) (s := 48004560) (p := 37) (r := 2) (by decide) h1717 (fun _ => h1711)
  have h1719 := advance_search (n := 25009803) (s := 48004560) (p := 33) (r := 2) h1718
  have h1720 := split_prime (n := 25009803) (s := 48004560) (p := 31) (r := 2) (by decide) h1719 (fun _ => h1710)
  have h1721 := power 862407 1600152 29 2 3 (by decide +kernel)
  have h1722 := split_power (n := 862407) (s := 1600152) (p := 29) (e := 1) (r := 3) h1720 h1721
  have h1723 := power 26734617 51204864 37 1 2 (by decide +kernel)
  have h1724 := power 26734617 51204864 41 1 2 (by decide +kernel)
  have h1725 := power 26734617 51204864 43 1 2 (by decide +kernel)
  have h1726 := power 26734617 51204864 47 1 2 (by decide +kernel)
  have h1727 := scan 26734617 51204864 49 3 (by decide +kernel)
  have h1728 := split_prime (n := 26734617) (s := 51204864) (p := 47) (r := 2) (by decide) h1727 (fun _ => h1726)
  have h1729 := advance_search (n := 26734617) (s := 51204864) (p := 45) (r := 2) h1728
  have h1730 := split_prime (n := 26734617) (s := 51204864) (p := 43) (r := 2) (by decide) h1729 (fun _ => h1725)
  have h1731 := split_prime (n := 26734617) (s := 51204864) (p := 41) (r := 2) (by decide) h1730 (fun _ => h1724)
  have h1732 := advance_search (n := 26734617) (s := 51204864) (p := 39) (r := 2) h1731
  have h1733 := split_prime (n := 26734617) (s := 51204864) (p := 37) (r := 2) (by decide) h1732 (fun _ => h1723)
  have h1734 := advance_search (n := 26734617) (s := 51204864) (p := 33) (r := 2) h1733
  have h1735 := power 862407 1600152 31 2 3 (by decide +kernel)
  have h1736 := split_power (n := 862407) (s := 1600152) (p := 31) (e := 1) (r := 3) h1734 h1735
  have h1737 := power 31909059 60805776 41 1 2 (by decide +kernel)
  have h1738 := scan 31909059 60805776 43 3 (by decide +kernel)
  have h1739 := split_prime (n := 31909059) (s := 60805776) (p := 41) (r := 2) (by decide) h1738 (fun _ => h1737)
  have h1740 := advance_search (n := 31909059) (s := 60805776) (p := 39) (r := 2) h1739
  have h1741 := power 862407 1600152 37 2 3 (by decide +kernel)
  have h1742 := split_power (n := 862407) (s := 1600152) (p := 37) (e := 1) (r := 3) h1740 h1741
  have h1743 := power 862407 1600152 41 1 3 (by decide +kernel)
  have h1744 := scan 862407 1600152 43 4 (by decide +kernel)
  have h1745 := split_prime (n := 862407) (s := 1600152) (p := 41) (r := 3) (by decide) h1744 (fun _ => h1743)
  have h1746 := advance_search (n := 862407) (s := 1600152) (p := 39) (r := 3) h1745
  have h1747 := split_prime (n := 862407) (s := 1600152) (p := 37) (r := 3) (by decide) h1746 (fun _ => h1742)
  have h1748 := advance_search (n := 862407) (s := 1600152) (p := 33) (r := 3) h1747
  have h1749 := split_prime (n := 862407) (s := 1600152) (p := 31) (r := 3) (by decide) h1748 (fun _ => h1736)
  have h1750 := split_prime (n := 862407) (s := 1600152) (p := 29) (r := 3) (by decide) h1749 (fun _ => h1722)
  have h1751 := advance_search (n := 862407) (s := 1600152) (p := 25) (r := 3) h1750
  have h1752 := split_prime (n := 862407) (s := 1600152) (p := 23) (r := 3) (by decide) h1751 (fun _ => h1709)
  have h1753 := advance_search (n := 862407) (s := 1600152) (p := 21) (r := 3) h1752
  have h1754 := split_prime (n := 862407) (s := 1600152) (p := 19) (r := 3) (by decide) h1753 (fun _ => h1628)
  have h1755 := split_prime (n := 862407) (s := 1600152) (p := 17) (r := 3) (by decide) h1754 (fun _ => h1328)
  have h1756 := advance_search (n := 862407) (s := 1600152) (p := 15) (r := 3) h1755
  have h1757 := scan 11211291 20810720 15 4 (by decide +kernel)
  have h1758 := power 145746783 270548104 17 1 3 (by decide +kernel)
  have h1759 := power 2769188877 5410962080 43 1 2 (by decide +kernel)
  have h1760 := power 2769188877 5410962080 47 1 2 (by decide +kernel)
  have h1761 := power 2769188877 5410962080 53 1 2 (by decide +kernel)
  have h1762 := power 2769188877 5410962080 59 1 2 (by decide +kernel)
  have h1763 := power 2769188877 5410962080 61 1 2 (by decide +kernel)
  have h1764 := power 2769188877 5410962080 67 1 2 (by decide +kernel)
  have h1765 := power 2769188877 5410962080 71 1 2 (by decide +kernel)
  have h1766 := power 2769188877 5410962080 73 1 2 (by decide +kernel)
  have h1767 := power 2769188877 5410962080 79 1 2 (by decide +kernel)
  have h1768 := power 2769188877 5410962080 83 1 2 (by decide +kernel)
  have h1769 := power 2769188877 5410962080 89 1 2 (by decide +kernel)
  have h1770 := scan 2769188877 5410962080 91 3 (by decide +kernel)
  have h1771 := split_prime (n := 2769188877) (s := 5410962080) (p := 89) (r := 2) (by decide) h1770 (fun _ => h1769)
  have h1772 := advance_search (n := 2769188877) (s := 5410962080) (p := 85) (r := 2) h1771
  have h1773 := split_prime (n := 2769188877) (s := 5410962080) (p := 83) (r := 2) (by decide) h1772 (fun _ => h1768)
  have h1774 := advance_search (n := 2769188877) (s := 5410962080) (p := 81) (r := 2) h1773
  have h1775 := split_prime (n := 2769188877) (s := 5410962080) (p := 79) (r := 2) (by decide) h1774 (fun _ => h1767)
  have h1776 := advance_search (n := 2769188877) (s := 5410962080) (p := 75) (r := 2) h1775
  have h1777 := split_prime (n := 2769188877) (s := 5410962080) (p := 73) (r := 2) (by decide) h1776 (fun _ => h1766)
  have h1778 := split_prime (n := 2769188877) (s := 5410962080) (p := 71) (r := 2) (by decide) h1777 (fun _ => h1765)
  have h1779 := advance_search (n := 2769188877) (s := 5410962080) (p := 69) (r := 2) h1778
  have h1780 := split_prime (n := 2769188877) (s := 5410962080) (p := 67) (r := 2) (by decide) h1779 (fun _ => h1764)
  have h1781 := advance_search (n := 2769188877) (s := 5410962080) (p := 63) (r := 2) h1780
  have h1782 := split_prime (n := 2769188877) (s := 5410962080) (p := 61) (r := 2) (by decide) h1781 (fun _ => h1763)
  have h1783 := split_prime (n := 2769188877) (s := 5410962080) (p := 59) (r := 2) (by decide) h1782 (fun _ => h1762)
  have h1784 := advance_search (n := 2769188877) (s := 5410962080) (p := 55) (r := 2) h1783
  have h1785 := split_prime (n := 2769188877) (s := 5410962080) (p := 53) (r := 2) (by decide) h1784 (fun _ => h1761)
  have h1786 := advance_search (n := 2769188877) (s := 5410962080) (p := 49) (r := 2) h1785
  have h1787 := split_prime (n := 2769188877) (s := 5410962080) (p := 47) (r := 2) (by decide) h1786 (fun _ => h1760)
  have h1788 := advance_search (n := 2769188877) (s := 5410962080) (p := 45) (r := 2) h1787
  have h1789 := split_prime (n := 2769188877) (s := 5410962080) (p := 43) (r := 2) (by decide) h1788 (fun _ => h1759)
  have h1790 := split_jump (n := 2769188877) (s := 5410962080) (p := 21) (B := 41) (r := 2) (by decide) (by decide) h1789
  have h1791 := power 145746783 270548104 19 2 3 (by decide +kernel)
  have h1792 := split_power (n := 145746783) (s := 270548104) (p := 19) (e := 1) (r := 3) h1790 h1791
  have h1793 := power 3352176009 6493154496 31 1 2 (by decide +kernel)
  have h1794 := power 3352176009 6493154496 37 1 2 (by decide +kernel)
  have h1795 := power 3352176009 6493154496 41 1 2 (by decide +kernel)
  have h1796 := power 3352176009 6493154496 43 1 2 (by decide +kernel)
  have h1797 := power 3352176009 6493154496 47 1 2 (by decide +kernel)
  have h1798 := power 3352176009 6493154496 53 1 2 (by decide +kernel)
  have h1799 := power 3352176009 6493154496 59 1 2 (by decide +kernel)
  have h1800 := scan 3352176009 6493154496 61 3 (by decide +kernel)
  have h1801 := split_prime (n := 3352176009) (s := 6493154496) (p := 59) (r := 2) (by decide) h1800 (fun _ => h1799)
  have h1802 := advance_search (n := 3352176009) (s := 6493154496) (p := 55) (r := 2) h1801
  have h1803 := split_prime (n := 3352176009) (s := 6493154496) (p := 53) (r := 2) (by decide) h1802 (fun _ => h1798)
  have h1804 := advance_search (n := 3352176009) (s := 6493154496) (p := 49) (r := 2) h1803
  have h1805 := split_prime (n := 3352176009) (s := 6493154496) (p := 47) (r := 2) (by decide) h1804 (fun _ => h1797)
  have h1806 := advance_search (n := 3352176009) (s := 6493154496) (p := 45) (r := 2) h1805
  have h1807 := split_prime (n := 3352176009) (s := 6493154496) (p := 43) (r := 2) (by decide) h1806 (fun _ => h1796)
  have h1808 := split_prime (n := 3352176009) (s := 6493154496) (p := 41) (r := 2) (by decide) h1807 (fun _ => h1795)
  have h1809 := advance_search (n := 3352176009) (s := 6493154496) (p := 39) (r := 2) h1808
  have h1810 := split_prime (n := 3352176009) (s := 6493154496) (p := 37) (r := 2) (by decide) h1809 (fun _ => h1794)
  have h1811 := advance_search (n := 3352176009) (s := 6493154496) (p := 33) (r := 2) h1810
  have h1812 := split_prime (n := 3352176009) (s := 6493154496) (p := 31) (r := 2) (by decide) h1811 (fun _ => h1793)
  have h1813 := split_jump (n := 3352176009) (s := 6493154496) (p := 25) (B := 29) (r := 2) (by decide) (by decide) h1812
  have h1814 := power 145746783 270548104 23 2 3 (by decide +kernel)
  have h1815 := split_power (n := 145746783) (s := 270548104) (p := 23) (e := 1) (r := 3) h1813 h1814
  have h1816 := power 4226656707 8116443120 31 1 2 (by decide +kernel)
  have h1817 := power 4226656707 8116443120 37 1 2 (by decide +kernel)
  have h1818 := scan 4226656707 8116443120 39 3 (by decide +kernel)
  have h1819 := split_prime (n := 4226656707) (s := 8116443120) (p := 37) (r := 2) (by decide) h1818 (fun _ => h1817)
  have h1820 := advance_search (n := 4226656707) (s := 8116443120) (p := 33) (r := 2) h1819
  have h1821 := split_prime (n := 4226656707) (s := 8116443120) (p := 31) (r := 2) (by decide) h1820 (fun _ => h1816)
  have h1822 := power 145746783 270548104 29 2 3 (by decide +kernel)
  have h1823 := split_power (n := 145746783) (s := 270548104) (p := 29) (e := 1) (r := 3) h1821 h1822
  have h1824 := power 4518150273 8657539328 37 1 2 (by decide +kernel)
  have h1825 := scan 4518150273 8657539328 39 3 (by decide +kernel)
  have h1826 := split_prime (n := 4518150273) (s := 8657539328) (p := 37) (r := 2) (by decide) h1825 (fun _ => h1824)
  have h1827 := advance_search (n := 4518150273) (s := 8657539328) (p := 33) (r := 2) h1826
  have h1828 := power 145746783 270548104 31 2 3 (by decide +kernel)
  have h1829 := split_power (n := 145746783) (s := 270548104) (p := 31) (e := 1) (r := 3) h1827 h1828
  have h1830 := power 145746783 270548104 37 1 3 (by decide +kernel)
  have h1831 := scan 145746783 270548104 39 4 (by decide +kernel)
  have h1832 := split_prime (n := 145746783) (s := 270548104) (p := 37) (r := 3) (by decide) h1831 (fun _ => h1830)
  have h1833 := advance_search (n := 145746783) (s := 270548104) (p := 33) (r := 3) h1832
  have h1834 := split_prime (n := 145746783) (s := 270548104) (p := 31) (r := 3) (by decide) h1833 (fun _ => h1829)
  have h1835 := split_prime (n := 145746783) (s := 270548104) (p := 29) (r := 3) (by decide) h1834 (fun _ => h1823)
  have h1836 := advance_search (n := 145746783) (s := 270548104) (p := 25) (r := 3) h1835
  have h1837 := split_prime (n := 145746783) (s := 270548104) (p := 23) (r := 3) (by decide) h1836 (fun _ => h1815)
  have h1838 := advance_search (n := 145746783) (s := 270548104) (p := 21) (r := 3) h1837
  have h1839 := split_prime (n := 145746783) (s := 270548104) (p := 19) (r := 3) (by decide) h1838 (fun _ => h1792)
  have h1840 := split_prime (n := 145746783) (s := 270548104) (p := 17) (r := 3) (by decide) h1839 (fun _ => h1758)
  have h1841 := advance_search (n := 145746783) (s := 270548104) (p := 15) (r := 3) h1840
  have h1842 := power 5103 8744 13 5 4 (by decide +kernel)
  have h1843 := split_power (n := 5103) (s := 8744) (p := 13) (e := 4) (r := 4) h1841 h1842
  have h1844 := split_power (n := 5103) (s := 8744) (p := 13) (e := 3) (r := 4) h1757 h1843
  have h1845 := split_power (n := 5103) (s := 8744) (p := 13) (e := 2) (r := 4) h1756 h1844
  have h1846 := split_power (n := 5103) (s := 8744) (p := 13) (e := 1) (r := 4) h1270 h1845
  have h1847 := scan 86751 157392 19 4 (by decide +kernel)
  have h1848 := power 28020573 53688160 23 1 2 (by decide +kernel)
  have h1849 := scan 812596617 1610644800 31 2 (by decide +kernel)
  have h1850 := power 23565301893 46762387360 127 1 1 (by decide +kernel)
  have h1851 := power 23565301893 46762387360 131 1 1 (by decide +kernel)
  have h1852 := power 23565301893 46762387360 137 1 1 (by decide +kernel)
  have h1853 := power 23565301893 46762387360 139 1 1 (by decide +kernel)
  have h1854 := power 23565301893 46762387360 149 1 1 (by decide +kernel)
  have h1855 := power 23565301893 46762387360 151 1 1 (by decide +kernel)
  have h1856 := power 23565301893 46762387360 157 1 1 (by decide +kernel)
  have h1857 := power 23565301893 46762387360 163 1 1 (by decide +kernel)
  have h1858 := power 23565301893 46762387360 167 1 1 (by decide +kernel)
  have h1859 := power 23565301893 46762387360 173 1 1 (by decide +kernel)
  have h1860 := power 23565301893 46762387360 179 1 1 (by decide +kernel)
  have h1861 := power 23565301893 46762387360 181 1 1 (by decide +kernel)
  have h1862 := power 23565301893 46762387360 191 1 1 (by decide +kernel)
  have h1863 := scan 23565301893 46762387360 193 2 (by decide +kernel)
  have h1864 := split_prime (n := 23565301893) (s := 46762387360) (p := 191) (r := 1) (by decide) h1863 (fun _ => h1862)
  have h1865 := advance_search (n := 23565301893) (s := 46762387360) (p := 183) (r := 1) h1864
  have h1866 := split_prime (n := 23565301893) (s := 46762387360) (p := 181) (r := 1) (by decide) h1865 (fun _ => h1861)
  have h1867 := split_prime (n := 23565301893) (s := 46762387360) (p := 179) (r := 1) (by decide) h1866 (fun _ => h1860)
  have h1868 := advance_search (n := 23565301893) (s := 46762387360) (p := 175) (r := 1) h1867
  have h1869 := split_prime (n := 23565301893) (s := 46762387360) (p := 173) (r := 1) (by decide) h1868 (fun _ => h1859)
  have h1870 := advance_search (n := 23565301893) (s := 46762387360) (p := 169) (r := 1) h1869
  have h1871 := split_prime (n := 23565301893) (s := 46762387360) (p := 167) (r := 1) (by decide) h1870 (fun _ => h1858)
  have h1872 := advance_search (n := 23565301893) (s := 46762387360) (p := 165) (r := 1) h1871
  have h1873 := split_prime (n := 23565301893) (s := 46762387360) (p := 163) (r := 1) (by decide) h1872 (fun _ => h1857)
  have h1874 := advance_search (n := 23565301893) (s := 46762387360) (p := 159) (r := 1) h1873
  have h1875 := split_prime (n := 23565301893) (s := 46762387360) (p := 157) (r := 1) (by decide) h1874 (fun _ => h1856)
  have h1876 := advance_search (n := 23565301893) (s := 46762387360) (p := 153) (r := 1) h1875
  have h1877 := split_prime (n := 23565301893) (s := 46762387360) (p := 151) (r := 1) (by decide) h1876 (fun _ => h1855)
  have h1878 := split_prime (n := 23565301893) (s := 46762387360) (p := 149) (r := 1) (by decide) h1877 (fun _ => h1854)
  have h1879 := advance_search (n := 23565301893) (s := 46762387360) (p := 141) (r := 1) h1878
  have h1880 := split_prime (n := 23565301893) (s := 46762387360) (p := 139) (r := 1) (by decide) h1879 (fun _ => h1853)
  have h1881 := split_prime (n := 23565301893) (s := 46762387360) (p := 137) (r := 1) (by decide) h1880 (fun _ => h1852)
  have h1882 := advance_search (n := 23565301893) (s := 46762387360) (p := 133) (r := 1) h1881
  have h1883 := split_prime (n := 23565301893) (s := 46762387360) (p := 131) (r := 1) (by decide) h1882 (fun _ => h1851)
  have h1884 := advance_search (n := 23565301893) (s := 46762387360) (p := 129) (r := 1) h1883
  have h1885 := split_prime (n := 23565301893) (s := 46762387360) (p := 127) (r := 1) (by decide) h1884 (fun _ => h1850)
  have h1886 := split_jump (n := 23565301893) (s := 46762387360) (p := 31) (B := 125) (r := 1) (by decide) (by decide) h1885
  have h1887 := power 28020573 53688160 29 3 2 (by decide +kernel)
  have h1888 := split_power (n := 28020573) (s := 53688160) (p := 29) (e := 2) (r := 2) h1886 h1887
  have h1889 := split_power (n := 28020573) (s := 53688160) (p := 29) (e := 1) (r := 2) h1849 h1888
  have h1890 := power 868637763 1718021120 97 1 1 (by decide +kernel)
  have h1891 := power 868637763 1718021120 101 1 1 (by decide +kernel)
  have h1892 := power 868637763 1718021120 103 1 1 (by decide +kernel)
  have h1893 := power 868637763 1718021120 107 1 1 (by decide +kernel)
  have h1894 := power 868637763 1718021120 109 1 1 (by decide +kernel)
  have h1895 := power 868637763 1718021120 113 1 1 (by decide +kernel)
  have h1896 := power 868637763 1718021120 127 1 1 (by decide +kernel)
  have h1897 := power 868637763 1718021120 131 1 1 (by decide +kernel)
  have h1898 := power 868637763 1718021120 137 1 1 (by decide +kernel)
  have h1899 := scan 868637763 1718021120 139 2 (by decide +kernel)
  have h1900 := split_prime (n := 868637763) (s := 1718021120) (p := 137) (r := 1) (by decide) h1899 (fun _ => h1898)
  have h1901 := advance_search (n := 868637763) (s := 1718021120) (p := 133) (r := 1) h1900
  have h1902 := split_prime (n := 868637763) (s := 1718021120) (p := 131) (r := 1) (by decide) h1901 (fun _ => h1897)
  have h1903 := advance_search (n := 868637763) (s := 1718021120) (p := 129) (r := 1) h1902
  have h1904 := split_prime (n := 868637763) (s := 1718021120) (p := 127) (r := 1) (by decide) h1903 (fun _ => h1896)
  have h1905 := advance_search (n := 868637763) (s := 1718021120) (p := 115) (r := 1) h1904
  have h1906 := split_prime (n := 868637763) (s := 1718021120) (p := 113) (r := 1) (by decide) h1905 (fun _ => h1895)
  have h1907 := advance_search (n := 868637763) (s := 1718021120) (p := 111) (r := 1) h1906
  have h1908 := split_prime (n := 868637763) (s := 1718021120) (p := 109) (r := 1) (by decide) h1907 (fun _ => h1894)
  have h1909 := split_prime (n := 868637763) (s := 1718021120) (p := 107) (r := 1) (by decide) h1908 (fun _ => h1893)
  have h1910 := advance_search (n := 868637763) (s := 1718021120) (p := 105) (r := 1) h1909
  have h1911 := split_prime (n := 868637763) (s := 1718021120) (p := 103) (r := 1) (by decide) h1910 (fun _ => h1892)
  have h1912 := split_prime (n := 868637763) (s := 1718021120) (p := 101) (r := 1) (by decide) h1911 (fun _ => h1891)
  have h1913 := advance_search (n := 868637763) (s := 1718021120) (p := 99) (r := 1) h1912
  have h1914 := split_prime (n := 868637763) (s := 1718021120) (p := 97) (r := 1) (by decide) h1913 (fun _ => h1890)
  have h1915 := advance_search (n := 868637763) (s := 1718021120) (p := 91) (r := 1) h1914
  have h1916 := split_jump (n := 868637763) (s := 1718021120) (p := 33) (B := 89) (r := 1) (by decide) (by decide) h1915
  have h1917 := power 28020573 53688160 31 2 2 (by decide +kernel)
  have h1918 := split_power (n := 28020573) (s := 53688160) (p := 31) (e := 1) (r := 2) h1916 h1917
  have h1919 := power 28020573 53688160 37 1 2 (by decide +kernel)
  have h1920 := power 28020573 53688160 41 1 2 (by decide +kernel)
  have h1921 := scan 1204884639 2362279040 45 2 (by decide +kernel)
  have h1922 := power 28020573 53688160 43 2 2 (by decide +kernel)
  have h1923 := split_power (n := 28020573) (s := 53688160) (p := 43) (e := 1) (r := 2) h1921 h1922
  have h1924 := power 28020573 53688160 47 1 2 (by decide +kernel)
  have h1925 := scan 28020573 53688160 49 3 (by decide +kernel)
  have h1926 := split_prime (n := 28020573) (s := 53688160) (p := 47) (r := 2) (by decide) h1925 (fun _ => h1924)
  have h1927 := advance_search (n := 28020573) (s := 53688160) (p := 45) (r := 2) h1926
  have h1928 := split_prime (n := 28020573) (s := 53688160) (p := 43) (r := 2) (by decide) h1927 (fun _ => h1923)
  have h1929 := split_prime (n := 28020573) (s := 53688160) (p := 41) (r := 2) (by decide) h1928 (fun _ => h1920)
  have h1930 := advance_search (n := 28020573) (s := 53688160) (p := 39) (r := 2) h1929
  have h1931 := split_prime (n := 28020573) (s := 53688160) (p := 37) (r := 2) (by decide) h1930 (fun _ => h1919)
  have h1932 := advance_search (n := 28020573) (s := 53688160) (p := 33) (r := 2) h1931
  have h1933 := split_prime (n := 28020573) (s := 53688160) (p := 31) (r := 2) (by decide) h1932 (fun _ => h1918)
  have h1934 := split_prime (n := 28020573) (s := 53688160) (p := 29) (r := 2) (by decide) h1933 (fun _ => h1889)
  have h1935 := advance_search (n := 28020573) (s := 53688160) (p := 25) (r := 2) h1934
  have h1936 := split_prime (n := 28020573) (s := 53688160) (p := 23) (r := 2) (by decide) h1935 (fun _ => h1848)
  have h1937 := split_jump (n := 28020573) (s := 53688160) (p := 21) (B := 21) (r := 2) (by decide) (by decide) h1936
  have h1938 := power 532390887 1022759448 29 1 2 (by decide +kernel)
  have h1939 := power 532390887 1022759448 31 1 2 (by decide +kernel)
  have h1940 := scan 532390887 1022759448 33 3 (by decide +kernel)
  have h1941 := split_prime (n := 532390887) (s := 1022759448) (p := 31) (r := 2) (by decide) h1940 (fun _ => h1939)
  have h1942 := split_prime (n := 532390887) (s := 1022759448) (p := 29) (r := 2) (by decide) h1941 (fun _ => h1938)
  have h1943 := advance_search (n := 532390887) (s := 1022759448) (p := 25) (r := 2) h1942
  have h1944 := split_jump (n := 532390887) (s := 1022759448) (p := 21) (B := 23) (r := 2) (by decide) (by decide) h1943
  have h1945 := power 1474767 2684408 19 3 3 (by decide +kernel)
  have h1946 := split_power (n := 1474767) (s := 2684408) (p := 19) (e := 2) (r := 3) h1944 h1945
  have h1947 := split_power (n := 1474767) (s := 2684408) (p := 19) (e := 1) (r := 3) h1937 h1946
  have h1948 := power 33919641 64425792 29 1 2 (by decide +kernel)
  have h1949 := power 33919641 64425792 31 1 2 (by decide +kernel)
  have h1950 := power 33919641 64425792 37 1 2 (by decide +kernel)
  have h1951 := scan 33919641 64425792 39 3 (by decide +kernel)
  have h1952 := split_prime (n := 33919641) (s := 64425792) (p := 37) (r := 2) (by decide) h1951 (fun _ => h1950)
  have h1953 := advance_search (n := 33919641) (s := 64425792) (p := 33) (r := 2) h1952
  have h1954 := split_prime (n := 33919641) (s := 64425792) (p := 31) (r := 2) (by decide) h1953 (fun _ => h1949)
  have h1955 := split_prime (n := 33919641) (s := 64425792) (p := 29) (r := 2) (by decide) h1954 (fun _ => h1948)
  have h1956 := advance_search (n := 33919641) (s := 64425792) (p := 25) (r := 2) h1955
  have h1957 := power 780151743 1484477624 29 1 2 (by decide +kernel)
  have h1958 := scan 780151743 1484477624 31 3 (by decide +kernel)
  have h1959 := split_prime (n := 780151743) (s := 1484477624) (p := 29) (r := 2) (by decide) h1958 (fun _ => h1957)
  have h1960 := advance_search (n := 780151743) (s := 1484477624) (p := 25) (r := 2) h1959
  have h1961 := power 1474767 2684408 23 3 3 (by decide +kernel)
  have h1962 := split_power (n := 1474767) (s := 2684408) (p := 23) (e := 2) (r := 3) h1960 h1961
  have h1963 := split_power (n := 1474767) (s := 2684408) (p := 23) (e := 1) (r := 3) h1956 h1962
  have h1964 := scan 42768243 80532240 31 3 (by decide +kernel)
  have h1965 := scan 1240279047 2338119368 31 3 (by decide +kernel)
  have h1966 := power 1474767 2684408 29 3 3 (by decide +kernel)
  have h1967 := split_power (n := 1474767) (s := 2684408) (p := 29) (e := 2) (r := 3) h1965 h1966
  have h1968 := split_power (n := 1474767) (s := 2684408) (p := 29) (e := 1) (r := 3) h1964 h1967
  have h1969 := power 1474767 2684408 31 1 3 (by decide +kernel)
  have h1970 := scan 1474767 2684408 33 4 (by decide +kernel)
  have h1971 := split_prime (n := 1474767) (s := 2684408) (p := 31) (r := 3) (by decide) h1970 (fun _ => h1969)
  have h1972 := split_prime (n := 1474767) (s := 2684408) (p := 29) (r := 3) (by decide) h1971 (fun _ => h1968)
  have h1973 := advance_search (n := 1474767) (s := 2684408) (p := 25) (r := 3) h1972
  have h1974 := split_prime (n := 1474767) (s := 2684408) (p := 23) (r := 3) (by decide) h1973 (fun _ => h1963)
  have h1975 := advance_search (n := 1474767) (s := 2684408) (p := 21) (r := 3) h1974
  have h1976 := split_prime (n := 1474767) (s := 2684408) (p := 19) (r := 3) (by decide) h1975 (fun _ => h1947)
  have h1977 := scan 25071039 45643680 19 4 (by decide +kernel)
  have h1978 := power 426207663 775951304 19 1 3 (by decide +kernel)
  have h1979 := power 426207663 775951304 23 1 3 (by decide +kernel)
  have h1980 := scan 426207663 775951304 25 4 (by decide +kernel)
  have h1981 := split_prime (n := 426207663) (s := 775951304) (p := 23) (r := 3) (by decide) h1980 (fun _ => h1979)
  have h1982 := advance_search (n := 426207663) (s := 775951304) (p := 21) (r := 3) h1981
  have h1983 := split_prime (n := 426207663) (s := 775951304) (p := 19) (r := 3) (by decide) h1982 (fun _ => h1978)
  have h1984 := power 5103 8744 17 5 4 (by decide +kernel)
  have h1985 := split_power (n := 5103) (s := 8744) (p := 17) (e := 4) (r := 4) h1983 h1984
  have h1986 := split_power (n := 5103) (s := 8744) (p := 17) (e := 3) (r := 4) h1977 h1985
  have h1987 := split_power (n := 5103) (s := 8744) (p := 17) (e := 2) (r := 4) h1976 h1986
  have h1988 := split_power (n := 5103) (s := 8744) (p := 17) (e := 1) (r := 4) h1847 h1987
  have h1989 := scan 64670319 125913600 31 2 (by decide +kernel)
  have h1990 := power 2230011 4197120 29 2 2 (by decide +kernel)
  have h1991 := split_power (n := 2230011) (s := 4197120) (p := 29) (e := 1) (r := 2) h1989 h1990
  have h1992 := scan 69130341 134307840 33 2 (by decide +kernel)
  have h1993 := power 2230011 4197120 31 2 2 (by decide +kernel)
  have h1994 := split_power (n := 2230011) (s := 4197120) (p := 31) (e := 1) (r := 2) h1992 h1993
  have h1995 := scan 2230011 4197120 33 3 (by decide +kernel)
  have h1996 := split_prime (n := 2230011) (s := 4197120) (p := 31) (r := 2) (by decide) h1995 (fun _ => h1994)
  have h1997 := split_prime (n := 2230011) (s := 4197120) (p := 29) (r := 2) (by decide) h1996 (fun _ => h1991)
  have h1998 := advance_search (n := 2230011) (s := 4197120) (p := 25) (r := 2) h1997
  have h1999 := scan 51290253 96708640 25 3 (by decide +kernel)
  have h2000 := power 1179675819 2224473600 29 1 2 (by decide +kernel)
  have h2001 := scan 1179675819 2224473600 31 3 (by decide +kernel)
  have h2002 := split_prime (n := 1179675819) (s := 2224473600) (p := 29) (r := 2) (by decide) h2001 (fun _ => h2000)
  have h2003 := advance_search (n := 1179675819) (s := 2224473600) (p := 25) (r := 2) h2002
  have h2004 := power 96957 174880 23 4 3 (by decide +kernel)
  have h2005 := split_power (n := 96957) (s := 174880) (p := 23) (e := 3) (r := 3) h2003 h2004
  have h2006 := split_power (n := 96957) (s := 174880) (p := 23) (e := 2) (r := 3) h1999 h2005
  have h2007 := split_power (n := 96957) (s := 174880) (p := 23) (e := 1) (r := 3) h1998 h2006
  have h2008 := scan 2811753 5246400 31 3 (by decide +kernel)
  have h2009 := scan 81540837 152320480 31 3 (by decide +kernel)
  have h2010 := power 96957 174880 29 3 3 (by decide +kernel)
  have h2011 := split_power (n := 96957) (s := 174880) (p := 29) (e := 2) (r := 3) h2009 h2010
  have h2012 := split_power (n := 96957) (s := 174880) (p := 29) (e := 1) (r := 3) h2008 h2011
  have h2013 := scan 96957 174880 31 4 (by decide +kernel)
  have h2014 := split_prime (n := 96957) (s := 174880) (p := 29) (r := 3) (by decide) h2013 (fun _ => h2012)
  have h2015 := advance_search (n := 96957) (s := 174880) (p := 25) (r := 3) h2014
  have h2016 := split_prime (n := 96957) (s := 174880) (p := 23) (r := 3) (by decide) h2015 (fun _ => h2007)
  have h2017 := advance_search (n := 96957) (s := 174880) (p := 21) (r := 3) h2016
  have h2018 := scan 42370209 79955136 25 3 (by decide +kernel)
  have h2019 := power 1842183 3331464 23 2 3 (by decide +kernel)
  have h2020 := split_power (n := 1842183) (s := 3331464) (p := 23) (e := 1) (r := 3) h2018 h2019
  have h2021 := power 1842183 3331464 29 1 3 (by decide +kernel)
  have h2022 := scan 1842183 3331464 31 4 (by decide +kernel)
  have h2023 := split_prime (n := 1842183) (s := 3331464) (p := 29) (r := 3) (by decide) h2022 (fun _ => h2021)
  have h2024 := advance_search (n := 1842183) (s := 3331464) (p := 25) (r := 3) h2023
  have h2025 := split_prime (n := 1842183) (s := 3331464) (p := 23) (r := 3) (by decide) h2024 (fun _ => h2020)
  have h2026 := advance_search (n := 1842183) (s := 3331464) (p := 21) (r := 3) h2025
  have h2027 := power 805033971 1519357440 29 1 2 (by decide +kernel)
  have h2028 := scan 805033971 1519357440 31 3 (by decide +kernel)
  have h2029 := split_prime (n := 805033971) (s := 1519357440) (p := 29) (r := 2) (by decide) h2028 (fun _ => h2027)
  have h2030 := advance_search (n := 805033971) (s := 1519357440) (p := 25) (r := 2) h2029
  have h2031 := power 35001477 63306560 23 2 3 (by decide +kernel)
  have h2032 := split_power (n := 35001477) (s := 63306560) (p := 23) (e := 1) (r := 3) h2030 h2031
  have h2033 := scan 35001477 63306560 25 4 (by decide +kernel)
  have h2034 := split_prime (n := 35001477) (s := 63306560) (p := 23) (r := 3) (by decide) h2033 (fun _ => h2032)
  have h2035 := advance_search (n := 35001477) (s := 63306560) (p := 21) (r := 3) h2034
  have h2036 := scan 665028063 1202833384 21 4 (by decide +kernel)
  have h2037 := power 5103 8744 19 5 4 (by decide +kernel)
  have h2038 := split_power (n := 5103) (s := 8744) (p := 19) (e := 4) (r := 4) h2036 h2037
  have h2039 := split_power (n := 5103) (s := 8744) (p := 19) (e := 3) (r := 4) h2035 h2038
  have h2040 := split_power (n := 5103) (s := 8744) (p := 19) (e := 2) (r := 4) h2026 h2039
  have h2041 := split_power (n := 5103) (s := 8744) (p := 19) (e := 1) (r := 4) h2017 h2040
  have h2042 := power 117369 209856 29 1 3 (by decide +kernel)
  have h2043 := scan 117369 209856 31 4 (by decide +kernel)
  have h2044 := split_prime (n := 117369) (s := 209856) (p := 29) (r := 3) (by decide) h2043 (fun _ => h2042)
  have h2045 := advance_search (n := 117369) (s := 209856) (p := 25) (r := 3) h2044
  have h2046 := power 5103 8744 23 2 4 (by decide +kernel)
  have h2047 := split_power (n := 5103) (s := 8744) (p := 23) (e := 1) (r := 4) h2045 h2046
  have h2048 := scan 5103 8744 25 5 (by decide +kernel)
  have h2049 := split_prime (n := 5103) (s := 8744) (p := 23) (r := 4) (by decide) h2048 (fun _ => h2047)
  have h2050 := advance_search (n := 5103) (s := 8744) (p := 21) (r := 4) h2049
  have h2051 := split_prime (n := 5103) (s := 8744) (p := 19) (r := 4) (by decide) h2050 (fun _ => h2041)
  have h2052 := split_prime (n := 5103) (s := 8744) (p := 17) (r := 4) (by decide) h2051 (fun _ => h1988)
  have h2053 := advance_search (n := 5103) (s := 8744) (p := 15) (r := 4) h2052
  have h2054 := split_prime (n := 5103) (s := 8744) (p := 13) (r := 4) (by decide) h2053 (fun _ => h1846)
  have h2055 := split_prime (n := 5103) (s := 8744) (p := 11) (r := 4) (by decide) h2054 (fun _ => h1269)
  have h2056 := advance_search (n := 5103) (s := 8744) (p := 9) (r := 4) h2055
  have h2057 := power 35721 62301 11 1 4 (by decide +kernel)
  have h2058 := scan 464373 872214 15 4 (by decide +kernel)
  have h2059 := power 6036849 11401083 17 1 3 (by decide +kernel)
  have h2060 := power 6036849 11401083 19 1 3 (by decide +kernel)
  have h2061 := power 6036849 11401083 23 1 3 (by decide +kernel)
  have h2062 := power 6036849 11401083 29 1 3 (by decide +kernel)
  have h2063 := power 187142319 364834656 41 1 2 (by decide +kernel)
  have h2064 := power 187142319 364834656 43 1 2 (by decide +kernel)
  have h2065 := power 187142319 364834656 47 1 2 (by decide +kernel)
  have h2066 := power 187142319 364834656 53 1 2 (by decide +kernel)
  have h2067 := power 187142319 364834656 59 1 2 (by decide +kernel)
  have h2068 := power 187142319 364834656 61 1 2 (by decide +kernel)
  have h2069 := power 187142319 364834656 67 1 2 (by decide +kernel)
  have h2070 := scan 187142319 364834656 69 3 (by decide +kernel)
  have h2071 := split_prime (n := 187142319) (s := 364834656) (p := 67) (r := 2) (by decide) h2070 (fun _ => h2069)
  have h2072 := advance_search (n := 187142319) (s := 364834656) (p := 63) (r := 2) h2071
  have h2073 := split_prime (n := 187142319) (s := 364834656) (p := 61) (r := 2) (by decide) h2072 (fun _ => h2068)
  have h2074 := split_prime (n := 187142319) (s := 364834656) (p := 59) (r := 2) (by decide) h2073 (fun _ => h2067)
  have h2075 := advance_search (n := 187142319) (s := 364834656) (p := 55) (r := 2) h2074
  have h2076 := split_prime (n := 187142319) (s := 364834656) (p := 53) (r := 2) (by decide) h2075 (fun _ => h2066)
  have h2077 := advance_search (n := 187142319) (s := 364834656) (p := 49) (r := 2) h2076
  have h2078 := split_prime (n := 187142319) (s := 364834656) (p := 47) (r := 2) (by decide) h2077 (fun _ => h2065)
  have h2079 := advance_search (n := 187142319) (s := 364834656) (p := 45) (r := 2) h2078
  have h2080 := split_prime (n := 187142319) (s := 364834656) (p := 43) (r := 2) (by decide) h2079 (fun _ => h2064)
  have h2081 := split_prime (n := 187142319) (s := 364834656) (p := 41) (r := 2) (by decide) h2080 (fun _ => h2063)
  have h2082 := advance_search (n := 187142319) (s := 364834656) (p := 39) (r := 2) h2081
  have h2083 := split_jump (n := 187142319) (s := 364834656) (p := 33) (B := 37) (r := 2) (by decide) (by decide) h2082
  have h2084 := power 6036849 11401083 31 2 3 (by decide +kernel)
  have h2085 := split_power (n := 6036849) (s := 11401083) (p := 31) (e := 1) (r := 3) h2083 h2084
  have h2086 := power 223363413 433241154 41 1 2 (by decide +kernel)
  have h2087 := power 223363413 433241154 43 1 2 (by decide +kernel)
  have h2088 := scan 223363413 433241154 45 3 (by decide +kernel)
  have h2089 := split_prime (n := 223363413) (s := 433241154) (p := 43) (r := 2) (by decide) h2088 (fun _ => h2087)
  have h2090 := split_prime (n := 223363413) (s := 433241154) (p := 41) (r := 2) (by decide) h2089 (fun _ => h2086)
  have h2091 := advance_search (n := 223363413) (s := 433241154) (p := 39) (r := 2) h2090
  have h2092 := power 6036849 11401083 37 2 3 (by decide +kernel)
  have h2093 := split_power (n := 6036849) (s := 11401083) (p := 37) (e := 1) (r := 3) h2091 h2092
  have h2094 := power 6036849 11401083 41 1 3 (by decide +kernel)
  have h2095 := power 6036849 11401083 43 1 3 (by decide +kernel)
  have h2096 := scan 6036849 11401083 45 4 (by decide +kernel)
  have h2097 := split_prime (n := 6036849) (s := 11401083) (p := 43) (r := 3) (by decide) h2096 (fun _ => h2095)
  have h2098 := split_prime (n := 6036849) (s := 11401083) (p := 41) (r := 3) (by decide) h2097 (fun _ => h2094)
  have h2099 := advance_search (n := 6036849) (s := 11401083) (p := 39) (r := 3) h2098
  have h2100 := split_prime (n := 6036849) (s := 11401083) (p := 37) (r := 3) (by decide) h2099 (fun _ => h2093)
  have h2101 := advance_search (n := 6036849) (s := 11401083) (p := 33) (r := 3) h2100
  have h2102 := split_prime (n := 6036849) (s := 11401083) (p := 31) (r := 3) (by decide) h2101 (fun _ => h2085)
  have h2103 := split_prime (n := 6036849) (s := 11401083) (p := 29) (r := 3) (by decide) h2102 (fun _ => h2062)
  have h2104 := advance_search (n := 6036849) (s := 11401083) (p := 25) (r := 3) h2103
  have h2105 := split_prime (n := 6036849) (s := 11401083) (p := 23) (r := 3) (by decide) h2104 (fun _ => h2061)
  have h2106 := advance_search (n := 6036849) (s := 11401083) (p := 21) (r := 3) h2105
  have h2107 := split_prime (n := 6036849) (s := 11401083) (p := 19) (r := 3) (by decide) h2106 (fun _ => h2060)
  have h2108 := split_prime (n := 6036849) (s := 11401083) (p := 17) (r := 3) (by decide) h2107 (fun _ => h2059)
  have h2109 := split_jump (n := 6036849) (s := 11401083) (p := 15) (B := 15) (r := 3) (by decide) (by decide) h2108
  have h2110 := power 35721 62301 13 3 4 (by decide +kernel)
  have h2111 := split_power (n := 35721) (s := 62301) (p := 13) (e := 2) (r := 4) h2109 h2110
  have h2112 := split_power (n := 35721) (s := 62301) (p := 13) (e := 1) (r := 4) h2058 h2111
  have h2113 := scan 607257 1121418 19 4 (by decide +kernel)
  have h2114 := power 10323369 19126407 19 1 3 (by decide +kernel)
  have h2115 := power 10323369 19126407 23 1 3 (by decide +kernel)
  have h2116 := power 10323369 19126407 29 1 3 (by decide +kernel)
  have h2117 := power 10323369 19126407 31 1 3 (by decide +kernel)
  have h2118 := scan 10323369 19126407 33 4 (by decide +kernel)
  have h2119 := split_prime (n := 10323369) (s := 19126407) (p := 31) (r := 3) (by decide) h2118 (fun _ => h2117)
  have h2120 := split_prime (n := 10323369) (s := 19126407) (p := 29) (r := 3) (by decide) h2119 (fun _ => h2116)
  have h2121 := advance_search (n := 10323369) (s := 19126407) (p := 25) (r := 3) h2120
  have h2122 := split_prime (n := 10323369) (s := 19126407) (p := 23) (r := 3) (by decide) h2121 (fun _ => h2115)
  have h2123 := advance_search (n := 10323369) (s := 19126407) (p := 21) (r := 3) h2122
  have h2124 := split_prime (n := 10323369) (s := 19126407) (p := 19) (r := 3) (by decide) h2123 (fun _ => h2114)
  have h2125 := power 35721 62301 17 3 4 (by decide +kernel)
  have h2126 := split_power (n := 35721) (s := 62301) (p := 17) (e := 2) (r := 4) h2124 h2125
  have h2127 := split_power (n := 35721) (s := 62301) (p := 17) (e := 1) (r := 4) h2113 h2126
  have h2128 := power 35721 62301 19 1 4 (by decide +kernel)
  have h2129 := scan 821583 1495224 25 4 (by decide +kernel)
  have h2130 := power 35721 62301 23 2 4 (by decide +kernel)
  have h2131 := split_power (n := 35721) (s := 62301) (p := 23) (e := 1) (r := 4) h2129 h2130
  have h2132 := scan 35721 62301 25 5 (by decide +kernel)
  have h2133 := split_prime (n := 35721) (s := 62301) (p := 23) (r := 4) (by decide) h2132 (fun _ => h2131)
  have h2134 := advance_search (n := 35721) (s := 62301) (p := 21) (r := 4) h2133
  have h2135 := split_prime (n := 35721) (s := 62301) (p := 19) (r := 4) (by decide) h2134 (fun _ => h2128)
  have h2136 := split_prime (n := 35721) (s := 62301) (p := 17) (r := 4) (by decide) h2135 (fun _ => h2127)
  have h2137 := advance_search (n := 35721) (s := 62301) (p := 15) (r := 4) h2136
  have h2138 := split_prime (n := 35721) (s := 62301) (p := 13) (r := 4) (by decide) h2137 (fun _ => h2112)
  have h2139 := split_prime (n := 35721) (s := 62301) (p := 11) (r := 4) (by decide) h2138 (fun _ => h2057)
  have h2140 := advance_search (n := 35721) (s := 62301) (p := 9) (r := 4) h2139
  have h2141 := power 2750517 5246400 23 1 3 (by decide +kernel)
  have h2142 := power 2750517 5246400 29 1 3 (by decide +kernel)
  have h2143 := power 85266027 167884800 67 1 2 (by decide +kernel)
  have h2144 := power 85266027 167884800 71 1 2 (by decide +kernel)
  have h2145 := power 85266027 167884800 73 1 2 (by decide +kernel)
  have h2146 := power 85266027 167884800 79 1 2 (by decide +kernel)
  have h2147 := power 85266027 167884800 83 1 2 (by decide +kernel)
  have h2148 := power 85266027 167884800 89 1 2 (by decide +kernel)
  have h2149 := power 85266027 167884800 97 1 2 (by decide +kernel)
  have h2150 := power 85266027 167884800 101 1 2 (by decide +kernel)
  have h2151 := power 85266027 167884800 103 1 2 (by decide +kernel)
  have h2152 := power 85266027 167884800 107 1 2 (by decide +kernel)
  have h2153 := power 85266027 167884800 109 1 2 (by decide +kernel)
  have h2154 := power 85266027 167884800 113 1 2 (by decide +kernel)
  have h2155 := power 85266027 167884800 127 1 2 (by decide +kernel)
  have h2156 := power 85266027 167884800 131 1 2 (by decide +kernel)
  have h2157 := power 85266027 167884800 137 1 2 (by decide +kernel)
  have h2158 := power 85266027 167884800 139 1 2 (by decide +kernel)
  have h2159 := power 85266027 167884800 149 1 2 (by decide +kernel)
  have h2160 := power 85266027 167884800 151 1 2 (by decide +kernel)
  have h2161 := power 85266027 167884800 157 1 2 (by decide +kernel)
  have h2162 := scan 85266027 167884800 159 3 (by decide +kernel)
  have h2163 := split_prime (n := 85266027) (s := 167884800) (p := 157) (r := 2) (by decide) h2162 (fun _ => h2161)
  have h2164 := advance_search (n := 85266027) (s := 167884800) (p := 153) (r := 2) h2163
  have h2165 := split_prime (n := 85266027) (s := 167884800) (p := 151) (r := 2) (by decide) h2164 (fun _ => h2160)
  have h2166 := split_prime (n := 85266027) (s := 167884800) (p := 149) (r := 2) (by decide) h2165 (fun _ => h2159)
  have h2167 := advance_search (n := 85266027) (s := 167884800) (p := 141) (r := 2) h2166
  have h2168 := split_prime (n := 85266027) (s := 167884800) (p := 139) (r := 2) (by decide) h2167 (fun _ => h2158)
  have h2169 := split_prime (n := 85266027) (s := 167884800) (p := 137) (r := 2) (by decide) h2168 (fun _ => h2157)
  have h2170 := advance_search (n := 85266027) (s := 167884800) (p := 133) (r := 2) h2169
  have h2171 := split_prime (n := 85266027) (s := 167884800) (p := 131) (r := 2) (by decide) h2170 (fun _ => h2156)
  have h2172 := advance_search (n := 85266027) (s := 167884800) (p := 129) (r := 2) h2171
  have h2173 := split_prime (n := 85266027) (s := 167884800) (p := 127) (r := 2) (by decide) h2172 (fun _ => h2155)
  have h2174 := advance_search (n := 85266027) (s := 167884800) (p := 115) (r := 2) h2173
  have h2175 := split_prime (n := 85266027) (s := 167884800) (p := 113) (r := 2) (by decide) h2174 (fun _ => h2154)
  have h2176 := advance_search (n := 85266027) (s := 167884800) (p := 111) (r := 2) h2175
  have h2177 := split_prime (n := 85266027) (s := 167884800) (p := 109) (r := 2) (by decide) h2176 (fun _ => h2153)
  have h2178 := split_prime (n := 85266027) (s := 167884800) (p := 107) (r := 2) (by decide) h2177 (fun _ => h2152)
  have h2179 := advance_search (n := 85266027) (s := 167884800) (p := 105) (r := 2) h2178
  have h2180 := split_prime (n := 85266027) (s := 167884800) (p := 103) (r := 2) (by decide) h2179 (fun _ => h2151)
  have h2181 := split_prime (n := 85266027) (s := 167884800) (p := 101) (r := 2) (by decide) h2180 (fun _ => h2150)
  have h2182 := advance_search (n := 85266027) (s := 167884800) (p := 99) (r := 2) h2181
  have h2183 := split_prime (n := 85266027) (s := 167884800) (p := 97) (r := 2) (by decide) h2182 (fun _ => h2149)
  have h2184 := advance_search (n := 85266027) (s := 167884800) (p := 91) (r := 2) h2183
  have h2185 := split_prime (n := 85266027) (s := 167884800) (p := 89) (r := 2) (by decide) h2184 (fun _ => h2148)
  have h2186 := advance_search (n := 85266027) (s := 167884800) (p := 85) (r := 2) h2185
  have h2187 := split_prime (n := 85266027) (s := 167884800) (p := 83) (r := 2) (by decide) h2186 (fun _ => h2147)
  have h2188 := advance_search (n := 85266027) (s := 167884800) (p := 81) (r := 2) h2187
  have h2189 := split_prime (n := 85266027) (s := 167884800) (p := 79) (r := 2) (by decide) h2188 (fun _ => h2146)
  have h2190 := advance_search (n := 85266027) (s := 167884800) (p := 75) (r := 2) h2189
  have h2191 := split_prime (n := 85266027) (s := 167884800) (p := 73) (r := 2) (by decide) h2190 (fun _ => h2145)
  have h2192 := split_prime (n := 85266027) (s := 167884800) (p := 71) (r := 2) (by decide) h2191 (fun _ => h2144)
  have h2193 := advance_search (n := 85266027) (s := 167884800) (p := 69) (r := 2) h2192
  have h2194 := split_prime (n := 85266027) (s := 167884800) (p := 67) (r := 2) (by decide) h2193 (fun _ => h2143)
  have h2195 := advance_search (n := 85266027) (s := 167884800) (p := 65) (r := 2) h2194
  have h2196 := split_jump (n := 85266027) (s := 167884800) (p := 33) (B := 63) (r := 2) (by decide) (by decide) h2195
  have h2197 := power 2750517 5246400 31 2 3 (by decide +kernel)
  have h2198 := split_power (n := 2750517) (s := 5246400) (p := 31) (e := 1) (r := 3) h2196 h2197
  have h2199 := power 101769129 199363200 53 1 2 (by decide +kernel)
  have h2200 := power 101769129 199363200 59 1 2 (by decide +kernel)
  have h2201 := power 101769129 199363200 61 1 2 (by decide +kernel)
  have h2202 := power 6818531643 13556697600 173 1 1 (by decide +kernel)
  have h2203 := power 6818531643 13556697600 179 1 1 (by decide +kernel)
  have h2204 := power 6818531643 13556697600 181 1 1 (by decide +kernel)
  have h2205 := power 6818531643 13556697600 191 1 1 (by decide +kernel)
  have h2206 := power 6818531643 13556697600 193 1 1 (by decide +kernel)
  have h2207 := power 6818531643 13556697600 197 1 1 (by decide +kernel)
  have h2208 := power 6818531643 13556697600 199 1 1 (by decide +kernel)
  have h2209 := power 6818531643 13556697600 211 1 1 (by decide +kernel)
  have h2210 := power 6818531643 13556697600 223 1 1 (by decide +kernel)
  have h2211 := power 6818531643 13556697600 227 1 1 (by decide +kernel)
  have h2212 := power 6818531643 13556697600 229 1 1 (by decide +kernel)
  have h2213 := scan 6818531643 13556697600 231 2 (by decide +kernel)
  have h2214 := split_prime (n := 6818531643) (s := 13556697600) (p := 229) (r := 1) (by decide) h2213 (fun _ => h2212)
  have h2215 := split_prime (n := 6818531643) (s := 13556697600) (p := 227) (r := 1) (by decide) h2214 (fun _ => h2211)
  have h2216 := advance_search (n := 6818531643) (s := 13556697600) (p := 225) (r := 1) h2215
  have h2217 := split_prime (n := 6818531643) (s := 13556697600) (p := 223) (r := 1) (by decide) h2216 (fun _ => h2210)
  have h2218 := advance_search (n := 6818531643) (s := 13556697600) (p := 213) (r := 1) h2217
  have h2219 := split_prime (n := 6818531643) (s := 13556697600) (p := 211) (r := 1) (by decide) h2218 (fun _ => h2209)
  have h2220 := advance_search (n := 6818531643) (s := 13556697600) (p := 201) (r := 1) h2219
  have h2221 := split_prime (n := 6818531643) (s := 13556697600) (p := 199) (r := 1) (by decide) h2220 (fun _ => h2208)
  have h2222 := split_prime (n := 6818531643) (s := 13556697600) (p := 197) (r := 1) (by decide) h2221 (fun _ => h2207)
  have h2223 := advance_search (n := 6818531643) (s := 13556697600) (p := 195) (r := 1) h2222
  have h2224 := split_prime (n := 6818531643) (s := 13556697600) (p := 193) (r := 1) (by decide) h2223 (fun _ => h2206)
  have h2225 := split_prime (n := 6818531643) (s := 13556697600) (p := 191) (r := 1) (by decide) h2224 (fun _ => h2205)
  have h2226 := advance_search (n := 6818531643) (s := 13556697600) (p := 183) (r := 1) h2225
  have h2227 := split_prime (n := 6818531643) (s := 13556697600) (p := 181) (r := 1) (by decide) h2226 (fun _ => h2204)
  have h2228 := split_prime (n := 6818531643) (s := 13556697600) (p := 179) (r := 1) (by decide) h2227 (fun _ => h2203)
  have h2229 := advance_search (n := 6818531643) (s := 13556697600) (p := 175) (r := 1) h2228
  have h2230 := split_prime (n := 6818531643) (s := 13556697600) (p := 173) (r := 1) (by decide) h2229 (fun _ => h2202)
  have h2231 := advance_search (n := 6818531643) (s := 13556697600) (p := 169) (r := 1) h2230
  have h2232 := split_jump (n := 6818531643) (s := 13556697600) (p := 69) (B := 167) (r := 1) (by decide) (by decide) h2231
  have h2233 := power 101769129 199363200 67 2 2 (by decide +kernel)
  have h2234 := split_power (n := 101769129) (s := 199363200) (p := 67) (e := 1) (r := 2) h2232 h2233
  have h2235 := power 101769129 199363200 71 1 2 (by decide +kernel)
  have h2236 := power 101769129 199363200 73 1 2 (by decide +kernel)
  have h2237 := power 101769129 199363200 79 1 2 (by decide +kernel)
  have h2238 := scan 101769129 199363200 81 3 (by decide +kernel)
  have h2239 := split_prime (n := 101769129) (s := 199363200) (p := 79) (r := 2) (by decide) h2238 (fun _ => h2237)
  have h2240 := advance_search (n := 101769129) (s := 199363200) (p := 75) (r := 2) h2239
  have h2241 := split_prime (n := 101769129) (s := 199363200) (p := 73) (r := 2) (by decide) h2240 (fun _ => h2236)
  have h2242 := split_prime (n := 101769129) (s := 199363200) (p := 71) (r := 2) (by decide) h2241 (fun _ => h2235)
  have h2243 := advance_search (n := 101769129) (s := 199363200) (p := 69) (r := 2) h2242
  have h2244 := split_prime (n := 101769129) (s := 199363200) (p := 67) (r := 2) (by decide) h2243 (fun _ => h2234)
  have h2245 := advance_search (n := 101769129) (s := 199363200) (p := 63) (r := 2) h2244
  have h2246 := split_prime (n := 101769129) (s := 199363200) (p := 61) (r := 2) (by decide) h2245 (fun _ => h2201)
  have h2247 := split_prime (n := 101769129) (s := 199363200) (p := 59) (r := 2) (by decide) h2246 (fun _ => h2200)
  have h2248 := advance_search (n := 101769129) (s := 199363200) (p := 55) (r := 2) h2247
  have h2249 := split_prime (n := 101769129) (s := 199363200) (p := 53) (r := 2) (by decide) h2248 (fun _ => h2199)
  have h2250 := advance_search (n := 101769129) (s := 199363200) (p := 49) (r := 2) h2249
  have h2251 := split_jump (n := 101769129) (s := 199363200) (p := 39) (B := 47) (r := 2) (by decide) (by decide) h2250
  have h2252 := power 2750517 5246400 37 2 3 (by decide +kernel)
  have h2253 := split_power (n := 2750517) (s := 5246400) (p := 37) (e := 1) (r := 3) h2251 h2252
  have h2254 := power 2750517 5246400 41 1 3 (by decide +kernel)
  have h2255 := power 2750517 5246400 43 1 3 (by decide +kernel)
  have h2256 := power 2750517 5246400 47 1 3 (by decide +kernel)
  have h2257 := power 2750517 5246400 53 1 3 (by decide +kernel)
  have h2258 := power 2750517 5246400 59 1 3 (by decide +kernel)
  have h2259 := power 2750517 5246400 61 1 3 (by decide +kernel)
  have h2260 := scan 2750517 5246400 63 4 (by decide +kernel)
  have h2261 := split_prime (n := 2750517) (s := 5246400) (p := 61) (r := 3) (by decide) h2260 (fun _ => h2259)
  have h2262 := split_prime (n := 2750517) (s := 5246400) (p := 59) (r := 3) (by decide) h2261 (fun _ => h2258)
  have h2263 := advance_search (n := 2750517) (s := 5246400) (p := 55) (r := 3) h2262
  have h2264 := split_prime (n := 2750517) (s := 5246400) (p := 53) (r := 3) (by decide) h2263 (fun _ => h2257)
  have h2265 := advance_search (n := 2750517) (s := 5246400) (p := 49) (r := 3) h2264
  have h2266 := split_prime (n := 2750517) (s := 5246400) (p := 47) (r := 3) (by decide) h2265 (fun _ => h2256)
  have h2267 := advance_search (n := 2750517) (s := 5246400) (p := 45) (r := 3) h2266
  have h2268 := split_prime (n := 2750517) (s := 5246400) (p := 43) (r := 3) (by decide) h2267 (fun _ => h2255)
  have h2269 := split_prime (n := 2750517) (s := 5246400) (p := 41) (r := 3) (by decide) h2268 (fun _ => h2254)
  have h2270 := advance_search (n := 2750517) (s := 5246400) (p := 39) (r := 3) h2269
  have h2271 := split_prime (n := 2750517) (s := 5246400) (p := 37) (r := 3) (by decide) h2270 (fun _ => h2253)
  have h2272 := advance_search (n := 2750517) (s := 5246400) (p := 33) (r := 3) h2271
  have h2273 := split_prime (n := 2750517) (s := 5246400) (p := 31) (r := 3) (by decide) h2272 (fun _ => h2198)
  have h2274 := split_prime (n := 2750517) (s := 5246400) (p := 29) (r := 3) (by decide) h2273 (fun _ => h2142)
  have h2275 := advance_search (n := 2750517) (s := 5246400) (p := 25) (r := 3) h2274
  have h2276 := split_prime (n := 2750517) (s := 5246400) (p := 23) (r := 3) (by decide) h2275 (fun _ => h2141)
  have h2277 := advance_search (n := 2750517) (s := 5246400) (p := 21) (r := 3) h2276
  have h2278 := split_jump (n := 2750517) (s := 5246400) (p := 13) (B := 19) (r := 3) (by decide) (by decide) h2277
  have h2279 := power 250047 437200 11 2 4 (by decide +kernel)
  have h2280 := split_power (n := 250047) (s := 437200) (p := 11) (e := 1) (r := 4) h2278 h2279
  have h2281 := scan 3250611 6120800 15 4 (by decide +kernel)
  have h2282 := power 42257943 80007600 19 1 3 (by decide +kernel)
  have h2283 := power 42257943 80007600 23 1 3 (by decide +kernel)
  have h2284 := power 42257943 80007600 29 1 3 (by decide +kernel)
  have h2285 := power 1309996233 2560243200 43 1 2 (by decide +kernel)
  have h2286 := power 1309996233 2560243200 47 1 2 (by decide +kernel)
  have h2287 := power 1309996233 2560243200 53 1 2 (by decide +kernel)
  have h2288 := power 1309996233 2560243200 59 1 2 (by decide +kernel)
  have h2289 := power 1309996233 2560243200 61 1 2 (by decide +kernel)
  have h2290 := power 1309996233 2560243200 67 1 2 (by decide +kernel)
  have h2291 := power 1309996233 2560243200 71 1 2 (by decide +kernel)
  have h2292 := power 1309996233 2560243200 73 1 2 (by decide +kernel)
  have h2293 := power 1309996233 2560243200 79 1 2 (by decide +kernel)
  have h2294 := power 1309996233 2560243200 83 1 2 (by decide +kernel)
  have h2295 := power 1309996233 2560243200 89 1 2 (by decide +kernel)
  have h2296 := power 1309996233 2560243200 97 1 2 (by decide +kernel)
  have h2297 := power 1309996233 2560243200 101 1 2 (by decide +kernel)
  have h2298 := scan 1309996233 2560243200 103 3 (by decide +kernel)
  have h2299 := split_prime (n := 1309996233) (s := 2560243200) (p := 101) (r := 2) (by decide) h2298 (fun _ => h2297)
  have h2300 := advance_search (n := 1309996233) (s := 2560243200) (p := 99) (r := 2) h2299
  have h2301 := split_prime (n := 1309996233) (s := 2560243200) (p := 97) (r := 2) (by decide) h2300 (fun _ => h2296)
  have h2302 := advance_search (n := 1309996233) (s := 2560243200) (p := 91) (r := 2) h2301
  have h2303 := split_prime (n := 1309996233) (s := 2560243200) (p := 89) (r := 2) (by decide) h2302 (fun _ => h2295)
  have h2304 := advance_search (n := 1309996233) (s := 2560243200) (p := 85) (r := 2) h2303
  have h2305 := split_prime (n := 1309996233) (s := 2560243200) (p := 83) (r := 2) (by decide) h2304 (fun _ => h2294)
  have h2306 := advance_search (n := 1309996233) (s := 2560243200) (p := 81) (r := 2) h2305
  have h2307 := split_prime (n := 1309996233) (s := 2560243200) (p := 79) (r := 2) (by decide) h2306 (fun _ => h2293)
  have h2308 := advance_search (n := 1309996233) (s := 2560243200) (p := 75) (r := 2) h2307
  have h2309 := split_prime (n := 1309996233) (s := 2560243200) (p := 73) (r := 2) (by decide) h2308 (fun _ => h2292)
  have h2310 := split_prime (n := 1309996233) (s := 2560243200) (p := 71) (r := 2) (by decide) h2309 (fun _ => h2291)
  have h2311 := advance_search (n := 1309996233) (s := 2560243200) (p := 69) (r := 2) h2310
  have h2312 := split_prime (n := 1309996233) (s := 2560243200) (p := 67) (r := 2) (by decide) h2311 (fun _ => h2290)
  have h2313 := advance_search (n := 1309996233) (s := 2560243200) (p := 63) (r := 2) h2312
  have h2314 := split_prime (n := 1309996233) (s := 2560243200) (p := 61) (r := 2) (by decide) h2313 (fun _ => h2289)
  have h2315 := split_prime (n := 1309996233) (s := 2560243200) (p := 59) (r := 2) (by decide) h2314 (fun _ => h2288)
  have h2316 := advance_search (n := 1309996233) (s := 2560243200) (p := 55) (r := 2) h2315
  have h2317 := split_prime (n := 1309996233) (s := 2560243200) (p := 53) (r := 2) (by decide) h2316 (fun _ => h2287)
  have h2318 := advance_search (n := 1309996233) (s := 2560243200) (p := 49) (r := 2) h2317
  have h2319 := split_prime (n := 1309996233) (s := 2560243200) (p := 47) (r := 2) (by decide) h2318 (fun _ => h2286)
  have h2320 := advance_search (n := 1309996233) (s := 2560243200) (p := 45) (r := 2) h2319
  have h2321 := split_prime (n := 1309996233) (s := 2560243200) (p := 43) (r := 2) (by decide) h2320 (fun _ => h2285)
  have h2322 := split_jump (n := 1309996233) (s := 2560243200) (p := 33) (B := 41) (r := 2) (by decide) (by decide) h2321
  have h2323 := power 42257943 80007600 31 2 3 (by decide +kernel)
  have h2324 := split_power (n := 42257943) (s := 80007600) (p := 31) (e := 1) (r := 3) h2322 h2323
  have h2325 := power 1563543891 3040288800 41 1 2 (by decide +kernel)
  have h2326 := power 1563543891 3040288800 43 1 2 (by decide +kernel)
  have h2327 := power 1563543891 3040288800 47 1 2 (by decide +kernel)
  have h2328 := power 1563543891 3040288800 53 1 2 (by decide +kernel)
  have h2329 := power 1563543891 3040288800 59 1 2 (by decide +kernel)
  have h2330 := power 1563543891 3040288800 61 1 2 (by decide +kernel)
  have h2331 := power 1563543891 3040288800 67 1 2 (by decide +kernel)
  have h2332 := scan 1563543891 3040288800 69 3 (by decide +kernel)
  have h2333 := split_prime (n := 1563543891) (s := 3040288800) (p := 67) (r := 2) (by decide) h2332 (fun _ => h2331)
  have h2334 := advance_search (n := 1563543891) (s := 3040288800) (p := 63) (r := 2) h2333
  have h2335 := split_prime (n := 1563543891) (s := 3040288800) (p := 61) (r := 2) (by decide) h2334 (fun _ => h2330)
  have h2336 := split_prime (n := 1563543891) (s := 3040288800) (p := 59) (r := 2) (by decide) h2335 (fun _ => h2329)
  have h2337 := advance_search (n := 1563543891) (s := 3040288800) (p := 55) (r := 2) h2336
  have h2338 := split_prime (n := 1563543891) (s := 3040288800) (p := 53) (r := 2) (by decide) h2337 (fun _ => h2328)
  have h2339 := advance_search (n := 1563543891) (s := 3040288800) (p := 49) (r := 2) h2338
  have h2340 := split_prime (n := 1563543891) (s := 3040288800) (p := 47) (r := 2) (by decide) h2339 (fun _ => h2327)
  have h2341 := advance_search (n := 1563543891) (s := 3040288800) (p := 45) (r := 2) h2340
  have h2342 := split_prime (n := 1563543891) (s := 3040288800) (p := 43) (r := 2) (by decide) h2341 (fun _ => h2326)
  have h2343 := split_prime (n := 1563543891) (s := 3040288800) (p := 41) (r := 2) (by decide) h2342 (fun _ => h2325)
  have h2344 := advance_search (n := 1563543891) (s := 3040288800) (p := 39) (r := 2) h2343
  have h2345 := power 42257943 80007600 37 2 3 (by decide +kernel)
  have h2346 := split_power (n := 42257943) (s := 80007600) (p := 37) (e := 1) (r := 3) h2344 h2345
  have h2347 := power 42257943 80007600 41 1 3 (by decide +kernel)
  have h2348 := power 1817091549 3520334400 47 1 2 (by decide +kernel)
  have h2349 := scan 1817091549 3520334400 49 3 (by decide +kernel)
  have h2350 := split_prime (n := 1817091549) (s := 3520334400) (p := 47) (r := 2) (by decide) h2349 (fun _ => h2348)
  have h2351 := advance_search (n := 1817091549) (s := 3520334400) (p := 45) (r := 2) h2350
  have h2352 := power 42257943 80007600 43 2 3 (by decide +kernel)
  have h2353 := split_power (n := 42257943) (s := 80007600) (p := 43) (e := 1) (r := 3) h2351 h2352
  have h2354 := scan 42257943 80007600 45 4 (by decide +kernel)
  have h2355 := split_prime (n := 42257943) (s := 80007600) (p := 43) (r := 3) (by decide) h2354 (fun _ => h2353)
  have h2356 := split_prime (n := 42257943) (s := 80007600) (p := 41) (r := 3) (by decide) h2355 (fun _ => h2347)
  have h2357 := advance_search (n := 42257943) (s := 80007600) (p := 39) (r := 3) h2356
  have h2358 := split_prime (n := 42257943) (s := 80007600) (p := 37) (r := 3) (by decide) h2357 (fun _ => h2346)
  have h2359 := advance_search (n := 42257943) (s := 80007600) (p := 33) (r := 3) h2358
  have h2360 := split_prime (n := 42257943) (s := 80007600) (p := 31) (r := 3) (by decide) h2359 (fun _ => h2324)
  have h2361 := split_prime (n := 42257943) (s := 80007600) (p := 29) (r := 3) (by decide) h2360 (fun _ => h2284)
  have h2362 := advance_search (n := 42257943) (s := 80007600) (p := 25) (r := 3) h2361
  have h2363 := split_prime (n := 42257943) (s := 80007600) (p := 23) (r := 3) (by decide) h2362 (fun _ => h2283)
  have h2364 := advance_search (n := 42257943) (s := 80007600) (p := 21) (r := 3) h2363
  have h2365 := split_prime (n := 42257943) (s := 80007600) (p := 19) (r := 3) (by decide) h2364 (fun _ => h2282)
  have h2366 := split_jump (n := 42257943) (s := 80007600) (p := 15) (B := 17) (r := 3) (by decide) (by decide) h2365
  have h2367 := power 250047 437200 13 3 4 (by decide +kernel)
  have h2368 := split_power (n := 250047) (s := 437200) (p := 13) (e := 2) (r := 4) h2366 h2367
  have h2369 := split_power (n := 250047) (s := 437200) (p := 13) (e := 1) (r := 4) h2281 h2368
  have h2370 := scan 4250799 7869600 19 4 (by decide +kernel)
  have h2371 := power 1373008077 2684408000 47 1 2 (by decide +kernel)
  have h2372 := power 1373008077 2684408000 53 1 2 (by decide +kernel)
  have h2373 := power 1373008077 2684408000 59 1 2 (by decide +kernel)
  have h2374 := power 1373008077 2684408000 61 1 2 (by decide +kernel)
  have h2375 := power 1373008077 2684408000 67 1 2 (by decide +kernel)
  have h2376 := power 1373008077 2684408000 71 1 2 (by decide +kernel)
  have h2377 := power 1373008077 2684408000 73 1 2 (by decide +kernel)
  have h2378 := power 1373008077 2684408000 79 1 2 (by decide +kernel)
  have h2379 := power 1373008077 2684408000 83 1 2 (by decide +kernel)
  have h2380 := power 1373008077 2684408000 89 1 2 (by decide +kernel)
  have h2381 := power 1373008077 2684408000 97 1 2 (by decide +kernel)
  have h2382 := power 1373008077 2684408000 101 1 2 (by decide +kernel)
  have h2383 := power 1373008077 2684408000 103 1 2 (by decide +kernel)
  have h2384 := scan 1373008077 2684408000 105 3 (by decide +kernel)
  have h2385 := split_prime (n := 1373008077) (s := 2684408000) (p := 103) (r := 2) (by decide) h2384 (fun _ => h2383)
  have h2386 := split_prime (n := 1373008077) (s := 2684408000) (p := 101) (r := 2) (by decide) h2385 (fun _ => h2382)
  have h2387 := advance_search (n := 1373008077) (s := 2684408000) (p := 99) (r := 2) h2386
  have h2388 := split_prime (n := 1373008077) (s := 2684408000) (p := 97) (r := 2) (by decide) h2387 (fun _ => h2381)
  have h2389 := advance_search (n := 1373008077) (s := 2684408000) (p := 91) (r := 2) h2388
  have h2390 := split_prime (n := 1373008077) (s := 2684408000) (p := 89) (r := 2) (by decide) h2389 (fun _ => h2380)
  have h2391 := advance_search (n := 1373008077) (s := 2684408000) (p := 85) (r := 2) h2390
  have h2392 := split_prime (n := 1373008077) (s := 2684408000) (p := 83) (r := 2) (by decide) h2391 (fun _ => h2379)
  have h2393 := advance_search (n := 1373008077) (s := 2684408000) (p := 81) (r := 2) h2392
  have h2394 := split_prime (n := 1373008077) (s := 2684408000) (p := 79) (r := 2) (by decide) h2393 (fun _ => h2378)
  have h2395 := advance_search (n := 1373008077) (s := 2684408000) (p := 75) (r := 2) h2394
  have h2396 := split_prime (n := 1373008077) (s := 2684408000) (p := 73) (r := 2) (by decide) h2395 (fun _ => h2377)
  have h2397 := split_prime (n := 1373008077) (s := 2684408000) (p := 71) (r := 2) (by decide) h2396 (fun _ => h2376)
  have h2398 := advance_search (n := 1373008077) (s := 2684408000) (p := 69) (r := 2) h2397
  have h2399 := split_prime (n := 1373008077) (s := 2684408000) (p := 67) (r := 2) (by decide) h2398 (fun _ => h2375)
  have h2400 := advance_search (n := 1373008077) (s := 2684408000) (p := 63) (r := 2) h2399
  have h2401 := split_prime (n := 1373008077) (s := 2684408000) (p := 61) (r := 2) (by decide) h2400 (fun _ => h2374)
  have h2402 := split_prime (n := 1373008077) (s := 2684408000) (p := 59) (r := 2) (by decide) h2401 (fun _ => h2373)
  have h2403 := advance_search (n := 1373008077) (s := 2684408000) (p := 55) (r := 2) h2402
  have h2404 := split_prime (n := 1373008077) (s := 2684408000) (p := 53) (r := 2) (by decide) h2403 (fun _ => h2372)
  have h2405 := advance_search (n := 1373008077) (s := 2684408000) (p := 49) (r := 2) h2404
  have h2406 := split_prime (n := 1373008077) (s := 2684408000) (p := 47) (r := 2) (by decide) h2405 (fun _ => h2371)
  have h2407 := advance_search (n := 1373008077) (s := 2684408000) (p := 45) (r := 2) h2406
  have h2408 := split_jump (n := 1373008077) (s := 2684408000) (p := 21) (B := 43) (r := 2) (by decide) (by decide) h2407
  have h2409 := power 72263583 134220400 19 2 3 (by decide +kernel)
  have h2410 := split_power (n := 72263583) (s := 134220400) (p := 19) (e := 1) (r := 3) h2408 h2409
  have h2411 := power 72263583 134220400 23 1 3 (by decide +kernel)
  have h2412 := power 2095643907 4026612000 31 1 2 (by decide +kernel)
  have h2413 := scan 2095643907 4026612000 33 3 (by decide +kernel)
  have h2414 := split_prime (n := 2095643907) (s := 4026612000) (p := 31) (r := 2) (by decide) h2413 (fun _ => h2412)
  have h2415 := power 72263583 134220400 29 2 3 (by decide +kernel)
  have h2416 := split_power (n := 72263583) (s := 134220400) (p := 29) (e := 1) (r := 3) h2414 h2415
  have h2417 := power 2240171073 4295052800 37 1 2 (by decide +kernel)
  have h2418 := scan 2240171073 4295052800 39 3 (by decide +kernel)
  have h2419 := split_prime (n := 2240171073) (s := 4295052800) (p := 37) (r := 2) (by decide) h2418 (fun _ => h2417)
  have h2420 := advance_search (n := 2240171073) (s := 4295052800) (p := 33) (r := 2) h2419
  have h2421 := power 72263583 134220400 31 2 3 (by decide +kernel)
  have h2422 := split_power (n := 72263583) (s := 134220400) (p := 31) (e := 1) (r := 3) h2420 h2421
  have h2423 := power 72263583 134220400 37 1 3 (by decide +kernel)
  have h2424 := scan 72263583 134220400 39 4 (by decide +kernel)
  have h2425 := split_prime (n := 72263583) (s := 134220400) (p := 37) (r := 3) (by decide) h2424 (fun _ => h2423)
  have h2426 := advance_search (n := 72263583) (s := 134220400) (p := 33) (r := 3) h2425
  have h2427 := split_prime (n := 72263583) (s := 134220400) (p := 31) (r := 3) (by decide) h2426 (fun _ => h2422)
  have h2428 := split_prime (n := 72263583) (s := 134220400) (p := 29) (r := 3) (by decide) h2427 (fun _ => h2416)
  have h2429 := advance_search (n := 72263583) (s := 134220400) (p := 25) (r := 3) h2428
  have h2430 := split_prime (n := 72263583) (s := 134220400) (p := 23) (r := 3) (by decide) h2429 (fun _ => h2411)
  have h2431 := advance_search (n := 72263583) (s := 134220400) (p := 21) (r := 3) h2430
  have h2432 := split_prime (n := 72263583) (s := 134220400) (p := 19) (r := 3) (by decide) h2431 (fun _ => h2410)
  have h2433 := power 250047 437200 17 3 4 (by decide +kernel)
  have h2434 := split_power (n := 250047) (s := 437200) (p := 17) (e := 2) (r := 4) h2432 h2433
  have h2435 := split_power (n := 250047) (s := 437200) (p := 17) (e := 1) (r := 4) h2370 h2434
  have h2436 := power 3168845631 6295680000 151 1 1 (by decide +kernel)
  have h2437 := power 3168845631 6295680000 157 1 1 (by decide +kernel)
  have h2438 := power 3168845631 6295680000 163 1 1 (by decide +kernel)
  have h2439 := power 3168845631 6295680000 167 1 1 (by decide +kernel)
  have h2440 := power 3168845631 6295680000 173 1 1 (by decide +kernel)
  have h2441 := power 3168845631 6295680000 179 1 1 (by decide +kernel)
  have h2442 := power 3168845631 6295680000 181 1 1 (by decide +kernel)
  have h2443 := power 3168845631 6295680000 191 1 1 (by decide +kernel)
  have h2444 := power 3168845631 6295680000 193 1 1 (by decide +kernel)
  have h2445 := power 3168845631 6295680000 197 1 1 (by decide +kernel)
  have h2446 := power 3168845631 6295680000 199 1 1 (by decide +kernel)
  have h2447 := scan 3168845631 6295680000 201 2 (by decide +kernel)
  have h2448 := split_prime (n := 3168845631) (s := 6295680000) (p := 199) (r := 1) (by decide) h2447 (fun _ => h2446)
  have h2449 := split_prime (n := 3168845631) (s := 6295680000) (p := 197) (r := 1) (by decide) h2448 (fun _ => h2445)
  have h2450 := advance_search (n := 3168845631) (s := 6295680000) (p := 195) (r := 1) h2449
  have h2451 := split_prime (n := 3168845631) (s := 6295680000) (p := 193) (r := 1) (by decide) h2450 (fun _ => h2444)
  have h2452 := split_prime (n := 3168845631) (s := 6295680000) (p := 191) (r := 1) (by decide) h2451 (fun _ => h2443)
  have h2453 := advance_search (n := 3168845631) (s := 6295680000) (p := 183) (r := 1) h2452
  have h2454 := split_prime (n := 3168845631) (s := 6295680000) (p := 181) (r := 1) (by decide) h2453 (fun _ => h2442)
  have h2455 := split_prime (n := 3168845631) (s := 6295680000) (p := 179) (r := 1) (by decide) h2454 (fun _ => h2441)
  have h2456 := advance_search (n := 3168845631) (s := 6295680000) (p := 175) (r := 1) h2455
  have h2457 := split_prime (n := 3168845631) (s := 6295680000) (p := 173) (r := 1) (by decide) h2456 (fun _ => h2440)
  have h2458 := advance_search (n := 3168845631) (s := 6295680000) (p := 169) (r := 1) h2457
  have h2459 := split_prime (n := 3168845631) (s := 6295680000) (p := 167) (r := 1) (by decide) h2458 (fun _ => h2439)
  have h2460 := advance_search (n := 3168845631) (s := 6295680000) (p := 165) (r := 1) h2459
  have h2461 := split_prime (n := 3168845631) (s := 6295680000) (p := 163) (r := 1) (by decide) h2460 (fun _ => h2438)
  have h2462 := advance_search (n := 3168845631) (s := 6295680000) (p := 159) (r := 1) h2461
  have h2463 := split_prime (n := 3168845631) (s := 6295680000) (p := 157) (r := 1) (by decide) h2462 (fun _ => h2437)
  have h2464 := advance_search (n := 3168845631) (s := 6295680000) (p := 153) (r := 1) h2463
  have h2465 := split_prime (n := 3168845631) (s := 6295680000) (p := 151) (r := 1) (by decide) h2464 (fun _ => h2436)
  have h2466 := split_jump (n := 3168845631) (s := 6295680000) (p := 31) (B := 149) (r := 1) (by decide) (by decide) h2465
  have h2467 := power 109270539 209856000 29 2 2 (by decide +kernel)
  have h2468 := split_power (n := 109270539) (s := 209856000) (p := 29) (e := 1) (r := 2) h2466 h2467
  have h2469 := power 3387386709 6715392000 127 1 1 (by decide +kernel)
  have h2470 := power 3387386709 6715392000 131 1 1 (by decide +kernel)
  have h2471 := power 3387386709 6715392000 137 1 1 (by decide +kernel)
  have h2472 := power 3387386709 6715392000 139 1 1 (by decide +kernel)
  have h2473 := power 3387386709 6715392000 149 1 1 (by decide +kernel)
  have h2474 := scan 3387386709 6715392000 151 2 (by decide +kernel)
  have h2475 := split_prime (n := 3387386709) (s := 6715392000) (p := 149) (r := 1) (by decide) h2474 (fun _ => h2473)
  have h2476 := advance_search (n := 3387386709) (s := 6715392000) (p := 141) (r := 1) h2475
  have h2477 := split_prime (n := 3387386709) (s := 6715392000) (p := 139) (r := 1) (by decide) h2476 (fun _ => h2472)
  have h2478 := split_prime (n := 3387386709) (s := 6715392000) (p := 137) (r := 1) (by decide) h2477 (fun _ => h2471)
  have h2479 := advance_search (n := 3387386709) (s := 6715392000) (p := 133) (r := 1) h2478
  have h2480 := split_prime (n := 3387386709) (s := 6715392000) (p := 131) (r := 1) (by decide) h2479 (fun _ => h2470)
  have h2481 := advance_search (n := 3387386709) (s := 6715392000) (p := 129) (r := 1) h2480
  have h2482 := split_prime (n := 3387386709) (s := 6715392000) (p := 127) (r := 1) (by decide) h2481 (fun _ => h2469)
  have h2483 := advance_search (n := 3387386709) (s := 6715392000) (p := 115) (r := 1) h2482
  have h2484 := split_jump (n := 3387386709) (s := 6715392000) (p := 33) (B := 113) (r := 1) (by decide) (by decide) h2483
  have h2485 := power 109270539 209856000 31 2 2 (by decide +kernel)
  have h2486 := split_power (n := 109270539) (s := 209856000) (p := 31) (e := 1) (r := 2) h2484 h2485
  have h2487 := power 109270539 209856000 37 1 2 (by decide +kernel)
  have h2488 := power 109270539 209856000 41 1 2 (by decide +kernel)
  have h2489 := scan 4698633177 9233664000 45 2 (by decide +kernel)
  have h2490 := power 109270539 209856000 43 2 2 (by decide +kernel)
  have h2491 := split_power (n := 109270539) (s := 209856000) (p := 43) (e := 1) (r := 2) h2489 h2490
  have h2492 := power 109270539 209856000 47 1 2 (by decide +kernel)
  have h2493 := scan 109270539 209856000 49 3 (by decide +kernel)
  have h2494 := split_prime (n := 109270539) (s := 209856000) (p := 47) (r := 2) (by decide) h2493 (fun _ => h2492)
  have h2495 := advance_search (n := 109270539) (s := 209856000) (p := 45) (r := 2) h2494
  have h2496 := split_prime (n := 109270539) (s := 209856000) (p := 43) (r := 2) (by decide) h2495 (fun _ => h2491)
  have h2497 := split_prime (n := 109270539) (s := 209856000) (p := 41) (r := 2) (by decide) h2496 (fun _ => h2488)
  have h2498 := advance_search (n := 109270539) (s := 209856000) (p := 39) (r := 2) h2497
  have h2499 := split_prime (n := 109270539) (s := 209856000) (p := 37) (r := 2) (by decide) h2498 (fun _ => h2487)
  have h2500 := advance_search (n := 109270539) (s := 209856000) (p := 33) (r := 2) h2499
  have h2501 := split_prime (n := 109270539) (s := 209856000) (p := 31) (r := 2) (by decide) h2500 (fun _ => h2486)
  have h2502 := split_prime (n := 109270539) (s := 209856000) (p := 29) (r := 2) (by decide) h2501 (fun _ => h2468)
  have h2503 := advance_search (n := 109270539) (s := 209856000) (p := 25) (r := 2) h2502
  have h2504 := power 4750893 8744000 23 2 3 (by decide +kernel)
  have h2505 := split_power (n := 4750893) (s := 8744000) (p := 23) (e := 1) (r := 3) h2503 h2504
  have h2506 := power 137775897 262320000 31 1 2 (by decide +kernel)
  have h2507 := power 137775897 262320000 37 1 2 (by decide +kernel)
  have h2508 := power 137775897 262320000 41 1 2 (by decide +kernel)
  have h2509 := power 137775897 262320000 43 1 2 (by decide +kernel)
  have h2510 := scan 137775897 262320000 45 3 (by decide +kernel)
  have h2511 := split_prime (n := 137775897) (s := 262320000) (p := 43) (r := 2) (by decide) h2510 (fun _ => h2509)
  have h2512 := split_prime (n := 137775897) (s := 262320000) (p := 41) (r := 2) (by decide) h2511 (fun _ => h2508)
  have h2513 := advance_search (n := 137775897) (s := 262320000) (p := 39) (r := 2) h2512
  have h2514 := split_prime (n := 137775897) (s := 262320000) (p := 37) (r := 2) (by decide) h2513 (fun _ => h2507)
  have h2515 := advance_search (n := 137775897) (s := 262320000) (p := 33) (r := 2) h2514
  have h2516 := split_prime (n := 137775897) (s := 262320000) (p := 31) (r := 2) (by decide) h2515 (fun _ => h2506)
  have h2517 := power 3995501013 7616024000 31 1 2 (by decide +kernel)
  have h2518 := scan 3995501013 7616024000 33 3 (by decide +kernel)
  have h2519 := split_prime (n := 3995501013) (s := 7616024000) (p := 31) (r := 2) (by decide) h2518 (fun _ => h2517)
  have h2520 := power 4750893 8744000 29 3 3 (by decide +kernel)
  have h2521 := split_power (n := 4750893) (s := 8744000) (p := 29) (e := 2) (r := 3) h2519 h2520
  have h2522 := split_power (n := 4750893) (s := 8744000) (p := 29) (e := 1) (r := 3) h2516 h2521
  have h2523 := power 147277683 279808000 37 1 2 (by decide +kernel)
  have h2524 := power 147277683 279808000 41 1 2 (by decide +kernel)
  have h2525 := scan 147277683 279808000 43 3 (by decide +kernel)
  have h2526 := split_prime (n := 147277683) (s := 279808000) (p := 41) (r := 2) (by decide) h2525 (fun _ => h2524)
  have h2527 := advance_search (n := 147277683) (s := 279808000) (p := 39) (r := 2) h2526
  have h2528 := split_prime (n := 147277683) (s := 279808000) (p := 37) (r := 2) (by decide) h2527 (fun _ => h2523)
  have h2529 := advance_search (n := 147277683) (s := 279808000) (p := 33) (r := 2) h2528
  have h2530 := power 4750893 8744000 31 2 3 (by decide +kernel)
  have h2531 := split_power (n := 4750893) (s := 8744000) (p := 31) (e := 1) (r := 3) h2529 h2530
  have h2532 := scan 4750893 8744000 33 4 (by decide +kernel)
  have h2533 := split_prime (n := 4750893) (s := 8744000) (p := 31) (r := 3) (by decide) h2532 (fun _ => h2531)
  have h2534 := split_prime (n := 4750893) (s := 8744000) (p := 29) (r := 3) (by decide) h2533 (fun _ => h2522)
  have h2535 := advance_search (n := 4750893) (s := 8744000) (p := 25) (r := 3) h2534
  have h2536 := split_prime (n := 4750893) (s := 8744000) (p := 23) (r := 3) (by decide) h2535 (fun _ => h2505)
  have h2537 := advance_search (n := 4750893) (s := 8744000) (p := 21) (r := 3) h2536
  have h2538 := power 90266967 166573200 23 1 3 (by decide +kernel)
  have h2539 := power 90266967 166573200 29 1 3 (by decide +kernel)
  have h2540 := power 90266967 166573200 31 1 3 (by decide +kernel)
  have h2541 := scan 90266967 166573200 33 4 (by decide +kernel)
  have h2542 := split_prime (n := 90266967) (s := 166573200) (p := 31) (r := 3) (by decide) h2541 (fun _ => h2540)
  have h2543 := split_prime (n := 90266967) (s := 166573200) (p := 29) (r := 3) (by decide) h2542 (fun _ => h2539)
  have h2544 := advance_search (n := 90266967) (s := 166573200) (p := 25) (r := 3) h2543
  have h2545 := split_prime (n := 90266967) (s := 166573200) (p := 23) (r := 3) (by decide) h2544 (fun _ => h2538)
  have h2546 := advance_search (n := 90266967) (s := 166573200) (p := 21) (r := 3) h2545
  have h2547 := power 1715072373 3165328000 23 1 3 (by decide +kernel)
  have h2548 := scan 1715072373 3165328000 25 4 (by decide +kernel)
  have h2549 := split_prime (n := 1715072373) (s := 3165328000) (p := 23) (r := 3) (by decide) h2548 (fun _ => h2547)
  have h2550 := advance_search (n := 1715072373) (s := 3165328000) (p := 21) (r := 3) h2549
  have h2551 := power 250047 437200 19 4 4 (by decide +kernel)
  have h2552 := split_power (n := 250047) (s := 437200) (p := 19) (e := 3) (r := 4) h2550 h2551
  have h2553 := split_power (n := 250047) (s := 437200) (p := 19) (e := 2) (r := 4) h2546 h2552
  have h2554 := split_power (n := 250047) (s := 437200) (p := 19) (e := 1) (r := 4) h2537 h2553
  have h2555 := scan 166781349 314784000 31 3 (by decide +kernel)
  have h2556 := power 5751081 10492800 29 2 3 (by decide +kernel)
  have h2557 := split_power (n := 5751081) (s := 10492800) (p := 29) (e := 1) (r := 3) h2555 h2556
  have h2558 := power 5751081 10492800 31 1 3 (by decide +kernel)
  have h2559 := scan 5751081 10492800 33 4 (by decide +kernel)
  have h2560 := split_prime (n := 5751081) (s := 10492800) (p := 31) (r := 3) (by decide) h2559 (fun _ => h2558)
  have h2561 := split_prime (n := 5751081) (s := 10492800) (p := 29) (r := 3) (by decide) h2560 (fun _ => h2557)
  have h2562 := advance_search (n := 5751081) (s := 10492800) (p := 25) (r := 3) h2561
  have h2563 := power 250047 437200 23 2 4 (by decide +kernel)
  have h2564 := split_power (n := 250047) (s := 437200) (p := 23) (e := 1) (r := 4) h2562 h2563
  have h2565 := scan 250047 437200 25 5 (by decide +kernel)
  have h2566 := split_prime (n := 250047) (s := 437200) (p := 23) (r := 4) (by decide) h2565 (fun _ => h2564)
  have h2567 := advance_search (n := 250047) (s := 437200) (p := 21) (r := 4) h2566
  have h2568 := split_prime (n := 250047) (s := 437200) (p := 19) (r := 4) (by decide) h2567 (fun _ => h2554)
  have h2569 := split_prime (n := 250047) (s := 437200) (p := 17) (r := 4) (by decide) h2568 (fun _ => h2435)
  have h2570 := advance_search (n := 250047) (s := 437200) (p := 15) (r := 4) h2569
  have h2571 := split_prime (n := 250047) (s := 437200) (p := 13) (r := 4) (by decide) h2570 (fun _ => h2369)
  have h2572 := split_prime (n := 250047) (s := 437200) (p := 11) (r := 4) (by decide) h2571 (fun _ => h2280)
  have h2573 := advance_search (n := 250047) (s := 437200) (p := 9) (r := 4) h2572
  have h2574 := power 19253619 36737916 23 1 3 (by decide +kernel)
  have h2575 := power 19253619 36737916 29 1 3 (by decide +kernel)
  have h2576 := power 596862189 1175613312 67 1 2 (by decide +kernel)
  have h2577 := power 596862189 1175613312 71 1 2 (by decide +kernel)
  have h2578 := power 596862189 1175613312 73 1 2 (by decide +kernel)
  have h2579 := power 596862189 1175613312 79 1 2 (by decide +kernel)
  have h2580 := power 596862189 1175613312 83 1 2 (by decide +kernel)
  have h2581 := power 596862189 1175613312 89 1 2 (by decide +kernel)
  have h2582 := power 596862189 1175613312 97 1 2 (by decide +kernel)
  have h2583 := power 596862189 1175613312 101 1 2 (by decide +kernel)
  have h2584 := power 596862189 1175613312 103 1 2 (by decide +kernel)
  have h2585 := power 596862189 1175613312 107 1 2 (by decide +kernel)
  have h2586 := power 596862189 1175613312 109 1 2 (by decide +kernel)
  have h2587 := power 596862189 1175613312 113 1 2 (by decide +kernel)
  have h2588 := power 596862189 1175613312 127 1 2 (by decide +kernel)
  have h2589 := power 596862189 1175613312 131 1 2 (by decide +kernel)
  have h2590 := power 596862189 1175613312 137 1 2 (by decide +kernel)
  have h2591 := scan 596862189 1175613312 139 3 (by decide +kernel)
  have h2592 := split_prime (n := 596862189) (s := 1175613312) (p := 137) (r := 2) (by decide) h2591 (fun _ => h2590)
  have h2593 := advance_search (n := 596862189) (s := 1175613312) (p := 133) (r := 2) h2592
  have h2594 := split_prime (n := 596862189) (s := 1175613312) (p := 131) (r := 2) (by decide) h2593 (fun _ => h2589)
  have h2595 := advance_search (n := 596862189) (s := 1175613312) (p := 129) (r := 2) h2594
  have h2596 := split_prime (n := 596862189) (s := 1175613312) (p := 127) (r := 2) (by decide) h2595 (fun _ => h2588)
  have h2597 := advance_search (n := 596862189) (s := 1175613312) (p := 115) (r := 2) h2596
  have h2598 := split_prime (n := 596862189) (s := 1175613312) (p := 113) (r := 2) (by decide) h2597 (fun _ => h2587)
  have h2599 := advance_search (n := 596862189) (s := 1175613312) (p := 111) (r := 2) h2598
  have h2600 := split_prime (n := 596862189) (s := 1175613312) (p := 109) (r := 2) (by decide) h2599 (fun _ => h2586)
  have h2601 := split_prime (n := 596862189) (s := 1175613312) (p := 107) (r := 2) (by decide) h2600 (fun _ => h2585)
  have h2602 := advance_search (n := 596862189) (s := 1175613312) (p := 105) (r := 2) h2601
  have h2603 := split_prime (n := 596862189) (s := 1175613312) (p := 103) (r := 2) (by decide) h2602 (fun _ => h2584)
  have h2604 := split_prime (n := 596862189) (s := 1175613312) (p := 101) (r := 2) (by decide) h2603 (fun _ => h2583)
  have h2605 := advance_search (n := 596862189) (s := 1175613312) (p := 99) (r := 2) h2604
  have h2606 := split_prime (n := 596862189) (s := 1175613312) (p := 97) (r := 2) (by decide) h2605 (fun _ => h2582)
  have h2607 := advance_search (n := 596862189) (s := 1175613312) (p := 91) (r := 2) h2606
  have h2608 := split_prime (n := 596862189) (s := 1175613312) (p := 89) (r := 2) (by decide) h2607 (fun _ => h2581)
  have h2609 := advance_search (n := 596862189) (s := 1175613312) (p := 85) (r := 2) h2608
  have h2610 := split_prime (n := 596862189) (s := 1175613312) (p := 83) (r := 2) (by decide) h2609 (fun _ => h2580)
  have h2611 := advance_search (n := 596862189) (s := 1175613312) (p := 81) (r := 2) h2610
  have h2612 := split_prime (n := 596862189) (s := 1175613312) (p := 79) (r := 2) (by decide) h2611 (fun _ => h2579)
  have h2613 := advance_search (n := 596862189) (s := 1175613312) (p := 75) (r := 2) h2612
  have h2614 := split_prime (n := 596862189) (s := 1175613312) (p := 73) (r := 2) (by decide) h2613 (fun _ => h2578)
  have h2615 := split_prime (n := 596862189) (s := 1175613312) (p := 71) (r := 2) (by decide) h2614 (fun _ => h2577)
  have h2616 := advance_search (n := 596862189) (s := 1175613312) (p := 69) (r := 2) h2615
  have h2617 := split_prime (n := 596862189) (s := 1175613312) (p := 67) (r := 2) (by decide) h2616 (fun _ => h2576)
  have h2618 := advance_search (n := 596862189) (s := 1175613312) (p := 65) (r := 2) h2617
  have h2619 := split_jump (n := 596862189) (s := 1175613312) (p := 33) (B := 63) (r := 2) (by decide) (by decide) h2618
  have h2620 := power 19253619 36737916 31 2 3 (by decide +kernel)
  have h2621 := split_power (n := 19253619) (s := 36737916) (p := 31) (e := 1) (r := 3) h2619 h2620
  have h2622 := power 712383903 1396040808 53 1 2 (by decide +kernel)
  have h2623 := power 712383903 1396040808 59 1 2 (by decide +kernel)
  have h2624 := power 712383903 1396040808 61 1 2 (by decide +kernel)
  have h2625 := power 712383903 1396040808 67 1 2 (by decide +kernel)
  have h2626 := power 712383903 1396040808 71 1 2 (by decide +kernel)
  have h2627 := power 712383903 1396040808 73 1 2 (by decide +kernel)
  have h2628 := power 712383903 1396040808 79 1 2 (by decide +kernel)
  have h2629 := scan 712383903 1396040808 81 3 (by decide +kernel)
  have h2630 := split_prime (n := 712383903) (s := 1396040808) (p := 79) (r := 2) (by decide) h2629 (fun _ => h2628)
  have h2631 := advance_search (n := 712383903) (s := 1396040808) (p := 75) (r := 2) h2630
  have h2632 := split_prime (n := 712383903) (s := 1396040808) (p := 73) (r := 2) (by decide) h2631 (fun _ => h2627)
  have h2633 := split_prime (n := 712383903) (s := 1396040808) (p := 71) (r := 2) (by decide) h2632 (fun _ => h2626)
  have h2634 := advance_search (n := 712383903) (s := 1396040808) (p := 69) (r := 2) h2633
  have h2635 := split_prime (n := 712383903) (s := 1396040808) (p := 67) (r := 2) (by decide) h2634 (fun _ => h2625)
  have h2636 := advance_search (n := 712383903) (s := 1396040808) (p := 63) (r := 2) h2635
  have h2637 := split_prime (n := 712383903) (s := 1396040808) (p := 61) (r := 2) (by decide) h2636 (fun _ => h2624)
  have h2638 := split_prime (n := 712383903) (s := 1396040808) (p := 59) (r := 2) (by decide) h2637 (fun _ => h2623)
  have h2639 := advance_search (n := 712383903) (s := 1396040808) (p := 55) (r := 2) h2638
  have h2640 := split_prime (n := 712383903) (s := 1396040808) (p := 53) (r := 2) (by decide) h2639 (fun _ => h2622)
  have h2641 := advance_search (n := 712383903) (s := 1396040808) (p := 49) (r := 2) h2640
  have h2642 := split_jump (n := 712383903) (s := 1396040808) (p := 39) (B := 47) (r := 2) (by decide) (by decide) h2641
  have h2643 := power 19253619 36737916 37 2 3 (by decide +kernel)
  have h2644 := split_power (n := 19253619) (s := 36737916) (p := 37) (e := 1) (r := 3) h2642 h2643
  have h2645 := scan 19253619 36737916 39 4 (by decide +kernel)
  have h2646 := split_prime (n := 19253619) (s := 36737916) (p := 37) (r := 3) (by decide) h2645 (fun _ => h2644)
  have h2647 := advance_search (n := 19253619) (s := 36737916) (p := 33) (r := 3) h2646
  have h2648 := split_prime (n := 19253619) (s := 36737916) (p := 31) (r := 3) (by decide) h2647 (fun _ => h2621)
  have h2649 := split_prime (n := 19253619) (s := 36737916) (p := 29) (r := 3) (by decide) h2648 (fun _ => h2575)
  have h2650 := advance_search (n := 19253619) (s := 36737916) (p := 25) (r := 3) h2649
  have h2651 := split_prime (n := 19253619) (s := 36737916) (p := 23) (r := 3) (by decide) h2650 (fun _ => h2574)
  have h2652 := advance_search (n := 19253619) (s := 36737916) (p := 21) (r := 3) h2651
  have h2653 := split_jump (n := 19253619) (s := 36737916) (p := 13) (B := 19) (r := 3) (by decide) (by decide) h2652
  have h2654 := power 1750329 3061493 11 2 4 (by decide +kernel)
  have h2655 := split_power (n := 1750329) (s := 3061493) (p := 11) (e := 1) (r := 4) h2653 h2654
  have h2656 := scan 22754277 42860902 15 4 (by decide +kernel)
  have h2657 := power 295805601 560253219 19 1 3 (by decide +kernel)
  have h2658 := power 295805601 560253219 23 1 3 (by decide +kernel)
  have h2659 := power 295805601 560253219 29 1 3 (by decide +kernel)
  have h2660 := power 295805601 560253219 31 1 3 (by decide +kernel)
  have h2661 := power 295805601 560253219 37 1 3 (by decide +kernel)
  have h2662 := power 295805601 560253219 41 1 3 (by decide +kernel)
  have h2663 := power 295805601 560253219 43 1 3 (by decide +kernel)
  have h2664 := scan 295805601 560253219 45 4 (by decide +kernel)
  have h2665 := split_prime (n := 295805601) (s := 560253219) (p := 43) (r := 3) (by decide) h2664 (fun _ => h2663)
  have h2666 := split_prime (n := 295805601) (s := 560253219) (p := 41) (r := 3) (by decide) h2665 (fun _ => h2662)
  have h2667 := advance_search (n := 295805601) (s := 560253219) (p := 39) (r := 3) h2666
  have h2668 := split_prime (n := 295805601) (s := 560253219) (p := 37) (r := 3) (by decide) h2667 (fun _ => h2661)
  have h2669 := advance_search (n := 295805601) (s := 560253219) (p := 33) (r := 3) h2668
  have h2670 := split_prime (n := 295805601) (s := 560253219) (p := 31) (r := 3) (by decide) h2669 (fun _ => h2660)
  have h2671 := split_prime (n := 295805601) (s := 560253219) (p := 29) (r := 3) (by decide) h2670 (fun _ => h2659)
  have h2672 := advance_search (n := 295805601) (s := 560253219) (p := 25) (r := 3) h2671
  have h2673 := split_prime (n := 295805601) (s := 560253219) (p := 23) (r := 3) (by decide) h2672 (fun _ => h2658)
  have h2674 := advance_search (n := 295805601) (s := 560253219) (p := 21) (r := 3) h2673
  have h2675 := split_prime (n := 295805601) (s := 560253219) (p := 19) (r := 3) (by decide) h2674 (fun _ => h2657)
  have h2676 := split_jump (n := 295805601) (s := 560253219) (p := 15) (B := 17) (r := 3) (by decide) (by decide) h2675
  have h2677 := power 1750329 3061493 13 3 4 (by decide +kernel)
  have h2678 := split_power (n := 1750329) (s := 3061493) (p := 13) (e := 2) (r := 4) h2676 h2677
  have h2679 := split_power (n := 1750329) (s := 3061493) (p := 13) (e := 1) (r := 4) h2656 h2678
  have h2680 := scan 29755593 55106874 19 4 (by decide +kernel)
  have h2681 := power 505845081 939878351 19 1 3 (by decide +kernel)
  have h2682 := power 505845081 939878351 23 1 3 (by decide +kernel)
  have h2683 := power 505845081 939878351 29 1 3 (by decide +kernel)
  have h2684 := power 505845081 939878351 31 1 3 (by decide +kernel)
  have h2685 := scan 505845081 939878351 33 4 (by decide +kernel)
  have h2686 := split_prime (n := 505845081) (s := 939878351) (p := 31) (r := 3) (by decide) h2685 (fun _ => h2684)
  have h2687 := split_prime (n := 505845081) (s := 939878351) (p := 29) (r := 3) (by decide) h2686 (fun _ => h2683)
  have h2688 := advance_search (n := 505845081) (s := 939878351) (p := 25) (r := 3) h2687
  have h2689 := split_prime (n := 505845081) (s := 939878351) (p := 23) (r := 3) (by decide) h2688 (fun _ => h2682)
  have h2690 := advance_search (n := 505845081) (s := 939878351) (p := 21) (r := 3) h2689
  have h2691 := split_prime (n := 505845081) (s := 939878351) (p := 19) (r := 3) (by decide) h2690 (fun _ => h2681)
  have h2692 := power 1750329 3061493 17 3 4 (by decide +kernel)
  have h2693 := split_power (n := 1750329) (s := 3061493) (p := 17) (e := 2) (r := 4) h2691 h2692
  have h2694 := split_power (n := 1750329) (s := 3061493) (p := 17) (e := 1) (r := 4) h2680 h2693
  have h2695 := power 764893773 1469516640 29 1 2 (by decide +kernel)
  have h2696 := scan 23711706963 47024532480 33 2 (by decide +kernel)
  have h2697 := power 764893773 1469516640 31 2 2 (by decide +kernel)
  have h2698 := split_power (n := 764893773) (s := 1469516640) (p := 31) (e := 1) (r := 2) h2696 h2697
  have h2699 := power 764893773 1469516640 37 1 2 (by decide +kernel)
  have h2700 := power 764893773 1469516640 41 1 2 (by decide +kernel)
  have h2701 := power 764893773 1469516640 43 1 2 (by decide +kernel)
  have h2702 := power 764893773 1469516640 47 1 2 (by decide +kernel)
  have h2703 := scan 764893773 1469516640 49 3 (by decide +kernel)
  have h2704 := split_prime (n := 764893773) (s := 1469516640) (p := 47) (r := 2) (by decide) h2703 (fun _ => h2702)
  have h2705 := advance_search (n := 764893773) (s := 1469516640) (p := 45) (r := 2) h2704
  have h2706 := split_prime (n := 764893773) (s := 1469516640) (p := 43) (r := 2) (by decide) h2705 (fun _ => h2701)
  have h2707 := split_prime (n := 764893773) (s := 1469516640) (p := 41) (r := 2) (by decide) h2706 (fun _ => h2700)
  have h2708 := advance_search (n := 764893773) (s := 1469516640) (p := 39) (r := 2) h2707
  have h2709 := split_prime (n := 764893773) (s := 1469516640) (p := 37) (r := 2) (by decide) h2708 (fun _ => h2699)
  have h2710 := advance_search (n := 764893773) (s := 1469516640) (p := 33) (r := 2) h2709
  have h2711 := split_prime (n := 764893773) (s := 1469516640) (p := 31) (r := 2) (by decide) h2710 (fun _ => h2698)
  have h2712 := split_prime (n := 764893773) (s := 1469516640) (p := 29) (r := 2) (by decide) h2711 (fun _ => h2695)
  have h2713 := advance_search (n := 764893773) (s := 1469516640) (p := 25) (r := 2) h2712
  have h2714 := power 33256251 61229860 23 2 3 (by decide +kernel)
  have h2715 := split_power (n := 33256251) (s := 61229860) (p := 23) (e := 1) (r := 3) h2713 h2714
  have h2716 := power 964431279 1836895800 31 1 2 (by decide +kernel)
  have h2717 := power 964431279 1836895800 37 1 2 (by decide +kernel)
  have h2718 := power 964431279 1836895800 41 1 2 (by decide +kernel)
  have h2719 := scan 964431279 1836895800 43 3 (by decide +kernel)
  have h2720 := split_prime (n := 964431279) (s := 1836895800) (p := 41) (r := 2) (by decide) h2719 (fun _ => h2718)
  have h2721 := advance_search (n := 964431279) (s := 1836895800) (p := 39) (r := 2) h2720
  have h2722 := split_prime (n := 964431279) (s := 1836895800) (p := 37) (r := 2) (by decide) h2721 (fun _ => h2717)
  have h2723 := advance_search (n := 964431279) (s := 1836895800) (p := 33) (r := 2) h2722
  have h2724 := split_prime (n := 964431279) (s := 1836895800) (p := 31) (r := 2) (by decide) h2723 (fun _ => h2716)
  have h2725 := power 33256251 61229860 29 2 3 (by decide +kernel)
  have h2726 := split_power (n := 33256251) (s := 61229860) (p := 29) (e := 1) (r := 3) h2724 h2725
  have h2727 := scan 1030943781 1959355520 33 3 (by decide +kernel)
  have h2728 := power 33256251 61229860 31 2 3 (by decide +kernel)
  have h2729 := split_power (n := 33256251) (s := 61229860) (p := 31) (e := 1) (r := 3) h2727 h2728
  have h2730 := scan 33256251 61229860 33 4 (by decide +kernel)
  have h2731 := split_prime (n := 33256251) (s := 61229860) (p := 31) (r := 3) (by decide) h2730 (fun _ => h2729)
  have h2732 := split_prime (n := 33256251) (s := 61229860) (p := 29) (r := 3) (by decide) h2731 (fun _ => h2726)
  have h2733 := advance_search (n := 33256251) (s := 61229860) (p := 25) (r := 3) h2732
  have h2734 := split_prime (n := 33256251) (s := 61229860) (p := 23) (r := 3) (by decide) h2733 (fun _ => h2715)
  have h2735 := advance_search (n := 33256251) (s := 61229860) (p := 21) (r := 3) h2734
  have h2736 := power 631868769 1166428833 23 1 3 (by decide +kernel)
  have h2737 := scan 631868769 1166428833 25 4 (by decide +kernel)
  have h2738 := split_prime (n := 631868769) (s := 1166428833) (p := 23) (r := 3) (by decide) h2737 (fun _ => h2736)
  have h2739 := advance_search (n := 631868769) (s := 1166428833) (p := 21) (r := 3) h2738
  have h2740 := power 1750329 3061493 19 3 4 (by decide +kernel)
  have h2741 := split_power (n := 1750329) (s := 3061493) (p := 19) (e := 2) (r := 4) h2739 h2740
  have h2742 := split_power (n := 1750329) (s := 3061493) (p := 19) (e := 1) (r := 4) h2735 h2741
  have h2743 := scan 1167469443 2204274960 31 3 (by decide +kernel)
  have h2744 := power 40257567 73475832 29 2 3 (by decide +kernel)
  have h2745 := split_power (n := 40257567) (s := 73475832) (p := 29) (e := 1) (r := 3) h2743 h2744
  have h2746 := scan 40257567 73475832 31 4 (by decide +kernel)
  have h2747 := split_prime (n := 40257567) (s := 73475832) (p := 29) (r := 3) (by decide) h2746 (fun _ => h2745)
  have h2748 := advance_search (n := 40257567) (s := 73475832) (p := 25) (r := 3) h2747
  have h2749 := power 1750329 3061493 23 2 4 (by decide +kernel)
  have h2750 := split_power (n := 1750329) (s := 3061493) (p := 23) (e := 1) (r := 4) h2748 h2749
  have h2751 := scan 1750329 3061493 25 5 (by decide +kernel)
  have h2752 := split_prime (n := 1750329) (s := 3061493) (p := 23) (r := 4) (by decide) h2751 (fun _ => h2750)
  have h2753 := advance_search (n := 1750329) (s := 3061493) (p := 21) (r := 4) h2752
  have h2754 := split_prime (n := 1750329) (s := 3061493) (p := 19) (r := 4) (by decide) h2753 (fun _ => h2742)
  have h2755 := split_prime (n := 1750329) (s := 3061493) (p := 17) (r := 4) (by decide) h2754 (fun _ => h2694)
  have h2756 := advance_search (n := 1750329) (s := 3061493) (p := 15) (r := 4) h2755
  have h2757 := split_prime (n := 1750329) (s := 3061493) (p := 13) (r := 4) (by decide) h2756 (fun _ => h2679)
  have h2758 := split_prime (n := 1750329) (s := 3061493) (p := 11) (r := 4) (by decide) h2757 (fun _ => h2655)
  have h2759 := advance_search (n := 1750329) (s := 3061493) (p := 9) (r := 4) h2758
  have h2760 := scan 12252303 21431544 9 5 (by decide +kernel)
  have h2761 := power 85766121 150021901 11 1 4 (by decide +kernel)
  have h2762 := power 85766121 150021901 13 1 4 (by decide +kernel)
  have h2763 := power 85766121 150021901 17 1 4 (by decide +kernel)
  have h2764 := power 85766121 150021901 19 1 4 (by decide +kernel)
  have h2765 := scan 85766121 150021901 21 5 (by decide +kernel)
  have h2766 := split_prime (n := 85766121) (s := 150021901) (p := 19) (r := 4) (by decide) h2765 (fun _ => h2764)
  have h2767 := split_prime (n := 85766121) (s := 150021901) (p := 17) (r := 4) (by decide) h2766 (fun _ => h2763)
  have h2768 := advance_search (n := 85766121) (s := 150021901) (p := 15) (r := 4) h2767
  have h2769 := split_prime (n := 85766121) (s := 150021901) (p := 13) (r := 4) (by decide) h2768 (fun _ => h2762)
  have h2770 := split_prime (n := 85766121) (s := 150021901) (p := 11) (r := 4) (by decide) h2769 (fun _ => h2761)
  have h2771 := advance_search (n := 85766121) (s := 150021901) (p := 9) (r := 4) h2770
  have h2772 := power 729 1093 7 7 5 (by decide +kernel)
  have h2773 := split_power (n := 729) (s := 1093) (p := 7) (e := 6) (r := 5) h2771 h2772
  have h2774 := split_power (n := 729) (s := 1093) (p := 7) (e := 5) (r := 5) h2760 h2773
  have h2775 := split_power (n := 729) (s := 1093) (p := 7) (e := 4) (r := 5) h2759 h2774
  have h2776 := split_power (n := 729) (s := 1093) (p := 7) (e := 3) (r := 5) h2573 h2775
  have h2777 := split_power (n := 729) (s := 1093) (p := 7) (e := 2) (r := 5) h2140 h2776
  have h2778 := split_power (n := 729) (s := 1093) (p := 7) (e := 1) (r := 5) h2056 h2777
  have h2779 := scan 1772199 3305232 19 3 (by decide +kernel)
  have h2780 := power 30127383 56372568 19 1 2 (by decide +kernel)
  have h2781 := scan 30127383 56372568 21 3 (by decide +kernel)
  have h2782 := split_prime (n := 30127383) (s := 56372568) (p := 19) (r := 2) (by decide) h2781 (fun _ => h2780)
  have h2783 := power 104247 183624 17 3 3 (by decide +kernel)
  have h2784 := split_power (n := 104247) (s := 183624) (p := 17) (e := 2) (r := 3) h2782 h2783
  have h2785 := split_power (n := 104247) (s := 183624) (p := 17) (e := 1) (r := 3) h2779 h2784
  have h2786 := scan 45555939 88139520 25 2 (by decide +kernel)
  have h2787 := power 1980693 3672480 23 2 2 (by decide +kernel)
  have h2788 := split_power (n := 1980693) (s := 3672480) (p := 23) (e := 1) (r := 2) h2786 h2787
  have h2789 := scan 1980693 3672480 25 3 (by decide +kernel)
  have h2790 := split_prime (n := 1980693) (s := 3672480) (p := 23) (r := 2) (by decide) h2789 (fun _ => h2788)
  have h2791 := advance_search (n := 1980693) (s := 3672480) (p := 21) (r := 2) h2790
  have h2792 := scan 37633167 69960744 21 3 (by decide +kernel)
  have h2793 := scan 715030173 1329437760 21 3 (by decide +kernel)
  have h2794 := power 104247 183624 19 4 3 (by decide +kernel)
  have h2795 := split_power (n := 104247) (s := 183624) (p := 19) (e := 3) (r := 3) h2793 h2794
  have h2796 := split_power (n := 104247) (s := 183624) (p := 19) (e := 2) (r := 3) h2792 h2795
  have h2797 := split_power (n := 104247) (s := 183624) (p := 19) (e := 1) (r := 3) h2791 h2796
  have h2798 := scan 104247 183624 21 4 (by decide +kernel)
  have h2799 := split_prime (n := 104247) (s := 183624) (p := 19) (r := 3) (by decide) h2798 (fun _ => h2797)
  have h2800 := split_prime (n := 104247) (s := 183624) (p := 17) (r := 3) (by decide) h2799 (fun _ => h2785)
  have h2801 := advance_search (n := 104247) (s := 183624) (p := 15) (r := 3) h2800
  have h2802 := scan 1355211 2400228 15 4 (by decide +kernel)
  have h2803 := power 17617743 31216080 17 1 3 (by decide +kernel)
  have h2804 := power 334737117 624321600 23 1 2 (by decide +kernel)
  have h2805 := scan 334737117 624321600 25 3 (by decide +kernel)
  have h2806 := split_prime (n := 334737117) (s := 624321600) (p := 23) (r := 2) (by decide) h2805 (fun _ => h2804)
  have h2807 := advance_search (n := 334737117) (s := 624321600) (p := 21) (r := 2) h2806
  have h2808 := power 17617743 31216080 19 2 3 (by decide +kernel)
  have h2809 := split_power (n := 17617743) (s := 31216080) (p := 19) (e := 1) (r := 3) h2807 h2808
  have h2810 := scan 17617743 31216080 21 4 (by decide +kernel)
  have h2811 := split_prime (n := 17617743) (s := 31216080) (p := 19) (r := 3) (by decide) h2810 (fun _ => h2809)
  have h2812 := split_prime (n := 17617743) (s := 31216080) (p := 17) (r := 3) (by decide) h2811 (fun _ => h2803)
  have h2813 := advance_search (n := 17617743) (s := 31216080) (p := 15) (r := 3) h2812
  have h2814 := power 229030659 405822156 17 1 3 (by decide +kernel)
  have h2815 := power 229030659 405822156 19 1 3 (by decide +kernel)
  have h2816 := scan 229030659 405822156 21 4 (by decide +kernel)
  have h2817 := split_prime (n := 229030659) (s := 405822156) (p := 19) (r := 3) (by decide) h2816 (fun _ => h2815)
  have h2818 := split_prime (n := 229030659) (s := 405822156) (p := 17) (r := 3) (by decide) h2817 (fun _ => h2814)
  have h2819 := advance_search (n := 229030659) (s := 405822156) (p := 15) (r := 3) h2818
  have h2820 := power 8019 13116 13 5 4 (by decide +kernel)
  have h2821 := split_power (n := 8019) (s := 13116) (p := 13) (e := 4) (r := 4) h2819 h2820
  have h2822 := split_power (n := 8019) (s := 13116) (p := 13) (e := 3) (r := 4) h2813 h2821
  have h2823 := split_power (n := 8019) (s := 13116) (p := 13) (e := 2) (r := 4) h2802 h2822
  have h2824 := split_power (n := 8019) (s := 13116) (p := 13) (e := 1) (r := 4) h2801 h2823
  have h2825 := scan 8019 13116 15 5 (by decide +kernel)
  have h2826 := split_prime (n := 8019) (s := 13116) (p := 13) (r := 4) (by decide) h2825 (fun _ => h2824)
  have h2827 := scan 19494189 36632988 19 3 (by decide +kernel)
  have h2828 := power 331401213 624795962 19 1 2 (by decide +kernel)
  have h2829 := power 331401213 624795962 23 1 2 (by decide +kernel)
  have h2830 := power 331401213 624795962 29 1 2 (by decide +kernel)
  have h2831 := power 331401213 624795962 31 1 2 (by decide +kernel)
  have h2832 := scan 331401213 624795962 33 3 (by decide +kernel)
  have h2833 := split_prime (n := 331401213) (s := 624795962) (p := 31) (r := 2) (by decide) h2832 (fun _ => h2831)
  have h2834 := split_prime (n := 331401213) (s := 624795962) (p := 29) (r := 2) (by decide) h2833 (fun _ => h2830)
  have h2835 := advance_search (n := 331401213) (s := 624795962) (p := 25) (r := 2) h2834
  have h2836 := split_prime (n := 331401213) (s := 624795962) (p := 23) (r := 2) (by decide) h2835 (fun _ => h2829)
  have h2837 := advance_search (n := 331401213) (s := 624795962) (p := 21) (r := 2) h2836
  have h2838 := split_prime (n := 331401213) (s := 624795962) (p := 19) (r := 2) (by decide) h2837 (fun _ => h2828)
  have h2839 := power 1146717 2035166 17 3 3 (by decide +kernel)
  have h2840 := split_power (n := 1146717) (s := 2035166) (p := 17) (e := 2) (r := 3) h2838 h2839
  have h2841 := split_power (n := 1146717) (s := 2035166) (p := 17) (e := 1) (r := 3) h2827 h2840
  have h2842 := power 1146717 2035166 19 1 3 (by decide +kernel)
  have h2843 := scan 26374491 48843984 25 3 (by decide +kernel)
  have h2844 := scan 606613293 1125446798 25 3 (by decide +kernel)
  have h2845 := power 1146717 2035166 23 3 3 (by decide +kernel)
  have h2846 := split_power (n := 1146717) (s := 2035166) (p := 23) (e := 2) (r := 3) h2844 h2845
  have h2847 := split_power (n := 1146717) (s := 2035166) (p := 23) (e := 1) (r := 3) h2843 h2846
  have h2848 := scan 1146717 2035166 25 4 (by decide +kernel)
  have h2849 := split_prime (n := 1146717) (s := 2035166) (p := 23) (r := 3) (by decide) h2848 (fun _ => h2847)
  have h2850 := advance_search (n := 1146717) (s := 2035166) (p := 21) (r := 3) h2849
  have h2851 := split_prime (n := 1146717) (s := 2035166) (p := 19) (r := 3) (by decide) h2850 (fun _ => h2842)
  have h2852 := split_prime (n := 1146717) (s := 2035166) (p := 17) (r := 3) (by decide) h2851 (fun _ => h2841)
  have h2853 := advance_search (n := 1146717) (s := 2035166) (p := 15) (r := 3) h2852
  have h2854 := power 14907321 26602527 17 1 3 (by decide +kernel)
  have h2855 := scan 14907321 26602527 19 4 (by decide +kernel)
  have h2856 := split_prime (n := 14907321) (s := 26602527) (p := 17) (r := 3) (by decide) h2855 (fun _ => h2854)
  have h2857 := advance_search (n := 14907321) (s := 26602527) (p := 15) (r := 3) h2856
  have h2858 := power 193795173 345978220 17 1 3 (by decide +kernel)
  have h2859 := power 193795173 345978220 19 1 3 (by decide +kernel)
  have h2860 := power 193795173 345978220 23 1 3 (by decide +kernel)
  have h2861 := scan 193795173 345978220 25 4 (by decide +kernel)
  have h2862 := split_prime (n := 193795173) (s := 345978220) (p := 23) (r := 3) (by decide) h2861 (fun _ => h2860)
  have h2863 := advance_search (n := 193795173) (s := 345978220) (p := 21) (r := 3) h2862
  have h2864 := split_prime (n := 193795173) (s := 345978220) (p := 19) (r := 3) (by decide) h2863 (fun _ => h2859)
  have h2865 := split_prime (n := 193795173) (s := 345978220) (p := 17) (r := 3) (by decide) h2864 (fun _ => h2858)
  have h2866 := advance_search (n := 193795173) (s := 345978220) (p := 15) (r := 3) h2865
  have h2867 := power 88209 145369 13 4 4 (by decide +kernel)
  have h2868 := split_power (n := 88209) (s := 145369) (p := 13) (e := 3) (r := 4) h2866 h2867
  have h2869 := split_power (n := 88209) (s := 145369) (p := 13) (e := 2) (r := 4) h2857 h2868
  have h2870 := split_power (n := 88209) (s := 145369) (p := 13) (e := 1) (r := 4) h2853 h2869
  have h2871 := scan 88209 145369 15 5 (by decide +kernel)
  have h2872 := split_prime (n := 88209) (s := 145369) (p := 13) (r := 4) (by decide) h2871 (fun _ => h2870)
  have h2873 := power 12613887 22402128 17 1 3 (by decide +kernel)
  have h2874 := power 239663853 448042560 23 1 2 (by decide +kernel)
  have h2875 := scan 239663853 448042560 25 3 (by decide +kernel)
  have h2876 := split_prime (n := 239663853) (s := 448042560) (p := 23) (r := 2) (by decide) h2875 (fun _ => h2874)
  have h2877 := advance_search (n := 239663853) (s := 448042560) (p := 21) (r := 2) h2876
  have h2878 := power 12613887 22402128 19 2 3 (by decide +kernel)
  have h2879 := split_power (n := 12613887) (s := 22402128) (p := 19) (e := 1) (r := 3) h2877 h2878
  have h2880 := scan 12613887 22402128 21 4 (by decide +kernel)
  have h2881 := split_prime (n := 12613887) (s := 22402128) (p := 19) (r := 3) (by decide) h2880 (fun _ => h2879)
  have h2882 := split_prime (n := 12613887) (s := 22402128) (p := 17) (r := 3) (by decide) h2881 (fun _ => h2873)
  have h2883 := advance_search (n := 12613887) (s := 22402128) (p := 15) (r := 3) h2882
  have h2884 := scan 163980531 292827816 15 4 (by decide +kernel)
  have h2885 := power 970299 1600152 13 3 4 (by decide +kernel)
  have h2886 := split_power (n := 970299) (s := 1600152) (p := 13) (e := 2) (r := 4) h2884 h2885
  have h2887 := split_power (n := 970299) (s := 1600152) (p := 13) (e := 1) (r := 4) h2883 h2886
  have h2888 := scan 970299 1600152 15 5 (by decide +kernel)
  have h2889 := split_prime (n := 970299) (s := 1600152) (p := 13) (r := 4) (by decide) h2888 (fun _ => h2887)
  have h2890 := power 138752757 246438710 17 1 3 (by decide +kernel)
  have h2891 := power 2636302383 4928774200 23 1 2 (by decide +kernel)
  have h2892 := scan 2636302383 4928774200 25 3 (by decide +kernel)
  have h2893 := split_prime (n := 2636302383) (s := 4928774200) (p := 23) (r := 2) (by decide) h2892 (fun _ => h2891)
  have h2894 := advance_search (n := 2636302383) (s := 4928774200) (p := 21) (r := 2) h2893
  have h2895 := power 138752757 246438710 19 2 3 (by decide +kernel)
  have h2896 := split_power (n := 138752757) (s := 246438710) (p := 19) (e := 1) (r := 3) h2894 h2895
  have h2897 := scan 138752757 246438710 21 4 (by decide +kernel)
  have h2898 := split_prime (n := 138752757) (s := 246438710) (p := 19) (r := 3) (by decide) h2897 (fun _ => h2896)
  have h2899 := split_prime (n := 138752757) (s := 246438710) (p := 17) (r := 3) (by decide) h2898 (fun _ => h2890)
  have h2900 := advance_search (n := 138752757) (s := 246438710) (p := 15) (r := 3) h2899
  have h2901 := scan 1803785841 3221305995 15 4 (by decide +kernel)
  have h2902 := power 10673289 17602765 13 3 4 (by decide +kernel)
  have h2903 := split_power (n := 10673289) (s := 17602765) (p := 13) (e := 2) (r := 4) h2901 h2902
  have h2904 := split_power (n := 10673289) (s := 17602765) (p := 13) (e := 1) (r := 4) h2900 h2903
  have h2905 := scan 10673289 17602765 15 5 (by decide +kernel)
  have h2906 := split_prime (n := 10673289) (s := 17602765) (p := 13) (r := 4) (by decide) h2905 (fun _ => h2904)
  have h2907 := power 729 1093 11 5 5 (by decide +kernel)
  have h2908 := split_power (n := 729) (s := 1093) (p := 11) (e := 4) (r := 5) h2906 h2907
  have h2909 := split_power (n := 729) (s := 1093) (p := 11) (e := 3) (r := 5) h2889 h2908
  have h2910 := split_power (n := 729) (s := 1093) (p := 11) (e := 2) (r := 5) h2872 h2909
  have h2911 := split_power (n := 729) (s := 1093) (p := 11) (e := 1) (r := 5) h2826 h2910
  have h2912 := scan 9477 15302 15 5 (by decide +kernel)
  have h2913 := power 729 1093 13 2 5 (by decide +kernel)
  have h2914 := split_power (n := 729) (s := 1093) (p := 13) (e := 1) (r := 5) h2912 h2913
  have h2915 := scan 729 1093 15 6 (by decide +kernel)
  have h2916 := split_prime (n := 729) (s := 1093) (p := 13) (r := 5) (by decide) h2915 (fun _ => h2914)
  have h2917 := split_prime (n := 729) (s := 1093) (p := 11) (r := 5) (by decide) h2916 (fun _ => h2911)
  have h2918 := advance_search (n := 729) (s := 1093) (p := 9) (r := 5) h2917
  have h2919 := split_prime (n := 729) (s := 1093) (p := 7) (r := 5) (by decide) h2918 (fun _ => h2778)
  exact h2919

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  apply prefixTinyImpossible (allowed := fun n => n = 8) _ value (by decide) noFive
    base prime coprime largest (by omega) odd many count deficiency primeEq bound positive noSubset small
  intro r lo hi hr
  have range : r = 6 := by omega
  rcases range with rfl
  · exact length6
