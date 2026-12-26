import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1

/-!
With ten distinct primes and 3-adic valuation four, the base has eight
prime powers after 3. The excess is divisible by the common divisor of
each partial product and its divisor sum. Close a branch once every such
positive multiple below 147 is a subset sum of divisors already present.

Adapted the coordinates, residue test and soundness lemmas of Maurizio
Parton with Codex (building on #15985) and the faster evaluator of
@eljot1994 with Claude Code in #357250. The partitions here are for the
ten-prime case and are checked directly, without a certificate decoder.
-/

namespace OddWeirdFourTenSearchCoordinates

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


end OddWeirdFourTenSearchCoordinates

namespace OddWeirdFourTenSearchCoordinates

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

end OddWeirdFourTenSearchCoordinates


/-
Tail bounds of the search calculus used by the certificate checker.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

Adapted from the verified Core module of the original search (itself extending H4,
PR #149992). This file uses it for `Search (3^4*7^1) (powerSum 3 4*powerSum 7 1) 9 5`.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdFourTenSearchCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdFourTenSearchCoordinates

namespace OddWeirdFourTenSearchCoordinates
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

end OddWeirdFourTenSearchCoordinates

namespace OddWeirdFourTenSearchCoordinates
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

end OddWeirdFourTenSearchCoordinates






namespace OddWeirdFourTenSearchIntervals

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


end OddWeirdFourTenSearchIntervals

namespace OddWeirdFourTenSearchResidues

open OddWeirdFourTenSearchIntervals Finset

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

end OddWeirdFourTenSearchResidues


namespace OddWeirdFourTenSearchTerminal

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

end OddWeirdFourTenSearchTerminal

namespace OddWeirdFourTenSearchArithmetic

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

end OddWeirdFourTenSearchArithmetic

namespace OddWeirdFourTenSearchFloors

open OddWeirdFourTenSearchCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdFourTenSearchArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdFourTenSearchArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdFourTenSearchFloors

namespace OddWeirdFourTenSearchFloors

open OddWeirdFourTenSearchCoordinates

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

end OddWeirdFourTenSearchFloors

namespace OddWeirdFourTenSearchFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdFourTenSearchArithmetic.primeTest p = true := by
  change (if OddWeirdFourTenSearchArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdFourTenSearchArithmetic.primeTest p = true
  by_cases test : OddWeirdFourTenSearchArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdFourTenSearchArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdFourTenSearchArithmetic.primeTest_true]
  · exact OddWeirdFourTenSearchArithmetic.primeTest_true p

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

end OddWeirdFourTenSearchFloors

namespace OddWeirdFourTenSearchArithmetic

open OddWeirdFourTenSearchCoordinates OddWeirdFourTenSearchFloors Finset

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*OddWeirdFourTenSearchTerminal.powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdFourTenSearchTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdFourTenSearchTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdFourTenSearchTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdFourTenSearchTerminal.powerSum q e := by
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

private theorem close_common {a b n s p r : ℕ} (check : OddWeirdFourTenSearchResidues.closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*OddWeirdFourTenSearchTerminal.powerSum q e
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
  exact candidate.1 (OddWeirdFourTenSearchResidues.closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : OddWeirdFourTenSearchResidues.closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : OddWeirdFourTenSearchResidues.closed n s=true) : Power n s p e r := by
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdFourTenSearchTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdFourTenSearchTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdFourTenSearchTerminal.checkTerminal_sound check current.2.1 current.2.2.1.le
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
  OddWeirdFourTenSearchResidues.closed n s || OddWeirdFourTenSearchTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdFourTenSearchTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdFourTenSearchTerminal.lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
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


private def bisectOdd (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => start+2*lo
  | fuel+1, lo, hi =>
      if lo+1 < hi then
        let mid := (lo+hi)/2
        if test (start+2*mid) then bisectOdd test start fuel mid hi
        else bisectOdd test start fuel lo mid
      else start+2*lo


open OddWeirdFourTenSearchCoordinates OddWeirdFourTenSearchFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdFourTenSearchTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdFourTenSearchTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdFourTenSearchTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply branches _ slotsLo slotsHi allowedHere ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdFourTenSearchArithmetic

namespace OddWeirdFourTenSearchArithmetic
open OddWeirdFourTenSearchCoordinates
open OddWeirdFourTenSearchFloors OddWeirdFourTenSearchResidues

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
private def fprime (p : ℕ) : Bool :=
  cond (Nat.ble 1024 p) (primeTest p) (Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1)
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
  OddWeirdFourTenSearchTerminal.checkTerminal (10^21) n s p || (fclosed n s || !(primeFast (OddWeirdFourTenSearchTerminal.lastPrime n s)))
private def fsimple : State → Bool
  | .scan n s p r => Nat.ble (2*n) s || (Nat.ble (10^21) (n*fmin (r+1) p) ||
      ((Nat.ble 2 p && Nat.ble (s*fnum (r+1) p) (2*n*fden (r+1) p)) || fclosed n s))
  | .power n s p e r => Nat.ble (2*(n*p^e)) (s*powerSum p e) ||
      ((Nat.ble 1 p && Nat.ble (10^21) ((n*p^e)*fmin (r+1) (p+2))) ||
      ((Nat.ble 2 p && Nat.ble (s*p*fnum (r+1) (p+2)) (2*n*(p-1)*fden (r+1) (p+2))) || fclosed n s))
private def fhigh (n s p : ℕ) : Bool := Nat.ble (2*n*p) (s*(1+p))
private def fauto : ℕ → State → Bool
  | _, .scan n s p 0 => fterm n s p
  | 0, st => fsimple st
  | fuel+1, .power n s p e r => fsimple (.power n s p e r) ||
      (fauto fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) && fauto fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => fsimple (.scan n s p (r+1)) ||
      cond (fhigh n s p)
        (let high := bisectOdd (fhigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
         Nat.beq (high%2) 1 && (fhigh n s high && fauto fuel (.scan n s (high+2) (r+1))))
        (Nat.beq (p%2) 1 && (fauto fuel (.scan n s (p+2) (r+1)) &&
          cond (fprime p) (fauto fuel (.power n s p 1 r)) true))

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
  let total := sigma*OddWeirdFourTenSearchTerminal.powerSum q e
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

set_option maxRecDepth 100000 in
private theorem bitmapChecked : (List.range 1024).all (fun p =>
    Nat.beq ((0x28220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac >>> p) % 2) 1 == primeFast p) = true := by decide +kernel

private theorem fprime_eq (p : ℕ) : fprime p = primeFast p := by
  rw [fprime]
  cases test : Nat.ble 1024 p with
  | true =>
    have large := Nat.le_of_ble_eq_true test
    simp only [cond_true,primeFast,if_neg (not_lt_of_ge large)]
  | false =>
    have small : p < 1024 := by
      by_contra! large
      rw [Nat.ble_eq_true_of_le large] at test
      exact absurd test (by simp)
    exact eq_of_beq (List.all_eq_true.mp bitmapChecked p (List.mem_range.mpr small))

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

private theorem odd_of_beq {p : ℕ} (h : Nat.beq (p%2) 1 = true) : Odd p :=
  Nat.odd_iff.mpr (Nat.eq_of_beq_eq_true h)

private theorem fauto_sound {fuel : ℕ} {st : State} (verified : fauto fuel st = true) : st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r => exact fsimple_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r => exact fsimple_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [fauto,Bool.or_eq_true,Bool.and_eq_true] at verified
      rcases verified with simple | branch
      · exact fsimple_sound simple
      · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact fterm_sound verified
      | succ r =>
        simp only [fauto,Bool.or_eq_true] at verified
        rcases verified with simple | branch
        · exact fsimple_sound simple
        · cases upper : fhigh n s p with
          | true =>
            simp only [upper,cond_true,Bool.and_eq_true] at branch
            exact split_jump (odd_of_beq branch.1) (Nat.le_of_ble_eq_true branch.2.1) (ih branch.2.2)
          | false =>
            simp only [upper,cond_false,Bool.and_eq_true] at branch
            apply split_prime (odd_of_beq branch.1) (ih branch.2.1)
            intro prime
            have isPrime : fprime p = true := (fprime_eq p).trans ((primeFast_true p).mpr prime)
            exact ih (by simpa only [isPrime,cond_true] using branch.2.2)


end OddWeirdFourTenSearchArithmetic

open OddWeirdFourTenSearchArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small noSubset
  apply prefixTinyImpossible (allowed := fun n => n = 10) _ value (by decide) noFive
    base prime coprime largest (by omega) odd many count deficiency primeEq bound positive noSubset small
  intro r _ _ hr
  have eq : r = 8 := by omega
  rw [eq]
  let scan (n s p r : ℕ) := @fauto_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @fauto_sound 1500 (.power n s p e r)
  have h1 := power 567 968 11 1 6 (by decide +kernel)
  have h2 := scan 7371 13552 15 6 (by decide +kernel)
  have h3 := power 95823 177144 17 1 5 (by decide +kernel)
  have h4 := power 95823 177144 19 1 5 (by decide +kernel)
  have h5 := power 95823 177144 23 1 5 (by decide +kernel)
  have h6 := power 95823 177144 29 1 5 (by decide +kernel)
  have h7 := power 95823 177144 31 1 5 (by decide +kernel)
  have h8 := power 95823 177144 37 1 5 (by decide +kernel)
  have h9 := scan 95823 177144 39 6 (by decide +kernel)
  have h10 := split_prime (n := 95823) (s := 177144) (p := 37) (r := 5) (by decide) h9 (fun _ => h8)
  have h11 := split_prime (n := 95823) (s := 177144) (p := 35) (r := 5) (by decide) h10 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h12 := split_prime (n := 95823) (s := 177144) (p := 33) (r := 5) (by decide) h11 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h13 := split_prime (n := 95823) (s := 177144) (p := 31) (r := 5) (by decide) h12 (fun _ => h7)
  have h14 := split_prime (n := 95823) (s := 177144) (p := 29) (r := 5) (by decide) h13 (fun _ => h6)
  have h15 := split_prime (n := 95823) (s := 177144) (p := 27) (r := 5) (by decide) h14 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h16 := split_prime (n := 95823) (s := 177144) (p := 25) (r := 5) (by decide) h15 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h17 := split_prime (n := 95823) (s := 177144) (p := 23) (r := 5) (by decide) h16 (fun _ => h5)
  have h18 := split_prime (n := 95823) (s := 177144) (p := 21) (r := 5) (by decide) h17 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h19 := split_prime (n := 95823) (s := 177144) (p := 19) (r := 5) (by decide) h18 (fun _ => h4)
  have h20 := split_prime (n := 95823) (s := 177144) (p := 17) (r := 5) (by decide) h19 (fun _ => h3)
  have h21 := split_prime (n := 95823) (s := 177144) (p := 15) (r := 5) (by decide) h20 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h22 := power 567 968 13 3 6 (by decide +kernel)
  have h23 := split_power (n := 567) (s := 968) (p := 13) (e := 2) (r := 6) h21 h22
  have h24 := split_power (n := 567) (s := 968) (p := 13) (e := 1) (r := 6) h2 h23
  have h25 := scan 9639 17424 19 6 (by decide +kernel)
  have h26 := power 163863 297176 19 1 5 (by decide +kernel)
  have h27 := power 163863 297176 23 1 5 (by decide +kernel)
  have h28 := power 163863 297176 29 1 5 (by decide +kernel)
  have h29 := power 5079753 9509632 37 1 4 (by decide +kernel)
  have h30 := scan 5079753 9509632 39 5 (by decide +kernel)
  have h31 := split_prime (n := 5079753) (s := 9509632) (p := 37) (r := 4) (by decide) h30 (fun _ => h29)
  have h32 := split_prime (n := 5079753) (s := 9509632) (p := 35) (r := 4) (by decide) h31 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h33 := split_prime (n := 5079753) (s := 9509632) (p := 33) (r := 4) (by decide) h32 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h34 := power 163863 297176 31 2 5 (by decide +kernel)
  have h35 := split_power (n := 163863) (s := 297176) (p := 31) (e := 1) (r := 5) h33 h34
  have h36 := scan 163863 297176 33 6 (by decide +kernel)
  have h37 := split_prime (n := 163863) (s := 297176) (p := 31) (r := 5) (by decide) h36 (fun _ => h35)
  have h38 := split_prime (n := 163863) (s := 297176) (p := 29) (r := 5) (by decide) h37 (fun _ => h28)
  have h39 := split_prime (n := 163863) (s := 297176) (p := 27) (r := 5) (by decide) h38 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h40 := split_prime (n := 163863) (s := 297176) (p := 25) (r := 5) (by decide) h39 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h41 := split_prime (n := 163863) (s := 297176) (p := 23) (r := 5) (by decide) h40 (fun _ => h27)
  have h42 := split_prime (n := 163863) (s := 297176) (p := 21) (r := 5) (by decide) h41 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h43 := split_prime (n := 163863) (s := 297176) (p := 19) (r := 5) (by decide) h42 (fun _ => h26)
  have h44 := power 567 968 17 3 6 (by decide +kernel)
  have h45 := split_power (n := 567) (s := 968) (p := 17) (e := 2) (r := 6) h43 h44
  have h46 := split_power (n := 567) (s := 968) (p := 17) (e := 1) (r := 6) h25 h45
  have h47 := power 7185591 13939200 37 1 3 (by decide +kernel)
  have h48 := power 7185591 13939200 41 1 3 (by decide +kernel)
  have h49 := power 7185591 13939200 43 1 3 (by decide +kernel)
  have h50 := power 7185591 13939200 47 1 3 (by decide +kernel)
  have h51 := power 7185591 13939200 53 1 3 (by decide +kernel)
  have h52 := power 7185591 13939200 59 1 3 (by decide +kernel)
  have h53 := power 7185591 13939200 61 1 3 (by decide +kernel)
  have h54 := power 481434597 947865600 71 1 2 (by decide +kernel)
  have h55 := power 481434597 947865600 73 1 2 (by decide +kernel)
  have h56 := power 481434597 947865600 79 1 2 (by decide +kernel)
  have h57 := power 481434597 947865600 83 1 2 (by decide +kernel)
  have h58 := power 481434597 947865600 89 1 2 (by decide +kernel)
  have h59 := power 481434597 947865600 97 1 2 (by decide +kernel)
  have h60 := power 481434597 947865600 101 1 2 (by decide +kernel)
  have h61 := power 481434597 947865600 103 1 2 (by decide +kernel)
  have h62 := scan 481434597 947865600 105 3 (by decide +kernel)
  have h63 := split_prime (n := 481434597) (s := 947865600) (p := 103) (r := 2) (by decide) h62 (fun _ => h61)
  have h64 := split_prime (n := 481434597) (s := 947865600) (p := 101) (r := 2) (by decide) h63 (fun _ => h60)
  have h65 := split_prime (n := 481434597) (s := 947865600) (p := 99) (r := 2) (by decide) h64 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h66 := split_prime (n := 481434597) (s := 947865600) (p := 97) (r := 2) (by decide) h65 (fun _ => h59)
  have h67 := split_prime (n := 481434597) (s := 947865600) (p := 95) (r := 2) (by decide) h66 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h68 := split_prime (n := 481434597) (s := 947865600) (p := 93) (r := 2) (by decide) h67 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h69 := split_prime (n := 481434597) (s := 947865600) (p := 91) (r := 2) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h70 := split_prime (n := 481434597) (s := 947865600) (p := 89) (r := 2) (by decide) h69 (fun _ => h58)
  have h71 := split_prime (n := 481434597) (s := 947865600) (p := 87) (r := 2) (by decide) h70 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h72 := split_prime (n := 481434597) (s := 947865600) (p := 85) (r := 2) (by decide) h71 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h73 := split_prime (n := 481434597) (s := 947865600) (p := 83) (r := 2) (by decide) h72 (fun _ => h57)
  have h74 := split_prime (n := 481434597) (s := 947865600) (p := 81) (r := 2) (by decide) h73 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h75 := split_prime (n := 481434597) (s := 947865600) (p := 79) (r := 2) (by decide) h74 (fun _ => h56)
  have h76 := split_prime (n := 481434597) (s := 947865600) (p := 77) (r := 2) (by decide) h75 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h77 := split_prime (n := 481434597) (s := 947865600) (p := 75) (r := 2) (by decide) h76 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h78 := split_prime (n := 481434597) (s := 947865600) (p := 73) (r := 2) (by decide) h77 (fun _ => h55)
  have h79 := split_prime (n := 481434597) (s := 947865600) (p := 71) (r := 2) (by decide) h78 (fun _ => h54)
  have h80 := split_prime (n := 481434597) (s := 947865600) (p := 69) (r := 2) (by decide) h79 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h81 := power 7185591 13939200 67 2 3 (by decide +kernel)
  have h82 := split_power (n := 7185591) (s := 13939200) (p := 67) (e := 1) (r := 3) h80 h81
  have h83 := power 7185591 13939200 71 1 3 (by decide +kernel)
  have h84 := power 524548143 1031500800 79 1 2 (by decide +kernel)
  have h85 := power 524548143 1031500800 83 1 2 (by decide +kernel)
  have h86 := power 524548143 1031500800 89 1 2 (by decide +kernel)
  have h87 := power 524548143 1031500800 97 1 2 (by decide +kernel)
  have h88 := power 524548143 1031500800 101 1 2 (by decide +kernel)
  have h89 := power 524548143 1031500800 103 1 2 (by decide +kernel)
  have h90 := scan 524548143 1031500800 105 3 (by decide +kernel)
  have h91 := split_prime (n := 524548143) (s := 1031500800) (p := 103) (r := 2) (by decide) h90 (fun _ => h89)
  have h92 := split_prime (n := 524548143) (s := 1031500800) (p := 101) (r := 2) (by decide) h91 (fun _ => h88)
  have h93 := split_prime (n := 524548143) (s := 1031500800) (p := 99) (r := 2) (by decide) h92 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h94 := split_prime (n := 524548143) (s := 1031500800) (p := 97) (r := 2) (by decide) h93 (fun _ => h87)
  have h95 := split_prime (n := 524548143) (s := 1031500800) (p := 95) (r := 2) (by decide) h94 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h96 := split_prime (n := 524548143) (s := 1031500800) (p := 93) (r := 2) (by decide) h95 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h97 := split_prime (n := 524548143) (s := 1031500800) (p := 91) (r := 2) (by decide) h96 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h98 := split_prime (n := 524548143) (s := 1031500800) (p := 89) (r := 2) (by decide) h97 (fun _ => h86)
  have h99 := split_prime (n := 524548143) (s := 1031500800) (p := 87) (r := 2) (by decide) h98 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h100 := split_prime (n := 524548143) (s := 1031500800) (p := 85) (r := 2) (by decide) h99 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h101 := split_prime (n := 524548143) (s := 1031500800) (p := 83) (r := 2) (by decide) h100 (fun _ => h85)
  have h102 := split_prime (n := 524548143) (s := 1031500800) (p := 81) (r := 2) (by decide) h101 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h103 := split_prime (n := 524548143) (s := 1031500800) (p := 79) (r := 2) (by decide) h102 (fun _ => h84)
  have h104 := split_prime (n := 524548143) (s := 1031500800) (p := 77) (r := 2) (by decide) h103 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h105 := split_prime (n := 524548143) (s := 1031500800) (p := 75) (r := 2) (by decide) h104 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h106 := power 7185591 13939200 73 2 3 (by decide +kernel)
  have h107 := split_power (n := 7185591) (s := 13939200) (p := 73) (e := 1) (r := 3) h105 h106
  have h108 := power 7185591 13939200 79 1 3 (by decide +kernel)
  have h109 := scan 7185591 13939200 81 4 (by decide +kernel)
  have h110 := split_prime (n := 7185591) (s := 13939200) (p := 79) (r := 3) (by decide) h109 (fun _ => h108)
  have h111 := split_prime (n := 7185591) (s := 13939200) (p := 77) (r := 3) (by decide) h110 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h112 := split_prime (n := 7185591) (s := 13939200) (p := 75) (r := 3) (by decide) h111 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h113 := split_prime (n := 7185591) (s := 13939200) (p := 73) (r := 3) (by decide) h112 (fun _ => h107)
  have h114 := split_prime (n := 7185591) (s := 13939200) (p := 71) (r := 3) (by decide) h113 (fun _ => h83)
  have h115 := split_prime (n := 7185591) (s := 13939200) (p := 69) (r := 3) (by decide) h114 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h116 := split_prime (n := 7185591) (s := 13939200) (p := 67) (r := 3) (by decide) h115 (fun _ => h82)
  have h117 := split_prime (n := 7185591) (s := 13939200) (p := 65) (r := 3) (by decide) h116 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h118 := split_prime (n := 7185591) (s := 13939200) (p := 63) (r := 3) (by decide) h117 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h119 := split_prime (n := 7185591) (s := 13939200) (p := 61) (r := 3) (by decide) h118 (fun _ => h53)
  have h120 := split_prime (n := 7185591) (s := 13939200) (p := 59) (r := 3) (by decide) h119 (fun _ => h52)
  have h121 := split_prime (n := 7185591) (s := 13939200) (p := 57) (r := 3) (by decide) h120 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h122 := split_prime (n := 7185591) (s := 13939200) (p := 55) (r := 3) (by decide) h121 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h123 := split_prime (n := 7185591) (s := 13939200) (p := 53) (r := 3) (by decide) h122 (fun _ => h51)
  have h124 := split_prime (n := 7185591) (s := 13939200) (p := 51) (r := 3) (by decide) h123 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h125 := split_prime (n := 7185591) (s := 13939200) (p := 49) (r := 3) (by decide) h124 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h126 := split_prime (n := 7185591) (s := 13939200) (p := 47) (r := 3) (by decide) h125 (fun _ => h50)
  have h127 := split_prime (n := 7185591) (s := 13939200) (p := 45) (r := 3) (by decide) h126 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h128 := split_prime (n := 7185591) (s := 13939200) (p := 43) (r := 3) (by decide) h127 (fun _ => h49)
  have h129 := split_prime (n := 7185591) (s := 13939200) (p := 41) (r := 3) (by decide) h128 (fun _ => h48)
  have h130 := split_prime (n := 7185591) (s := 13939200) (p := 39) (r := 3) (by decide) h129 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h131 := split_prime (n := 7185591) (s := 13939200) (p := 37) (r := 3) (by decide) h130 (fun _ => h47)
  have h132 := split_prime (n := 7185591) (s := 13939200) (p := 35) (r := 3) (by decide) h131 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h133 := split_prime (n := 7185591) (s := 13939200) (p := 33) (r := 3) (by decide) h132 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h134 := split_jump (n := 7185591) (s := 13939200) (p := 31) (B := 31) (r := 3) (by decide) (by decide) h133
  have h135 := power 247779 464640 29 2 4 (by decide +kernel)
  have h136 := split_power (n := 247779) (s := 464640) (p := 29) (e := 1) (r := 4) h134 h135
  have h137 := power 7681149 14868480 37 1 3 (by decide +kernel)
  have h138 := power 7681149 14868480 41 1 3 (by decide +kernel)
  have h139 := power 7681149 14868480 43 1 3 (by decide +kernel)
  have h140 := power 7681149 14868480 47 1 3 (by decide +kernel)
  have h141 := power 7681149 14868480 53 1 3 (by decide +kernel)
  have h142 := power 453187791 892108800 67 1 2 (by decide +kernel)
  have h143 := power 453187791 892108800 71 1 2 (by decide +kernel)
  have h144 := power 453187791 892108800 73 1 2 (by decide +kernel)
  have h145 := power 453187791 892108800 79 1 2 (by decide +kernel)
  have h146 := power 453187791 892108800 83 1 2 (by decide +kernel)
  have h147 := power 453187791 892108800 89 1 2 (by decide +kernel)
  have h148 := power 453187791 892108800 97 1 2 (by decide +kernel)
  have h149 := power 453187791 892108800 101 1 2 (by decide +kernel)
  have h150 := power 453187791 892108800 103 1 2 (by decide +kernel)
  have h151 := power 453187791 892108800 107 1 2 (by decide +kernel)
  have h152 := power 453187791 892108800 109 1 2 (by decide +kernel)
  have h153 := scan 453187791 892108800 111 3 (by decide +kernel)
  have h154 := split_prime (n := 453187791) (s := 892108800) (p := 109) (r := 2) (by decide) h153 (fun _ => h152)
  have h155 := split_prime (n := 453187791) (s := 892108800) (p := 107) (r := 2) (by decide) h154 (fun _ => h151)
  have h156 := split_prime (n := 453187791) (s := 892108800) (p := 105) (r := 2) (by decide) h155 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h157 := split_prime (n := 453187791) (s := 892108800) (p := 103) (r := 2) (by decide) h156 (fun _ => h150)
  have h158 := split_prime (n := 453187791) (s := 892108800) (p := 101) (r := 2) (by decide) h157 (fun _ => h149)
  have h159 := split_prime (n := 453187791) (s := 892108800) (p := 99) (r := 2) (by decide) h158 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h160 := split_prime (n := 453187791) (s := 892108800) (p := 97) (r := 2) (by decide) h159 (fun _ => h148)
  have h161 := split_prime (n := 453187791) (s := 892108800) (p := 95) (r := 2) (by decide) h160 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h162 := split_prime (n := 453187791) (s := 892108800) (p := 93) (r := 2) (by decide) h161 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h163 := split_prime (n := 453187791) (s := 892108800) (p := 91) (r := 2) (by decide) h162 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h164 := split_prime (n := 453187791) (s := 892108800) (p := 89) (r := 2) (by decide) h163 (fun _ => h147)
  have h165 := split_prime (n := 453187791) (s := 892108800) (p := 87) (r := 2) (by decide) h164 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h166 := split_prime (n := 453187791) (s := 892108800) (p := 85) (r := 2) (by decide) h165 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h167 := split_prime (n := 453187791) (s := 892108800) (p := 83) (r := 2) (by decide) h166 (fun _ => h146)
  have h168 := split_prime (n := 453187791) (s := 892108800) (p := 81) (r := 2) (by decide) h167 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h169 := split_prime (n := 453187791) (s := 892108800) (p := 79) (r := 2) (by decide) h168 (fun _ => h145)
  have h170 := split_prime (n := 453187791) (s := 892108800) (p := 77) (r := 2) (by decide) h169 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h171 := split_prime (n := 453187791) (s := 892108800) (p := 75) (r := 2) (by decide) h170 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h172 := split_prime (n := 453187791) (s := 892108800) (p := 73) (r := 2) (by decide) h171 (fun _ => h144)
  have h173 := split_prime (n := 453187791) (s := 892108800) (p := 71) (r := 2) (by decide) h172 (fun _ => h143)
  have h174 := split_prime (n := 453187791) (s := 892108800) (p := 69) (r := 2) (by decide) h173 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h175 := split_prime (n := 453187791) (s := 892108800) (p := 67) (r := 2) (by decide) h174 (fun _ => h142)
  have h176 := split_prime (n := 453187791) (s := 892108800) (p := 65) (r := 2) (by decide) h175 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h177 := split_prime (n := 453187791) (s := 892108800) (p := 63) (r := 2) (by decide) h176 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h178 := split_jump (n := 453187791) (s := 892108800) (p := 61) (B := 61) (r := 2) (by decide) (by decide) h177
  have h179 := power 7681149 14868480 59 2 3 (by decide +kernel)
  have h180 := split_power (n := 7681149) (s := 14868480) (p := 59) (e := 1) (r := 3) h178 h179
  have h181 := power 7681149 14868480 61 1 3 (by decide +kernel)
  have h182 := power 514636983 1011056640 71 1 2 (by decide +kernel)
  have h183 := power 514636983 1011056640 73 1 2 (by decide +kernel)
  have h184 := power 514636983 1011056640 79 1 2 (by decide +kernel)
  have h185 := power 514636983 1011056640 83 1 2 (by decide +kernel)
  have h186 := power 514636983 1011056640 89 1 2 (by decide +kernel)
  have h187 := power 514636983 1011056640 97 1 2 (by decide +kernel)
  have h188 := power 514636983 1011056640 101 1 2 (by decide +kernel)
  have h189 := power 514636983 1011056640 103 1 2 (by decide +kernel)
  have h190 := power 514636983 1011056640 107 1 2 (by decide +kernel)
  have h191 := power 514636983 1011056640 109 1 2 (by decide +kernel)
  have h192 := power 514636983 1011056640 113 1 2 (by decide +kernel)
  have h193 := power 514636983 1011056640 127 1 2 (by decide +kernel)
  have h194 := scan 514636983 1011056640 129 3 (by decide +kernel)
  have h195 := split_prime (n := 514636983) (s := 1011056640) (p := 127) (r := 2) (by decide) h194 (fun _ => h193)
  have h196 := split_prime (n := 514636983) (s := 1011056640) (p := 125) (r := 2) (by decide) h195 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h197 := split_prime (n := 514636983) (s := 1011056640) (p := 123) (r := 2) (by decide) h196 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h198 := split_prime (n := 514636983) (s := 1011056640) (p := 121) (r := 2) (by decide) h197 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h199 := split_prime (n := 514636983) (s := 1011056640) (p := 119) (r := 2) (by decide) h198 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h200 := split_prime (n := 514636983) (s := 1011056640) (p := 117) (r := 2) (by decide) h199 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h201 := split_prime (n := 514636983) (s := 1011056640) (p := 115) (r := 2) (by decide) h200 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h202 := split_prime (n := 514636983) (s := 1011056640) (p := 113) (r := 2) (by decide) h201 (fun _ => h192)
  have h203 := split_prime (n := 514636983) (s := 1011056640) (p := 111) (r := 2) (by decide) h202 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h204 := split_prime (n := 514636983) (s := 1011056640) (p := 109) (r := 2) (by decide) h203 (fun _ => h191)
  have h205 := split_prime (n := 514636983) (s := 1011056640) (p := 107) (r := 2) (by decide) h204 (fun _ => h190)
  have h206 := split_prime (n := 514636983) (s := 1011056640) (p := 105) (r := 2) (by decide) h205 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h207 := split_prime (n := 514636983) (s := 1011056640) (p := 103) (r := 2) (by decide) h206 (fun _ => h189)
  have h208 := split_prime (n := 514636983) (s := 1011056640) (p := 101) (r := 2) (by decide) h207 (fun _ => h188)
  have h209 := split_prime (n := 514636983) (s := 1011056640) (p := 99) (r := 2) (by decide) h208 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h210 := split_prime (n := 514636983) (s := 1011056640) (p := 97) (r := 2) (by decide) h209 (fun _ => h187)
  have h211 := split_prime (n := 514636983) (s := 1011056640) (p := 95) (r := 2) (by decide) h210 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h212 := split_prime (n := 514636983) (s := 1011056640) (p := 93) (r := 2) (by decide) h211 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h213 := split_prime (n := 514636983) (s := 1011056640) (p := 91) (r := 2) (by decide) h212 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h214 := split_prime (n := 514636983) (s := 1011056640) (p := 89) (r := 2) (by decide) h213 (fun _ => h186)
  have h215 := split_prime (n := 514636983) (s := 1011056640) (p := 87) (r := 2) (by decide) h214 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h216 := split_prime (n := 514636983) (s := 1011056640) (p := 85) (r := 2) (by decide) h215 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h217 := split_prime (n := 514636983) (s := 1011056640) (p := 83) (r := 2) (by decide) h216 (fun _ => h185)
  have h218 := split_prime (n := 514636983) (s := 1011056640) (p := 81) (r := 2) (by decide) h217 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h219 := split_prime (n := 514636983) (s := 1011056640) (p := 79) (r := 2) (by decide) h218 (fun _ => h184)
  have h220 := split_prime (n := 514636983) (s := 1011056640) (p := 77) (r := 2) (by decide) h219 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h221 := split_prime (n := 514636983) (s := 1011056640) (p := 75) (r := 2) (by decide) h220 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h222 := split_prime (n := 514636983) (s := 1011056640) (p := 73) (r := 2) (by decide) h221 (fun _ => h183)
  have h223 := split_prime (n := 514636983) (s := 1011056640) (p := 71) (r := 2) (by decide) h222 (fun _ => h182)
  have h224 := split_prime (n := 514636983) (s := 1011056640) (p := 69) (r := 2) (by decide) h223 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h225 := power 7681149 14868480 67 2 3 (by decide +kernel)
  have h226 := split_power (n := 7681149) (s := 14868480) (p := 67) (e := 1) (r := 3) h224 h225
  have h227 := power 7681149 14868480 71 1 3 (by decide +kernel)
  have h228 := power 560723877 1100267520 79 1 2 (by decide +kernel)
  have h229 := power 560723877 1100267520 83 1 2 (by decide +kernel)
  have h230 := power 560723877 1100267520 89 1 2 (by decide +kernel)
  have h231 := power 560723877 1100267520 97 1 2 (by decide +kernel)
  have h232 := power 560723877 1100267520 101 1 2 (by decide +kernel)
  have h233 := power 560723877 1100267520 103 1 2 (by decide +kernel)
  have h234 := power 560723877 1100267520 107 1 2 (by decide +kernel)
  have h235 := power 560723877 1100267520 109 1 2 (by decide +kernel)
  have h236 := scan 560723877 1100267520 111 3 (by decide +kernel)
  have h237 := split_prime (n := 560723877) (s := 1100267520) (p := 109) (r := 2) (by decide) h236 (fun _ => h235)
  have h238 := split_prime (n := 560723877) (s := 1100267520) (p := 107) (r := 2) (by decide) h237 (fun _ => h234)
  have h239 := split_prime (n := 560723877) (s := 1100267520) (p := 105) (r := 2) (by decide) h238 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h240 := split_prime (n := 560723877) (s := 1100267520) (p := 103) (r := 2) (by decide) h239 (fun _ => h233)
  have h241 := split_prime (n := 560723877) (s := 1100267520) (p := 101) (r := 2) (by decide) h240 (fun _ => h232)
  have h242 := split_prime (n := 560723877) (s := 1100267520) (p := 99) (r := 2) (by decide) h241 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h243 := split_prime (n := 560723877) (s := 1100267520) (p := 97) (r := 2) (by decide) h242 (fun _ => h231)
  have h244 := split_prime (n := 560723877) (s := 1100267520) (p := 95) (r := 2) (by decide) h243 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h245 := split_prime (n := 560723877) (s := 1100267520) (p := 93) (r := 2) (by decide) h244 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h246 := split_prime (n := 560723877) (s := 1100267520) (p := 91) (r := 2) (by decide) h245 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h247 := split_prime (n := 560723877) (s := 1100267520) (p := 89) (r := 2) (by decide) h246 (fun _ => h230)
  have h248 := split_prime (n := 560723877) (s := 1100267520) (p := 87) (r := 2) (by decide) h247 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h249 := split_prime (n := 560723877) (s := 1100267520) (p := 85) (r := 2) (by decide) h248 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h250 := split_prime (n := 560723877) (s := 1100267520) (p := 83) (r := 2) (by decide) h249 (fun _ => h229)
  have h251 := split_prime (n := 560723877) (s := 1100267520) (p := 81) (r := 2) (by decide) h250 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h252 := split_prime (n := 560723877) (s := 1100267520) (p := 79) (r := 2) (by decide) h251 (fun _ => h228)
  have h253 := split_prime (n := 560723877) (s := 1100267520) (p := 77) (r := 2) (by decide) h252 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h254 := split_prime (n := 560723877) (s := 1100267520) (p := 75) (r := 2) (by decide) h253 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h255 := power 7681149 14868480 73 2 3 (by decide +kernel)
  have h256 := split_power (n := 7681149) (s := 14868480) (p := 73) (e := 1) (r := 3) h254 h255
  have h257 := power 606810771 1189478400 83 1 2 (by decide +kernel)
  have h258 := power 606810771 1189478400 89 1 2 (by decide +kernel)
  have h259 := power 606810771 1189478400 97 1 2 (by decide +kernel)
  have h260 := power 606810771 1189478400 101 1 2 (by decide +kernel)
  have h261 := power 606810771 1189478400 103 1 2 (by decide +kernel)
  have h262 := scan 606810771 1189478400 105 3 (by decide +kernel)
  have h263 := split_prime (n := 606810771) (s := 1189478400) (p := 103) (r := 2) (by decide) h262 (fun _ => h261)
  have h264 := split_prime (n := 606810771) (s := 1189478400) (p := 101) (r := 2) (by decide) h263 (fun _ => h260)
  have h265 := split_prime (n := 606810771) (s := 1189478400) (p := 99) (r := 2) (by decide) h264 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h266 := split_prime (n := 606810771) (s := 1189478400) (p := 97) (r := 2) (by decide) h265 (fun _ => h259)
  have h267 := split_prime (n := 606810771) (s := 1189478400) (p := 95) (r := 2) (by decide) h266 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h268 := split_prime (n := 606810771) (s := 1189478400) (p := 93) (r := 2) (by decide) h267 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h269 := split_prime (n := 606810771) (s := 1189478400) (p := 91) (r := 2) (by decide) h268 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h270 := split_prime (n := 606810771) (s := 1189478400) (p := 89) (r := 2) (by decide) h269 (fun _ => h258)
  have h271 := split_prime (n := 606810771) (s := 1189478400) (p := 87) (r := 2) (by decide) h270 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h272 := split_prime (n := 606810771) (s := 1189478400) (p := 85) (r := 2) (by decide) h271 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h273 := split_prime (n := 606810771) (s := 1189478400) (p := 83) (r := 2) (by decide) h272 (fun _ => h257)
  have h274 := split_prime (n := 606810771) (s := 1189478400) (p := 81) (r := 2) (by decide) h273 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h275 := power 7681149 14868480 79 2 3 (by decide +kernel)
  have h276 := split_power (n := 7681149) (s := 14868480) (p := 79) (e := 1) (r := 3) h274 h275
  have h277 := scan 7681149 14868480 81 4 (by decide +kernel)
  have h278 := split_prime (n := 7681149) (s := 14868480) (p := 79) (r := 3) (by decide) h277 (fun _ => h276)
  have h279 := split_prime (n := 7681149) (s := 14868480) (p := 77) (r := 3) (by decide) h278 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h280 := split_prime (n := 7681149) (s := 14868480) (p := 75) (r := 3) (by decide) h279 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h281 := split_prime (n := 7681149) (s := 14868480) (p := 73) (r := 3) (by decide) h280 (fun _ => h256)
  have h282 := split_prime (n := 7681149) (s := 14868480) (p := 71) (r := 3) (by decide) h281 (fun _ => h227)
  have h283 := split_prime (n := 7681149) (s := 14868480) (p := 69) (r := 3) (by decide) h282 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h284 := split_prime (n := 7681149) (s := 14868480) (p := 67) (r := 3) (by decide) h283 (fun _ => h226)
  have h285 := split_prime (n := 7681149) (s := 14868480) (p := 65) (r := 3) (by decide) h284 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h286 := split_prime (n := 7681149) (s := 14868480) (p := 63) (r := 3) (by decide) h285 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h287 := split_prime (n := 7681149) (s := 14868480) (p := 61) (r := 3) (by decide) h286 (fun _ => h181)
  have h288 := split_prime (n := 7681149) (s := 14868480) (p := 59) (r := 3) (by decide) h287 (fun _ => h180)
  have h289 := split_prime (n := 7681149) (s := 14868480) (p := 57) (r := 3) (by decide) h288 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h290 := split_prime (n := 7681149) (s := 14868480) (p := 55) (r := 3) (by decide) h289 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h291 := split_prime (n := 7681149) (s := 14868480) (p := 53) (r := 3) (by decide) h290 (fun _ => h141)
  have h292 := split_prime (n := 7681149) (s := 14868480) (p := 51) (r := 3) (by decide) h291 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h293 := split_prime (n := 7681149) (s := 14868480) (p := 49) (r := 3) (by decide) h292 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h294 := split_prime (n := 7681149) (s := 14868480) (p := 47) (r := 3) (by decide) h293 (fun _ => h140)
  have h295 := split_prime (n := 7681149) (s := 14868480) (p := 45) (r := 3) (by decide) h294 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h296 := split_prime (n := 7681149) (s := 14868480) (p := 43) (r := 3) (by decide) h295 (fun _ => h139)
  have h297 := split_prime (n := 7681149) (s := 14868480) (p := 41) (r := 3) (by decide) h296 (fun _ => h138)
  have h298 := split_prime (n := 7681149) (s := 14868480) (p := 39) (r := 3) (by decide) h297 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h299 := split_prime (n := 7681149) (s := 14868480) (p := 37) (r := 3) (by decide) h298 (fun _ => h137)
  have h300 := split_prime (n := 7681149) (s := 14868480) (p := 35) (r := 3) (by decide) h299 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h301 := split_prime (n := 7681149) (s := 14868480) (p := 33) (r := 3) (by decide) h300 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h302 := power 247779 464640 31 2 4 (by decide +kernel)
  have h303 := split_power (n := 247779) (s := 464640) (p := 31) (e := 1) (r := 4) h301 h302
  have h304 := power 247779 464640 37 1 4 (by decide +kernel)
  have h305 := power 247779 464640 41 1 4 (by decide +kernel)
  have h306 := power 500761359 981319680 53 1 2 (by decide +kernel)
  have h307 := power 500761359 981319680 59 1 2 (by decide +kernel)
  have h308 := power 500761359 981319680 61 1 2 (by decide +kernel)
  have h309 := power 500761359 981319680 67 1 2 (by decide +kernel)
  have h310 := power 500761359 981319680 71 1 2 (by decide +kernel)
  have h311 := power 500761359 981319680 73 1 2 (by decide +kernel)
  have h312 := power 500761359 981319680 79 1 2 (by decide +kernel)
  have h313 := scan 500761359 981319680 81 3 (by decide +kernel)
  have h314 := split_prime (n := 500761359) (s := 981319680) (p := 79) (r := 2) (by decide) h313 (fun _ => h312)
  have h315 := split_prime (n := 500761359) (s := 981319680) (p := 77) (r := 2) (by decide) h314 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h316 := split_prime (n := 500761359) (s := 981319680) (p := 75) (r := 2) (by decide) h315 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h317 := split_prime (n := 500761359) (s := 981319680) (p := 73) (r := 2) (by decide) h316 (fun _ => h311)
  have h318 := split_prime (n := 500761359) (s := 981319680) (p := 71) (r := 2) (by decide) h317 (fun _ => h310)
  have h319 := split_prime (n := 500761359) (s := 981319680) (p := 69) (r := 2) (by decide) h318 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h320 := split_prime (n := 500761359) (s := 981319680) (p := 67) (r := 2) (by decide) h319 (fun _ => h309)
  have h321 := split_prime (n := 500761359) (s := 981319680) (p := 65) (r := 2) (by decide) h320 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h322 := split_prime (n := 500761359) (s := 981319680) (p := 63) (r := 2) (by decide) h321 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h323 := split_prime (n := 500761359) (s := 981319680) (p := 61) (r := 2) (by decide) h322 (fun _ => h308)
  have h324 := split_prime (n := 500761359) (s := 981319680) (p := 59) (r := 2) (by decide) h323 (fun _ => h307)
  have h325 := split_prime (n := 500761359) (s := 981319680) (p := 57) (r := 2) (by decide) h324 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h326 := split_prime (n := 500761359) (s := 981319680) (p := 55) (r := 2) (by decide) h325 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h327 := split_prime (n := 500761359) (s := 981319680) (p := 53) (r := 2) (by decide) h326 (fun _ => h306)
  have h328 := split_prime (n := 500761359) (s := 981319680) (p := 51) (r := 2) (by decide) h327 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h329 := split_prime (n := 500761359) (s := 981319680) (p := 49) (r := 2) (by decide) h328 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h330 := power 10654497 20444160 47 2 3 (by decide +kernel)
  have h331 := split_power (n := 10654497) (s := 20444160) (p := 47) (e := 1) (r := 3) h329 h330
  have h332 := power 10654497 20444160 53 1 3 (by decide +kernel)
  have h333 := power 628615323 1226649600 61 1 2 (by decide +kernel)
  have h334 := power 628615323 1226649600 67 1 2 (by decide +kernel)
  have h335 := scan 628615323 1226649600 69 3 (by decide +kernel)
  have h336 := split_prime (n := 628615323) (s := 1226649600) (p := 67) (r := 2) (by decide) h335 (fun _ => h334)
  have h337 := split_prime (n := 628615323) (s := 1226649600) (p := 65) (r := 2) (by decide) h336 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h338 := split_prime (n := 628615323) (s := 1226649600) (p := 63) (r := 2) (by decide) h337 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h339 := split_prime (n := 628615323) (s := 1226649600) (p := 61) (r := 2) (by decide) h338 (fun _ => h333)
  have h340 := power 10654497 20444160 59 2 3 (by decide +kernel)
  have h341 := split_power (n := 10654497) (s := 20444160) (p := 59) (e := 1) (r := 3) h339 h340
  have h342 := power 649924317 1267537920 67 1 2 (by decide +kernel)
  have h343 := power 649924317 1267537920 71 1 2 (by decide +kernel)
  have h344 := power 649924317 1267537920 73 1 2 (by decide +kernel)
  have h345 := scan 649924317 1267537920 75 3 (by decide +kernel)
  have h346 := split_prime (n := 649924317) (s := 1267537920) (p := 73) (r := 2) (by decide) h345 (fun _ => h344)
  have h347 := split_prime (n := 649924317) (s := 1267537920) (p := 71) (r := 2) (by decide) h346 (fun _ => h343)
  have h348 := split_prime (n := 649924317) (s := 1267537920) (p := 69) (r := 2) (by decide) h347 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h349 := split_prime (n := 649924317) (s := 1267537920) (p := 67) (r := 2) (by decide) h348 (fun _ => h342)
  have h350 := split_prime (n := 649924317) (s := 1267537920) (p := 65) (r := 2) (by decide) h349 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h351 := split_prime (n := 649924317) (s := 1267537920) (p := 63) (r := 2) (by decide) h350 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h352 := power 10654497 20444160 61 2 3 (by decide +kernel)
  have h353 := split_power (n := 10654497) (s := 20444160) (p := 61) (e := 1) (r := 3) h351 h352
  have h354 := power 713851299 1390202880 71 1 2 (by decide +kernel)
  have h355 := power 713851299 1390202880 73 1 2 (by decide +kernel)
  have h356 := scan 713851299 1390202880 75 3 (by decide +kernel)
  have h357 := split_prime (n := 713851299) (s := 1390202880) (p := 73) (r := 2) (by decide) h356 (fun _ => h355)
  have h358 := split_prime (n := 713851299) (s := 1390202880) (p := 71) (r := 2) (by decide) h357 (fun _ => h354)
  have h359 := split_prime (n := 713851299) (s := 1390202880) (p := 69) (r := 2) (by decide) h358 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h360 := power 10654497 20444160 67 2 3 (by decide +kernel)
  have h361 := split_power (n := 10654497) (s := 20444160) (p := 67) (e := 1) (r := 3) h359 h360
  have h362 := scan 10654497 20444160 69 4 (by decide +kernel)
  have h363 := split_prime (n := 10654497) (s := 20444160) (p := 67) (r := 3) (by decide) h362 (fun _ => h361)
  have h364 := split_prime (n := 10654497) (s := 20444160) (p := 65) (r := 3) (by decide) h363 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h365 := split_prime (n := 10654497) (s := 20444160) (p := 63) (r := 3) (by decide) h364 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h366 := split_prime (n := 10654497) (s := 20444160) (p := 61) (r := 3) (by decide) h365 (fun _ => h353)
  have h367 := split_prime (n := 10654497) (s := 20444160) (p := 59) (r := 3) (by decide) h366 (fun _ => h341)
  have h368 := split_prime (n := 10654497) (s := 20444160) (p := 57) (r := 3) (by decide) h367 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h369 := split_prime (n := 10654497) (s := 20444160) (p := 55) (r := 3) (by decide) h368 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h370 := split_prime (n := 10654497) (s := 20444160) (p := 53) (r := 3) (by decide) h369 (fun _ => h332)
  have h371 := split_prime (n := 10654497) (s := 20444160) (p := 51) (r := 3) (by decide) h370 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h372 := split_prime (n := 10654497) (s := 20444160) (p := 49) (r := 3) (by decide) h371 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h373 := split_prime (n := 10654497) (s := 20444160) (p := 47) (r := 3) (by decide) h372 (fun _ => h331)
  have h374 := split_prime (n := 10654497) (s := 20444160) (p := 45) (r := 3) (by decide) h373 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h375 := power 247779 464640 43 2 4 (by decide +kernel)
  have h376 := split_power (n := 247779) (s := 464640) (p := 43) (e := 1) (r := 4) h374 h375
  have h377 := power 11645613 22302720 53 1 3 (by decide +kernel)
  have h378 := power 11645613 22302720 59 1 3 (by decide +kernel)
  have h379 := power 11645613 22302720 61 1 3 (by decide +kernel)
  have h380 := scan 11645613 22302720 63 4 (by decide +kernel)
  have h381 := split_prime (n := 11645613) (s := 22302720) (p := 61) (r := 3) (by decide) h380 (fun _ => h379)
  have h382 := split_prime (n := 11645613) (s := 22302720) (p := 59) (r := 3) (by decide) h381 (fun _ => h378)
  have h383 := split_prime (n := 11645613) (s := 22302720) (p := 57) (r := 3) (by decide) h382 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h384 := split_prime (n := 11645613) (s := 22302720) (p := 55) (r := 3) (by decide) h383 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h385 := split_prime (n := 11645613) (s := 22302720) (p := 53) (r := 3) (by decide) h384 (fun _ => h377)
  have h386 := split_prime (n := 11645613) (s := 22302720) (p := 51) (r := 3) (by decide) h385 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h387 := split_prime (n := 11645613) (s := 22302720) (p := 49) (r := 3) (by decide) h386 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h388 := power 247779 464640 47 2 4 (by decide +kernel)
  have h389 := split_power (n := 247779) (s := 464640) (p := 47) (e := 1) (r := 4) h387 h388
  have h390 := power 247779 464640 53 1 4 (by decide +kernel)
  have h391 := power 247779 464640 59 1 4 (by decide +kernel)
  have h392 := scan 247779 464640 61 5 (by decide +kernel)
  have h393 := split_prime (n := 247779) (s := 464640) (p := 59) (r := 4) (by decide) h392 (fun _ => h391)
  have h394 := split_prime (n := 247779) (s := 464640) (p := 57) (r := 4) (by decide) h393 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h395 := split_prime (n := 247779) (s := 464640) (p := 55) (r := 4) (by decide) h394 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h396 := split_prime (n := 247779) (s := 464640) (p := 53) (r := 4) (by decide) h395 (fun _ => h390)
  have h397 := split_prime (n := 247779) (s := 464640) (p := 51) (r := 4) (by decide) h396 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h398 := split_prime (n := 247779) (s := 464640) (p := 49) (r := 4) (by decide) h397 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h399 := split_prime (n := 247779) (s := 464640) (p := 47) (r := 4) (by decide) h398 (fun _ => h389)
  have h400 := split_prime (n := 247779) (s := 464640) (p := 45) (r := 4) (by decide) h399 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h401 := split_prime (n := 247779) (s := 464640) (p := 43) (r := 4) (by decide) h400 (fun _ => h376)
  have h402 := split_prime (n := 247779) (s := 464640) (p := 41) (r := 4) (by decide) h401 (fun _ => h305)
  have h403 := split_prime (n := 247779) (s := 464640) (p := 39) (r := 4) (by decide) h402 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h404 := split_prime (n := 247779) (s := 464640) (p := 37) (r := 4) (by decide) h403 (fun _ => h304)
  have h405 := split_prime (n := 247779) (s := 464640) (p := 35) (r := 4) (by decide) h404 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h406 := split_prime (n := 247779) (s := 464640) (p := 33) (r := 4) (by decide) h405 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h407 := split_prime (n := 247779) (s := 464640) (p := 31) (r := 4) (by decide) h406 (fun _ => h303)
  have h408 := split_prime (n := 247779) (s := 464640) (p := 29) (r := 4) (by decide) h407 (fun _ => h136)
  have h409 := split_prime (n := 247779) (s := 464640) (p := 27) (r := 4) (by decide) h408 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h410 := split_prime (n := 247779) (s := 464640) (p := 25) (r := 4) (by decide) h409 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h411 := power 10773 19360 23 2 5 (by decide +kernel)
  have h412 := split_power (n := 10773) (s := 19360) (p := 23) (e := 1) (r := 5) h410 h411
  have h413 := power 9684927 18585600 37 1 3 (by decide +kernel)
  have h414 := power 9684927 18585600 41 1 3 (by decide +kernel)
  have h415 := power 416451861 817766400 59 1 2 (by decide +kernel)
  have h416 := power 416451861 817766400 61 1 2 (by decide +kernel)
  have h417 := power 416451861 817766400 67 1 2 (by decide +kernel)
  have h418 := power 416451861 817766400 71 1 2 (by decide +kernel)
  have h419 := power 416451861 817766400 73 1 2 (by decide +kernel)
  have h420 := power 416451861 817766400 79 1 2 (by decide +kernel)
  have h421 := power 416451861 817766400 83 1 2 (by decide +kernel)
  have h422 := power 416451861 817766400 89 1 2 (by decide +kernel)
  have h423 := power 416451861 817766400 97 1 2 (by decide +kernel)
  have h424 := power 416451861 817766400 101 1 2 (by decide +kernel)
  have h425 := power 416451861 817766400 103 1 2 (by decide +kernel)
  have h426 := power 416451861 817766400 107 1 2 (by decide +kernel)
  have h427 := power 416451861 817766400 109 1 2 (by decide +kernel)
  have h428 := power 416451861 817766400 113 1 2 (by decide +kernel)
  have h429 := power 416451861 817766400 127 1 2 (by decide +kernel)
  have h430 := scan 416451861 817766400 129 3 (by decide +kernel)
  have h431 := split_prime (n := 416451861) (s := 817766400) (p := 127) (r := 2) (by decide) h430 (fun _ => h429)
  have h432 := split_prime (n := 416451861) (s := 817766400) (p := 125) (r := 2) (by decide) h431 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h433 := split_prime (n := 416451861) (s := 817766400) (p := 123) (r := 2) (by decide) h432 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h434 := split_prime (n := 416451861) (s := 817766400) (p := 121) (r := 2) (by decide) h433 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h435 := split_prime (n := 416451861) (s := 817766400) (p := 119) (r := 2) (by decide) h434 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h436 := split_prime (n := 416451861) (s := 817766400) (p := 117) (r := 2) (by decide) h435 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h437 := split_prime (n := 416451861) (s := 817766400) (p := 115) (r := 2) (by decide) h436 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h438 := split_prime (n := 416451861) (s := 817766400) (p := 113) (r := 2) (by decide) h437 (fun _ => h428)
  have h439 := split_prime (n := 416451861) (s := 817766400) (p := 111) (r := 2) (by decide) h438 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h440 := split_prime (n := 416451861) (s := 817766400) (p := 109) (r := 2) (by decide) h439 (fun _ => h427)
  have h441 := split_prime (n := 416451861) (s := 817766400) (p := 107) (r := 2) (by decide) h440 (fun _ => h426)
  have h442 := split_prime (n := 416451861) (s := 817766400) (p := 105) (r := 2) (by decide) h441 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h443 := split_prime (n := 416451861) (s := 817766400) (p := 103) (r := 2) (by decide) h442 (fun _ => h425)
  have h444 := split_prime (n := 416451861) (s := 817766400) (p := 101) (r := 2) (by decide) h443 (fun _ => h424)
  have h445 := split_prime (n := 416451861) (s := 817766400) (p := 99) (r := 2) (by decide) h444 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h446 := split_prime (n := 416451861) (s := 817766400) (p := 97) (r := 2) (by decide) h445 (fun _ => h423)
  have h447 := split_prime (n := 416451861) (s := 817766400) (p := 95) (r := 2) (by decide) h446 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h448 := split_prime (n := 416451861) (s := 817766400) (p := 93) (r := 2) (by decide) h447 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h449 := split_prime (n := 416451861) (s := 817766400) (p := 91) (r := 2) (by decide) h448 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h450 := split_prime (n := 416451861) (s := 817766400) (p := 89) (r := 2) (by decide) h449 (fun _ => h422)
  have h451 := split_prime (n := 416451861) (s := 817766400) (p := 87) (r := 2) (by decide) h450 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h452 := split_prime (n := 416451861) (s := 817766400) (p := 85) (r := 2) (by decide) h451 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h453 := split_prime (n := 416451861) (s := 817766400) (p := 83) (r := 2) (by decide) h452 (fun _ => h421)
  have h454 := split_prime (n := 416451861) (s := 817766400) (p := 81) (r := 2) (by decide) h453 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h455 := split_prime (n := 416451861) (s := 817766400) (p := 79) (r := 2) (by decide) h454 (fun _ => h420)
  have h456 := split_prime (n := 416451861) (s := 817766400) (p := 77) (r := 2) (by decide) h455 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h457 := split_prime (n := 416451861) (s := 817766400) (p := 75) (r := 2) (by decide) h456 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h458 := split_prime (n := 416451861) (s := 817766400) (p := 73) (r := 2) (by decide) h457 (fun _ => h419)
  have h459 := split_prime (n := 416451861) (s := 817766400) (p := 71) (r := 2) (by decide) h458 (fun _ => h418)
  have h460 := split_prime (n := 416451861) (s := 817766400) (p := 69) (r := 2) (by decide) h459 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h461 := split_prime (n := 416451861) (s := 817766400) (p := 67) (r := 2) (by decide) h460 (fun _ => h417)
  have h462 := split_prime (n := 416451861) (s := 817766400) (p := 65) (r := 2) (by decide) h461 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h463 := split_prime (n := 416451861) (s := 817766400) (p := 63) (r := 2) (by decide) h462 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h464 := split_prime (n := 416451861) (s := 817766400) (p := 61) (r := 2) (by decide) h463 (fun _ => h416)
  have h465 := split_prime (n := 416451861) (s := 817766400) (p := 59) (r := 2) (by decide) h464 (fun _ => h415)
  have h466 := split_prime (n := 416451861) (s := 817766400) (p := 57) (r := 2) (by decide) h465 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h467 := split_prime (n := 416451861) (s := 817766400) (p := 55) (r := 2) (by decide) h466 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h468 := split_jump (n := 416451861) (s := 817766400) (p := 45) (B := 53) (r := 2) (by decide) (by decide) h467
  have h469 := power 9684927 18585600 43 2 3 (by decide +kernel)
  have h470 := split_power (n := 9684927) (s := 18585600) (p := 43) (e := 1) (r := 3) h468 h469
  have h471 := power 455191569 892108800 53 1 2 (by decide +kernel)
  have h472 := power 455191569 892108800 59 1 2 (by decide +kernel)
  have h473 := power 455191569 892108800 61 1 2 (by decide +kernel)
  have h474 := power 455191569 892108800 67 1 2 (by decide +kernel)
  have h475 := power 455191569 892108800 71 1 2 (by decide +kernel)
  have h476 := power 455191569 892108800 73 1 2 (by decide +kernel)
  have h477 := power 455191569 892108800 79 1 2 (by decide +kernel)
  have h478 := scan 455191569 892108800 81 3 (by decide +kernel)
  have h479 := split_prime (n := 455191569) (s := 892108800) (p := 79) (r := 2) (by decide) h478 (fun _ => h477)
  have h480 := split_prime (n := 455191569) (s := 892108800) (p := 77) (r := 2) (by decide) h479 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h481 := split_prime (n := 455191569) (s := 892108800) (p := 75) (r := 2) (by decide) h480 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h482 := split_prime (n := 455191569) (s := 892108800) (p := 73) (r := 2) (by decide) h481 (fun _ => h476)
  have h483 := split_prime (n := 455191569) (s := 892108800) (p := 71) (r := 2) (by decide) h482 (fun _ => h475)
  have h484 := split_prime (n := 455191569) (s := 892108800) (p := 69) (r := 2) (by decide) h483 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h485 := split_prime (n := 455191569) (s := 892108800) (p := 67) (r := 2) (by decide) h484 (fun _ => h474)
  have h486 := split_prime (n := 455191569) (s := 892108800) (p := 65) (r := 2) (by decide) h485 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h487 := split_prime (n := 455191569) (s := 892108800) (p := 63) (r := 2) (by decide) h486 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h488 := split_prime (n := 455191569) (s := 892108800) (p := 61) (r := 2) (by decide) h487 (fun _ => h473)
  have h489 := split_prime (n := 455191569) (s := 892108800) (p := 59) (r := 2) (by decide) h488 (fun _ => h472)
  have h490 := split_prime (n := 455191569) (s := 892108800) (p := 57) (r := 2) (by decide) h489 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h491 := split_prime (n := 455191569) (s := 892108800) (p := 55) (r := 2) (by decide) h490 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h492 := split_prime (n := 455191569) (s := 892108800) (p := 53) (r := 2) (by decide) h491 (fun _ => h471)
  have h493 := split_prime (n := 455191569) (s := 892108800) (p := 51) (r := 2) (by decide) h492 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h494 := split_prime (n := 455191569) (s := 892108800) (p := 49) (r := 2) (by decide) h493 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h495 := power 9684927 18585600 47 2 3 (by decide +kernel)
  have h496 := split_power (n := 9684927) (s := 18585600) (p := 47) (e := 1) (r := 3) h494 h495
  have h497 := power 9684927 18585600 53 1 3 (by decide +kernel)
  have h498 := power 571410693 1115136000 61 1 2 (by decide +kernel)
  have h499 := power 571410693 1115136000 67 1 2 (by decide +kernel)
  have h500 := scan 571410693 1115136000 69 3 (by decide +kernel)
  have h501 := split_prime (n := 571410693) (s := 1115136000) (p := 67) (r := 2) (by decide) h500 (fun _ => h499)
  have h502 := split_prime (n := 571410693) (s := 1115136000) (p := 65) (r := 2) (by decide) h501 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h503 := split_prime (n := 571410693) (s := 1115136000) (p := 63) (r := 2) (by decide) h502 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h504 := split_prime (n := 571410693) (s := 1115136000) (p := 61) (r := 2) (by decide) h503 (fun _ => h498)
  have h505 := power 9684927 18585600 59 2 3 (by decide +kernel)
  have h506 := split_power (n := 9684927) (s := 18585600) (p := 59) (e := 1) (r := 3) h504 h505
  have h507 := power 9684927 18585600 61 1 3 (by decide +kernel)
  have h508 := power 648890109 1263820800 71 1 2 (by decide +kernel)
  have h509 := power 648890109 1263820800 73 1 2 (by decide +kernel)
  have h510 := scan 648890109 1263820800 75 3 (by decide +kernel)
  have h511 := split_prime (n := 648890109) (s := 1263820800) (p := 73) (r := 2) (by decide) h510 (fun _ => h509)
  have h512 := split_prime (n := 648890109) (s := 1263820800) (p := 71) (r := 2) (by decide) h511 (fun _ => h508)
  have h513 := split_prime (n := 648890109) (s := 1263820800) (p := 69) (r := 2) (by decide) h512 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h514 := power 9684927 18585600 67 2 3 (by decide +kernel)
  have h515 := split_power (n := 9684927) (s := 18585600) (p := 67) (e := 1) (r := 3) h513 h514
  have h516 := scan 9684927 18585600 69 4 (by decide +kernel)
  have h517 := split_prime (n := 9684927) (s := 18585600) (p := 67) (r := 3) (by decide) h516 (fun _ => h515)
  have h518 := split_prime (n := 9684927) (s := 18585600) (p := 65) (r := 3) (by decide) h517 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h519 := split_prime (n := 9684927) (s := 18585600) (p := 63) (r := 3) (by decide) h518 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h520 := split_prime (n := 9684927) (s := 18585600) (p := 61) (r := 3) (by decide) h519 (fun _ => h507)
  have h521 := split_prime (n := 9684927) (s := 18585600) (p := 59) (r := 3) (by decide) h520 (fun _ => h506)
  have h522 := split_prime (n := 9684927) (s := 18585600) (p := 57) (r := 3) (by decide) h521 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h523 := split_prime (n := 9684927) (s := 18585600) (p := 55) (r := 3) (by decide) h522 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h524 := split_prime (n := 9684927) (s := 18585600) (p := 53) (r := 3) (by decide) h523 (fun _ => h497)
  have h525 := split_prime (n := 9684927) (s := 18585600) (p := 51) (r := 3) (by decide) h524 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h526 := split_prime (n := 9684927) (s := 18585600) (p := 49) (r := 3) (by decide) h525 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h527 := split_prime (n := 9684927) (s := 18585600) (p := 47) (r := 3) (by decide) h526 (fun _ => h496)
  have h528 := split_prime (n := 9684927) (s := 18585600) (p := 45) (r := 3) (by decide) h527 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h529 := split_prime (n := 9684927) (s := 18585600) (p := 43) (r := 3) (by decide) h528 (fun _ => h470)
  have h530 := split_prime (n := 9684927) (s := 18585600) (p := 41) (r := 3) (by decide) h529 (fun _ => h414)
  have h531 := split_prime (n := 9684927) (s := 18585600) (p := 39) (r := 3) (by decide) h530 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h532 := split_prime (n := 9684927) (s := 18585600) (p := 37) (r := 3) (by decide) h531 (fun _ => h413)
  have h533 := split_prime (n := 9684927) (s := 18585600) (p := 35) (r := 3) (by decide) h532 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h534 := split_prime (n := 9684927) (s := 18585600) (p := 33) (r := 3) (by decide) h533 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h535 := power 312417 580800 31 2 4 (by decide +kernel)
  have h536 := split_power (n := 312417) (s := 580800) (p := 31) (e := 1) (r := 4) h534 h535
  have h537 := power 312417 580800 37 1 4 (by decide +kernel)
  have h538 := power 312417 580800 41 1 4 (by decide +kernel)
  have h539 := power 13433931 25555200 47 1 3 (by decide +kernel)
  have h540 := power 13433931 25555200 53 1 3 (by decide +kernel)
  have h541 := power 13433931 25555200 59 1 3 (by decide +kernel)
  have h542 := scan 13433931 25555200 61 4 (by decide +kernel)
  have h543 := split_prime (n := 13433931) (s := 25555200) (p := 59) (r := 3) (by decide) h542 (fun _ => h541)
  have h544 := split_prime (n := 13433931) (s := 25555200) (p := 57) (r := 3) (by decide) h543 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h545 := split_prime (n := 13433931) (s := 25555200) (p := 55) (r := 3) (by decide) h544 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h546 := split_prime (n := 13433931) (s := 25555200) (p := 53) (r := 3) (by decide) h545 (fun _ => h540)
  have h547 := split_prime (n := 13433931) (s := 25555200) (p := 51) (r := 3) (by decide) h546 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h548 := split_prime (n := 13433931) (s := 25555200) (p := 49) (r := 3) (by decide) h547 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h549 := split_prime (n := 13433931) (s := 25555200) (p := 47) (r := 3) (by decide) h548 (fun _ => h539)
  have h550 := split_prime (n := 13433931) (s := 25555200) (p := 45) (r := 3) (by decide) h549 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h551 := power 312417 580800 43 2 4 (by decide +kernel)
  have h552 := split_power (n := 312417) (s := 580800) (p := 43) (e := 1) (r := 4) h550 h551
  have h553 := power 312417 580800 47 1 4 (by decide +kernel)
  have h554 := scan 312417 580800 49 5 (by decide +kernel)
  have h555 := split_prime (n := 312417) (s := 580800) (p := 47) (r := 4) (by decide) h554 (fun _ => h553)
  have h556 := split_prime (n := 312417) (s := 580800) (p := 45) (r := 4) (by decide) h555 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h557 := split_prime (n := 312417) (s := 580800) (p := 43) (r := 4) (by decide) h556 (fun _ => h552)
  have h558 := split_prime (n := 312417) (s := 580800) (p := 41) (r := 4) (by decide) h557 (fun _ => h538)
  have h559 := split_prime (n := 312417) (s := 580800) (p := 39) (r := 4) (by decide) h558 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h560 := split_prime (n := 312417) (s := 580800) (p := 37) (r := 4) (by decide) h559 (fun _ => h537)
  have h561 := split_prime (n := 312417) (s := 580800) (p := 35) (r := 4) (by decide) h560 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h562 := split_prime (n := 312417) (s := 580800) (p := 33) (r := 4) (by decide) h561 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h563 := split_prime (n := 312417) (s := 580800) (p := 31) (r := 4) (by decide) h562 (fun _ => h536)
  have h564 := power 9060093 16862560 31 1 4 (by decide +kernel)
  have h565 := power 9060093 16862560 37 1 4 (by decide +kernel)
  have h566 := power 9060093 16862560 41 1 4 (by decide +kernel)
  have h567 := power 389583999 741952640 47 1 3 (by decide +kernel)
  have h568 := scan 389583999 741952640 49 4 (by decide +kernel)
  have h569 := split_prime (n := 389583999) (s := 741952640) (p := 47) (r := 3) (by decide) h568 (fun _ => h567)
  have h570 := split_prime (n := 389583999) (s := 741952640) (p := 45) (r := 3) (by decide) h569 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h571 := power 9060093 16862560 43 2 4 (by decide +kernel)
  have h572 := split_power (n := 9060093) (s := 16862560) (p := 43) (e := 1) (r := 4) h570 h571
  have h573 := scan 9060093 16862560 45 5 (by decide +kernel)
  have h574 := split_prime (n := 9060093) (s := 16862560) (p := 43) (r := 4) (by decide) h573 (fun _ => h572)
  have h575 := split_prime (n := 9060093) (s := 16862560) (p := 41) (r := 4) (by decide) h574 (fun _ => h566)
  have h576 := split_prime (n := 9060093) (s := 16862560) (p := 39) (r := 4) (by decide) h575 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h577 := split_prime (n := 9060093) (s := 16862560) (p := 37) (r := 4) (by decide) h576 (fun _ => h565)
  have h578 := split_prime (n := 9060093) (s := 16862560) (p := 35) (r := 4) (by decide) h577 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h579 := split_prime (n := 9060093) (s := 16862560) (p := 33) (r := 4) (by decide) h578 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h580 := split_prime (n := 9060093) (s := 16862560) (p := 31) (r := 4) (by decide) h579 (fun _ => h564)
  have h581 := power 10773 19360 29 3 5 (by decide +kernel)
  have h582 := split_power (n := 10773) (s := 19360) (p := 29) (e := 2) (r := 5) h580 h581
  have h583 := split_power (n := 10773) (s := 19360) (p := 29) (e := 1) (r := 5) h563 h582
  have h584 := power 333963 619520 37 1 4 (by decide +kernel)
  have h585 := power 333963 619520 41 1 4 (by decide +kernel)
  have h586 := scan 674939223 1308426240 49 3 (by decide +kernel)
  have h587 := power 14360409 27258880 47 2 3 (by decide +kernel)
  have h588 := split_power (n := 14360409) (s := 27258880) (p := 47) (e := 1) (r := 3) h586 h587
  have h589 := power 14360409 27258880 53 1 3 (by decide +kernel)
  have h590 := power 14360409 27258880 59 1 3 (by decide +kernel)
  have h591 := scan 14360409 27258880 61 4 (by decide +kernel)
  have h592 := split_prime (n := 14360409) (s := 27258880) (p := 59) (r := 3) (by decide) h591 (fun _ => h590)
  have h593 := split_prime (n := 14360409) (s := 27258880) (p := 57) (r := 3) (by decide) h592 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h594 := split_prime (n := 14360409) (s := 27258880) (p := 55) (r := 3) (by decide) h593 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h595 := split_prime (n := 14360409) (s := 27258880) (p := 53) (r := 3) (by decide) h594 (fun _ => h589)
  have h596 := split_prime (n := 14360409) (s := 27258880) (p := 51) (r := 3) (by decide) h595 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h597 := split_prime (n := 14360409) (s := 27258880) (p := 49) (r := 3) (by decide) h596 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h598 := split_prime (n := 14360409) (s := 27258880) (p := 47) (r := 3) (by decide) h597 (fun _ => h588)
  have h599 := split_prime (n := 14360409) (s := 27258880) (p := 45) (r := 3) (by decide) h598 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h600 := power 333963 619520 43 2 4 (by decide +kernel)
  have h601 := split_power (n := 333963) (s := 619520) (p := 43) (e := 1) (r := 4) h599 h600
  have h602 := power 333963 619520 47 1 4 (by decide +kernel)
  have h603 := scan 333963 619520 49 5 (by decide +kernel)
  have h604 := split_prime (n := 333963) (s := 619520) (p := 47) (r := 4) (by decide) h603 (fun _ => h602)
  have h605 := split_prime (n := 333963) (s := 619520) (p := 45) (r := 4) (by decide) h604 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h606 := split_prime (n := 333963) (s := 619520) (p := 43) (r := 4) (by decide) h605 (fun _ => h601)
  have h607 := split_prime (n := 333963) (s := 619520) (p := 41) (r := 4) (by decide) h606 (fun _ => h585)
  have h608 := split_prime (n := 333963) (s := 619520) (p := 39) (r := 4) (by decide) h607 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h609 := split_prime (n := 333963) (s := 619520) (p := 37) (r := 4) (by decide) h608 (fun _ => h584)
  have h610 := split_prime (n := 333963) (s := 619520) (p := 35) (r := 4) (by decide) h609 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h611 := split_prime (n := 333963) (s := 619520) (p := 33) (r := 4) (by decide) h610 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h612 := power 10773 19360 31 2 5 (by decide +kernel)
  have h613 := split_power (n := 10773) (s := 19360) (p := 31) (e := 1) (r := 5) h611 h612
  have h614 := power 10773 19360 37 1 5 (by decide +kernel)
  have h615 := power 10773 19360 41 1 5 (by decide +kernel)
  have h616 := scan 10773 19360 43 6 (by decide +kernel)
  have h617 := split_prime (n := 10773) (s := 19360) (p := 41) (r := 5) (by decide) h616 (fun _ => h615)
  have h618 := split_prime (n := 10773) (s := 19360) (p := 39) (r := 5) (by decide) h617 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h619 := split_prime (n := 10773) (s := 19360) (p := 37) (r := 5) (by decide) h618 (fun _ => h614)
  have h620 := split_prime (n := 10773) (s := 19360) (p := 35) (r := 5) (by decide) h619 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h621 := split_prime (n := 10773) (s := 19360) (p := 33) (r := 5) (by decide) h620 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h622 := split_prime (n := 10773) (s := 19360) (p := 31) (r := 5) (by decide) h621 (fun _ => h613)
  have h623 := split_prime (n := 10773) (s := 19360) (p := 29) (r := 5) (by decide) h622 (fun _ => h583)
  have h624 := split_prime (n := 10773) (s := 19360) (p := 27) (r := 5) (by decide) h623 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h625 := split_prime (n := 10773) (s := 19360) (p := 25) (r := 5) (by decide) h624 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h626 := split_prime (n := 10773) (s := 19360) (p := 23) (r := 5) (by decide) h625 (fun _ => h412)
  have h627 := split_prime (n := 10773) (s := 19360) (p := 21) (r := 5) (by decide) h626 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h628 := power 204687 368808 23 1 5 (by decide +kernel)
  have h629 := power 204687 368808 29 1 5 (by decide +kernel)
  have h630 := scan 204687 368808 31 6 (by decide +kernel)
  have h631 := split_prime (n := 204687) (s := 368808) (p := 29) (r := 5) (by decide) h630 (fun _ => h629)
  have h632 := split_prime (n := 204687) (s := 368808) (p := 27) (r := 5) (by decide) h631 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h633 := split_prime (n := 204687) (s := 368808) (p := 25) (r := 5) (by decide) h632 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h634 := split_prime (n := 204687) (s := 368808) (p := 23) (r := 5) (by decide) h633 (fun _ => h628)
  have h635 := split_prime (n := 204687) (s := 368808) (p := 21) (r := 5) (by decide) h634 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h636 := power 567 968 19 3 6 (by decide +kernel)
  have h637 := split_power (n := 567) (s := 968) (p := 19) (e := 2) (r := 6) h635 h636
  have h638 := split_power (n := 567) (s := 968) (p := 19) (e := 1) (r := 6) h627 h637
  have h639 := power 433782783 847503360 43 1 2 (by decide +kernel)
  have h640 := power 433782783 847503360 47 1 2 (by decide +kernel)
  have h641 := power 433782783 847503360 53 1 2 (by decide +kernel)
  have h642 := power 433782783 847503360 59 1 2 (by decide +kernel)
  have h643 := power 433782783 847503360 61 1 2 (by decide +kernel)
  have h644 := power 433782783 847503360 67 1 2 (by decide +kernel)
  have h645 := scan 433782783 847503360 69 3 (by decide +kernel)
  have h646 := split_prime (n := 433782783) (s := 847503360) (p := 67) (r := 2) (by decide) h645 (fun _ => h644)
  have h647 := split_prime (n := 433782783) (s := 847503360) (p := 65) (r := 2) (by decide) h646 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h648 := split_prime (n := 433782783) (s := 847503360) (p := 63) (r := 2) (by decide) h647 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h649 := split_prime (n := 433782783) (s := 847503360) (p := 61) (r := 2) (by decide) h648 (fun _ => h643)
  have h650 := split_prime (n := 433782783) (s := 847503360) (p := 59) (r := 2) (by decide) h649 (fun _ => h642)
  have h651 := split_prime (n := 433782783) (s := 847503360) (p := 57) (r := 2) (by decide) h650 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h652 := split_prime (n := 433782783) (s := 847503360) (p := 55) (r := 2) (by decide) h651 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h653 := split_prime (n := 433782783) (s := 847503360) (p := 53) (r := 2) (by decide) h652 (fun _ => h641)
  have h654 := split_prime (n := 433782783) (s := 847503360) (p := 51) (r := 2) (by decide) h653 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h655 := split_prime (n := 433782783) (s := 847503360) (p := 49) (r := 2) (by decide) h654 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h656 := split_prime (n := 433782783) (s := 847503360) (p := 47) (r := 2) (by decide) h655 (fun _ => h640)
  have h657 := split_prime (n := 433782783) (s := 847503360) (p := 45) (r := 2) (by decide) h656 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h658 := split_prime (n := 433782783) (s := 847503360) (p := 43) (r := 2) (by decide) h657 (fun _ => h639)
  have h659 := split_jump (n := 433782783) (s := 847503360) (p := 39) (B := 41) (r := 2) (by decide) (by decide) h658
  have h660 := power 11723859 22302720 37 2 3 (by decide +kernel)
  have h661 := split_power (n := 11723859) (s := 22302720) (p := 37) (e := 1) (r := 3) h659 h660
  have h662 := power 11723859 22302720 41 1 3 (by decide +kernel)
  have h663 := power 11723859 22302720 43 1 3 (by decide +kernel)
  have h664 := scan 11723859 22302720 45 4 (by decide +kernel)
  have h665 := split_prime (n := 11723859) (s := 22302720) (p := 43) (r := 3) (by decide) h664 (fun _ => h663)
  have h666 := split_prime (n := 11723859) (s := 22302720) (p := 41) (r := 3) (by decide) h665 (fun _ => h662)
  have h667 := split_prime (n := 11723859) (s := 22302720) (p := 39) (r := 3) (by decide) h666 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h668 := split_prime (n := 11723859) (s := 22302720) (p := 37) (r := 3) (by decide) h667 (fun _ => h661)
  have h669 := split_prime (n := 11723859) (s := 22302720) (p := 35) (r := 3) (by decide) h668 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h670 := split_prime (n := 11723859) (s := 22302720) (p := 33) (r := 3) (by decide) h669 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h671 := power 378189 696960 31 2 4 (by decide +kernel)
  have h672 := split_power (n := 378189) (s := 696960) (p := 31) (e := 1) (r := 4) h670 h671
  have h673 := power 378189 696960 37 1 4 (by decide +kernel)
  have h674 := scan 378189 696960 39 5 (by decide +kernel)
  have h675 := split_prime (n := 378189) (s := 696960) (p := 37) (r := 4) (by decide) h674 (fun _ => h673)
  have h676 := split_prime (n := 378189) (s := 696960) (p := 35) (r := 4) (by decide) h675 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h677 := split_prime (n := 378189) (s := 696960) (p := 33) (r := 4) (by decide) h676 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h678 := split_prime (n := 378189) (s := 696960) (p := 31) (r := 4) (by decide) h677 (fun _ => h672)
  have h679 := power 10967481 20235072 31 1 4 (by decide +kernel)
  have h680 := scan 10967481 20235072 33 5 (by decide +kernel)
  have h681 := split_prime (n := 10967481) (s := 20235072) (p := 31) (r := 4) (by decide) h680 (fun _ => h679)
  have h682 := power 13041 23232 29 3 5 (by decide +kernel)
  have h683 := split_power (n := 13041) (s := 23232) (p := 29) (e := 2) (r := 5) h681 h682
  have h684 := split_power (n := 13041) (s := 23232) (p := 29) (e := 1) (r := 5) h678 h683
  have h685 := power 14958027 28250112 41 1 3 (by decide +kernel)
  have h686 := scan 643195161 1243004928 45 3 (by decide +kernel)
  have h687 := power 14958027 28250112 43 2 3 (by decide +kernel)
  have h688 := split_power (n := 14958027) (s := 28250112) (p := 43) (e := 1) (r := 3) h686 h687
  have h689 := scan 14958027 28250112 45 4 (by decide +kernel)
  have h690 := split_prime (n := 14958027) (s := 28250112) (p := 43) (r := 3) (by decide) h689 (fun _ => h688)
  have h691 := split_prime (n := 14958027) (s := 28250112) (p := 41) (r := 3) (by decide) h690 (fun _ => h685)
  have h692 := split_prime (n := 14958027) (s := 28250112) (p := 39) (r := 3) (by decide) h691 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h693 := power 404271 743424 37 2 4 (by decide +kernel)
  have h694 := split_power (n := 404271) (s := 743424) (p := 37) (e := 1) (r := 4) h692 h693
  have h695 := power 404271 743424 41 1 4 (by decide +kernel)
  have h696 := scan 404271 743424 43 5 (by decide +kernel)
  have h697 := split_prime (n := 404271) (s := 743424) (p := 41) (r := 4) (by decide) h696 (fun _ => h695)
  have h698 := split_prime (n := 404271) (s := 743424) (p := 39) (r := 4) (by decide) h697 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h699 := split_prime (n := 404271) (s := 743424) (p := 37) (r := 4) (by decide) h698 (fun _ => h694)
  have h700 := split_prime (n := 404271) (s := 743424) (p := 35) (r := 4) (by decide) h699 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h701 := split_prime (n := 404271) (s := 743424) (p := 33) (r := 4) (by decide) h700 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h702 := power 13041 23232 31 2 5 (by decide +kernel)
  have h703 := split_power (n := 13041) (s := 23232) (p := 31) (e := 1) (r := 5) h701 h702
  have h704 := scan 13041 23232 33 6 (by decide +kernel)
  have h705 := split_prime (n := 13041) (s := 23232) (p := 31) (r := 5) (by decide) h704 (fun _ => h703)
  have h706 := split_prime (n := 13041) (s := 23232) (p := 29) (r := 5) (by decide) h705 (fun _ => h684)
  have h707 := split_prime (n := 13041) (s := 23232) (p := 27) (r := 5) (by decide) h706 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h708 := split_prime (n := 13041) (s := 23232) (p := 25) (r := 5) (by decide) h707 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h709 := power 567 968 23 2 6 (by decide +kernel)
  have h710 := split_power (n := 567) (s := 968) (p := 23) (e := 1) (r := 6) h708 h709
  have h711 := power 509733 929280 37 1 4 (by decide +kernel)
  have h712 := scan 509733 929280 39 5 (by decide +kernel)
  have h713 := split_prime (n := 509733) (s := 929280) (p := 37) (r := 4) (by decide) h712 (fun _ => h711)
  have h714 := split_prime (n := 509733) (s := 929280) (p := 35) (r := 4) (by decide) h713 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h715 := split_prime (n := 509733) (s := 929280) (p := 33) (r := 4) (by decide) h714 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h716 := power 16443 29040 31 2 5 (by decide +kernel)
  have h717 := split_power (n := 16443) (s := 29040) (p := 31) (e := 1) (r := 5) h715 h716
  have h718 := scan 16443 29040 33 6 (by decide +kernel)
  have h719 := split_prime (n := 16443) (s := 29040) (p := 31) (r := 5) (by decide) h718 (fun _ => h717)
  have h720 := power 567 968 29 2 6 (by decide +kernel)
  have h721 := split_power (n := 567) (s := 968) (p := 29) (e := 1) (r := 6) h719 h720
  have h722 := scan 567 968 31 7 (by decide +kernel)
  have h723 := split_prime (n := 567) (s := 968) (p := 29) (r := 6) (by decide) h722 (fun _ => h721)
  have h724 := split_prime (n := 567) (s := 968) (p := 27) (r := 6) (by decide) h723 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h725 := split_prime (n := 567) (s := 968) (p := 25) (r := 6) (by decide) h724 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h726 := split_prime (n := 567) (s := 968) (p := 23) (r := 6) (by decide) h725 (fun _ => h710)
  have h727 := split_prime (n := 567) (s := 968) (p := 21) (r := 6) (by decide) h726 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h728 := split_prime (n := 567) (s := 968) (p := 19) (r := 6) (by decide) h727 (fun _ => h638)
  have h729 := split_prime (n := 567) (s := 968) (p := 17) (r := 6) (by decide) h728 (fun _ => h46)
  have h730 := split_prime (n := 567) (s := 968) (p := 15) (r := 6) (by decide) h729 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h731 := split_prime (n := 567) (s := 968) (p := 13) (r := 6) (by decide) h730 (fun _ => h24)
  have h732 := split_prime (n := 567) (s := 968) (p := 11) (r := 6) (by decide) h731 (fun _ => h1)
  have h733 := split_prime (n := 567) (s := 968) (p := 9) (r := 6) (by decide) h732 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h734 := power 3969 6897 11 1 6 (by decide +kernel)
  have h735 := power 3969 6897 13 1 6 (by decide +kernel)
  have h736 := power 3969 6897 17 1 6 (by decide +kernel)
  have h737 := power 3969 6897 19 1 6 (by decide +kernel)
  have h738 := power 91287 165528 29 1 5 (by decide +kernel)
  have h739 := power 91287 165528 31 1 5 (by decide +kernel)
  have h740 := scan 91287 165528 33 6 (by decide +kernel)
  have h741 := split_prime (n := 91287) (s := 165528) (p := 31) (r := 5) (by decide) h740 (fun _ => h739)
  have h742 := split_prime (n := 91287) (s := 165528) (p := 29) (r := 5) (by decide) h741 (fun _ => h738)
  have h743 := split_prime (n := 91287) (s := 165528) (p := 27) (r := 5) (by decide) h742 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h744 := split_prime (n := 91287) (s := 165528) (p := 25) (r := 5) (by decide) h743 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h745 := power 3969 6897 23 2 6 (by decide +kernel)
  have h746 := split_power (n := 3969) (s := 6897) (p := 23) (e := 1) (r := 6) h744 h745
  have h747 := scan 3969 6897 25 7 (by decide +kernel)
  have h748 := split_prime (n := 3969) (s := 6897) (p := 23) (r := 6) (by decide) h747 (fun _ => h746)
  have h749 := split_prime (n := 3969) (s := 6897) (p := 21) (r := 6) (by decide) h748 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h750 := split_prime (n := 3969) (s := 6897) (p := 19) (r := 6) (by decide) h749 (fun _ => h737)
  have h751 := split_prime (n := 3969) (s := 6897) (p := 17) (r := 6) (by decide) h750 (fun _ => h736)
  have h752 := split_prime (n := 3969) (s := 6897) (p := 15) (r := 6) (by decide) h751 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h753 := split_prime (n := 3969) (s := 6897) (p := 13) (r := 6) (by decide) h752 (fun _ => h735)
  have h754 := split_prime (n := 3969) (s := 6897) (p := 11) (r := 6) (by decide) h753 (fun _ => h734)
  have h755 := split_prime (n := 3969) (s := 6897) (p := 9) (r := 6) (by decide) h754 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h756 := power 27783 48400 11 1 6 (by decide +kernel)
  have h757 := power 27783 48400 13 1 6 (by decide +kernel)
  have h758 := power 27783 48400 17 1 6 (by decide +kernel)
  have h759 := scan 527877 968000 21 6 (by decide +kernel)
  have h760 := power 27783 48400 19 2 6 (by decide +kernel)
  have h761 := split_power (n := 27783) (s := 48400) (p := 19) (e := 1) (r := 6) h759 h760
  have h762 := power 27783 48400 23 1 6 (by decide +kernel)
  have h763 := scan 27783 48400 25 7 (by decide +kernel)
  have h764 := split_prime (n := 27783) (s := 48400) (p := 23) (r := 6) (by decide) h763 (fun _ => h762)
  have h765 := split_prime (n := 27783) (s := 48400) (p := 21) (r := 6) (by decide) h764 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h766 := split_prime (n := 27783) (s := 48400) (p := 19) (r := 6) (by decide) h765 (fun _ => h761)
  have h767 := split_prime (n := 27783) (s := 48400) (p := 17) (r := 6) (by decide) h766 (fun _ => h758)
  have h768 := split_prime (n := 27783) (s := 48400) (p := 15) (r := 6) (by decide) h767 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h769 := split_prime (n := 27783) (s := 48400) (p := 13) (r := 6) (by decide) h768 (fun _ => h757)
  have h770 := split_prime (n := 27783) (s := 48400) (p := 11) (r := 6) (by decide) h769 (fun _ => h756)
  have h771 := split_prime (n := 27783) (s := 48400) (p := 9) (r := 6) (by decide) h770 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h772 := power 81 121 7 4 7 (by decide +kernel)
  have h773 := split_power (n := 81) (s := 121) (p := 7) (e := 3) (r := 7) h771 h772
  have h774 := split_power (n := 81) (s := 121) (p := 7) (e := 2) (r := 7) h755 h773
  have h775 := split_power (n := 81) (s := 121) (p := 7) (e := 1) (r := 7) h733 h774
  have h776 := power 81 121 11 1 7 (by decide +kernel)
  have h777 := scan 17901 30492 19 6 (by decide +kernel)
  have h778 := power 5782023 10401160 23 1 4 (by decide +kernel)
  have h779 := scan 5782023 10401160 25 5 (by decide +kernel)
  have h780 := split_prime (n := 5782023) (s := 10401160) (p := 23) (r := 4) (by decide) h779 (fun _ => h778)
  have h781 := split_prime (n := 5782023) (s := 10401160) (p := 21) (r := 4) (by decide) h780 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h782 := power 304317 520058 19 2 5 (by decide +kernel)
  have h783 := split_power (n := 304317) (s := 520058) (p := 19) (e := 1) (r := 5) h781 h782
  have h784 := scan 304317 520058 21 6 (by decide +kernel)
  have h785 := split_prime (n := 304317) (s := 520058) (p := 19) (r := 5) (by decide) h784 (fun _ => h783)
  have h786 := power 1053 1694 17 3 6 (by decide +kernel)
  have h787 := split_power (n := 1053) (s := 1694) (p := 17) (e := 2) (r := 6) h785 h786
  have h788 := split_power (n := 1053) (s := 1694) (p := 17) (e := 1) (r := 6) h777 h787
  have h789 := scan 20007 33880 21 6 (by decide +kernel)
  have h790 := power 1053 1694 19 2 6 (by decide +kernel)
  have h791 := split_power (n := 1053) (s := 1694) (p := 19) (e := 1) (r := 6) h789 h790
  have h792 := scan 1053 1694 21 7 (by decide +kernel)
  have h793 := split_prime (n := 1053) (s := 1694) (p := 19) (r := 6) (by decide) h792 (fun _ => h791)
  have h794 := split_prime (n := 1053) (s := 1694) (p := 17) (r := 6) (by decide) h793 (fun _ => h788)
  have h795 := split_prime (n := 1053) (s := 1694) (p := 15) (r := 6) (by decide) h794 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h796 := power 81 121 13 2 7 (by decide +kernel)
  have h797 := split_power (n := 81) (s := 121) (p := 13) (e := 1) (r := 7) h795 h796
  have h798 := scan 81 121 15 8 (by decide +kernel)
  have h799 := split_prime (n := 81) (s := 121) (p := 13) (r := 7) (by decide) h798 (fun _ => h797)
  have h800 := split_prime (n := 81) (s := 121) (p := 11) (r := 7) (by decide) h799 (fun _ => h776)
  have h801 := split_prime (n := 81) (s := 121) (p := 9) (r := 7) (by decide) h800 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h802 := split_prime (n := 81) (s := 121) (p := 7) (r := 7) (by decide) h801 (fun _ => h775)
  exact h802
