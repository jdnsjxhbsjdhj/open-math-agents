import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
The exponent of 3 is 9 and there are 8 distinct primes. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel using Maurizio Parton's reduction (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

namespace OddWeirdNineEightPrimeSearchCoordinates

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


end OddWeirdNineEightPrimeSearchCoordinates

namespace OddWeirdNineEightPrimeSearchCoordinates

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

end OddWeirdNineEightPrimeSearchCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdNineEightPrimeSearchCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdNineEightPrimeSearchCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdNineEightPrimeSearchCoordinates

namespace OddWeirdNineEightPrimeSearchCoordinates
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

end OddWeirdNineEightPrimeSearchCoordinates

namespace OddWeirdNineEightPrimeSearchCoordinates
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

end OddWeirdNineEightPrimeSearchCoordinates






namespace OddWeirdNineEightPrimeSearchTerminal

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

end OddWeirdNineEightPrimeSearchTerminal

namespace OddWeirdNineEightPrimeSearchArithmetic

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

end OddWeirdNineEightPrimeSearchArithmetic

namespace OddWeirdNineEightPrimeSearchFloors

open OddWeirdNineEightPrimeSearchCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdNineEightPrimeSearchArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdNineEightPrimeSearchArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdNineEightPrimeSearchFloors

namespace OddWeirdNineEightPrimeSearchFloors

open OddWeirdNineEightPrimeSearchCoordinates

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

end OddWeirdNineEightPrimeSearchFloors

namespace OddWeirdNineEightPrimeSearchFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdNineEightPrimeSearchArithmetic.primeTest p = true := by
  change (if OddWeirdNineEightPrimeSearchArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdNineEightPrimeSearchArithmetic.primeTest p = true
  by_cases test : OddWeirdNineEightPrimeSearchArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdNineEightPrimeSearchArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdNineEightPrimeSearchArithmetic.primeTest_true]
  · exact OddWeirdNineEightPrimeSearchArithmetic.primeTest_true p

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

end OddWeirdNineEightPrimeSearchFloors

namespace OddWeirdNineEightPrimeSearchArithmetic

open OddWeirdNineEightPrimeSearchCoordinates OddWeirdNineEightPrimeSearchFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdNineEightPrimeSearchTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdNineEightPrimeSearchTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdNineEightPrimeSearchTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdNineEightPrimeSearchTerminal.powerSum q e := by
  rw [divisorSum_append,samePowerSum]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.1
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
  exact (not_le_of_gt candidate.2.1) le

private theorem close_common {n s p r g : ℕ} (tooLarge : 147 ≤ g) (base : g ∣ n) (sigma : g ∣ s) :
    Search n s p r := by
  intro xs _ q e _ _ candidate
  let twice := 2*((n*number xs)*q^e)
  let total := (s*divisorSum xs)*OddWeirdNineEightPrimeSearchTerminal.powerSum q e
  have lt : twice<total := candidate.2.2.2.2.1
  have small : total<twice+147 := candidate.2.2.2.2.2
  have dividesBase : g ∣ twice := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left base _) _) _
  have dividesSigma : g ∣ total := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left sigma _) _
  have diffPos : 0<total-twice := by omega
  have min := Nat.le_of_dvd diffPos (Nat.dvd_sub dividesSigma dividesBase)
  omega

private theorem close_gcd {n s p r : ℕ} (tooLarge : 147 ≤ n.gcd s) : Search n s p r :=
  close_common tooLarge (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem close_power_gcd {n s p e r : ℕ} (tooLarge : 147 ≤ n.gcd s) : Power n s p e r := by
  intro a _
  exact close_common tooLarge (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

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
    have absurd := candidate.2.1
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
  have actual := candidate.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdNineEightPrimeSearchTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdNineEightPrimeSearchTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdNineEightPrimeSearchTerminal.checkTerminal_sound check current.1 current.2.1.le
    current.2.2.1 lower repeated current.2.2.2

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
  decide (147 ≤ n.gcd s) || OddWeirdNineEightPrimeSearchTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdNineEightPrimeSearchTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdNineEightPrimeSearchTerminal.lastPrime_eq current.1 current.2.1.le current.2.2.1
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

private def simpleBounds : State → Bool
  | .scan n s p r =>
      decide (147 ≤ n.gcd s) || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      decide (147 ≤ n.gcd s) || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
      decide (2*(n*p^e) ≤ s*powerSum p e) ||
      decide (1<p ∧ s*p*cachedNumerator (p+2) (r+1) ≤ 2*n*(p-1)*cachedDenominator (p+2) (r+1))

theorem simpleBounds_sound {st : State} (verified : simpleBounds st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | size) | high) | ⟨positive,low⟩)
    · exact close_gcd common
    · exact close_size size
    · exact close_high high
    · exact close_low positive low
  | power n s p e r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | ⟨positive,size⟩) | high) | ⟨positive,low⟩)
    · exact close_power_gcd common
    · exact close_power_size positive size
    · exact close_power_high high
    · exact close_power_low positive low

private def bisectOdd (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => start+2*lo
  | fuel+1, lo, hi =>
      if lo+1 < hi then
        let mid := (lo+hi)/2
        if test (start+2*mid) then bisectOdd test start fuel mid hi
        else bisectOdd test start fuel lo mid
      else start+2*lo

private def prefixHigh (n s p : ℕ) : Bool := decide (2*n*p ≤ s*(1+p))

private def automatic : ℕ → State → Bool
  | _, .scan n s p 0 => terminal n s p
  | 0, st => simpleBounds st
  | fuel+1, .power n s p e r => simpleBounds (.power n s p e r) ||
      (automatic fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) &&
        automatic fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => simpleBounds (.scan n s p (r+1)) ||
      if prefixHigh n s p then
        let high := bisectOdd (prefixHigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
        decide (Odd high) && prefixHigh n s high && automatic fuel (.scan n s (high+2) (r+1))
      else
        decide (Odd p) && automatic fuel (.scan n s (p+2) (r+1)) &&
          (if primeFast p then automatic fuel (.power n s p 1 r) else true)

theorem automatic_sound {fuel : ℕ} {st : State} (verified : automatic fuel st = true) :
    st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r => exact simpleBounds_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r => exact simpleBounds_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [automatic,Bool.or_eq_true,Bool.and_eq_true] at verified
      rcases verified with simple | branch
      · exact simpleBounds_sound simple
      · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r =>
        simp only [automatic,Bool.or_eq_true] at verified
        rcases verified with simple | branch
        · exact simpleBounds_sound simple
        · by_cases upper : prefixHigh n s p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at branch
            exact split_jump branch.1.1 branch.1.2 (ih branch.2)
          · simp only [if_neg upper,Bool.and_eq_true,decide_eq_true_eq] at branch
            apply split_prime branch.1.1 (ih branch.1.2)
            intro prime
            exact ih (by simpa only [if_pos ((primeFast_true p).mpr prime)] using branch.2)

open OddWeirdNineEightPrimeSearchCoordinates OddWeirdNineEightPrimeSearchFloors ArithmeticFunction Finset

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

theorem noFiveTinyImpossible {b q e : ℕ} {allowed : ℕ → Prop}
    (branches : ∀ r : ℕ, 4 ≤ r → r ≤ 11 → allowed (r+2) → Search (3^b.factorization 3) (powerSum 3 (b.factorization 3)) 7 r)
    (vLo : 8 ≤ b.factorization 3) (noFive : ¬ 5 ∣ b)
    (base : 1 < b) (prime : q.Prime) (coprime : b.Coprime q)
    (largest : ∀ p ∈ b.primeFactors, p < q) (repeatPower : 2 ≤ e)
    (odd : Odd (b*q^e)) (many : 5 < (b*q^e).primeFactors.card)
    (count : allowed (b*q^e).primeFactors.card)
    (smallDeficiency : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (primeEq : (q : ℤ) = 2*(∑ d ∈ b.properDivisors, (d : ℤ))/
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))+2)
    (bound : b*q^e < 10^21)
    (excessPositive : 0 < (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ))
    (excessSmall : (sigma 1 (b*q^e) : ℤ)-2*((b*q^e:ℕ):ℤ) < 147) : False := by
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  obtain ⟨ys,coords,slotsLo,fits,_⟩ := noFiveBase three noFive prime largest repeatPower odd many
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^b.factorization 3*number ys = b := by
    simpa only [coords,number_cons] using numCoordinates
  have slotsHi : ys.length ≤ 11 := by
    by_contra! above
    have right := minimum_le fits (last_repeated ys repeatPower)
    simp only [List.length_append,List.length_singleton,totalNumber] at right
    have minTail := (minimum_mono_length (p:=7) (by decide)) (show 13≤ys.length+1 by omega)
    have minThree := Nat.pow_le_pow_right (by decide : 0<3) vLo
    have huge : 10^21 ≤ 3^8*minimum 7 13 := by decide +kernel
    have final : 3^8*minimum 7 13 ≤ b*q^e := by
      simpa only [← Nat.mul_assoc,num] using Nat.mul_le_mul minThree (minTail.trans right)
    exact bound.not_ge (huge.trans final)
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdNineEightPrimeSearchTerminal.powerSum q e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      samePowerSum,powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q e := by
    refine ⟨?_,?_,?_,bound,?_,?_⟩
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdNineEightPrimeSearchTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdNineEightPrimeSearchTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  have card : (b*q^e).primeFactors.card = ys.length+2 := by
    rw [Nat.primeFactors_mul bPos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : e ≠ 0) prime, Finset.union_singleton]
    rw [Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)]
    have baseCard := primeCoordinates_length b
    rw [coords,List.length_cons] at baseCard
    omega
  have fitsCount : allowed (ys.length+2) := card ▸ count
  apply branches _ slotsLo slotsHi fitsCount ys rfl q e repeatPower fits
  simpa only [num,sumB] using candidate

end OddWeirdNineEightPrimeSearchArithmetic

open OddWeirdNineEightPrimeSearchArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem withoutSeven : (State.scan 19683 29524 9 6).Closed := by
  -- The reduction's state type is private. Its two constructors select a
  -- search starting at p, or a power of p with exponent at least e.
  let scan (n s p r : ℕ) := @automatic_sound 1500 (by left; exact n; exact s; exact p; exact r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (by right; exact n; exact s; exact p; exact e; exact r)
  have h1 := scan 47849373 89280576 19 3 (by decide +kernel)
  have h2 := scan 813439341 1522729824 19 3 (by decide +kernel)
  have h3 := power 2814669 4960032 17 3 3 (by decide +kernel)
  have h4 := split_power (n := 2814669) (s := 4960032) (p := 17) (e := 2) (r := 3) h2 h3
  have h5 := split_power (n := 2814669) (s := 4960032) (p := 17) (e := 1) (r := 3) h1 h4
  have h6 := scan 53478711 99200640 21 3 (by decide +kernel)
  have h7 := power 2814669 4960032 19 2 3 (by decide +kernel)
  have h8 := split_power (n := 2814669) (s := 4960032) (p := 19) (e := 1) (r := 3) h6 h7
  have h9 := scan 2814669 4960032 21 4 (by decide +kernel)
  have h10 := split_prime (n := 2814669) (s := 4960032) (p := 19) (r := 3) (by decide) h9 (fun _ => h8)
  have h11 := split_prime (n := 2814669) (s := 4960032) (p := 17) (r := 3) (by decide) h10 (fun _ => h5)
  have h12 := split_prime (n := 2814669) (s := 4960032) (p := 15) (r := 3) (by decide) h11 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h13 := scan 36590697 64834704 15 4 (by decide +kernel)
  have h14 := power 216513 354288 13 3 4 (by decide +kernel)
  have h15 := split_power (n := 216513) (s := 354288) (p := 13) (e := 2) (r := 4) h13 h14
  have h16 := split_power (n := 216513) (s := 354288) (p := 13) (e := 1) (r := 4) h12 h15
  have h17 := scan 216513 354288 15 5 (by decide +kernel)
  have h18 := split_prime (n := 216513) (s := 354288) (p := 13) (r := 4) (by decide) h17 (fun _ => h16)
  have h19 := power 19683 29524 11 2 5 (by decide +kernel)
  have h20 := split_power (n := 19683) (s := 29524) (p := 11) (e := 1) (r := 5) h18 h19
  have h21 := scan 255879 413336 15 5 (by decide +kernel)
  have h22 := power 19683 29524 13 2 5 (by decide +kernel)
  have h23 := split_power (n := 19683) (s := 29524) (p := 13) (e := 1) (r := 5) h21 h22
  have h24 := scan 19683 29524 15 6 (by decide +kernel)
  have h25 := split_prime (n := 19683) (s := 29524) (p := 13) (r := 5) (by decide) h24 (fun _ => h23)
  have h26 := split_prime (n := 19683) (s := 29524) (p := 11) (r := 5) (by decide) h25 (fun _ => h20)
  have h27 := split_prime (n := 19683) (s := 29524) (p := 9) (r := 5) (by decide) h26 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h27

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singleSeven : (State.scan 137781 236192 9 5).Closed := by
  -- The reduction's state type is private. Its two constructors select a
  -- search starting at p, or a power of p with exponent at least e.
  let scan (n s p r : ℕ) := @automatic_sound 1500 (by left; exact n; exact s; exact p; exact r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (by right; exact n; exact s; exact p; exact e; exact r)
  have h1 := power 1515591 2834304 17 1 3 (by decide +kernel)
  have h2 := power 28796229 56686080 67 1 2 (by decide +kernel)
  have h3 := power 28796229 56686080 71 1 2 (by decide +kernel)
  have h4 := power 28796229 56686080 73 1 2 (by decide +kernel)
  have h5 := power 28796229 56686080 79 1 2 (by decide +kernel)
  have h6 := power 28796229 56686080 83 1 2 (by decide +kernel)
  have h7 := power 28796229 56686080 89 1 2 (by decide +kernel)
  have h8 := power 28796229 56686080 97 1 2 (by decide +kernel)
  have h9 := power 28796229 56686080 101 1 2 (by decide +kernel)
  have h10 := power 2966011587 5895352320 163 1 1 (by decide +kernel)
  have h11 := power 2966011587 5895352320 167 1 1 (by decide +kernel)
  have h12 := power 2966011587 5895352320 173 1 1 (by decide +kernel)
  have h13 := power 2966011587 5895352320 179 1 1 (by decide +kernel)
  have h14 := power 2966011587 5895352320 181 1 1 (by decide +kernel)
  have h15 := power 2966011587 5895352320 191 1 1 (by decide +kernel)
  have h16 := power 2966011587 5895352320 193 1 1 (by decide +kernel)
  have h17 := scan 2966011587 5895352320 195 2 (by decide +kernel)
  have h18 := split_prime (n := 2966011587) (s := 5895352320) (p := 193) (r := 1) (by decide) h17 (fun _ => h16)
  have h19 := split_prime (n := 2966011587) (s := 5895352320) (p := 191) (r := 1) (by decide) h18 (fun _ => h15)
  have h20 := split_prime (n := 2966011587) (s := 5895352320) (p := 189) (r := 1) (by decide) h19 (fun hp => False.elim ((by decide : ¬ Nat.Prime 189) hp))
  have h21 := split_prime (n := 2966011587) (s := 5895352320) (p := 187) (r := 1) (by decide) h20 (fun hp => False.elim ((by decide : ¬ Nat.Prime 187) hp))
  have h22 := split_prime (n := 2966011587) (s := 5895352320) (p := 185) (r := 1) (by decide) h21 (fun hp => False.elim ((by decide : ¬ Nat.Prime 185) hp))
  have h23 := split_prime (n := 2966011587) (s := 5895352320) (p := 183) (r := 1) (by decide) h22 (fun hp => False.elim ((by decide : ¬ Nat.Prime 183) hp))
  have h24 := split_prime (n := 2966011587) (s := 5895352320) (p := 181) (r := 1) (by decide) h23 (fun _ => h14)
  have h25 := split_prime (n := 2966011587) (s := 5895352320) (p := 179) (r := 1) (by decide) h24 (fun _ => h13)
  have h26 := split_prime (n := 2966011587) (s := 5895352320) (p := 177) (r := 1) (by decide) h25 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h27 := split_prime (n := 2966011587) (s := 5895352320) (p := 175) (r := 1) (by decide) h26 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h28 := split_prime (n := 2966011587) (s := 5895352320) (p := 173) (r := 1) (by decide) h27 (fun _ => h12)
  have h29 := split_prime (n := 2966011587) (s := 5895352320) (p := 171) (r := 1) (by decide) h28 (fun hp => False.elim ((by decide : ¬ Nat.Prime 171) hp))
  have h30 := split_prime (n := 2966011587) (s := 5895352320) (p := 169) (r := 1) (by decide) h29 (fun hp => False.elim ((by decide : ¬ Nat.Prime 169) hp))
  have h31 := split_prime (n := 2966011587) (s := 5895352320) (p := 167) (r := 1) (by decide) h30 (fun _ => h11)
  have h32 := split_prime (n := 2966011587) (s := 5895352320) (p := 165) (r := 1) (by decide) h31 (fun hp => False.elim ((by decide : ¬ Nat.Prime 165) hp))
  have h33 := split_prime (n := 2966011587) (s := 5895352320) (p := 163) (r := 1) (by decide) h32 (fun _ => h10)
  have h34 := split_prime (n := 2966011587) (s := 5895352320) (p := 161) (r := 1) (by decide) h33 (fun hp => False.elim ((by decide : ¬ Nat.Prime 161) hp))
  have h35 := split_jump (n := 2966011587) (s := 5895352320) (p := 105) (B := 159) (r := 1) (by decide) (by decide) h34
  have h36 := power 28796229 56686080 103 2 2 (by decide +kernel)
  have h37 := split_power (n := 28796229) (s := 56686080) (p := 103) (e := 1) (r := 2) h35 h36
  have h38 := power 28796229 56686080 107 1 2 (by decide +kernel)
  have h39 := power 28796229 56686080 109 1 2 (by decide +kernel)
  have h40 := power 28796229 56686080 113 1 2 (by decide +kernel)
  have h41 := power 28796229 56686080 127 1 2 (by decide +kernel)
  have h42 := power 28796229 56686080 131 1 2 (by decide +kernel)
  have h43 := power 28796229 56686080 137 1 2 (by decide +kernel)
  have h44 := power 28796229 56686080 139 1 2 (by decide +kernel)
  have h45 := power 28796229 56686080 149 1 2 (by decide +kernel)
  have h46 := scan 28796229 56686080 151 3 (by decide +kernel)
  have h47 := split_prime (n := 28796229) (s := 56686080) (p := 149) (r := 2) (by decide) h46 (fun _ => h45)
  have h48 := split_prime (n := 28796229) (s := 56686080) (p := 147) (r := 2) (by decide) h47 (fun hp => False.elim ((by decide : ¬ Nat.Prime 147) hp))
  have h49 := split_prime (n := 28796229) (s := 56686080) (p := 145) (r := 2) (by decide) h48 (fun hp => False.elim ((by decide : ¬ Nat.Prime 145) hp))
  have h50 := split_prime (n := 28796229) (s := 56686080) (p := 143) (r := 2) (by decide) h49 (fun hp => False.elim ((by decide : ¬ Nat.Prime 143) hp))
  have h51 := split_prime (n := 28796229) (s := 56686080) (p := 141) (r := 2) (by decide) h50 (fun hp => False.elim ((by decide : ¬ Nat.Prime 141) hp))
  have h52 := split_prime (n := 28796229) (s := 56686080) (p := 139) (r := 2) (by decide) h51 (fun _ => h44)
  have h53 := split_prime (n := 28796229) (s := 56686080) (p := 137) (r := 2) (by decide) h52 (fun _ => h43)
  have h54 := split_prime (n := 28796229) (s := 56686080) (p := 135) (r := 2) (by decide) h53 (fun hp => False.elim ((by decide : ¬ Nat.Prime 135) hp))
  have h55 := split_prime (n := 28796229) (s := 56686080) (p := 133) (r := 2) (by decide) h54 (fun hp => False.elim ((by decide : ¬ Nat.Prime 133) hp))
  have h56 := split_prime (n := 28796229) (s := 56686080) (p := 131) (r := 2) (by decide) h55 (fun _ => h42)
  have h57 := split_prime (n := 28796229) (s := 56686080) (p := 129) (r := 2) (by decide) h56 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h58 := split_prime (n := 28796229) (s := 56686080) (p := 127) (r := 2) (by decide) h57 (fun _ => h41)
  have h59 := split_prime (n := 28796229) (s := 56686080) (p := 125) (r := 2) (by decide) h58 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h60 := split_prime (n := 28796229) (s := 56686080) (p := 123) (r := 2) (by decide) h59 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h61 := split_prime (n := 28796229) (s := 56686080) (p := 121) (r := 2) (by decide) h60 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h62 := split_prime (n := 28796229) (s := 56686080) (p := 119) (r := 2) (by decide) h61 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h63 := split_prime (n := 28796229) (s := 56686080) (p := 117) (r := 2) (by decide) h62 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h64 := split_prime (n := 28796229) (s := 56686080) (p := 115) (r := 2) (by decide) h63 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h65 := split_prime (n := 28796229) (s := 56686080) (p := 113) (r := 2) (by decide) h64 (fun _ => h40)
  have h66 := split_prime (n := 28796229) (s := 56686080) (p := 111) (r := 2) (by decide) h65 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h67 := split_prime (n := 28796229) (s := 56686080) (p := 109) (r := 2) (by decide) h66 (fun _ => h39)
  have h68 := split_prime (n := 28796229) (s := 56686080) (p := 107) (r := 2) (by decide) h67 (fun _ => h38)
  have h69 := split_prime (n := 28796229) (s := 56686080) (p := 105) (r := 2) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h70 := split_prime (n := 28796229) (s := 56686080) (p := 103) (r := 2) (by decide) h69 (fun _ => h37)
  have h71 := split_prime (n := 28796229) (s := 56686080) (p := 101) (r := 2) (by decide) h70 (fun _ => h9)
  have h72 := split_prime (n := 28796229) (s := 56686080) (p := 99) (r := 2) (by decide) h71 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h73 := split_prime (n := 28796229) (s := 56686080) (p := 97) (r := 2) (by decide) h72 (fun _ => h8)
  have h74 := split_prime (n := 28796229) (s := 56686080) (p := 95) (r := 2) (by decide) h73 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h75 := split_prime (n := 28796229) (s := 56686080) (p := 93) (r := 2) (by decide) h74 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h76 := split_prime (n := 28796229) (s := 56686080) (p := 91) (r := 2) (by decide) h75 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h77 := split_prime (n := 28796229) (s := 56686080) (p := 89) (r := 2) (by decide) h76 (fun _ => h7)
  have h78 := split_prime (n := 28796229) (s := 56686080) (p := 87) (r := 2) (by decide) h77 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h79 := split_prime (n := 28796229) (s := 56686080) (p := 85) (r := 2) (by decide) h78 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h80 := split_prime (n := 28796229) (s := 56686080) (p := 83) (r := 2) (by decide) h79 (fun _ => h6)
  have h81 := split_prime (n := 28796229) (s := 56686080) (p := 81) (r := 2) (by decide) h80 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h82 := split_prime (n := 28796229) (s := 56686080) (p := 79) (r := 2) (by decide) h81 (fun _ => h5)
  have h83 := split_prime (n := 28796229) (s := 56686080) (p := 77) (r := 2) (by decide) h82 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h84 := split_prime (n := 28796229) (s := 56686080) (p := 75) (r := 2) (by decide) h83 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h85 := split_prime (n := 28796229) (s := 56686080) (p := 73) (r := 2) (by decide) h84 (fun _ => h4)
  have h86 := split_prime (n := 28796229) (s := 56686080) (p := 71) (r := 2) (by decide) h85 (fun _ => h3)
  have h87 := split_prime (n := 28796229) (s := 56686080) (p := 69) (r := 2) (by decide) h86 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h88 := split_prime (n := 28796229) (s := 56686080) (p := 67) (r := 2) (by decide) h87 (fun _ => h2)
  have h89 := split_prime (n := 28796229) (s := 56686080) (p := 65) (r := 2) (by decide) h88 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h90 := split_prime (n := 28796229) (s := 56686080) (p := 63) (r := 2) (by decide) h89 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h91 := split_jump (n := 28796229) (s := 56686080) (p := 21) (B := 61) (r := 2) (by decide) (by decide) h90
  have h92 := power 1515591 2834304 19 2 3 (by decide +kernel)
  have h93 := split_power (n := 1515591) (s := 2834304) (p := 19) (e := 1) (r := 3) h91 h92
  have h94 := power 34858593 68023296 41 1 2 (by decide +kernel)
  have h95 := power 34858593 68023296 43 1 2 (by decide +kernel)
  have h96 := power 34858593 68023296 47 1 2 (by decide +kernel)
  have h97 := power 34858593 68023296 53 1 2 (by decide +kernel)
  have h98 := power 34858593 68023296 59 1 2 (by decide +kernel)
  have h99 := power 34858593 68023296 61 1 2 (by decide +kernel)
  have h100 := power 34858593 68023296 67 1 2 (by decide +kernel)
  have h101 := power 34858593 68023296 71 1 2 (by decide +kernel)
  have h102 := power 34858593 68023296 73 1 2 (by decide +kernel)
  have h103 := scan 34858593 68023296 75 3 (by decide +kernel)
  have h104 := split_prime (n := 34858593) (s := 68023296) (p := 73) (r := 2) (by decide) h103 (fun _ => h102)
  have h105 := split_prime (n := 34858593) (s := 68023296) (p := 71) (r := 2) (by decide) h104 (fun _ => h101)
  have h106 := split_prime (n := 34858593) (s := 68023296) (p := 69) (r := 2) (by decide) h105 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h107 := split_prime (n := 34858593) (s := 68023296) (p := 67) (r := 2) (by decide) h106 (fun _ => h100)
  have h108 := split_prime (n := 34858593) (s := 68023296) (p := 65) (r := 2) (by decide) h107 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h109 := split_prime (n := 34858593) (s := 68023296) (p := 63) (r := 2) (by decide) h108 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h110 := split_prime (n := 34858593) (s := 68023296) (p := 61) (r := 2) (by decide) h109 (fun _ => h99)
  have h111 := split_prime (n := 34858593) (s := 68023296) (p := 59) (r := 2) (by decide) h110 (fun _ => h98)
  have h112 := split_prime (n := 34858593) (s := 68023296) (p := 57) (r := 2) (by decide) h111 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h113 := split_prime (n := 34858593) (s := 68023296) (p := 55) (r := 2) (by decide) h112 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h114 := split_prime (n := 34858593) (s := 68023296) (p := 53) (r := 2) (by decide) h113 (fun _ => h97)
  have h115 := split_prime (n := 34858593) (s := 68023296) (p := 51) (r := 2) (by decide) h114 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h116 := split_prime (n := 34858593) (s := 68023296) (p := 49) (r := 2) (by decide) h115 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h117 := split_prime (n := 34858593) (s := 68023296) (p := 47) (r := 2) (by decide) h116 (fun _ => h96)
  have h118 := split_prime (n := 34858593) (s := 68023296) (p := 45) (r := 2) (by decide) h117 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h119 := split_prime (n := 34858593) (s := 68023296) (p := 43) (r := 2) (by decide) h118 (fun _ => h95)
  have h120 := split_prime (n := 34858593) (s := 68023296) (p := 41) (r := 2) (by decide) h119 (fun _ => h94)
  have h121 := split_jump (n := 34858593) (s := 68023296) (p := 25) (B := 39) (r := 2) (by decide) (by decide) h120
  have h122 := power 1515591 2834304 23 2 3 (by decide +kernel)
  have h123 := split_power (n := 1515591) (s := 2834304) (p := 23) (e := 1) (r := 3) h121 h122
  have h124 := power 43952139 85029120 31 1 2 (by decide +kernel)
  have h125 := power 43952139 85029120 37 1 2 (by decide +kernel)
  have h126 := power 43952139 85029120 41 1 2 (by decide +kernel)
  have h127 := power 43952139 85029120 43 1 2 (by decide +kernel)
  have h128 := scan 43952139 85029120 45 3 (by decide +kernel)
  have h129 := split_prime (n := 43952139) (s := 85029120) (p := 43) (r := 2) (by decide) h128 (fun _ => h127)
  have h130 := split_prime (n := 43952139) (s := 85029120) (p := 41) (r := 2) (by decide) h129 (fun _ => h126)
  have h131 := split_prime (n := 43952139) (s := 85029120) (p := 39) (r := 2) (by decide) h130 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h132 := split_prime (n := 43952139) (s := 85029120) (p := 37) (r := 2) (by decide) h131 (fun _ => h125)
  have h133 := split_prime (n := 43952139) (s := 85029120) (p := 35) (r := 2) (by decide) h132 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h134 := split_prime (n := 43952139) (s := 85029120) (p := 33) (r := 2) (by decide) h133 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h135 := split_prime (n := 43952139) (s := 85029120) (p := 31) (r := 2) (by decide) h134 (fun _ => h124)
  have h136 := power 1515591 2834304 29 2 3 (by decide +kernel)
  have h137 := split_power (n := 1515591) (s := 2834304) (p := 29) (e := 1) (r := 3) h135 h136
  have h138 := power 46983321 90697728 37 1 2 (by decide +kernel)
  have h139 := power 46983321 90697728 41 1 2 (by decide +kernel)
  have h140 := power 46983321 90697728 43 1 2 (by decide +kernel)
  have h141 := power 46983321 90697728 47 1 2 (by decide +kernel)
  have h142 := scan 46983321 90697728 49 3 (by decide +kernel)
  have h143 := split_prime (n := 46983321) (s := 90697728) (p := 47) (r := 2) (by decide) h142 (fun _ => h141)
  have h144 := split_prime (n := 46983321) (s := 90697728) (p := 45) (r := 2) (by decide) h143 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h145 := split_prime (n := 46983321) (s := 90697728) (p := 43) (r := 2) (by decide) h144 (fun _ => h140)
  have h146 := split_prime (n := 46983321) (s := 90697728) (p := 41) (r := 2) (by decide) h145 (fun _ => h139)
  have h147 := split_prime (n := 46983321) (s := 90697728) (p := 39) (r := 2) (by decide) h146 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h148 := split_prime (n := 46983321) (s := 90697728) (p := 37) (r := 2) (by decide) h147 (fun _ => h138)
  have h149 := split_prime (n := 46983321) (s := 90697728) (p := 35) (r := 2) (by decide) h148 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h150 := split_prime (n := 46983321) (s := 90697728) (p := 33) (r := 2) (by decide) h149 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h151 := power 1515591 2834304 31 2 3 (by decide +kernel)
  have h152 := split_power (n := 1515591) (s := 2834304) (p := 31) (e := 1) (r := 3) h150 h151
  have h153 := power 56076867 107703552 41 1 2 (by decide +kernel)
  have h154 := scan 56076867 107703552 43 3 (by decide +kernel)
  have h155 := split_prime (n := 56076867) (s := 107703552) (p := 41) (r := 2) (by decide) h154 (fun _ => h153)
  have h156 := split_prime (n := 56076867) (s := 107703552) (p := 39) (r := 2) (by decide) h155 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h157 := power 1515591 2834304 37 2 3 (by decide +kernel)
  have h158 := split_power (n := 1515591) (s := 2834304) (p := 37) (e := 1) (r := 3) h156 h157
  have h159 := scan 1515591 2834304 39 4 (by decide +kernel)
  have h160 := split_prime (n := 1515591) (s := 2834304) (p := 37) (r := 3) (by decide) h159 (fun _ => h158)
  have h161 := split_prime (n := 1515591) (s := 2834304) (p := 35) (r := 3) (by decide) h160 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h162 := split_prime (n := 1515591) (s := 2834304) (p := 33) (r := 3) (by decide) h161 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h163 := split_prime (n := 1515591) (s := 2834304) (p := 31) (r := 3) (by decide) h162 (fun _ => h152)
  have h164 := split_prime (n := 1515591) (s := 2834304) (p := 29) (r := 3) (by decide) h163 (fun _ => h137)
  have h165 := split_prime (n := 1515591) (s := 2834304) (p := 27) (r := 3) (by decide) h164 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h166 := split_prime (n := 1515591) (s := 2834304) (p := 25) (r := 3) (by decide) h165 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h167 := split_prime (n := 1515591) (s := 2834304) (p := 23) (r := 3) (by decide) h166 (fun _ => h123)
  have h168 := split_prime (n := 1515591) (s := 2834304) (p := 21) (r := 3) (by decide) h167 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h169 := split_prime (n := 1515591) (s := 2834304) (p := 19) (r := 3) (by decide) h168 (fun _ => h93)
  have h170 := split_prime (n := 1515591) (s := 2834304) (p := 17) (r := 3) (by decide) h169 (fun _ => h1)
  have h171 := split_prime (n := 1515591) (s := 2834304) (p := 15) (r := 3) (by decide) h170 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h172 := split_jump (n := 1515591) (s := 2834304) (p := 13) (B := 13) (r := 3) (by decide) (by decide) h171
  have h173 := power 137781 236192 11 2 4 (by decide +kernel)
  have h174 := split_power (n := 137781) (s := 236192) (p := 11) (e := 1) (r := 4) h172 h173
  have h175 := power 30449601 59520384 47 1 2 (by decide +kernel)
  have h176 := power 30449601 59520384 53 1 2 (by decide +kernel)
  have h177 := power 30449601 59520384 59 1 2 (by decide +kernel)
  have h178 := power 30449601 59520384 61 1 2 (by decide +kernel)
  have h179 := power 30449601 59520384 67 1 2 (by decide +kernel)
  have h180 := power 30449601 59520384 71 1 2 (by decide +kernel)
  have h181 := power 30449601 59520384 73 1 2 (by decide +kernel)
  have h182 := power 30449601 59520384 79 1 2 (by decide +kernel)
  have h183 := scan 30449601 59520384 81 3 (by decide +kernel)
  have h184 := split_prime (n := 30449601) (s := 59520384) (p := 79) (r := 2) (by decide) h183 (fun _ => h182)
  have h185 := split_prime (n := 30449601) (s := 59520384) (p := 77) (r := 2) (by decide) h184 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h186 := split_prime (n := 30449601) (s := 59520384) (p := 75) (r := 2) (by decide) h185 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h187 := split_prime (n := 30449601) (s := 59520384) (p := 73) (r := 2) (by decide) h186 (fun _ => h181)
  have h188 := split_prime (n := 30449601) (s := 59520384) (p := 71) (r := 2) (by decide) h187 (fun _ => h180)
  have h189 := split_prime (n := 30449601) (s := 59520384) (p := 69) (r := 2) (by decide) h188 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h190 := split_prime (n := 30449601) (s := 59520384) (p := 67) (r := 2) (by decide) h189 (fun _ => h179)
  have h191 := split_prime (n := 30449601) (s := 59520384) (p := 65) (r := 2) (by decide) h190 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h192 := split_prime (n := 30449601) (s := 59520384) (p := 63) (r := 2) (by decide) h191 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h193 := split_prime (n := 30449601) (s := 59520384) (p := 61) (r := 2) (by decide) h192 (fun _ => h178)
  have h194 := split_prime (n := 30449601) (s := 59520384) (p := 59) (r := 2) (by decide) h193 (fun _ => h177)
  have h195 := split_prime (n := 30449601) (s := 59520384) (p := 57) (r := 2) (by decide) h194 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h196 := split_prime (n := 30449601) (s := 59520384) (p := 55) (r := 2) (by decide) h195 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h197 := split_prime (n := 30449601) (s := 59520384) (p := 53) (r := 2) (by decide) h196 (fun _ => h176)
  have h198 := split_prime (n := 30449601) (s := 59520384) (p := 51) (r := 2) (by decide) h197 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h199 := split_prime (n := 30449601) (s := 59520384) (p := 49) (r := 2) (by decide) h198 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h200 := split_prime (n := 30449601) (s := 59520384) (p := 47) (r := 2) (by decide) h199 (fun _ => h175)
  have h201 := split_prime (n := 30449601) (s := 59520384) (p := 45) (r := 2) (by decide) h200 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h202 := split_jump (n := 30449601) (s := 59520384) (p := 19) (B := 43) (r := 2) (by decide) (by decide) h201
  have h203 := power 517643217 1015153216 53 1 2 (by decide +kernel)
  have h204 := power 517643217 1015153216 59 1 2 (by decide +kernel)
  have h205 := power 517643217 1015153216 61 1 2 (by decide +kernel)
  have h206 := power 517643217 1015153216 67 1 2 (by decide +kernel)
  have h207 := power 517643217 1015153216 71 1 2 (by decide +kernel)
  have h208 := power 517643217 1015153216 73 1 2 (by decide +kernel)
  have h209 := power 517643217 1015153216 79 1 2 (by decide +kernel)
  have h210 := power 517643217 1015153216 83 1 2 (by decide +kernel)
  have h211 := power 517643217 1015153216 89 1 2 (by decide +kernel)
  have h212 := power 517643217 1015153216 97 1 2 (by decide +kernel)
  have h213 := power 517643217 1015153216 101 1 2 (by decide +kernel)
  have h214 := power 517643217 1015153216 103 1 2 (by decide +kernel)
  have h215 := power 517643217 1015153216 107 1 2 (by decide +kernel)
  have h216 := power 517643217 1015153216 109 1 2 (by decide +kernel)
  have h217 := power 517643217 1015153216 113 1 2 (by decide +kernel)
  have h218 := power 517643217 1015153216 127 1 2 (by decide +kernel)
  have h219 := power 517643217 1015153216 131 1 2 (by decide +kernel)
  have h220 := scan 517643217 1015153216 133 3 (by decide +kernel)
  have h221 := split_prime (n := 517643217) (s := 1015153216) (p := 131) (r := 2) (by decide) h220 (fun _ => h219)
  have h222 := split_prime (n := 517643217) (s := 1015153216) (p := 129) (r := 2) (by decide) h221 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h223 := split_prime (n := 517643217) (s := 1015153216) (p := 127) (r := 2) (by decide) h222 (fun _ => h218)
  have h224 := split_prime (n := 517643217) (s := 1015153216) (p := 125) (r := 2) (by decide) h223 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h225 := split_prime (n := 517643217) (s := 1015153216) (p := 123) (r := 2) (by decide) h224 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h226 := split_prime (n := 517643217) (s := 1015153216) (p := 121) (r := 2) (by decide) h225 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h227 := split_prime (n := 517643217) (s := 1015153216) (p := 119) (r := 2) (by decide) h226 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h228 := split_prime (n := 517643217) (s := 1015153216) (p := 117) (r := 2) (by decide) h227 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h229 := split_prime (n := 517643217) (s := 1015153216) (p := 115) (r := 2) (by decide) h228 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h230 := split_prime (n := 517643217) (s := 1015153216) (p := 113) (r := 2) (by decide) h229 (fun _ => h217)
  have h231 := split_prime (n := 517643217) (s := 1015153216) (p := 111) (r := 2) (by decide) h230 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h232 := split_prime (n := 517643217) (s := 1015153216) (p := 109) (r := 2) (by decide) h231 (fun _ => h216)
  have h233 := split_prime (n := 517643217) (s := 1015153216) (p := 107) (r := 2) (by decide) h232 (fun _ => h215)
  have h234 := split_prime (n := 517643217) (s := 1015153216) (p := 105) (r := 2) (by decide) h233 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h235 := split_prime (n := 517643217) (s := 1015153216) (p := 103) (r := 2) (by decide) h234 (fun _ => h214)
  have h236 := split_prime (n := 517643217) (s := 1015153216) (p := 101) (r := 2) (by decide) h235 (fun _ => h213)
  have h237 := split_prime (n := 517643217) (s := 1015153216) (p := 99) (r := 2) (by decide) h236 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h238 := split_prime (n := 517643217) (s := 1015153216) (p := 97) (r := 2) (by decide) h237 (fun _ => h212)
  have h239 := split_prime (n := 517643217) (s := 1015153216) (p := 95) (r := 2) (by decide) h238 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h240 := split_prime (n := 517643217) (s := 1015153216) (p := 93) (r := 2) (by decide) h239 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h241 := split_prime (n := 517643217) (s := 1015153216) (p := 91) (r := 2) (by decide) h240 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h242 := split_prime (n := 517643217) (s := 1015153216) (p := 89) (r := 2) (by decide) h241 (fun _ => h211)
  have h243 := split_prime (n := 517643217) (s := 1015153216) (p := 87) (r := 2) (by decide) h242 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h244 := split_prime (n := 517643217) (s := 1015153216) (p := 85) (r := 2) (by decide) h243 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h245 := split_prime (n := 517643217) (s := 1015153216) (p := 83) (r := 2) (by decide) h244 (fun _ => h210)
  have h246 := split_prime (n := 517643217) (s := 1015153216) (p := 81) (r := 2) (by decide) h245 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h247 := split_prime (n := 517643217) (s := 1015153216) (p := 79) (r := 2) (by decide) h246 (fun _ => h209)
  have h248 := split_prime (n := 517643217) (s := 1015153216) (p := 77) (r := 2) (by decide) h247 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h249 := split_prime (n := 517643217) (s := 1015153216) (p := 75) (r := 2) (by decide) h248 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h250 := split_prime (n := 517643217) (s := 1015153216) (p := 73) (r := 2) (by decide) h249 (fun _ => h208)
  have h251 := split_prime (n := 517643217) (s := 1015153216) (p := 71) (r := 2) (by decide) h250 (fun _ => h207)
  have h252 := split_prime (n := 517643217) (s := 1015153216) (p := 69) (r := 2) (by decide) h251 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h253 := split_prime (n := 517643217) (s := 1015153216) (p := 67) (r := 2) (by decide) h252 (fun _ => h206)
  have h254 := split_prime (n := 517643217) (s := 1015153216) (p := 65) (r := 2) (by decide) h253 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h255 := split_prime (n := 517643217) (s := 1015153216) (p := 63) (r := 2) (by decide) h254 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h256 := split_prime (n := 517643217) (s := 1015153216) (p := 61) (r := 2) (by decide) h255 (fun _ => h205)
  have h257 := split_prime (n := 517643217) (s := 1015153216) (p := 59) (r := 2) (by decide) h256 (fun _ => h204)
  have h258 := split_prime (n := 517643217) (s := 1015153216) (p := 57) (r := 2) (by decide) h257 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h259 := split_prime (n := 517643217) (s := 1015153216) (p := 55) (r := 2) (by decide) h258 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h260 := split_prime (n := 517643217) (s := 1015153216) (p := 53) (r := 2) (by decide) h259 (fun _ => h203)
  have h261 := split_prime (n := 517643217) (s := 1015153216) (p := 51) (r := 2) (by decide) h260 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h262 := split_jump (n := 517643217) (s := 1015153216) (p := 19) (B := 49) (r := 2) (by decide) (by decide) h261
  have h263 := power 1791153 3306688 17 3 3 (by decide +kernel)
  have h264 := split_power (n := 1791153) (s := 3306688) (p := 17) (e := 2) (r := 3) h262 h263
  have h265 := split_power (n := 1791153) (s := 3306688) (p := 17) (e := 1) (r := 3) h202 h264
  have h266 := power 34031907 66133760 37 1 2 (by decide +kernel)
  have h267 := power 1395308187 2777617920 223 1 1 (by decide +kernel)
  have h268 := power 1395308187 2777617920 227 1 1 (by decide +kernel)
  have h269 := power 1395308187 2777617920 229 1 1 (by decide +kernel)
  have h270 := power 1395308187 2777617920 233 1 1 (by decide +kernel)
  have h271 := power 1395308187 2777617920 239 1 1 (by decide +kernel)
  have h272 := power 1395308187 2777617920 241 1 1 (by decide +kernel)
  have h273 := power 1395308187 2777617920 251 1 1 (by decide +kernel)
  have h274 := power 1395308187 2777617920 257 1 1 (by decide +kernel)
  have h275 := power 1395308187 2777617920 263 1 1 (by decide +kernel)
  have h276 := power 1395308187 2777617920 269 1 1 (by decide +kernel)
  have h277 := power 1395308187 2777617920 271 1 1 (by decide +kernel)
  have h278 := power 1395308187 2777617920 277 1 1 (by decide +kernel)
  have h279 := power 1395308187 2777617920 281 1 1 (by decide +kernel)
  have h280 := power 1395308187 2777617920 283 1 1 (by decide +kernel)
  have h281 := power 1395308187 2777617920 293 1 1 (by decide +kernel)
  have h282 := power 1395308187 2777617920 307 1 1 (by decide +kernel)
  have h283 := power 1395308187 2777617920 311 1 1 (by decide +kernel)
  have h284 := power 1395308187 2777617920 313 1 1 (by decide +kernel)
  have h285 := power 1395308187 2777617920 317 1 1 (by decide +kernel)
  have h286 := power 1395308187 2777617920 331 1 1 (by decide +kernel)
  have h287 := power 1395308187 2777617920 337 1 1 (by decide +kernel)
  have h288 := power 1395308187 2777617920 347 1 1 (by decide +kernel)
  have h289 := power 1395308187 2777617920 349 1 1 (by decide +kernel)
  have h290 := scan 1395308187 2777617920 351 2 (by decide +kernel)
  have h291 := split_prime (n := 1395308187) (s := 2777617920) (p := 349) (r := 1) (by decide) h290 (fun _ => h289)
  have h292 := split_prime (n := 1395308187) (s := 2777617920) (p := 347) (r := 1) (by decide) h291 (fun _ => h288)
  have h293 := split_prime (n := 1395308187) (s := 2777617920) (p := 345) (r := 1) (by decide) h292 (fun hp => False.elim ((by decide : ¬ Nat.Prime 345) hp))
  have h294 := split_prime (n := 1395308187) (s := 2777617920) (p := 343) (r := 1) (by decide) h293 (fun hp => False.elim ((by decide : ¬ Nat.Prime 343) hp))
  have h295 := split_prime (n := 1395308187) (s := 2777617920) (p := 341) (r := 1) (by decide) h294 (fun hp => False.elim ((by decide : ¬ Nat.Prime 341) hp))
  have h296 := split_prime (n := 1395308187) (s := 2777617920) (p := 339) (r := 1) (by decide) h295 (fun hp => False.elim ((by decide : ¬ Nat.Prime 339) hp))
  have h297 := split_prime (n := 1395308187) (s := 2777617920) (p := 337) (r := 1) (by decide) h296 (fun _ => h287)
  have h298 := split_prime (n := 1395308187) (s := 2777617920) (p := 335) (r := 1) (by decide) h297 (fun hp => False.elim ((by decide : ¬ Nat.Prime 335) hp))
  have h299 := split_prime (n := 1395308187) (s := 2777617920) (p := 333) (r := 1) (by decide) h298 (fun hp => False.elim ((by decide : ¬ Nat.Prime 333) hp))
  have h300 := split_prime (n := 1395308187) (s := 2777617920) (p := 331) (r := 1) (by decide) h299 (fun _ => h286)
  have h301 := split_prime (n := 1395308187) (s := 2777617920) (p := 329) (r := 1) (by decide) h300 (fun hp => False.elim ((by decide : ¬ Nat.Prime 329) hp))
  have h302 := split_prime (n := 1395308187) (s := 2777617920) (p := 327) (r := 1) (by decide) h301 (fun hp => False.elim ((by decide : ¬ Nat.Prime 327) hp))
  have h303 := split_prime (n := 1395308187) (s := 2777617920) (p := 325) (r := 1) (by decide) h302 (fun hp => False.elim ((by decide : ¬ Nat.Prime 325) hp))
  have h304 := split_prime (n := 1395308187) (s := 2777617920) (p := 323) (r := 1) (by decide) h303 (fun hp => False.elim ((by decide : ¬ Nat.Prime 323) hp))
  have h305 := split_prime (n := 1395308187) (s := 2777617920) (p := 321) (r := 1) (by decide) h304 (fun hp => False.elim ((by decide : ¬ Nat.Prime 321) hp))
  have h306 := split_prime (n := 1395308187) (s := 2777617920) (p := 319) (r := 1) (by decide) h305 (fun hp => False.elim ((by decide : ¬ Nat.Prime 319) hp))
  have h307 := split_prime (n := 1395308187) (s := 2777617920) (p := 317) (r := 1) (by decide) h306 (fun _ => h285)
  have h308 := split_prime (n := 1395308187) (s := 2777617920) (p := 315) (r := 1) (by decide) h307 (fun hp => False.elim ((by decide : ¬ Nat.Prime 315) hp))
  have h309 := split_prime (n := 1395308187) (s := 2777617920) (p := 313) (r := 1) (by decide) h308 (fun _ => h284)
  have h310 := split_prime (n := 1395308187) (s := 2777617920) (p := 311) (r := 1) (by decide) h309 (fun _ => h283)
  have h311 := split_prime (n := 1395308187) (s := 2777617920) (p := 309) (r := 1) (by decide) h310 (fun hp => False.elim ((by decide : ¬ Nat.Prime 309) hp))
  have h312 := split_prime (n := 1395308187) (s := 2777617920) (p := 307) (r := 1) (by decide) h311 (fun _ => h282)
  have h313 := split_prime (n := 1395308187) (s := 2777617920) (p := 305) (r := 1) (by decide) h312 (fun hp => False.elim ((by decide : ¬ Nat.Prime 305) hp))
  have h314 := split_prime (n := 1395308187) (s := 2777617920) (p := 303) (r := 1) (by decide) h313 (fun hp => False.elim ((by decide : ¬ Nat.Prime 303) hp))
  have h315 := split_prime (n := 1395308187) (s := 2777617920) (p := 301) (r := 1) (by decide) h314 (fun hp => False.elim ((by decide : ¬ Nat.Prime 301) hp))
  have h316 := split_prime (n := 1395308187) (s := 2777617920) (p := 299) (r := 1) (by decide) h315 (fun hp => False.elim ((by decide : ¬ Nat.Prime 299) hp))
  have h317 := split_prime (n := 1395308187) (s := 2777617920) (p := 297) (r := 1) (by decide) h316 (fun hp => False.elim ((by decide : ¬ Nat.Prime 297) hp))
  have h318 := split_prime (n := 1395308187) (s := 2777617920) (p := 295) (r := 1) (by decide) h317 (fun hp => False.elim ((by decide : ¬ Nat.Prime 295) hp))
  have h319 := split_prime (n := 1395308187) (s := 2777617920) (p := 293) (r := 1) (by decide) h318 (fun _ => h281)
  have h320 := split_prime (n := 1395308187) (s := 2777617920) (p := 291) (r := 1) (by decide) h319 (fun hp => False.elim ((by decide : ¬ Nat.Prime 291) hp))
  have h321 := split_prime (n := 1395308187) (s := 2777617920) (p := 289) (r := 1) (by decide) h320 (fun hp => False.elim ((by decide : ¬ Nat.Prime 289) hp))
  have h322 := split_prime (n := 1395308187) (s := 2777617920) (p := 287) (r := 1) (by decide) h321 (fun hp => False.elim ((by decide : ¬ Nat.Prime 287) hp))
  have h323 := split_prime (n := 1395308187) (s := 2777617920) (p := 285) (r := 1) (by decide) h322 (fun hp => False.elim ((by decide : ¬ Nat.Prime 285) hp))
  have h324 := split_prime (n := 1395308187) (s := 2777617920) (p := 283) (r := 1) (by decide) h323 (fun _ => h280)
  have h325 := split_prime (n := 1395308187) (s := 2777617920) (p := 281) (r := 1) (by decide) h324 (fun _ => h279)
  have h326 := split_prime (n := 1395308187) (s := 2777617920) (p := 279) (r := 1) (by decide) h325 (fun hp => False.elim ((by decide : ¬ Nat.Prime 279) hp))
  have h327 := split_prime (n := 1395308187) (s := 2777617920) (p := 277) (r := 1) (by decide) h326 (fun _ => h278)
  have h328 := split_prime (n := 1395308187) (s := 2777617920) (p := 275) (r := 1) (by decide) h327 (fun hp => False.elim ((by decide : ¬ Nat.Prime 275) hp))
  have h329 := split_prime (n := 1395308187) (s := 2777617920) (p := 273) (r := 1) (by decide) h328 (fun hp => False.elim ((by decide : ¬ Nat.Prime 273) hp))
  have h330 := split_prime (n := 1395308187) (s := 2777617920) (p := 271) (r := 1) (by decide) h329 (fun _ => h277)
  have h331 := split_prime (n := 1395308187) (s := 2777617920) (p := 269) (r := 1) (by decide) h330 (fun _ => h276)
  have h332 := split_prime (n := 1395308187) (s := 2777617920) (p := 267) (r := 1) (by decide) h331 (fun hp => False.elim ((by decide : ¬ Nat.Prime 267) hp))
  have h333 := split_prime (n := 1395308187) (s := 2777617920) (p := 265) (r := 1) (by decide) h332 (fun hp => False.elim ((by decide : ¬ Nat.Prime 265) hp))
  have h334 := split_prime (n := 1395308187) (s := 2777617920) (p := 263) (r := 1) (by decide) h333 (fun _ => h275)
  have h335 := split_prime (n := 1395308187) (s := 2777617920) (p := 261) (r := 1) (by decide) h334 (fun hp => False.elim ((by decide : ¬ Nat.Prime 261) hp))
  have h336 := split_prime (n := 1395308187) (s := 2777617920) (p := 259) (r := 1) (by decide) h335 (fun hp => False.elim ((by decide : ¬ Nat.Prime 259) hp))
  have h337 := split_prime (n := 1395308187) (s := 2777617920) (p := 257) (r := 1) (by decide) h336 (fun _ => h274)
  have h338 := split_prime (n := 1395308187) (s := 2777617920) (p := 255) (r := 1) (by decide) h337 (fun hp => False.elim ((by decide : ¬ Nat.Prime 255) hp))
  have h339 := split_prime (n := 1395308187) (s := 2777617920) (p := 253) (r := 1) (by decide) h338 (fun hp => False.elim ((by decide : ¬ Nat.Prime 253) hp))
  have h340 := split_prime (n := 1395308187) (s := 2777617920) (p := 251) (r := 1) (by decide) h339 (fun _ => h273)
  have h341 := split_prime (n := 1395308187) (s := 2777617920) (p := 249) (r := 1) (by decide) h340 (fun hp => False.elim ((by decide : ¬ Nat.Prime 249) hp))
  have h342 := split_prime (n := 1395308187) (s := 2777617920) (p := 247) (r := 1) (by decide) h341 (fun hp => False.elim ((by decide : ¬ Nat.Prime 247) hp))
  have h343 := split_prime (n := 1395308187) (s := 2777617920) (p := 245) (r := 1) (by decide) h342 (fun hp => False.elim ((by decide : ¬ Nat.Prime 245) hp))
  have h344 := split_prime (n := 1395308187) (s := 2777617920) (p := 243) (r := 1) (by decide) h343 (fun hp => False.elim ((by decide : ¬ Nat.Prime 243) hp))
  have h345 := split_prime (n := 1395308187) (s := 2777617920) (p := 241) (r := 1) (by decide) h344 (fun _ => h272)
  have h346 := split_prime (n := 1395308187) (s := 2777617920) (p := 239) (r := 1) (by decide) h345 (fun _ => h271)
  have h347 := split_prime (n := 1395308187) (s := 2777617920) (p := 237) (r := 1) (by decide) h346 (fun hp => False.elim ((by decide : ¬ Nat.Prime 237) hp))
  have h348 := split_prime (n := 1395308187) (s := 2777617920) (p := 235) (r := 1) (by decide) h347 (fun hp => False.elim ((by decide : ¬ Nat.Prime 235) hp))
  have h349 := split_prime (n := 1395308187) (s := 2777617920) (p := 233) (r := 1) (by decide) h348 (fun _ => h270)
  have h350 := split_prime (n := 1395308187) (s := 2777617920) (p := 231) (r := 1) (by decide) h349 (fun hp => False.elim ((by decide : ¬ Nat.Prime 231) hp))
  have h351 := split_prime (n := 1395308187) (s := 2777617920) (p := 229) (r := 1) (by decide) h350 (fun _ => h269)
  have h352 := split_prime (n := 1395308187) (s := 2777617920) (p := 227) (r := 1) (by decide) h351 (fun _ => h268)
  have h353 := split_prime (n := 1395308187) (s := 2777617920) (p := 225) (r := 1) (by decide) h352 (fun hp => False.elim ((by decide : ¬ Nat.Prime 225) hp))
  have h354 := split_prime (n := 1395308187) (s := 2777617920) (p := 223) (r := 1) (by decide) h353 (fun _ => h267)
  have h355 := split_prime (n := 1395308187) (s := 2777617920) (p := 221) (r := 1) (by decide) h354 (fun hp => False.elim ((by decide : ¬ Nat.Prime 221) hp))
  have h356 := split_prime (n := 1395308187) (s := 2777617920) (p := 219) (r := 1) (by decide) h355 (fun hp => False.elim ((by decide : ¬ Nat.Prime 219) hp))
  have h357 := split_prime (n := 1395308187) (s := 2777617920) (p := 217) (r := 1) (by decide) h356 (fun hp => False.elim ((by decide : ¬ Nat.Prime 217) hp))
  have h358 := split_prime (n := 1395308187) (s := 2777617920) (p := 215) (r := 1) (by decide) h357 (fun hp => False.elim ((by decide : ¬ Nat.Prime 215) hp))
  have h359 := split_jump (n := 1395308187) (s := 2777617920) (p := 43) (B := 213) (r := 1) (by decide) (by decide) h358
  have h360 := power 34031907 66133760 41 2 2 (by decide +kernel)
  have h361 := split_power (n := 34031907) (s := 66133760) (p := 41) (e := 1) (r := 2) h359 h360
  have h362 := power 1463372001 2909885440 173 1 1 (by decide +kernel)
  have h363 := power 1463372001 2909885440 179 1 1 (by decide +kernel)
  have h364 := power 1463372001 2909885440 181 1 1 (by decide +kernel)
  have h365 := power 1463372001 2909885440 191 1 1 (by decide +kernel)
  have h366 := power 1463372001 2909885440 193 1 1 (by decide +kernel)
  have h367 := power 1463372001 2909885440 197 1 1 (by decide +kernel)
  have h368 := power 1463372001 2909885440 199 1 1 (by decide +kernel)
  have h369 := power 1463372001 2909885440 211 1 1 (by decide +kernel)
  have h370 := power 1463372001 2909885440 223 1 1 (by decide +kernel)
  have h371 := power 1463372001 2909885440 227 1 1 (by decide +kernel)
  have h372 := power 1463372001 2909885440 229 1 1 (by decide +kernel)
  have h373 := power 1463372001 2909885440 233 1 1 (by decide +kernel)
  have h374 := power 1463372001 2909885440 239 1 1 (by decide +kernel)
  have h375 := power 1463372001 2909885440 241 1 1 (by decide +kernel)
  have h376 := power 1463372001 2909885440 251 1 1 (by decide +kernel)
  have h377 := power 1463372001 2909885440 257 1 1 (by decide +kernel)
  have h378 := power 1463372001 2909885440 263 1 1 (by decide +kernel)
  have h379 := power 1463372001 2909885440 269 1 1 (by decide +kernel)
  have h380 := power 1463372001 2909885440 271 1 1 (by decide +kernel)
  have h381 := scan 1463372001 2909885440 273 2 (by decide +kernel)
  have h382 := split_prime (n := 1463372001) (s := 2909885440) (p := 271) (r := 1) (by decide) h381 (fun _ => h380)
  have h383 := split_prime (n := 1463372001) (s := 2909885440) (p := 269) (r := 1) (by decide) h382 (fun _ => h379)
  have h384 := split_prime (n := 1463372001) (s := 2909885440) (p := 267) (r := 1) (by decide) h383 (fun hp => False.elim ((by decide : ¬ Nat.Prime 267) hp))
  have h385 := split_prime (n := 1463372001) (s := 2909885440) (p := 265) (r := 1) (by decide) h384 (fun hp => False.elim ((by decide : ¬ Nat.Prime 265) hp))
  have h386 := split_prime (n := 1463372001) (s := 2909885440) (p := 263) (r := 1) (by decide) h385 (fun _ => h378)
  have h387 := split_prime (n := 1463372001) (s := 2909885440) (p := 261) (r := 1) (by decide) h386 (fun hp => False.elim ((by decide : ¬ Nat.Prime 261) hp))
  have h388 := split_prime (n := 1463372001) (s := 2909885440) (p := 259) (r := 1) (by decide) h387 (fun hp => False.elim ((by decide : ¬ Nat.Prime 259) hp))
  have h389 := split_prime (n := 1463372001) (s := 2909885440) (p := 257) (r := 1) (by decide) h388 (fun _ => h377)
  have h390 := split_prime (n := 1463372001) (s := 2909885440) (p := 255) (r := 1) (by decide) h389 (fun hp => False.elim ((by decide : ¬ Nat.Prime 255) hp))
  have h391 := split_prime (n := 1463372001) (s := 2909885440) (p := 253) (r := 1) (by decide) h390 (fun hp => False.elim ((by decide : ¬ Nat.Prime 253) hp))
  have h392 := split_prime (n := 1463372001) (s := 2909885440) (p := 251) (r := 1) (by decide) h391 (fun _ => h376)
  have h393 := split_prime (n := 1463372001) (s := 2909885440) (p := 249) (r := 1) (by decide) h392 (fun hp => False.elim ((by decide : ¬ Nat.Prime 249) hp))
  have h394 := split_prime (n := 1463372001) (s := 2909885440) (p := 247) (r := 1) (by decide) h393 (fun hp => False.elim ((by decide : ¬ Nat.Prime 247) hp))
  have h395 := split_prime (n := 1463372001) (s := 2909885440) (p := 245) (r := 1) (by decide) h394 (fun hp => False.elim ((by decide : ¬ Nat.Prime 245) hp))
  have h396 := split_prime (n := 1463372001) (s := 2909885440) (p := 243) (r := 1) (by decide) h395 (fun hp => False.elim ((by decide : ¬ Nat.Prime 243) hp))
  have h397 := split_prime (n := 1463372001) (s := 2909885440) (p := 241) (r := 1) (by decide) h396 (fun _ => h375)
  have h398 := split_prime (n := 1463372001) (s := 2909885440) (p := 239) (r := 1) (by decide) h397 (fun _ => h374)
  have h399 := split_prime (n := 1463372001) (s := 2909885440) (p := 237) (r := 1) (by decide) h398 (fun hp => False.elim ((by decide : ¬ Nat.Prime 237) hp))
  have h400 := split_prime (n := 1463372001) (s := 2909885440) (p := 235) (r := 1) (by decide) h399 (fun hp => False.elim ((by decide : ¬ Nat.Prime 235) hp))
  have h401 := split_prime (n := 1463372001) (s := 2909885440) (p := 233) (r := 1) (by decide) h400 (fun _ => h373)
  have h402 := split_prime (n := 1463372001) (s := 2909885440) (p := 231) (r := 1) (by decide) h401 (fun hp => False.elim ((by decide : ¬ Nat.Prime 231) hp))
  have h403 := split_prime (n := 1463372001) (s := 2909885440) (p := 229) (r := 1) (by decide) h402 (fun _ => h372)
  have h404 := split_prime (n := 1463372001) (s := 2909885440) (p := 227) (r := 1) (by decide) h403 (fun _ => h371)
  have h405 := split_prime (n := 1463372001) (s := 2909885440) (p := 225) (r := 1) (by decide) h404 (fun hp => False.elim ((by decide : ¬ Nat.Prime 225) hp))
  have h406 := split_prime (n := 1463372001) (s := 2909885440) (p := 223) (r := 1) (by decide) h405 (fun _ => h370)
  have h407 := split_prime (n := 1463372001) (s := 2909885440) (p := 221) (r := 1) (by decide) h406 (fun hp => False.elim ((by decide : ¬ Nat.Prime 221) hp))
  have h408 := split_prime (n := 1463372001) (s := 2909885440) (p := 219) (r := 1) (by decide) h407 (fun hp => False.elim ((by decide : ¬ Nat.Prime 219) hp))
  have h409 := split_prime (n := 1463372001) (s := 2909885440) (p := 217) (r := 1) (by decide) h408 (fun hp => False.elim ((by decide : ¬ Nat.Prime 217) hp))
  have h410 := split_prime (n := 1463372001) (s := 2909885440) (p := 215) (r := 1) (by decide) h409 (fun hp => False.elim ((by decide : ¬ Nat.Prime 215) hp))
  have h411 := split_prime (n := 1463372001) (s := 2909885440) (p := 213) (r := 1) (by decide) h410 (fun hp => False.elim ((by decide : ¬ Nat.Prime 213) hp))
  have h412 := split_prime (n := 1463372001) (s := 2909885440) (p := 211) (r := 1) (by decide) h411 (fun _ => h369)
  have h413 := split_prime (n := 1463372001) (s := 2909885440) (p := 209) (r := 1) (by decide) h412 (fun hp => False.elim ((by decide : ¬ Nat.Prime 209) hp))
  have h414 := split_prime (n := 1463372001) (s := 2909885440) (p := 207) (r := 1) (by decide) h413 (fun hp => False.elim ((by decide : ¬ Nat.Prime 207) hp))
  have h415 := split_prime (n := 1463372001) (s := 2909885440) (p := 205) (r := 1) (by decide) h414 (fun hp => False.elim ((by decide : ¬ Nat.Prime 205) hp))
  have h416 := split_prime (n := 1463372001) (s := 2909885440) (p := 203) (r := 1) (by decide) h415 (fun hp => False.elim ((by decide : ¬ Nat.Prime 203) hp))
  have h417 := split_prime (n := 1463372001) (s := 2909885440) (p := 201) (r := 1) (by decide) h416 (fun hp => False.elim ((by decide : ¬ Nat.Prime 201) hp))
  have h418 := split_prime (n := 1463372001) (s := 2909885440) (p := 199) (r := 1) (by decide) h417 (fun _ => h368)
  have h419 := split_prime (n := 1463372001) (s := 2909885440) (p := 197) (r := 1) (by decide) h418 (fun _ => h367)
  have h420 := split_prime (n := 1463372001) (s := 2909885440) (p := 195) (r := 1) (by decide) h419 (fun hp => False.elim ((by decide : ¬ Nat.Prime 195) hp))
  have h421 := split_prime (n := 1463372001) (s := 2909885440) (p := 193) (r := 1) (by decide) h420 (fun _ => h366)
  have h422 := split_prime (n := 1463372001) (s := 2909885440) (p := 191) (r := 1) (by decide) h421 (fun _ => h365)
  have h423 := split_prime (n := 1463372001) (s := 2909885440) (p := 189) (r := 1) (by decide) h422 (fun hp => False.elim ((by decide : ¬ Nat.Prime 189) hp))
  have h424 := split_prime (n := 1463372001) (s := 2909885440) (p := 187) (r := 1) (by decide) h423 (fun hp => False.elim ((by decide : ¬ Nat.Prime 187) hp))
  have h425 := split_prime (n := 1463372001) (s := 2909885440) (p := 185) (r := 1) (by decide) h424 (fun hp => False.elim ((by decide : ¬ Nat.Prime 185) hp))
  have h426 := split_prime (n := 1463372001) (s := 2909885440) (p := 183) (r := 1) (by decide) h425 (fun hp => False.elim ((by decide : ¬ Nat.Prime 183) hp))
  have h427 := split_prime (n := 1463372001) (s := 2909885440) (p := 181) (r := 1) (by decide) h426 (fun _ => h364)
  have h428 := split_prime (n := 1463372001) (s := 2909885440) (p := 179) (r := 1) (by decide) h427 (fun _ => h363)
  have h429 := split_prime (n := 1463372001) (s := 2909885440) (p := 177) (r := 1) (by decide) h428 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h430 := split_prime (n := 1463372001) (s := 2909885440) (p := 175) (r := 1) (by decide) h429 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h431 := split_prime (n := 1463372001) (s := 2909885440) (p := 173) (r := 1) (by decide) h430 (fun _ => h362)
  have h432 := split_jump (n := 1463372001) (s := 2909885440) (p := 45) (B := 171) (r := 1) (by decide) (by decide) h431
  have h433 := power 34031907 66133760 43 2 2 (by decide +kernel)
  have h434 := split_power (n := 34031907) (s := 66133760) (p := 43) (e := 1) (r := 2) h432 h433
  have h435 := scan 1599499629 3174420480 49 2 (by decide +kernel)
  have h436 := power 34031907 66133760 47 2 2 (by decide +kernel)
  have h437 := split_power (n := 34031907) (s := 66133760) (p := 47) (e := 1) (r := 2) h435 h436
  have h438 := power 34031907 66133760 53 1 2 (by decide +kernel)
  have h439 := power 34031907 66133760 59 1 2 (by decide +kernel)
  have h440 := power 34031907 66133760 61 1 2 (by decide +kernel)
  have h441 := power 34031907 66133760 67 1 2 (by decide +kernel)
  have h442 := power 34031907 66133760 71 1 2 (by decide +kernel)
  have h443 := power 34031907 66133760 73 1 2 (by decide +kernel)
  have h444 := power 34031907 66133760 79 1 2 (by decide +kernel)
  have h445 := power 34031907 66133760 83 1 2 (by decide +kernel)
  have h446 := scan 34031907 66133760 85 3 (by decide +kernel)
  have h447 := split_prime (n := 34031907) (s := 66133760) (p := 83) (r := 2) (by decide) h446 (fun _ => h445)
  have h448 := split_prime (n := 34031907) (s := 66133760) (p := 81) (r := 2) (by decide) h447 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h449 := split_prime (n := 34031907) (s := 66133760) (p := 79) (r := 2) (by decide) h448 (fun _ => h444)
  have h450 := split_prime (n := 34031907) (s := 66133760) (p := 77) (r := 2) (by decide) h449 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h451 := split_prime (n := 34031907) (s := 66133760) (p := 75) (r := 2) (by decide) h450 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h452 := split_prime (n := 34031907) (s := 66133760) (p := 73) (r := 2) (by decide) h451 (fun _ => h443)
  have h453 := split_prime (n := 34031907) (s := 66133760) (p := 71) (r := 2) (by decide) h452 (fun _ => h442)
  have h454 := split_prime (n := 34031907) (s := 66133760) (p := 69) (r := 2) (by decide) h453 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h455 := split_prime (n := 34031907) (s := 66133760) (p := 67) (r := 2) (by decide) h454 (fun _ => h441)
  have h456 := split_prime (n := 34031907) (s := 66133760) (p := 65) (r := 2) (by decide) h455 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h457 := split_prime (n := 34031907) (s := 66133760) (p := 63) (r := 2) (by decide) h456 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h458 := split_prime (n := 34031907) (s := 66133760) (p := 61) (r := 2) (by decide) h457 (fun _ => h440)
  have h459 := split_prime (n := 34031907) (s := 66133760) (p := 59) (r := 2) (by decide) h458 (fun _ => h439)
  have h460 := split_prime (n := 34031907) (s := 66133760) (p := 57) (r := 2) (by decide) h459 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h461 := split_prime (n := 34031907) (s := 66133760) (p := 55) (r := 2) (by decide) h460 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h462 := split_prime (n := 34031907) (s := 66133760) (p := 53) (r := 2) (by decide) h461 (fun _ => h438)
  have h463 := split_prime (n := 34031907) (s := 66133760) (p := 51) (r := 2) (by decide) h462 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h464 := split_prime (n := 34031907) (s := 66133760) (p := 49) (r := 2) (by decide) h463 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h465 := split_prime (n := 34031907) (s := 66133760) (p := 47) (r := 2) (by decide) h464 (fun _ => h437)
  have h466 := split_prime (n := 34031907) (s := 66133760) (p := 45) (r := 2) (by decide) h465 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h467 := split_prime (n := 34031907) (s := 66133760) (p := 43) (r := 2) (by decide) h466 (fun _ => h434)
  have h468 := split_prime (n := 34031907) (s := 66133760) (p := 41) (r := 2) (by decide) h467 (fun _ => h361)
  have h469 := split_prime (n := 34031907) (s := 66133760) (p := 39) (r := 2) (by decide) h468 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h470 := split_prime (n := 34031907) (s := 66133760) (p := 37) (r := 2) (by decide) h469 (fun _ => h266)
  have h471 := split_prime (n := 34031907) (s := 66133760) (p := 35) (r := 2) (by decide) h470 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h472 := split_jump (n := 34031907) (s := 66133760) (p := 21) (B := 33) (r := 2) (by decide) (by decide) h471
  have h473 := power 646606233 1259848128 41 1 2 (by decide +kernel)
  have h474 := power 646606233 1259848128 43 1 2 (by decide +kernel)
  have h475 := power 646606233 1259848128 47 1 2 (by decide +kernel)
  have h476 := power 646606233 1259848128 53 1 2 (by decide +kernel)
  have h477 := power 646606233 1259848128 59 1 2 (by decide +kernel)
  have h478 := power 646606233 1259848128 61 1 2 (by decide +kernel)
  have h479 := power 646606233 1259848128 67 1 2 (by decide +kernel)
  have h480 := scan 646606233 1259848128 69 3 (by decide +kernel)
  have h481 := split_prime (n := 646606233) (s := 1259848128) (p := 67) (r := 2) (by decide) h480 (fun _ => h479)
  have h482 := split_prime (n := 646606233) (s := 1259848128) (p := 65) (r := 2) (by decide) h481 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h483 := split_prime (n := 646606233) (s := 1259848128) (p := 63) (r := 2) (by decide) h482 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h484 := split_prime (n := 646606233) (s := 1259848128) (p := 61) (r := 2) (by decide) h483 (fun _ => h478)
  have h485 := split_prime (n := 646606233) (s := 1259848128) (p := 59) (r := 2) (by decide) h484 (fun _ => h477)
  have h486 := split_prime (n := 646606233) (s := 1259848128) (p := 57) (r := 2) (by decide) h485 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h487 := split_prime (n := 646606233) (s := 1259848128) (p := 55) (r := 2) (by decide) h486 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h488 := split_prime (n := 646606233) (s := 1259848128) (p := 53) (r := 2) (by decide) h487 (fun _ => h476)
  have h489 := split_prime (n := 646606233) (s := 1259848128) (p := 51) (r := 2) (by decide) h488 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h490 := split_prime (n := 646606233) (s := 1259848128) (p := 49) (r := 2) (by decide) h489 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h491 := split_prime (n := 646606233) (s := 1259848128) (p := 47) (r := 2) (by decide) h490 (fun _ => h475)
  have h492 := split_prime (n := 646606233) (s := 1259848128) (p := 45) (r := 2) (by decide) h491 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h493 := split_prime (n := 646606233) (s := 1259848128) (p := 43) (r := 2) (by decide) h492 (fun _ => h474)
  have h494 := split_prime (n := 646606233) (s := 1259848128) (p := 41) (r := 2) (by decide) h493 (fun _ => h473)
  have h495 := split_prime (n := 646606233) (s := 1259848128) (p := 39) (r := 2) (by decide) h494 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h496 := split_jump (n := 646606233) (s := 1259848128) (p := 21) (B := 37) (r := 2) (by decide) (by decide) h495
  have h497 := power 1791153 3306688 19 3 3 (by decide +kernel)
  have h498 := split_power (n := 1791153) (s := 3306688) (p := 19) (e := 2) (r := 3) h496 h497
  have h499 := split_power (n := 1791153) (s := 3306688) (p := 19) (e := 1) (r := 3) h472 h498
  have h500 := power 1194699051 2380815360 281 1 1 (by decide +kernel)
  have h501 := power 1194699051 2380815360 283 1 1 (by decide +kernel)
  have h502 := power 1194699051 2380815360 293 1 1 (by decide +kernel)
  have h503 := power 1194699051 2380815360 307 1 1 (by decide +kernel)
  have h504 := power 1194699051 2380815360 311 1 1 (by decide +kernel)
  have h505 := power 1194699051 2380815360 313 1 1 (by decide +kernel)
  have h506 := power 1194699051 2380815360 317 1 1 (by decide +kernel)
  have h507 := power 1194699051 2380815360 331 1 1 (by decide +kernel)
  have h508 := power 1194699051 2380815360 337 1 1 (by decide +kernel)
  have h509 := power 1194699051 2380815360 347 1 1 (by decide +kernel)
  have h510 := power 1194699051 2380815360 349 1 1 (by decide +kernel)
  have h511 := power 1194699051 2380815360 353 1 1 (by decide +kernel)
  have h512 := power 1194699051 2380815360 359 1 1 (by decide +kernel)
  have h513 := power 1194699051 2380815360 367 1 1 (by decide +kernel)
  have h514 := power 1194699051 2380815360 373 1 1 (by decide +kernel)
  have h515 := power 1194699051 2380815360 379 1 1 (by decide +kernel)
  have h516 := power 1194699051 2380815360 383 1 1 (by decide +kernel)
  have h517 := power 1194699051 2380815360 389 1 1 (by decide +kernel)
  have h518 := power 1194699051 2380815360 397 1 1 (by decide +kernel)
  have h519 := power 1194699051 2380815360 401 1 1 (by decide +kernel)
  have h520 := power 1194699051 2380815360 409 1 1 (by decide +kernel)
  have h521 := power 1194699051 2380815360 419 1 1 (by decide +kernel)
  have h522 := power 1194699051 2380815360 421 1 1 (by decide +kernel)
  have h523 := power 1194699051 2380815360 431 1 1 (by decide +kernel)
  have h524 := power 1194699051 2380815360 433 1 1 (by decide +kernel)
  have h525 := scan 1194699051 2380815360 435 2 (by decide +kernel)
  have h526 := split_prime (n := 1194699051) (s := 2380815360) (p := 433) (r := 1) (by decide) h525 (fun _ => h524)
  have h527 := split_prime (n := 1194699051) (s := 2380815360) (p := 431) (r := 1) (by decide) h526 (fun _ => h523)
  have h528 := split_prime (n := 1194699051) (s := 2380815360) (p := 429) (r := 1) (by decide) h527 (fun hp => False.elim ((by decide : ¬ Nat.Prime 429) hp))
  have h529 := split_prime (n := 1194699051) (s := 2380815360) (p := 427) (r := 1) (by decide) h528 (fun hp => False.elim ((by decide : ¬ Nat.Prime 427) hp))
  have h530 := split_prime (n := 1194699051) (s := 2380815360) (p := 425) (r := 1) (by decide) h529 (fun hp => False.elim ((by decide : ¬ Nat.Prime 425) hp))
  have h531 := split_prime (n := 1194699051) (s := 2380815360) (p := 423) (r := 1) (by decide) h530 (fun hp => False.elim ((by decide : ¬ Nat.Prime 423) hp))
  have h532 := split_prime (n := 1194699051) (s := 2380815360) (p := 421) (r := 1) (by decide) h531 (fun _ => h522)
  have h533 := split_prime (n := 1194699051) (s := 2380815360) (p := 419) (r := 1) (by decide) h532 (fun _ => h521)
  have h534 := split_prime (n := 1194699051) (s := 2380815360) (p := 417) (r := 1) (by decide) h533 (fun hp => False.elim ((by decide : ¬ Nat.Prime 417) hp))
  have h535 := split_prime (n := 1194699051) (s := 2380815360) (p := 415) (r := 1) (by decide) h534 (fun hp => False.elim ((by decide : ¬ Nat.Prime 415) hp))
  have h536 := split_prime (n := 1194699051) (s := 2380815360) (p := 413) (r := 1) (by decide) h535 (fun hp => False.elim ((by decide : ¬ Nat.Prime 413) hp))
  have h537 := split_prime (n := 1194699051) (s := 2380815360) (p := 411) (r := 1) (by decide) h536 (fun hp => False.elim ((by decide : ¬ Nat.Prime 411) hp))
  have h538 := split_prime (n := 1194699051) (s := 2380815360) (p := 409) (r := 1) (by decide) h537 (fun _ => h520)
  have h539 := split_prime (n := 1194699051) (s := 2380815360) (p := 407) (r := 1) (by decide) h538 (fun hp => False.elim ((by decide : ¬ Nat.Prime 407) hp))
  have h540 := split_prime (n := 1194699051) (s := 2380815360) (p := 405) (r := 1) (by decide) h539 (fun hp => False.elim ((by decide : ¬ Nat.Prime 405) hp))
  have h541 := split_prime (n := 1194699051) (s := 2380815360) (p := 403) (r := 1) (by decide) h540 (fun hp => False.elim ((by decide : ¬ Nat.Prime 403) hp))
  have h542 := split_prime (n := 1194699051) (s := 2380815360) (p := 401) (r := 1) (by decide) h541 (fun _ => h519)
  have h543 := split_prime (n := 1194699051) (s := 2380815360) (p := 399) (r := 1) (by decide) h542 (fun hp => False.elim ((by decide : ¬ Nat.Prime 399) hp))
  have h544 := split_prime (n := 1194699051) (s := 2380815360) (p := 397) (r := 1) (by decide) h543 (fun _ => h518)
  have h545 := split_prime (n := 1194699051) (s := 2380815360) (p := 395) (r := 1) (by decide) h544 (fun hp => False.elim ((by decide : ¬ Nat.Prime 395) hp))
  have h546 := split_prime (n := 1194699051) (s := 2380815360) (p := 393) (r := 1) (by decide) h545 (fun hp => False.elim ((by decide : ¬ Nat.Prime 393) hp))
  have h547 := split_prime (n := 1194699051) (s := 2380815360) (p := 391) (r := 1) (by decide) h546 (fun hp => False.elim ((by decide : ¬ Nat.Prime 391) hp))
  have h548 := split_prime (n := 1194699051) (s := 2380815360) (p := 389) (r := 1) (by decide) h547 (fun _ => h517)
  have h549 := split_prime (n := 1194699051) (s := 2380815360) (p := 387) (r := 1) (by decide) h548 (fun hp => False.elim ((by decide : ¬ Nat.Prime 387) hp))
  have h550 := split_prime (n := 1194699051) (s := 2380815360) (p := 385) (r := 1) (by decide) h549 (fun hp => False.elim ((by decide : ¬ Nat.Prime 385) hp))
  have h551 := split_prime (n := 1194699051) (s := 2380815360) (p := 383) (r := 1) (by decide) h550 (fun _ => h516)
  have h552 := split_prime (n := 1194699051) (s := 2380815360) (p := 381) (r := 1) (by decide) h551 (fun hp => False.elim ((by decide : ¬ Nat.Prime 381) hp))
  have h553 := split_prime (n := 1194699051) (s := 2380815360) (p := 379) (r := 1) (by decide) h552 (fun _ => h515)
  have h554 := split_prime (n := 1194699051) (s := 2380815360) (p := 377) (r := 1) (by decide) h553 (fun hp => False.elim ((by decide : ¬ Nat.Prime 377) hp))
  have h555 := split_prime (n := 1194699051) (s := 2380815360) (p := 375) (r := 1) (by decide) h554 (fun hp => False.elim ((by decide : ¬ Nat.Prime 375) hp))
  have h556 := split_prime (n := 1194699051) (s := 2380815360) (p := 373) (r := 1) (by decide) h555 (fun _ => h514)
  have h557 := split_prime (n := 1194699051) (s := 2380815360) (p := 371) (r := 1) (by decide) h556 (fun hp => False.elim ((by decide : ¬ Nat.Prime 371) hp))
  have h558 := split_prime (n := 1194699051) (s := 2380815360) (p := 369) (r := 1) (by decide) h557 (fun hp => False.elim ((by decide : ¬ Nat.Prime 369) hp))
  have h559 := split_prime (n := 1194699051) (s := 2380815360) (p := 367) (r := 1) (by decide) h558 (fun _ => h513)
  have h560 := split_prime (n := 1194699051) (s := 2380815360) (p := 365) (r := 1) (by decide) h559 (fun hp => False.elim ((by decide : ¬ Nat.Prime 365) hp))
  have h561 := split_prime (n := 1194699051) (s := 2380815360) (p := 363) (r := 1) (by decide) h560 (fun hp => False.elim ((by decide : ¬ Nat.Prime 363) hp))
  have h562 := split_prime (n := 1194699051) (s := 2380815360) (p := 361) (r := 1) (by decide) h561 (fun hp => False.elim ((by decide : ¬ Nat.Prime 361) hp))
  have h563 := split_prime (n := 1194699051) (s := 2380815360) (p := 359) (r := 1) (by decide) h562 (fun _ => h512)
  have h564 := split_prime (n := 1194699051) (s := 2380815360) (p := 357) (r := 1) (by decide) h563 (fun hp => False.elim ((by decide : ¬ Nat.Prime 357) hp))
  have h565 := split_prime (n := 1194699051) (s := 2380815360) (p := 355) (r := 1) (by decide) h564 (fun hp => False.elim ((by decide : ¬ Nat.Prime 355) hp))
  have h566 := split_prime (n := 1194699051) (s := 2380815360) (p := 353) (r := 1) (by decide) h565 (fun _ => h511)
  have h567 := split_prime (n := 1194699051) (s := 2380815360) (p := 351) (r := 1) (by decide) h566 (fun hp => False.elim ((by decide : ¬ Nat.Prime 351) hp))
  have h568 := split_prime (n := 1194699051) (s := 2380815360) (p := 349) (r := 1) (by decide) h567 (fun _ => h510)
  have h569 := split_prime (n := 1194699051) (s := 2380815360) (p := 347) (r := 1) (by decide) h568 (fun _ => h509)
  have h570 := split_prime (n := 1194699051) (s := 2380815360) (p := 345) (r := 1) (by decide) h569 (fun hp => False.elim ((by decide : ¬ Nat.Prime 345) hp))
  have h571 := split_prime (n := 1194699051) (s := 2380815360) (p := 343) (r := 1) (by decide) h570 (fun hp => False.elim ((by decide : ¬ Nat.Prime 343) hp))
  have h572 := split_prime (n := 1194699051) (s := 2380815360) (p := 341) (r := 1) (by decide) h571 (fun hp => False.elim ((by decide : ¬ Nat.Prime 341) hp))
  have h573 := split_prime (n := 1194699051) (s := 2380815360) (p := 339) (r := 1) (by decide) h572 (fun hp => False.elim ((by decide : ¬ Nat.Prime 339) hp))
  have h574 := split_prime (n := 1194699051) (s := 2380815360) (p := 337) (r := 1) (by decide) h573 (fun _ => h508)
  have h575 := split_prime (n := 1194699051) (s := 2380815360) (p := 335) (r := 1) (by decide) h574 (fun hp => False.elim ((by decide : ¬ Nat.Prime 335) hp))
  have h576 := split_prime (n := 1194699051) (s := 2380815360) (p := 333) (r := 1) (by decide) h575 (fun hp => False.elim ((by decide : ¬ Nat.Prime 333) hp))
  have h577 := split_prime (n := 1194699051) (s := 2380815360) (p := 331) (r := 1) (by decide) h576 (fun _ => h507)
  have h578 := split_prime (n := 1194699051) (s := 2380815360) (p := 329) (r := 1) (by decide) h577 (fun hp => False.elim ((by decide : ¬ Nat.Prime 329) hp))
  have h579 := split_prime (n := 1194699051) (s := 2380815360) (p := 327) (r := 1) (by decide) h578 (fun hp => False.elim ((by decide : ¬ Nat.Prime 327) hp))
  have h580 := split_prime (n := 1194699051) (s := 2380815360) (p := 325) (r := 1) (by decide) h579 (fun hp => False.elim ((by decide : ¬ Nat.Prime 325) hp))
  have h581 := split_prime (n := 1194699051) (s := 2380815360) (p := 323) (r := 1) (by decide) h580 (fun hp => False.elim ((by decide : ¬ Nat.Prime 323) hp))
  have h582 := split_prime (n := 1194699051) (s := 2380815360) (p := 321) (r := 1) (by decide) h581 (fun hp => False.elim ((by decide : ¬ Nat.Prime 321) hp))
  have h583 := split_prime (n := 1194699051) (s := 2380815360) (p := 319) (r := 1) (by decide) h582 (fun hp => False.elim ((by decide : ¬ Nat.Prime 319) hp))
  have h584 := split_prime (n := 1194699051) (s := 2380815360) (p := 317) (r := 1) (by decide) h583 (fun _ => h506)
  have h585 := split_prime (n := 1194699051) (s := 2380815360) (p := 315) (r := 1) (by decide) h584 (fun hp => False.elim ((by decide : ¬ Nat.Prime 315) hp))
  have h586 := split_prime (n := 1194699051) (s := 2380815360) (p := 313) (r := 1) (by decide) h585 (fun _ => h505)
  have h587 := split_prime (n := 1194699051) (s := 2380815360) (p := 311) (r := 1) (by decide) h586 (fun _ => h504)
  have h588 := split_prime (n := 1194699051) (s := 2380815360) (p := 309) (r := 1) (by decide) h587 (fun hp => False.elim ((by decide : ¬ Nat.Prime 309) hp))
  have h589 := split_prime (n := 1194699051) (s := 2380815360) (p := 307) (r := 1) (by decide) h588 (fun _ => h503)
  have h590 := split_prime (n := 1194699051) (s := 2380815360) (p := 305) (r := 1) (by decide) h589 (fun hp => False.elim ((by decide : ¬ Nat.Prime 305) hp))
  have h591 := split_prime (n := 1194699051) (s := 2380815360) (p := 303) (r := 1) (by decide) h590 (fun hp => False.elim ((by decide : ¬ Nat.Prime 303) hp))
  have h592 := split_prime (n := 1194699051) (s := 2380815360) (p := 301) (r := 1) (by decide) h591 (fun hp => False.elim ((by decide : ¬ Nat.Prime 301) hp))
  have h593 := split_prime (n := 1194699051) (s := 2380815360) (p := 299) (r := 1) (by decide) h592 (fun hp => False.elim ((by decide : ¬ Nat.Prime 299) hp))
  have h594 := split_prime (n := 1194699051) (s := 2380815360) (p := 297) (r := 1) (by decide) h593 (fun hp => False.elim ((by decide : ¬ Nat.Prime 297) hp))
  have h595 := split_prime (n := 1194699051) (s := 2380815360) (p := 295) (r := 1) (by decide) h594 (fun hp => False.elim ((by decide : ¬ Nat.Prime 295) hp))
  have h596 := split_prime (n := 1194699051) (s := 2380815360) (p := 293) (r := 1) (by decide) h595 (fun _ => h502)
  have h597 := split_prime (n := 1194699051) (s := 2380815360) (p := 291) (r := 1) (by decide) h596 (fun hp => False.elim ((by decide : ¬ Nat.Prime 291) hp))
  have h598 := split_prime (n := 1194699051) (s := 2380815360) (p := 289) (r := 1) (by decide) h597 (fun hp => False.elim ((by decide : ¬ Nat.Prime 289) hp))
  have h599 := split_prime (n := 1194699051) (s := 2380815360) (p := 287) (r := 1) (by decide) h598 (fun hp => False.elim ((by decide : ¬ Nat.Prime 287) hp))
  have h600 := split_prime (n := 1194699051) (s := 2380815360) (p := 285) (r := 1) (by decide) h599 (fun hp => False.elim ((by decide : ¬ Nat.Prime 285) hp))
  have h601 := split_prime (n := 1194699051) (s := 2380815360) (p := 283) (r := 1) (by decide) h600 (fun _ => h501)
  have h602 := split_prime (n := 1194699051) (s := 2380815360) (p := 281) (r := 1) (by decide) h601 (fun _ => h500)
  have h603 := split_prime (n := 1194699051) (s := 2380815360) (p := 279) (r := 1) (by decide) h602 (fun hp => False.elim ((by decide : ¬ Nat.Prime 279) hp))
  have h604 := split_jump (n := 1194699051) (s := 2380815360) (p := 31) (B := 277) (r := 1) (by decide) (by decide) h603
  have h605 := power 41196519 79360512 29 2 2 (by decide +kernel)
  have h606 := split_power (n := 41196519) (s := 79360512) (p := 29) (e := 1) (r := 2) h604 h605
  have h607 := power 1277092089 2539536384 179 1 1 (by decide +kernel)
  have h608 := power 1277092089 2539536384 181 1 1 (by decide +kernel)
  have h609 := power 1277092089 2539536384 191 1 1 (by decide +kernel)
  have h610 := power 1277092089 2539536384 193 1 1 (by decide +kernel)
  have h611 := power 1277092089 2539536384 197 1 1 (by decide +kernel)
  have h612 := power 1277092089 2539536384 199 1 1 (by decide +kernel)
  have h613 := power 1277092089 2539536384 211 1 1 (by decide +kernel)
  have h614 := power 1277092089 2539536384 223 1 1 (by decide +kernel)
  have h615 := power 1277092089 2539536384 227 1 1 (by decide +kernel)
  have h616 := power 1277092089 2539536384 229 1 1 (by decide +kernel)
  have h617 := power 1277092089 2539536384 233 1 1 (by decide +kernel)
  have h618 := power 1277092089 2539536384 239 1 1 (by decide +kernel)
  have h619 := power 1277092089 2539536384 241 1 1 (by decide +kernel)
  have h620 := power 1277092089 2539536384 251 1 1 (by decide +kernel)
  have h621 := power 1277092089 2539536384 257 1 1 (by decide +kernel)
  have h622 := scan 1277092089 2539536384 259 2 (by decide +kernel)
  have h623 := split_prime (n := 1277092089) (s := 2539536384) (p := 257) (r := 1) (by decide) h622 (fun _ => h621)
  have h624 := split_prime (n := 1277092089) (s := 2539536384) (p := 255) (r := 1) (by decide) h623 (fun hp => False.elim ((by decide : ¬ Nat.Prime 255) hp))
  have h625 := split_prime (n := 1277092089) (s := 2539536384) (p := 253) (r := 1) (by decide) h624 (fun hp => False.elim ((by decide : ¬ Nat.Prime 253) hp))
  have h626 := split_prime (n := 1277092089) (s := 2539536384) (p := 251) (r := 1) (by decide) h625 (fun _ => h620)
  have h627 := split_prime (n := 1277092089) (s := 2539536384) (p := 249) (r := 1) (by decide) h626 (fun hp => False.elim ((by decide : ¬ Nat.Prime 249) hp))
  have h628 := split_prime (n := 1277092089) (s := 2539536384) (p := 247) (r := 1) (by decide) h627 (fun hp => False.elim ((by decide : ¬ Nat.Prime 247) hp))
  have h629 := split_prime (n := 1277092089) (s := 2539536384) (p := 245) (r := 1) (by decide) h628 (fun hp => False.elim ((by decide : ¬ Nat.Prime 245) hp))
  have h630 := split_prime (n := 1277092089) (s := 2539536384) (p := 243) (r := 1) (by decide) h629 (fun hp => False.elim ((by decide : ¬ Nat.Prime 243) hp))
  have h631 := split_prime (n := 1277092089) (s := 2539536384) (p := 241) (r := 1) (by decide) h630 (fun _ => h619)
  have h632 := split_prime (n := 1277092089) (s := 2539536384) (p := 239) (r := 1) (by decide) h631 (fun _ => h618)
  have h633 := split_prime (n := 1277092089) (s := 2539536384) (p := 237) (r := 1) (by decide) h632 (fun hp => False.elim ((by decide : ¬ Nat.Prime 237) hp))
  have h634 := split_prime (n := 1277092089) (s := 2539536384) (p := 235) (r := 1) (by decide) h633 (fun hp => False.elim ((by decide : ¬ Nat.Prime 235) hp))
  have h635 := split_prime (n := 1277092089) (s := 2539536384) (p := 233) (r := 1) (by decide) h634 (fun _ => h617)
  have h636 := split_prime (n := 1277092089) (s := 2539536384) (p := 231) (r := 1) (by decide) h635 (fun hp => False.elim ((by decide : ¬ Nat.Prime 231) hp))
  have h637 := split_prime (n := 1277092089) (s := 2539536384) (p := 229) (r := 1) (by decide) h636 (fun _ => h616)
  have h638 := split_prime (n := 1277092089) (s := 2539536384) (p := 227) (r := 1) (by decide) h637 (fun _ => h615)
  have h639 := split_prime (n := 1277092089) (s := 2539536384) (p := 225) (r := 1) (by decide) h638 (fun hp => False.elim ((by decide : ¬ Nat.Prime 225) hp))
  have h640 := split_prime (n := 1277092089) (s := 2539536384) (p := 223) (r := 1) (by decide) h639 (fun _ => h614)
  have h641 := split_prime (n := 1277092089) (s := 2539536384) (p := 221) (r := 1) (by decide) h640 (fun hp => False.elim ((by decide : ¬ Nat.Prime 221) hp))
  have h642 := split_prime (n := 1277092089) (s := 2539536384) (p := 219) (r := 1) (by decide) h641 (fun hp => False.elim ((by decide : ¬ Nat.Prime 219) hp))
  have h643 := split_prime (n := 1277092089) (s := 2539536384) (p := 217) (r := 1) (by decide) h642 (fun hp => False.elim ((by decide : ¬ Nat.Prime 217) hp))
  have h644 := split_prime (n := 1277092089) (s := 2539536384) (p := 215) (r := 1) (by decide) h643 (fun hp => False.elim ((by decide : ¬ Nat.Prime 215) hp))
  have h645 := split_prime (n := 1277092089) (s := 2539536384) (p := 213) (r := 1) (by decide) h644 (fun hp => False.elim ((by decide : ¬ Nat.Prime 213) hp))
  have h646 := split_prime (n := 1277092089) (s := 2539536384) (p := 211) (r := 1) (by decide) h645 (fun _ => h613)
  have h647 := split_prime (n := 1277092089) (s := 2539536384) (p := 209) (r := 1) (by decide) h646 (fun hp => False.elim ((by decide : ¬ Nat.Prime 209) hp))
  have h648 := split_prime (n := 1277092089) (s := 2539536384) (p := 207) (r := 1) (by decide) h647 (fun hp => False.elim ((by decide : ¬ Nat.Prime 207) hp))
  have h649 := split_prime (n := 1277092089) (s := 2539536384) (p := 205) (r := 1) (by decide) h648 (fun hp => False.elim ((by decide : ¬ Nat.Prime 205) hp))
  have h650 := split_prime (n := 1277092089) (s := 2539536384) (p := 203) (r := 1) (by decide) h649 (fun hp => False.elim ((by decide : ¬ Nat.Prime 203) hp))
  have h651 := split_prime (n := 1277092089) (s := 2539536384) (p := 201) (r := 1) (by decide) h650 (fun hp => False.elim ((by decide : ¬ Nat.Prime 201) hp))
  have h652 := split_prime (n := 1277092089) (s := 2539536384) (p := 199) (r := 1) (by decide) h651 (fun _ => h612)
  have h653 := split_prime (n := 1277092089) (s := 2539536384) (p := 197) (r := 1) (by decide) h652 (fun _ => h611)
  have h654 := split_prime (n := 1277092089) (s := 2539536384) (p := 195) (r := 1) (by decide) h653 (fun hp => False.elim ((by decide : ¬ Nat.Prime 195) hp))
  have h655 := split_prime (n := 1277092089) (s := 2539536384) (p := 193) (r := 1) (by decide) h654 (fun _ => h610)
  have h656 := split_prime (n := 1277092089) (s := 2539536384) (p := 191) (r := 1) (by decide) h655 (fun _ => h609)
  have h657 := split_prime (n := 1277092089) (s := 2539536384) (p := 189) (r := 1) (by decide) h656 (fun hp => False.elim ((by decide : ¬ Nat.Prime 189) hp))
  have h658 := split_prime (n := 1277092089) (s := 2539536384) (p := 187) (r := 1) (by decide) h657 (fun hp => False.elim ((by decide : ¬ Nat.Prime 187) hp))
  have h659 := split_prime (n := 1277092089) (s := 2539536384) (p := 185) (r := 1) (by decide) h658 (fun hp => False.elim ((by decide : ¬ Nat.Prime 185) hp))
  have h660 := split_prime (n := 1277092089) (s := 2539536384) (p := 183) (r := 1) (by decide) h659 (fun hp => False.elim ((by decide : ¬ Nat.Prime 183) hp))
  have h661 := split_prime (n := 1277092089) (s := 2539536384) (p := 181) (r := 1) (by decide) h660 (fun _ => h608)
  have h662 := split_prime (n := 1277092089) (s := 2539536384) (p := 179) (r := 1) (by decide) h661 (fun _ => h607)
  have h663 := split_prime (n := 1277092089) (s := 2539536384) (p := 177) (r := 1) (by decide) h662 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h664 := split_prime (n := 1277092089) (s := 2539536384) (p := 175) (r := 1) (by decide) h663 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h665 := split_jump (n := 1277092089) (s := 2539536384) (p := 33) (B := 173) (r := 1) (by decide) (by decide) h664
  have h666 := power 41196519 79360512 31 2 2 (by decide +kernel)
  have h667 := split_power (n := 41196519) (s := 79360512) (p := 31) (e := 1) (r := 2) h665 h666
  have h668 := power 41196519 79360512 37 1 2 (by decide +kernel)
  have h669 := power 41196519 79360512 41 1 2 (by decide +kernel)
  have h670 := power 41196519 79360512 43 1 2 (by decide +kernel)
  have h671 := power 41196519 79360512 47 1 2 (by decide +kernel)
  have h672 := scan 41196519 79360512 49 3 (by decide +kernel)
  have h673 := split_prime (n := 41196519) (s := 79360512) (p := 47) (r := 2) (by decide) h672 (fun _ => h671)
  have h674 := split_prime (n := 41196519) (s := 79360512) (p := 45) (r := 2) (by decide) h673 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h675 := split_prime (n := 41196519) (s := 79360512) (p := 43) (r := 2) (by decide) h674 (fun _ => h670)
  have h676 := split_prime (n := 41196519) (s := 79360512) (p := 41) (r := 2) (by decide) h675 (fun _ => h669)
  have h677 := split_prime (n := 41196519) (s := 79360512) (p := 39) (r := 2) (by decide) h676 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h678 := split_prime (n := 41196519) (s := 79360512) (p := 37) (r := 2) (by decide) h677 (fun _ => h668)
  have h679 := split_prime (n := 41196519) (s := 79360512) (p := 35) (r := 2) (by decide) h678 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h680 := split_prime (n := 41196519) (s := 79360512) (p := 33) (r := 2) (by decide) h679 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h681 := split_prime (n := 41196519) (s := 79360512) (p := 31) (r := 2) (by decide) h680 (fun _ => h667)
  have h682 := split_prime (n := 41196519) (s := 79360512) (p := 29) (r := 2) (by decide) h681 (fun _ => h606)
  have h683 := split_prime (n := 41196519) (s := 79360512) (p := 27) (r := 2) (by decide) h682 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h684 := split_jump (n := 41196519) (s := 79360512) (p := 25) (B := 25) (r := 2) (by decide) (by decide) h683
  have h685 := power 947519937 1828598464 29 1 2 (by decide +kernel)
  have h686 := power 947519937 1828598464 31 1 2 (by decide +kernel)
  have h687 := power 947519937 1828598464 37 1 2 (by decide +kernel)
  have h688 := power 947519937 1828598464 41 1 2 (by decide +kernel)
  have h689 := power 947519937 1828598464 43 1 2 (by decide +kernel)
  have h690 := scan 947519937 1828598464 45 3 (by decide +kernel)
  have h691 := split_prime (n := 947519937) (s := 1828598464) (p := 43) (r := 2) (by decide) h690 (fun _ => h689)
  have h692 := split_prime (n := 947519937) (s := 1828598464) (p := 41) (r := 2) (by decide) h691 (fun _ => h688)
  have h693 := split_prime (n := 947519937) (s := 1828598464) (p := 39) (r := 2) (by decide) h692 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h694 := split_prime (n := 947519937) (s := 1828598464) (p := 37) (r := 2) (by decide) h693 (fun _ => h687)
  have h695 := split_prime (n := 947519937) (s := 1828598464) (p := 35) (r := 2) (by decide) h694 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h696 := split_prime (n := 947519937) (s := 1828598464) (p := 33) (r := 2) (by decide) h695 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h697 := split_prime (n := 947519937) (s := 1828598464) (p := 31) (r := 2) (by decide) h696 (fun _ => h686)
  have h698 := split_prime (n := 947519937) (s := 1828598464) (p := 29) (r := 2) (by decide) h697 (fun _ => h685)
  have h699 := split_jump (n := 947519937) (s := 1828598464) (p := 25) (B := 27) (r := 2) (by decide) (by decide) h698
  have h700 := power 1791153 3306688 23 3 3 (by decide +kernel)
  have h701 := split_power (n := 1791153) (s := 3306688) (p := 23) (e := 2) (r := 3) h699 h700
  have h702 := split_power (n := 1791153) (s := 3306688) (p := 23) (e := 1) (r := 3) h684 h701
  have h703 := power 51943437 99200640 31 1 2 (by decide +kernel)
  have h704 := power 51943437 99200640 37 1 2 (by decide +kernel)
  have h705 := power 51943437 99200640 41 1 2 (by decide +kernel)
  have h706 := scan 51943437 99200640 43 3 (by decide +kernel)
  have h707 := split_prime (n := 51943437) (s := 99200640) (p := 41) (r := 2) (by decide) h706 (fun _ => h705)
  have h708 := split_prime (n := 51943437) (s := 99200640) (p := 39) (r := 2) (by decide) h707 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h709 := split_prime (n := 51943437) (s := 99200640) (p := 37) (r := 2) (by decide) h708 (fun _ => h704)
  have h710 := split_prime (n := 51943437) (s := 99200640) (p := 35) (r := 2) (by decide) h709 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h711 := split_prime (n := 51943437) (s := 99200640) (p := 33) (r := 2) (by decide) h710 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h712 := split_prime (n := 51943437) (s := 99200640) (p := 31) (r := 2) (by decide) h711 (fun _ => h703)
  have h713 := power 1791153 3306688 29 2 3 (by decide +kernel)
  have h714 := split_power (n := 1791153) (s := 3306688) (p := 29) (e := 1) (r := 3) h712 h713
  have h715 := power 55525743 105814016 37 1 2 (by decide +kernel)
  have h716 := power 55525743 105814016 41 1 2 (by decide +kernel)
  have h717 := scan 55525743 105814016 43 3 (by decide +kernel)
  have h718 := split_prime (n := 55525743) (s := 105814016) (p := 41) (r := 2) (by decide) h717 (fun _ => h716)
  have h719 := split_prime (n := 55525743) (s := 105814016) (p := 39) (r := 2) (by decide) h718 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h720 := split_prime (n := 55525743) (s := 105814016) (p := 37) (r := 2) (by decide) h719 (fun _ => h715)
  have h721 := split_prime (n := 55525743) (s := 105814016) (p := 35) (r := 2) (by decide) h720 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h722 := split_prime (n := 55525743) (s := 105814016) (p := 33) (r := 2) (by decide) h721 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h723 := power 1791153 3306688 31 2 3 (by decide +kernel)
  have h724 := split_power (n := 1791153) (s := 3306688) (p := 31) (e := 1) (r := 3) h722 h723
  have h725 := power 1791153 3306688 37 1 3 (by decide +kernel)
  have h726 := scan 1791153 3306688 39 4 (by decide +kernel)
  have h727 := split_prime (n := 1791153) (s := 3306688) (p := 37) (r := 3) (by decide) h726 (fun _ => h725)
  have h728 := split_prime (n := 1791153) (s := 3306688) (p := 35) (r := 3) (by decide) h727 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h729 := split_prime (n := 1791153) (s := 3306688) (p := 33) (r := 3) (by decide) h728 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h730 := split_prime (n := 1791153) (s := 3306688) (p := 31) (r := 3) (by decide) h729 (fun _ => h724)
  have h731 := split_prime (n := 1791153) (s := 3306688) (p := 29) (r := 3) (by decide) h730 (fun _ => h714)
  have h732 := split_prime (n := 1791153) (s := 3306688) (p := 27) (r := 3) (by decide) h731 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h733 := split_prime (n := 1791153) (s := 3306688) (p := 25) (r := 3) (by decide) h732 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h734 := split_prime (n := 1791153) (s := 3306688) (p := 23) (r := 3) (by decide) h733 (fun _ => h702)
  have h735 := split_prime (n := 1791153) (s := 3306688) (p := 21) (r := 3) (by decide) h734 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h736 := split_prime (n := 1791153) (s := 3306688) (p := 19) (r := 3) (by decide) h735 (fun _ => h499)
  have h737 := split_prime (n := 1791153) (s := 3306688) (p := 17) (r := 3) (by decide) h736 (fun _ => h265)
  have h738 := split_prime (n := 1791153) (s := 3306688) (p := 15) (r := 3) (by decide) h737 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h739 := power 395844813 778016448 59 1 2 (by decide +kernel)
  have h740 := power 395844813 778016448 61 1 2 (by decide +kernel)
  have h741 := power 395844813 778016448 67 1 2 (by decide +kernel)
  have h742 := power 395844813 778016448 71 1 2 (by decide +kernel)
  have h743 := power 395844813 778016448 73 1 2 (by decide +kernel)
  have h744 := power 395844813 778016448 79 1 2 (by decide +kernel)
  have h745 := power 395844813 778016448 83 1 2 (by decide +kernel)
  have h746 := power 395844813 778016448 89 1 2 (by decide +kernel)
  have h747 := power 395844813 778016448 97 1 2 (by decide +kernel)
  have h748 := power 395844813 778016448 101 1 2 (by decide +kernel)
  have h749 := power 395844813 778016448 103 1 2 (by decide +kernel)
  have h750 := power 395844813 778016448 107 1 2 (by decide +kernel)
  have h751 := power 395844813 778016448 109 1 2 (by decide +kernel)
  have h752 := power 395844813 778016448 113 1 2 (by decide +kernel)
  have h753 := power 395844813 778016448 127 1 2 (by decide +kernel)
  have h754 := power 395844813 778016448 131 1 2 (by decide +kernel)
  have h755 := scan 395844813 778016448 133 3 (by decide +kernel)
  have h756 := split_prime (n := 395844813) (s := 778016448) (p := 131) (r := 2) (by decide) h755 (fun _ => h754)
  have h757 := split_prime (n := 395844813) (s := 778016448) (p := 129) (r := 2) (by decide) h756 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h758 := split_prime (n := 395844813) (s := 778016448) (p := 127) (r := 2) (by decide) h757 (fun _ => h753)
  have h759 := split_prime (n := 395844813) (s := 778016448) (p := 125) (r := 2) (by decide) h758 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h760 := split_prime (n := 395844813) (s := 778016448) (p := 123) (r := 2) (by decide) h759 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h761 := split_prime (n := 395844813) (s := 778016448) (p := 121) (r := 2) (by decide) h760 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h762 := split_prime (n := 395844813) (s := 778016448) (p := 119) (r := 2) (by decide) h761 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h763 := split_prime (n := 395844813) (s := 778016448) (p := 117) (r := 2) (by decide) h762 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h764 := split_prime (n := 395844813) (s := 778016448) (p := 115) (r := 2) (by decide) h763 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h765 := split_prime (n := 395844813) (s := 778016448) (p := 113) (r := 2) (by decide) h764 (fun _ => h752)
  have h766 := split_prime (n := 395844813) (s := 778016448) (p := 111) (r := 2) (by decide) h765 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h767 := split_prime (n := 395844813) (s := 778016448) (p := 109) (r := 2) (by decide) h766 (fun _ => h751)
  have h768 := split_prime (n := 395844813) (s := 778016448) (p := 107) (r := 2) (by decide) h767 (fun _ => h750)
  have h769 := split_prime (n := 395844813) (s := 778016448) (p := 105) (r := 2) (by decide) h768 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h770 := split_prime (n := 395844813) (s := 778016448) (p := 103) (r := 2) (by decide) h769 (fun _ => h749)
  have h771 := split_prime (n := 395844813) (s := 778016448) (p := 101) (r := 2) (by decide) h770 (fun _ => h748)
  have h772 := split_prime (n := 395844813) (s := 778016448) (p := 99) (r := 2) (by decide) h771 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h773 := split_prime (n := 395844813) (s := 778016448) (p := 97) (r := 2) (by decide) h772 (fun _ => h747)
  have h774 := split_prime (n := 395844813) (s := 778016448) (p := 95) (r := 2) (by decide) h773 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h775 := split_prime (n := 395844813) (s := 778016448) (p := 93) (r := 2) (by decide) h774 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h776 := split_prime (n := 395844813) (s := 778016448) (p := 91) (r := 2) (by decide) h775 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h777 := split_prime (n := 395844813) (s := 778016448) (p := 89) (r := 2) (by decide) h776 (fun _ => h746)
  have h778 := split_prime (n := 395844813) (s := 778016448) (p := 87) (r := 2) (by decide) h777 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h779 := split_prime (n := 395844813) (s := 778016448) (p := 85) (r := 2) (by decide) h778 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h780 := split_prime (n := 395844813) (s := 778016448) (p := 83) (r := 2) (by decide) h779 (fun _ => h745)
  have h781 := split_prime (n := 395844813) (s := 778016448) (p := 81) (r := 2) (by decide) h780 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h782 := split_prime (n := 395844813) (s := 778016448) (p := 79) (r := 2) (by decide) h781 (fun _ => h744)
  have h783 := split_prime (n := 395844813) (s := 778016448) (p := 77) (r := 2) (by decide) h782 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h784 := split_prime (n := 395844813) (s := 778016448) (p := 75) (r := 2) (by decide) h783 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h785 := split_prime (n := 395844813) (s := 778016448) (p := 73) (r := 2) (by decide) h784 (fun _ => h743)
  have h786 := split_prime (n := 395844813) (s := 778016448) (p := 71) (r := 2) (by decide) h785 (fun _ => h742)
  have h787 := split_prime (n := 395844813) (s := 778016448) (p := 69) (r := 2) (by decide) h786 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h788 := split_prime (n := 395844813) (s := 778016448) (p := 67) (r := 2) (by decide) h787 (fun _ => h741)
  have h789 := split_prime (n := 395844813) (s := 778016448) (p := 65) (r := 2) (by decide) h788 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h790 := split_prime (n := 395844813) (s := 778016448) (p := 63) (r := 2) (by decide) h789 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h791 := split_prime (n := 395844813) (s := 778016448) (p := 61) (r := 2) (by decide) h790 (fun _ => h740)
  have h792 := split_prime (n := 395844813) (s := 778016448) (p := 59) (r := 2) (by decide) h791 (fun _ => h739)
  have h793 := split_prime (n := 395844813) (s := 778016448) (p := 57) (r := 2) (by decide) h792 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h794 := split_jump (n := 395844813) (s := 778016448) (p := 19) (B := 55) (r := 2) (by decide) (by decide) h793
  have h795 := power 23284989 43223136 17 2 3 (by decide +kernel)
  have h796 := split_power (n := 23284989) (s := 43223136) (p := 17) (e := 1) (r := 3) h794 h795
  have h797 := power 442414791 864462720 43 1 2 (by decide +kernel)
  have h798 := power 442414791 864462720 47 1 2 (by decide +kernel)
  have h799 := power 442414791 864462720 53 1 2 (by decide +kernel)
  have h800 := power 442414791 864462720 59 1 2 (by decide +kernel)
  have h801 := power 442414791 864462720 61 1 2 (by decide +kernel)
  have h802 := power 442414791 864462720 67 1 2 (by decide +kernel)
  have h803 := power 442414791 864462720 71 1 2 (by decide +kernel)
  have h804 := power 442414791 864462720 73 1 2 (by decide +kernel)
  have h805 := power 442414791 864462720 79 1 2 (by decide +kernel)
  have h806 := power 442414791 864462720 83 1 2 (by decide +kernel)
  have h807 := power 442414791 864462720 89 1 2 (by decide +kernel)
  have h808 := power 442414791 864462720 97 1 2 (by decide +kernel)
  have h809 := scan 442414791 864462720 99 3 (by decide +kernel)
  have h810 := split_prime (n := 442414791) (s := 864462720) (p := 97) (r := 2) (by decide) h809 (fun _ => h808)
  have h811 := split_prime (n := 442414791) (s := 864462720) (p := 95) (r := 2) (by decide) h810 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h812 := split_prime (n := 442414791) (s := 864462720) (p := 93) (r := 2) (by decide) h811 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h813 := split_prime (n := 442414791) (s := 864462720) (p := 91) (r := 2) (by decide) h812 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h814 := split_prime (n := 442414791) (s := 864462720) (p := 89) (r := 2) (by decide) h813 (fun _ => h807)
  have h815 := split_prime (n := 442414791) (s := 864462720) (p := 87) (r := 2) (by decide) h814 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h816 := split_prime (n := 442414791) (s := 864462720) (p := 85) (r := 2) (by decide) h815 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h817 := split_prime (n := 442414791) (s := 864462720) (p := 83) (r := 2) (by decide) h816 (fun _ => h806)
  have h818 := split_prime (n := 442414791) (s := 864462720) (p := 81) (r := 2) (by decide) h817 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h819 := split_prime (n := 442414791) (s := 864462720) (p := 79) (r := 2) (by decide) h818 (fun _ => h805)
  have h820 := split_prime (n := 442414791) (s := 864462720) (p := 77) (r := 2) (by decide) h819 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h821 := split_prime (n := 442414791) (s := 864462720) (p := 75) (r := 2) (by decide) h820 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h822 := split_prime (n := 442414791) (s := 864462720) (p := 73) (r := 2) (by decide) h821 (fun _ => h804)
  have h823 := split_prime (n := 442414791) (s := 864462720) (p := 71) (r := 2) (by decide) h822 (fun _ => h803)
  have h824 := split_prime (n := 442414791) (s := 864462720) (p := 69) (r := 2) (by decide) h823 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h825 := split_prime (n := 442414791) (s := 864462720) (p := 67) (r := 2) (by decide) h824 (fun _ => h802)
  have h826 := split_prime (n := 442414791) (s := 864462720) (p := 65) (r := 2) (by decide) h825 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h827 := split_prime (n := 442414791) (s := 864462720) (p := 63) (r := 2) (by decide) h826 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h828 := split_prime (n := 442414791) (s := 864462720) (p := 61) (r := 2) (by decide) h827 (fun _ => h801)
  have h829 := split_prime (n := 442414791) (s := 864462720) (p := 59) (r := 2) (by decide) h828 (fun _ => h800)
  have h830 := split_prime (n := 442414791) (s := 864462720) (p := 57) (r := 2) (by decide) h829 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h831 := split_prime (n := 442414791) (s := 864462720) (p := 55) (r := 2) (by decide) h830 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h832 := split_prime (n := 442414791) (s := 864462720) (p := 53) (r := 2) (by decide) h831 (fun _ => h799)
  have h833 := split_prime (n := 442414791) (s := 864462720) (p := 51) (r := 2) (by decide) h832 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h834 := split_prime (n := 442414791) (s := 864462720) (p := 49) (r := 2) (by decide) h833 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h835 := split_prime (n := 442414791) (s := 864462720) (p := 47) (r := 2) (by decide) h834 (fun _ => h798)
  have h836 := split_prime (n := 442414791) (s := 864462720) (p := 45) (r := 2) (by decide) h835 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h837 := split_prime (n := 442414791) (s := 864462720) (p := 43) (r := 2) (by decide) h836 (fun _ => h797)
  have h838 := split_jump (n := 442414791) (s := 864462720) (p := 21) (B := 41) (r := 2) (by decide) (by decide) h837
  have h839 := power 23284989 43223136 19 2 3 (by decide +kernel)
  have h840 := split_power (n := 23284989) (s := 43223136) (p := 19) (e := 1) (r := 3) h838 h839
  have h841 := power 535554747 1037355264 31 1 2 (by decide +kernel)
  have h842 := power 535554747 1037355264 37 1 2 (by decide +kernel)
  have h843 := power 535554747 1037355264 41 1 2 (by decide +kernel)
  have h844 := power 535554747 1037355264 43 1 2 (by decide +kernel)
  have h845 := power 535554747 1037355264 47 1 2 (by decide +kernel)
  have h846 := scan 535554747 1037355264 49 3 (by decide +kernel)
  have h847 := split_prime (n := 535554747) (s := 1037355264) (p := 47) (r := 2) (by decide) h846 (fun _ => h845)
  have h848 := split_prime (n := 535554747) (s := 1037355264) (p := 45) (r := 2) (by decide) h847 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h849 := split_prime (n := 535554747) (s := 1037355264) (p := 43) (r := 2) (by decide) h848 (fun _ => h844)
  have h850 := split_prime (n := 535554747) (s := 1037355264) (p := 41) (r := 2) (by decide) h849 (fun _ => h843)
  have h851 := split_prime (n := 535554747) (s := 1037355264) (p := 39) (r := 2) (by decide) h850 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h852 := split_prime (n := 535554747) (s := 1037355264) (p := 37) (r := 2) (by decide) h851 (fun _ => h842)
  have h853 := split_prime (n := 535554747) (s := 1037355264) (p := 35) (r := 2) (by decide) h852 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h854 := split_prime (n := 535554747) (s := 1037355264) (p := 33) (r := 2) (by decide) h853 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h855 := split_prime (n := 535554747) (s := 1037355264) (p := 31) (r := 2) (by decide) h854 (fun _ => h841)
  have h856 := split_jump (n := 535554747) (s := 1037355264) (p := 25) (B := 29) (r := 2) (by decide) (by decide) h855
  have h857 := power 23284989 43223136 23 2 3 (by decide +kernel)
  have h858 := split_power (n := 23284989) (s := 43223136) (p := 23) (e := 1) (r := 3) h856 h857
  have h859 := power 675264681 1296694080 31 1 2 (by decide +kernel)
  have h860 := power 675264681 1296694080 37 1 2 (by decide +kernel)
  have h861 := power 675264681 1296694080 41 1 2 (by decide +kernel)
  have h862 := power 675264681 1296694080 43 1 2 (by decide +kernel)
  have h863 := scan 675264681 1296694080 45 3 (by decide +kernel)
  have h864 := split_prime (n := 675264681) (s := 1296694080) (p := 43) (r := 2) (by decide) h863 (fun _ => h862)
  have h865 := split_prime (n := 675264681) (s := 1296694080) (p := 41) (r := 2) (by decide) h864 (fun _ => h861)
  have h866 := split_prime (n := 675264681) (s := 1296694080) (p := 39) (r := 2) (by decide) h865 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h867 := split_prime (n := 675264681) (s := 1296694080) (p := 37) (r := 2) (by decide) h866 (fun _ => h860)
  have h868 := split_prime (n := 675264681) (s := 1296694080) (p := 35) (r := 2) (by decide) h867 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h869 := split_prime (n := 675264681) (s := 1296694080) (p := 33) (r := 2) (by decide) h868 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h870 := split_prime (n := 675264681) (s := 1296694080) (p := 31) (r := 2) (by decide) h869 (fun _ => h859)
  have h871 := power 23284989 43223136 29 2 3 (by decide +kernel)
  have h872 := split_power (n := 23284989) (s := 43223136) (p := 29) (e := 1) (r := 3) h870 h871
  have h873 := power 721834659 1383140352 37 1 2 (by decide +kernel)
  have h874 := power 721834659 1383140352 41 1 2 (by decide +kernel)
  have h875 := power 721834659 1383140352 43 1 2 (by decide +kernel)
  have h876 := scan 721834659 1383140352 45 3 (by decide +kernel)
  have h877 := split_prime (n := 721834659) (s := 1383140352) (p := 43) (r := 2) (by decide) h876 (fun _ => h875)
  have h878 := split_prime (n := 721834659) (s := 1383140352) (p := 41) (r := 2) (by decide) h877 (fun _ => h874)
  have h879 := split_prime (n := 721834659) (s := 1383140352) (p := 39) (r := 2) (by decide) h878 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h880 := split_prime (n := 721834659) (s := 1383140352) (p := 37) (r := 2) (by decide) h879 (fun _ => h873)
  have h881 := split_prime (n := 721834659) (s := 1383140352) (p := 35) (r := 2) (by decide) h880 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h882 := split_prime (n := 721834659) (s := 1383140352) (p := 33) (r := 2) (by decide) h881 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h883 := power 23284989 43223136 31 2 3 (by decide +kernel)
  have h884 := split_power (n := 23284989) (s := 43223136) (p := 31) (e := 1) (r := 3) h882 h883
  have h885 := power 23284989 43223136 37 1 3 (by decide +kernel)
  have h886 := scan 23284989 43223136 39 4 (by decide +kernel)
  have h887 := split_prime (n := 23284989) (s := 43223136) (p := 37) (r := 3) (by decide) h886 (fun _ => h885)
  have h888 := split_prime (n := 23284989) (s := 43223136) (p := 35) (r := 3) (by decide) h887 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h889 := split_prime (n := 23284989) (s := 43223136) (p := 33) (r := 3) (by decide) h888 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h890 := split_prime (n := 23284989) (s := 43223136) (p := 31) (r := 3) (by decide) h889 (fun _ => h884)
  have h891 := split_prime (n := 23284989) (s := 43223136) (p := 29) (r := 3) (by decide) h890 (fun _ => h872)
  have h892 := split_prime (n := 23284989) (s := 43223136) (p := 27) (r := 3) (by decide) h891 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h893 := split_prime (n := 23284989) (s := 43223136) (p := 25) (r := 3) (by decide) h892 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h894 := split_prime (n := 23284989) (s := 43223136) (p := 23) (r := 3) (by decide) h893 (fun _ => h858)
  have h895 := split_prime (n := 23284989) (s := 43223136) (p := 21) (r := 3) (by decide) h894 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h896 := split_prime (n := 23284989) (s := 43223136) (p := 19) (r := 3) (by decide) h895 (fun _ => h840)
  have h897 := split_prime (n := 23284989) (s := 43223136) (p := 17) (r := 3) (by decide) h896 (fun _ => h796)
  have h898 := split_prime (n := 23284989) (s := 43223136) (p := 15) (r := 3) (by decide) h897 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h899 := power 302704857 562136960 17 1 3 (by decide +kernel)
  have h900 := power 302704857 562136960 19 1 3 (by decide +kernel)
  have h901 := power 302704857 562136960 23 1 3 (by decide +kernel)
  have h902 := power 302704857 562136960 29 1 3 (by decide +kernel)
  have h903 := power 302704857 562136960 31 1 3 (by decide +kernel)
  have h904 := scan 302704857 562136960 33 4 (by decide +kernel)
  have h905 := split_prime (n := 302704857) (s := 562136960) (p := 31) (r := 3) (by decide) h904 (fun _ => h903)
  have h906 := split_prime (n := 302704857) (s := 562136960) (p := 29) (r := 3) (by decide) h905 (fun _ => h902)
  have h907 := split_prime (n := 302704857) (s := 562136960) (p := 27) (r := 3) (by decide) h906 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h908 := split_prime (n := 302704857) (s := 562136960) (p := 25) (r := 3) (by decide) h907 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h909 := split_prime (n := 302704857) (s := 562136960) (p := 23) (r := 3) (by decide) h908 (fun _ => h901)
  have h910 := split_prime (n := 302704857) (s := 562136960) (p := 21) (r := 3) (by decide) h909 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h911 := split_prime (n := 302704857) (s := 562136960) (p := 19) (r := 3) (by decide) h910 (fun _ => h900)
  have h912 := split_prime (n := 302704857) (s := 562136960) (p := 17) (r := 3) (by decide) h911 (fun _ => h899)
  have h913 := split_prime (n := 302704857) (s := 562136960) (p := 15) (r := 3) (by decide) h912 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h914 := power 137781 236192 13 4 4 (by decide +kernel)
  have h915 := split_power (n := 137781) (s := 236192) (p := 13) (e := 3) (r := 4) h913 h914
  have h916 := split_power (n := 137781) (s := 236192) (p := 13) (e := 2) (r := 4) h898 h915
  have h917 := split_power (n := 137781) (s := 236192) (p := 13) (e := 1) (r := 4) h738 h916
  have h918 := power 1023575049 2040698880 317 1 1 (by decide +kernel)
  have h919 := power 1023575049 2040698880 331 1 1 (by decide +kernel)
  have h920 := power 1023575049 2040698880 337 1 1 (by decide +kernel)
  have h921 := power 1023575049 2040698880 347 1 1 (by decide +kernel)
  have h922 := power 1023575049 2040698880 349 1 1 (by decide +kernel)
  have h923 := power 1023575049 2040698880 353 1 1 (by decide +kernel)
  have h924 := power 1023575049 2040698880 359 1 1 (by decide +kernel)
  have h925 := power 1023575049 2040698880 367 1 1 (by decide +kernel)
  have h926 := power 1023575049 2040698880 373 1 1 (by decide +kernel)
  have h927 := power 1023575049 2040698880 379 1 1 (by decide +kernel)
  have h928 := power 1023575049 2040698880 383 1 1 (by decide +kernel)
  have h929 := power 1023575049 2040698880 389 1 1 (by decide +kernel)
  have h930 := power 1023575049 2040698880 397 1 1 (by decide +kernel)
  have h931 := power 1023575049 2040698880 401 1 1 (by decide +kernel)
  have h932 := power 1023575049 2040698880 409 1 1 (by decide +kernel)
  have h933 := power 1023575049 2040698880 419 1 1 (by decide +kernel)
  have h934 := power 1023575049 2040698880 421 1 1 (by decide +kernel)
  have h935 := power 1023575049 2040698880 431 1 1 (by decide +kernel)
  have h936 := power 1023575049 2040698880 433 1 1 (by decide +kernel)
  have h937 := power 1023575049 2040698880 439 1 1 (by decide +kernel)
  have h938 := power 1023575049 2040698880 443 1 1 (by decide +kernel)
  have h939 := power 1023575049 2040698880 449 1 1 (by decide +kernel)
  have h940 := power 1023575049 2040698880 457 1 1 (by decide +kernel)
  have h941 := power 1023575049 2040698880 461 1 1 (by decide +kernel)
  have h942 := power 1023575049 2040698880 463 1 1 (by decide +kernel)
  have h943 := power 1023575049 2040698880 467 1 1 (by decide +kernel)
  have h944 := power 1023575049 2040698880 479 1 1 (by decide +kernel)
  have h945 := power 1023575049 2040698880 487 1 1 (by decide +kernel)
  have h946 := power 1023575049 2040698880 491 1 1 (by decide +kernel)
  have h947 := power 1023575049 2040698880 499 1 1 (by decide +kernel)
  have h948 := power 1023575049 2040698880 503 1 1 (by decide +kernel)
  have h949 := power 1023575049 2040698880 509 1 1 (by decide +kernel)
  have h950 := power 1023575049 2040698880 521 1 1 (by decide +kernel)
  have h951 := power 1023575049 2040698880 523 1 1 (by decide +kernel)
  have h952 := power 1023575049 2040698880 541 1 1 (by decide +kernel)
  have h953 := power 1023575049 2040698880 547 1 1 (by decide +kernel)
  have h954 := power 1023575049 2040698880 557 1 1 (by decide +kernel)
  have h955 := power 1023575049 2040698880 563 1 1 (by decide +kernel)
  have h956 := power 1023575049 2040698880 569 1 1 (by decide +kernel)
  have h957 := power 1023575049 2040698880 571 1 1 (by decide +kernel)
  have h958 := power 1023575049 2040698880 577 1 1 (by decide +kernel)
  have h959 := power 1023575049 2040698880 587 1 1 (by decide +kernel)
  have h960 := power 1023575049 2040698880 593 1 1 (by decide +kernel)
  have h961 := power 1023575049 2040698880 599 1 1 (by decide +kernel)
  have h962 := power 1023575049 2040698880 601 1 1 (by decide +kernel)
  have h963 := power 1023575049 2040698880 607 1 1 (by decide +kernel)
  have h964 := power 1023575049 2040698880 613 1 1 (by decide +kernel)
  have h965 := power 1023575049 2040698880 617 1 1 (by decide +kernel)
  have h966 := scan 1023575049 2040698880 619 2 (by decide +kernel)
  have h967 := split_prime (n := 1023575049) (s := 2040698880) (p := 617) (r := 1) (by decide) h966 (fun _ => h965)
  have h968 := split_prime (n := 1023575049) (s := 2040698880) (p := 615) (r := 1) (by decide) h967 (fun hp => False.elim ((by decide : ¬ Nat.Prime 615) hp))
  have h969 := split_prime (n := 1023575049) (s := 2040698880) (p := 613) (r := 1) (by decide) h968 (fun _ => h964)
  have h970 := split_prime (n := 1023575049) (s := 2040698880) (p := 611) (r := 1) (by decide) h969 (fun hp => False.elim ((by decide : ¬ Nat.Prime 611) hp))
  have h971 := split_prime (n := 1023575049) (s := 2040698880) (p := 609) (r := 1) (by decide) h970 (fun hp => False.elim ((by decide : ¬ Nat.Prime 609) hp))
  have h972 := split_prime (n := 1023575049) (s := 2040698880) (p := 607) (r := 1) (by decide) h971 (fun _ => h963)
  have h973 := split_prime (n := 1023575049) (s := 2040698880) (p := 605) (r := 1) (by decide) h972 (fun hp => False.elim ((by decide : ¬ Nat.Prime 605) hp))
  have h974 := split_prime (n := 1023575049) (s := 2040698880) (p := 603) (r := 1) (by decide) h973 (fun hp => False.elim ((by decide : ¬ Nat.Prime 603) hp))
  have h975 := split_prime (n := 1023575049) (s := 2040698880) (p := 601) (r := 1) (by decide) h974 (fun _ => h962)
  have h976 := split_prime (n := 1023575049) (s := 2040698880) (p := 599) (r := 1) (by decide) h975 (fun _ => h961)
  have h977 := split_prime (n := 1023575049) (s := 2040698880) (p := 597) (r := 1) (by decide) h976 (fun hp => False.elim ((by decide : ¬ Nat.Prime 597) hp))
  have h978 := split_prime (n := 1023575049) (s := 2040698880) (p := 595) (r := 1) (by decide) h977 (fun hp => False.elim ((by decide : ¬ Nat.Prime 595) hp))
  have h979 := split_prime (n := 1023575049) (s := 2040698880) (p := 593) (r := 1) (by decide) h978 (fun _ => h960)
  have h980 := split_prime (n := 1023575049) (s := 2040698880) (p := 591) (r := 1) (by decide) h979 (fun hp => False.elim ((by decide : ¬ Nat.Prime 591) hp))
  have h981 := split_prime (n := 1023575049) (s := 2040698880) (p := 589) (r := 1) (by decide) h980 (fun hp => False.elim ((by decide : ¬ Nat.Prime 589) hp))
  have h982 := split_prime (n := 1023575049) (s := 2040698880) (p := 587) (r := 1) (by decide) h981 (fun _ => h959)
  have h983 := split_prime (n := 1023575049) (s := 2040698880) (p := 585) (r := 1) (by decide) h982 (fun hp => False.elim ((by decide : ¬ Nat.Prime 585) hp))
  have h984 := split_prime (n := 1023575049) (s := 2040698880) (p := 583) (r := 1) (by decide) h983 (fun hp => False.elim ((by decide : ¬ Nat.Prime 583) hp))
  have h985 := split_prime (n := 1023575049) (s := 2040698880) (p := 581) (r := 1) (by decide) h984 (fun hp => False.elim ((by decide : ¬ Nat.Prime 581) hp))
  have h986 := split_prime (n := 1023575049) (s := 2040698880) (p := 579) (r := 1) (by decide) h985 (fun hp => False.elim ((by decide : ¬ Nat.Prime 579) hp))
  have h987 := split_prime (n := 1023575049) (s := 2040698880) (p := 577) (r := 1) (by decide) h986 (fun _ => h958)
  have h988 := split_prime (n := 1023575049) (s := 2040698880) (p := 575) (r := 1) (by decide) h987 (fun hp => False.elim ((by decide : ¬ Nat.Prime 575) hp))
  have h989 := split_prime (n := 1023575049) (s := 2040698880) (p := 573) (r := 1) (by decide) h988 (fun hp => False.elim ((by decide : ¬ Nat.Prime 573) hp))
  have h990 := split_prime (n := 1023575049) (s := 2040698880) (p := 571) (r := 1) (by decide) h989 (fun _ => h957)
  have h991 := split_prime (n := 1023575049) (s := 2040698880) (p := 569) (r := 1) (by decide) h990 (fun _ => h956)
  have h992 := split_prime (n := 1023575049) (s := 2040698880) (p := 567) (r := 1) (by decide) h991 (fun hp => False.elim ((by decide : ¬ Nat.Prime 567) hp))
  have h993 := split_prime (n := 1023575049) (s := 2040698880) (p := 565) (r := 1) (by decide) h992 (fun hp => False.elim ((by decide : ¬ Nat.Prime 565) hp))
  have h994 := split_prime (n := 1023575049) (s := 2040698880) (p := 563) (r := 1) (by decide) h993 (fun _ => h955)
  have h995 := split_prime (n := 1023575049) (s := 2040698880) (p := 561) (r := 1) (by decide) h994 (fun hp => False.elim ((by decide : ¬ Nat.Prime 561) hp))
  have h996 := split_prime (n := 1023575049) (s := 2040698880) (p := 559) (r := 1) (by decide) h995 (fun hp => False.elim ((by decide : ¬ Nat.Prime 559) hp))
  have h997 := split_prime (n := 1023575049) (s := 2040698880) (p := 557) (r := 1) (by decide) h996 (fun _ => h954)
  have h998 := split_prime (n := 1023575049) (s := 2040698880) (p := 555) (r := 1) (by decide) h997 (fun hp => False.elim ((by decide : ¬ Nat.Prime 555) hp))
  have h999 := split_prime (n := 1023575049) (s := 2040698880) (p := 553) (r := 1) (by decide) h998 (fun hp => False.elim ((by decide : ¬ Nat.Prime 553) hp))
  have h1000 := split_prime (n := 1023575049) (s := 2040698880) (p := 551) (r := 1) (by decide) h999 (fun hp => False.elim ((by decide : ¬ Nat.Prime 551) hp))
  have h1001 := split_prime (n := 1023575049) (s := 2040698880) (p := 549) (r := 1) (by decide) h1000 (fun hp => False.elim ((by decide : ¬ Nat.Prime 549) hp))
  have h1002 := split_prime (n := 1023575049) (s := 2040698880) (p := 547) (r := 1) (by decide) h1001 (fun _ => h953)
  have h1003 := split_prime (n := 1023575049) (s := 2040698880) (p := 545) (r := 1) (by decide) h1002 (fun hp => False.elim ((by decide : ¬ Nat.Prime 545) hp))
  have h1004 := split_prime (n := 1023575049) (s := 2040698880) (p := 543) (r := 1) (by decide) h1003 (fun hp => False.elim ((by decide : ¬ Nat.Prime 543) hp))
  have h1005 := split_prime (n := 1023575049) (s := 2040698880) (p := 541) (r := 1) (by decide) h1004 (fun _ => h952)
  have h1006 := split_prime (n := 1023575049) (s := 2040698880) (p := 539) (r := 1) (by decide) h1005 (fun hp => False.elim ((by decide : ¬ Nat.Prime 539) hp))
  have h1007 := split_prime (n := 1023575049) (s := 2040698880) (p := 537) (r := 1) (by decide) h1006 (fun hp => False.elim ((by decide : ¬ Nat.Prime 537) hp))
  have h1008 := split_prime (n := 1023575049) (s := 2040698880) (p := 535) (r := 1) (by decide) h1007 (fun hp => False.elim ((by decide : ¬ Nat.Prime 535) hp))
  have h1009 := split_prime (n := 1023575049) (s := 2040698880) (p := 533) (r := 1) (by decide) h1008 (fun hp => False.elim ((by decide : ¬ Nat.Prime 533) hp))
  have h1010 := split_prime (n := 1023575049) (s := 2040698880) (p := 531) (r := 1) (by decide) h1009 (fun hp => False.elim ((by decide : ¬ Nat.Prime 531) hp))
  have h1011 := split_prime (n := 1023575049) (s := 2040698880) (p := 529) (r := 1) (by decide) h1010 (fun hp => False.elim ((by decide : ¬ Nat.Prime 529) hp))
  have h1012 := split_prime (n := 1023575049) (s := 2040698880) (p := 527) (r := 1) (by decide) h1011 (fun hp => False.elim ((by decide : ¬ Nat.Prime 527) hp))
  have h1013 := split_prime (n := 1023575049) (s := 2040698880) (p := 525) (r := 1) (by decide) h1012 (fun hp => False.elim ((by decide : ¬ Nat.Prime 525) hp))
  have h1014 := split_prime (n := 1023575049) (s := 2040698880) (p := 523) (r := 1) (by decide) h1013 (fun _ => h951)
  have h1015 := split_prime (n := 1023575049) (s := 2040698880) (p := 521) (r := 1) (by decide) h1014 (fun _ => h950)
  have h1016 := split_prime (n := 1023575049) (s := 2040698880) (p := 519) (r := 1) (by decide) h1015 (fun hp => False.elim ((by decide : ¬ Nat.Prime 519) hp))
  have h1017 := split_prime (n := 1023575049) (s := 2040698880) (p := 517) (r := 1) (by decide) h1016 (fun hp => False.elim ((by decide : ¬ Nat.Prime 517) hp))
  have h1018 := split_prime (n := 1023575049) (s := 2040698880) (p := 515) (r := 1) (by decide) h1017 (fun hp => False.elim ((by decide : ¬ Nat.Prime 515) hp))
  have h1019 := split_prime (n := 1023575049) (s := 2040698880) (p := 513) (r := 1) (by decide) h1018 (fun hp => False.elim ((by decide : ¬ Nat.Prime 513) hp))
  have h1020 := split_prime (n := 1023575049) (s := 2040698880) (p := 511) (r := 1) (by decide) h1019 (fun hp => False.elim ((by decide : ¬ Nat.Prime 511) hp))
  have h1021 := split_prime (n := 1023575049) (s := 2040698880) (p := 509) (r := 1) (by decide) h1020 (fun _ => h949)
  have h1022 := split_prime (n := 1023575049) (s := 2040698880) (p := 507) (r := 1) (by decide) h1021 (fun hp => False.elim ((by decide : ¬ Nat.Prime 507) hp))
  have h1023 := split_prime (n := 1023575049) (s := 2040698880) (p := 505) (r := 1) (by decide) h1022 (fun hp => False.elim ((by decide : ¬ Nat.Prime 505) hp))
  have h1024 := split_prime (n := 1023575049) (s := 2040698880) (p := 503) (r := 1) (by decide) h1023 (fun _ => h948)
  have h1025 := split_prime (n := 1023575049) (s := 2040698880) (p := 501) (r := 1) (by decide) h1024 (fun hp => False.elim ((by decide : ¬ Nat.Prime 501) hp))
  have h1026 := split_prime (n := 1023575049) (s := 2040698880) (p := 499) (r := 1) (by decide) h1025 (fun _ => h947)
  have h1027 := split_prime (n := 1023575049) (s := 2040698880) (p := 497) (r := 1) (by decide) h1026 (fun hp => False.elim ((by decide : ¬ Nat.Prime 497) hp))
  have h1028 := split_prime (n := 1023575049) (s := 2040698880) (p := 495) (r := 1) (by decide) h1027 (fun hp => False.elim ((by decide : ¬ Nat.Prime 495) hp))
  have h1029 := split_prime (n := 1023575049) (s := 2040698880) (p := 493) (r := 1) (by decide) h1028 (fun hp => False.elim ((by decide : ¬ Nat.Prime 493) hp))
  have h1030 := split_prime (n := 1023575049) (s := 2040698880) (p := 491) (r := 1) (by decide) h1029 (fun _ => h946)
  have h1031 := split_prime (n := 1023575049) (s := 2040698880) (p := 489) (r := 1) (by decide) h1030 (fun hp => False.elim ((by decide : ¬ Nat.Prime 489) hp))
  have h1032 := split_prime (n := 1023575049) (s := 2040698880) (p := 487) (r := 1) (by decide) h1031 (fun _ => h945)
  have h1033 := split_prime (n := 1023575049) (s := 2040698880) (p := 485) (r := 1) (by decide) h1032 (fun hp => False.elim ((by decide : ¬ Nat.Prime 485) hp))
  have h1034 := split_prime (n := 1023575049) (s := 2040698880) (p := 483) (r := 1) (by decide) h1033 (fun hp => False.elim ((by decide : ¬ Nat.Prime 483) hp))
  have h1035 := split_prime (n := 1023575049) (s := 2040698880) (p := 481) (r := 1) (by decide) h1034 (fun hp => False.elim ((by decide : ¬ Nat.Prime 481) hp))
  have h1036 := split_prime (n := 1023575049) (s := 2040698880) (p := 479) (r := 1) (by decide) h1035 (fun _ => h944)
  have h1037 := split_prime (n := 1023575049) (s := 2040698880) (p := 477) (r := 1) (by decide) h1036 (fun hp => False.elim ((by decide : ¬ Nat.Prime 477) hp))
  have h1038 := split_prime (n := 1023575049) (s := 2040698880) (p := 475) (r := 1) (by decide) h1037 (fun hp => False.elim ((by decide : ¬ Nat.Prime 475) hp))
  have h1039 := split_prime (n := 1023575049) (s := 2040698880) (p := 473) (r := 1) (by decide) h1038 (fun hp => False.elim ((by decide : ¬ Nat.Prime 473) hp))
  have h1040 := split_prime (n := 1023575049) (s := 2040698880) (p := 471) (r := 1) (by decide) h1039 (fun hp => False.elim ((by decide : ¬ Nat.Prime 471) hp))
  have h1041 := split_prime (n := 1023575049) (s := 2040698880) (p := 469) (r := 1) (by decide) h1040 (fun hp => False.elim ((by decide : ¬ Nat.Prime 469) hp))
  have h1042 := split_prime (n := 1023575049) (s := 2040698880) (p := 467) (r := 1) (by decide) h1041 (fun _ => h943)
  have h1043 := split_prime (n := 1023575049) (s := 2040698880) (p := 465) (r := 1) (by decide) h1042 (fun hp => False.elim ((by decide : ¬ Nat.Prime 465) hp))
  have h1044 := split_prime (n := 1023575049) (s := 2040698880) (p := 463) (r := 1) (by decide) h1043 (fun _ => h942)
  have h1045 := split_prime (n := 1023575049) (s := 2040698880) (p := 461) (r := 1) (by decide) h1044 (fun _ => h941)
  have h1046 := split_prime (n := 1023575049) (s := 2040698880) (p := 459) (r := 1) (by decide) h1045 (fun hp => False.elim ((by decide : ¬ Nat.Prime 459) hp))
  have h1047 := split_prime (n := 1023575049) (s := 2040698880) (p := 457) (r := 1) (by decide) h1046 (fun _ => h940)
  have h1048 := split_prime (n := 1023575049) (s := 2040698880) (p := 455) (r := 1) (by decide) h1047 (fun hp => False.elim ((by decide : ¬ Nat.Prime 455) hp))
  have h1049 := split_prime (n := 1023575049) (s := 2040698880) (p := 453) (r := 1) (by decide) h1048 (fun hp => False.elim ((by decide : ¬ Nat.Prime 453) hp))
  have h1050 := split_prime (n := 1023575049) (s := 2040698880) (p := 451) (r := 1) (by decide) h1049 (fun hp => False.elim ((by decide : ¬ Nat.Prime 451) hp))
  have h1051 := split_prime (n := 1023575049) (s := 2040698880) (p := 449) (r := 1) (by decide) h1050 (fun _ => h939)
  have h1052 := split_prime (n := 1023575049) (s := 2040698880) (p := 447) (r := 1) (by decide) h1051 (fun hp => False.elim ((by decide : ¬ Nat.Prime 447) hp))
  have h1053 := split_prime (n := 1023575049) (s := 2040698880) (p := 445) (r := 1) (by decide) h1052 (fun hp => False.elim ((by decide : ¬ Nat.Prime 445) hp))
  have h1054 := split_prime (n := 1023575049) (s := 2040698880) (p := 443) (r := 1) (by decide) h1053 (fun _ => h938)
  have h1055 := split_prime (n := 1023575049) (s := 2040698880) (p := 441) (r := 1) (by decide) h1054 (fun hp => False.elim ((by decide : ¬ Nat.Prime 441) hp))
  have h1056 := split_prime (n := 1023575049) (s := 2040698880) (p := 439) (r := 1) (by decide) h1055 (fun _ => h937)
  have h1057 := split_prime (n := 1023575049) (s := 2040698880) (p := 437) (r := 1) (by decide) h1056 (fun hp => False.elim ((by decide : ¬ Nat.Prime 437) hp))
  have h1058 := split_prime (n := 1023575049) (s := 2040698880) (p := 435) (r := 1) (by decide) h1057 (fun hp => False.elim ((by decide : ¬ Nat.Prime 435) hp))
  have h1059 := split_prime (n := 1023575049) (s := 2040698880) (p := 433) (r := 1) (by decide) h1058 (fun _ => h936)
  have h1060 := split_prime (n := 1023575049) (s := 2040698880) (p := 431) (r := 1) (by decide) h1059 (fun _ => h935)
  have h1061 := split_prime (n := 1023575049) (s := 2040698880) (p := 429) (r := 1) (by decide) h1060 (fun hp => False.elim ((by decide : ¬ Nat.Prime 429) hp))
  have h1062 := split_prime (n := 1023575049) (s := 2040698880) (p := 427) (r := 1) (by decide) h1061 (fun hp => False.elim ((by decide : ¬ Nat.Prime 427) hp))
  have h1063 := split_prime (n := 1023575049) (s := 2040698880) (p := 425) (r := 1) (by decide) h1062 (fun hp => False.elim ((by decide : ¬ Nat.Prime 425) hp))
  have h1064 := split_prime (n := 1023575049) (s := 2040698880) (p := 423) (r := 1) (by decide) h1063 (fun hp => False.elim ((by decide : ¬ Nat.Prime 423) hp))
  have h1065 := split_prime (n := 1023575049) (s := 2040698880) (p := 421) (r := 1) (by decide) h1064 (fun _ => h934)
  have h1066 := split_prime (n := 1023575049) (s := 2040698880) (p := 419) (r := 1) (by decide) h1065 (fun _ => h933)
  have h1067 := split_prime (n := 1023575049) (s := 2040698880) (p := 417) (r := 1) (by decide) h1066 (fun hp => False.elim ((by decide : ¬ Nat.Prime 417) hp))
  have h1068 := split_prime (n := 1023575049) (s := 2040698880) (p := 415) (r := 1) (by decide) h1067 (fun hp => False.elim ((by decide : ¬ Nat.Prime 415) hp))
  have h1069 := split_prime (n := 1023575049) (s := 2040698880) (p := 413) (r := 1) (by decide) h1068 (fun hp => False.elim ((by decide : ¬ Nat.Prime 413) hp))
  have h1070 := split_prime (n := 1023575049) (s := 2040698880) (p := 411) (r := 1) (by decide) h1069 (fun hp => False.elim ((by decide : ¬ Nat.Prime 411) hp))
  have h1071 := split_prime (n := 1023575049) (s := 2040698880) (p := 409) (r := 1) (by decide) h1070 (fun _ => h932)
  have h1072 := split_prime (n := 1023575049) (s := 2040698880) (p := 407) (r := 1) (by decide) h1071 (fun hp => False.elim ((by decide : ¬ Nat.Prime 407) hp))
  have h1073 := split_prime (n := 1023575049) (s := 2040698880) (p := 405) (r := 1) (by decide) h1072 (fun hp => False.elim ((by decide : ¬ Nat.Prime 405) hp))
  have h1074 := split_prime (n := 1023575049) (s := 2040698880) (p := 403) (r := 1) (by decide) h1073 (fun hp => False.elim ((by decide : ¬ Nat.Prime 403) hp))
  have h1075 := split_prime (n := 1023575049) (s := 2040698880) (p := 401) (r := 1) (by decide) h1074 (fun _ => h931)
  have h1076 := split_prime (n := 1023575049) (s := 2040698880) (p := 399) (r := 1) (by decide) h1075 (fun hp => False.elim ((by decide : ¬ Nat.Prime 399) hp))
  have h1077 := split_prime (n := 1023575049) (s := 2040698880) (p := 397) (r := 1) (by decide) h1076 (fun _ => h930)
  have h1078 := split_prime (n := 1023575049) (s := 2040698880) (p := 395) (r := 1) (by decide) h1077 (fun hp => False.elim ((by decide : ¬ Nat.Prime 395) hp))
  have h1079 := split_prime (n := 1023575049) (s := 2040698880) (p := 393) (r := 1) (by decide) h1078 (fun hp => False.elim ((by decide : ¬ Nat.Prime 393) hp))
  have h1080 := split_prime (n := 1023575049) (s := 2040698880) (p := 391) (r := 1) (by decide) h1079 (fun hp => False.elim ((by decide : ¬ Nat.Prime 391) hp))
  have h1081 := split_prime (n := 1023575049) (s := 2040698880) (p := 389) (r := 1) (by decide) h1080 (fun _ => h929)
  have h1082 := split_prime (n := 1023575049) (s := 2040698880) (p := 387) (r := 1) (by decide) h1081 (fun hp => False.elim ((by decide : ¬ Nat.Prime 387) hp))
  have h1083 := split_prime (n := 1023575049) (s := 2040698880) (p := 385) (r := 1) (by decide) h1082 (fun hp => False.elim ((by decide : ¬ Nat.Prime 385) hp))
  have h1084 := split_prime (n := 1023575049) (s := 2040698880) (p := 383) (r := 1) (by decide) h1083 (fun _ => h928)
  have h1085 := split_prime (n := 1023575049) (s := 2040698880) (p := 381) (r := 1) (by decide) h1084 (fun hp => False.elim ((by decide : ¬ Nat.Prime 381) hp))
  have h1086 := split_prime (n := 1023575049) (s := 2040698880) (p := 379) (r := 1) (by decide) h1085 (fun _ => h927)
  have h1087 := split_prime (n := 1023575049) (s := 2040698880) (p := 377) (r := 1) (by decide) h1086 (fun hp => False.elim ((by decide : ¬ Nat.Prime 377) hp))
  have h1088 := split_prime (n := 1023575049) (s := 2040698880) (p := 375) (r := 1) (by decide) h1087 (fun hp => False.elim ((by decide : ¬ Nat.Prime 375) hp))
  have h1089 := split_prime (n := 1023575049) (s := 2040698880) (p := 373) (r := 1) (by decide) h1088 (fun _ => h926)
  have h1090 := split_prime (n := 1023575049) (s := 2040698880) (p := 371) (r := 1) (by decide) h1089 (fun hp => False.elim ((by decide : ¬ Nat.Prime 371) hp))
  have h1091 := split_prime (n := 1023575049) (s := 2040698880) (p := 369) (r := 1) (by decide) h1090 (fun hp => False.elim ((by decide : ¬ Nat.Prime 369) hp))
  have h1092 := split_prime (n := 1023575049) (s := 2040698880) (p := 367) (r := 1) (by decide) h1091 (fun _ => h925)
  have h1093 := split_prime (n := 1023575049) (s := 2040698880) (p := 365) (r := 1) (by decide) h1092 (fun hp => False.elim ((by decide : ¬ Nat.Prime 365) hp))
  have h1094 := split_prime (n := 1023575049) (s := 2040698880) (p := 363) (r := 1) (by decide) h1093 (fun hp => False.elim ((by decide : ¬ Nat.Prime 363) hp))
  have h1095 := split_prime (n := 1023575049) (s := 2040698880) (p := 361) (r := 1) (by decide) h1094 (fun hp => False.elim ((by decide : ¬ Nat.Prime 361) hp))
  have h1096 := split_prime (n := 1023575049) (s := 2040698880) (p := 359) (r := 1) (by decide) h1095 (fun _ => h924)
  have h1097 := split_prime (n := 1023575049) (s := 2040698880) (p := 357) (r := 1) (by decide) h1096 (fun hp => False.elim ((by decide : ¬ Nat.Prime 357) hp))
  have h1098 := split_prime (n := 1023575049) (s := 2040698880) (p := 355) (r := 1) (by decide) h1097 (fun hp => False.elim ((by decide : ¬ Nat.Prime 355) hp))
  have h1099 := split_prime (n := 1023575049) (s := 2040698880) (p := 353) (r := 1) (by decide) h1098 (fun _ => h923)
  have h1100 := split_prime (n := 1023575049) (s := 2040698880) (p := 351) (r := 1) (by decide) h1099 (fun hp => False.elim ((by decide : ¬ Nat.Prime 351) hp))
  have h1101 := split_prime (n := 1023575049) (s := 2040698880) (p := 349) (r := 1) (by decide) h1100 (fun _ => h922)
  have h1102 := split_prime (n := 1023575049) (s := 2040698880) (p := 347) (r := 1) (by decide) h1101 (fun _ => h921)
  have h1103 := split_prime (n := 1023575049) (s := 2040698880) (p := 345) (r := 1) (by decide) h1102 (fun hp => False.elim ((by decide : ¬ Nat.Prime 345) hp))
  have h1104 := split_prime (n := 1023575049) (s := 2040698880) (p := 343) (r := 1) (by decide) h1103 (fun hp => False.elim ((by decide : ¬ Nat.Prime 343) hp))
  have h1105 := split_prime (n := 1023575049) (s := 2040698880) (p := 341) (r := 1) (by decide) h1104 (fun hp => False.elim ((by decide : ¬ Nat.Prime 341) hp))
  have h1106 := split_prime (n := 1023575049) (s := 2040698880) (p := 339) (r := 1) (by decide) h1105 (fun hp => False.elim ((by decide : ¬ Nat.Prime 339) hp))
  have h1107 := split_prime (n := 1023575049) (s := 2040698880) (p := 337) (r := 1) (by decide) h1106 (fun _ => h920)
  have h1108 := split_prime (n := 1023575049) (s := 2040698880) (p := 335) (r := 1) (by decide) h1107 (fun hp => False.elim ((by decide : ¬ Nat.Prime 335) hp))
  have h1109 := split_prime (n := 1023575049) (s := 2040698880) (p := 333) (r := 1) (by decide) h1108 (fun hp => False.elim ((by decide : ¬ Nat.Prime 333) hp))
  have h1110 := split_prime (n := 1023575049) (s := 2040698880) (p := 331) (r := 1) (by decide) h1109 (fun _ => h919)
  have h1111 := split_prime (n := 1023575049) (s := 2040698880) (p := 329) (r := 1) (by decide) h1110 (fun hp => False.elim ((by decide : ¬ Nat.Prime 329) hp))
  have h1112 := split_prime (n := 1023575049) (s := 2040698880) (p := 327) (r := 1) (by decide) h1111 (fun hp => False.elim ((by decide : ¬ Nat.Prime 327) hp))
  have h1113 := split_prime (n := 1023575049) (s := 2040698880) (p := 325) (r := 1) (by decide) h1112 (fun hp => False.elim ((by decide : ¬ Nat.Prime 325) hp))
  have h1114 := split_prime (n := 1023575049) (s := 2040698880) (p := 323) (r := 1) (by decide) h1113 (fun hp => False.elim ((by decide : ¬ Nat.Prime 323) hp))
  have h1115 := split_prime (n := 1023575049) (s := 2040698880) (p := 321) (r := 1) (by decide) h1114 (fun hp => False.elim ((by decide : ¬ Nat.Prime 321) hp))
  have h1116 := split_prime (n := 1023575049) (s := 2040698880) (p := 319) (r := 1) (by decide) h1115 (fun hp => False.elim ((by decide : ¬ Nat.Prime 319) hp))
  have h1117 := split_prime (n := 1023575049) (s := 2040698880) (p := 317) (r := 1) (by decide) h1116 (fun _ => h918)
  have h1118 := split_jump (n := 1023575049) (s := 2040698880) (p := 25) (B := 315) (r := 1) (by decide) (by decide) h1117
  have h1119 := power 44503263 85029120 23 2 2 (by decide +kernel)
  have h1120 := split_power (n := 44503263) (s := 85029120) (p := 23) (e := 1) (r := 2) h1118 h1119
  have h1121 := power 44503263 85029120 29 1 2 (by decide +kernel)
  have h1122 := power 44503263 85029120 31 1 2 (by decide +kernel)
  have h1123 := scan 44503263 85029120 33 3 (by decide +kernel)
  have h1124 := split_prime (n := 44503263) (s := 85029120) (p := 31) (r := 2) (by decide) h1123 (fun _ => h1122)
  have h1125 := split_prime (n := 44503263) (s := 85029120) (p := 29) (r := 2) (by decide) h1124 (fun _ => h1121)
  have h1126 := split_prime (n := 44503263) (s := 85029120) (p := 27) (r := 2) (by decide) h1125 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1127 := split_prime (n := 44503263) (s := 85029120) (p := 25) (r := 2) (by decide) h1126 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1128 := split_prime (n := 44503263) (s := 85029120) (p := 23) (r := 2) (by decide) h1127 (fun _ => h1120)
  have h1129 := split_jump (n := 44503263) (s := 85029120) (p := 21) (B := 21) (r := 2) (by decide) (by decide) h1128
  have h1130 := scan 845561997 1619804736 21 3 (by decide +kernel)
  have h1131 := power 2342277 4251456 19 3 3 (by decide +kernel)
  have h1132 := split_power (n := 2342277) (s := 4251456) (p := 19) (e := 2) (r := 3) h1130 h1131
  have h1133 := split_power (n := 2342277) (s := 4251456) (p := 19) (e := 1) (r := 3) h1129 h1132
  have h1134 := power 53872371 102034944 29 1 2 (by decide +kernel)
  have h1135 := scan 53872371 102034944 31 3 (by decide +kernel)
  have h1136 := split_prime (n := 53872371) (s := 102034944) (p := 29) (r := 2) (by decide) h1135 (fun _ => h1134)
  have h1137 := split_prime (n := 53872371) (s := 102034944) (p := 27) (r := 2) (by decide) h1136 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1138 := split_prime (n := 53872371) (s := 102034944) (p := 25) (r := 2) (by decide) h1137 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1139 := power 2342277 4251456 23 2 3 (by decide +kernel)
  have h1140 := split_power (n := 2342277) (s := 4251456) (p := 23) (e := 1) (r := 3) h1138 h1139
  have h1141 := power 2342277 4251456 29 1 3 (by decide +kernel)
  have h1142 := scan 2342277 4251456 31 4 (by decide +kernel)
  have h1143 := split_prime (n := 2342277) (s := 4251456) (p := 29) (r := 3) (by decide) h1142 (fun _ => h1141)
  have h1144 := split_prime (n := 2342277) (s := 4251456) (p := 27) (r := 3) (by decide) h1143 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1145 := split_prime (n := 2342277) (s := 4251456) (p := 25) (r := 3) (by decide) h1144 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1146 := split_prime (n := 2342277) (s := 4251456) (p := 23) (r := 3) (by decide) h1145 (fun _ => h1140)
  have h1147 := split_prime (n := 2342277) (s := 4251456) (p := 21) (r := 3) (by decide) h1146 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1148 := split_prime (n := 2342277) (s := 4251456) (p := 19) (r := 3) (by decide) h1147 (fun _ => h1133)
  have h1149 := power 756555471 1450218880 29 1 2 (by decide +kernel)
  have h1150 := power 756555471 1450218880 31 1 2 (by decide +kernel)
  have h1151 := power 756555471 1450218880 37 1 2 (by decide +kernel)
  have h1152 := power 756555471 1450218880 41 1 2 (by decide +kernel)
  have h1153 := power 756555471 1450218880 43 1 2 (by decide +kernel)
  have h1154 := scan 756555471 1450218880 45 3 (by decide +kernel)
  have h1155 := split_prime (n := 756555471) (s := 1450218880) (p := 43) (r := 2) (by decide) h1154 (fun _ => h1153)
  have h1156 := split_prime (n := 756555471) (s := 1450218880) (p := 41) (r := 2) (by decide) h1155 (fun _ => h1152)
  have h1157 := split_prime (n := 756555471) (s := 1450218880) (p := 39) (r := 2) (by decide) h1156 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1158 := split_prime (n := 756555471) (s := 1450218880) (p := 37) (r := 2) (by decide) h1157 (fun _ => h1151)
  have h1159 := split_prime (n := 756555471) (s := 1450218880) (p := 35) (r := 2) (by decide) h1158 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1160 := split_prime (n := 756555471) (s := 1450218880) (p := 33) (r := 2) (by decide) h1159 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1161 := split_prime (n := 756555471) (s := 1450218880) (p := 31) (r := 2) (by decide) h1160 (fun _ => h1150)
  have h1162 := split_prime (n := 756555471) (s := 1450218880) (p := 29) (r := 2) (by decide) h1161 (fun _ => h1149)
  have h1163 := split_prime (n := 756555471) (s := 1450218880) (p := 27) (r := 2) (by decide) h1162 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1164 := split_prime (n := 756555471) (s := 1450218880) (p := 25) (r := 2) (by decide) h1163 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1165 := split_jump (n := 756555471) (s := 1450218880) (p := 21) (B := 23) (r := 2) (by decide) (by decide) h1164
  have h1166 := power 39818709 72510944 19 2 3 (by decide +kernel)
  have h1167 := split_power (n := 39818709) (s := 72510944) (p := 19) (e := 1) (r := 3) h1165 h1166
  have h1168 := power 915830307 1740262656 29 1 2 (by decide +kernel)
  have h1169 := power 915830307 1740262656 31 1 2 (by decide +kernel)
  have h1170 := scan 915830307 1740262656 33 3 (by decide +kernel)
  have h1171 := split_prime (n := 915830307) (s := 1740262656) (p := 31) (r := 2) (by decide) h1170 (fun _ => h1169)
  have h1172 := split_prime (n := 915830307) (s := 1740262656) (p := 29) (r := 2) (by decide) h1171 (fun _ => h1168)
  have h1173 := split_prime (n := 915830307) (s := 1740262656) (p := 27) (r := 2) (by decide) h1172 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1174 := split_prime (n := 915830307) (s := 1740262656) (p := 25) (r := 2) (by decide) h1173 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1175 := power 39818709 72510944 23 2 3 (by decide +kernel)
  have h1176 := split_power (n := 39818709) (s := 72510944) (p := 23) (e := 1) (r := 3) h1174 h1175
  have h1177 := power 39818709 72510944 29 1 3 (by decide +kernel)
  have h1178 := scan 39818709 72510944 31 4 (by decide +kernel)
  have h1179 := split_prime (n := 39818709) (s := 72510944) (p := 29) (r := 3) (by decide) h1178 (fun _ => h1177)
  have h1180 := split_prime (n := 39818709) (s := 72510944) (p := 27) (r := 3) (by decide) h1179 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1181 := split_prime (n := 39818709) (s := 72510944) (p := 25) (r := 3) (by decide) h1180 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1182 := split_prime (n := 39818709) (s := 72510944) (p := 23) (r := 3) (by decide) h1181 (fun _ => h1176)
  have h1183 := split_prime (n := 39818709) (s := 72510944) (p := 21) (r := 3) (by decide) h1182 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1184 := split_prime (n := 39818709) (s := 72510944) (p := 19) (r := 3) (by decide) h1183 (fun _ => h1167)
  have h1185 := scan 676918053 1232922240 19 4 (by decide +kernel)
  have h1186 := power 137781 236192 17 4 4 (by decide +kernel)
  have h1187 := split_power (n := 137781) (s := 236192) (p := 17) (e := 3) (r := 4) h1185 h1186
  have h1188 := split_power (n := 137781) (s := 236192) (p := 17) (e := 2) (r := 4) h1184 h1187
  have h1189 := split_power (n := 137781) (s := 236192) (p := 17) (e := 1) (r := 4) h1148 h1188
  have h1190 := power 60210297 113372160 29 1 2 (by decide +kernel)
  have h1191 := power 60210297 113372160 31 1 2 (by decide +kernel)
  have h1192 := scan 60210297 113372160 33 3 (by decide +kernel)
  have h1193 := split_prime (n := 60210297) (s := 113372160) (p := 31) (r := 2) (by decide) h1192 (fun _ => h1191)
  have h1194 := split_prime (n := 60210297) (s := 113372160) (p := 29) (r := 2) (by decide) h1193 (fun _ => h1190)
  have h1195 := split_prime (n := 60210297) (s := 113372160) (p := 27) (r := 2) (by decide) h1194 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1196 := split_prime (n := 60210297) (s := 113372160) (p := 25) (r := 2) (by decide) h1195 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1197 := scan 1384836831 2612283520 25 3 (by decide +kernel)
  have h1198 := power 2617839 4723840 23 3 3 (by decide +kernel)
  have h1199 := split_power (n := 2617839) (s := 4723840) (p := 23) (e := 2) (r := 3) h1197 h1198
  have h1200 := split_power (n := 2617839) (s := 4723840) (p := 23) (e := 1) (r := 3) h1196 h1199
  have h1201 := power 2617839 4723840 29 1 3 (by decide +kernel)
  have h1202 := scan 2617839 4723840 31 4 (by decide +kernel)
  have h1203 := split_prime (n := 2617839) (s := 4723840) (p := 29) (r := 3) (by decide) h1202 (fun _ => h1201)
  have h1204 := split_prime (n := 2617839) (s := 4723840) (p := 27) (r := 3) (by decide) h1203 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1205 := split_prime (n := 2617839) (s := 4723840) (p := 25) (r := 3) (by decide) h1204 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1206 := split_prime (n := 2617839) (s := 4723840) (p := 23) (r := 3) (by decide) h1205 (fun _ => h1200)
  have h1207 := split_prime (n := 2617839) (s := 4723840) (p := 21) (r := 3) (by decide) h1206 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1208 := power 49738941 89989152 23 1 3 (by decide +kernel)
  have h1209 := scan 49738941 89989152 25 4 (by decide +kernel)
  have h1210 := split_prime (n := 49738941) (s := 89989152) (p := 23) (r := 3) (by decide) h1209 (fun _ => h1208)
  have h1211 := split_prime (n := 49738941) (s := 89989152) (p := 21) (r := 3) (by decide) h1210 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1212 := power 137781 236192 19 3 4 (by decide +kernel)
  have h1213 := split_power (n := 137781) (s := 236192) (p := 19) (e := 2) (r := 4) h1211 h1212
  have h1214 := split_power (n := 137781) (s := 236192) (p := 19) (e := 1) (r := 4) h1207 h1213
  have h1215 := scan 3168963 5668608 25 4 (by decide +kernel)
  have h1216 := power 137781 236192 23 2 4 (by decide +kernel)
  have h1217 := split_power (n := 137781) (s := 236192) (p := 23) (e := 1) (r := 4) h1215 h1216
  have h1218 := scan 137781 236192 25 5 (by decide +kernel)
  have h1219 := split_prime (n := 137781) (s := 236192) (p := 23) (r := 4) (by decide) h1218 (fun _ => h1217)
  have h1220 := split_prime (n := 137781) (s := 236192) (p := 21) (r := 4) (by decide) h1219 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1221 := split_prime (n := 137781) (s := 236192) (p := 19) (r := 4) (by decide) h1220 (fun _ => h1214)
  have h1222 := split_prime (n := 137781) (s := 236192) (p := 17) (r := 4) (by decide) h1221 (fun _ => h1189)
  have h1223 := split_prime (n := 137781) (s := 236192) (p := 15) (r := 4) (by decide) h1222 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h1224 := split_prime (n := 137781) (s := 236192) (p := 13) (r := 4) (by decide) h1223 (fun _ => h917)
  have h1225 := split_prime (n := 137781) (s := 236192) (p := 11) (r := 4) (by decide) h1224 (fun _ => h174)
  have h1226 := split_prime (n := 137781) (s := 236192) (p := 9) (r := 4) (by decide) h1225 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h1226

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem multipleSevens : (State.power 19683 29524 7 2 5).Closed := by
  -- The reduction's state type is private. Its two constructors select a
  -- search starting at p, or a power of p with exponent at least e.
  let scan (n s p r : ℕ) := @automatic_sound 1500 (by left; exact n; exact s; exact p; exact r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (by right; exact n; exact s; exact p; exact e; exact r)
  have h1 := power 10609137 20194416 23 1 3 (by decide +kernel)
  have h2 := power 10609137 20194416 29 1 3 (by decide +kernel)
  have h3 := power 328883247 646221312 59 1 2 (by decide +kernel)
  have h4 := power 328883247 646221312 61 1 2 (by decide +kernel)
  have h5 := power 328883247 646221312 67 1 2 (by decide +kernel)
  have h6 := power 328883247 646221312 71 1 2 (by decide +kernel)
  have h7 := power 328883247 646221312 73 1 2 (by decide +kernel)
  have h8 := power 328883247 646221312 79 1 2 (by decide +kernel)
  have h9 := power 328883247 646221312 83 1 2 (by decide +kernel)
  have h10 := power 328883247 646221312 89 1 2 (by decide +kernel)
  have h11 := power 328883247 646221312 97 1 2 (by decide +kernel)
  have h12 := power 328883247 646221312 101 1 2 (by decide +kernel)
  have h13 := power 328883247 646221312 103 1 2 (by decide +kernel)
  have h14 := scan 328883247 646221312 105 3 (by decide +kernel)
  have h15 := split_prime (n := 328883247) (s := 646221312) (p := 103) (r := 2) (by decide) h14 (fun _ => h13)
  have h16 := split_prime (n := 328883247) (s := 646221312) (p := 101) (r := 2) (by decide) h15 (fun _ => h12)
  have h17 := split_prime (n := 328883247) (s := 646221312) (p := 99) (r := 2) (by decide) h16 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h18 := split_prime (n := 328883247) (s := 646221312) (p := 97) (r := 2) (by decide) h17 (fun _ => h11)
  have h19 := split_prime (n := 328883247) (s := 646221312) (p := 95) (r := 2) (by decide) h18 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h20 := split_prime (n := 328883247) (s := 646221312) (p := 93) (r := 2) (by decide) h19 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h21 := split_prime (n := 328883247) (s := 646221312) (p := 91) (r := 2) (by decide) h20 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h22 := split_prime (n := 328883247) (s := 646221312) (p := 89) (r := 2) (by decide) h21 (fun _ => h10)
  have h23 := split_prime (n := 328883247) (s := 646221312) (p := 87) (r := 2) (by decide) h22 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h24 := split_prime (n := 328883247) (s := 646221312) (p := 85) (r := 2) (by decide) h23 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h25 := split_prime (n := 328883247) (s := 646221312) (p := 83) (r := 2) (by decide) h24 (fun _ => h9)
  have h26 := split_prime (n := 328883247) (s := 646221312) (p := 81) (r := 2) (by decide) h25 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h27 := split_prime (n := 328883247) (s := 646221312) (p := 79) (r := 2) (by decide) h26 (fun _ => h8)
  have h28 := split_prime (n := 328883247) (s := 646221312) (p := 77) (r := 2) (by decide) h27 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h29 := split_prime (n := 328883247) (s := 646221312) (p := 75) (r := 2) (by decide) h28 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h30 := split_prime (n := 328883247) (s := 646221312) (p := 73) (r := 2) (by decide) h29 (fun _ => h7)
  have h31 := split_prime (n := 328883247) (s := 646221312) (p := 71) (r := 2) (by decide) h30 (fun _ => h6)
  have h32 := split_prime (n := 328883247) (s := 646221312) (p := 69) (r := 2) (by decide) h31 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h33 := split_prime (n := 328883247) (s := 646221312) (p := 67) (r := 2) (by decide) h32 (fun _ => h5)
  have h34 := split_prime (n := 328883247) (s := 646221312) (p := 65) (r := 2) (by decide) h33 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h35 := split_prime (n := 328883247) (s := 646221312) (p := 63) (r := 2) (by decide) h34 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h36 := split_prime (n := 328883247) (s := 646221312) (p := 61) (r := 2) (by decide) h35 (fun _ => h4)
  have h37 := split_prime (n := 328883247) (s := 646221312) (p := 59) (r := 2) (by decide) h36 (fun _ => h3)
  have h38 := split_prime (n := 328883247) (s := 646221312) (p := 57) (r := 2) (by decide) h37 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h39 := split_jump (n := 328883247) (s := 646221312) (p := 33) (B := 55) (r := 2) (by decide) (by decide) h38
  have h40 := power 10609137 20194416 31 2 3 (by decide +kernel)
  have h41 := split_power (n := 10609137) (s := 20194416) (p := 31) (e := 1) (r := 3) h39 h40
  have h42 := power 10609137 20194416 37 1 3 (by decide +kernel)
  have h43 := scan 10609137 20194416 39 4 (by decide +kernel)
  have h44 := split_prime (n := 10609137) (s := 20194416) (p := 37) (r := 3) (by decide) h43 (fun _ => h42)
  have h45 := split_prime (n := 10609137) (s := 20194416) (p := 35) (r := 3) (by decide) h44 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h46 := split_prime (n := 10609137) (s := 20194416) (p := 33) (r := 3) (by decide) h45 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h47 := split_prime (n := 10609137) (s := 20194416) (p := 31) (r := 3) (by decide) h46 (fun _ => h41)
  have h48 := split_prime (n := 10609137) (s := 20194416) (p := 29) (r := 3) (by decide) h47 (fun _ => h2)
  have h49 := split_prime (n := 10609137) (s := 20194416) (p := 27) (r := 3) (by decide) h48 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h50 := split_prime (n := 10609137) (s := 20194416) (p := 25) (r := 3) (by decide) h49 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h51 := split_prime (n := 10609137) (s := 20194416) (p := 23) (r := 3) (by decide) h50 (fun _ => h1)
  have h52 := split_prime (n := 10609137) (s := 20194416) (p := 21) (r := 3) (by decide) h51 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h53 := split_jump (n := 10609137) (s := 20194416) (p := 13) (B := 19) (r := 3) (by decide) (by decide) h52
  have h54 := power 964467 1682868 11 2 4 (by decide +kernel)
  have h55 := split_power (n := 964467) (s := 1682868) (p := 11) (e := 1) (r := 4) h53 h54
  have h56 := power 12538071 23560152 17 1 3 (by decide +kernel)
  have h57 := power 12538071 23560152 19 1 3 (by decide +kernel)
  have h58 := power 12538071 23560152 23 1 3 (by decide +kernel)
  have h59 := power 12538071 23560152 29 1 3 (by decide +kernel)
  have h60 := power 388680201 753924864 37 1 2 (by decide +kernel)
  have h61 := power 388680201 753924864 41 1 2 (by decide +kernel)
  have h62 := power 388680201 753924864 43 1 2 (by decide +kernel)
  have h63 := scan 388680201 753924864 45 3 (by decide +kernel)
  have h64 := split_prime (n := 388680201) (s := 753924864) (p := 43) (r := 2) (by decide) h63 (fun _ => h62)
  have h65 := split_prime (n := 388680201) (s := 753924864) (p := 41) (r := 2) (by decide) h64 (fun _ => h61)
  have h66 := split_prime (n := 388680201) (s := 753924864) (p := 39) (r := 2) (by decide) h65 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h67 := split_prime (n := 388680201) (s := 753924864) (p := 37) (r := 2) (by decide) h66 (fun _ => h60)
  have h68 := split_prime (n := 388680201) (s := 753924864) (p := 35) (r := 2) (by decide) h67 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h69 := split_prime (n := 388680201) (s := 753924864) (p := 33) (r := 2) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h70 := power 12538071 23560152 31 2 3 (by decide +kernel)
  have h71 := split_power (n := 12538071) (s := 23560152) (p := 31) (e := 1) (r := 3) h69 h70
  have h72 := power 12538071 23560152 37 1 3 (by decide +kernel)
  have h73 := power 12538071 23560152 41 1 3 (by decide +kernel)
  have h74 := scan 12538071 23560152 43 4 (by decide +kernel)
  have h75 := split_prime (n := 12538071) (s := 23560152) (p := 41) (r := 3) (by decide) h74 (fun _ => h73)
  have h76 := split_prime (n := 12538071) (s := 23560152) (p := 39) (r := 3) (by decide) h75 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h77 := split_prime (n := 12538071) (s := 23560152) (p := 37) (r := 3) (by decide) h76 (fun _ => h72)
  have h78 := split_prime (n := 12538071) (s := 23560152) (p := 35) (r := 3) (by decide) h77 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h79 := split_prime (n := 12538071) (s := 23560152) (p := 33) (r := 3) (by decide) h78 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h80 := split_prime (n := 12538071) (s := 23560152) (p := 31) (r := 3) (by decide) h79 (fun _ => h71)
  have h81 := split_prime (n := 12538071) (s := 23560152) (p := 29) (r := 3) (by decide) h80 (fun _ => h59)
  have h82 := split_prime (n := 12538071) (s := 23560152) (p := 27) (r := 3) (by decide) h81 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h83 := split_prime (n := 12538071) (s := 23560152) (p := 25) (r := 3) (by decide) h82 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h84 := split_prime (n := 12538071) (s := 23560152) (p := 23) (r := 3) (by decide) h83 (fun _ => h58)
  have h85 := split_prime (n := 12538071) (s := 23560152) (p := 21) (r := 3) (by decide) h84 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h86 := split_prime (n := 12538071) (s := 23560152) (p := 19) (r := 3) (by decide) h85 (fun _ => h57)
  have h87 := split_prime (n := 12538071) (s := 23560152) (p := 17) (r := 3) (by decide) h86 (fun _ => h56)
  have h88 := split_jump (n := 12538071) (s := 23560152) (p := 15) (B := 15) (r := 3) (by decide) (by decide) h87
  have h89 := power 162994923 307964844 19 1 3 (by decide +kernel)
  have h90 := power 162994923 307964844 23 1 3 (by decide +kernel)
  have h91 := power 162994923 307964844 29 1 3 (by decide +kernel)
  have h92 := power 162994923 307964844 31 1 3 (by decide +kernel)
  have h93 := power 162994923 307964844 37 1 3 (by decide +kernel)
  have h94 := scan 162994923 307964844 39 4 (by decide +kernel)
  have h95 := split_prime (n := 162994923) (s := 307964844) (p := 37) (r := 3) (by decide) h94 (fun _ => h93)
  have h96 := split_prime (n := 162994923) (s := 307964844) (p := 35) (r := 3) (by decide) h95 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h97 := split_prime (n := 162994923) (s := 307964844) (p := 33) (r := 3) (by decide) h96 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h98 := split_prime (n := 162994923) (s := 307964844) (p := 31) (r := 3) (by decide) h97 (fun _ => h92)
  have h99 := split_prime (n := 162994923) (s := 307964844) (p := 29) (r := 3) (by decide) h98 (fun _ => h91)
  have h100 := split_prime (n := 162994923) (s := 307964844) (p := 27) (r := 3) (by decide) h99 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h101 := split_prime (n := 162994923) (s := 307964844) (p := 25) (r := 3) (by decide) h100 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h102 := split_prime (n := 162994923) (s := 307964844) (p := 23) (r := 3) (by decide) h101 (fun _ => h90)
  have h103 := split_prime (n := 162994923) (s := 307964844) (p := 21) (r := 3) (by decide) h102 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h104 := split_prime (n := 162994923) (s := 307964844) (p := 19) (r := 3) (by decide) h103 (fun _ => h89)
  have h105 := split_jump (n := 162994923) (s := 307964844) (p := 15) (B := 17) (r := 3) (by decide) (by decide) h104
  have h106 := power 964467 1682868 13 3 4 (by decide +kernel)
  have h107 := split_power (n := 964467) (s := 1682868) (p := 13) (e := 2) (r := 4) h105 h106
  have h108 := split_power (n := 964467) (s := 1682868) (p := 13) (e := 1) (r := 4) h88 h107
  have h109 := power 16395939 30291624 19 1 3 (by decide +kernel)
  have h110 := power 16395939 30291624 23 1 3 (by decide +kernel)
  have h111 := power 16395939 30291624 29 1 3 (by decide +kernel)
  have h112 := scan 16395939 30291624 31 4 (by decide +kernel)
  have h113 := split_prime (n := 16395939) (s := 30291624) (p := 29) (r := 3) (by decide) h112 (fun _ => h111)
  have h114 := split_prime (n := 16395939) (s := 30291624) (p := 27) (r := 3) (by decide) h113 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h115 := split_prime (n := 16395939) (s := 30291624) (p := 25) (r := 3) (by decide) h114 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h116 := split_prime (n := 16395939) (s := 30291624) (p := 23) (r := 3) (by decide) h115 (fun _ => h110)
  have h117 := split_prime (n := 16395939) (s := 30291624) (p := 21) (r := 3) (by decide) h116 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h118 := split_prime (n := 16395939) (s := 30291624) (p := 19) (r := 3) (by decide) h117 (fun _ => h109)
  have h119 := power 278730963 516640476 19 1 3 (by decide +kernel)
  have h120 := power 278730963 516640476 23 1 3 (by decide +kernel)
  have h121 := power 278730963 516640476 29 1 3 (by decide +kernel)
  have h122 := scan 278730963 516640476 31 4 (by decide +kernel)
  have h123 := split_prime (n := 278730963) (s := 516640476) (p := 29) (r := 3) (by decide) h122 (fun _ => h121)
  have h124 := split_prime (n := 278730963) (s := 516640476) (p := 27) (r := 3) (by decide) h123 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h125 := split_prime (n := 278730963) (s := 516640476) (p := 25) (r := 3) (by decide) h124 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h126 := split_prime (n := 278730963) (s := 516640476) (p := 23) (r := 3) (by decide) h125 (fun _ => h120)
  have h127 := split_prime (n := 278730963) (s := 516640476) (p := 21) (r := 3) (by decide) h126 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h128 := split_prime (n := 278730963) (s := 516640476) (p := 19) (r := 3) (by decide) h127 (fun _ => h119)
  have h129 := power 964467 1682868 17 3 4 (by decide +kernel)
  have h130 := split_power (n := 964467) (s := 1682868) (p := 17) (e := 2) (r := 4) h128 h129
  have h131 := split_power (n := 964467) (s := 1682868) (p := 17) (e := 1) (r := 4) h118 h130
  have h132 := power 964467 1682868 19 1 4 (by decide +kernel)
  have h133 := scan 22182741 40388832 25 4 (by decide +kernel)
  have h134 := power 964467 1682868 23 2 4 (by decide +kernel)
  have h135 := split_power (n := 964467) (s := 1682868) (p := 23) (e := 1) (r := 4) h133 h134
  have h136 := scan 964467 1682868 25 5 (by decide +kernel)
  have h137 := split_prime (n := 964467) (s := 1682868) (p := 23) (r := 4) (by decide) h136 (fun _ => h135)
  have h138 := split_prime (n := 964467) (s := 1682868) (p := 21) (r := 4) (by decide) h137 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h139 := split_prime (n := 964467) (s := 1682868) (p := 19) (r := 4) (by decide) h138 (fun _ => h132)
  have h140 := split_prime (n := 964467) (s := 1682868) (p := 17) (r := 4) (by decide) h139 (fun _ => h131)
  have h141 := split_prime (n := 964467) (s := 1682868) (p := 15) (r := 4) (by decide) h140 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h142 := split_prime (n := 964467) (s := 1682868) (p := 13) (r := 4) (by decide) h141 (fun _ => h108)
  have h143 := split_prime (n := 964467) (s := 1682868) (p := 11) (r := 4) (by decide) h142 (fun _ => h55)
  have h144 := split_prime (n := 964467) (s := 1682868) (p := 9) (r := 4) (by decide) h143 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h145 := power 74263959 141715200 23 1 3 (by decide +kernel)
  have h146 := power 74263959 141715200 29 1 3 (by decide +kernel)
  have h147 := power 74263959 141715200 31 1 3 (by decide +kernel)
  have h148 := power 74263959 141715200 37 1 3 (by decide +kernel)
  have h149 := power 74263959 141715200 41 1 3 (by decide +kernel)
  have h150 := power 74263959 141715200 43 1 3 (by decide +kernel)
  have h151 := scan 74263959 141715200 45 4 (by decide +kernel)
  have h152 := split_prime (n := 74263959) (s := 141715200) (p := 43) (r := 3) (by decide) h151 (fun _ => h150)
  have h153 := split_prime (n := 74263959) (s := 141715200) (p := 41) (r := 3) (by decide) h152 (fun _ => h149)
  have h154 := split_prime (n := 74263959) (s := 141715200) (p := 39) (r := 3) (by decide) h153 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h155 := split_prime (n := 74263959) (s := 141715200) (p := 37) (r := 3) (by decide) h154 (fun _ => h148)
  have h156 := split_prime (n := 74263959) (s := 141715200) (p := 35) (r := 3) (by decide) h155 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h157 := split_prime (n := 74263959) (s := 141715200) (p := 33) (r := 3) (by decide) h156 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h158 := split_prime (n := 74263959) (s := 141715200) (p := 31) (r := 3) (by decide) h157 (fun _ => h147)
  have h159 := split_prime (n := 74263959) (s := 141715200) (p := 29) (r := 3) (by decide) h158 (fun _ => h146)
  have h160 := split_prime (n := 74263959) (s := 141715200) (p := 27) (r := 3) (by decide) h159 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h161 := split_prime (n := 74263959) (s := 141715200) (p := 25) (r := 3) (by decide) h160 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h162 := split_prime (n := 74263959) (s := 141715200) (p := 23) (r := 3) (by decide) h161 (fun _ => h145)
  have h163 := split_prime (n := 74263959) (s := 141715200) (p := 21) (r := 3) (by decide) h162 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h164 := split_jump (n := 74263959) (s := 141715200) (p := 13) (B := 19) (r := 3) (by decide) (by decide) h163
  have h165 := power 6751269 11809600 11 2 4 (by decide +kernel)
  have h166 := split_power (n := 6751269) (s := 11809600) (p := 11) (e := 1) (r := 4) h164 h165
  have h167 := power 87766497 165334400 17 1 3 (by decide +kernel)
  have h168 := power 87766497 165334400 19 1 3 (by decide +kernel)
  have h169 := power 87766497 165334400 23 1 3 (by decide +kernel)
  have h170 := power 87766497 165334400 29 1 3 (by decide +kernel)
  have h171 := power 2720761407 5290700800 37 1 2 (by decide +kernel)
  have h172 := power 2720761407 5290700800 41 1 2 (by decide +kernel)
  have h173 := power 2720761407 5290700800 43 1 2 (by decide +kernel)
  have h174 := power 2720761407 5290700800 47 1 2 (by decide +kernel)
  have h175 := power 2720761407 5290700800 53 1 2 (by decide +kernel)
  have h176 := power 2720761407 5290700800 59 1 2 (by decide +kernel)
  have h177 := scan 2720761407 5290700800 61 3 (by decide +kernel)
  have h178 := split_prime (n := 2720761407) (s := 5290700800) (p := 59) (r := 2) (by decide) h177 (fun _ => h176)
  have h179 := split_prime (n := 2720761407) (s := 5290700800) (p := 57) (r := 2) (by decide) h178 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h180 := split_prime (n := 2720761407) (s := 5290700800) (p := 55) (r := 2) (by decide) h179 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h181 := split_prime (n := 2720761407) (s := 5290700800) (p := 53) (r := 2) (by decide) h180 (fun _ => h175)
  have h182 := split_prime (n := 2720761407) (s := 5290700800) (p := 51) (r := 2) (by decide) h181 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h183 := split_prime (n := 2720761407) (s := 5290700800) (p := 49) (r := 2) (by decide) h182 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h184 := split_prime (n := 2720761407) (s := 5290700800) (p := 47) (r := 2) (by decide) h183 (fun _ => h174)
  have h185 := split_prime (n := 2720761407) (s := 5290700800) (p := 45) (r := 2) (by decide) h184 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h186 := split_prime (n := 2720761407) (s := 5290700800) (p := 43) (r := 2) (by decide) h185 (fun _ => h173)
  have h187 := split_prime (n := 2720761407) (s := 5290700800) (p := 41) (r := 2) (by decide) h186 (fun _ => h172)
  have h188 := split_prime (n := 2720761407) (s := 5290700800) (p := 39) (r := 2) (by decide) h187 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h189 := split_prime (n := 2720761407) (s := 5290700800) (p := 37) (r := 2) (by decide) h188 (fun _ => h171)
  have h190 := split_jump (n := 2720761407) (s := 5290700800) (p := 33) (B := 35) (r := 2) (by decide) (by decide) h189
  have h191 := power 87766497 165334400 31 2 3 (by decide +kernel)
  have h192 := split_power (n := 87766497) (s := 165334400) (p := 31) (e := 1) (r := 3) h190 h191
  have h193 := power 87766497 165334400 37 1 3 (by decide +kernel)
  have h194 := scan 87766497 165334400 39 4 (by decide +kernel)
  have h195 := split_prime (n := 87766497) (s := 165334400) (p := 37) (r := 3) (by decide) h194 (fun _ => h193)
  have h196 := split_prime (n := 87766497) (s := 165334400) (p := 35) (r := 3) (by decide) h195 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h197 := split_prime (n := 87766497) (s := 165334400) (p := 33) (r := 3) (by decide) h196 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h198 := split_prime (n := 87766497) (s := 165334400) (p := 31) (r := 3) (by decide) h197 (fun _ => h192)
  have h199 := split_prime (n := 87766497) (s := 165334400) (p := 29) (r := 3) (by decide) h198 (fun _ => h170)
  have h200 := split_prime (n := 87766497) (s := 165334400) (p := 27) (r := 3) (by decide) h199 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h201 := split_prime (n := 87766497) (s := 165334400) (p := 25) (r := 3) (by decide) h200 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h202 := split_prime (n := 87766497) (s := 165334400) (p := 23) (r := 3) (by decide) h201 (fun _ => h169)
  have h203 := split_prime (n := 87766497) (s := 165334400) (p := 21) (r := 3) (by decide) h202 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h204 := split_prime (n := 87766497) (s := 165334400) (p := 19) (r := 3) (by decide) h203 (fun _ => h168)
  have h205 := split_prime (n := 87766497) (s := 165334400) (p := 17) (r := 3) (by decide) h204 (fun _ => h167)
  have h206 := split_jump (n := 87766497) (s := 165334400) (p := 15) (B := 15) (r := 3) (by decide) (by decide) h205
  have h207 := power 6751269 11809600 13 2 4 (by decide +kernel)
  have h208 := split_power (n := 6751269) (s := 11809600) (p := 13) (e := 1) (r := 4) h206 h207
  have h209 := power 114771573 212572800 19 1 3 (by decide +kernel)
  have h210 := power 114771573 212572800 23 1 3 (by decide +kernel)
  have h211 := power 114771573 212572800 29 1 3 (by decide +kernel)
  have h212 := scan 114771573 212572800 31 4 (by decide +kernel)
  have h213 := split_prime (n := 114771573) (s := 212572800) (p := 29) (r := 3) (by decide) h212 (fun _ => h211)
  have h214 := split_prime (n := 114771573) (s := 212572800) (p := 27) (r := 3) (by decide) h213 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h215 := split_prime (n := 114771573) (s := 212572800) (p := 25) (r := 3) (by decide) h214 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h216 := split_prime (n := 114771573) (s := 212572800) (p := 23) (r := 3) (by decide) h215 (fun _ => h210)
  have h217 := split_prime (n := 114771573) (s := 212572800) (p := 21) (r := 3) (by decide) h216 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h218 := split_prime (n := 114771573) (s := 212572800) (p := 19) (r := 3) (by decide) h217 (fun _ => h209)
  have h219 := power 1951116741 3625547200 19 1 3 (by decide +kernel)
  have h220 := power 1951116741 3625547200 23 1 3 (by decide +kernel)
  have h221 := scan 1951116741 3625547200 25 4 (by decide +kernel)
  have h222 := split_prime (n := 1951116741) (s := 3625547200) (p := 23) (r := 3) (by decide) h221 (fun _ => h220)
  have h223 := split_prime (n := 1951116741) (s := 3625547200) (p := 21) (r := 3) (by decide) h222 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h224 := split_prime (n := 1951116741) (s := 3625547200) (p := 19) (r := 3) (by decide) h223 (fun _ => h219)
  have h225 := power 6751269 11809600 17 3 4 (by decide +kernel)
  have h226 := split_power (n := 6751269) (s := 11809600) (p := 17) (e := 2) (r := 4) h224 h225
  have h227 := split_power (n := 6751269) (s := 11809600) (p := 17) (e := 1) (r := 4) h218 h226
  have h228 := power 2950304553 5668608000 29 1 2 (by decide +kernel)
  have h229 := power 2950304553 5668608000 31 1 2 (by decide +kernel)
  have h230 := scan 2950304553 5668608000 33 3 (by decide +kernel)
  have h231 := split_prime (n := 2950304553) (s := 5668608000) (p := 31) (r := 2) (by decide) h230 (fun _ => h229)
  have h232 := split_prime (n := 2950304553) (s := 5668608000) (p := 29) (r := 2) (by decide) h231 (fun _ => h228)
  have h233 := split_prime (n := 2950304553) (s := 5668608000) (p := 27) (r := 2) (by decide) h232 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h234 := split_prime (n := 2950304553) (s := 5668608000) (p := 25) (r := 2) (by decide) h233 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h235 := power 128274111 236192000 23 2 3 (by decide +kernel)
  have h236 := split_power (n := 128274111) (s := 236192000) (p := 23) (e := 1) (r := 3) h234 h235
  have h237 := power 128274111 236192000 29 1 3 (by decide +kernel)
  have h238 := power 128274111 236192000 31 1 3 (by decide +kernel)
  have h239 := scan 128274111 236192000 33 4 (by decide +kernel)
  have h240 := split_prime (n := 128274111) (s := 236192000) (p := 31) (r := 3) (by decide) h239 (fun _ => h238)
  have h241 := split_prime (n := 128274111) (s := 236192000) (p := 29) (r := 3) (by decide) h240 (fun _ => h237)
  have h242 := split_prime (n := 128274111) (s := 236192000) (p := 27) (r := 3) (by decide) h241 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h243 := split_prime (n := 128274111) (s := 236192000) (p := 25) (r := 3) (by decide) h242 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h244 := split_prime (n := 128274111) (s := 236192000) (p := 23) (r := 3) (by decide) h243 (fun _ => h236)
  have h245 := split_prime (n := 128274111) (s := 236192000) (p := 21) (r := 3) (by decide) h244 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h246 := power 6751269 11809600 19 2 4 (by decide +kernel)
  have h247 := split_power (n := 6751269) (s := 11809600) (p := 19) (e := 1) (r := 4) h245 h246
  have h248 := power 155279187 283430400 29 1 3 (by decide +kernel)
  have h249 := scan 155279187 283430400 31 4 (by decide +kernel)
  have h250 := split_prime (n := 155279187) (s := 283430400) (p := 29) (r := 3) (by decide) h249 (fun _ => h248)
  have h251 := split_prime (n := 155279187) (s := 283430400) (p := 27) (r := 3) (by decide) h250 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h252 := split_prime (n := 155279187) (s := 283430400) (p := 25) (r := 3) (by decide) h251 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h253 := power 6751269 11809600 23 2 4 (by decide +kernel)
  have h254 := split_power (n := 6751269) (s := 11809600) (p := 23) (e := 1) (r := 4) h252 h253
  have h255 := scan 6751269 11809600 25 5 (by decide +kernel)
  have h256 := split_prime (n := 6751269) (s := 11809600) (p := 23) (r := 4) (by decide) h255 (fun _ => h254)
  have h257 := split_prime (n := 6751269) (s := 11809600) (p := 21) (r := 4) (by decide) h256 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h258 := split_prime (n := 6751269) (s := 11809600) (p := 19) (r := 4) (by decide) h257 (fun _ => h247)
  have h259 := split_prime (n := 6751269) (s := 11809600) (p := 17) (r := 4) (by decide) h258 (fun _ => h227)
  have h260 := split_prime (n := 6751269) (s := 11809600) (p := 15) (r := 4) (by decide) h259 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h261 := split_prime (n := 6751269) (s := 11809600) (p := 13) (r := 4) (by decide) h260 (fun _ => h208)
  have h262 := split_prime (n := 6751269) (s := 11809600) (p := 11) (r := 4) (by decide) h261 (fun _ => h166)
  have h263 := split_prime (n := 6751269) (s := 11809600) (p := 9) (r := 4) (by decide) h262 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h264 := power 47258883 82696724 11 1 4 (by decide +kernel)
  have h265 := scan 614365479 1157754136 15 4 (by decide +kernel)
  have h266 := power 47258883 82696724 13 2 4 (by decide +kernel)
  have h267 := split_power (n := 47258883) (s := 82696724) (p := 13) (e := 1) (r := 4) h265 h266
  have h268 := scan 803401011 1488541032 19 4 (by decide +kernel)
  have h269 := power 47258883 82696724 17 2 4 (by decide +kernel)
  have h270 := split_power (n := 47258883) (s := 82696724) (p := 17) (e := 1) (r := 4) h268 h269
  have h271 := power 897918777 1653934480 23 1 3 (by decide +kernel)
  have h272 := scan 897918777 1653934480 25 4 (by decide +kernel)
  have h273 := split_prime (n := 897918777) (s := 1653934480) (p := 23) (r := 3) (by decide) h272 (fun _ => h271)
  have h274 := split_prime (n := 897918777) (s := 1653934480) (p := 21) (r := 3) (by decide) h273 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h275 := power 47258883 82696724 19 2 4 (by decide +kernel)
  have h276 := split_power (n := 47258883) (s := 82696724) (p := 19) (e := 1) (r := 4) h274 h275
  have h277 := scan 47258883 82696724 21 5 (by decide +kernel)
  have h278 := split_prime (n := 47258883) (s := 82696724) (p := 19) (r := 4) (by decide) h277 (fun _ => h276)
  have h279 := split_prime (n := 47258883) (s := 82696724) (p := 17) (r := 4) (by decide) h278 (fun _ => h270)
  have h280 := split_prime (n := 47258883) (s := 82696724) (p := 15) (r := 4) (by decide) h279 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h281 := split_prime (n := 47258883) (s := 82696724) (p := 13) (r := 4) (by decide) h280 (fun _ => h267)
  have h282 := split_prime (n := 47258883) (s := 82696724) (p := 11) (r := 4) (by decide) h281 (fun _ => h264)
  have h283 := split_prime (n := 47258883) (s := 82696724) (p := 9) (r := 4) (by decide) h282 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h284 := power 19683 29524 7 5 5 (by decide +kernel)
  have h285 := split_power (n := 19683) (s := 29524) (p := 7) (e := 4) (r := 5) h283 h284
  have h286 := split_power (n := 19683) (s := 29524) (p := 7) (e := 3) (r := 5) h263 h285
  have h287 := split_power (n := 19683) (s := 29524) (p := 7) (e := 2) (r := 5) h144 h286
  exact h287

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small
  apply noFiveTinyImpossible (allowed := fun n => n = 8) _ (by omega) noFive base prime coprime largest
    (by omega) odd many count deficiency primeEq bound positive small
  intro r _ _ hr
  have eq : r = 6 := by omega
  rw [value, eq]
  exact split_prime (n := 19683) (s := 29524) (p := 7) (r := 5) (by decide) withoutSeven
    (fun _ => split_power (n := 19683) (s := 29524) (p := 7) (e := 1) (r := 5)
      singleSeven multipleSevens)
