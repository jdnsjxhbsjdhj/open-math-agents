import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

/-
The exponent of 3 is 8 and there are 9 distinct primes. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel. Adapted Maurizio Parton’s search (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

namespace OddWeirdEightNinePrimeSearchCoordinates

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


end OddWeirdEightNinePrimeSearchCoordinates

namespace OddWeirdEightNinePrimeSearchCoordinates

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

end OddWeirdEightNinePrimeSearchCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdEightNinePrimeSearchCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdEightNinePrimeSearchCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdEightNinePrimeSearchCoordinates

namespace OddWeirdEightNinePrimeSearchCoordinates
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

end OddWeirdEightNinePrimeSearchCoordinates

namespace OddWeirdEightNinePrimeSearchCoordinates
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

end OddWeirdEightNinePrimeSearchCoordinates






namespace OddWeirdEightNinePrimeSearchTerminal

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

end OddWeirdEightNinePrimeSearchTerminal

namespace OddWeirdEightNinePrimeSearchArithmetic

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

end OddWeirdEightNinePrimeSearchArithmetic

namespace OddWeirdEightNinePrimeSearchFloors

open OddWeirdEightNinePrimeSearchCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdEightNinePrimeSearchArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdEightNinePrimeSearchArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdEightNinePrimeSearchFloors

namespace OddWeirdEightNinePrimeSearchFloors

open OddWeirdEightNinePrimeSearchCoordinates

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

end OddWeirdEightNinePrimeSearchFloors

namespace OddWeirdEightNinePrimeSearchFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdEightNinePrimeSearchArithmetic.primeTest p = true := by
  change (if OddWeirdEightNinePrimeSearchArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdEightNinePrimeSearchArithmetic.primeTest p = true
  by_cases test : OddWeirdEightNinePrimeSearchArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdEightNinePrimeSearchArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdEightNinePrimeSearchArithmetic.primeTest_true]
  · exact OddWeirdEightNinePrimeSearchArithmetic.primeTest_true p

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

end OddWeirdEightNinePrimeSearchFloors

namespace OddWeirdEightNinePrimeSearchArithmetic

open OddWeirdEightNinePrimeSearchCoordinates OddWeirdEightNinePrimeSearchFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdEightNinePrimeSearchTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdEightNinePrimeSearchTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdEightNinePrimeSearchTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdEightNinePrimeSearchTerminal.powerSum q e := by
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
  let total := (s*divisorSum xs)*OddWeirdEightNinePrimeSearchTerminal.powerSum q e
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdEightNinePrimeSearchTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdEightNinePrimeSearchTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdEightNinePrimeSearchTerminal.checkTerminal_sound check current.1 current.2.1.le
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
  decide (147 ≤ n.gcd s) || OddWeirdEightNinePrimeSearchTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdEightNinePrimeSearchTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdEightNinePrimeSearchTerminal.lastPrime_eq current.1 current.2.1.le current.2.2.1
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

/- Skip composites before splitting. The table need not return an actual prime:
it suffices that the next possible prime is at least the returned bound. -/
private theorem advance_search {n s p r : ℕ}
    (after : Search n s (cachedAdvance p) (r+1)) : Search n s p (r+1) := by
  intro xs length q e repeated fits
  apply after xs length q e repeated
  cases xs with
  | nil => simp at length
  | cons a xs =>
    rcases a with ⟨t,k⟩
    rw [cachedAdvance_eq]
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
      (terminal x y (p+2) && lastPowers n s p fuel (a+1))

private theorem lastPowers_sound {n s p fuel a : ℕ} (hp : 0 < p)
    (verified : lastPowers n s p fuel a = true) : Power n s p a 0 := by
  induction fuel generalizing a with
  | zero => simp [lastPowers] at verified
  | succ fuel ih =>
    simp only [lastPowers,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at verified
    rcases verified with (size | high) | branch
    · exact close_power_size hp (size.trans (Nat.mul_le_mul_left _ (coarse_minimum (p+2) 0)))
    · exact close_power_high high
    · exact split_power (terminal_sound branch.1) (ih branch.2)

private def prefixHigh (n s p : ℕ) : Bool := decide (2*n*p ≤ s*(1+p))

private def automatic : ℕ → State → Bool
  | _, .scan n s p 0 => terminal n s p
  | _, .power n s p e 0 => decide (0 < p) && lastPowers n s p 44 e
  | 0, st => simpleBounds st
  | fuel+1, .power n s p e (r+1) => simpleBounds (.power n s p e (r+1)) ||
      (automatic fuel (.scan (n*p^e) (s*powerSum p e) (p+2) (r+1)) &&
        automatic fuel (.power n s p (e+1) (r+1)))
  | fuel+1, .scan n s p (r+1) =>
      decide (10^21 ≤ n*p^(r+3)) || simpleBounds (.scan n s p (r+1)) ||
      if prefixHigh n s p then
        let high := 2*((s/(2*n-s)-1)/2)+1
        decide (Odd high) && prefixHigh n s high && automatic fuel (.scan n s (high+2) (r+1))
      else
        let q := cachedAdvance p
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
      | succ r => exact simpleBounds_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r => exact simpleBounds_sound verified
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
        · exact simpleBounds_sound simple
        · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r =>
        simp only [automatic,Bool.or_eq_true,decide_eq_true_eq] at verified
        rcases verified with (size | simple) | branch
        · exact close_size (size.trans (Nat.mul_le_mul_left _ (coarse_minimum p (r+1))))
        · exact simpleBounds_sound simple
        · by_cases upper : prefixHigh n s p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at branch
            exact split_jump branch.1.1 branch.1.2 (ih branch.2)
          · simp only [if_neg upper,Bool.and_eq_true,decide_eq_true_eq] at branch
            exact advance_search (split_prime branch.1.1 (ih branch.1.2) (fun _ => ih branch.2))

open OddWeirdEightNinePrimeSearchCoordinates OddWeirdEightNinePrimeSearchFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdEightNinePrimeSearchTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdEightNinePrimeSearchTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdEightNinePrimeSearchTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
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

end OddWeirdEightNinePrimeSearchArithmetic

open OddWeirdEightNinePrimeSearchArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem withoutSeven : (State.scan 6561 9841 9 7).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := scan 15949791 29759184 19 4 (by decide +kernel)
  have h2 := power 271146447 507559416 19 1 3 (by decide +kernel)
  have h3 := power 271146447 507559416 23 1 3 (by decide +kernel)
  have h4 := scan 271146447 507559416 25 4 (by decide +kernel)
  have h5 := split_prime (n := 271146447) (s := 507559416) (p := 23) (r := 3) (by decide) h4 (fun _ => h3)
  have h6 := split_prime (n := 271146447) (s := 507559416) (p := 21) (r := 3) (by decide) h5 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h7 := split_prime (n := 271146447) (s := 507559416) (p := 19) (r := 3) (by decide) h6 (fun _ => h2)
  have h8 := power 938223 1653288 17 3 4 (by decide +kernel)
  have h9 := split_power (n := 938223) (s := 1653288) (p := 17) (e := 2) (r := 4) h7 h8
  have h10 := split_power (n := 938223) (s := 1653288) (p := 17) (e := 1) (r := 4) h1 h9
  have h11 := power 17826237 33065760 23 1 3 (by decide +kernel)
  have h12 := power 17826237 33065760 29 1 3 (by decide +kernel)
  have h13 := power 17826237 33065760 31 1 3 (by decide +kernel)
  have h14 := scan 17826237 33065760 33 4 (by decide +kernel)
  have h15 := split_prime (n := 17826237) (s := 33065760) (p := 31) (r := 3) (by decide) h14 (fun _ => h13)
  have h16 := split_prime (n := 17826237) (s := 33065760) (p := 29) (r := 3) (by decide) h15 (fun _ => h12)
  have h17 := split_prime (n := 17826237) (s := 33065760) (p := 27) (r := 3) (by decide) h16 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h18 := split_prime (n := 17826237) (s := 33065760) (p := 25) (r := 3) (by decide) h17 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h19 := split_prime (n := 17826237) (s := 33065760) (p := 23) (r := 3) (by decide) h18 (fun _ => h11)
  have h20 := split_prime (n := 17826237) (s := 33065760) (p := 21) (r := 3) (by decide) h19 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h21 := power 938223 1653288 19 2 4 (by decide +kernel)
  have h22 := split_power (n := 938223) (s := 1653288) (p := 19) (e := 1) (r := 4) h20 h21
  have h23 := power 938223 1653288 23 1 4 (by decide +kernel)
  have h24 := scan 938223 1653288 25 5 (by decide +kernel)
  have h25 := split_prime (n := 938223) (s := 1653288) (p := 23) (r := 4) (by decide) h24 (fun _ => h23)
  have h26 := split_prime (n := 938223) (s := 1653288) (p := 21) (r := 4) (by decide) h25 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h27 := split_prime (n := 938223) (s := 1653288) (p := 19) (r := 4) (by decide) h26 (fun _ => h22)
  have h28 := split_prime (n := 938223) (s := 1653288) (p := 17) (r := 4) (by decide) h27 (fun _ => h10)
  have h29 := split_prime (n := 938223) (s := 1653288) (p := 15) (r := 4) (by decide) h28 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h30 := power 72171 118092 13 2 5 (by decide +kernel)
  have h31 := split_power (n := 72171) (s := 118092) (p := 13) (e := 1) (r := 5) h29 h30
  have h32 := power 23311233 42513120 23 1 3 (by decide +kernel)
  have h33 := scan 23311233 42513120 25 4 (by decide +kernel)
  have h34 := split_prime (n := 23311233) (s := 42513120) (p := 23) (r := 3) (by decide) h33 (fun _ => h32)
  have h35 := split_prime (n := 23311233) (s := 42513120) (p := 21) (r := 3) (by decide) h34 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h36 := power 1226907 2125656 19 2 4 (by decide +kernel)
  have h37 := split_power (n := 1226907) (s := 2125656) (p := 19) (e := 1) (r := 4) h35 h36
  have h38 := scan 1226907 2125656 21 5 (by decide +kernel)
  have h39 := split_prime (n := 1226907) (s := 2125656) (p := 19) (r := 4) (by decide) h38 (fun _ => h37)
  have h40 := power 396290961 725084880 23 1 3 (by decide +kernel)
  have h41 := scan 396290961 725084880 25 4 (by decide +kernel)
  have h42 := split_prime (n := 396290961) (s := 725084880) (p := 23) (r := 3) (by decide) h41 (fun _ => h40)
  have h43 := split_prime (n := 396290961) (s := 725084880) (p := 21) (r := 3) (by decide) h42 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h44 := power 20857419 36254244 19 2 4 (by decide +kernel)
  have h45 := split_power (n := 20857419) (s := 36254244) (p := 19) (e := 1) (r := 4) h43 h44
  have h46 := scan 20857419 36254244 21 5 (by decide +kernel)
  have h47 := split_prime (n := 20857419) (s := 36254244) (p := 19) (r := 4) (by decide) h46 (fun _ => h45)
  have h48 := power 72171 118092 17 3 5 (by decide +kernel)
  have h49 := split_power (n := 72171) (s := 118092) (p := 17) (e := 2) (r := 5) h47 h48
  have h50 := split_power (n := 72171) (s := 118092) (p := 17) (e := 1) (r := 5) h39 h49
  have h51 := scan 72171 118092 19 6 (by decide +kernel)
  have h52 := split_prime (n := 72171) (s := 118092) (p := 17) (r := 5) (by decide) h51 (fun _ => h50)
  have h53 := split_prime (n := 72171) (s := 118092) (p := 15) (r := 5) (by decide) h52 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h54 := split_prime (n := 72171) (s := 118092) (p := 13) (r := 5) (by decide) h53 (fun _ => h31)
  have h55 := power 10320453 18323942 17 1 4 (by decide +kernel)
  have h56 := power 10320453 18323942 19 1 4 (by decide +kernel)
  have h57 := scan 237370419 439774608 25 4 (by decide +kernel)
  have h58 := power 10320453 18323942 23 2 4 (by decide +kernel)
  have h59 := split_power (n := 10320453) (s := 18323942) (p := 23) (e := 1) (r := 4) h57 h58
  have h60 := scan 10320453 18323942 25 5 (by decide +kernel)
  have h61 := split_prime (n := 10320453) (s := 18323942) (p := 23) (r := 4) (by decide) h60 (fun _ => h59)
  have h62 := split_prime (n := 10320453) (s := 18323942) (p := 21) (r := 4) (by decide) h61 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h63 := split_prime (n := 10320453) (s := 18323942) (p := 19) (r := 4) (by decide) h62 (fun _ => h56)
  have h64 := split_prime (n := 10320453) (s := 18323942) (p := 17) (r := 4) (by decide) h63 (fun _ => h55)
  have h65 := split_prime (n := 10320453) (s := 18323942) (p := 15) (r := 4) (by decide) h64 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h66 := power 793881 1308853 13 2 5 (by decide +kernel)
  have h67 := split_power (n := 793881) (s := 1308853) (p := 13) (e := 1) (r := 5) h65 h66
  have h68 := scan 13495977 23559354 19 5 (by decide +kernel)
  have h69 := power 793881 1308853 17 2 5 (by decide +kernel)
  have h70 := split_power (n := 793881) (s := 1308853) (p := 17) (e := 1) (r := 5) h68 h69
  have h71 := scan 793881 1308853 19 6 (by decide +kernel)
  have h72 := split_prime (n := 793881) (s := 1308853) (p := 17) (r := 5) (by decide) h71 (fun _ => h70)
  have h73 := split_prime (n := 793881) (s := 1308853) (p := 15) (r := 5) (by decide) h72 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h74 := split_prime (n := 793881) (s := 1308853) (p := 13) (r := 5) (by decide) h73 (fun _ => h67)
  have h75 := power 6561 9841 11 3 6 (by decide +kernel)
  have h76 := split_power (n := 6561) (s := 9841) (p := 11) (e := 2) (r := 6) h74 h75
  have h77 := split_power (n := 6561) (s := 9841) (p := 11) (e := 1) (r := 6) h54 h76
  have h78 := scan 1449981 2479932 19 5 (by decide +kernel)
  have h79 := power 24649677 42296618 19 1 4 (by decide +kernel)
  have h80 := scan 24649677 42296618 21 5 (by decide +kernel)
  have h81 := split_prime (n := 24649677) (s := 42296618) (p := 19) (r := 4) (by decide) h80 (fun _ => h79)
  have h82 := power 85293 137774 17 3 5 (by decide +kernel)
  have h83 := split_power (n := 85293) (s := 137774) (p := 17) (e := 2) (r := 5) h81 h82
  have h84 := split_power (n := 85293) (s := 137774) (p := 17) (e := 1) (r := 5) h78 h83
  have h85 := scan 85293 137774 19 6 (by decide +kernel)
  have h86 := split_prime (n := 85293) (s := 137774) (p := 17) (r := 5) (by decide) h85 (fun _ => h84)
  have h87 := split_prime (n := 85293) (s := 137774) (p := 15) (r := 5) (by decide) h86 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h88 := power 6561 9841 13 2 6 (by decide +kernel)
  have h89 := split_power (n := 6561) (s := 9841) (p := 13) (e := 1) (r := 6) h87 h88
  have h90 := scan 6561 9841 15 7 (by decide +kernel)
  have h91 := split_prime (n := 6561) (s := 9841) (p := 13) (r := 6) (by decide) h90 (fun _ => h89)
  have h92 := split_prime (n := 6561) (s := 9841) (p := 11) (r := 6) (by decide) h91 (fun _ => h77)
  have h93 := split_prime (n := 6561) (s := 9841) (p := 9) (r := 6) (by decide) h92 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h93

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem singleSeven : (State.scan 45927 78728 9 6).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 505197 944736 17 1 4 (by decide +kernel)
  have h2 := power 505197 944736 19 1 4 (by decide +kernel)
  have h3 := power 11619531 22673664 41 1 3 (by decide +kernel)
  have h4 := power 11619531 22673664 43 1 3 (by decide +kernel)
  have h5 := power 11619531 22673664 47 1 3 (by decide +kernel)
  have h6 := power 11619531 22673664 53 1 3 (by decide +kernel)
  have h7 := power 11619531 22673664 59 1 3 (by decide +kernel)
  have h8 := power 11619531 22673664 61 1 3 (by decide +kernel)
  have h9 := power 11619531 22673664 67 1 3 (by decide +kernel)
  have h10 := power 11619531 22673664 71 1 3 (by decide +kernel)
  have h11 := power 11619531 22673664 73 1 3 (by decide +kernel)
  have h12 := power 11619531 22673664 79 1 3 (by decide +kernel)
  have h13 := power 11619531 22673664 83 1 3 (by decide +kernel)
  have h14 := power 11619531 22673664 89 1 3 (by decide +kernel)
  have h15 := power 11619531 22673664 97 1 3 (by decide +kernel)
  have h16 := power 11619531 22673664 101 1 3 (by decide +kernel)
  have h17 := power 11619531 22673664 103 1 3 (by decide +kernel)
  have h18 := power 11619531 22673664 107 1 3 (by decide +kernel)
  have h19 := power 11619531 22673664 109 1 3 (by decide +kernel)
  have h20 := power 11619531 22673664 113 1 3 (by decide +kernel)
  have h21 := power 11619531 22673664 127 1 3 (by decide +kernel)
  have h22 := power 11619531 22673664 131 1 3 (by decide +kernel)
  have h23 := power 11619531 22673664 137 1 3 (by decide +kernel)
  have h24 := power 11619531 22673664 139 1 3 (by decide +kernel)
  have h25 := scan 11619531 22673664 141 4 (by decide +kernel)
  have h26 := split_prime (n := 11619531) (s := 22673664) (p := 139) (r := 3) (by decide) h25 (fun _ => h24)
  have h27 := split_prime (n := 11619531) (s := 22673664) (p := 137) (r := 3) (by decide) h26 (fun _ => h23)
  have h28 := split_prime (n := 11619531) (s := 22673664) (p := 135) (r := 3) (by decide) h27 (fun hp => False.elim ((by decide : ¬ Nat.Prime 135) hp))
  have h29 := split_prime (n := 11619531) (s := 22673664) (p := 133) (r := 3) (by decide) h28 (fun hp => False.elim ((by decide : ¬ Nat.Prime 133) hp))
  have h30 := split_prime (n := 11619531) (s := 22673664) (p := 131) (r := 3) (by decide) h29 (fun _ => h22)
  have h31 := split_prime (n := 11619531) (s := 22673664) (p := 129) (r := 3) (by decide) h30 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h32 := split_prime (n := 11619531) (s := 22673664) (p := 127) (r := 3) (by decide) h31 (fun _ => h21)
  have h33 := split_prime (n := 11619531) (s := 22673664) (p := 125) (r := 3) (by decide) h32 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h34 := split_prime (n := 11619531) (s := 22673664) (p := 123) (r := 3) (by decide) h33 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h35 := split_prime (n := 11619531) (s := 22673664) (p := 121) (r := 3) (by decide) h34 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h36 := split_prime (n := 11619531) (s := 22673664) (p := 119) (r := 3) (by decide) h35 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h37 := split_prime (n := 11619531) (s := 22673664) (p := 117) (r := 3) (by decide) h36 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h38 := split_prime (n := 11619531) (s := 22673664) (p := 115) (r := 3) (by decide) h37 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h39 := split_prime (n := 11619531) (s := 22673664) (p := 113) (r := 3) (by decide) h38 (fun _ => h20)
  have h40 := split_prime (n := 11619531) (s := 22673664) (p := 111) (r := 3) (by decide) h39 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h41 := split_prime (n := 11619531) (s := 22673664) (p := 109) (r := 3) (by decide) h40 (fun _ => h19)
  have h42 := split_prime (n := 11619531) (s := 22673664) (p := 107) (r := 3) (by decide) h41 (fun _ => h18)
  have h43 := split_prime (n := 11619531) (s := 22673664) (p := 105) (r := 3) (by decide) h42 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h44 := split_prime (n := 11619531) (s := 22673664) (p := 103) (r := 3) (by decide) h43 (fun _ => h17)
  have h45 := split_prime (n := 11619531) (s := 22673664) (p := 101) (r := 3) (by decide) h44 (fun _ => h16)
  have h46 := split_prime (n := 11619531) (s := 22673664) (p := 99) (r := 3) (by decide) h45 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h47 := split_prime (n := 11619531) (s := 22673664) (p := 97) (r := 3) (by decide) h46 (fun _ => h15)
  have h48 := split_prime (n := 11619531) (s := 22673664) (p := 95) (r := 3) (by decide) h47 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h49 := split_prime (n := 11619531) (s := 22673664) (p := 93) (r := 3) (by decide) h48 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h50 := split_prime (n := 11619531) (s := 22673664) (p := 91) (r := 3) (by decide) h49 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h51 := split_prime (n := 11619531) (s := 22673664) (p := 89) (r := 3) (by decide) h50 (fun _ => h14)
  have h52 := split_prime (n := 11619531) (s := 22673664) (p := 87) (r := 3) (by decide) h51 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h53 := split_prime (n := 11619531) (s := 22673664) (p := 85) (r := 3) (by decide) h52 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h54 := split_prime (n := 11619531) (s := 22673664) (p := 83) (r := 3) (by decide) h53 (fun _ => h13)
  have h55 := split_prime (n := 11619531) (s := 22673664) (p := 81) (r := 3) (by decide) h54 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h56 := split_prime (n := 11619531) (s := 22673664) (p := 79) (r := 3) (by decide) h55 (fun _ => h12)
  have h57 := split_prime (n := 11619531) (s := 22673664) (p := 77) (r := 3) (by decide) h56 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h58 := split_prime (n := 11619531) (s := 22673664) (p := 75) (r := 3) (by decide) h57 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h59 := split_prime (n := 11619531) (s := 22673664) (p := 73) (r := 3) (by decide) h58 (fun _ => h11)
  have h60 := split_prime (n := 11619531) (s := 22673664) (p := 71) (r := 3) (by decide) h59 (fun _ => h10)
  have h61 := split_prime (n := 11619531) (s := 22673664) (p := 69) (r := 3) (by decide) h60 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h62 := split_prime (n := 11619531) (s := 22673664) (p := 67) (r := 3) (by decide) h61 (fun _ => h9)
  have h63 := split_prime (n := 11619531) (s := 22673664) (p := 65) (r := 3) (by decide) h62 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h64 := split_prime (n := 11619531) (s := 22673664) (p := 63) (r := 3) (by decide) h63 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h65 := split_prime (n := 11619531) (s := 22673664) (p := 61) (r := 3) (by decide) h64 (fun _ => h8)
  have h66 := split_prime (n := 11619531) (s := 22673664) (p := 59) (r := 3) (by decide) h65 (fun _ => h7)
  have h67 := split_prime (n := 11619531) (s := 22673664) (p := 57) (r := 3) (by decide) h66 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h68 := split_prime (n := 11619531) (s := 22673664) (p := 55) (r := 3) (by decide) h67 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h69 := split_prime (n := 11619531) (s := 22673664) (p := 53) (r := 3) (by decide) h68 (fun _ => h6)
  have h70 := split_prime (n := 11619531) (s := 22673664) (p := 51) (r := 3) (by decide) h69 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h71 := split_prime (n := 11619531) (s := 22673664) (p := 49) (r := 3) (by decide) h70 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h72 := split_prime (n := 11619531) (s := 22673664) (p := 47) (r := 3) (by decide) h71 (fun _ => h5)
  have h73 := split_prime (n := 11619531) (s := 22673664) (p := 45) (r := 3) (by decide) h72 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h74 := split_prime (n := 11619531) (s := 22673664) (p := 43) (r := 3) (by decide) h73 (fun _ => h4)
  have h75 := split_prime (n := 11619531) (s := 22673664) (p := 41) (r := 3) (by decide) h74 (fun _ => h3)
  have h76 := split_jump (n := 11619531) (s := 22673664) (p := 25) (B := 39) (r := 3) (by decide) (by decide) h75
  have h77 := power 505197 944736 23 2 4 (by decide +kernel)
  have h78 := split_power (n := 505197) (s := 944736) (p := 23) (e := 1) (r := 4) h76 h77
  have h79 := power 14650713 28342080 31 1 3 (by decide +kernel)
  have h80 := power 14650713 28342080 37 1 3 (by decide +kernel)
  have h81 := power 14650713 28342080 41 1 3 (by decide +kernel)
  have h82 := power 14650713 28342080 43 1 3 (by decide +kernel)
  have h83 := power 14650713 28342080 47 1 3 (by decide +kernel)
  have h84 := power 14650713 28342080 53 1 3 (by decide +kernel)
  have h85 := power 14650713 28342080 59 1 3 (by decide +kernel)
  have h86 := power 893693493 1757208960 67 1 2 (by decide +kernel)
  have h87 := power 893693493 1757208960 71 1 2 (by decide +kernel)
  have h88 := power 893693493 1757208960 73 1 2 (by decide +kernel)
  have h89 := power 893693493 1757208960 79 1 2 (by decide +kernel)
  have h90 := power 893693493 1757208960 83 1 2 (by decide +kernel)
  have h91 := power 893693493 1757208960 89 1 2 (by decide +kernel)
  have h92 := power 893693493 1757208960 97 1 2 (by decide +kernel)
  have h93 := power 893693493 1757208960 101 1 2 (by decide +kernel)
  have h94 := power 893693493 1757208960 103 1 2 (by decide +kernel)
  have h95 := power 893693493 1757208960 107 1 2 (by decide +kernel)
  have h96 := power 893693493 1757208960 109 1 2 (by decide +kernel)
  have h97 := power 893693493 1757208960 113 1 2 (by decide +kernel)
  have h98 := power 893693493 1757208960 127 1 2 (by decide +kernel)
  have h99 := power 893693493 1757208960 131 1 2 (by decide +kernel)
  have h100 := power 893693493 1757208960 137 1 2 (by decide +kernel)
  have h101 := power 893693493 1757208960 139 1 2 (by decide +kernel)
  have h102 := scan 893693493 1757208960 141 3 (by decide +kernel)
  have h103 := split_prime (n := 893693493) (s := 1757208960) (p := 139) (r := 2) (by decide) h102 (fun _ => h101)
  have h104 := split_prime (n := 893693493) (s := 1757208960) (p := 137) (r := 2) (by decide) h103 (fun _ => h100)
  have h105 := split_prime (n := 893693493) (s := 1757208960) (p := 135) (r := 2) (by decide) h104 (fun hp => False.elim ((by decide : ¬ Nat.Prime 135) hp))
  have h106 := split_prime (n := 893693493) (s := 1757208960) (p := 133) (r := 2) (by decide) h105 (fun hp => False.elim ((by decide : ¬ Nat.Prime 133) hp))
  have h107 := split_prime (n := 893693493) (s := 1757208960) (p := 131) (r := 2) (by decide) h106 (fun _ => h99)
  have h108 := split_prime (n := 893693493) (s := 1757208960) (p := 129) (r := 2) (by decide) h107 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h109 := split_prime (n := 893693493) (s := 1757208960) (p := 127) (r := 2) (by decide) h108 (fun _ => h98)
  have h110 := split_prime (n := 893693493) (s := 1757208960) (p := 125) (r := 2) (by decide) h109 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h111 := split_prime (n := 893693493) (s := 1757208960) (p := 123) (r := 2) (by decide) h110 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h112 := split_prime (n := 893693493) (s := 1757208960) (p := 121) (r := 2) (by decide) h111 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h113 := split_prime (n := 893693493) (s := 1757208960) (p := 119) (r := 2) (by decide) h112 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h114 := split_prime (n := 893693493) (s := 1757208960) (p := 117) (r := 2) (by decide) h113 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h115 := split_prime (n := 893693493) (s := 1757208960) (p := 115) (r := 2) (by decide) h114 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h116 := split_prime (n := 893693493) (s := 1757208960) (p := 113) (r := 2) (by decide) h115 (fun _ => h97)
  have h117 := split_prime (n := 893693493) (s := 1757208960) (p := 111) (r := 2) (by decide) h116 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h118 := split_prime (n := 893693493) (s := 1757208960) (p := 109) (r := 2) (by decide) h117 (fun _ => h96)
  have h119 := split_prime (n := 893693493) (s := 1757208960) (p := 107) (r := 2) (by decide) h118 (fun _ => h95)
  have h120 := split_prime (n := 893693493) (s := 1757208960) (p := 105) (r := 2) (by decide) h119 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h121 := split_prime (n := 893693493) (s := 1757208960) (p := 103) (r := 2) (by decide) h120 (fun _ => h94)
  have h122 := split_prime (n := 893693493) (s := 1757208960) (p := 101) (r := 2) (by decide) h121 (fun _ => h93)
  have h123 := split_prime (n := 893693493) (s := 1757208960) (p := 99) (r := 2) (by decide) h122 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h124 := split_prime (n := 893693493) (s := 1757208960) (p := 97) (r := 2) (by decide) h123 (fun _ => h92)
  have h125 := split_prime (n := 893693493) (s := 1757208960) (p := 95) (r := 2) (by decide) h124 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h126 := split_prime (n := 893693493) (s := 1757208960) (p := 93) (r := 2) (by decide) h125 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h127 := split_prime (n := 893693493) (s := 1757208960) (p := 91) (r := 2) (by decide) h126 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h128 := split_prime (n := 893693493) (s := 1757208960) (p := 89) (r := 2) (by decide) h127 (fun _ => h91)
  have h129 := split_prime (n := 893693493) (s := 1757208960) (p := 87) (r := 2) (by decide) h128 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h130 := split_prime (n := 893693493) (s := 1757208960) (p := 85) (r := 2) (by decide) h129 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h131 := split_prime (n := 893693493) (s := 1757208960) (p := 83) (r := 2) (by decide) h130 (fun _ => h90)
  have h132 := split_prime (n := 893693493) (s := 1757208960) (p := 81) (r := 2) (by decide) h131 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h133 := split_prime (n := 893693493) (s := 1757208960) (p := 79) (r := 2) (by decide) h132 (fun _ => h89)
  have h134 := split_prime (n := 893693493) (s := 1757208960) (p := 77) (r := 2) (by decide) h133 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h135 := split_prime (n := 893693493) (s := 1757208960) (p := 75) (r := 2) (by decide) h134 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h136 := split_prime (n := 893693493) (s := 1757208960) (p := 73) (r := 2) (by decide) h135 (fun _ => h88)
  have h137 := split_prime (n := 893693493) (s := 1757208960) (p := 71) (r := 2) (by decide) h136 (fun _ => h87)
  have h138 := split_prime (n := 893693493) (s := 1757208960) (p := 69) (r := 2) (by decide) h137 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h139 := split_prime (n := 893693493) (s := 1757208960) (p := 67) (r := 2) (by decide) h138 (fun _ => h86)
  have h140 := split_prime (n := 893693493) (s := 1757208960) (p := 65) (r := 2) (by decide) h139 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h141 := split_prime (n := 893693493) (s := 1757208960) (p := 63) (r := 2) (by decide) h140 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h142 := power 14650713 28342080 61 2 3 (by decide +kernel)
  have h143 := split_power (n := 14650713) (s := 28342080) (p := 61) (e := 1) (r := 3) h141 h142
  have h144 := power 981597771 1927261440 71 1 2 (by decide +kernel)
  have h145 := power 981597771 1927261440 73 1 2 (by decide +kernel)
  have h146 := power 981597771 1927261440 79 1 2 (by decide +kernel)
  have h147 := power 981597771 1927261440 83 1 2 (by decide +kernel)
  have h148 := power 981597771 1927261440 89 1 2 (by decide +kernel)
  have h149 := power 981597771 1927261440 97 1 2 (by decide +kernel)
  have h150 := power 981597771 1927261440 101 1 2 (by decide +kernel)
  have h151 := power 981597771 1927261440 103 1 2 (by decide +kernel)
  have h152 := power 981597771 1927261440 107 1 2 (by decide +kernel)
  have h153 := power 981597771 1927261440 109 1 2 (by decide +kernel)
  have h154 := power 981597771 1927261440 113 1 2 (by decide +kernel)
  have h155 := power 981597771 1927261440 127 1 2 (by decide +kernel)
  have h156 := scan 981597771 1927261440 129 3 (by decide +kernel)
  have h157 := split_prime (n := 981597771) (s := 1927261440) (p := 127) (r := 2) (by decide) h156 (fun _ => h155)
  have h158 := split_prime (n := 981597771) (s := 1927261440) (p := 125) (r := 2) (by decide) h157 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h159 := split_prime (n := 981597771) (s := 1927261440) (p := 123) (r := 2) (by decide) h158 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h160 := split_prime (n := 981597771) (s := 1927261440) (p := 121) (r := 2) (by decide) h159 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h161 := split_prime (n := 981597771) (s := 1927261440) (p := 119) (r := 2) (by decide) h160 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h162 := split_prime (n := 981597771) (s := 1927261440) (p := 117) (r := 2) (by decide) h161 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h163 := split_prime (n := 981597771) (s := 1927261440) (p := 115) (r := 2) (by decide) h162 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h164 := split_prime (n := 981597771) (s := 1927261440) (p := 113) (r := 2) (by decide) h163 (fun _ => h154)
  have h165 := split_prime (n := 981597771) (s := 1927261440) (p := 111) (r := 2) (by decide) h164 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h166 := split_prime (n := 981597771) (s := 1927261440) (p := 109) (r := 2) (by decide) h165 (fun _ => h153)
  have h167 := split_prime (n := 981597771) (s := 1927261440) (p := 107) (r := 2) (by decide) h166 (fun _ => h152)
  have h168 := split_prime (n := 981597771) (s := 1927261440) (p := 105) (r := 2) (by decide) h167 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h169 := split_prime (n := 981597771) (s := 1927261440) (p := 103) (r := 2) (by decide) h168 (fun _ => h151)
  have h170 := split_prime (n := 981597771) (s := 1927261440) (p := 101) (r := 2) (by decide) h169 (fun _ => h150)
  have h171 := split_prime (n := 981597771) (s := 1927261440) (p := 99) (r := 2) (by decide) h170 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h172 := split_prime (n := 981597771) (s := 1927261440) (p := 97) (r := 2) (by decide) h171 (fun _ => h149)
  have h173 := split_prime (n := 981597771) (s := 1927261440) (p := 95) (r := 2) (by decide) h172 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h174 := split_prime (n := 981597771) (s := 1927261440) (p := 93) (r := 2) (by decide) h173 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h175 := split_prime (n := 981597771) (s := 1927261440) (p := 91) (r := 2) (by decide) h174 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h176 := split_prime (n := 981597771) (s := 1927261440) (p := 89) (r := 2) (by decide) h175 (fun _ => h148)
  have h177 := split_prime (n := 981597771) (s := 1927261440) (p := 87) (r := 2) (by decide) h176 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h178 := split_prime (n := 981597771) (s := 1927261440) (p := 85) (r := 2) (by decide) h177 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h179 := split_prime (n := 981597771) (s := 1927261440) (p := 83) (r := 2) (by decide) h178 (fun _ => h147)
  have h180 := split_prime (n := 981597771) (s := 1927261440) (p := 81) (r := 2) (by decide) h179 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h181 := split_prime (n := 981597771) (s := 1927261440) (p := 79) (r := 2) (by decide) h180 (fun _ => h146)
  have h182 := split_prime (n := 981597771) (s := 1927261440) (p := 77) (r := 2) (by decide) h181 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h183 := split_prime (n := 981597771) (s := 1927261440) (p := 75) (r := 2) (by decide) h182 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h184 := split_prime (n := 981597771) (s := 1927261440) (p := 73) (r := 2) (by decide) h183 (fun _ => h145)
  have h185 := split_prime (n := 981597771) (s := 1927261440) (p := 71) (r := 2) (by decide) h184 (fun _ => h144)
  have h186 := split_prime (n := 981597771) (s := 1927261440) (p := 69) (r := 2) (by decide) h185 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h187 := power 14650713 28342080 67 2 3 (by decide +kernel)
  have h188 := split_power (n := 14650713) (s := 28342080) (p := 67) (e := 1) (r := 3) h186 h187
  have h189 := power 14650713 28342080 71 1 3 (by decide +kernel)
  have h190 := power 1069502049 2097313920 79 1 2 (by decide +kernel)
  have h191 := power 1069502049 2097313920 83 1 2 (by decide +kernel)
  have h192 := power 1069502049 2097313920 89 1 2 (by decide +kernel)
  have h193 := power 1069502049 2097313920 97 1 2 (by decide +kernel)
  have h194 := power 1069502049 2097313920 101 1 2 (by decide +kernel)
  have h195 := power 1069502049 2097313920 103 1 2 (by decide +kernel)
  have h196 := power 1069502049 2097313920 107 1 2 (by decide +kernel)
  have h197 := power 1069502049 2097313920 109 1 2 (by decide +kernel)
  have h198 := scan 1069502049 2097313920 111 3 (by decide +kernel)
  have h199 := split_prime (n := 1069502049) (s := 2097313920) (p := 109) (r := 2) (by decide) h198 (fun _ => h197)
  have h200 := split_prime (n := 1069502049) (s := 2097313920) (p := 107) (r := 2) (by decide) h199 (fun _ => h196)
  have h201 := split_prime (n := 1069502049) (s := 2097313920) (p := 105) (r := 2) (by decide) h200 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h202 := split_prime (n := 1069502049) (s := 2097313920) (p := 103) (r := 2) (by decide) h201 (fun _ => h195)
  have h203 := split_prime (n := 1069502049) (s := 2097313920) (p := 101) (r := 2) (by decide) h202 (fun _ => h194)
  have h204 := split_prime (n := 1069502049) (s := 2097313920) (p := 99) (r := 2) (by decide) h203 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h205 := split_prime (n := 1069502049) (s := 2097313920) (p := 97) (r := 2) (by decide) h204 (fun _ => h193)
  have h206 := split_prime (n := 1069502049) (s := 2097313920) (p := 95) (r := 2) (by decide) h205 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h207 := split_prime (n := 1069502049) (s := 2097313920) (p := 93) (r := 2) (by decide) h206 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h208 := split_prime (n := 1069502049) (s := 2097313920) (p := 91) (r := 2) (by decide) h207 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h209 := split_prime (n := 1069502049) (s := 2097313920) (p := 89) (r := 2) (by decide) h208 (fun _ => h192)
  have h210 := split_prime (n := 1069502049) (s := 2097313920) (p := 87) (r := 2) (by decide) h209 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h211 := split_prime (n := 1069502049) (s := 2097313920) (p := 85) (r := 2) (by decide) h210 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h212 := split_prime (n := 1069502049) (s := 2097313920) (p := 83) (r := 2) (by decide) h211 (fun _ => h191)
  have h213 := split_prime (n := 1069502049) (s := 2097313920) (p := 81) (r := 2) (by decide) h212 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h214 := split_prime (n := 1069502049) (s := 2097313920) (p := 79) (r := 2) (by decide) h213 (fun _ => h190)
  have h215 := split_prime (n := 1069502049) (s := 2097313920) (p := 77) (r := 2) (by decide) h214 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h216 := split_prime (n := 1069502049) (s := 2097313920) (p := 75) (r := 2) (by decide) h215 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h217 := power 14650713 28342080 73 2 3 (by decide +kernel)
  have h218 := split_power (n := 14650713) (s := 28342080) (p := 73) (e := 1) (r := 3) h216 h217
  have h219 := power 1157406327 2267366400 83 1 2 (by decide +kernel)
  have h220 := power 1157406327 2267366400 89 1 2 (by decide +kernel)
  have h221 := power 1157406327 2267366400 97 1 2 (by decide +kernel)
  have h222 := power 1157406327 2267366400 101 1 2 (by decide +kernel)
  have h223 := scan 1157406327 2267366400 103 3 (by decide +kernel)
  have h224 := split_prime (n := 1157406327) (s := 2267366400) (p := 101) (r := 2) (by decide) h223 (fun _ => h222)
  have h225 := split_prime (n := 1157406327) (s := 2267366400) (p := 99) (r := 2) (by decide) h224 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h226 := split_prime (n := 1157406327) (s := 2267366400) (p := 97) (r := 2) (by decide) h225 (fun _ => h221)
  have h227 := split_prime (n := 1157406327) (s := 2267366400) (p := 95) (r := 2) (by decide) h226 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h228 := split_prime (n := 1157406327) (s := 2267366400) (p := 93) (r := 2) (by decide) h227 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h229 := split_prime (n := 1157406327) (s := 2267366400) (p := 91) (r := 2) (by decide) h228 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h230 := split_prime (n := 1157406327) (s := 2267366400) (p := 89) (r := 2) (by decide) h229 (fun _ => h220)
  have h231 := split_prime (n := 1157406327) (s := 2267366400) (p := 87) (r := 2) (by decide) h230 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h232 := split_prime (n := 1157406327) (s := 2267366400) (p := 85) (r := 2) (by decide) h231 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h233 := split_prime (n := 1157406327) (s := 2267366400) (p := 83) (r := 2) (by decide) h232 (fun _ => h219)
  have h234 := split_prime (n := 1157406327) (s := 2267366400) (p := 81) (r := 2) (by decide) h233 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h235 := power 14650713 28342080 79 2 3 (by decide +kernel)
  have h236 := split_power (n := 14650713) (s := 28342080) (p := 79) (e := 1) (r := 3) h234 h235
  have h237 := power 14650713 28342080 83 1 3 (by decide +kernel)
  have h238 := power 14650713 28342080 89 1 3 (by decide +kernel)
  have h239 := scan 14650713 28342080 91 4 (by decide +kernel)
  have h240 := split_prime (n := 14650713) (s := 28342080) (p := 89) (r := 3) (by decide) h239 (fun _ => h238)
  have h241 := split_prime (n := 14650713) (s := 28342080) (p := 87) (r := 3) (by decide) h240 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h242 := split_prime (n := 14650713) (s := 28342080) (p := 85) (r := 3) (by decide) h241 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h243 := split_prime (n := 14650713) (s := 28342080) (p := 83) (r := 3) (by decide) h242 (fun _ => h237)
  have h244 := split_prime (n := 14650713) (s := 28342080) (p := 81) (r := 3) (by decide) h243 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h245 := split_prime (n := 14650713) (s := 28342080) (p := 79) (r := 3) (by decide) h244 (fun _ => h236)
  have h246 := split_prime (n := 14650713) (s := 28342080) (p := 77) (r := 3) (by decide) h245 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h247 := split_prime (n := 14650713) (s := 28342080) (p := 75) (r := 3) (by decide) h246 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h248 := split_prime (n := 14650713) (s := 28342080) (p := 73) (r := 3) (by decide) h247 (fun _ => h218)
  have h249 := split_prime (n := 14650713) (s := 28342080) (p := 71) (r := 3) (by decide) h248 (fun _ => h189)
  have h250 := split_prime (n := 14650713) (s := 28342080) (p := 69) (r := 3) (by decide) h249 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h251 := split_prime (n := 14650713) (s := 28342080) (p := 67) (r := 3) (by decide) h250 (fun _ => h188)
  have h252 := split_prime (n := 14650713) (s := 28342080) (p := 65) (r := 3) (by decide) h251 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h253 := split_prime (n := 14650713) (s := 28342080) (p := 63) (r := 3) (by decide) h252 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h254 := split_prime (n := 14650713) (s := 28342080) (p := 61) (r := 3) (by decide) h253 (fun _ => h143)
  have h255 := split_prime (n := 14650713) (s := 28342080) (p := 59) (r := 3) (by decide) h254 (fun _ => h85)
  have h256 := split_prime (n := 14650713) (s := 28342080) (p := 57) (r := 3) (by decide) h255 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h257 := split_prime (n := 14650713) (s := 28342080) (p := 55) (r := 3) (by decide) h256 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h258 := split_prime (n := 14650713) (s := 28342080) (p := 53) (r := 3) (by decide) h257 (fun _ => h84)
  have h259 := split_prime (n := 14650713) (s := 28342080) (p := 51) (r := 3) (by decide) h258 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h260 := split_prime (n := 14650713) (s := 28342080) (p := 49) (r := 3) (by decide) h259 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h261 := split_prime (n := 14650713) (s := 28342080) (p := 47) (r := 3) (by decide) h260 (fun _ => h83)
  have h262 := split_prime (n := 14650713) (s := 28342080) (p := 45) (r := 3) (by decide) h261 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h263 := split_prime (n := 14650713) (s := 28342080) (p := 43) (r := 3) (by decide) h262 (fun _ => h82)
  have h264 := split_prime (n := 14650713) (s := 28342080) (p := 41) (r := 3) (by decide) h263 (fun _ => h81)
  have h265 := split_prime (n := 14650713) (s := 28342080) (p := 39) (r := 3) (by decide) h264 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h266 := split_prime (n := 14650713) (s := 28342080) (p := 37) (r := 3) (by decide) h265 (fun _ => h80)
  have h267 := split_prime (n := 14650713) (s := 28342080) (p := 35) (r := 3) (by decide) h266 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h268 := split_prime (n := 14650713) (s := 28342080) (p := 33) (r := 3) (by decide) h267 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h269 := split_prime (n := 14650713) (s := 28342080) (p := 31) (r := 3) (by decide) h268 (fun _ => h79)
  have h270 := power 505197 944736 29 2 4 (by decide +kernel)
  have h271 := split_power (n := 505197) (s := 944736) (p := 29) (e := 1) (r := 4) h269 h270
  have h272 := power 15661107 30231552 37 1 3 (by decide +kernel)
  have h273 := power 15661107 30231552 41 1 3 (by decide +kernel)
  have h274 := power 15661107 30231552 43 1 3 (by decide +kernel)
  have h275 := power 736072029 1451114496 71 1 2 (by decide +kernel)
  have h276 := power 736072029 1451114496 73 1 2 (by decide +kernel)
  have h277 := power 736072029 1451114496 79 1 2 (by decide +kernel)
  have h278 := power 736072029 1451114496 83 1 2 (by decide +kernel)
  have h279 := power 736072029 1451114496 89 1 2 (by decide +kernel)
  have h280 := power 736072029 1451114496 97 1 2 (by decide +kernel)
  have h281 := power 736072029 1451114496 101 1 2 (by decide +kernel)
  have h282 := scan 736072029 1451114496 103 3 (by decide +kernel)
  have h283 := split_prime (n := 736072029) (s := 1451114496) (p := 101) (r := 2) (by decide) h282 (fun _ => h281)
  have h284 := split_prime (n := 736072029) (s := 1451114496) (p := 99) (r := 2) (by decide) h283 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h285 := split_prime (n := 736072029) (s := 1451114496) (p := 97) (r := 2) (by decide) h284 (fun _ => h280)
  have h286 := split_prime (n := 736072029) (s := 1451114496) (p := 95) (r := 2) (by decide) h285 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h287 := split_prime (n := 736072029) (s := 1451114496) (p := 93) (r := 2) (by decide) h286 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h288 := split_prime (n := 736072029) (s := 1451114496) (p := 91) (r := 2) (by decide) h287 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h289 := split_prime (n := 736072029) (s := 1451114496) (p := 89) (r := 2) (by decide) h288 (fun _ => h279)
  have h290 := split_prime (n := 736072029) (s := 1451114496) (p := 87) (r := 2) (by decide) h289 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h291 := split_prime (n := 736072029) (s := 1451114496) (p := 85) (r := 2) (by decide) h290 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h292 := split_prime (n := 736072029) (s := 1451114496) (p := 83) (r := 2) (by decide) h291 (fun _ => h278)
  have h293 := split_prime (n := 736072029) (s := 1451114496) (p := 81) (r := 2) (by decide) h292 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h294 := split_prime (n := 736072029) (s := 1451114496) (p := 79) (r := 2) (by decide) h293 (fun _ => h277)
  have h295 := split_prime (n := 736072029) (s := 1451114496) (p := 77) (r := 2) (by decide) h294 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h296 := split_prime (n := 736072029) (s := 1451114496) (p := 75) (r := 2) (by decide) h295 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h297 := split_prime (n := 736072029) (s := 1451114496) (p := 73) (r := 2) (by decide) h296 (fun _ => h276)
  have h298 := split_prime (n := 736072029) (s := 1451114496) (p := 71) (r := 2) (by decide) h297 (fun _ => h275)
  have h299 := split_jump (n := 736072029) (s := 1451114496) (p := 49) (B := 69) (r := 2) (by decide) (by decide) h298
  have h300 := power 15661107 30231552 47 2 3 (by decide +kernel)
  have h301 := split_power (n := 15661107) (s := 30231552) (p := 47) (e := 1) (r := 3) h299 h300
  have h302 := power 15661107 30231552 53 1 3 (by decide +kernel)
  have h303 := power 924005313 1813893120 61 1 2 (by decide +kernel)
  have h304 := power 924005313 1813893120 67 1 2 (by decide +kernel)
  have h305 := power 924005313 1813893120 71 1 2 (by decide +kernel)
  have h306 := power 924005313 1813893120 73 1 2 (by decide +kernel)
  have h307 := power 924005313 1813893120 79 1 2 (by decide +kernel)
  have h308 := power 924005313 1813893120 83 1 2 (by decide +kernel)
  have h309 := power 924005313 1813893120 89 1 2 (by decide +kernel)
  have h310 := power 924005313 1813893120 97 1 2 (by decide +kernel)
  have h311 := power 924005313 1813893120 101 1 2 (by decide +kernel)
  have h312 := power 924005313 1813893120 103 1 2 (by decide +kernel)
  have h313 := power 924005313 1813893120 107 1 2 (by decide +kernel)
  have h314 := power 924005313 1813893120 109 1 2 (by decide +kernel)
  have h315 := power 924005313 1813893120 113 1 2 (by decide +kernel)
  have h316 := power 924005313 1813893120 127 1 2 (by decide +kernel)
  have h317 := scan 924005313 1813893120 129 3 (by decide +kernel)
  have h318 := split_prime (n := 924005313) (s := 1813893120) (p := 127) (r := 2) (by decide) h317 (fun _ => h316)
  have h319 := split_prime (n := 924005313) (s := 1813893120) (p := 125) (r := 2) (by decide) h318 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h320 := split_prime (n := 924005313) (s := 1813893120) (p := 123) (r := 2) (by decide) h319 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h321 := split_prime (n := 924005313) (s := 1813893120) (p := 121) (r := 2) (by decide) h320 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h322 := split_prime (n := 924005313) (s := 1813893120) (p := 119) (r := 2) (by decide) h321 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h323 := split_prime (n := 924005313) (s := 1813893120) (p := 117) (r := 2) (by decide) h322 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h324 := split_prime (n := 924005313) (s := 1813893120) (p := 115) (r := 2) (by decide) h323 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h325 := split_prime (n := 924005313) (s := 1813893120) (p := 113) (r := 2) (by decide) h324 (fun _ => h315)
  have h326 := split_prime (n := 924005313) (s := 1813893120) (p := 111) (r := 2) (by decide) h325 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h327 := split_prime (n := 924005313) (s := 1813893120) (p := 109) (r := 2) (by decide) h326 (fun _ => h314)
  have h328 := split_prime (n := 924005313) (s := 1813893120) (p := 107) (r := 2) (by decide) h327 (fun _ => h313)
  have h329 := split_prime (n := 924005313) (s := 1813893120) (p := 105) (r := 2) (by decide) h328 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h330 := split_prime (n := 924005313) (s := 1813893120) (p := 103) (r := 2) (by decide) h329 (fun _ => h312)
  have h331 := split_prime (n := 924005313) (s := 1813893120) (p := 101) (r := 2) (by decide) h330 (fun _ => h311)
  have h332 := split_prime (n := 924005313) (s := 1813893120) (p := 99) (r := 2) (by decide) h331 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h333 := split_prime (n := 924005313) (s := 1813893120) (p := 97) (r := 2) (by decide) h332 (fun _ => h310)
  have h334 := split_prime (n := 924005313) (s := 1813893120) (p := 95) (r := 2) (by decide) h333 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h335 := split_prime (n := 924005313) (s := 1813893120) (p := 93) (r := 2) (by decide) h334 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h336 := split_prime (n := 924005313) (s := 1813893120) (p := 91) (r := 2) (by decide) h335 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h337 := split_prime (n := 924005313) (s := 1813893120) (p := 89) (r := 2) (by decide) h336 (fun _ => h309)
  have h338 := split_prime (n := 924005313) (s := 1813893120) (p := 87) (r := 2) (by decide) h337 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h339 := split_prime (n := 924005313) (s := 1813893120) (p := 85) (r := 2) (by decide) h338 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h340 := split_prime (n := 924005313) (s := 1813893120) (p := 83) (r := 2) (by decide) h339 (fun _ => h308)
  have h341 := split_prime (n := 924005313) (s := 1813893120) (p := 81) (r := 2) (by decide) h340 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h342 := split_prime (n := 924005313) (s := 1813893120) (p := 79) (r := 2) (by decide) h341 (fun _ => h307)
  have h343 := split_prime (n := 924005313) (s := 1813893120) (p := 77) (r := 2) (by decide) h342 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h344 := split_prime (n := 924005313) (s := 1813893120) (p := 75) (r := 2) (by decide) h343 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h345 := split_prime (n := 924005313) (s := 1813893120) (p := 73) (r := 2) (by decide) h344 (fun _ => h306)
  have h346 := split_prime (n := 924005313) (s := 1813893120) (p := 71) (r := 2) (by decide) h345 (fun _ => h305)
  have h347 := split_prime (n := 924005313) (s := 1813893120) (p := 69) (r := 2) (by decide) h346 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h348 := split_prime (n := 924005313) (s := 1813893120) (p := 67) (r := 2) (by decide) h347 (fun _ => h304)
  have h349 := split_prime (n := 924005313) (s := 1813893120) (p := 65) (r := 2) (by decide) h348 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h350 := split_prime (n := 924005313) (s := 1813893120) (p := 63) (r := 2) (by decide) h349 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h351 := split_prime (n := 924005313) (s := 1813893120) (p := 61) (r := 2) (by decide) h350 (fun _ => h303)
  have h352 := power 15661107 30231552 59 2 3 (by decide +kernel)
  have h353 := split_power (n := 15661107) (s := 30231552) (p := 59) (e := 1) (r := 3) h351 h352
  have h354 := power 15661107 30231552 61 1 3 (by decide +kernel)
  have h355 := power 1049294169 2055745536 71 1 2 (by decide +kernel)
  have h356 := power 1049294169 2055745536 73 1 2 (by decide +kernel)
  have h357 := power 1049294169 2055745536 79 1 2 (by decide +kernel)
  have h358 := power 1049294169 2055745536 83 1 2 (by decide +kernel)
  have h359 := power 1049294169 2055745536 89 1 2 (by decide +kernel)
  have h360 := power 1049294169 2055745536 97 1 2 (by decide +kernel)
  have h361 := power 1049294169 2055745536 101 1 2 (by decide +kernel)
  have h362 := power 1049294169 2055745536 103 1 2 (by decide +kernel)
  have h363 := power 1049294169 2055745536 107 1 2 (by decide +kernel)
  have h364 := power 1049294169 2055745536 109 1 2 (by decide +kernel)
  have h365 := power 1049294169 2055745536 113 1 2 (by decide +kernel)
  have h366 := scan 1049294169 2055745536 115 3 (by decide +kernel)
  have h367 := split_prime (n := 1049294169) (s := 2055745536) (p := 113) (r := 2) (by decide) h366 (fun _ => h365)
  have h368 := split_prime (n := 1049294169) (s := 2055745536) (p := 111) (r := 2) (by decide) h367 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h369 := split_prime (n := 1049294169) (s := 2055745536) (p := 109) (r := 2) (by decide) h368 (fun _ => h364)
  have h370 := split_prime (n := 1049294169) (s := 2055745536) (p := 107) (r := 2) (by decide) h369 (fun _ => h363)
  have h371 := split_prime (n := 1049294169) (s := 2055745536) (p := 105) (r := 2) (by decide) h370 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h372 := split_prime (n := 1049294169) (s := 2055745536) (p := 103) (r := 2) (by decide) h371 (fun _ => h362)
  have h373 := split_prime (n := 1049294169) (s := 2055745536) (p := 101) (r := 2) (by decide) h372 (fun _ => h361)
  have h374 := split_prime (n := 1049294169) (s := 2055745536) (p := 99) (r := 2) (by decide) h373 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h375 := split_prime (n := 1049294169) (s := 2055745536) (p := 97) (r := 2) (by decide) h374 (fun _ => h360)
  have h376 := split_prime (n := 1049294169) (s := 2055745536) (p := 95) (r := 2) (by decide) h375 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h377 := split_prime (n := 1049294169) (s := 2055745536) (p := 93) (r := 2) (by decide) h376 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h378 := split_prime (n := 1049294169) (s := 2055745536) (p := 91) (r := 2) (by decide) h377 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h379 := split_prime (n := 1049294169) (s := 2055745536) (p := 89) (r := 2) (by decide) h378 (fun _ => h359)
  have h380 := split_prime (n := 1049294169) (s := 2055745536) (p := 87) (r := 2) (by decide) h379 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h381 := split_prime (n := 1049294169) (s := 2055745536) (p := 85) (r := 2) (by decide) h380 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h382 := split_prime (n := 1049294169) (s := 2055745536) (p := 83) (r := 2) (by decide) h381 (fun _ => h358)
  have h383 := split_prime (n := 1049294169) (s := 2055745536) (p := 81) (r := 2) (by decide) h382 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h384 := split_prime (n := 1049294169) (s := 2055745536) (p := 79) (r := 2) (by decide) h383 (fun _ => h357)
  have h385 := split_prime (n := 1049294169) (s := 2055745536) (p := 77) (r := 2) (by decide) h384 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h386 := split_prime (n := 1049294169) (s := 2055745536) (p := 75) (r := 2) (by decide) h385 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h387 := split_prime (n := 1049294169) (s := 2055745536) (p := 73) (r := 2) (by decide) h386 (fun _ => h356)
  have h388 := split_prime (n := 1049294169) (s := 2055745536) (p := 71) (r := 2) (by decide) h387 (fun _ => h355)
  have h389 := split_prime (n := 1049294169) (s := 2055745536) (p := 69) (r := 2) (by decide) h388 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h390 := power 15661107 30231552 67 2 3 (by decide +kernel)
  have h391 := split_power (n := 15661107) (s := 30231552) (p := 67) (e := 1) (r := 3) h389 h390
  have h392 := power 1111938597 2176671744 73 1 2 (by decide +kernel)
  have h393 := scan 1111938597 2176671744 75 3 (by decide +kernel)
  have h394 := split_prime (n := 1111938597) (s := 2176671744) (p := 73) (r := 2) (by decide) h393 (fun _ => h392)
  have h395 := power 15661107 30231552 71 2 3 (by decide +kernel)
  have h396 := split_power (n := 15661107) (s := 30231552) (p := 71) (e := 1) (r := 3) h394 h395
  have h397 := power 1143260811 2237134848 79 1 2 (by decide +kernel)
  have h398 := power 1143260811 2237134848 83 1 2 (by decide +kernel)
  have h399 := power 1143260811 2237134848 89 1 2 (by decide +kernel)
  have h400 := power 1143260811 2237134848 97 1 2 (by decide +kernel)
  have h401 := power 1143260811 2237134848 101 1 2 (by decide +kernel)
  have h402 := power 1143260811 2237134848 103 1 2 (by decide +kernel)
  have h403 := scan 1143260811 2237134848 105 3 (by decide +kernel)
  have h404 := split_prime (n := 1143260811) (s := 2237134848) (p := 103) (r := 2) (by decide) h403 (fun _ => h402)
  have h405 := split_prime (n := 1143260811) (s := 2237134848) (p := 101) (r := 2) (by decide) h404 (fun _ => h401)
  have h406 := split_prime (n := 1143260811) (s := 2237134848) (p := 99) (r := 2) (by decide) h405 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h407 := split_prime (n := 1143260811) (s := 2237134848) (p := 97) (r := 2) (by decide) h406 (fun _ => h400)
  have h408 := split_prime (n := 1143260811) (s := 2237134848) (p := 95) (r := 2) (by decide) h407 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h409 := split_prime (n := 1143260811) (s := 2237134848) (p := 93) (r := 2) (by decide) h408 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h410 := split_prime (n := 1143260811) (s := 2237134848) (p := 91) (r := 2) (by decide) h409 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h411 := split_prime (n := 1143260811) (s := 2237134848) (p := 89) (r := 2) (by decide) h410 (fun _ => h399)
  have h412 := split_prime (n := 1143260811) (s := 2237134848) (p := 87) (r := 2) (by decide) h411 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h413 := split_prime (n := 1143260811) (s := 2237134848) (p := 85) (r := 2) (by decide) h412 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h414 := split_prime (n := 1143260811) (s := 2237134848) (p := 83) (r := 2) (by decide) h413 (fun _ => h398)
  have h415 := split_prime (n := 1143260811) (s := 2237134848) (p := 81) (r := 2) (by decide) h414 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h416 := split_prime (n := 1143260811) (s := 2237134848) (p := 79) (r := 2) (by decide) h415 (fun _ => h397)
  have h417 := split_prime (n := 1143260811) (s := 2237134848) (p := 77) (r := 2) (by decide) h416 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h418 := split_prime (n := 1143260811) (s := 2237134848) (p := 75) (r := 2) (by decide) h417 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h419 := power 15661107 30231552 73 2 3 (by decide +kernel)
  have h420 := split_power (n := 15661107) (s := 30231552) (p := 73) (e := 1) (r := 3) h418 h419
  have h421 := power 1237227453 2418524160 83 1 2 (by decide +kernel)
  have h422 := power 1237227453 2418524160 89 1 2 (by decide +kernel)
  have h423 := power 1237227453 2418524160 97 1 2 (by decide +kernel)
  have h424 := power 1237227453 2418524160 101 1 2 (by decide +kernel)
  have h425 := scan 1237227453 2418524160 103 3 (by decide +kernel)
  have h426 := split_prime (n := 1237227453) (s := 2418524160) (p := 101) (r := 2) (by decide) h425 (fun _ => h424)
  have h427 := split_prime (n := 1237227453) (s := 2418524160) (p := 99) (r := 2) (by decide) h426 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h428 := split_prime (n := 1237227453) (s := 2418524160) (p := 97) (r := 2) (by decide) h427 (fun _ => h423)
  have h429 := split_prime (n := 1237227453) (s := 2418524160) (p := 95) (r := 2) (by decide) h428 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h430 := split_prime (n := 1237227453) (s := 2418524160) (p := 93) (r := 2) (by decide) h429 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h431 := split_prime (n := 1237227453) (s := 2418524160) (p := 91) (r := 2) (by decide) h430 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h432 := split_prime (n := 1237227453) (s := 2418524160) (p := 89) (r := 2) (by decide) h431 (fun _ => h422)
  have h433 := split_prime (n := 1237227453) (s := 2418524160) (p := 87) (r := 2) (by decide) h432 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h434 := split_prime (n := 1237227453) (s := 2418524160) (p := 85) (r := 2) (by decide) h433 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h435 := split_prime (n := 1237227453) (s := 2418524160) (p := 83) (r := 2) (by decide) h434 (fun _ => h421)
  have h436 := split_prime (n := 1237227453) (s := 2418524160) (p := 81) (r := 2) (by decide) h435 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h437 := power 15661107 30231552 79 2 3 (by decide +kernel)
  have h438 := split_power (n := 15661107) (s := 30231552) (p := 79) (e := 1) (r := 3) h436 h437
  have h439 := power 15661107 30231552 83 1 3 (by decide +kernel)
  have h440 := power 15661107 30231552 89 1 3 (by decide +kernel)
  have h441 := scan 15661107 30231552 91 4 (by decide +kernel)
  have h442 := split_prime (n := 15661107) (s := 30231552) (p := 89) (r := 3) (by decide) h441 (fun _ => h440)
  have h443 := split_prime (n := 15661107) (s := 30231552) (p := 87) (r := 3) (by decide) h442 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h444 := split_prime (n := 15661107) (s := 30231552) (p := 85) (r := 3) (by decide) h443 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h445 := split_prime (n := 15661107) (s := 30231552) (p := 83) (r := 3) (by decide) h444 (fun _ => h439)
  have h446 := split_prime (n := 15661107) (s := 30231552) (p := 81) (r := 3) (by decide) h445 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h447 := split_prime (n := 15661107) (s := 30231552) (p := 79) (r := 3) (by decide) h446 (fun _ => h438)
  have h448 := split_prime (n := 15661107) (s := 30231552) (p := 77) (r := 3) (by decide) h447 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h449 := split_prime (n := 15661107) (s := 30231552) (p := 75) (r := 3) (by decide) h448 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h450 := split_prime (n := 15661107) (s := 30231552) (p := 73) (r := 3) (by decide) h449 (fun _ => h420)
  have h451 := split_prime (n := 15661107) (s := 30231552) (p := 71) (r := 3) (by decide) h450 (fun _ => h396)
  have h452 := split_prime (n := 15661107) (s := 30231552) (p := 69) (r := 3) (by decide) h451 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h453 := split_prime (n := 15661107) (s := 30231552) (p := 67) (r := 3) (by decide) h452 (fun _ => h391)
  have h454 := split_prime (n := 15661107) (s := 30231552) (p := 65) (r := 3) (by decide) h453 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h455 := split_prime (n := 15661107) (s := 30231552) (p := 63) (r := 3) (by decide) h454 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h456 := split_prime (n := 15661107) (s := 30231552) (p := 61) (r := 3) (by decide) h455 (fun _ => h354)
  have h457 := split_prime (n := 15661107) (s := 30231552) (p := 59) (r := 3) (by decide) h456 (fun _ => h353)
  have h458 := split_prime (n := 15661107) (s := 30231552) (p := 57) (r := 3) (by decide) h457 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h459 := split_prime (n := 15661107) (s := 30231552) (p := 55) (r := 3) (by decide) h458 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h460 := split_prime (n := 15661107) (s := 30231552) (p := 53) (r := 3) (by decide) h459 (fun _ => h302)
  have h461 := split_prime (n := 15661107) (s := 30231552) (p := 51) (r := 3) (by decide) h460 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h462 := split_prime (n := 15661107) (s := 30231552) (p := 49) (r := 3) (by decide) h461 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h463 := split_prime (n := 15661107) (s := 30231552) (p := 47) (r := 3) (by decide) h462 (fun _ => h301)
  have h464 := split_prime (n := 15661107) (s := 30231552) (p := 45) (r := 3) (by decide) h463 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h465 := split_prime (n := 15661107) (s := 30231552) (p := 43) (r := 3) (by decide) h464 (fun _ => h274)
  have h466 := split_prime (n := 15661107) (s := 30231552) (p := 41) (r := 3) (by decide) h465 (fun _ => h273)
  have h467 := split_prime (n := 15661107) (s := 30231552) (p := 39) (r := 3) (by decide) h466 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h468 := split_prime (n := 15661107) (s := 30231552) (p := 37) (r := 3) (by decide) h467 (fun _ => h272)
  have h469 := split_prime (n := 15661107) (s := 30231552) (p := 35) (r := 3) (by decide) h468 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h470 := split_prime (n := 15661107) (s := 30231552) (p := 33) (r := 3) (by decide) h469 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h471 := power 505197 944736 31 2 4 (by decide +kernel)
  have h472 := split_power (n := 505197) (s := 944736) (p := 31) (e := 1) (r := 4) h470 h471
  have h473 := power 18692289 35899968 41 1 3 (by decide +kernel)
  have h474 := power 803768427 1579598592 59 1 2 (by decide +kernel)
  have h475 := power 803768427 1579598592 61 1 2 (by decide +kernel)
  have h476 := power 803768427 1579598592 67 1 2 (by decide +kernel)
  have h477 := power 803768427 1579598592 71 1 2 (by decide +kernel)
  have h478 := power 803768427 1579598592 73 1 2 (by decide +kernel)
  have h479 := power 803768427 1579598592 79 1 2 (by decide +kernel)
  have h480 := power 803768427 1579598592 83 1 2 (by decide +kernel)
  have h481 := power 803768427 1579598592 89 1 2 (by decide +kernel)
  have h482 := power 803768427 1579598592 97 1 2 (by decide +kernel)
  have h483 := power 803768427 1579598592 101 1 2 (by decide +kernel)
  have h484 := power 803768427 1579598592 103 1 2 (by decide +kernel)
  have h485 := power 803768427 1579598592 107 1 2 (by decide +kernel)
  have h486 := power 803768427 1579598592 109 1 2 (by decide +kernel)
  have h487 := power 803768427 1579598592 113 1 2 (by decide +kernel)
  have h488 := power 803768427 1579598592 127 1 2 (by decide +kernel)
  have h489 := scan 803768427 1579598592 129 3 (by decide +kernel)
  have h490 := split_prime (n := 803768427) (s := 1579598592) (p := 127) (r := 2) (by decide) h489 (fun _ => h488)
  have h491 := split_prime (n := 803768427) (s := 1579598592) (p := 125) (r := 2) (by decide) h490 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h492 := split_prime (n := 803768427) (s := 1579598592) (p := 123) (r := 2) (by decide) h491 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h493 := split_prime (n := 803768427) (s := 1579598592) (p := 121) (r := 2) (by decide) h492 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h494 := split_prime (n := 803768427) (s := 1579598592) (p := 119) (r := 2) (by decide) h493 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h495 := split_prime (n := 803768427) (s := 1579598592) (p := 117) (r := 2) (by decide) h494 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h496 := split_prime (n := 803768427) (s := 1579598592) (p := 115) (r := 2) (by decide) h495 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h497 := split_prime (n := 803768427) (s := 1579598592) (p := 113) (r := 2) (by decide) h496 (fun _ => h487)
  have h498 := split_prime (n := 803768427) (s := 1579598592) (p := 111) (r := 2) (by decide) h497 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h499 := split_prime (n := 803768427) (s := 1579598592) (p := 109) (r := 2) (by decide) h498 (fun _ => h486)
  have h500 := split_prime (n := 803768427) (s := 1579598592) (p := 107) (r := 2) (by decide) h499 (fun _ => h485)
  have h501 := split_prime (n := 803768427) (s := 1579598592) (p := 105) (r := 2) (by decide) h500 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h502 := split_prime (n := 803768427) (s := 1579598592) (p := 103) (r := 2) (by decide) h501 (fun _ => h484)
  have h503 := split_prime (n := 803768427) (s := 1579598592) (p := 101) (r := 2) (by decide) h502 (fun _ => h483)
  have h504 := split_prime (n := 803768427) (s := 1579598592) (p := 99) (r := 2) (by decide) h503 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h505 := split_prime (n := 803768427) (s := 1579598592) (p := 97) (r := 2) (by decide) h504 (fun _ => h482)
  have h506 := split_prime (n := 803768427) (s := 1579598592) (p := 95) (r := 2) (by decide) h505 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h507 := split_prime (n := 803768427) (s := 1579598592) (p := 93) (r := 2) (by decide) h506 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h508 := split_prime (n := 803768427) (s := 1579598592) (p := 91) (r := 2) (by decide) h507 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h509 := split_prime (n := 803768427) (s := 1579598592) (p := 89) (r := 2) (by decide) h508 (fun _ => h481)
  have h510 := split_prime (n := 803768427) (s := 1579598592) (p := 87) (r := 2) (by decide) h509 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h511 := split_prime (n := 803768427) (s := 1579598592) (p := 85) (r := 2) (by decide) h510 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h512 := split_prime (n := 803768427) (s := 1579598592) (p := 83) (r := 2) (by decide) h511 (fun _ => h480)
  have h513 := split_prime (n := 803768427) (s := 1579598592) (p := 81) (r := 2) (by decide) h512 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h514 := split_prime (n := 803768427) (s := 1579598592) (p := 79) (r := 2) (by decide) h513 (fun _ => h479)
  have h515 := split_prime (n := 803768427) (s := 1579598592) (p := 77) (r := 2) (by decide) h514 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h516 := split_prime (n := 803768427) (s := 1579598592) (p := 75) (r := 2) (by decide) h515 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h517 := split_prime (n := 803768427) (s := 1579598592) (p := 73) (r := 2) (by decide) h516 (fun _ => h478)
  have h518 := split_prime (n := 803768427) (s := 1579598592) (p := 71) (r := 2) (by decide) h517 (fun _ => h477)
  have h519 := split_prime (n := 803768427) (s := 1579598592) (p := 69) (r := 2) (by decide) h518 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h520 := split_prime (n := 803768427) (s := 1579598592) (p := 67) (r := 2) (by decide) h519 (fun _ => h476)
  have h521 := split_prime (n := 803768427) (s := 1579598592) (p := 65) (r := 2) (by decide) h520 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h522 := split_prime (n := 803768427) (s := 1579598592) (p := 63) (r := 2) (by decide) h521 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h523 := split_prime (n := 803768427) (s := 1579598592) (p := 61) (r := 2) (by decide) h522 (fun _ => h475)
  have h524 := split_prime (n := 803768427) (s := 1579598592) (p := 59) (r := 2) (by decide) h523 (fun _ => h474)
  have h525 := split_prime (n := 803768427) (s := 1579598592) (p := 57) (r := 2) (by decide) h524 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h526 := split_jump (n := 803768427) (s := 1579598592) (p := 45) (B := 55) (r := 2) (by decide) (by decide) h525
  have h527 := power 18692289 35899968 43 2 3 (by decide +kernel)
  have h528 := split_power (n := 18692289) (s := 35899968) (p := 43) (e := 1) (r := 3) h526 h527
  have h529 := power 878537583 1723198464 53 1 2 (by decide +kernel)
  have h530 := power 878537583 1723198464 59 1 2 (by decide +kernel)
  have h531 := power 878537583 1723198464 61 1 2 (by decide +kernel)
  have h532 := power 878537583 1723198464 67 1 2 (by decide +kernel)
  have h533 := power 878537583 1723198464 71 1 2 (by decide +kernel)
  have h534 := power 878537583 1723198464 73 1 2 (by decide +kernel)
  have h535 := power 878537583 1723198464 79 1 2 (by decide +kernel)
  have h536 := power 878537583 1723198464 83 1 2 (by decide +kernel)
  have h537 := power 878537583 1723198464 89 1 2 (by decide +kernel)
  have h538 := power 878537583 1723198464 97 1 2 (by decide +kernel)
  have h539 := power 878537583 1723198464 101 1 2 (by decide +kernel)
  have h540 := power 878537583 1723198464 103 1 2 (by decide +kernel)
  have h541 := power 878537583 1723198464 107 1 2 (by decide +kernel)
  have h542 := power 878537583 1723198464 109 1 2 (by decide +kernel)
  have h543 := power 878537583 1723198464 113 1 2 (by decide +kernel)
  have h544 := scan 878537583 1723198464 115 3 (by decide +kernel)
  have h545 := split_prime (n := 878537583) (s := 1723198464) (p := 113) (r := 2) (by decide) h544 (fun _ => h543)
  have h546 := split_prime (n := 878537583) (s := 1723198464) (p := 111) (r := 2) (by decide) h545 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h547 := split_prime (n := 878537583) (s := 1723198464) (p := 109) (r := 2) (by decide) h546 (fun _ => h542)
  have h548 := split_prime (n := 878537583) (s := 1723198464) (p := 107) (r := 2) (by decide) h547 (fun _ => h541)
  have h549 := split_prime (n := 878537583) (s := 1723198464) (p := 105) (r := 2) (by decide) h548 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h550 := split_prime (n := 878537583) (s := 1723198464) (p := 103) (r := 2) (by decide) h549 (fun _ => h540)
  have h551 := split_prime (n := 878537583) (s := 1723198464) (p := 101) (r := 2) (by decide) h550 (fun _ => h539)
  have h552 := split_prime (n := 878537583) (s := 1723198464) (p := 99) (r := 2) (by decide) h551 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h553 := split_prime (n := 878537583) (s := 1723198464) (p := 97) (r := 2) (by decide) h552 (fun _ => h538)
  have h554 := split_prime (n := 878537583) (s := 1723198464) (p := 95) (r := 2) (by decide) h553 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h555 := split_prime (n := 878537583) (s := 1723198464) (p := 93) (r := 2) (by decide) h554 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h556 := split_prime (n := 878537583) (s := 1723198464) (p := 91) (r := 2) (by decide) h555 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h557 := split_prime (n := 878537583) (s := 1723198464) (p := 89) (r := 2) (by decide) h556 (fun _ => h537)
  have h558 := split_prime (n := 878537583) (s := 1723198464) (p := 87) (r := 2) (by decide) h557 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h559 := split_prime (n := 878537583) (s := 1723198464) (p := 85) (r := 2) (by decide) h558 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h560 := split_prime (n := 878537583) (s := 1723198464) (p := 83) (r := 2) (by decide) h559 (fun _ => h536)
  have h561 := split_prime (n := 878537583) (s := 1723198464) (p := 81) (r := 2) (by decide) h560 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h562 := split_prime (n := 878537583) (s := 1723198464) (p := 79) (r := 2) (by decide) h561 (fun _ => h535)
  have h563 := split_prime (n := 878537583) (s := 1723198464) (p := 77) (r := 2) (by decide) h562 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h564 := split_prime (n := 878537583) (s := 1723198464) (p := 75) (r := 2) (by decide) h563 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h565 := split_prime (n := 878537583) (s := 1723198464) (p := 73) (r := 2) (by decide) h564 (fun _ => h534)
  have h566 := split_prime (n := 878537583) (s := 1723198464) (p := 71) (r := 2) (by decide) h565 (fun _ => h533)
  have h567 := split_prime (n := 878537583) (s := 1723198464) (p := 69) (r := 2) (by decide) h566 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h568 := split_prime (n := 878537583) (s := 1723198464) (p := 67) (r := 2) (by decide) h567 (fun _ => h532)
  have h569 := split_prime (n := 878537583) (s := 1723198464) (p := 65) (r := 2) (by decide) h568 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h570 := split_prime (n := 878537583) (s := 1723198464) (p := 63) (r := 2) (by decide) h569 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h571 := split_prime (n := 878537583) (s := 1723198464) (p := 61) (r := 2) (by decide) h570 (fun _ => h531)
  have h572 := split_prime (n := 878537583) (s := 1723198464) (p := 59) (r := 2) (by decide) h571 (fun _ => h530)
  have h573 := split_prime (n := 878537583) (s := 1723198464) (p := 57) (r := 2) (by decide) h572 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h574 := split_prime (n := 878537583) (s := 1723198464) (p := 55) (r := 2) (by decide) h573 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h575 := split_prime (n := 878537583) (s := 1723198464) (p := 53) (r := 2) (by decide) h574 (fun _ => h529)
  have h576 := split_prime (n := 878537583) (s := 1723198464) (p := 51) (r := 2) (by decide) h575 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h577 := split_jump (n := 878537583) (s := 1723198464) (p := 49) (B := 49) (r := 2) (by decide) (by decide) h576
  have h578 := power 18692289 35899968 47 2 3 (by decide +kernel)
  have h579 := split_power (n := 18692289) (s := 35899968) (p := 47) (e := 1) (r := 3) h577 h578
  have h580 := power 18692289 35899968 53 1 3 (by decide +kernel)
  have h581 := power 1102845051 2153998080 61 1 2 (by decide +kernel)
  have h582 := power 1102845051 2153998080 67 1 2 (by decide +kernel)
  have h583 := power 1102845051 2153998080 71 1 2 (by decide +kernel)
  have h584 := power 1102845051 2153998080 73 1 2 (by decide +kernel)
  have h585 := power 1102845051 2153998080 79 1 2 (by decide +kernel)
  have h586 := scan 1102845051 2153998080 81 3 (by decide +kernel)
  have h587 := split_prime (n := 1102845051) (s := 2153998080) (p := 79) (r := 2) (by decide) h586 (fun _ => h585)
  have h588 := split_prime (n := 1102845051) (s := 2153998080) (p := 77) (r := 2) (by decide) h587 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h589 := split_prime (n := 1102845051) (s := 2153998080) (p := 75) (r := 2) (by decide) h588 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h590 := split_prime (n := 1102845051) (s := 2153998080) (p := 73) (r := 2) (by decide) h589 (fun _ => h584)
  have h591 := split_prime (n := 1102845051) (s := 2153998080) (p := 71) (r := 2) (by decide) h590 (fun _ => h583)
  have h592 := split_prime (n := 1102845051) (s := 2153998080) (p := 69) (r := 2) (by decide) h591 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h593 := split_prime (n := 1102845051) (s := 2153998080) (p := 67) (r := 2) (by decide) h592 (fun _ => h582)
  have h594 := split_prime (n := 1102845051) (s := 2153998080) (p := 65) (r := 2) (by decide) h593 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h595 := split_prime (n := 1102845051) (s := 2153998080) (p := 63) (r := 2) (by decide) h594 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h596 := split_prime (n := 1102845051) (s := 2153998080) (p := 61) (r := 2) (by decide) h595 (fun _ => h581)
  have h597 := power 18692289 35899968 59 2 3 (by decide +kernel)
  have h598 := split_power (n := 18692289) (s := 35899968) (p := 59) (e := 1) (r := 3) h596 h597
  have h599 := power 1140229629 2225798016 67 1 2 (by decide +kernel)
  have h600 := power 1140229629 2225798016 71 1 2 (by decide +kernel)
  have h601 := power 1140229629 2225798016 73 1 2 (by decide +kernel)
  have h602 := power 1140229629 2225798016 79 1 2 (by decide +kernel)
  have h603 := power 1140229629 2225798016 83 1 2 (by decide +kernel)
  have h604 := power 1140229629 2225798016 89 1 2 (by decide +kernel)
  have h605 := scan 1140229629 2225798016 91 3 (by decide +kernel)
  have h606 := split_prime (n := 1140229629) (s := 2225798016) (p := 89) (r := 2) (by decide) h605 (fun _ => h604)
  have h607 := split_prime (n := 1140229629) (s := 2225798016) (p := 87) (r := 2) (by decide) h606 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h608 := split_prime (n := 1140229629) (s := 2225798016) (p := 85) (r := 2) (by decide) h607 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h609 := split_prime (n := 1140229629) (s := 2225798016) (p := 83) (r := 2) (by decide) h608 (fun _ => h603)
  have h610 := split_prime (n := 1140229629) (s := 2225798016) (p := 81) (r := 2) (by decide) h609 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h611 := split_prime (n := 1140229629) (s := 2225798016) (p := 79) (r := 2) (by decide) h610 (fun _ => h602)
  have h612 := split_prime (n := 1140229629) (s := 2225798016) (p := 77) (r := 2) (by decide) h611 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h613 := split_prime (n := 1140229629) (s := 2225798016) (p := 75) (r := 2) (by decide) h612 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h614 := split_prime (n := 1140229629) (s := 2225798016) (p := 73) (r := 2) (by decide) h613 (fun _ => h601)
  have h615 := split_prime (n := 1140229629) (s := 2225798016) (p := 71) (r := 2) (by decide) h614 (fun _ => h600)
  have h616 := split_prime (n := 1140229629) (s := 2225798016) (p := 69) (r := 2) (by decide) h615 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h617 := split_prime (n := 1140229629) (s := 2225798016) (p := 67) (r := 2) (by decide) h616 (fun _ => h599)
  have h618 := split_prime (n := 1140229629) (s := 2225798016) (p := 65) (r := 2) (by decide) h617 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h619 := split_prime (n := 1140229629) (s := 2225798016) (p := 63) (r := 2) (by decide) h618 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h620 := power 18692289 35899968 61 2 3 (by decide +kernel)
  have h621 := split_power (n := 18692289) (s := 35899968) (p := 61) (e := 1) (r := 3) h619 h620
  have h622 := power 1252383363 2441197824 71 1 2 (by decide +kernel)
  have h623 := power 1252383363 2441197824 73 1 2 (by decide +kernel)
  have h624 := power 1252383363 2441197824 79 1 2 (by decide +kernel)
  have h625 := scan 1252383363 2441197824 81 3 (by decide +kernel)
  have h626 := split_prime (n := 1252383363) (s := 2441197824) (p := 79) (r := 2) (by decide) h625 (fun _ => h624)
  have h627 := split_prime (n := 1252383363) (s := 2441197824) (p := 77) (r := 2) (by decide) h626 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h628 := split_prime (n := 1252383363) (s := 2441197824) (p := 75) (r := 2) (by decide) h627 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h629 := split_prime (n := 1252383363) (s := 2441197824) (p := 73) (r := 2) (by decide) h628 (fun _ => h623)
  have h630 := split_prime (n := 1252383363) (s := 2441197824) (p := 71) (r := 2) (by decide) h629 (fun _ => h622)
  have h631 := split_prime (n := 1252383363) (s := 2441197824) (p := 69) (r := 2) (by decide) h630 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h632 := power 18692289 35899968 67 2 3 (by decide +kernel)
  have h633 := split_power (n := 18692289) (s := 35899968) (p := 67) (e := 1) (r := 3) h631 h632
  have h634 := power 18692289 35899968 71 1 3 (by decide +kernel)
  have h635 := scan 18692289 35899968 73 4 (by decide +kernel)
  have h636 := split_prime (n := 18692289) (s := 35899968) (p := 71) (r := 3) (by decide) h635 (fun _ => h634)
  have h637 := split_prime (n := 18692289) (s := 35899968) (p := 69) (r := 3) (by decide) h636 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h638 := split_prime (n := 18692289) (s := 35899968) (p := 67) (r := 3) (by decide) h637 (fun _ => h633)
  have h639 := split_prime (n := 18692289) (s := 35899968) (p := 65) (r := 3) (by decide) h638 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h640 := split_prime (n := 18692289) (s := 35899968) (p := 63) (r := 3) (by decide) h639 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h641 := split_prime (n := 18692289) (s := 35899968) (p := 61) (r := 3) (by decide) h640 (fun _ => h621)
  have h642 := split_prime (n := 18692289) (s := 35899968) (p := 59) (r := 3) (by decide) h641 (fun _ => h598)
  have h643 := split_prime (n := 18692289) (s := 35899968) (p := 57) (r := 3) (by decide) h642 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h644 := split_prime (n := 18692289) (s := 35899968) (p := 55) (r := 3) (by decide) h643 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h645 := split_prime (n := 18692289) (s := 35899968) (p := 53) (r := 3) (by decide) h644 (fun _ => h580)
  have h646 := split_prime (n := 18692289) (s := 35899968) (p := 51) (r := 3) (by decide) h645 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h647 := split_prime (n := 18692289) (s := 35899968) (p := 49) (r := 3) (by decide) h646 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h648 := split_prime (n := 18692289) (s := 35899968) (p := 47) (r := 3) (by decide) h647 (fun _ => h579)
  have h649 := split_prime (n := 18692289) (s := 35899968) (p := 45) (r := 3) (by decide) h648 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h650 := split_prime (n := 18692289) (s := 35899968) (p := 43) (r := 3) (by decide) h649 (fun _ => h528)
  have h651 := split_prime (n := 18692289) (s := 35899968) (p := 41) (r := 3) (by decide) h650 (fun _ => h473)
  have h652 := split_prime (n := 18692289) (s := 35899968) (p := 39) (r := 3) (by decide) h651 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h653 := power 505197 944736 37 2 4 (by decide +kernel)
  have h654 := split_power (n := 505197) (s := 944736) (p := 37) (e := 1) (r := 4) h652 h653
  have h655 := power 20713077 39678912 43 1 3 (by decide +kernel)
  have h656 := power 20713077 39678912 47 1 3 (by decide +kernel)
  have h657 := power 20713077 39678912 53 1 3 (by decide +kernel)
  have h658 := scan 20713077 39678912 55 4 (by decide +kernel)
  have h659 := split_prime (n := 20713077) (s := 39678912) (p := 53) (r := 3) (by decide) h658 (fun _ => h657)
  have h660 := split_prime (n := 20713077) (s := 39678912) (p := 51) (r := 3) (by decide) h659 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h661 := split_prime (n := 20713077) (s := 39678912) (p := 49) (r := 3) (by decide) h660 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h662 := split_prime (n := 20713077) (s := 39678912) (p := 47) (r := 3) (by decide) h661 (fun _ => h656)
  have h663 := split_prime (n := 20713077) (s := 39678912) (p := 45) (r := 3) (by decide) h662 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h664 := split_prime (n := 20713077) (s := 39678912) (p := 43) (r := 3) (by decide) h663 (fun _ => h655)
  have h665 := power 505197 944736 41 2 4 (by decide +kernel)
  have h666 := split_power (n := 505197) (s := 944736) (p := 41) (e := 1) (r := 4) h664 h665
  have h667 := power 21723471 41568384 47 1 3 (by decide +kernel)
  have h668 := power 21723471 41568384 53 1 3 (by decide +kernel)
  have h669 := power 21723471 41568384 59 1 3 (by decide +kernel)
  have h670 := power 21723471 41568384 61 1 3 (by decide +kernel)
  have h671 := scan 21723471 41568384 63 4 (by decide +kernel)
  have h672 := split_prime (n := 21723471) (s := 41568384) (p := 61) (r := 3) (by decide) h671 (fun _ => h670)
  have h673 := split_prime (n := 21723471) (s := 41568384) (p := 59) (r := 3) (by decide) h672 (fun _ => h669)
  have h674 := split_prime (n := 21723471) (s := 41568384) (p := 57) (r := 3) (by decide) h673 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h675 := split_prime (n := 21723471) (s := 41568384) (p := 55) (r := 3) (by decide) h674 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h676 := split_prime (n := 21723471) (s := 41568384) (p := 53) (r := 3) (by decide) h675 (fun _ => h668)
  have h677 := split_prime (n := 21723471) (s := 41568384) (p := 51) (r := 3) (by decide) h676 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h678 := split_prime (n := 21723471) (s := 41568384) (p := 49) (r := 3) (by decide) h677 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h679 := split_prime (n := 21723471) (s := 41568384) (p := 47) (r := 3) (by decide) h678 (fun _ => h667)
  have h680 := split_prime (n := 21723471) (s := 41568384) (p := 45) (r := 3) (by decide) h679 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h681 := power 505197 944736 43 2 4 (by decide +kernel)
  have h682 := split_power (n := 505197) (s := 944736) (p := 43) (e := 1) (r := 4) h680 h681
  have h683 := power 23744259 45347328 53 1 3 (by decide +kernel)
  have h684 := power 23744259 45347328 59 1 3 (by decide +kernel)
  have h685 := power 23744259 45347328 61 1 3 (by decide +kernel)
  have h686 := scan 23744259 45347328 63 4 (by decide +kernel)
  have h687 := split_prime (n := 23744259) (s := 45347328) (p := 61) (r := 3) (by decide) h686 (fun _ => h685)
  have h688 := split_prime (n := 23744259) (s := 45347328) (p := 59) (r := 3) (by decide) h687 (fun _ => h684)
  have h689 := split_prime (n := 23744259) (s := 45347328) (p := 57) (r := 3) (by decide) h688 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h690 := split_prime (n := 23744259) (s := 45347328) (p := 55) (r := 3) (by decide) h689 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h691 := split_prime (n := 23744259) (s := 45347328) (p := 53) (r := 3) (by decide) h690 (fun _ => h683)
  have h692 := split_prime (n := 23744259) (s := 45347328) (p := 51) (r := 3) (by decide) h691 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h693 := split_prime (n := 23744259) (s := 45347328) (p := 49) (r := 3) (by decide) h692 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h694 := power 505197 944736 47 2 4 (by decide +kernel)
  have h695 := split_power (n := 505197) (s := 944736) (p := 47) (e := 1) (r := 4) h693 h694
  have h696 := power 505197 944736 53 1 4 (by decide +kernel)
  have h697 := power 505197 944736 59 1 4 (by decide +kernel)
  have h698 := scan 505197 944736 61 5 (by decide +kernel)
  have h699 := split_prime (n := 505197) (s := 944736) (p := 59) (r := 4) (by decide) h698 (fun _ => h697)
  have h700 := split_prime (n := 505197) (s := 944736) (p := 57) (r := 4) (by decide) h699 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h701 := split_prime (n := 505197) (s := 944736) (p := 55) (r := 4) (by decide) h700 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h702 := split_prime (n := 505197) (s := 944736) (p := 53) (r := 4) (by decide) h701 (fun _ => h696)
  have h703 := split_prime (n := 505197) (s := 944736) (p := 51) (r := 4) (by decide) h702 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h704 := split_prime (n := 505197) (s := 944736) (p := 49) (r := 4) (by decide) h703 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h705 := split_prime (n := 505197) (s := 944736) (p := 47) (r := 4) (by decide) h704 (fun _ => h695)
  have h706 := split_prime (n := 505197) (s := 944736) (p := 45) (r := 4) (by decide) h705 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h707 := split_prime (n := 505197) (s := 944736) (p := 43) (r := 4) (by decide) h706 (fun _ => h682)
  have h708 := split_prime (n := 505197) (s := 944736) (p := 41) (r := 4) (by decide) h707 (fun _ => h666)
  have h709 := split_prime (n := 505197) (s := 944736) (p := 39) (r := 4) (by decide) h708 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h710 := split_prime (n := 505197) (s := 944736) (p := 37) (r := 4) (by decide) h709 (fun _ => h654)
  have h711 := split_prime (n := 505197) (s := 944736) (p := 35) (r := 4) (by decide) h710 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h712 := split_prime (n := 505197) (s := 944736) (p := 33) (r := 4) (by decide) h711 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h713 := split_prime (n := 505197) (s := 944736) (p := 31) (r := 4) (by decide) h712 (fun _ => h472)
  have h714 := split_prime (n := 505197) (s := 944736) (p := 29) (r := 4) (by decide) h713 (fun _ => h271)
  have h715 := split_prime (n := 505197) (s := 944736) (p := 27) (r := 4) (by decide) h714 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h716 := split_prime (n := 505197) (s := 944736) (p := 25) (r := 4) (by decide) h715 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h717 := split_prime (n := 505197) (s := 944736) (p := 23) (r := 4) (by decide) h716 (fun _ => h78)
  have h718 := split_prime (n := 505197) (s := 944736) (p := 21) (r := 4) (by decide) h717 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h719 := split_prime (n := 505197) (s := 944736) (p := 19) (r := 4) (by decide) h718 (fun _ => h2)
  have h720 := split_prime (n := 505197) (s := 944736) (p := 17) (r := 4) (by decide) h719 (fun _ => h1)
  have h721 := split_prime (n := 505197) (s := 944736) (p := 15) (r := 4) (by decide) h720 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h722 := split_jump (n := 505197) (s := 944736) (p := 13) (B := 13) (r := 4) (by decide) (by decide) h721
  have h723 := power 5557167 10470824 17 1 4 (by decide +kernel)
  have h724 := power 5557167 10470824 19 1 4 (by decide +kernel)
  have h725 := power 5557167 10470824 23 1 4 (by decide +kernel)
  have h726 := power 5557167 10470824 29 1 4 (by decide +kernel)
  have h727 := power 5557167 10470824 31 1 4 (by decide +kernel)
  have h728 := power 5557167 10470824 37 1 4 (by decide +kernel)
  have h729 := power 5557167 10470824 41 1 4 (by decide +kernel)
  have h730 := power 5557167 10470824 43 1 4 (by decide +kernel)
  have h731 := power 5557167 10470824 47 1 4 (by decide +kernel)
  have h732 := power 5557167 10470824 53 1 4 (by decide +kernel)
  have h733 := power 5557167 10470824 59 1 4 (by decide +kernel)
  have h734 := power 5557167 10470824 61 1 4 (by decide +kernel)
  have h735 := scan 5557167 10470824 63 5 (by decide +kernel)
  have h736 := split_prime (n := 5557167) (s := 10470824) (p := 61) (r := 4) (by decide) h735 (fun _ => h734)
  have h737 := split_prime (n := 5557167) (s := 10470824) (p := 59) (r := 4) (by decide) h736 (fun _ => h733)
  have h738 := split_prime (n := 5557167) (s := 10470824) (p := 57) (r := 4) (by decide) h737 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h739 := split_prime (n := 5557167) (s := 10470824) (p := 55) (r := 4) (by decide) h738 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h740 := split_prime (n := 5557167) (s := 10470824) (p := 53) (r := 4) (by decide) h739 (fun _ => h732)
  have h741 := split_prime (n := 5557167) (s := 10470824) (p := 51) (r := 4) (by decide) h740 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h742 := split_prime (n := 5557167) (s := 10470824) (p := 49) (r := 4) (by decide) h741 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h743 := split_prime (n := 5557167) (s := 10470824) (p := 47) (r := 4) (by decide) h742 (fun _ => h731)
  have h744 := split_prime (n := 5557167) (s := 10470824) (p := 45) (r := 4) (by decide) h743 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h745 := split_prime (n := 5557167) (s := 10470824) (p := 43) (r := 4) (by decide) h744 (fun _ => h730)
  have h746 := split_prime (n := 5557167) (s := 10470824) (p := 41) (r := 4) (by decide) h745 (fun _ => h729)
  have h747 := split_prime (n := 5557167) (s := 10470824) (p := 39) (r := 4) (by decide) h746 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h748 := split_prime (n := 5557167) (s := 10470824) (p := 37) (r := 4) (by decide) h747 (fun _ => h728)
  have h749 := split_prime (n := 5557167) (s := 10470824) (p := 35) (r := 4) (by decide) h748 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h750 := split_prime (n := 5557167) (s := 10470824) (p := 33) (r := 4) (by decide) h749 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h751 := split_prime (n := 5557167) (s := 10470824) (p := 31) (r := 4) (by decide) h750 (fun _ => h727)
  have h752 := split_prime (n := 5557167) (s := 10470824) (p := 29) (r := 4) (by decide) h751 (fun _ => h726)
  have h753 := split_prime (n := 5557167) (s := 10470824) (p := 27) (r := 4) (by decide) h752 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h754 := split_prime (n := 5557167) (s := 10470824) (p := 25) (r := 4) (by decide) h753 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h755 := split_prime (n := 5557167) (s := 10470824) (p := 23) (r := 4) (by decide) h754 (fun _ => h725)
  have h756 := split_prime (n := 5557167) (s := 10470824) (p := 21) (r := 4) (by decide) h755 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h757 := split_prime (n := 5557167) (s := 10470824) (p := 19) (r := 4) (by decide) h756 (fun _ => h724)
  have h758 := split_prime (n := 5557167) (s := 10470824) (p := 17) (r := 4) (by decide) h757 (fun _ => h723)
  have h759 := split_jump (n := 5557167) (s := 10470824) (p := 13) (B := 15) (r := 4) (by decide) (by decide) h758
  have h760 := power 45927 78728 11 3 5 (by decide +kernel)
  have h761 := split_power (n := 45927) (s := 78728) (p := 11) (e := 2) (r := 5) h759 h760
  have h762 := split_power (n := 45927) (s := 78728) (p := 11) (e := 1) (r := 5) h722 h761
  have h763 := power 597051 1102192 17 1 4 (by decide +kernel)
  have h764 := power 11343969 22043840 37 1 3 (by decide +kernel)
  have h765 := power 11343969 22043840 41 1 3 (by decide +kernel)
  have h766 := power 11343969 22043840 43 1 3 (by decide +kernel)
  have h767 := power 11343969 22043840 47 1 3 (by decide +kernel)
  have h768 := power 11343969 22043840 53 1 3 (by decide +kernel)
  have h769 := power 11343969 22043840 59 1 3 (by decide +kernel)
  have h770 := power 11343969 22043840 61 1 3 (by decide +kernel)
  have h771 := power 11343969 22043840 67 1 3 (by decide +kernel)
  have h772 := power 11343969 22043840 71 1 3 (by decide +kernel)
  have h773 := power 11343969 22043840 73 1 3 (by decide +kernel)
  have h774 := power 11343969 22043840 79 1 3 (by decide +kernel)
  have h775 := power 11343969 22043840 83 1 3 (by decide +kernel)
  have h776 := power 11343969 22043840 89 1 3 (by decide +kernel)
  have h777 := power 11343969 22043840 97 1 3 (by decide +kernel)
  have h778 := scan 11343969 22043840 99 4 (by decide +kernel)
  have h779 := split_prime (n := 11343969) (s := 22043840) (p := 97) (r := 3) (by decide) h778 (fun _ => h777)
  have h780 := split_prime (n := 11343969) (s := 22043840) (p := 95) (r := 3) (by decide) h779 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h781 := split_prime (n := 11343969) (s := 22043840) (p := 93) (r := 3) (by decide) h780 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h782 := split_prime (n := 11343969) (s := 22043840) (p := 91) (r := 3) (by decide) h781 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h783 := split_prime (n := 11343969) (s := 22043840) (p := 89) (r := 3) (by decide) h782 (fun _ => h776)
  have h784 := split_prime (n := 11343969) (s := 22043840) (p := 87) (r := 3) (by decide) h783 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h785 := split_prime (n := 11343969) (s := 22043840) (p := 85) (r := 3) (by decide) h784 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h786 := split_prime (n := 11343969) (s := 22043840) (p := 83) (r := 3) (by decide) h785 (fun _ => h775)
  have h787 := split_prime (n := 11343969) (s := 22043840) (p := 81) (r := 3) (by decide) h786 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h788 := split_prime (n := 11343969) (s := 22043840) (p := 79) (r := 3) (by decide) h787 (fun _ => h774)
  have h789 := split_prime (n := 11343969) (s := 22043840) (p := 77) (r := 3) (by decide) h788 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h790 := split_prime (n := 11343969) (s := 22043840) (p := 75) (r := 3) (by decide) h789 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h791 := split_prime (n := 11343969) (s := 22043840) (p := 73) (r := 3) (by decide) h790 (fun _ => h773)
  have h792 := split_prime (n := 11343969) (s := 22043840) (p := 71) (r := 3) (by decide) h791 (fun _ => h772)
  have h793 := split_prime (n := 11343969) (s := 22043840) (p := 69) (r := 3) (by decide) h792 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h794 := split_prime (n := 11343969) (s := 22043840) (p := 67) (r := 3) (by decide) h793 (fun _ => h771)
  have h795 := split_prime (n := 11343969) (s := 22043840) (p := 65) (r := 3) (by decide) h794 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h796 := split_prime (n := 11343969) (s := 22043840) (p := 63) (r := 3) (by decide) h795 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h797 := split_prime (n := 11343969) (s := 22043840) (p := 61) (r := 3) (by decide) h796 (fun _ => h770)
  have h798 := split_prime (n := 11343969) (s := 22043840) (p := 59) (r := 3) (by decide) h797 (fun _ => h769)
  have h799 := split_prime (n := 11343969) (s := 22043840) (p := 57) (r := 3) (by decide) h798 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h800 := split_prime (n := 11343969) (s := 22043840) (p := 55) (r := 3) (by decide) h799 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h801 := split_prime (n := 11343969) (s := 22043840) (p := 53) (r := 3) (by decide) h800 (fun _ => h768)
  have h802 := split_prime (n := 11343969) (s := 22043840) (p := 51) (r := 3) (by decide) h801 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h803 := split_prime (n := 11343969) (s := 22043840) (p := 49) (r := 3) (by decide) h802 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h804 := split_prime (n := 11343969) (s := 22043840) (p := 47) (r := 3) (by decide) h803 (fun _ => h767)
  have h805 := split_prime (n := 11343969) (s := 22043840) (p := 45) (r := 3) (by decide) h804 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h806 := split_prime (n := 11343969) (s := 22043840) (p := 43) (r := 3) (by decide) h805 (fun _ => h766)
  have h807 := split_prime (n := 11343969) (s := 22043840) (p := 41) (r := 3) (by decide) h806 (fun _ => h765)
  have h808 := split_prime (n := 11343969) (s := 22043840) (p := 39) (r := 3) (by decide) h807 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h809 := split_prime (n := 11343969) (s := 22043840) (p := 37) (r := 3) (by decide) h808 (fun _ => h764)
  have h810 := split_prime (n := 11343969) (s := 22043840) (p := 35) (r := 3) (by decide) h809 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h811 := split_jump (n := 11343969) (s := 22043840) (p := 21) (B := 33) (r := 3) (by decide) (by decide) h810
  have h812 := power 597051 1102192 19 2 4 (by decide +kernel)
  have h813 := split_power (n := 597051) (s := 1102192) (p := 19) (e := 1) (r := 4) h811 h812
  have h814 := power 597051 1102192 23 1 4 (by decide +kernel)
  have h815 := power 597051 1102192 29 1 4 (by decide +kernel)
  have h816 := power 684817497 1340265472 47 1 2 (by decide +kernel)
  have h817 := power 684817497 1340265472 53 1 2 (by decide +kernel)
  have h818 := power 684817497 1340265472 59 1 2 (by decide +kernel)
  have h819 := power 684817497 1340265472 61 1 2 (by decide +kernel)
  have h820 := power 684817497 1340265472 67 1 2 (by decide +kernel)
  have h821 := scan 684817497 1340265472 69 3 (by decide +kernel)
  have h822 := split_prime (n := 684817497) (s := 1340265472) (p := 67) (r := 2) (by decide) h821 (fun _ => h820)
  have h823 := split_prime (n := 684817497) (s := 1340265472) (p := 65) (r := 2) (by decide) h822 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h824 := split_prime (n := 684817497) (s := 1340265472) (p := 63) (r := 2) (by decide) h823 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h825 := split_prime (n := 684817497) (s := 1340265472) (p := 61) (r := 2) (by decide) h824 (fun _ => h819)
  have h826 := split_prime (n := 684817497) (s := 1340265472) (p := 59) (r := 2) (by decide) h825 (fun _ => h818)
  have h827 := split_prime (n := 684817497) (s := 1340265472) (p := 57) (r := 2) (by decide) h826 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h828 := split_prime (n := 684817497) (s := 1340265472) (p := 55) (r := 2) (by decide) h827 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h829 := split_prime (n := 684817497) (s := 1340265472) (p := 53) (r := 2) (by decide) h828 (fun _ => h817)
  have h830 := split_prime (n := 684817497) (s := 1340265472) (p := 51) (r := 2) (by decide) h829 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h831 := split_prime (n := 684817497) (s := 1340265472) (p := 49) (r := 2) (by decide) h830 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h832 := split_prime (n := 684817497) (s := 1340265472) (p := 47) (r := 2) (by decide) h831 (fun _ => h816)
  have h833 := split_jump (n := 684817497) (s := 1340265472) (p := 39) (B := 45) (r := 2) (by decide) (by decide) h832
  have h834 := power 18508581 35270144 37 2 3 (by decide +kernel)
  have h835 := split_power (n := 18508581) (s := 35270144) (p := 37) (e := 1) (r := 3) h833 h834
  have h836 := power 18508581 35270144 41 1 3 (by decide +kernel)
  have h837 := power 18508581 35270144 43 1 3 (by decide +kernel)
  have h838 := scan 18508581 35270144 45 4 (by decide +kernel)
  have h839 := split_prime (n := 18508581) (s := 35270144) (p := 43) (r := 3) (by decide) h838 (fun _ => h837)
  have h840 := split_prime (n := 18508581) (s := 35270144) (p := 41) (r := 3) (by decide) h839 (fun _ => h836)
  have h841 := split_prime (n := 18508581) (s := 35270144) (p := 39) (r := 3) (by decide) h840 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h842 := split_prime (n := 18508581) (s := 35270144) (p := 37) (r := 3) (by decide) h841 (fun _ => h835)
  have h843 := split_prime (n := 18508581) (s := 35270144) (p := 35) (r := 3) (by decide) h842 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h844 := split_prime (n := 18508581) (s := 35270144) (p := 33) (r := 3) (by decide) h843 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h845 := power 597051 1102192 31 2 4 (by decide +kernel)
  have h846 := split_power (n := 597051) (s := 1102192) (p := 31) (e := 1) (r := 4) h844 h845
  have h847 := power 597051 1102192 37 1 4 (by decide +kernel)
  have h848 := scan 597051 1102192 39 5 (by decide +kernel)
  have h849 := split_prime (n := 597051) (s := 1102192) (p := 37) (r := 4) (by decide) h848 (fun _ => h847)
  have h850 := split_prime (n := 597051) (s := 1102192) (p := 35) (r := 4) (by decide) h849 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h851 := split_prime (n := 597051) (s := 1102192) (p := 33) (r := 4) (by decide) h850 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h852 := split_prime (n := 597051) (s := 1102192) (p := 31) (r := 4) (by decide) h851 (fun _ => h846)
  have h853 := split_prime (n := 597051) (s := 1102192) (p := 29) (r := 4) (by decide) h852 (fun _ => h815)
  have h854 := split_prime (n := 597051) (s := 1102192) (p := 27) (r := 4) (by decide) h853 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h855 := split_prime (n := 597051) (s := 1102192) (p := 25) (r := 4) (by decide) h854 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h856 := split_prime (n := 597051) (s := 1102192) (p := 23) (r := 4) (by decide) h855 (fun _ => h814)
  have h857 := split_prime (n := 597051) (s := 1102192) (p := 21) (r := 4) (by decide) h856 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h858 := split_prime (n := 597051) (s := 1102192) (p := 19) (r := 4) (by decide) h857 (fun _ => h813)
  have h859 := split_prime (n := 597051) (s := 1102192) (p := 17) (r := 4) (by decide) h858 (fun _ => h763)
  have h860 := split_prime (n := 597051) (s := 1102192) (p := 15) (r := 4) (by decide) h859 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h861 := power 7761663 14407224 17 1 4 (by decide +kernel)
  have h862 := power 7761663 14407224 19 1 4 (by decide +kernel)
  have h863 := power 7761663 14407224 23 1 4 (by decide +kernel)
  have h864 := power 7761663 14407224 29 1 4 (by decide +kernel)
  have h865 := power 7761663 14407224 31 1 4 (by decide +kernel)
  have h866 := scan 7761663 14407224 33 5 (by decide +kernel)
  have h867 := split_prime (n := 7761663) (s := 14407224) (p := 31) (r := 4) (by decide) h866 (fun _ => h865)
  have h868 := split_prime (n := 7761663) (s := 14407224) (p := 29) (r := 4) (by decide) h867 (fun _ => h864)
  have h869 := split_prime (n := 7761663) (s := 14407224) (p := 27) (r := 4) (by decide) h868 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h870 := split_prime (n := 7761663) (s := 14407224) (p := 25) (r := 4) (by decide) h869 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h871 := split_prime (n := 7761663) (s := 14407224) (p := 23) (r := 4) (by decide) h870 (fun _ => h863)
  have h872 := split_prime (n := 7761663) (s := 14407224) (p := 21) (r := 4) (by decide) h871 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h873 := split_prime (n := 7761663) (s := 14407224) (p := 19) (r := 4) (by decide) h872 (fun _ => h862)
  have h874 := split_prime (n := 7761663) (s := 14407224) (p := 17) (r := 4) (by decide) h873 (fun _ => h861)
  have h875 := split_prime (n := 7761663) (s := 14407224) (p := 15) (r := 4) (by decide) h874 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h876 := power 45927 78728 13 3 5 (by decide +kernel)
  have h877 := split_power (n := 45927) (s := 78728) (p := 13) (e := 2) (r := 5) h875 h876
  have h878 := split_power (n := 45927) (s := 78728) (p := 13) (e := 1) (r := 5) h860 h877
  have h879 := power 14834421 28342080 23 1 3 (by decide +kernel)
  have h880 := power 14834421 28342080 29 1 3 (by decide +kernel)
  have h881 := power 459867051 906946560 71 1 2 (by decide +kernel)
  have h882 := power 459867051 906946560 73 1 2 (by decide +kernel)
  have h883 := power 459867051 906946560 79 1 2 (by decide +kernel)
  have h884 := power 459867051 906946560 83 1 2 (by decide +kernel)
  have h885 := power 459867051 906946560 89 1 2 (by decide +kernel)
  have h886 := power 459867051 906946560 97 1 2 (by decide +kernel)
  have h887 := power 459867051 906946560 101 1 2 (by decide +kernel)
  have h888 := power 459867051 906946560 103 1 2 (by decide +kernel)
  have h889 := power 459867051 906946560 107 1 2 (by decide +kernel)
  have h890 := power 459867051 906946560 109 1 2 (by decide +kernel)
  have h891 := power 459867051 906946560 113 1 2 (by decide +kernel)
  have h892 := power 459867051 906946560 127 1 2 (by decide +kernel)
  have h893 := power 459867051 906946560 131 1 2 (by decide +kernel)
  have h894 := power 459867051 906946560 137 1 2 (by decide +kernel)
  have h895 := power 459867051 906946560 139 1 2 (by decide +kernel)
  have h896 := power 459867051 906946560 149 1 2 (by decide +kernel)
  have h897 := power 459867051 906946560 151 1 2 (by decide +kernel)
  have h898 := power 459867051 906946560 157 1 2 (by decide +kernel)
  have h899 := power 459867051 906946560 163 1 2 (by decide +kernel)
  have h900 := power 459867051 906946560 167 1 2 (by decide +kernel)
  have h901 := power 459867051 906946560 173 1 2 (by decide +kernel)
  have h902 := power 459867051 906946560 179 1 2 (by decide +kernel)
  have h903 := power 459867051 906946560 181 1 2 (by decide +kernel)
  have h904 := scan 459867051 906946560 183 3 (by decide +kernel)
  have h905 := split_prime (n := 459867051) (s := 906946560) (p := 181) (r := 2) (by decide) h904 (fun _ => h903)
  have h906 := split_prime (n := 459867051) (s := 906946560) (p := 179) (r := 2) (by decide) h905 (fun _ => h902)
  have h907 := split_prime (n := 459867051) (s := 906946560) (p := 177) (r := 2) (by decide) h906 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h908 := split_prime (n := 459867051) (s := 906946560) (p := 175) (r := 2) (by decide) h907 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h909 := split_prime (n := 459867051) (s := 906946560) (p := 173) (r := 2) (by decide) h908 (fun _ => h901)
  have h910 := split_prime (n := 459867051) (s := 906946560) (p := 171) (r := 2) (by decide) h909 (fun hp => False.elim ((by decide : ¬ Nat.Prime 171) hp))
  have h911 := split_prime (n := 459867051) (s := 906946560) (p := 169) (r := 2) (by decide) h910 (fun hp => False.elim ((by decide : ¬ Nat.Prime 169) hp))
  have h912 := split_prime (n := 459867051) (s := 906946560) (p := 167) (r := 2) (by decide) h911 (fun _ => h900)
  have h913 := split_prime (n := 459867051) (s := 906946560) (p := 165) (r := 2) (by decide) h912 (fun hp => False.elim ((by decide : ¬ Nat.Prime 165) hp))
  have h914 := split_prime (n := 459867051) (s := 906946560) (p := 163) (r := 2) (by decide) h913 (fun _ => h899)
  have h915 := split_prime (n := 459867051) (s := 906946560) (p := 161) (r := 2) (by decide) h914 (fun hp => False.elim ((by decide : ¬ Nat.Prime 161) hp))
  have h916 := split_prime (n := 459867051) (s := 906946560) (p := 159) (r := 2) (by decide) h915 (fun hp => False.elim ((by decide : ¬ Nat.Prime 159) hp))
  have h917 := split_prime (n := 459867051) (s := 906946560) (p := 157) (r := 2) (by decide) h916 (fun _ => h898)
  have h918 := split_prime (n := 459867051) (s := 906946560) (p := 155) (r := 2) (by decide) h917 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h919 := split_prime (n := 459867051) (s := 906946560) (p := 153) (r := 2) (by decide) h918 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h920 := split_prime (n := 459867051) (s := 906946560) (p := 151) (r := 2) (by decide) h919 (fun _ => h897)
  have h921 := split_prime (n := 459867051) (s := 906946560) (p := 149) (r := 2) (by decide) h920 (fun _ => h896)
  have h922 := split_prime (n := 459867051) (s := 906946560) (p := 147) (r := 2) (by decide) h921 (fun hp => False.elim ((by decide : ¬ Nat.Prime 147) hp))
  have h923 := split_prime (n := 459867051) (s := 906946560) (p := 145) (r := 2) (by decide) h922 (fun hp => False.elim ((by decide : ¬ Nat.Prime 145) hp))
  have h924 := split_prime (n := 459867051) (s := 906946560) (p := 143) (r := 2) (by decide) h923 (fun hp => False.elim ((by decide : ¬ Nat.Prime 143) hp))
  have h925 := split_prime (n := 459867051) (s := 906946560) (p := 141) (r := 2) (by decide) h924 (fun hp => False.elim ((by decide : ¬ Nat.Prime 141) hp))
  have h926 := split_prime (n := 459867051) (s := 906946560) (p := 139) (r := 2) (by decide) h925 (fun _ => h895)
  have h927 := split_prime (n := 459867051) (s := 906946560) (p := 137) (r := 2) (by decide) h926 (fun _ => h894)
  have h928 := split_prime (n := 459867051) (s := 906946560) (p := 135) (r := 2) (by decide) h927 (fun hp => False.elim ((by decide : ¬ Nat.Prime 135) hp))
  have h929 := split_prime (n := 459867051) (s := 906946560) (p := 133) (r := 2) (by decide) h928 (fun hp => False.elim ((by decide : ¬ Nat.Prime 133) hp))
  have h930 := split_prime (n := 459867051) (s := 906946560) (p := 131) (r := 2) (by decide) h929 (fun _ => h893)
  have h931 := split_prime (n := 459867051) (s := 906946560) (p := 129) (r := 2) (by decide) h930 (fun hp => False.elim ((by decide : ¬ Nat.Prime 129) hp))
  have h932 := split_prime (n := 459867051) (s := 906946560) (p := 127) (r := 2) (by decide) h931 (fun _ => h892)
  have h933 := split_prime (n := 459867051) (s := 906946560) (p := 125) (r := 2) (by decide) h932 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h934 := split_prime (n := 459867051) (s := 906946560) (p := 123) (r := 2) (by decide) h933 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h935 := split_prime (n := 459867051) (s := 906946560) (p := 121) (r := 2) (by decide) h934 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h936 := split_prime (n := 459867051) (s := 906946560) (p := 119) (r := 2) (by decide) h935 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h937 := split_prime (n := 459867051) (s := 906946560) (p := 117) (r := 2) (by decide) h936 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h938 := split_prime (n := 459867051) (s := 906946560) (p := 115) (r := 2) (by decide) h937 (fun hp => False.elim ((by decide : ¬ Nat.Prime 115) hp))
  have h939 := split_prime (n := 459867051) (s := 906946560) (p := 113) (r := 2) (by decide) h938 (fun _ => h891)
  have h940 := split_prime (n := 459867051) (s := 906946560) (p := 111) (r := 2) (by decide) h939 (fun hp => False.elim ((by decide : ¬ Nat.Prime 111) hp))
  have h941 := split_prime (n := 459867051) (s := 906946560) (p := 109) (r := 2) (by decide) h940 (fun _ => h890)
  have h942 := split_prime (n := 459867051) (s := 906946560) (p := 107) (r := 2) (by decide) h941 (fun _ => h889)
  have h943 := split_prime (n := 459867051) (s := 906946560) (p := 105) (r := 2) (by decide) h942 (fun hp => False.elim ((by decide : ¬ Nat.Prime 105) hp))
  have h944 := split_prime (n := 459867051) (s := 906946560) (p := 103) (r := 2) (by decide) h943 (fun _ => h888)
  have h945 := split_prime (n := 459867051) (s := 906946560) (p := 101) (r := 2) (by decide) h944 (fun _ => h887)
  have h946 := split_prime (n := 459867051) (s := 906946560) (p := 99) (r := 2) (by decide) h945 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h947 := split_prime (n := 459867051) (s := 906946560) (p := 97) (r := 2) (by decide) h946 (fun _ => h886)
  have h948 := split_prime (n := 459867051) (s := 906946560) (p := 95) (r := 2) (by decide) h947 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h949 := split_prime (n := 459867051) (s := 906946560) (p := 93) (r := 2) (by decide) h948 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h950 := split_prime (n := 459867051) (s := 906946560) (p := 91) (r := 2) (by decide) h949 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h951 := split_prime (n := 459867051) (s := 906946560) (p := 89) (r := 2) (by decide) h950 (fun _ => h885)
  have h952 := split_prime (n := 459867051) (s := 906946560) (p := 87) (r := 2) (by decide) h951 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h953 := split_prime (n := 459867051) (s := 906946560) (p := 85) (r := 2) (by decide) h952 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h954 := split_prime (n := 459867051) (s := 906946560) (p := 83) (r := 2) (by decide) h953 (fun _ => h884)
  have h955 := split_prime (n := 459867051) (s := 906946560) (p := 81) (r := 2) (by decide) h954 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h956 := split_prime (n := 459867051) (s := 906946560) (p := 79) (r := 2) (by decide) h955 (fun _ => h883)
  have h957 := split_prime (n := 459867051) (s := 906946560) (p := 77) (r := 2) (by decide) h956 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h958 := split_prime (n := 459867051) (s := 906946560) (p := 75) (r := 2) (by decide) h957 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h959 := split_prime (n := 459867051) (s := 906946560) (p := 73) (r := 2) (by decide) h958 (fun _ => h882)
  have h960 := split_prime (n := 459867051) (s := 906946560) (p := 71) (r := 2) (by decide) h959 (fun _ => h881)
  have h961 := split_jump (n := 459867051) (s := 906946560) (p := 33) (B := 69) (r := 2) (by decide) (by decide) h960
  have h962 := power 14834421 28342080 31 2 3 (by decide +kernel)
  have h963 := split_power (n := 14834421) (s := 28342080) (p := 31) (e := 1) (r := 3) h961 h962
  have h964 := power 14834421 28342080 37 1 3 (by decide +kernel)
  have h965 := power 14834421 28342080 41 1 3 (by decide +kernel)
  have h966 := power 637880103 1247051520 47 1 2 (by decide +kernel)
  have h967 := power 637880103 1247051520 53 1 2 (by decide +kernel)
  have h968 := power 637880103 1247051520 59 1 2 (by decide +kernel)
  have h969 := power 637880103 1247051520 61 1 2 (by decide +kernel)
  have h970 := power 637880103 1247051520 67 1 2 (by decide +kernel)
  have h971 := power 637880103 1247051520 71 1 2 (by decide +kernel)
  have h972 := power 637880103 1247051520 73 1 2 (by decide +kernel)
  have h973 := power 637880103 1247051520 79 1 2 (by decide +kernel)
  have h974 := scan 637880103 1247051520 81 3 (by decide +kernel)
  have h975 := split_prime (n := 637880103) (s := 1247051520) (p := 79) (r := 2) (by decide) h974 (fun _ => h973)
  have h976 := split_prime (n := 637880103) (s := 1247051520) (p := 77) (r := 2) (by decide) h975 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h977 := split_prime (n := 637880103) (s := 1247051520) (p := 75) (r := 2) (by decide) h976 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h978 := split_prime (n := 637880103) (s := 1247051520) (p := 73) (r := 2) (by decide) h977 (fun _ => h972)
  have h979 := split_prime (n := 637880103) (s := 1247051520) (p := 71) (r := 2) (by decide) h978 (fun _ => h971)
  have h980 := split_prime (n := 637880103) (s := 1247051520) (p := 69) (r := 2) (by decide) h979 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h981 := split_prime (n := 637880103) (s := 1247051520) (p := 67) (r := 2) (by decide) h980 (fun _ => h970)
  have h982 := split_prime (n := 637880103) (s := 1247051520) (p := 65) (r := 2) (by decide) h981 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h983 := split_prime (n := 637880103) (s := 1247051520) (p := 63) (r := 2) (by decide) h982 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h984 := split_prime (n := 637880103) (s := 1247051520) (p := 61) (r := 2) (by decide) h983 (fun _ => h969)
  have h985 := split_prime (n := 637880103) (s := 1247051520) (p := 59) (r := 2) (by decide) h984 (fun _ => h968)
  have h986 := split_prime (n := 637880103) (s := 1247051520) (p := 57) (r := 2) (by decide) h985 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h987 := split_prime (n := 637880103) (s := 1247051520) (p := 55) (r := 2) (by decide) h986 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h988 := split_prime (n := 637880103) (s := 1247051520) (p := 53) (r := 2) (by decide) h987 (fun _ => h967)
  have h989 := split_prime (n := 637880103) (s := 1247051520) (p := 51) (r := 2) (by decide) h988 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h990 := split_prime (n := 637880103) (s := 1247051520) (p := 49) (r := 2) (by decide) h989 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h991 := split_prime (n := 637880103) (s := 1247051520) (p := 47) (r := 2) (by decide) h990 (fun _ => h966)
  have h992 := split_prime (n := 637880103) (s := 1247051520) (p := 45) (r := 2) (by decide) h991 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h993 := power 14834421 28342080 43 2 3 (by decide +kernel)
  have h994 := split_power (n := 14834421) (s := 28342080) (p := 43) (e := 1) (r := 3) h992 h993
  have h995 := power 697217787 1360419840 53 1 2 (by decide +kernel)
  have h996 := power 697217787 1360419840 59 1 2 (by decide +kernel)
  have h997 := power 697217787 1360419840 61 1 2 (by decide +kernel)
  have h998 := scan 697217787 1360419840 63 3 (by decide +kernel)
  have h999 := split_prime (n := 697217787) (s := 1360419840) (p := 61) (r := 2) (by decide) h998 (fun _ => h997)
  have h1000 := split_prime (n := 697217787) (s := 1360419840) (p := 59) (r := 2) (by decide) h999 (fun _ => h996)
  have h1001 := split_prime (n := 697217787) (s := 1360419840) (p := 57) (r := 2) (by decide) h1000 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h1002 := split_prime (n := 697217787) (s := 1360419840) (p := 55) (r := 2) (by decide) h1001 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h1003 := split_prime (n := 697217787) (s := 1360419840) (p := 53) (r := 2) (by decide) h1002 (fun _ => h995)
  have h1004 := split_prime (n := 697217787) (s := 1360419840) (p := 51) (r := 2) (by decide) h1003 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h1005 := split_prime (n := 697217787) (s := 1360419840) (p := 49) (r := 2) (by decide) h1004 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h1006 := power 14834421 28342080 47 2 3 (by decide +kernel)
  have h1007 := split_power (n := 14834421) (s := 28342080) (p := 47) (e := 1) (r := 3) h1005 h1006
  have h1008 := power 14834421 28342080 53 1 3 (by decide +kernel)
  have h1009 := power 14834421 28342080 59 1 3 (by decide +kernel)
  have h1010 := scan 14834421 28342080 61 4 (by decide +kernel)
  have h1011 := split_prime (n := 14834421) (s := 28342080) (p := 59) (r := 3) (by decide) h1010 (fun _ => h1009)
  have h1012 := split_prime (n := 14834421) (s := 28342080) (p := 57) (r := 3) (by decide) h1011 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h1013 := split_prime (n := 14834421) (s := 28342080) (p := 55) (r := 3) (by decide) h1012 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h1014 := split_prime (n := 14834421) (s := 28342080) (p := 53) (r := 3) (by decide) h1013 (fun _ => h1008)
  have h1015 := split_prime (n := 14834421) (s := 28342080) (p := 51) (r := 3) (by decide) h1014 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h1016 := split_prime (n := 14834421) (s := 28342080) (p := 49) (r := 3) (by decide) h1015 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h1017 := split_prime (n := 14834421) (s := 28342080) (p := 47) (r := 3) (by decide) h1016 (fun _ => h1007)
  have h1018 := split_prime (n := 14834421) (s := 28342080) (p := 45) (r := 3) (by decide) h1017 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1019 := split_prime (n := 14834421) (s := 28342080) (p := 43) (r := 3) (by decide) h1018 (fun _ => h994)
  have h1020 := split_prime (n := 14834421) (s := 28342080) (p := 41) (r := 3) (by decide) h1019 (fun _ => h965)
  have h1021 := split_prime (n := 14834421) (s := 28342080) (p := 39) (r := 3) (by decide) h1020 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1022 := split_prime (n := 14834421) (s := 28342080) (p := 37) (r := 3) (by decide) h1021 (fun _ => h964)
  have h1023 := split_prime (n := 14834421) (s := 28342080) (p := 35) (r := 3) (by decide) h1022 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1024 := split_prime (n := 14834421) (s := 28342080) (p := 33) (r := 3) (by decide) h1023 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1025 := split_prime (n := 14834421) (s := 28342080) (p := 31) (r := 3) (by decide) h1024 (fun _ => h963)
  have h1026 := split_prime (n := 14834421) (s := 28342080) (p := 29) (r := 3) (by decide) h1025 (fun _ => h880)
  have h1027 := split_prime (n := 14834421) (s := 28342080) (p := 27) (r := 3) (by decide) h1026 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1028 := split_prime (n := 14834421) (s := 28342080) (p := 25) (r := 3) (by decide) h1027 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1029 := split_prime (n := 14834421) (s := 28342080) (p := 23) (r := 3) (by decide) h1028 (fun _ => h879)
  have h1030 := split_jump (n := 14834421) (s := 28342080) (p := 21) (B := 21) (r := 3) (by decide) (by decide) h1029
  have h1031 := power 780759 1417104 19 2 4 (by decide +kernel)
  have h1032 := split_power (n := 780759) (s := 1417104) (p := 19) (e := 1) (r := 4) h1030 h1031
  have h1033 := power 17957457 34010496 29 1 3 (by decide +kernel)
  have h1034 := power 556681167 1088335872 47 1 2 (by decide +kernel)
  have h1035 := power 556681167 1088335872 53 1 2 (by decide +kernel)
  have h1036 := power 556681167 1088335872 59 1 2 (by decide +kernel)
  have h1037 := power 556681167 1088335872 61 1 2 (by decide +kernel)
  have h1038 := power 556681167 1088335872 67 1 2 (by decide +kernel)
  have h1039 := power 556681167 1088335872 71 1 2 (by decide +kernel)
  have h1040 := power 556681167 1088335872 73 1 2 (by decide +kernel)
  have h1041 := scan 556681167 1088335872 75 3 (by decide +kernel)
  have h1042 := split_prime (n := 556681167) (s := 1088335872) (p := 73) (r := 2) (by decide) h1041 (fun _ => h1040)
  have h1043 := split_prime (n := 556681167) (s := 1088335872) (p := 71) (r := 2) (by decide) h1042 (fun _ => h1039)
  have h1044 := split_prime (n := 556681167) (s := 1088335872) (p := 69) (r := 2) (by decide) h1043 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h1045 := split_prime (n := 556681167) (s := 1088335872) (p := 67) (r := 2) (by decide) h1044 (fun _ => h1038)
  have h1046 := split_prime (n := 556681167) (s := 1088335872) (p := 65) (r := 2) (by decide) h1045 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h1047 := split_prime (n := 556681167) (s := 1088335872) (p := 63) (r := 2) (by decide) h1046 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h1048 := split_prime (n := 556681167) (s := 1088335872) (p := 61) (r := 2) (by decide) h1047 (fun _ => h1037)
  have h1049 := split_prime (n := 556681167) (s := 1088335872) (p := 59) (r := 2) (by decide) h1048 (fun _ => h1036)
  have h1050 := split_prime (n := 556681167) (s := 1088335872) (p := 57) (r := 2) (by decide) h1049 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h1051 := split_prime (n := 556681167) (s := 1088335872) (p := 55) (r := 2) (by decide) h1050 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h1052 := split_prime (n := 556681167) (s := 1088335872) (p := 53) (r := 2) (by decide) h1051 (fun _ => h1035)
  have h1053 := split_prime (n := 556681167) (s := 1088335872) (p := 51) (r := 2) (by decide) h1052 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h1054 := split_prime (n := 556681167) (s := 1088335872) (p := 49) (r := 2) (by decide) h1053 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h1055 := split_prime (n := 556681167) (s := 1088335872) (p := 47) (r := 2) (by decide) h1054 (fun _ => h1034)
  have h1056 := split_prime (n := 556681167) (s := 1088335872) (p := 45) (r := 2) (by decide) h1055 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1057 := split_jump (n := 556681167) (s := 1088335872) (p := 33) (B := 43) (r := 2) (by decide) (by decide) h1056
  have h1058 := power 17957457 34010496 31 2 3 (by decide +kernel)
  have h1059 := split_power (n := 17957457) (s := 34010496) (p := 31) (e := 1) (r := 3) h1057 h1058
  have h1060 := power 17957457 34010496 37 1 3 (by decide +kernel)
  have h1061 := power 17957457 34010496 41 1 3 (by decide +kernel)
  have h1062 := power 17957457 34010496 43 1 3 (by decide +kernel)
  have h1063 := scan 17957457 34010496 45 4 (by decide +kernel)
  have h1064 := split_prime (n := 17957457) (s := 34010496) (p := 43) (r := 3) (by decide) h1063 (fun _ => h1062)
  have h1065 := split_prime (n := 17957457) (s := 34010496) (p := 41) (r := 3) (by decide) h1064 (fun _ => h1061)
  have h1066 := split_prime (n := 17957457) (s := 34010496) (p := 39) (r := 3) (by decide) h1065 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1067 := split_prime (n := 17957457) (s := 34010496) (p := 37) (r := 3) (by decide) h1066 (fun _ => h1060)
  have h1068 := split_prime (n := 17957457) (s := 34010496) (p := 35) (r := 3) (by decide) h1067 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1069 := split_prime (n := 17957457) (s := 34010496) (p := 33) (r := 3) (by decide) h1068 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1070 := split_prime (n := 17957457) (s := 34010496) (p := 31) (r := 3) (by decide) h1069 (fun _ => h1059)
  have h1071 := split_prime (n := 17957457) (s := 34010496) (p := 29) (r := 3) (by decide) h1070 (fun _ => h1033)
  have h1072 := split_prime (n := 17957457) (s := 34010496) (p := 27) (r := 3) (by decide) h1071 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1073 := split_prime (n := 17957457) (s := 34010496) (p := 25) (r := 3) (by decide) h1072 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1074 := power 780759 1417104 23 2 4 (by decide +kernel)
  have h1075 := split_power (n := 780759) (s := 1417104) (p := 23) (e := 1) (r := 4) h1073 h1074
  have h1076 := power 701902341 1360419840 37 1 2 (by decide +kernel)
  have h1077 := scan 701902341 1360419840 39 3 (by decide +kernel)
  have h1078 := split_prime (n := 701902341) (s := 1360419840) (p := 37) (r := 2) (by decide) h1077 (fun _ => h1076)
  have h1079 := split_prime (n := 701902341) (s := 1360419840) (p := 35) (r := 2) (by decide) h1078 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1080 := split_prime (n := 701902341) (s := 1360419840) (p := 33) (r := 2) (by decide) h1079 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1081 := power 22642011 42513120 31 2 3 (by decide +kernel)
  have h1082 := split_power (n := 22642011) (s := 42513120) (p := 31) (e := 1) (r := 3) h1080 h1081
  have h1083 := power 22642011 42513120 37 1 3 (by decide +kernel)
  have h1084 := scan 22642011 42513120 39 4 (by decide +kernel)
  have h1085 := split_prime (n := 22642011) (s := 42513120) (p := 37) (r := 3) (by decide) h1084 (fun _ => h1083)
  have h1086 := split_prime (n := 22642011) (s := 42513120) (p := 35) (r := 3) (by decide) h1085 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1087 := split_prime (n := 22642011) (s := 42513120) (p := 33) (r := 3) (by decide) h1086 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1088 := split_prime (n := 22642011) (s := 42513120) (p := 31) (r := 3) (by decide) h1087 (fun _ => h1082)
  have h1089 := power 780759 1417104 29 2 4 (by decide +kernel)
  have h1090 := split_power (n := 780759) (s := 1417104) (p := 29) (e := 1) (r := 4) h1088 h1089
  have h1091 := power 24203529 45347328 37 1 3 (by decide +kernel)
  have h1092 := scan 24203529 45347328 39 4 (by decide +kernel)
  have h1093 := split_prime (n := 24203529) (s := 45347328) (p := 37) (r := 3) (by decide) h1092 (fun _ => h1091)
  have h1094 := split_prime (n := 24203529) (s := 45347328) (p := 35) (r := 3) (by decide) h1093 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1095 := split_prime (n := 24203529) (s := 45347328) (p := 33) (r := 3) (by decide) h1094 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1096 := power 780759 1417104 31 2 4 (by decide +kernel)
  have h1097 := split_power (n := 780759) (s := 1417104) (p := 31) (e := 1) (r := 4) h1095 h1096
  have h1098 := scan 780759 1417104 33 5 (by decide +kernel)
  have h1099 := split_prime (n := 780759) (s := 1417104) (p := 31) (r := 4) (by decide) h1098 (fun _ => h1097)
  have h1100 := split_prime (n := 780759) (s := 1417104) (p := 29) (r := 4) (by decide) h1099 (fun _ => h1090)
  have h1101 := split_prime (n := 780759) (s := 1417104) (p := 27) (r := 4) (by decide) h1100 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1102 := split_prime (n := 780759) (s := 1417104) (p := 25) (r := 4) (by decide) h1101 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1103 := split_prime (n := 780759) (s := 1417104) (p := 23) (r := 4) (by decide) h1102 (fun _ => h1075)
  have h1104 := split_prime (n := 780759) (s := 1417104) (p := 21) (r := 4) (by decide) h1103 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1105 := split_prime (n := 780759) (s := 1417104) (p := 19) (r := 4) (by decide) h1104 (fun _ => h1032)
  have h1106 := power 252185157 483389920 29 1 3 (by decide +kernel)
  have h1107 := power 252185157 483389920 31 1 3 (by decide +kernel)
  have h1108 := power 252185157 483389920 37 1 3 (by decide +kernel)
  have h1109 := power 252185157 483389920 41 1 3 (by decide +kernel)
  have h1110 := power 252185157 483389920 43 1 3 (by decide +kernel)
  have h1111 := power 252185157 483389920 47 1 3 (by decide +kernel)
  have h1112 := power 252185157 483389920 53 1 3 (by decide +kernel)
  have h1113 := power 252185157 483389920 59 1 3 (by decide +kernel)
  have h1114 := power 252185157 483389920 61 1 3 (by decide +kernel)
  have h1115 := scan 252185157 483389920 63 4 (by decide +kernel)
  have h1116 := split_prime (n := 252185157) (s := 483389920) (p := 61) (r := 3) (by decide) h1115 (fun _ => h1114)
  have h1117 := split_prime (n := 252185157) (s := 483389920) (p := 59) (r := 3) (by decide) h1116 (fun _ => h1113)
  have h1118 := split_prime (n := 252185157) (s := 483389920) (p := 57) (r := 3) (by decide) h1117 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h1119 := split_prime (n := 252185157) (s := 483389920) (p := 55) (r := 3) (by decide) h1118 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h1120 := split_prime (n := 252185157) (s := 483389920) (p := 53) (r := 3) (by decide) h1119 (fun _ => h1112)
  have h1121 := split_prime (n := 252185157) (s := 483389920) (p := 51) (r := 3) (by decide) h1120 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h1122 := split_prime (n := 252185157) (s := 483389920) (p := 49) (r := 3) (by decide) h1121 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h1123 := split_prime (n := 252185157) (s := 483389920) (p := 47) (r := 3) (by decide) h1122 (fun _ => h1111)
  have h1124 := split_prime (n := 252185157) (s := 483389920) (p := 45) (r := 3) (by decide) h1123 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1125 := split_prime (n := 252185157) (s := 483389920) (p := 43) (r := 3) (by decide) h1124 (fun _ => h1110)
  have h1126 := split_prime (n := 252185157) (s := 483389920) (p := 41) (r := 3) (by decide) h1125 (fun _ => h1109)
  have h1127 := split_prime (n := 252185157) (s := 483389920) (p := 39) (r := 3) (by decide) h1126 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1128 := split_prime (n := 252185157) (s := 483389920) (p := 37) (r := 3) (by decide) h1127 (fun _ => h1108)
  have h1129 := split_prime (n := 252185157) (s := 483389920) (p := 35) (r := 3) (by decide) h1128 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1130 := split_prime (n := 252185157) (s := 483389920) (p := 33) (r := 3) (by decide) h1129 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1131 := split_prime (n := 252185157) (s := 483389920) (p := 31) (r := 3) (by decide) h1130 (fun _ => h1107)
  have h1132 := split_prime (n := 252185157) (s := 483389920) (p := 29) (r := 3) (by decide) h1131 (fun _ => h1106)
  have h1133 := split_prime (n := 252185157) (s := 483389920) (p := 27) (r := 3) (by decide) h1132 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1134 := split_prime (n := 252185157) (s := 483389920) (p := 25) (r := 3) (by decide) h1133 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1135 := split_jump (n := 252185157) (s := 483389920) (p := 21) (B := 23) (r := 3) (by decide) (by decide) h1134
  have h1136 := power 13272903 24169496 19 2 4 (by decide +kernel)
  have h1137 := split_power (n := 13272903) (s := 24169496) (p := 19) (e := 1) (r := 4) h1135 h1136
  have h1138 := power 305276769 580067904 29 1 3 (by decide +kernel)
  have h1139 := power 305276769 580067904 31 1 3 (by decide +kernel)
  have h1140 := power 305276769 580067904 37 1 3 (by decide +kernel)
  have h1141 := power 305276769 580067904 41 1 3 (by decide +kernel)
  have h1142 := power 305276769 580067904 43 1 3 (by decide +kernel)
  have h1143 := power 305276769 580067904 47 1 3 (by decide +kernel)
  have h1144 := scan 305276769 580067904 49 4 (by decide +kernel)
  have h1145 := split_prime (n := 305276769) (s := 580067904) (p := 47) (r := 3) (by decide) h1144 (fun _ => h1143)
  have h1146 := split_prime (n := 305276769) (s := 580067904) (p := 45) (r := 3) (by decide) h1145 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1147 := split_prime (n := 305276769) (s := 580067904) (p := 43) (r := 3) (by decide) h1146 (fun _ => h1142)
  have h1148 := split_prime (n := 305276769) (s := 580067904) (p := 41) (r := 3) (by decide) h1147 (fun _ => h1141)
  have h1149 := split_prime (n := 305276769) (s := 580067904) (p := 39) (r := 3) (by decide) h1148 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1150 := split_prime (n := 305276769) (s := 580067904) (p := 37) (r := 3) (by decide) h1149 (fun _ => h1140)
  have h1151 := split_prime (n := 305276769) (s := 580067904) (p := 35) (r := 3) (by decide) h1150 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1152 := split_prime (n := 305276769) (s := 580067904) (p := 33) (r := 3) (by decide) h1151 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1153 := split_prime (n := 305276769) (s := 580067904) (p := 31) (r := 3) (by decide) h1152 (fun _ => h1139)
  have h1154 := split_prime (n := 305276769) (s := 580067904) (p := 29) (r := 3) (by decide) h1153 (fun _ => h1138)
  have h1155 := split_prime (n := 305276769) (s := 580067904) (p := 27) (r := 3) (by decide) h1154 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1156 := split_prime (n := 305276769) (s := 580067904) (p := 25) (r := 3) (by decide) h1155 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1157 := power 13272903 24169496 23 2 4 (by decide +kernel)
  have h1158 := split_power (n := 13272903) (s := 24169496) (p := 23) (e := 1) (r := 4) h1156 h1157
  have h1159 := power 384914187 725084880 31 1 3 (by decide +kernel)
  have h1160 := power 384914187 725084880 37 1 3 (by decide +kernel)
  have h1161 := power 384914187 725084880 41 1 3 (by decide +kernel)
  have h1162 := scan 384914187 725084880 43 4 (by decide +kernel)
  have h1163 := split_prime (n := 384914187) (s := 725084880) (p := 41) (r := 3) (by decide) h1162 (fun _ => h1161)
  have h1164 := split_prime (n := 384914187) (s := 725084880) (p := 39) (r := 3) (by decide) h1163 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1165 := split_prime (n := 384914187) (s := 725084880) (p := 37) (r := 3) (by decide) h1164 (fun _ => h1160)
  have h1166 := split_prime (n := 384914187) (s := 725084880) (p := 35) (r := 3) (by decide) h1165 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1167 := split_prime (n := 384914187) (s := 725084880) (p := 33) (r := 3) (by decide) h1166 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1168 := split_prime (n := 384914187) (s := 725084880) (p := 31) (r := 3) (by decide) h1167 (fun _ => h1159)
  have h1169 := power 13272903 24169496 29 2 4 (by decide +kernel)
  have h1170 := split_power (n := 13272903) (s := 24169496) (p := 29) (e := 1) (r := 4) h1168 h1169
  have h1171 := power 411459993 773423872 37 1 3 (by decide +kernel)
  have h1172 := power 411459993 773423872 41 1 3 (by decide +kernel)
  have h1173 := scan 411459993 773423872 43 4 (by decide +kernel)
  have h1174 := split_prime (n := 411459993) (s := 773423872) (p := 41) (r := 3) (by decide) h1173 (fun _ => h1172)
  have h1175 := split_prime (n := 411459993) (s := 773423872) (p := 39) (r := 3) (by decide) h1174 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1176 := split_prime (n := 411459993) (s := 773423872) (p := 37) (r := 3) (by decide) h1175 (fun _ => h1171)
  have h1177 := split_prime (n := 411459993) (s := 773423872) (p := 35) (r := 3) (by decide) h1176 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1178 := split_prime (n := 411459993) (s := 773423872) (p := 33) (r := 3) (by decide) h1177 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1179 := power 13272903 24169496 31 2 4 (by decide +kernel)
  have h1180 := split_power (n := 13272903) (s := 24169496) (p := 31) (e := 1) (r := 4) h1178 h1179
  have h1181 := scan 13272903 24169496 33 5 (by decide +kernel)
  have h1182 := split_prime (n := 13272903) (s := 24169496) (p := 31) (r := 4) (by decide) h1181 (fun _ => h1180)
  have h1183 := split_prime (n := 13272903) (s := 24169496) (p := 29) (r := 4) (by decide) h1182 (fun _ => h1170)
  have h1184 := split_prime (n := 13272903) (s := 24169496) (p := 27) (r := 4) (by decide) h1183 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1185 := split_prime (n := 13272903) (s := 24169496) (p := 25) (r := 4) (by decide) h1184 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1186 := split_prime (n := 13272903) (s := 24169496) (p := 23) (r := 4) (by decide) h1185 (fun _ => h1158)
  have h1187 := split_prime (n := 13272903) (s := 24169496) (p := 21) (r := 4) (by decide) h1186 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1188 := split_prime (n := 13272903) (s := 24169496) (p := 19) (r := 4) (by decide) h1187 (fun _ => h1137)
  have h1189 := power 45927 78728 17 3 5 (by decide +kernel)
  have h1190 := split_power (n := 45927) (s := 78728) (p := 17) (e := 2) (r := 5) h1188 h1189
  have h1191 := split_power (n := 45927) (s := 78728) (p := 17) (e := 1) (r := 5) h1105 h1190
  have h1192 := power 582032871 1133683200 41 1 2 (by decide +kernel)
  have h1193 := power 582032871 1133683200 43 1 2 (by decide +kernel)
  have h1194 := power 582032871 1133683200 47 1 2 (by decide +kernel)
  have h1195 := power 582032871 1133683200 53 1 2 (by decide +kernel)
  have h1196 := power 582032871 1133683200 59 1 2 (by decide +kernel)
  have h1197 := power 582032871 1133683200 61 1 2 (by decide +kernel)
  have h1198 := power 582032871 1133683200 67 1 2 (by decide +kernel)
  have h1199 := power 582032871 1133683200 71 1 2 (by decide +kernel)
  have h1200 := scan 582032871 1133683200 73 3 (by decide +kernel)
  have h1201 := split_prime (n := 582032871) (s := 1133683200) (p := 71) (r := 2) (by decide) h1200 (fun _ => h1199)
  have h1202 := split_prime (n := 582032871) (s := 1133683200) (p := 69) (r := 2) (by decide) h1201 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h1203 := split_prime (n := 582032871) (s := 1133683200) (p := 67) (r := 2) (by decide) h1202 (fun _ => h1198)
  have h1204 := split_prime (n := 582032871) (s := 1133683200) (p := 65) (r := 2) (by decide) h1203 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h1205 := split_prime (n := 582032871) (s := 1133683200) (p := 63) (r := 2) (by decide) h1204 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h1206 := split_prime (n := 582032871) (s := 1133683200) (p := 61) (r := 2) (by decide) h1205 (fun _ => h1197)
  have h1207 := split_prime (n := 582032871) (s := 1133683200) (p := 59) (r := 2) (by decide) h1206 (fun _ => h1196)
  have h1208 := split_prime (n := 582032871) (s := 1133683200) (p := 57) (r := 2) (by decide) h1207 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h1209 := split_prime (n := 582032871) (s := 1133683200) (p := 55) (r := 2) (by decide) h1208 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h1210 := split_prime (n := 582032871) (s := 1133683200) (p := 53) (r := 2) (by decide) h1209 (fun _ => h1195)
  have h1211 := split_prime (n := 582032871) (s := 1133683200) (p := 51) (r := 2) (by decide) h1210 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h1212 := split_prime (n := 582032871) (s := 1133683200) (p := 49) (r := 2) (by decide) h1211 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h1213 := split_prime (n := 582032871) (s := 1133683200) (p := 47) (r := 2) (by decide) h1212 (fun _ => h1194)
  have h1214 := split_prime (n := 582032871) (s := 1133683200) (p := 45) (r := 2) (by decide) h1213 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1215 := split_prime (n := 582032871) (s := 1133683200) (p := 43) (r := 2) (by decide) h1214 (fun _ => h1193)
  have h1216 := split_prime (n := 582032871) (s := 1133683200) (p := 41) (r := 2) (by decide) h1215 (fun _ => h1192)
  have h1217 := split_prime (n := 582032871) (s := 1133683200) (p := 39) (r := 2) (by decide) h1216 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1218 := split_jump (n := 582032871) (s := 1133683200) (p := 31) (B := 37) (r := 2) (by decide) (by decide) h1217
  have h1219 := power 20070099 37789440 29 2 3 (by decide +kernel)
  have h1220 := split_power (n := 20070099) (s := 37789440) (p := 29) (e := 1) (r := 3) h1218 h1219
  have h1221 := power 622173069 1209262080 37 1 2 (by decide +kernel)
  have h1222 := power 622173069 1209262080 41 1 2 (by decide +kernel)
  have h1223 := power 622173069 1209262080 43 1 2 (by decide +kernel)
  have h1224 := power 622173069 1209262080 47 1 2 (by decide +kernel)
  have h1225 := power 622173069 1209262080 53 1 2 (by decide +kernel)
  have h1226 := power 622173069 1209262080 59 1 2 (by decide +kernel)
  have h1227 := power 622173069 1209262080 61 1 2 (by decide +kernel)
  have h1228 := power 622173069 1209262080 67 1 2 (by decide +kernel)
  have h1229 := power 622173069 1209262080 71 1 2 (by decide +kernel)
  have h1230 := scan 622173069 1209262080 73 3 (by decide +kernel)
  have h1231 := split_prime (n := 622173069) (s := 1209262080) (p := 71) (r := 2) (by decide) h1230 (fun _ => h1229)
  have h1232 := split_prime (n := 622173069) (s := 1209262080) (p := 69) (r := 2) (by decide) h1231 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h1233 := split_prime (n := 622173069) (s := 1209262080) (p := 67) (r := 2) (by decide) h1232 (fun _ => h1228)
  have h1234 := split_prime (n := 622173069) (s := 1209262080) (p := 65) (r := 2) (by decide) h1233 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h1235 := split_prime (n := 622173069) (s := 1209262080) (p := 63) (r := 2) (by decide) h1234 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h1236 := split_prime (n := 622173069) (s := 1209262080) (p := 61) (r := 2) (by decide) h1235 (fun _ => h1227)
  have h1237 := split_prime (n := 622173069) (s := 1209262080) (p := 59) (r := 2) (by decide) h1236 (fun _ => h1226)
  have h1238 := split_prime (n := 622173069) (s := 1209262080) (p := 57) (r := 2) (by decide) h1237 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h1239 := split_prime (n := 622173069) (s := 1209262080) (p := 55) (r := 2) (by decide) h1238 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h1240 := split_prime (n := 622173069) (s := 1209262080) (p := 53) (r := 2) (by decide) h1239 (fun _ => h1225)
  have h1241 := split_prime (n := 622173069) (s := 1209262080) (p := 51) (r := 2) (by decide) h1240 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h1242 := split_prime (n := 622173069) (s := 1209262080) (p := 49) (r := 2) (by decide) h1241 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h1243 := split_prime (n := 622173069) (s := 1209262080) (p := 47) (r := 2) (by decide) h1242 (fun _ => h1224)
  have h1244 := split_prime (n := 622173069) (s := 1209262080) (p := 45) (r := 2) (by decide) h1243 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1245 := split_prime (n := 622173069) (s := 1209262080) (p := 43) (r := 2) (by decide) h1244 (fun _ => h1223)
  have h1246 := split_prime (n := 622173069) (s := 1209262080) (p := 41) (r := 2) (by decide) h1245 (fun _ => h1222)
  have h1247 := split_prime (n := 622173069) (s := 1209262080) (p := 39) (r := 2) (by decide) h1246 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1248 := split_prime (n := 622173069) (s := 1209262080) (p := 37) (r := 2) (by decide) h1247 (fun _ => h1221)
  have h1249 := split_prime (n := 622173069) (s := 1209262080) (p := 35) (r := 2) (by decide) h1248 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1250 := split_jump (n := 622173069) (s := 1209262080) (p := 33) (B := 33) (r := 2) (by decide) (by decide) h1249
  have h1251 := power 20070099 37789440 31 2 3 (by decide +kernel)
  have h1252 := split_power (n := 20070099) (s := 37789440) (p := 31) (e := 1) (r := 3) h1250 h1251
  have h1253 := power 20070099 37789440 37 1 3 (by decide +kernel)
  have h1254 := power 20070099 37789440 41 1 3 (by decide +kernel)
  have h1255 := power 863014257 1662735360 47 1 2 (by decide +kernel)
  have h1256 := scan 863014257 1662735360 49 3 (by decide +kernel)
  have h1257 := split_prime (n := 863014257) (s := 1662735360) (p := 47) (r := 2) (by decide) h1256 (fun _ => h1255)
  have h1258 := split_prime (n := 863014257) (s := 1662735360) (p := 45) (r := 2) (by decide) h1257 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1259 := power 20070099 37789440 43 2 3 (by decide +kernel)
  have h1260 := split_power (n := 20070099) (s := 37789440) (p := 43) (e := 1) (r := 3) h1258 h1259
  have h1261 := power 20070099 37789440 47 1 3 (by decide +kernel)
  have h1262 := scan 20070099 37789440 49 4 (by decide +kernel)
  have h1263 := split_prime (n := 20070099) (s := 37789440) (p := 47) (r := 3) (by decide) h1262 (fun _ => h1261)
  have h1264 := split_prime (n := 20070099) (s := 37789440) (p := 45) (r := 3) (by decide) h1263 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1265 := split_prime (n := 20070099) (s := 37789440) (p := 43) (r := 3) (by decide) h1264 (fun _ => h1260)
  have h1266 := split_prime (n := 20070099) (s := 37789440) (p := 41) (r := 3) (by decide) h1265 (fun _ => h1254)
  have h1267 := split_prime (n := 20070099) (s := 37789440) (p := 39) (r := 3) (by decide) h1266 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1268 := split_prime (n := 20070099) (s := 37789440) (p := 37) (r := 3) (by decide) h1267 (fun _ => h1253)
  have h1269 := split_prime (n := 20070099) (s := 37789440) (p := 35) (r := 3) (by decide) h1268 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1270 := split_prime (n := 20070099) (s := 37789440) (p := 33) (r := 3) (by decide) h1269 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1271 := split_prime (n := 20070099) (s := 37789440) (p := 31) (r := 3) (by decide) h1270 (fun _ => h1252)
  have h1272 := split_prime (n := 20070099) (s := 37789440) (p := 29) (r := 3) (by decide) h1271 (fun _ => h1220)
  have h1273 := split_prime (n := 20070099) (s := 37789440) (p := 27) (r := 3) (by decide) h1272 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1274 := split_prime (n := 20070099) (s := 37789440) (p := 25) (r := 3) (by decide) h1273 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1275 := power 461612277 870731680 29 1 3 (by decide +kernel)
  have h1276 := power 461612277 870731680 31 1 3 (by decide +kernel)
  have h1277 := power 461612277 870731680 37 1 3 (by decide +kernel)
  have h1278 := power 461612277 870731680 41 1 3 (by decide +kernel)
  have h1279 := scan 461612277 870731680 43 4 (by decide +kernel)
  have h1280 := split_prime (n := 461612277) (s := 870731680) (p := 41) (r := 3) (by decide) h1279 (fun _ => h1278)
  have h1281 := split_prime (n := 461612277) (s := 870731680) (p := 39) (r := 3) (by decide) h1280 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1282 := split_prime (n := 461612277) (s := 870731680) (p := 37) (r := 3) (by decide) h1281 (fun _ => h1277)
  have h1283 := split_prime (n := 461612277) (s := 870731680) (p := 35) (r := 3) (by decide) h1282 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1284 := split_prime (n := 461612277) (s := 870731680) (p := 33) (r := 3) (by decide) h1283 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1285 := split_prime (n := 461612277) (s := 870731680) (p := 31) (r := 3) (by decide) h1284 (fun _ => h1276)
  have h1286 := split_prime (n := 461612277) (s := 870731680) (p := 29) (r := 3) (by decide) h1285 (fun _ => h1275)
  have h1287 := split_prime (n := 461612277) (s := 870731680) (p := 27) (r := 3) (by decide) h1286 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1288 := split_prime (n := 461612277) (s := 870731680) (p := 25) (r := 3) (by decide) h1287 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1289 := power 872613 1574560 23 3 4 (by decide +kernel)
  have h1290 := split_power (n := 872613) (s := 1574560) (p := 23) (e := 2) (r := 4) h1288 h1289
  have h1291 := split_power (n := 872613) (s := 1574560) (p := 23) (e := 1) (r := 4) h1274 h1290
  have h1292 := power 784479087 1511577600 37 1 2 (by decide +kernel)
  have h1293 := power 784479087 1511577600 41 1 2 (by decide +kernel)
  have h1294 := power 784479087 1511577600 43 1 2 (by decide +kernel)
  have h1295 := power 784479087 1511577600 47 1 2 (by decide +kernel)
  have h1296 := scan 784479087 1511577600 49 3 (by decide +kernel)
  have h1297 := split_prime (n := 784479087) (s := 1511577600) (p := 47) (r := 2) (by decide) h1296 (fun _ => h1295)
  have h1298 := split_prime (n := 784479087) (s := 1511577600) (p := 45) (r := 2) (by decide) h1297 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h1299 := split_prime (n := 784479087) (s := 1511577600) (p := 43) (r := 2) (by decide) h1298 (fun _ => h1294)
  have h1300 := split_prime (n := 784479087) (s := 1511577600) (p := 41) (r := 2) (by decide) h1299 (fun _ => h1293)
  have h1301 := split_prime (n := 784479087) (s := 1511577600) (p := 39) (r := 2) (by decide) h1300 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1302 := split_prime (n := 784479087) (s := 1511577600) (p := 37) (r := 2) (by decide) h1301 (fun _ => h1292)
  have h1303 := split_prime (n := 784479087) (s := 1511577600) (p := 35) (r := 2) (by decide) h1302 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1304 := split_prime (n := 784479087) (s := 1511577600) (p := 33) (r := 2) (by decide) h1303 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1305 := power 25305777 47236800 31 2 3 (by decide +kernel)
  have h1306 := split_power (n := 25305777) (s := 47236800) (p := 31) (e := 1) (r := 3) h1304 h1305
  have h1307 := power 25305777 47236800 37 1 3 (by decide +kernel)
  have h1308 := power 25305777 47236800 41 1 3 (by decide +kernel)
  have h1309 := power 25305777 47236800 43 1 3 (by decide +kernel)
  have h1310 := scan 25305777 47236800 45 4 (by decide +kernel)
  have h1311 := split_prime (n := 25305777) (s := 47236800) (p := 43) (r := 3) (by decide) h1310 (fun _ => h1309)
  have h1312 := split_prime (n := 25305777) (s := 47236800) (p := 41) (r := 3) (by decide) h1311 (fun _ => h1308)
  have h1313 := split_prime (n := 25305777) (s := 47236800) (p := 39) (r := 3) (by decide) h1312 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1314 := split_prime (n := 25305777) (s := 47236800) (p := 37) (r := 3) (by decide) h1313 (fun _ => h1307)
  have h1315 := split_prime (n := 25305777) (s := 47236800) (p := 35) (r := 3) (by decide) h1314 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1316 := split_prime (n := 25305777) (s := 47236800) (p := 33) (r := 3) (by decide) h1315 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1317 := split_prime (n := 25305777) (s := 47236800) (p := 31) (r := 3) (by decide) h1316 (fun _ => h1306)
  have h1318 := power 733867533 1371441760 31 1 3 (by decide +kernel)
  have h1319 := scan 733867533 1371441760 33 4 (by decide +kernel)
  have h1320 := split_prime (n := 733867533) (s := 1371441760) (p := 31) (r := 3) (by decide) h1319 (fun _ => h1318)
  have h1321 := power 872613 1574560 29 3 4 (by decide +kernel)
  have h1322 := split_power (n := 872613) (s := 1574560) (p := 29) (e := 2) (r := 4) h1320 h1321
  have h1323 := split_power (n := 872613) (s := 1574560) (p := 29) (e := 1) (r := 4) h1317 h1322
  have h1324 := power 27051003 50385920 37 1 3 (by decide +kernel)
  have h1325 := power 27051003 50385920 41 1 3 (by decide +kernel)
  have h1326 := scan 27051003 50385920 43 4 (by decide +kernel)
  have h1327 := split_prime (n := 27051003) (s := 50385920) (p := 41) (r := 3) (by decide) h1326 (fun _ => h1325)
  have h1328 := split_prime (n := 27051003) (s := 50385920) (p := 39) (r := 3) (by decide) h1327 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h1329 := split_prime (n := 27051003) (s := 50385920) (p := 37) (r := 3) (by decide) h1328 (fun _ => h1324)
  have h1330 := split_prime (n := 27051003) (s := 50385920) (p := 35) (r := 3) (by decide) h1329 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h1331 := split_prime (n := 27051003) (s := 50385920) (p := 33) (r := 3) (by decide) h1330 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h1332 := power 872613 1574560 31 2 4 (by decide +kernel)
  have h1333 := split_power (n := 872613) (s := 1574560) (p := 31) (e := 1) (r := 4) h1331 h1332
  have h1334 := scan 872613 1574560 33 5 (by decide +kernel)
  have h1335 := split_prime (n := 872613) (s := 1574560) (p := 31) (r := 4) (by decide) h1334 (fun _ => h1333)
  have h1336 := split_prime (n := 872613) (s := 1574560) (p := 29) (r := 4) (by decide) h1335 (fun _ => h1323)
  have h1337 := split_prime (n := 872613) (s := 1574560) (p := 27) (r := 4) (by decide) h1336 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1338 := split_prime (n := 872613) (s := 1574560) (p := 25) (r := 4) (by decide) h1337 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1339 := split_prime (n := 872613) (s := 1574560) (p := 23) (r := 4) (by decide) h1338 (fun _ => h1291)
  have h1340 := split_prime (n := 872613) (s := 1574560) (p := 21) (r := 4) (by decide) h1339 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1341 := power 381331881 719888832 29 1 3 (by decide +kernel)
  have h1342 := power 381331881 719888832 31 1 3 (by decide +kernel)
  have h1343 := scan 381331881 719888832 33 4 (by decide +kernel)
  have h1344 := split_prime (n := 381331881) (s := 719888832) (p := 31) (r := 3) (by decide) h1343 (fun _ => h1342)
  have h1345 := split_prime (n := 381331881) (s := 719888832) (p := 29) (r := 3) (by decide) h1344 (fun _ => h1341)
  have h1346 := split_prime (n := 381331881) (s := 719888832) (p := 27) (r := 3) (by decide) h1345 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1347 := split_prime (n := 381331881) (s := 719888832) (p := 25) (r := 3) (by decide) h1346 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1348 := power 16579647 29995368 23 2 4 (by decide +kernel)
  have h1349 := split_power (n := 16579647) (s := 29995368) (p := 23) (e := 1) (r := 4) h1347 h1348
  have h1350 := power 16579647 29995368 29 1 4 (by decide +kernel)
  have h1351 := scan 16579647 29995368 31 5 (by decide +kernel)
  have h1352 := split_prime (n := 16579647) (s := 29995368) (p := 29) (r := 4) (by decide) h1351 (fun _ => h1350)
  have h1353 := split_prime (n := 16579647) (s := 29995368) (p := 27) (r := 4) (by decide) h1352 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1354 := split_prime (n := 16579647) (s := 29995368) (p := 25) (r := 4) (by decide) h1353 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1355 := split_prime (n := 16579647) (s := 29995368) (p := 23) (r := 4) (by decide) h1354 (fun _ => h1349)
  have h1356 := split_prime (n := 16579647) (s := 29995368) (p := 21) (r := 4) (by decide) h1355 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1357 := power 45927 78728 19 3 5 (by decide +kernel)
  have h1358 := split_power (n := 45927) (s := 78728) (p := 19) (e := 2) (r := 5) h1356 h1357
  have h1359 := split_power (n := 45927) (s := 78728) (p := 19) (e := 1) (r := 5) h1340 h1358
  have h1360 := scan 949632579 1813893120 33 3 (by decide +kernel)
  have h1361 := power 30633309 56684160 31 2 3 (by decide +kernel)
  have h1362 := split_power (n := 30633309) (s := 56684160) (p := 31) (e := 1) (r := 3) h1360 h1361
  have h1363 := scan 30633309 56684160 33 4 (by decide +kernel)
  have h1364 := split_prime (n := 30633309) (s := 56684160) (p := 31) (r := 3) (by decide) h1363 (fun _ => h1362)
  have h1365 := power 1056321 1889472 29 2 4 (by decide +kernel)
  have h1366 := split_power (n := 1056321) (s := 1889472) (p := 29) (e := 1) (r := 4) h1364 h1365
  have h1367 := power 1056321 1889472 31 1 4 (by decide +kernel)
  have h1368 := scan 1056321 1889472 33 5 (by decide +kernel)
  have h1369 := split_prime (n := 1056321) (s := 1889472) (p := 31) (r := 4) (by decide) h1368 (fun _ => h1367)
  have h1370 := split_prime (n := 1056321) (s := 1889472) (p := 29) (r := 4) (by decide) h1369 (fun _ => h1366)
  have h1371 := split_prime (n := 1056321) (s := 1889472) (p := 27) (r := 4) (by decide) h1370 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1372 := split_prime (n := 1056321) (s := 1889472) (p := 25) (r := 4) (by decide) h1371 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1373 := power 24295383 43536584 29 1 4 (by decide +kernel)
  have h1374 := scan 24295383 43536584 31 5 (by decide +kernel)
  have h1375 := split_prime (n := 24295383) (s := 43536584) (p := 29) (r := 4) (by decide) h1374 (fun _ => h1373)
  have h1376 := split_prime (n := 24295383) (s := 43536584) (p := 27) (r := 4) (by decide) h1375 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h1377 := split_prime (n := 24295383) (s := 43536584) (p := 25) (r := 4) (by decide) h1376 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h1378 := power 45927 78728 23 3 5 (by decide +kernel)
  have h1379 := split_power (n := 45927) (s := 78728) (p := 23) (e := 2) (r := 5) h1377 h1378
  have h1380 := split_power (n := 45927) (s := 78728) (p := 23) (e := 1) (r := 5) h1372 h1379
  have h1381 := scan 45927 78728 25 6 (by decide +kernel)
  have h1382 := split_prime (n := 45927) (s := 78728) (p := 23) (r := 5) (by decide) h1381 (fun _ => h1380)
  have h1383 := split_prime (n := 45927) (s := 78728) (p := 21) (r := 5) (by decide) h1382 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h1384 := split_prime (n := 45927) (s := 78728) (p := 19) (r := 5) (by decide) h1383 (fun _ => h1359)
  have h1385 := split_prime (n := 45927) (s := 78728) (p := 17) (r := 5) (by decide) h1384 (fun _ => h1191)
  have h1386 := split_prime (n := 45927) (s := 78728) (p := 15) (r := 5) (by decide) h1385 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h1387 := split_prime (n := 45927) (s := 78728) (p := 13) (r := 5) (by decide) h1386 (fun _ => h878)
  have h1388 := split_prime (n := 45927) (s := 78728) (p := 11) (r := 5) (by decide) h1387 (fun _ => h762)
  have h1389 := split_prime (n := 45927) (s := 78728) (p := 9) (r := 5) (by decide) h1388 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h1389

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem multipleSevens : (State.power 6561 9841 7 2 6).Closed := by
  let scan (n s p r : ℕ) := @automatic_sound 1500 (.scan n s p r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (.power n s p e r)
  have h1 := power 321489 560937 11 1 5 (by decide +kernel)
  have h2 := power 321489 560937 13 1 5 (by decide +kernel)
  have h3 := power 5465313 10096866 19 1 4 (by decide +kernel)
  have h4 := power 5465313 10096866 23 1 4 (by decide +kernel)
  have h5 := power 5465313 10096866 29 1 4 (by decide +kernel)
  have h6 := power 5465313 10096866 31 1 4 (by decide +kernel)
  have h7 := scan 5465313 10096866 33 5 (by decide +kernel)
  have h8 := split_prime (n := 5465313) (s := 10096866) (p := 31) (r := 4) (by decide) h7 (fun _ => h6)
  have h9 := split_prime (n := 5465313) (s := 10096866) (p := 29) (r := 4) (by decide) h8 (fun _ => h5)
  have h10 := split_prime (n := 5465313) (s := 10096866) (p := 27) (r := 4) (by decide) h9 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h11 := split_prime (n := 5465313) (s := 10096866) (p := 25) (r := 4) (by decide) h10 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h12 := split_prime (n := 5465313) (s := 10096866) (p := 23) (r := 4) (by decide) h11 (fun _ => h4)
  have h13 := split_prime (n := 5465313) (s := 10096866) (p := 21) (r := 4) (by decide) h12 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h14 := split_prime (n := 5465313) (s := 10096866) (p := 19) (r := 4) (by decide) h13 (fun _ => h3)
  have h15 := power 321489 560937 17 2 5 (by decide +kernel)
  have h16 := split_power (n := 321489) (s := 560937) (p := 17) (e := 1) (r := 5) h14 h15
  have h17 := power 321489 560937 19 1 5 (by decide +kernel)
  have h18 := power 214433163 403874640 31 1 3 (by decide +kernel)
  have h19 := power 214433163 403874640 37 1 3 (by decide +kernel)
  have h20 := scan 214433163 403874640 39 4 (by decide +kernel)
  have h21 := split_prime (n := 214433163) (s := 403874640) (p := 37) (r := 3) (by decide) h20 (fun _ => h19)
  have h22 := split_prime (n := 214433163) (s := 403874640) (p := 35) (r := 3) (by decide) h21 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h23 := split_prime (n := 214433163) (s := 403874640) (p := 33) (r := 3) (by decide) h22 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h24 := split_prime (n := 214433163) (s := 403874640) (p := 31) (r := 3) (by decide) h23 (fun _ => h18)
  have h25 := power 7394247 13462488 29 2 4 (by decide +kernel)
  have h26 := split_power (n := 7394247) (s := 13462488) (p := 29) (e := 1) (r := 4) h24 h25
  have h27 := power 7394247 13462488 31 1 4 (by decide +kernel)
  have h28 := scan 7394247 13462488 33 5 (by decide +kernel)
  have h29 := split_prime (n := 7394247) (s := 13462488) (p := 31) (r := 4) (by decide) h28 (fun _ => h27)
  have h30 := split_prime (n := 7394247) (s := 13462488) (p := 29) (r := 4) (by decide) h29 (fun _ => h26)
  have h31 := split_prime (n := 7394247) (s := 13462488) (p := 27) (r := 4) (by decide) h30 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h32 := split_prime (n := 7394247) (s := 13462488) (p := 25) (r := 4) (by decide) h31 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h33 := power 321489 560937 23 2 5 (by decide +kernel)
  have h34 := split_power (n := 321489) (s := 560937) (p := 23) (e := 1) (r := 5) h32 h33
  have h35 := scan 321489 560937 25 6 (by decide +kernel)
  have h36 := split_prime (n := 321489) (s := 560937) (p := 23) (r := 5) (by decide) h35 (fun _ => h34)
  have h37 := split_prime (n := 321489) (s := 560937) (p := 21) (r := 5) (by decide) h36 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h38 := split_prime (n := 321489) (s := 560937) (p := 19) (r := 5) (by decide) h37 (fun _ => h17)
  have h39 := split_prime (n := 321489) (s := 560937) (p := 17) (r := 5) (by decide) h38 (fun _ => h16)
  have h40 := split_prime (n := 321489) (s := 560937) (p := 15) (r := 5) (by decide) h39 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h41 := split_prime (n := 321489) (s := 560937) (p := 13) (r := 5) (by decide) h40 (fun _ => h2)
  have h42 := split_prime (n := 321489) (s := 560937) (p := 11) (r := 5) (by decide) h41 (fun _ => h1)
  have h43 := split_prime (n := 321489) (s := 560937) (p := 9) (r := 5) (by decide) h42 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h44 := power 2250423 3936400 11 1 5 (by decide +kernel)
  have h45 := power 2250423 3936400 13 1 5 (by decide +kernel)
  have h46 := power 2250423 3936400 17 1 5 (by decide +kernel)
  have h47 := power 42758037 78728000 23 1 4 (by decide +kernel)
  have h48 := power 42758037 78728000 29 1 4 (by decide +kernel)
  have h49 := power 42758037 78728000 31 1 4 (by decide +kernel)
  have h50 := scan 42758037 78728000 33 5 (by decide +kernel)
  have h51 := split_prime (n := 42758037) (s := 78728000) (p := 31) (r := 4) (by decide) h50 (fun _ => h49)
  have h52 := split_prime (n := 42758037) (s := 78728000) (p := 29) (r := 4) (by decide) h51 (fun _ => h48)
  have h53 := split_prime (n := 42758037) (s := 78728000) (p := 27) (r := 4) (by decide) h52 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h54 := split_prime (n := 42758037) (s := 78728000) (p := 25) (r := 4) (by decide) h53 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h55 := split_prime (n := 42758037) (s := 78728000) (p := 23) (r := 4) (by decide) h54 (fun _ => h47)
  have h56 := split_prime (n := 42758037) (s := 78728000) (p := 21) (r := 4) (by decide) h55 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h57 := power 2250423 3936400 19 2 5 (by decide +kernel)
  have h58 := split_power (n := 2250423) (s := 3936400) (p := 19) (e := 1) (r := 5) h56 h57
  have h59 := power 51759729 94473600 29 1 4 (by decide +kernel)
  have h60 := power 51759729 94473600 31 1 4 (by decide +kernel)
  have h61 := scan 51759729 94473600 33 5 (by decide +kernel)
  have h62 := split_prime (n := 51759729) (s := 94473600) (p := 31) (r := 4) (by decide) h61 (fun _ => h60)
  have h63 := split_prime (n := 51759729) (s := 94473600) (p := 29) (r := 4) (by decide) h62 (fun _ => h59)
  have h64 := split_prime (n := 51759729) (s := 94473600) (p := 27) (r := 4) (by decide) h63 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h65 := split_prime (n := 51759729) (s := 94473600) (p := 25) (r := 4) (by decide) h64 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h66 := power 2250423 3936400 23 2 5 (by decide +kernel)
  have h67 := split_power (n := 2250423) (s := 3936400) (p := 23) (e := 1) (r := 5) h65 h66
  have h68 := scan 2250423 3936400 25 6 (by decide +kernel)
  have h69 := split_prime (n := 2250423) (s := 3936400) (p := 23) (r := 5) (by decide) h68 (fun _ => h67)
  have h70 := split_prime (n := 2250423) (s := 3936400) (p := 21) (r := 5) (by decide) h69 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h71 := split_prime (n := 2250423) (s := 3936400) (p := 19) (r := 5) (by decide) h70 (fun _ => h58)
  have h72 := split_prime (n := 2250423) (s := 3936400) (p := 17) (r := 5) (by decide) h71 (fun _ => h46)
  have h73 := split_prime (n := 2250423) (s := 3936400) (p := 15) (r := 5) (by decide) h72 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h74 := split_prime (n := 2250423) (s := 3936400) (p := 13) (r := 5) (by decide) h73 (fun _ => h45)
  have h75 := split_prime (n := 2250423) (s := 3936400) (p := 11) (r := 5) (by decide) h74 (fun _ => h44)
  have h76 := split_prime (n := 2250423) (s := 3936400) (p := 9) (r := 5) (by decide) h75 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h77 := power 6561 9841 7 4 6 (by decide +kernel)
  have h78 := split_power (n := 6561) (s := 9841) (p := 7) (e := 3) (r := 6) h76 h77
  have h79 := split_power (n := 6561) (s := 9841) (p := 7) (e := 2) (r := 6) h43 h78
  exact h79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small
  apply noFiveTinyImpossible (allowed := fun n => n = 9) _ (by omega) noFive base prime coprime largest
    (by omega) odd many count deficiency primeEq bound positive small
  intro r _ _ hr
  have eq : r = 7 := by omega
  rw [value, eq]
  exact split_prime (n := 6561) (s := 9841) (p := 7) (r := 6) (by decide) withoutSeven
    (fun _ => split_power (n := 6561) (s := 9841) (p := 7) (e := 1) (r := 6)
      singleSeven multipleSevens)
