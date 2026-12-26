import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

/-
The exponent of 3 is 9 and there are 9 distinct primes. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel using Maurizio Parton's reduction (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

namespace OddWeirdNineNinePrimeSearchCoordinates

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


end OddWeirdNineNinePrimeSearchCoordinates

namespace OddWeirdNineNinePrimeSearchCoordinates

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

end OddWeirdNineNinePrimeSearchCoordinates


/-
Exception classification for the valuation-15 odd primitive-abundant slice.
Prepared for Maurizio Parton, 2026-11-30. Apache-2.0.

The sound search calculus is adapted from the verified OddWeirdNineNinePrimeSearchCoordinates.Core
module (itself extending H4, PR #149992). Here the rejected predicate excludes
the listed cofactor values, and a new terminal rule recognizes those values.
The generator remains untrusted; each finite certificate is checked in Lean.
-/

namespace OddWeirdNineNinePrimeSearchCoordinates
theorem tailMinimum_mono_length {p : ℕ} (hp : 1≤p) : Monotone (tailMinimum p) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r using Nat.twoStepInduction generalizing p with
  | zero => simp only [tailMinimum]; nlinarith
  | one => simp only [tailMinimum]; nlinarith
  | more r ih₁ ih₂ => exact Nat.mul_le_mul_left p (ih₂ (by omega))

end OddWeirdNineNinePrimeSearchCoordinates

namespace OddWeirdNineNinePrimeSearchCoordinates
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

end OddWeirdNineNinePrimeSearchCoordinates

namespace OddWeirdNineNinePrimeSearchCoordinates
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

end OddWeirdNineNinePrimeSearchCoordinates






namespace OddWeirdNineNinePrimeSearchTerminal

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

end OddWeirdNineNinePrimeSearchTerminal

namespace OddWeirdNineNinePrimeSearchArithmetic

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

end OddWeirdNineNinePrimeSearchArithmetic

namespace OddWeirdNineNinePrimeSearchFloors

open OddWeirdNineNinePrimeSearchCoordinates

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if OddWeirdNineNinePrimeSearchArithmetic.primeTest p then p else advance fuel (p+1)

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
        exact composite ((OddWeirdNineNinePrimeSearchArithmetic.primeTest_true p).mpr prime)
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

end OddWeirdNineNinePrimeSearchFloors

namespace OddWeirdNineNinePrimeSearchFloors

open OddWeirdNineNinePrimeSearchCoordinates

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

end OddWeirdNineNinePrimeSearchFloors

namespace OddWeirdNineNinePrimeSearchFloors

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

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ OddWeirdNineNinePrimeSearchArithmetic.primeTest p = true := by
  change (if OddWeirdNineNinePrimeSearchArithmetic.primeTest p then p else advance 31 (p+1)) = p ↔
    OddWeirdNineNinePrimeSearchArithmetic.primeTest p = true
  by_cases test : OddWeirdNineNinePrimeSearchArithmetic.primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else OddWeirdNineNinePrimeSearchArithmetic.primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,OddWeirdNineNinePrimeSearchArithmetic.primeTest_true]
  · exact OddWeirdNineNinePrimeSearchArithmetic.primeTest_true p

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

end OddWeirdNineNinePrimeSearchFloors

namespace OddWeirdNineNinePrimeSearchArithmetic

open OddWeirdNineNinePrimeSearchCoordinates OddWeirdNineNinePrimeSearchFloors

private def Candidate (b s q e : ℕ) : Prop :=
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    OddWeirdNineNinePrimeSearchTerminal.Tiny (10^21) b s q e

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

private theorem samePowerSum (q e : ℕ) : OddWeirdNineNinePrimeSearchTerminal.powerSum q e = powerSum q e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [OddWeirdNineNinePrimeSearchTerminal.powerSum,powerSum,ih]

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*OddWeirdNineNinePrimeSearchTerminal.powerSum q e := by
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
  let total := (s*divisorSum xs)*OddWeirdNineNinePrimeSearchTerminal.powerSum q e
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
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*OddWeirdNineNinePrimeSearchTerminal.powerSum q e at actual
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

theorem close_terminal {n s p : ℕ} (check : OddWeirdNineNinePrimeSearchTerminal.checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact OddWeirdNineNinePrimeSearchTerminal.checkTerminal_sound check current.1 current.2.1.le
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
  decide (147 ≤ n.gcd s) || OddWeirdNineNinePrimeSearchTerminal.checkTerminal (10^21) n s p || !(primeFast (OddWeirdNineNinePrimeSearchTerminal.lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := OddWeirdNineNinePrimeSearchTerminal.lastPrime_eq current.1 current.2.1.le current.2.2.1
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

open OddWeirdNineNinePrimeSearchCoordinates OddWeirdNineNinePrimeSearchFloors ArithmeticFunction Finset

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
  have sumMul : sigma 1 (b*q^e) = sigma 1 b*OddWeirdNineNinePrimeSearchTerminal.powerSum q e := by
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
    · exact_mod_cast (show 2*((b*q^e:ℕ):ℤ) < ((sigma 1 b*OddWeirdNineNinePrimeSearchTerminal.powerSum q e:ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*OddWeirdNineNinePrimeSearchTerminal.powerSum q e:ℕ):ℤ) < 2*((b*q^e:ℕ):ℤ)+147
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

end OddWeirdNineNinePrimeSearchArithmetic

open OddWeirdNineNinePrimeSearchArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd many count deficiency primeEq positive small
  apply noFiveTinyImpossible (allowed := fun n => n = 9) _ (by omega) noFive base prime coprime largest
    (by omega) odd many count deficiency primeEq bound positive small
  intro r _ _ hr
  have eq : r = 7 := by omega
  rw [value, eq]
  -- The reduction's state type is private. Its two constructors select a
  -- search starting at p, or a power of p with exponent at least e.
  let scan (n s p r : ℕ) := @automatic_sound 1500 (by left; exact n; exact s; exact p; exact r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (by right; exact n; exact s; exact p; exact e; exact r)
  have h1 := power 1515591 2834304 17 1 4 (by decide +kernel)
  have h2 := power 1515591 2834304 19 1 4 (by decide +kernel)
  have h3 := power 1515591 2834304 23 1 4 (by decide +kernel)
  have h4 := power 1515591 2834304 29 1 4 (by decide +kernel)
  have h5 := power 46983321 90697728 37 1 3 (by decide +kernel)
  have h6 := power 46983321 90697728 41 1 3 (by decide +kernel)
  have h7 := power 46983321 90697728 43 1 3 (by decide +kernel)
  have h8 := power 46983321 90697728 47 1 3 (by decide +kernel)
  have h9 := power 46983321 90697728 53 1 3 (by decide +kernel)
  have h10 := power 46983321 90697728 59 1 3 (by decide +kernel)
  have h11 := power 46983321 90697728 61 1 3 (by decide +kernel)
  have h12 := power 46983321 90697728 67 1 3 (by decide +kernel)
  have h13 := power 46983321 90697728 71 1 3 (by decide +kernel)
  have h14 := power 46983321 90697728 73 1 3 (by decide +kernel)
  have h15 := scan 46983321 90697728 75 4 (by decide +kernel)
  have h16 := split_prime (n := 46983321) (s := 90697728) (p := 73) (r := 3) (by decide) h15 (fun _ => h14)
  have h17 := split_prime (n := 46983321) (s := 90697728) (p := 71) (r := 3) (by decide) h16 (fun _ => h13)
  have h18 := split_prime (n := 46983321) (s := 90697728) (p := 69) (r := 3) (by decide) h17 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h19 := split_prime (n := 46983321) (s := 90697728) (p := 67) (r := 3) (by decide) h18 (fun _ => h12)
  have h20 := split_prime (n := 46983321) (s := 90697728) (p := 65) (r := 3) (by decide) h19 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h21 := split_prime (n := 46983321) (s := 90697728) (p := 63) (r := 3) (by decide) h20 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h22 := split_prime (n := 46983321) (s := 90697728) (p := 61) (r := 3) (by decide) h21 (fun _ => h11)
  have h23 := split_prime (n := 46983321) (s := 90697728) (p := 59) (r := 3) (by decide) h22 (fun _ => h10)
  have h24 := split_prime (n := 46983321) (s := 90697728) (p := 57) (r := 3) (by decide) h23 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h25 := split_prime (n := 46983321) (s := 90697728) (p := 55) (r := 3) (by decide) h24 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h26 := split_prime (n := 46983321) (s := 90697728) (p := 53) (r := 3) (by decide) h25 (fun _ => h9)
  have h27 := split_prime (n := 46983321) (s := 90697728) (p := 51) (r := 3) (by decide) h26 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h28 := split_prime (n := 46983321) (s := 90697728) (p := 49) (r := 3) (by decide) h27 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h29 := split_prime (n := 46983321) (s := 90697728) (p := 47) (r := 3) (by decide) h28 (fun _ => h8)
  have h30 := split_prime (n := 46983321) (s := 90697728) (p := 45) (r := 3) (by decide) h29 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h31 := split_prime (n := 46983321) (s := 90697728) (p := 43) (r := 3) (by decide) h30 (fun _ => h7)
  have h32 := split_prime (n := 46983321) (s := 90697728) (p := 41) (r := 3) (by decide) h31 (fun _ => h6)
  have h33 := split_prime (n := 46983321) (s := 90697728) (p := 39) (r := 3) (by decide) h32 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h34 := split_prime (n := 46983321) (s := 90697728) (p := 37) (r := 3) (by decide) h33 (fun _ => h5)
  have h35 := split_prime (n := 46983321) (s := 90697728) (p := 35) (r := 3) (by decide) h34 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h36 := split_prime (n := 46983321) (s := 90697728) (p := 33) (r := 3) (by decide) h35 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h37 := power 1515591 2834304 31 2 4 (by decide +kernel)
  have h38 := split_power (n := 1515591) (s := 2834304) (p := 31) (e := 1) (r := 4) h36 h37
  have h39 := power 56076867 107703552 41 1 3 (by decide +kernel)
  have h40 := power 56076867 107703552 43 1 3 (by decide +kernel)
  have h41 := power 56076867 107703552 47 1 3 (by decide +kernel)
  have h42 := scan 56076867 107703552 49 4 (by decide +kernel)
  have h43 := split_prime (n := 56076867) (s := 107703552) (p := 47) (r := 3) (by decide) h42 (fun _ => h41)
  have h44 := split_prime (n := 56076867) (s := 107703552) (p := 45) (r := 3) (by decide) h43 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h45 := split_prime (n := 56076867) (s := 107703552) (p := 43) (r := 3) (by decide) h44 (fun _ => h40)
  have h46 := split_prime (n := 56076867) (s := 107703552) (p := 41) (r := 3) (by decide) h45 (fun _ => h39)
  have h47 := split_prime (n := 56076867) (s := 107703552) (p := 39) (r := 3) (by decide) h46 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h48 := power 1515591 2834304 37 2 4 (by decide +kernel)
  have h49 := split_power (n := 1515591) (s := 2834304) (p := 37) (e := 1) (r := 4) h47 h48
  have h50 := power 1515591 2834304 41 1 4 (by decide +kernel)
  have h51 := power 65170413 124709376 47 1 3 (by decide +kernel)
  have h52 := scan 65170413 124709376 49 4 (by decide +kernel)
  have h53 := split_prime (n := 65170413) (s := 124709376) (p := 47) (r := 3) (by decide) h52 (fun _ => h51)
  have h54 := split_prime (n := 65170413) (s := 124709376) (p := 45) (r := 3) (by decide) h53 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h55 := power 1515591 2834304 43 2 4 (by decide +kernel)
  have h56 := split_power (n := 1515591) (s := 2834304) (p := 43) (e := 1) (r := 4) h54 h55
  have h57 := scan 1515591 2834304 45 5 (by decide +kernel)
  have h58 := split_prime (n := 1515591) (s := 2834304) (p := 43) (r := 4) (by decide) h57 (fun _ => h56)
  have h59 := split_prime (n := 1515591) (s := 2834304) (p := 41) (r := 4) (by decide) h58 (fun _ => h50)
  have h60 := split_prime (n := 1515591) (s := 2834304) (p := 39) (r := 4) (by decide) h59 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h61 := split_prime (n := 1515591) (s := 2834304) (p := 37) (r := 4) (by decide) h60 (fun _ => h49)
  have h62 := split_prime (n := 1515591) (s := 2834304) (p := 35) (r := 4) (by decide) h61 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h63 := split_prime (n := 1515591) (s := 2834304) (p := 33) (r := 4) (by decide) h62 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h64 := split_prime (n := 1515591) (s := 2834304) (p := 31) (r := 4) (by decide) h63 (fun _ => h38)
  have h65 := split_prime (n := 1515591) (s := 2834304) (p := 29) (r := 4) (by decide) h64 (fun _ => h4)
  have h66 := split_prime (n := 1515591) (s := 2834304) (p := 27) (r := 4) (by decide) h65 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h67 := split_prime (n := 1515591) (s := 2834304) (p := 25) (r := 4) (by decide) h66 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h68 := split_prime (n := 1515591) (s := 2834304) (p := 23) (r := 4) (by decide) h67 (fun _ => h3)
  have h69 := split_prime (n := 1515591) (s := 2834304) (p := 21) (r := 4) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h70 := split_prime (n := 1515591) (s := 2834304) (p := 19) (r := 4) (by decide) h69 (fun _ => h2)
  have h71 := split_prime (n := 1515591) (s := 2834304) (p := 17) (r := 4) (by decide) h70 (fun _ => h1)
  have h72 := split_prime (n := 1515591) (s := 2834304) (p := 15) (r := 4) (by decide) h71 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h73 := split_jump (n := 1515591) (s := 2834304) (p := 13) (B := 13) (r := 4) (by decide) (by decide) h72
  have h74 := power 137781 236192 11 2 5 (by decide +kernel)
  have h75 := split_power (n := 137781) (s := 236192) (p := 11) (e := 1) (r := 5) h73 h74
  have h76 := power 1791153 3306688 17 1 4 (by decide +kernel)
  have h77 := power 34031907 66133760 37 1 3 (by decide +kernel)
  have h78 := power 34031907 66133760 41 1 3 (by decide +kernel)
  have h79 := power 34031907 66133760 43 1 3 (by decide +kernel)
  have h80 := power 34031907 66133760 47 1 3 (by decide +kernel)
  have h81 := power 34031907 66133760 53 1 3 (by decide +kernel)
  have h82 := power 34031907 66133760 59 1 3 (by decide +kernel)
  have h83 := power 34031907 66133760 61 1 3 (by decide +kernel)
  have h84 := power 34031907 66133760 67 1 3 (by decide +kernel)
  have h85 := power 34031907 66133760 71 1 3 (by decide +kernel)
  have h86 := power 34031907 66133760 73 1 3 (by decide +kernel)
  have h87 := power 34031907 66133760 79 1 3 (by decide +kernel)
  have h88 := power 34031907 66133760 83 1 3 (by decide +kernel)
  have h89 := power 34031907 66133760 89 1 3 (by decide +kernel)
  have h90 := power 34031907 66133760 97 1 3 (by decide +kernel)
  have h91 := power 34031907 66133760 101 1 3 (by decide +kernel)
  have h92 := scan 34031907 66133760 103 4 (by decide +kernel)
  have h93 := split_prime (n := 34031907) (s := 66133760) (p := 101) (r := 3) (by decide) h92 (fun _ => h91)
  have h94 := split_prime (n := 34031907) (s := 66133760) (p := 99) (r := 3) (by decide) h93 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h95 := split_prime (n := 34031907) (s := 66133760) (p := 97) (r := 3) (by decide) h94 (fun _ => h90)
  have h96 := split_prime (n := 34031907) (s := 66133760) (p := 95) (r := 3) (by decide) h95 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h97 := split_prime (n := 34031907) (s := 66133760) (p := 93) (r := 3) (by decide) h96 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h98 := split_prime (n := 34031907) (s := 66133760) (p := 91) (r := 3) (by decide) h97 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h99 := split_prime (n := 34031907) (s := 66133760) (p := 89) (r := 3) (by decide) h98 (fun _ => h89)
  have h100 := split_prime (n := 34031907) (s := 66133760) (p := 87) (r := 3) (by decide) h99 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h101 := split_prime (n := 34031907) (s := 66133760) (p := 85) (r := 3) (by decide) h100 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h102 := split_prime (n := 34031907) (s := 66133760) (p := 83) (r := 3) (by decide) h101 (fun _ => h88)
  have h103 := split_prime (n := 34031907) (s := 66133760) (p := 81) (r := 3) (by decide) h102 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h104 := split_prime (n := 34031907) (s := 66133760) (p := 79) (r := 3) (by decide) h103 (fun _ => h87)
  have h105 := split_prime (n := 34031907) (s := 66133760) (p := 77) (r := 3) (by decide) h104 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h106 := split_prime (n := 34031907) (s := 66133760) (p := 75) (r := 3) (by decide) h105 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h107 := split_prime (n := 34031907) (s := 66133760) (p := 73) (r := 3) (by decide) h106 (fun _ => h86)
  have h108 := split_prime (n := 34031907) (s := 66133760) (p := 71) (r := 3) (by decide) h107 (fun _ => h85)
  have h109 := split_prime (n := 34031907) (s := 66133760) (p := 69) (r := 3) (by decide) h108 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h110 := split_prime (n := 34031907) (s := 66133760) (p := 67) (r := 3) (by decide) h109 (fun _ => h84)
  have h111 := split_prime (n := 34031907) (s := 66133760) (p := 65) (r := 3) (by decide) h110 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h112 := split_prime (n := 34031907) (s := 66133760) (p := 63) (r := 3) (by decide) h111 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h113 := split_prime (n := 34031907) (s := 66133760) (p := 61) (r := 3) (by decide) h112 (fun _ => h83)
  have h114 := split_prime (n := 34031907) (s := 66133760) (p := 59) (r := 3) (by decide) h113 (fun _ => h82)
  have h115 := split_prime (n := 34031907) (s := 66133760) (p := 57) (r := 3) (by decide) h114 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h116 := split_prime (n := 34031907) (s := 66133760) (p := 55) (r := 3) (by decide) h115 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h117 := split_prime (n := 34031907) (s := 66133760) (p := 53) (r := 3) (by decide) h116 (fun _ => h81)
  have h118 := split_prime (n := 34031907) (s := 66133760) (p := 51) (r := 3) (by decide) h117 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h119 := split_prime (n := 34031907) (s := 66133760) (p := 49) (r := 3) (by decide) h118 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h120 := split_prime (n := 34031907) (s := 66133760) (p := 47) (r := 3) (by decide) h119 (fun _ => h80)
  have h121 := split_prime (n := 34031907) (s := 66133760) (p := 45) (r := 3) (by decide) h120 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h122 := split_prime (n := 34031907) (s := 66133760) (p := 43) (r := 3) (by decide) h121 (fun _ => h79)
  have h123 := split_prime (n := 34031907) (s := 66133760) (p := 41) (r := 3) (by decide) h122 (fun _ => h78)
  have h124 := split_prime (n := 34031907) (s := 66133760) (p := 39) (r := 3) (by decide) h123 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h125 := split_prime (n := 34031907) (s := 66133760) (p := 37) (r := 3) (by decide) h124 (fun _ => h77)
  have h126 := split_prime (n := 34031907) (s := 66133760) (p := 35) (r := 3) (by decide) h125 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h127 := split_jump (n := 34031907) (s := 66133760) (p := 21) (B := 33) (r := 3) (by decide) (by decide) h126
  have h128 := power 1791153 3306688 19 2 4 (by decide +kernel)
  have h129 := split_power (n := 1791153) (s := 3306688) (p := 19) (e := 1) (r := 4) h127 h128
  have h130 := power 41196519 79360512 29 1 3 (by decide +kernel)
  have h131 := power 41196519 79360512 31 1 3 (by decide +kernel)
  have h132 := power 41196519 79360512 37 1 3 (by decide +kernel)
  have h133 := power 41196519 79360512 41 1 3 (by decide +kernel)
  have h134 := power 41196519 79360512 43 1 3 (by decide +kernel)
  have h135 := power 41196519 79360512 47 1 3 (by decide +kernel)
  have h136 := power 41196519 79360512 53 1 3 (by decide +kernel)
  have h137 := power 41196519 79360512 59 1 3 (by decide +kernel)
  have h138 := power 41196519 79360512 61 1 3 (by decide +kernel)
  have h139 := power 41196519 79360512 67 1 3 (by decide +kernel)
  have h140 := power 41196519 79360512 71 1 3 (by decide +kernel)
  have h141 := power 41196519 79360512 73 1 3 (by decide +kernel)
  have h142 := scan 41196519 79360512 75 4 (by decide +kernel)
  have h143 := split_prime (n := 41196519) (s := 79360512) (p := 73) (r := 3) (by decide) h142 (fun _ => h141)
  have h144 := split_prime (n := 41196519) (s := 79360512) (p := 71) (r := 3) (by decide) h143 (fun _ => h140)
  have h145 := split_prime (n := 41196519) (s := 79360512) (p := 69) (r := 3) (by decide) h144 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h146 := split_prime (n := 41196519) (s := 79360512) (p := 67) (r := 3) (by decide) h145 (fun _ => h139)
  have h147 := split_prime (n := 41196519) (s := 79360512) (p := 65) (r := 3) (by decide) h146 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h148 := split_prime (n := 41196519) (s := 79360512) (p := 63) (r := 3) (by decide) h147 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h149 := split_prime (n := 41196519) (s := 79360512) (p := 61) (r := 3) (by decide) h148 (fun _ => h138)
  have h150 := split_prime (n := 41196519) (s := 79360512) (p := 59) (r := 3) (by decide) h149 (fun _ => h137)
  have h151 := split_prime (n := 41196519) (s := 79360512) (p := 57) (r := 3) (by decide) h150 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h152 := split_prime (n := 41196519) (s := 79360512) (p := 55) (r := 3) (by decide) h151 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h153 := split_prime (n := 41196519) (s := 79360512) (p := 53) (r := 3) (by decide) h152 (fun _ => h136)
  have h154 := split_prime (n := 41196519) (s := 79360512) (p := 51) (r := 3) (by decide) h153 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h155 := split_prime (n := 41196519) (s := 79360512) (p := 49) (r := 3) (by decide) h154 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h156 := split_prime (n := 41196519) (s := 79360512) (p := 47) (r := 3) (by decide) h155 (fun _ => h135)
  have h157 := split_prime (n := 41196519) (s := 79360512) (p := 45) (r := 3) (by decide) h156 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h158 := split_prime (n := 41196519) (s := 79360512) (p := 43) (r := 3) (by decide) h157 (fun _ => h134)
  have h159 := split_prime (n := 41196519) (s := 79360512) (p := 41) (r := 3) (by decide) h158 (fun _ => h133)
  have h160 := split_prime (n := 41196519) (s := 79360512) (p := 39) (r := 3) (by decide) h159 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h161 := split_prime (n := 41196519) (s := 79360512) (p := 37) (r := 3) (by decide) h160 (fun _ => h132)
  have h162 := split_prime (n := 41196519) (s := 79360512) (p := 35) (r := 3) (by decide) h161 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h163 := split_prime (n := 41196519) (s := 79360512) (p := 33) (r := 3) (by decide) h162 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h164 := split_prime (n := 41196519) (s := 79360512) (p := 31) (r := 3) (by decide) h163 (fun _ => h131)
  have h165 := split_prime (n := 41196519) (s := 79360512) (p := 29) (r := 3) (by decide) h164 (fun _ => h130)
  have h166 := split_prime (n := 41196519) (s := 79360512) (p := 27) (r := 3) (by decide) h165 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h167 := split_jump (n := 41196519) (s := 79360512) (p := 25) (B := 25) (r := 3) (by decide) (by decide) h166
  have h168 := power 1791153 3306688 23 2 4 (by decide +kernel)
  have h169 := split_power (n := 1791153) (s := 3306688) (p := 23) (e := 1) (r := 4) h167 h168
  have h170 := power 51943437 99200640 31 1 3 (by decide +kernel)
  have h171 := power 1921907169 3769624320 53 1 2 (by decide +kernel)
  have h172 := power 1921907169 3769624320 59 1 2 (by decide +kernel)
  have h173 := power 1921907169 3769624320 61 1 2 (by decide +kernel)
  have h174 := power 1921907169 3769624320 67 1 2 (by decide +kernel)
  have h175 := power 1921907169 3769624320 71 1 2 (by decide +kernel)
  have h176 := power 1921907169 3769624320 73 1 2 (by decide +kernel)
  have h177 := power 1921907169 3769624320 79 1 2 (by decide +kernel)
  have h178 := power 1921907169 3769624320 83 1 2 (by decide +kernel)
  have h179 := power 1921907169 3769624320 89 1 2 (by decide +kernel)
  have h180 := power 1921907169 3769624320 97 1 2 (by decide +kernel)
  have h181 := scan 1921907169 3769624320 99 3 (by decide +kernel)
  have h182 := split_prime (n := 1921907169) (s := 3769624320) (p := 97) (r := 2) (by decide) h181 (fun _ => h180)
  have h183 := split_prime (n := 1921907169) (s := 3769624320) (p := 95) (r := 2) (by decide) h182 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h184 := split_prime (n := 1921907169) (s := 3769624320) (p := 93) (r := 2) (by decide) h183 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h185 := split_prime (n := 1921907169) (s := 3769624320) (p := 91) (r := 2) (by decide) h184 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h186 := split_prime (n := 1921907169) (s := 3769624320) (p := 89) (r := 2) (by decide) h185 (fun _ => h179)
  have h187 := split_prime (n := 1921907169) (s := 3769624320) (p := 87) (r := 2) (by decide) h186 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h188 := split_prime (n := 1921907169) (s := 3769624320) (p := 85) (r := 2) (by decide) h187 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h189 := split_prime (n := 1921907169) (s := 3769624320) (p := 83) (r := 2) (by decide) h188 (fun _ => h178)
  have h190 := split_prime (n := 1921907169) (s := 3769624320) (p := 81) (r := 2) (by decide) h189 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h191 := split_prime (n := 1921907169) (s := 3769624320) (p := 79) (r := 2) (by decide) h190 (fun _ => h177)
  have h192 := split_prime (n := 1921907169) (s := 3769624320) (p := 77) (r := 2) (by decide) h191 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h193 := split_prime (n := 1921907169) (s := 3769624320) (p := 75) (r := 2) (by decide) h192 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h194 := split_prime (n := 1921907169) (s := 3769624320) (p := 73) (r := 2) (by decide) h193 (fun _ => h176)
  have h195 := split_prime (n := 1921907169) (s := 3769624320) (p := 71) (r := 2) (by decide) h194 (fun _ => h175)
  have h196 := split_prime (n := 1921907169) (s := 3769624320) (p := 69) (r := 2) (by decide) h195 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h197 := split_prime (n := 1921907169) (s := 3769624320) (p := 67) (r := 2) (by decide) h196 (fun _ => h174)
  have h198 := split_prime (n := 1921907169) (s := 3769624320) (p := 65) (r := 2) (by decide) h197 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h199 := split_prime (n := 1921907169) (s := 3769624320) (p := 63) (r := 2) (by decide) h198 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h200 := split_prime (n := 1921907169) (s := 3769624320) (p := 61) (r := 2) (by decide) h199 (fun _ => h173)
  have h201 := split_prime (n := 1921907169) (s := 3769624320) (p := 59) (r := 2) (by decide) h200 (fun _ => h172)
  have h202 := split_prime (n := 1921907169) (s := 3769624320) (p := 57) (r := 2) (by decide) h201 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h203 := split_prime (n := 1921907169) (s := 3769624320) (p := 55) (r := 2) (by decide) h202 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h204 := split_prime (n := 1921907169) (s := 3769624320) (p := 53) (r := 2) (by decide) h203 (fun _ => h171)
  have h205 := split_prime (n := 1921907169) (s := 3769624320) (p := 51) (r := 2) (by decide) h204 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h206 := split_jump (n := 1921907169) (s := 3769624320) (p := 39) (B := 49) (r := 2) (by decide) (by decide) h205
  have h207 := power 51943437 99200640 37 2 3 (by decide +kernel)
  have h208 := split_power (n := 51943437) (s := 99200640) (p := 37) (e := 1) (r := 3) h206 h207
  have h209 := power 51943437 99200640 41 1 3 (by decide +kernel)
  have h210 := power 2233567791 4364828160 47 1 2 (by decide +kernel)
  have h211 := power 2233567791 4364828160 53 1 2 (by decide +kernel)
  have h212 := power 2233567791 4364828160 59 1 2 (by decide +kernel)
  have h213 := power 2233567791 4364828160 61 1 2 (by decide +kernel)
  have h214 := power 2233567791 4364828160 67 1 2 (by decide +kernel)
  have h215 := power 2233567791 4364828160 71 1 2 (by decide +kernel)
  have h216 := power 2233567791 4364828160 73 1 2 (by decide +kernel)
  have h217 := power 2233567791 4364828160 79 1 2 (by decide +kernel)
  have h218 := scan 2233567791 4364828160 81 3 (by decide +kernel)
  have h219 := split_prime (n := 2233567791) (s := 4364828160) (p := 79) (r := 2) (by decide) h218 (fun _ => h217)
  have h220 := split_prime (n := 2233567791) (s := 4364828160) (p := 77) (r := 2) (by decide) h219 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h221 := split_prime (n := 2233567791) (s := 4364828160) (p := 75) (r := 2) (by decide) h220 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h222 := split_prime (n := 2233567791) (s := 4364828160) (p := 73) (r := 2) (by decide) h221 (fun _ => h216)
  have h223 := split_prime (n := 2233567791) (s := 4364828160) (p := 71) (r := 2) (by decide) h222 (fun _ => h215)
  have h224 := split_prime (n := 2233567791) (s := 4364828160) (p := 69) (r := 2) (by decide) h223 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h225 := split_prime (n := 2233567791) (s := 4364828160) (p := 67) (r := 2) (by decide) h224 (fun _ => h214)
  have h226 := split_prime (n := 2233567791) (s := 4364828160) (p := 65) (r := 2) (by decide) h225 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h227 := split_prime (n := 2233567791) (s := 4364828160) (p := 63) (r := 2) (by decide) h226 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h228 := split_prime (n := 2233567791) (s := 4364828160) (p := 61) (r := 2) (by decide) h227 (fun _ => h213)
  have h229 := split_prime (n := 2233567791) (s := 4364828160) (p := 59) (r := 2) (by decide) h228 (fun _ => h212)
  have h230 := split_prime (n := 2233567791) (s := 4364828160) (p := 57) (r := 2) (by decide) h229 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h231 := split_prime (n := 2233567791) (s := 4364828160) (p := 55) (r := 2) (by decide) h230 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h232 := split_prime (n := 2233567791) (s := 4364828160) (p := 53) (r := 2) (by decide) h231 (fun _ => h211)
  have h233 := split_prime (n := 2233567791) (s := 4364828160) (p := 51) (r := 2) (by decide) h232 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h234 := split_prime (n := 2233567791) (s := 4364828160) (p := 49) (r := 2) (by decide) h233 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h235 := split_prime (n := 2233567791) (s := 4364828160) (p := 47) (r := 2) (by decide) h234 (fun _ => h210)
  have h236 := split_prime (n := 2233567791) (s := 4364828160) (p := 45) (r := 2) (by decide) h235 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h237 := power 51943437 99200640 43 2 3 (by decide +kernel)
  have h238 := split_power (n := 51943437) (s := 99200640) (p := 43) (e := 1) (r := 3) h236 h237
  have h239 := power 51943437 99200640 47 1 3 (by decide +kernel)
  have h240 := scan 51943437 99200640 49 4 (by decide +kernel)
  have h241 := split_prime (n := 51943437) (s := 99200640) (p := 47) (r := 3) (by decide) h240 (fun _ => h239)
  have h242 := split_prime (n := 51943437) (s := 99200640) (p := 45) (r := 3) (by decide) h241 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h243 := split_prime (n := 51943437) (s := 99200640) (p := 43) (r := 3) (by decide) h242 (fun _ => h238)
  have h244 := split_prime (n := 51943437) (s := 99200640) (p := 41) (r := 3) (by decide) h243 (fun _ => h209)
  have h245 := split_prime (n := 51943437) (s := 99200640) (p := 39) (r := 3) (by decide) h244 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h246 := split_prime (n := 51943437) (s := 99200640) (p := 37) (r := 3) (by decide) h245 (fun _ => h208)
  have h247 := split_prime (n := 51943437) (s := 99200640) (p := 35) (r := 3) (by decide) h246 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h248 := split_prime (n := 51943437) (s := 99200640) (p := 33) (r := 3) (by decide) h247 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h249 := split_prime (n := 51943437) (s := 99200640) (p := 31) (r := 3) (by decide) h248 (fun _ => h170)
  have h250 := power 1791153 3306688 29 2 4 (by decide +kernel)
  have h251 := split_power (n := 1791153) (s := 3306688) (p := 29) (e := 1) (r := 4) h249 h250
  have h252 := power 2054452491 4020932608 47 1 2 (by decide +kernel)
  have h253 := power 2054452491 4020932608 53 1 2 (by decide +kernel)
  have h254 := power 2054452491 4020932608 59 1 2 (by decide +kernel)
  have h255 := power 2054452491 4020932608 61 1 2 (by decide +kernel)
  have h256 := power 2054452491 4020932608 67 1 2 (by decide +kernel)
  have h257 := power 2054452491 4020932608 71 1 2 (by decide +kernel)
  have h258 := power 2054452491 4020932608 73 1 2 (by decide +kernel)
  have h259 := power 2054452491 4020932608 79 1 2 (by decide +kernel)
  have h260 := power 2054452491 4020932608 83 1 2 (by decide +kernel)
  have h261 := power 2054452491 4020932608 89 1 2 (by decide +kernel)
  have h262 := power 2054452491 4020932608 97 1 2 (by decide +kernel)
  have h263 := power 2054452491 4020932608 101 1 2 (by decide +kernel)
  have h264 := power 2054452491 4020932608 103 1 2 (by decide +kernel)
  have h265 := scan 2054452491 4020932608 105 3 (by decide +kernel)
  have h266 := split_prime (n := 2054452491) (s := 4020932608) (p := 103) (r := 2) (by decide) h265 (fun _ => h264)
  have h267 := split_prime (n := 2054452491) (s := 4020932608) (p := 101) (r := 2) (by decide) h266 (fun _ => h263)
  have h268 := split_prime (n := 2054452491) (s := 4020932608) (p := 99) (r := 2) (by decide) h267 (fun hp => False.elim ((by decide : ¬ Nat.Prime 99) hp))
  have h269 := split_prime (n := 2054452491) (s := 4020932608) (p := 97) (r := 2) (by decide) h268 (fun _ => h262)
  have h270 := split_prime (n := 2054452491) (s := 4020932608) (p := 95) (r := 2) (by decide) h269 (fun hp => False.elim ((by decide : ¬ Nat.Prime 95) hp))
  have h271 := split_prime (n := 2054452491) (s := 4020932608) (p := 93) (r := 2) (by decide) h270 (fun hp => False.elim ((by decide : ¬ Nat.Prime 93) hp))
  have h272 := split_prime (n := 2054452491) (s := 4020932608) (p := 91) (r := 2) (by decide) h271 (fun hp => False.elim ((by decide : ¬ Nat.Prime 91) hp))
  have h273 := split_prime (n := 2054452491) (s := 4020932608) (p := 89) (r := 2) (by decide) h272 (fun _ => h261)
  have h274 := split_prime (n := 2054452491) (s := 4020932608) (p := 87) (r := 2) (by decide) h273 (fun hp => False.elim ((by decide : ¬ Nat.Prime 87) hp))
  have h275 := split_prime (n := 2054452491) (s := 4020932608) (p := 85) (r := 2) (by decide) h274 (fun hp => False.elim ((by decide : ¬ Nat.Prime 85) hp))
  have h276 := split_prime (n := 2054452491) (s := 4020932608) (p := 83) (r := 2) (by decide) h275 (fun _ => h260)
  have h277 := split_prime (n := 2054452491) (s := 4020932608) (p := 81) (r := 2) (by decide) h276 (fun hp => False.elim ((by decide : ¬ Nat.Prime 81) hp))
  have h278 := split_prime (n := 2054452491) (s := 4020932608) (p := 79) (r := 2) (by decide) h277 (fun _ => h259)
  have h279 := split_prime (n := 2054452491) (s := 4020932608) (p := 77) (r := 2) (by decide) h278 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h280 := split_prime (n := 2054452491) (s := 4020932608) (p := 75) (r := 2) (by decide) h279 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h281 := split_prime (n := 2054452491) (s := 4020932608) (p := 73) (r := 2) (by decide) h280 (fun _ => h258)
  have h282 := split_prime (n := 2054452491) (s := 4020932608) (p := 71) (r := 2) (by decide) h281 (fun _ => h257)
  have h283 := split_prime (n := 2054452491) (s := 4020932608) (p := 69) (r := 2) (by decide) h282 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h284 := split_prime (n := 2054452491) (s := 4020932608) (p := 67) (r := 2) (by decide) h283 (fun _ => h256)
  have h285 := split_prime (n := 2054452491) (s := 4020932608) (p := 65) (r := 2) (by decide) h284 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h286 := split_prime (n := 2054452491) (s := 4020932608) (p := 63) (r := 2) (by decide) h285 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h287 := split_prime (n := 2054452491) (s := 4020932608) (p := 61) (r := 2) (by decide) h286 (fun _ => h255)
  have h288 := split_prime (n := 2054452491) (s := 4020932608) (p := 59) (r := 2) (by decide) h287 (fun _ => h254)
  have h289 := split_prime (n := 2054452491) (s := 4020932608) (p := 57) (r := 2) (by decide) h288 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h290 := split_prime (n := 2054452491) (s := 4020932608) (p := 55) (r := 2) (by decide) h289 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h291 := split_prime (n := 2054452491) (s := 4020932608) (p := 53) (r := 2) (by decide) h290 (fun _ => h253)
  have h292 := split_prime (n := 2054452491) (s := 4020932608) (p := 51) (r := 2) (by decide) h291 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h293 := split_prime (n := 2054452491) (s := 4020932608) (p := 49) (r := 2) (by decide) h292 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h294 := split_prime (n := 2054452491) (s := 4020932608) (p := 47) (r := 2) (by decide) h293 (fun _ => h252)
  have h295 := split_jump (n := 2054452491) (s := 4020932608) (p := 39) (B := 45) (r := 2) (by decide) (by decide) h294
  have h296 := power 55525743 105814016 37 2 3 (by decide +kernel)
  have h297 := split_power (n := 55525743) (s := 105814016) (p := 37) (e := 1) (r := 3) h295 h296
  have h298 := power 2276555463 4444188672 43 1 2 (by decide +kernel)
  have h299 := power 2276555463 4444188672 47 1 2 (by decide +kernel)
  have h300 := power 2276555463 4444188672 53 1 2 (by decide +kernel)
  have h301 := power 2276555463 4444188672 59 1 2 (by decide +kernel)
  have h302 := power 2276555463 4444188672 61 1 2 (by decide +kernel)
  have h303 := power 2276555463 4444188672 67 1 2 (by decide +kernel)
  have h304 := power 2276555463 4444188672 71 1 2 (by decide +kernel)
  have h305 := power 2276555463 4444188672 73 1 2 (by decide +kernel)
  have h306 := scan 2276555463 4444188672 75 3 (by decide +kernel)
  have h307 := split_prime (n := 2276555463) (s := 4444188672) (p := 73) (r := 2) (by decide) h306 (fun _ => h305)
  have h308 := split_prime (n := 2276555463) (s := 4444188672) (p := 71) (r := 2) (by decide) h307 (fun _ => h304)
  have h309 := split_prime (n := 2276555463) (s := 4444188672) (p := 69) (r := 2) (by decide) h308 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h310 := split_prime (n := 2276555463) (s := 4444188672) (p := 67) (r := 2) (by decide) h309 (fun _ => h303)
  have h311 := split_prime (n := 2276555463) (s := 4444188672) (p := 65) (r := 2) (by decide) h310 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h312 := split_prime (n := 2276555463) (s := 4444188672) (p := 63) (r := 2) (by decide) h311 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h313 := split_prime (n := 2276555463) (s := 4444188672) (p := 61) (r := 2) (by decide) h312 (fun _ => h302)
  have h314 := split_prime (n := 2276555463) (s := 4444188672) (p := 59) (r := 2) (by decide) h313 (fun _ => h301)
  have h315 := split_prime (n := 2276555463) (s := 4444188672) (p := 57) (r := 2) (by decide) h314 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h316 := split_prime (n := 2276555463) (s := 4444188672) (p := 55) (r := 2) (by decide) h315 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h317 := split_prime (n := 2276555463) (s := 4444188672) (p := 53) (r := 2) (by decide) h316 (fun _ => h300)
  have h318 := split_prime (n := 2276555463) (s := 4444188672) (p := 51) (r := 2) (by decide) h317 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h319 := split_prime (n := 2276555463) (s := 4444188672) (p := 49) (r := 2) (by decide) h318 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h320 := split_prime (n := 2276555463) (s := 4444188672) (p := 47) (r := 2) (by decide) h319 (fun _ => h299)
  have h321 := split_prime (n := 2276555463) (s := 4444188672) (p := 45) (r := 2) (by decide) h320 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h322 := split_prime (n := 2276555463) (s := 4444188672) (p := 43) (r := 2) (by decide) h321 (fun _ => h298)
  have h323 := power 55525743 105814016 41 2 3 (by decide +kernel)
  have h324 := split_power (n := 55525743) (s := 105814016) (p := 41) (e := 1) (r := 3) h322 h323
  have h325 := power 2387606949 4655816704 47 1 2 (by decide +kernel)
  have h326 := power 2387606949 4655816704 53 1 2 (by decide +kernel)
  have h327 := power 2387606949 4655816704 59 1 2 (by decide +kernel)
  have h328 := power 2387606949 4655816704 61 1 2 (by decide +kernel)
  have h329 := power 2387606949 4655816704 67 1 2 (by decide +kernel)
  have h330 := power 2387606949 4655816704 71 1 2 (by decide +kernel)
  have h331 := power 2387606949 4655816704 73 1 2 (by decide +kernel)
  have h332 := power 2387606949 4655816704 79 1 2 (by decide +kernel)
  have h333 := scan 2387606949 4655816704 81 3 (by decide +kernel)
  have h334 := split_prime (n := 2387606949) (s := 4655816704) (p := 79) (r := 2) (by decide) h333 (fun _ => h332)
  have h335 := split_prime (n := 2387606949) (s := 4655816704) (p := 77) (r := 2) (by decide) h334 (fun hp => False.elim ((by decide : ¬ Nat.Prime 77) hp))
  have h336 := split_prime (n := 2387606949) (s := 4655816704) (p := 75) (r := 2) (by decide) h335 (fun hp => False.elim ((by decide : ¬ Nat.Prime 75) hp))
  have h337 := split_prime (n := 2387606949) (s := 4655816704) (p := 73) (r := 2) (by decide) h336 (fun _ => h331)
  have h338 := split_prime (n := 2387606949) (s := 4655816704) (p := 71) (r := 2) (by decide) h337 (fun _ => h330)
  have h339 := split_prime (n := 2387606949) (s := 4655816704) (p := 69) (r := 2) (by decide) h338 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h340 := split_prime (n := 2387606949) (s := 4655816704) (p := 67) (r := 2) (by decide) h339 (fun _ => h329)
  have h341 := split_prime (n := 2387606949) (s := 4655816704) (p := 65) (r := 2) (by decide) h340 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h342 := split_prime (n := 2387606949) (s := 4655816704) (p := 63) (r := 2) (by decide) h341 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h343 := split_prime (n := 2387606949) (s := 4655816704) (p := 61) (r := 2) (by decide) h342 (fun _ => h328)
  have h344 := split_prime (n := 2387606949) (s := 4655816704) (p := 59) (r := 2) (by decide) h343 (fun _ => h327)
  have h345 := split_prime (n := 2387606949) (s := 4655816704) (p := 57) (r := 2) (by decide) h344 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h346 := split_prime (n := 2387606949) (s := 4655816704) (p := 55) (r := 2) (by decide) h345 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h347 := split_prime (n := 2387606949) (s := 4655816704) (p := 53) (r := 2) (by decide) h346 (fun _ => h326)
  have h348 := split_prime (n := 2387606949) (s := 4655816704) (p := 51) (r := 2) (by decide) h347 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h349 := split_prime (n := 2387606949) (s := 4655816704) (p := 49) (r := 2) (by decide) h348 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h350 := split_prime (n := 2387606949) (s := 4655816704) (p := 47) (r := 2) (by decide) h349 (fun _ => h325)
  have h351 := split_prime (n := 2387606949) (s := 4655816704) (p := 45) (r := 2) (by decide) h350 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h352 := power 55525743 105814016 43 2 3 (by decide +kernel)
  have h353 := split_power (n := 55525743) (s := 105814016) (p := 43) (e := 1) (r := 3) h351 h352
  have h354 := power 2609709921 5079072768 53 1 2 (by decide +kernel)
  have h355 := power 2609709921 5079072768 59 1 2 (by decide +kernel)
  have h356 := power 2609709921 5079072768 61 1 2 (by decide +kernel)
  have h357 := power 2609709921 5079072768 67 1 2 (by decide +kernel)
  have h358 := scan 2609709921 5079072768 69 3 (by decide +kernel)
  have h359 := split_prime (n := 2609709921) (s := 5079072768) (p := 67) (r := 2) (by decide) h358 (fun _ => h357)
  have h360 := split_prime (n := 2609709921) (s := 5079072768) (p := 65) (r := 2) (by decide) h359 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h361 := split_prime (n := 2609709921) (s := 5079072768) (p := 63) (r := 2) (by decide) h360 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h362 := split_prime (n := 2609709921) (s := 5079072768) (p := 61) (r := 2) (by decide) h361 (fun _ => h356)
  have h363 := split_prime (n := 2609709921) (s := 5079072768) (p := 59) (r := 2) (by decide) h362 (fun _ => h355)
  have h364 := split_prime (n := 2609709921) (s := 5079072768) (p := 57) (r := 2) (by decide) h363 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h365 := split_prime (n := 2609709921) (s := 5079072768) (p := 55) (r := 2) (by decide) h364 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h366 := split_prime (n := 2609709921) (s := 5079072768) (p := 53) (r := 2) (by decide) h365 (fun _ => h354)
  have h367 := split_prime (n := 2609709921) (s := 5079072768) (p := 51) (r := 2) (by decide) h366 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h368 := split_prime (n := 2609709921) (s := 5079072768) (p := 49) (r := 2) (by decide) h367 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h369 := power 55525743 105814016 47 2 3 (by decide +kernel)
  have h370 := split_power (n := 55525743) (s := 105814016) (p := 47) (e := 1) (r := 3) h368 h369
  have h371 := power 55525743 105814016 53 1 3 (by decide +kernel)
  have h372 := power 55525743 105814016 59 1 3 (by decide +kernel)
  have h373 := scan 55525743 105814016 61 4 (by decide +kernel)
  have h374 := split_prime (n := 55525743) (s := 105814016) (p := 59) (r := 3) (by decide) h373 (fun _ => h372)
  have h375 := split_prime (n := 55525743) (s := 105814016) (p := 57) (r := 3) (by decide) h374 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h376 := split_prime (n := 55525743) (s := 105814016) (p := 55) (r := 3) (by decide) h375 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h377 := split_prime (n := 55525743) (s := 105814016) (p := 53) (r := 3) (by decide) h376 (fun _ => h371)
  have h378 := split_prime (n := 55525743) (s := 105814016) (p := 51) (r := 3) (by decide) h377 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h379 := split_prime (n := 55525743) (s := 105814016) (p := 49) (r := 3) (by decide) h378 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h380 := split_prime (n := 55525743) (s := 105814016) (p := 47) (r := 3) (by decide) h379 (fun _ => h370)
  have h381 := split_prime (n := 55525743) (s := 105814016) (p := 45) (r := 3) (by decide) h380 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h382 := split_prime (n := 55525743) (s := 105814016) (p := 43) (r := 3) (by decide) h381 (fun _ => h353)
  have h383 := split_prime (n := 55525743) (s := 105814016) (p := 41) (r := 3) (by decide) h382 (fun _ => h324)
  have h384 := split_prime (n := 55525743) (s := 105814016) (p := 39) (r := 3) (by decide) h383 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h385 := split_prime (n := 55525743) (s := 105814016) (p := 37) (r := 3) (by decide) h384 (fun _ => h297)
  have h386 := split_prime (n := 55525743) (s := 105814016) (p := 35) (r := 3) (by decide) h385 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h387 := split_prime (n := 55525743) (s := 105814016) (p := 33) (r := 3) (by decide) h386 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h388 := power 1791153 3306688 31 2 4 (by decide +kernel)
  have h389 := split_power (n := 1791153) (s := 3306688) (p := 31) (e := 1) (r := 4) h387 h388
  have h390 := power 66272661 125654144 41 1 3 (by decide +kernel)
  have h391 := power 2849724423 5528782336 47 1 2 (by decide +kernel)
  have h392 := scan 2849724423 5528782336 49 3 (by decide +kernel)
  have h393 := split_prime (n := 2849724423) (s := 5528782336) (p := 47) (r := 2) (by decide) h392 (fun _ => h391)
  have h394 := split_prime (n := 2849724423) (s := 5528782336) (p := 45) (r := 2) (by decide) h393 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h395 := power 66272661 125654144 43 2 3 (by decide +kernel)
  have h396 := split_power (n := 66272661) (s := 125654144) (p := 43) (e := 1) (r := 3) h394 h395
  have h397 := scan 66272661 125654144 45 4 (by decide +kernel)
  have h398 := split_prime (n := 66272661) (s := 125654144) (p := 43) (r := 3) (by decide) h397 (fun _ => h396)
  have h399 := split_prime (n := 66272661) (s := 125654144) (p := 41) (r := 3) (by decide) h398 (fun _ => h390)
  have h400 := split_prime (n := 66272661) (s := 125654144) (p := 39) (r := 3) (by decide) h399 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h401 := power 1791153 3306688 37 2 4 (by decide +kernel)
  have h402 := split_power (n := 1791153) (s := 3306688) (p := 37) (e := 1) (r := 4) h400 h401
  have h403 := power 1791153 3306688 41 1 4 (by decide +kernel)
  have h404 := scan 1791153 3306688 43 5 (by decide +kernel)
  have h405 := split_prime (n := 1791153) (s := 3306688) (p := 41) (r := 4) (by decide) h404 (fun _ => h403)
  have h406 := split_prime (n := 1791153) (s := 3306688) (p := 39) (r := 4) (by decide) h405 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h407 := split_prime (n := 1791153) (s := 3306688) (p := 37) (r := 4) (by decide) h406 (fun _ => h402)
  have h408 := split_prime (n := 1791153) (s := 3306688) (p := 35) (r := 4) (by decide) h407 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h409 := split_prime (n := 1791153) (s := 3306688) (p := 33) (r := 4) (by decide) h408 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h410 := split_prime (n := 1791153) (s := 3306688) (p := 31) (r := 4) (by decide) h409 (fun _ => h389)
  have h411 := split_prime (n := 1791153) (s := 3306688) (p := 29) (r := 4) (by decide) h410 (fun _ => h251)
  have h412 := split_prime (n := 1791153) (s := 3306688) (p := 27) (r := 4) (by decide) h411 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h413 := split_prime (n := 1791153) (s := 3306688) (p := 25) (r := 4) (by decide) h412 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h414 := split_prime (n := 1791153) (s := 3306688) (p := 23) (r := 4) (by decide) h413 (fun _ => h169)
  have h415 := split_prime (n := 1791153) (s := 3306688) (p := 21) (r := 4) (by decide) h414 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h416 := split_prime (n := 1791153) (s := 3306688) (p := 19) (r := 4) (by decide) h415 (fun _ => h129)
  have h417 := split_prime (n := 1791153) (s := 3306688) (p := 17) (r := 4) (by decide) h416 (fun _ => h76)
  have h418 := split_prime (n := 1791153) (s := 3306688) (p := 15) (r := 4) (by decide) h417 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h419 := power 23284989 43223136 17 1 4 (by decide +kernel)
  have h420 := power 23284989 43223136 19 1 4 (by decide +kernel)
  have h421 := power 23284989 43223136 23 1 4 (by decide +kernel)
  have h422 := power 23284989 43223136 29 1 4 (by decide +kernel)
  have h423 := scan 23284989 43223136 31 5 (by decide +kernel)
  have h424 := split_prime (n := 23284989) (s := 43223136) (p := 29) (r := 4) (by decide) h423 (fun _ => h422)
  have h425 := split_prime (n := 23284989) (s := 43223136) (p := 27) (r := 4) (by decide) h424 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h426 := split_prime (n := 23284989) (s := 43223136) (p := 25) (r := 4) (by decide) h425 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h427 := split_prime (n := 23284989) (s := 43223136) (p := 23) (r := 4) (by decide) h426 (fun _ => h421)
  have h428 := split_prime (n := 23284989) (s := 43223136) (p := 21) (r := 4) (by decide) h427 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h429 := split_prime (n := 23284989) (s := 43223136) (p := 19) (r := 4) (by decide) h428 (fun _ => h420)
  have h430 := split_prime (n := 23284989) (s := 43223136) (p := 17) (r := 4) (by decide) h429 (fun _ => h419)
  have h431 := split_prime (n := 23284989) (s := 43223136) (p := 15) (r := 4) (by decide) h430 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h432 := power 137781 236192 13 3 5 (by decide +kernel)
  have h433 := split_power (n := 137781) (s := 236192) (p := 13) (e := 2) (r := 5) h431 h432
  have h434 := split_power (n := 137781) (s := 236192) (p := 13) (e := 1) (r := 5) h418 h433
  have h435 := power 44503263 85029120 23 1 3 (by decide +kernel)
  have h436 := power 44503263 85029120 29 1 3 (by decide +kernel)
  have h437 := power 44503263 85029120 31 1 3 (by decide +kernel)
  have h438 := power 44503263 85029120 37 1 3 (by decide +kernel)
  have h439 := power 44503263 85029120 41 1 3 (by decide +kernel)
  have h440 := power 1913640309 3741281280 47 1 2 (by decide +kernel)
  have h441 := power 1913640309 3741281280 53 1 2 (by decide +kernel)
  have h442 := power 1913640309 3741281280 59 1 2 (by decide +kernel)
  have h443 := power 1913640309 3741281280 61 1 2 (by decide +kernel)
  have h444 := power 1913640309 3741281280 67 1 2 (by decide +kernel)
  have h445 := power 1913640309 3741281280 71 1 2 (by decide +kernel)
  have h446 := power 1913640309 3741281280 73 1 2 (by decide +kernel)
  have h447 := scan 1913640309 3741281280 75 3 (by decide +kernel)
  have h448 := split_prime (n := 1913640309) (s := 3741281280) (p := 73) (r := 2) (by decide) h447 (fun _ => h446)
  have h449 := split_prime (n := 1913640309) (s := 3741281280) (p := 71) (r := 2) (by decide) h448 (fun _ => h445)
  have h450 := split_prime (n := 1913640309) (s := 3741281280) (p := 69) (r := 2) (by decide) h449 (fun hp => False.elim ((by decide : ¬ Nat.Prime 69) hp))
  have h451 := split_prime (n := 1913640309) (s := 3741281280) (p := 67) (r := 2) (by decide) h450 (fun _ => h444)
  have h452 := split_prime (n := 1913640309) (s := 3741281280) (p := 65) (r := 2) (by decide) h451 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h453 := split_prime (n := 1913640309) (s := 3741281280) (p := 63) (r := 2) (by decide) h452 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h454 := split_prime (n := 1913640309) (s := 3741281280) (p := 61) (r := 2) (by decide) h453 (fun _ => h443)
  have h455 := split_prime (n := 1913640309) (s := 3741281280) (p := 59) (r := 2) (by decide) h454 (fun _ => h442)
  have h456 := split_prime (n := 1913640309) (s := 3741281280) (p := 57) (r := 2) (by decide) h455 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h457 := split_prime (n := 1913640309) (s := 3741281280) (p := 55) (r := 2) (by decide) h456 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h458 := split_prime (n := 1913640309) (s := 3741281280) (p := 53) (r := 2) (by decide) h457 (fun _ => h441)
  have h459 := split_prime (n := 1913640309) (s := 3741281280) (p := 51) (r := 2) (by decide) h458 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h460 := split_prime (n := 1913640309) (s := 3741281280) (p := 49) (r := 2) (by decide) h459 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h461 := split_prime (n := 1913640309) (s := 3741281280) (p := 47) (r := 2) (by decide) h460 (fun _ => h440)
  have h462 := split_prime (n := 1913640309) (s := 3741281280) (p := 45) (r := 2) (by decide) h461 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h463 := power 44503263 85029120 43 2 3 (by decide +kernel)
  have h464 := split_power (n := 44503263) (s := 85029120) (p := 43) (e := 1) (r := 3) h462 h463
  have h465 := power 44503263 85029120 47 1 3 (by decide +kernel)
  have h466 := scan 44503263 85029120 49 4 (by decide +kernel)
  have h467 := split_prime (n := 44503263) (s := 85029120) (p := 47) (r := 3) (by decide) h466 (fun _ => h465)
  have h468 := split_prime (n := 44503263) (s := 85029120) (p := 45) (r := 3) (by decide) h467 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h469 := split_prime (n := 44503263) (s := 85029120) (p := 43) (r := 3) (by decide) h468 (fun _ => h464)
  have h470 := split_prime (n := 44503263) (s := 85029120) (p := 41) (r := 3) (by decide) h469 (fun _ => h439)
  have h471 := split_prime (n := 44503263) (s := 85029120) (p := 39) (r := 3) (by decide) h470 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h472 := split_prime (n := 44503263) (s := 85029120) (p := 37) (r := 3) (by decide) h471 (fun _ => h438)
  have h473 := split_prime (n := 44503263) (s := 85029120) (p := 35) (r := 3) (by decide) h472 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h474 := split_prime (n := 44503263) (s := 85029120) (p := 33) (r := 3) (by decide) h473 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h475 := split_prime (n := 44503263) (s := 85029120) (p := 31) (r := 3) (by decide) h474 (fun _ => h437)
  have h476 := split_prime (n := 44503263) (s := 85029120) (p := 29) (r := 3) (by decide) h475 (fun _ => h436)
  have h477 := split_prime (n := 44503263) (s := 85029120) (p := 27) (r := 3) (by decide) h476 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h478 := split_prime (n := 44503263) (s := 85029120) (p := 25) (r := 3) (by decide) h477 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h479 := split_prime (n := 44503263) (s := 85029120) (p := 23) (r := 3) (by decide) h478 (fun _ => h435)
  have h480 := split_jump (n := 44503263) (s := 85029120) (p := 21) (B := 21) (r := 3) (by decide) (by decide) h479
  have h481 := power 2342277 4251456 19 2 4 (by decide +kernel)
  have h482 := split_power (n := 2342277) (s := 4251456) (p := 19) (e := 1) (r := 4) h480 h481
  have h483 := power 53872371 102034944 29 1 3 (by decide +kernel)
  have h484 := power 53872371 102034944 31 1 3 (by decide +kernel)
  have h485 := power 53872371 102034944 37 1 3 (by decide +kernel)
  have h486 := scan 53872371 102034944 39 4 (by decide +kernel)
  have h487 := split_prime (n := 53872371) (s := 102034944) (p := 37) (r := 3) (by decide) h486 (fun _ => h485)
  have h488 := split_prime (n := 53872371) (s := 102034944) (p := 35) (r := 3) (by decide) h487 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h489 := split_prime (n := 53872371) (s := 102034944) (p := 33) (r := 3) (by decide) h488 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h490 := split_prime (n := 53872371) (s := 102034944) (p := 31) (r := 3) (by decide) h489 (fun _ => h484)
  have h491 := split_prime (n := 53872371) (s := 102034944) (p := 29) (r := 3) (by decide) h490 (fun _ => h483)
  have h492 := split_prime (n := 53872371) (s := 102034944) (p := 27) (r := 3) (by decide) h491 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h493 := split_prime (n := 53872371) (s := 102034944) (p := 25) (r := 3) (by decide) h492 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h494 := power 2342277 4251456 23 2 4 (by decide +kernel)
  have h495 := split_power (n := 2342277) (s := 4251456) (p := 23) (e := 1) (r := 4) h493 h494
  have h496 := power 67926033 127543680 31 1 3 (by decide +kernel)
  have h497 := scan 67926033 127543680 33 4 (by decide +kernel)
  have h498 := split_prime (n := 67926033) (s := 127543680) (p := 31) (r := 3) (by decide) h497 (fun _ => h496)
  have h499 := power 2342277 4251456 29 2 4 (by decide +kernel)
  have h500 := split_power (n := 2342277) (s := 4251456) (p := 29) (e := 1) (r := 4) h498 h499
  have h501 := power 2342277 4251456 31 1 4 (by decide +kernel)
  have h502 := scan 2342277 4251456 33 5 (by decide +kernel)
  have h503 := split_prime (n := 2342277) (s := 4251456) (p := 31) (r := 4) (by decide) h502 (fun _ => h501)
  have h504 := split_prime (n := 2342277) (s := 4251456) (p := 29) (r := 4) (by decide) h503 (fun _ => h500)
  have h505 := split_prime (n := 2342277) (s := 4251456) (p := 27) (r := 4) (by decide) h504 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h506 := split_prime (n := 2342277) (s := 4251456) (p := 25) (r := 4) (by decide) h505 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h507 := split_prime (n := 2342277) (s := 4251456) (p := 23) (r := 4) (by decide) h506 (fun _ => h495)
  have h508 := split_prime (n := 2342277) (s := 4251456) (p := 21) (r := 4) (by decide) h507 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h509 := split_prime (n := 2342277) (s := 4251456) (p := 19) (r := 4) (by decide) h508 (fun _ => h482)
  have h510 := power 39818709 72510944 19 1 4 (by decide +kernel)
  have h511 := power 39818709 72510944 23 1 4 (by decide +kernel)
  have h512 := power 39818709 72510944 29 1 4 (by decide +kernel)
  have h513 := power 39818709 72510944 31 1 4 (by decide +kernel)
  have h514 := scan 39818709 72510944 33 5 (by decide +kernel)
  have h515 := split_prime (n := 39818709) (s := 72510944) (p := 31) (r := 4) (by decide) h514 (fun _ => h513)
  have h516 := split_prime (n := 39818709) (s := 72510944) (p := 29) (r := 4) (by decide) h515 (fun _ => h512)
  have h517 := split_prime (n := 39818709) (s := 72510944) (p := 27) (r := 4) (by decide) h516 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h518 := split_prime (n := 39818709) (s := 72510944) (p := 25) (r := 4) (by decide) h517 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h519 := split_prime (n := 39818709) (s := 72510944) (p := 23) (r := 4) (by decide) h518 (fun _ => h511)
  have h520 := split_prime (n := 39818709) (s := 72510944) (p := 21) (r := 4) (by decide) h519 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h521 := split_prime (n := 39818709) (s := 72510944) (p := 19) (r := 4) (by decide) h520 (fun _ => h510)
  have h522 := power 137781 236192 17 3 5 (by decide +kernel)
  have h523 := split_power (n := 137781) (s := 236192) (p := 17) (e := 2) (r := 5) h521 h522
  have h524 := split_power (n := 137781) (s := 236192) (p := 17) (e := 1) (r := 5) h509 h523
  have h525 := power 1746098613 3401164800 41 1 2 (by decide +kernel)
  have h526 := power 1746098613 3401164800 43 1 2 (by decide +kernel)
  have h527 := power 1746098613 3401164800 47 1 2 (by decide +kernel)
  have h528 := power 1746098613 3401164800 53 1 2 (by decide +kernel)
  have h529 := power 1746098613 3401164800 59 1 2 (by decide +kernel)
  have h530 := power 1746098613 3401164800 61 1 2 (by decide +kernel)
  have h531 := power 1746098613 3401164800 67 1 2 (by decide +kernel)
  have h532 := scan 1746098613 3401164800 69 3 (by decide +kernel)
  have h533 := split_prime (n := 1746098613) (s := 3401164800) (p := 67) (r := 2) (by decide) h532 (fun _ => h531)
  have h534 := split_prime (n := 1746098613) (s := 3401164800) (p := 65) (r := 2) (by decide) h533 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h535 := split_prime (n := 1746098613) (s := 3401164800) (p := 63) (r := 2) (by decide) h534 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h536 := split_prime (n := 1746098613) (s := 3401164800) (p := 61) (r := 2) (by decide) h535 (fun _ => h530)
  have h537 := split_prime (n := 1746098613) (s := 3401164800) (p := 59) (r := 2) (by decide) h536 (fun _ => h529)
  have h538 := split_prime (n := 1746098613) (s := 3401164800) (p := 57) (r := 2) (by decide) h537 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h539 := split_prime (n := 1746098613) (s := 3401164800) (p := 55) (r := 2) (by decide) h538 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h540 := split_prime (n := 1746098613) (s := 3401164800) (p := 53) (r := 2) (by decide) h539 (fun _ => h528)
  have h541 := split_prime (n := 1746098613) (s := 3401164800) (p := 51) (r := 2) (by decide) h540 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h542 := split_prime (n := 1746098613) (s := 3401164800) (p := 49) (r := 2) (by decide) h541 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h543 := split_prime (n := 1746098613) (s := 3401164800) (p := 47) (r := 2) (by decide) h542 (fun _ => h527)
  have h544 := split_prime (n := 1746098613) (s := 3401164800) (p := 45) (r := 2) (by decide) h543 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h545 := split_prime (n := 1746098613) (s := 3401164800) (p := 43) (r := 2) (by decide) h544 (fun _ => h526)
  have h546 := split_prime (n := 1746098613) (s := 3401164800) (p := 41) (r := 2) (by decide) h545 (fun _ => h525)
  have h547 := split_prime (n := 1746098613) (s := 3401164800) (p := 39) (r := 2) (by decide) h546 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h548 := split_jump (n := 1746098613) (s := 3401164800) (p := 31) (B := 37) (r := 2) (by decide) (by decide) h547
  have h549 := power 60210297 113372160 29 2 3 (by decide +kernel)
  have h550 := split_power (n := 60210297) (s := 113372160) (p := 29) (e := 1) (r := 3) h548 h549
  have h551 := power 1866519207 3627909120 37 1 2 (by decide +kernel)
  have h552 := power 1866519207 3627909120 41 1 2 (by decide +kernel)
  have h553 := power 1866519207 3627909120 43 1 2 (by decide +kernel)
  have h554 := power 1866519207 3627909120 47 1 2 (by decide +kernel)
  have h555 := power 1866519207 3627909120 53 1 2 (by decide +kernel)
  have h556 := power 1866519207 3627909120 59 1 2 (by decide +kernel)
  have h557 := power 1866519207 3627909120 61 1 2 (by decide +kernel)
  have h558 := power 1866519207 3627909120 67 1 2 (by decide +kernel)
  have h559 := scan 1866519207 3627909120 69 3 (by decide +kernel)
  have h560 := split_prime (n := 1866519207) (s := 3627909120) (p := 67) (r := 2) (by decide) h559 (fun _ => h558)
  have h561 := split_prime (n := 1866519207) (s := 3627909120) (p := 65) (r := 2) (by decide) h560 (fun hp => False.elim ((by decide : ¬ Nat.Prime 65) hp))
  have h562 := split_prime (n := 1866519207) (s := 3627909120) (p := 63) (r := 2) (by decide) h561 (fun hp => False.elim ((by decide : ¬ Nat.Prime 63) hp))
  have h563 := split_prime (n := 1866519207) (s := 3627909120) (p := 61) (r := 2) (by decide) h562 (fun _ => h557)
  have h564 := split_prime (n := 1866519207) (s := 3627909120) (p := 59) (r := 2) (by decide) h563 (fun _ => h556)
  have h565 := split_prime (n := 1866519207) (s := 3627909120) (p := 57) (r := 2) (by decide) h564 (fun hp => False.elim ((by decide : ¬ Nat.Prime 57) hp))
  have h566 := split_prime (n := 1866519207) (s := 3627909120) (p := 55) (r := 2) (by decide) h565 (fun hp => False.elim ((by decide : ¬ Nat.Prime 55) hp))
  have h567 := split_prime (n := 1866519207) (s := 3627909120) (p := 53) (r := 2) (by decide) h566 (fun _ => h555)
  have h568 := split_prime (n := 1866519207) (s := 3627909120) (p := 51) (r := 2) (by decide) h567 (fun hp => False.elim ((by decide : ¬ Nat.Prime 51) hp))
  have h569 := split_prime (n := 1866519207) (s := 3627909120) (p := 49) (r := 2) (by decide) h568 (fun hp => False.elim ((by decide : ¬ Nat.Prime 49) hp))
  have h570 := split_prime (n := 1866519207) (s := 3627909120) (p := 47) (r := 2) (by decide) h569 (fun _ => h554)
  have h571 := split_prime (n := 1866519207) (s := 3627909120) (p := 45) (r := 2) (by decide) h570 (fun hp => False.elim ((by decide : ¬ Nat.Prime 45) hp))
  have h572 := split_prime (n := 1866519207) (s := 3627909120) (p := 43) (r := 2) (by decide) h571 (fun _ => h553)
  have h573 := split_prime (n := 1866519207) (s := 3627909120) (p := 41) (r := 2) (by decide) h572 (fun _ => h552)
  have h574 := split_prime (n := 1866519207) (s := 3627909120) (p := 39) (r := 2) (by decide) h573 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h575 := split_prime (n := 1866519207) (s := 3627909120) (p := 37) (r := 2) (by decide) h574 (fun _ => h551)
  have h576 := split_prime (n := 1866519207) (s := 3627909120) (p := 35) (r := 2) (by decide) h575 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h577 := split_jump (n := 1866519207) (s := 3627909120) (p := 33) (B := 33) (r := 2) (by decide) (by decide) h576
  have h578 := power 60210297 113372160 31 2 3 (by decide +kernel)
  have h579 := split_power (n := 60210297) (s := 113372160) (p := 31) (e := 1) (r := 3) h577 h578
  have h580 := power 60210297 113372160 37 1 3 (by decide +kernel)
  have h581 := power 60210297 113372160 41 1 3 (by decide +kernel)
  have h582 := power 60210297 113372160 43 1 3 (by decide +kernel)
  have h583 := scan 60210297 113372160 45 4 (by decide +kernel)
  have h584 := split_prime (n := 60210297) (s := 113372160) (p := 43) (r := 3) (by decide) h583 (fun _ => h582)
  have h585 := split_prime (n := 60210297) (s := 113372160) (p := 41) (r := 3) (by decide) h584 (fun _ => h581)
  have h586 := split_prime (n := 60210297) (s := 113372160) (p := 39) (r := 3) (by decide) h585 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h587 := split_prime (n := 60210297) (s := 113372160) (p := 37) (r := 3) (by decide) h586 (fun _ => h580)
  have h588 := split_prime (n := 60210297) (s := 113372160) (p := 35) (r := 3) (by decide) h587 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h589 := split_prime (n := 60210297) (s := 113372160) (p := 33) (r := 3) (by decide) h588 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h590 := split_prime (n := 60210297) (s := 113372160) (p := 31) (r := 3) (by decide) h589 (fun _ => h579)
  have h591 := split_prime (n := 60210297) (s := 113372160) (p := 29) (r := 3) (by decide) h590 (fun _ => h550)
  have h592 := split_prime (n := 60210297) (s := 113372160) (p := 27) (r := 3) (by decide) h591 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h593 := split_prime (n := 60210297) (s := 113372160) (p := 25) (r := 3) (by decide) h592 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h594 := power 2617839 4723840 23 2 4 (by decide +kernel)
  have h595 := split_power (n := 2617839) (s := 4723840) (p := 23) (e := 1) (r := 4) h593 h594
  have h596 := power 2353437261 4534886400 37 1 2 (by decide +kernel)
  have h597 := power 2353437261 4534886400 41 1 2 (by decide +kernel)
  have h598 := power 2353437261 4534886400 43 1 2 (by decide +kernel)
  have h599 := scan 2353437261 4534886400 45 3 (by decide +kernel)
  have h600 := split_prime (n := 2353437261) (s := 4534886400) (p := 43) (r := 2) (by decide) h599 (fun _ => h598)
  have h601 := split_prime (n := 2353437261) (s := 4534886400) (p := 41) (r := 2) (by decide) h600 (fun _ => h597)
  have h602 := split_prime (n := 2353437261) (s := 4534886400) (p := 39) (r := 2) (by decide) h601 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h603 := split_prime (n := 2353437261) (s := 4534886400) (p := 37) (r := 2) (by decide) h602 (fun _ => h596)
  have h604 := split_prime (n := 2353437261) (s := 4534886400) (p := 35) (r := 2) (by decide) h603 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h605 := split_prime (n := 2353437261) (s := 4534886400) (p := 33) (r := 2) (by decide) h604 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h606 := power 75917331 141715200 31 2 3 (by decide +kernel)
  have h607 := split_power (n := 75917331) (s := 141715200) (p := 31) (e := 1) (r := 3) h605 h606
  have h608 := scan 75917331 141715200 33 4 (by decide +kernel)
  have h609 := split_prime (n := 75917331) (s := 141715200) (p := 31) (r := 3) (by decide) h608 (fun _ => h607)
  have h610 := power 2617839 4723840 29 2 4 (by decide +kernel)
  have h611 := split_power (n := 2617839) (s := 4723840) (p := 29) (e := 1) (r := 4) h609 h610
  have h612 := power 81153009 151162880 37 1 3 (by decide +kernel)
  have h613 := scan 81153009 151162880 39 4 (by decide +kernel)
  have h614 := split_prime (n := 81153009) (s := 151162880) (p := 37) (r := 3) (by decide) h613 (fun _ => h612)
  have h615 := split_prime (n := 81153009) (s := 151162880) (p := 35) (r := 3) (by decide) h614 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h616 := split_prime (n := 81153009) (s := 151162880) (p := 33) (r := 3) (by decide) h615 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h617 := power 2617839 4723840 31 2 4 (by decide +kernel)
  have h618 := split_power (n := 2617839) (s := 4723840) (p := 31) (e := 1) (r := 4) h616 h617
  have h619 := scan 2617839 4723840 33 5 (by decide +kernel)
  have h620 := split_prime (n := 2617839) (s := 4723840) (p := 31) (r := 4) (by decide) h619 (fun _ => h618)
  have h621 := split_prime (n := 2617839) (s := 4723840) (p := 29) (r := 4) (by decide) h620 (fun _ => h611)
  have h622 := split_prime (n := 2617839) (s := 4723840) (p := 27) (r := 4) (by decide) h621 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h623 := split_prime (n := 2617839) (s := 4723840) (p := 25) (r := 4) (by decide) h622 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h624 := split_prime (n := 2617839) (s := 4723840) (p := 23) (r := 4) (by decide) h623 (fun _ => h595)
  have h625 := split_prime (n := 2617839) (s := 4723840) (p := 21) (r := 4) (by decide) h624 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h626 := power 49738941 89989152 23 1 4 (by decide +kernel)
  have h627 := scan 49738941 89989152 25 5 (by decide +kernel)
  have h628 := split_prime (n := 49738941) (s := 89989152) (p := 23) (r := 4) (by decide) h627 (fun _ => h626)
  have h629 := split_prime (n := 49738941) (s := 89989152) (p := 21) (r := 4) (by decide) h628 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h630 := power 137781 236192 19 3 5 (by decide +kernel)
  have h631 := split_power (n := 137781) (s := 236192) (p := 19) (e := 2) (r := 5) h629 h630
  have h632 := split_power (n := 137781) (s := 236192) (p := 19) (e := 1) (r := 5) h625 h631
  have h633 := power 91899927 170058240 31 1 3 (by decide +kernel)
  have h634 := scan 91899927 170058240 33 4 (by decide +kernel)
  have h635 := split_prime (n := 91899927) (s := 170058240) (p := 31) (r := 3) (by decide) h634 (fun _ => h633)
  have h636 := power 3168963 5668608 29 2 4 (by decide +kernel)
  have h637 := split_power (n := 3168963) (s := 5668608) (p := 29) (e := 1) (r := 4) h635 h636
  have h638 := scan 3168963 5668608 31 5 (by decide +kernel)
  have h639 := split_prime (n := 3168963) (s := 5668608) (p := 29) (r := 4) (by decide) h638 (fun _ => h637)
  have h640 := split_prime (n := 3168963) (s := 5668608) (p := 27) (r := 4) (by decide) h639 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h641 := split_prime (n := 3168963) (s := 5668608) (p := 25) (r := 4) (by decide) h640 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h642 := power 137781 236192 23 2 5 (by decide +kernel)
  have h643 := split_power (n := 137781) (s := 236192) (p := 23) (e := 1) (r := 5) h641 h642
  have h644 := scan 137781 236192 25 6 (by decide +kernel)
  have h645 := split_prime (n := 137781) (s := 236192) (p := 23) (r := 5) (by decide) h644 (fun _ => h643)
  have h646 := split_prime (n := 137781) (s := 236192) (p := 21) (r := 5) (by decide) h645 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h647 := split_prime (n := 137781) (s := 236192) (p := 19) (r := 5) (by decide) h646 (fun _ => h632)
  have h648 := split_prime (n := 137781) (s := 236192) (p := 17) (r := 5) (by decide) h647 (fun _ => h524)
  have h649 := split_prime (n := 137781) (s := 236192) (p := 15) (r := 5) (by decide) h648 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h650 := split_prime (n := 137781) (s := 236192) (p := 13) (r := 5) (by decide) h649 (fun _ => h434)
  have h651 := split_prime (n := 137781) (s := 236192) (p := 11) (r := 5) (by decide) h650 (fun _ => h75)
  have h652 := split_prime (n := 137781) (s := 236192) (p := 9) (r := 5) (by decide) h651 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h653 := power 964467 1682868 11 1 5 (by decide +kernel)
  have h654 := power 964467 1682868 13 1 5 (by decide +kernel)
  have h655 := power 964467 1682868 17 1 5 (by decide +kernel)
  have h656 := power 964467 1682868 19 1 5 (by decide +kernel)
  have h657 := power 22182741 40388832 29 1 4 (by decide +kernel)
  have h658 := scan 22182741 40388832 31 5 (by decide +kernel)
  have h659 := split_prime (n := 22182741) (s := 40388832) (p := 29) (r := 4) (by decide) h658 (fun _ => h657)
  have h660 := split_prime (n := 22182741) (s := 40388832) (p := 27) (r := 4) (by decide) h659 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h661 := split_prime (n := 22182741) (s := 40388832) (p := 25) (r := 4) (by decide) h660 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h662 := power 964467 1682868 23 2 5 (by decide +kernel)
  have h663 := split_power (n := 964467) (s := 1682868) (p := 23) (e := 1) (r := 5) h661 h662
  have h664 := scan 964467 1682868 25 6 (by decide +kernel)
  have h665 := split_prime (n := 964467) (s := 1682868) (p := 23) (r := 5) (by decide) h664 (fun _ => h663)
  have h666 := split_prime (n := 964467) (s := 1682868) (p := 21) (r := 5) (by decide) h665 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h667 := split_prime (n := 964467) (s := 1682868) (p := 19) (r := 5) (by decide) h666 (fun _ => h656)
  have h668 := split_prime (n := 964467) (s := 1682868) (p := 17) (r := 5) (by decide) h667 (fun _ => h655)
  have h669 := split_prime (n := 964467) (s := 1682868) (p := 15) (r := 5) (by decide) h668 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h670 := split_prime (n := 964467) (s := 1682868) (p := 13) (r := 5) (by decide) h669 (fun _ => h654)
  have h671 := split_prime (n := 964467) (s := 1682868) (p := 11) (r := 5) (by decide) h670 (fun _ => h653)
  have h672 := split_prime (n := 964467) (s := 1682868) (p := 9) (r := 5) (by decide) h671 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h673 := power 19683 29524 7 3 6 (by decide +kernel)
  have h674 := split_power (n := 19683) (s := 29524) (p := 7) (e := 2) (r := 6) h672 h673
  have h675 := split_power (n := 19683) (s := 29524) (p := 7) (e := 1) (r := 6) h652 h674
  have h676 := power 2814669 4960032 17 1 4 (by decide +kernel)
  have h677 := power 53478711 99200640 23 1 3 (by decide +kernel)
  have h678 := power 53478711 99200640 29 1 3 (by decide +kernel)
  have h679 := power 53478711 99200640 31 1 3 (by decide +kernel)
  have h680 := scan 53478711 99200640 33 4 (by decide +kernel)
  have h681 := split_prime (n := 53478711) (s := 99200640) (p := 31) (r := 3) (by decide) h680 (fun _ => h679)
  have h682 := split_prime (n := 53478711) (s := 99200640) (p := 29) (r := 3) (by decide) h681 (fun _ => h678)
  have h683 := split_prime (n := 53478711) (s := 99200640) (p := 27) (r := 3) (by decide) h682 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h684 := split_prime (n := 53478711) (s := 99200640) (p := 25) (r := 3) (by decide) h683 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h685 := split_prime (n := 53478711) (s := 99200640) (p := 23) (r := 3) (by decide) h684 (fun _ => h677)
  have h686 := split_prime (n := 53478711) (s := 99200640) (p := 21) (r := 3) (by decide) h685 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h687 := power 2814669 4960032 19 2 4 (by decide +kernel)
  have h688 := split_power (n := 2814669) (s := 4960032) (p := 19) (e := 1) (r := 4) h686 h687
  have h689 := scan 2814669 4960032 21 5 (by decide +kernel)
  have h690 := split_prime (n := 2814669) (s := 4960032) (p := 19) (r := 4) (by decide) h689 (fun _ => h688)
  have h691 := split_prime (n := 2814669) (s := 4960032) (p := 17) (r := 4) (by decide) h690 (fun _ => h676)
  have h692 := split_prime (n := 2814669) (s := 4960032) (p := 15) (r := 4) (by decide) h691 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h693 := power 216513 354288 13 2 5 (by decide +kernel)
  have h694 := split_power (n := 216513) (s := 354288) (p := 13) (e := 1) (r := 5) h692 h693
  have h695 := scan 216513 354288 15 6 (by decide +kernel)
  have h696 := split_prime (n := 216513) (s := 354288) (p := 13) (r := 5) (by decide) h695 (fun _ => h694)
  have h697 := power 19683 29524 11 2 6 (by decide +kernel)
  have h698 := split_power (n := 19683) (s := 29524) (p := 11) (e := 1) (r := 6) h696 h697
  have h699 := power 4349943 7440048 19 1 4 (by decide +kernel)
  have h700 := scan 4349943 7440048 21 5 (by decide +kernel)
  have h701 := split_prime (n := 4349943) (s := 7440048) (p := 19) (r := 4) (by decide) h700 (fun _ => h699)
  have h702 := power 73949031 126894152 19 1 4 (by decide +kernel)
  have h703 := scan 73949031 126894152 21 5 (by decide +kernel)
  have h704 := split_prime (n := 73949031) (s := 126894152) (p := 19) (r := 4) (by decide) h703 (fun _ => h702)
  have h705 := power 255879 413336 17 3 5 (by decide +kernel)
  have h706 := split_power (n := 255879) (s := 413336) (p := 17) (e := 2) (r := 5) h704 h705
  have h707 := split_power (n := 255879) (s := 413336) (p := 17) (e := 1) (r := 5) h701 h706
  have h708 := scan 255879 413336 19 6 (by decide +kernel)
  have h709 := split_prime (n := 255879) (s := 413336) (p := 17) (r := 5) (by decide) h708 (fun _ => h707)
  have h710 := split_prime (n := 255879) (s := 413336) (p := 15) (r := 5) (by decide) h709 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h711 := power 19683 29524 13 2 6 (by decide +kernel)
  have h712 := split_power (n := 19683) (s := 29524) (p := 13) (e := 1) (r := 6) h710 h711
  have h713 := scan 19683 29524 15 7 (by decide +kernel)
  have h714 := split_prime (n := 19683) (s := 29524) (p := 13) (r := 6) (by decide) h713 (fun _ => h712)
  have h715 := split_prime (n := 19683) (s := 29524) (p := 11) (r := 6) (by decide) h714 (fun _ => h698)
  have h716 := split_prime (n := 19683) (s := 29524) (p := 9) (r := 6) (by decide) h715 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h717 := split_prime (n := 19683) (s := 29524) (p := 7) (r := 6) (by decide) h716 (fun _ => h675)
  exact h717
