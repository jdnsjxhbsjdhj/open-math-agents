import OMAStatements.S_oeis_a090075

/-!
# Compressing consecutive palindromes in reverse-and-add

Source: https://oeis.org/A090075
Credit: @huynd2210

For a positive palindrome, the next step is doubling. When the result
is also palindromic, the doubling is carry-free. Each step in a run
therefore raises the common power of two dividing all the digits.
A fourth doubling is impossible. Conversely one can prepend a palindromic
predecessor by halving the digits whenever they are all even.

Thus it suffices to study the last palindrome of an initial run. The four
bounds below count that last palindrome itself and all later returns.
-/

namespace OMA.R_oeis_a090075_R1
open OMA.S_oeis_a090075

lemma twice_lists {l r : List ℕ} (hl : l.Palindrome) (hr : r.Palindrome)
    (bl : ∀ d ∈ l, d < 10) (br : ∀ d ∈ r, d < 10)
    (hlen : l.length = r.length) (he : 2 * Nat.ofDigits 10 l = Nat.ofDigits 10 r) :
    r = l.map (2 * ·) := by
  induction hl generalizing r with
  | nil => exact List.length_eq_zero_iff.mp hlen.symm
  | singleton a =>
    cases hr with
    | nil => simp at hlen
    | singleton b => simp at he; simp [he]
    | cons_concat => simp at hlen
  | @cons_concat a u hu ih =>
    cases hr with
    | nil => simp at hlen
    | singleton => simp at hlen
    | @cons_concat b v hv =>
      have ab := bl a (by simp)
      have bb := br b (by simp)
      have bu : ∀ d ∈ u, d < 10 := fun d hd => bl d (by simp [hd])
      have bv : ∀ d ∈ v, d < 10 := fun d hd => br d (by simp [hd])
      have len : u.length = v.length := by simpa using hlen
      have bound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) bv
      simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, mul_zero, add_zero, len] at he
      have hba : b = 2*a := by
        by_contra h
        have hbad : 2*a = b+10 := by omega
        have aux : 2*(10^v.length*a) = 10^v.length*b + 10*10^v.length := by
          calc
            _ = 10^v.length*(2*a) := by ring
            _ = _ := by rw [hbad]; ring
        omega
      have inner : 2 * Nat.ofDigits 10 u = Nat.ofDigits 10 v := by
        have aux : 10^v.length*b = 2*(10^v.length*a) := by rw [hba]; ring
        rw [aux] at he
        omega
      have it := ih hv bu bv len inner
      simp [it,hba]


lemma double_of_pal {n : ℕ} (h : IsDecimalPalindrome n) : reverseAndAdd n = 2*n := by
  unfold reverseAndAdd reverseDigits10
  rw [List.Palindrome.reverse_eq h, Nat.ofDigits_digits, two_mul]

lemma step_pos {n : ℕ} (h : 0 < n) : 0 < reverseAndAdd n :=
  Nat.add_pos_left h _

lemma four_limit {n : ℕ} (hn : 0 < n) (he : ∀ d ∈ Nat.digits 10 n, 2^4 ∣ d) : False := by
  have zero (l : List ℕ) (hl : ∀ d ∈ l, d = 0) : Nat.ofDigits 10 l = 0 := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [Nat.ofDigits_cons, hl a (by simp), ih (by intro d hd; exact hl d (by simp [hd]))]
  have h := zero (Nat.digits 10 n) (by
    intro d hd
    have := Nat.digits_lt_base (by decide : 1 < 10) hd
    by_contra h
    have := Nat.le_of_dvd (by omega : 0 < d) (he d hd)
    omega)
  rw [Nat.ofDigits_digits] at h
  omega

lemma visit_step {n : ℕ} (hp : IsDecimalPalindrome n) :
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] n)}.encard =
      {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] (reverseAndAdd n))}.encard + 1 := by
  let T := {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] (reverseAndAdd n))}
  have hs : {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] n)} =
      insert 0 (Nat.succ '' T) := by
    ext m
    cases m with
    | zero => simp [hp]
    | succ m => simp [T, Function.iterate_succ_apply]
  rw [hs, Set.encard_insert_of_notMem (by simp), Nat.succ_injective.injOn.encard_image]

lemma start_at {k i : ℕ} (hfirst : ∀ j < i, ¬ IsDecimalPalindrome (reverseAndAdd^[j] k)) :
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] k)}.encard ≤
      {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] (reverseAndAdd^[i] k))}.encard := by
  let T := {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] (reverseAndAdd^[i] k))}
  apply le_trans _ (Set.encard_image_le (fun m => m + i) T)
  apply Set.encard_le_encard
  intro m hm
  have hi : i ≤ m := le_of_not_gt fun h => hfirst m h hm
  refine ⟨m-i, ?_, Nat.sub_add_cancel hi⟩
  change IsDecimalPalindrome (reverseAndAdd^[m-i] (reverseAndAdd^[i] k))
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hi]


lemma same_length {n : ℕ} (hn : 0 < n) (_hp : (Nat.digits 10 n).Palindrome)
    (hq : (Nat.digits 10 (2 * n)).Palindrome) :
    (Nat.digits 10 n).length = (Nat.digits 10 (2 * n)).length := by
  let k := (Nat.digits 10 n).length
  let d := Nat.digits 10 (2 * n)
  change k = d.length
  apply le_antisymm (Nat.le_length_digits_le 10 n (2 * n) (by omega))
  by_contra hle
  have hgt : k < d.length := lt_of_not_ge hle
  have hbound : n < 10 ^ k := Nat.lt_base_pow_length_digits (by decide)
  have hupper : 2 * n < 2 * 10 ^ k := Nat.mul_lt_mul_of_pos_left hbound (by decide)
  have hlower : 10 ^ k ≤ 2 * n :=
    (Nat.lt_digits_length_iff (k := k) (by decide : 1 < 10) (2 * n)).mp hgt
  have hlen_le : d.length ≤ k + 1 :=
    (Nat.digits_length_le_iff (k := k + 1) (by decide : 1 < 10) (2 * n)).mpr (by
      rw [pow_succ]
      omega)
  have hlen : d.length = k + 1 := by omega
  have hpow : 0 < (10 : ℕ) ^ k := by positivity
  have hdiv_low : 1 ≤ (2 * n) / 10 ^ k :=
    (Nat.le_div_iff_mul_le hpow).mpr (by simpa only [one_mul] using hlower)
  have hdiv_high : (2 * n) / 10 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpow).mpr hupper
  have hdiv : (2 * n) / 10 ^ k = 1 := by omega
  have hlast : d.getD k 0 = 1 := by
    change (Nat.digits 10 (2 * n)).getD k 0 = 1
    rw [Nat.getD_digits (2 * n) k (by decide : 2 ≤ 10), hdiv]
  have hfirst : d.getD 0 0 = (2 * n) % 10 := by
    simpa only [pow_zero, Nat.div_one] using Nat.getD_digits (2 * n) 0 (by decide : 2 ≤ 10)
  have hreverse : d.reverse = d := hq.reverse_eq
  have hends : d.reverse[0]? = d[k]? :=
    List.getElem?_reverse' (by simpa only [Nat.zero_add] using hlen.symm)
  have hsame : d.getD 0 0 = d.getD k 0 := by
    rw [hreverse] at hends
    simp only [List.getD_eq_getElem?_getD, hends]
  have hodd : (2 * n) % 10 = 1 := hfirst.symm.trans (hsame.trans hlast)
  omega

lemma halve {n : ℕ} (hn : 0 < n) (hp : (Nat.digits 10 n).Palindrome)
    (he : ∀ d ∈ Nat.digits 10 n, 2 ∣ d) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 m).Palindrome ∧ 2 * m = n ∧
      Nat.digits 10 m = (Nat.digits 10 n).map (· / 2) := by
  let m := Nat.ofDigits 10 ((Nat.digits 10 n).map (· / 2))
  have hbase : 1 < (10 : ℕ) := by decide
  have hn0 : n ≠ 0 := hn.ne'
  have hnonempty : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
  have hdouble : ∀ d ∈ Nat.digits 10 n, 2 * (d / 2) = d :=
    fun d hd => Nat.mul_div_cancel' (he d hd)
  have hm : 2 * m = n := by
    change 2 * Nat.ofDigits 10 ((Nat.digits 10 n).map (· / 2)) = n
    rw [Nat.mul_ofDigits, List.map_map]
    have hmap : (Nat.digits 10 n).map ((2 * ·) ∘ (· / 2)) = (Nat.digits 10 n).map id :=
      List.map_congr_left (fun d hd => hdouble d hd)
    rw [hmap, List.map_id, Nat.ofDigits_digits]
  have hdigits : Nat.digits 10 m = (Nat.digits 10 n).map (· / 2) := by
    change Nat.digits 10 (Nat.ofDigits 10 ((Nat.digits 10 n).map (· / 2))) = _
    apply Nat.digits_ofDigits 10 hbase
    · intro d hd
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hd
      exact (Nat.div_le_self e 2).trans_lt (Nat.digits_lt_base hbase he')
    · intro h
      rw [List.getLast_map]
      change (Nat.digits 10 n).getLast hnonempty / 2 ≠ 0
      have hlast : (Nat.digits 10 n).getLast hnonempty ≠ 0 :=
        Nat.getLast_digit_ne_zero 10 hn0
      have hlastdouble := hdouble _ (List.getLast_mem hnonempty)
      omega
  refine ⟨m, by omega, ?_, hm, hdigits⟩
  rw [hdigits]
  exact hp.map (· / 2)

/-- Terminal palindromes whose digits have greatest common power of two 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → IsDecimalPalindrome n → ¬ IsDecimalPalindrome (2*n) →
    (∀ d ∈ Nat.digits 10 n, 1 ∣ d) → (∃ d ∈ Nat.digits 10 n, ¬ 2 ∣ d) →
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] n)}.encard ≤ 12

/-- Terminal palindromes whose digits have greatest common power of two 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → IsDecimalPalindrome n → ¬ IsDecimalPalindrome (2*n) →
    (∀ d ∈ Nat.digits 10 n, 2 ∣ d) → (∃ d ∈ Nat.digits 10 n, ¬ 4 ∣ d) →
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] n)}.encard ≤ 11

/-- Terminal palindromes whose digits have greatest common power of two 4. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → IsDecimalPalindrome n → ¬ IsDecimalPalindrome (2*n) →
    (∀ d ∈ Nat.digits 10 n, 4 ∣ d) → (∃ d ∈ Nat.digits 10 n, ¬ 8 ∣ d) →
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] n)}.encard ≤ 10

/-- Terminal palindromes whose digits have greatest common power of two 8. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n → IsDecimalPalindrome n → ¬ IsDecimalPalindrome (2*n) →
    (∀ d ∈ Nat.digits 10 n, 8 ∣ d) → (∃ d ∈ Nat.digits 10 n, ¬ 16 ∣ d) →
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] n)}.encard ≤ 9


/- The constant 12 cannot be lowered. Only the displayed 53-term prefix
is used, with digit lists in least-significant-first order. -/
set_option maxHeartbeats 2400000 in
lemma sharp :
    12 ≤ {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] 10001)}.encard := by
  let D : ℕ → List ℕ := fun i =>
    ([[1,0,0,0,1],
      [2,0,0,0,2],
      [4,0,0,0,4],
      [8,0,0,0,8],
      [6,1,0,0,6,1],
      [7,7,0,0,7,7],
      [4,5,1,0,4,5,1],
      [5,0,6,0,5,0,6],
      [1,1,1,1,1,1,1,1],
      [2,2,2,2,2,2,2,2],
      [4,4,4,4,4,4,4,4],
      [8,8,8,8,8,8,8,8],
      [6,7,7,7,7,7,7,7,1],
      [7,4,5,5,5,5,5,5,8],
      [5,0,1,1,1,1,1,0,6,1],
      [6,6,1,2,2,2,2,1,6,6],
      [2,3,3,4,4,4,4,2,2,3,1],
      [3,6,5,6,8,8,8,6,5,6,3],
      [6,2,1,3,7,7,7,3,1,3,7],
      [3,6,2,6,4,5,5,7,2,5,3,1],
      [4,9,7,8,1,1,1,2,9,7,9,4],
      [8,8,5,8,4,2,2,3,7,5,9,9],
      [7,8,1,6,8,4,4,7,5,1,8,8,1],
      [8,6,0,8,3,2,9,1,4,8,9,6,9],
      [7,3,0,7,8,3,8,4,7,6,0,3,8,1],
      [8,1,4,7,4,1,3,3,1,5,8,3,1,9],
      [7,3,7,5,0,3,6,6,2,9,5,8,2,7,1],
      [8,0,0,4,6,2,9,2,9,2,6,3,0,1,9],
      [7,2,0,7,2,5,8,5,8,5,2,8,0,1,7,1],
      [8,9,1,7,0,8,3,4,4,4,8,0,8,1,9,8],
      [6,9,3,5,1,6,8,8,8,7,6,1,5,3,8,7,1],
      [7,6,2,9,6,7,4,6,7,6,5,8,6,8,1,7,8],
      [5,4,4,7,3,6,0,3,5,3,0,6,3,8,4,3,6,1],
      [6,0,8,1,2,0,7,3,8,8,3,6,9,1,2,8,0,7],
      [3,1,6,4,3,9,3,7,6,7,7,3,0,4,3,6,1,3,1],
      [4,4,7,0,7,3,4,0,4,5,4,1,4,3,7,0,8,4,4],
      [8,8,5,1,4,7,8,1,8,0,9,1,8,6,4,1,5,9,8],
      [6,8,1,3,8,3,7,3,7,1,7,3,6,4,9,2,0,8,7,1],
      [7,5,0,4,0,3,2,0,1,9,8,0,0,2,3,1,4,9,5,8],
      [5,1,0,9,1,6,4,0,1,7,8,2,0,4,6,1,8,9,0,6,1],
      [6,7,0,8,0,8,0,5,1,9,6,0,2,4,0,8,9,8,1,7,6],
      [2,5,2,6,0,7,1,9,3,9,2,0,4,9,0,6,0,7,2,4,3,1],
      [3,8,6,8,7,7,7,9,2,4,3,2,3,3,0,8,7,7,8,6,8,3],
      [6,6,3,7,5,5,6,0,6,7,5,5,7,5,9,5,5,5,7,3,7,7],
      [3,4,7,4,1,1,2,0,2,5,1,1,5,2,0,2,1,1,5,7,3,4,1],
      [4,8,0,2,7,2,3,2,2,7,6,2,6,7,2,2,3,2,6,1,1,9,4],
      [8,7,2,3,3,5,6,4,4,4,3,5,2,5,5,4,6,4,3,4,1,7,9],
      [7,5,4,7,6,9,2,9,9,9,5,0,6,9,9,8,2,0,7,7,3,4,8,1],
      [8,3,9,0,4,7,3,1,8,9,5,7,6,4,9,8,2,3,6,4,1,9,3,9],
      [7,7,8,2,8,3,7,3,6,9,0,4,4,0,9,7,4,6,3,9,1,8,7,7,1],
      [8,4,6,1,0,3,1,0,1,7,0,5,8,4,9,6,1,0,1,3,0,1,6,5,9],
      [7,0,3,3,0,6,2,0,2,3,0,0,7,0,0,4,3,0,2,6,0,2,2,0,8,1],
      [8,8,3,5,2,6,8,2,2,6,4,0,7,7,0,4,6,2,2,8,6,2,5,3,8,8]] : List (List ℕ))[i]?.getD []
  have check : ∀ i : Fin 53, (∀ d ∈ D i, d < 10) ∧ (D i).getLast? ≠ some 0 := by
    unfold D
    decide +kernel
  have move : ∀ i : Fin 52, Nat.ofDigits 10 (D i) + Nat.ofDigits 10 (D i).reverse =
      Nat.ofDigits 10 (D (i.val+1)) := by
    unfold D
    decide +kernel
  have digits (i : ℕ) (hi : i < 53) : Nat.digits 10 (Nat.ofDigits 10 (D i)) = D i := by
    obtain ⟨hl, hlast⟩ := check ⟨i,hi⟩
    apply Nat.digits_ofDigits 10 (by decide) _ hl
    intro h hz
    apply hlast
    change (D i).getLast? = some 0
    rw [List.getLast?_eq_some_getLast h, hz]
  have val (i : ℕ) (hi : i < 53) : reverseAndAdd^[i] 10001 = Nat.ofDigits 10 (D i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), reverseAndAdd, reverseDigits10, digits i (by omega)]
      exact move ⟨i,by omega⟩
  let S : Finset ℕ := {0,1,2,3,5,8,9,10,11,15,17,52}
  have good : ∀ i ∈ S, i < 53 ∧ (D i).reverse = D i := by
    unfold S D
    decide +kernel
  have hs : S.card = 12 := by unfold S; decide
  have card : (S : Set ℕ).encard = 12 := by simp [hs]
  rw [← card]
  apply Set.encard_le_encard
  intro i hi
  obtain ⟨hle, heq⟩ := good i hi
  change (Nat.digits 10 (reverseAndAdd^[i] 10001)).Palindrome
  rw [val i hle, digits i hle]
  exact List.Palindrome.of_reverse_eq heq


lemma carry_free {n : ℕ} (hn : 0 < n) (hp : IsDecimalPalindrome n)
    (hq : IsDecimalPalindrome (2*n)) :
    Nat.digits 10 (2*n) = (Nat.digits 10 n).map (2 * ·) := by
  apply twice_lists hp hq (fun _ hd => Nat.digits_lt_base (by decide) hd)
    (fun _ hd => Nat.digits_lt_base (by decide) hd) (same_length hn hp hq)
  rw [Nat.ofDigits_digits, Nat.ofDigits_digits]

lemma lift_bound (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    (r n : ℕ) (hn : 0 < n) (hp : IsDecimalPalindrome n)
    (he : ∀ d ∈ Nat.digits 10 n, 2^r ∣ d) :
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] n)}.encard + r ≤ 12 := by
  have hr : r < 4 := by
    by_contra! h
    exact four_limit hn (fun d hd => (pow_dvd_pow 2 h).trans (he d hd))
  by_cases hq : IsDecimalPalindrome (2*n)
  · have hs : ∀ d ∈ Nat.digits 10 (2*n), 2^(r+1) ∣ d := by
      rw [carry_free hn hp hq]
      intro d hd
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hd
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left _ (he e he')
    have ih := lift_bound h1 h2 h3 h4 (r+1) (2*n) (by omega) hq hs
    rw [visit_step hp, double_of_pal hp, add_assoc, add_comm (1 : ℕ∞)]
    simpa only [Nat.cast_add, Nat.cast_one] using ih
  · by_cases he' : ∀ d ∈ Nat.digits 10 n, 2^(r+1) ∣ d
    · have ih := lift_bound h1 h2 h3 h4 (r+1) n hn hp he'
      exact le_trans (add_le_add_right (Nat.cast_le.mpr (Nat.le_succ r)) _) ih
    · push Not at he'
      interval_cases r
      · simpa using h1 n hn hp hq he he'
      · exact le_trans (add_le_add_left (h2 n hn hp hq he he') _) (by norm_num)
      · exact le_trans (add_le_add_left (h3 n hn hp hq he he') _) (by norm_num)
      · exact le_trans (add_le_add_left (h4 n hn hp hq he he') _) (by norm_num)
termination_by 4-r
decreasing_by all_goals omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a090075.main := by
  classical
  intro h1 h2 h3 h4 k hk
  by_cases h : ∃ i : ℕ, IsDecimalPalindrome (reverseAndAdd^[i] k)
  · have hlo := start_at (k := k) (i := Nat.find h) (fun _ hj => Nat.find_min h hj)
    have hpos (j : ℕ) : 0 < reverseAndAdd^[j] k := by
      induction j with
      | zero => exact hk
      | succ j ih => rw [Function.iterate_succ_apply']; exact step_pos ih
    have hh := lift_bound h1 h2 h3 h4 0 _ (hpos _) (Nat.find_spec h) (by simp)
    exact hlo.trans (by simpa using hh)
  · have e : {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] k)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun i hi => h ⟨i,hi⟩
    simp [e]

/-- Necessity of all the bounds, even without the terminal condition.
Every common factor 2 in the digits buys one more predecessor. -/
lemma prepend (all : ∀ k : ℕ, 0 < k →
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] k)}.encard ≤ 12)
    (r n : ℕ) (hn : 0 < n) (hp : IsDecimalPalindrome n)
    (he : ∀ d ∈ Nat.digits 10 n, 2^r ∣ d) :
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] n)}.encard + r ≤ 12 := by
  induction r generalizing n with
  | zero => simpa using all n hn
  | succ r ih =>
    have even : ∀ d ∈ Nat.digits 10 n, 2 ∣ d := by
      intro d hd
      exact dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero r)) (he d hd)
    obtain ⟨m, hm, hpal, heq, hdig⟩ := halve hn hp even
    have div : ∀ d ∈ Nat.digits 10 m, 2^r ∣ d := by
      rw [hdig]
      intro d hd
      obtain ⟨e,he',rfl⟩ := List.mem_map.mp hd
      obtain ⟨b,hb⟩ := he e he'
      refine ⟨b, ?_⟩
      rw [hb, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hi := ih m hm hpal div
    rw [visit_step hpal, double_of_pal hpal, heq, add_assoc, add_comm (1 : ℕ∞)] at hi
    simpa only [Nat.cast_succ] using hi

theorem necessary (all : ∀ k : ℕ, 0 < k →
    {m : ℕ | IsDecimalPalindrome (reverseAndAdd^[m] k)}.encard ≤ 12) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn _ _ _ _
    exact all n hn
  · intro n hn hp _ he _
    have h := prepend all 1 n hn hp he
    exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp (by norm_num at h ⊢; exact h)
  · intro n hn hp _ he _
    have h := prepend all 2 n hn hp he
    exact (ENat.add_le_add_iff_right (by simp : (2 : ℕ∞) ≠ ⊤)).mp (by norm_num at h ⊢; exact h)
  · intro n hn hp _ he _
    have h := prepend all 3 n hn hp he
    exact (ENat.add_le_add_iff_right (by simp : (3 : ℕ∞) ≠ ⊤)).mp (by norm_num at h ⊢; exact h)

end OMA.R_oeis_a090075_R1
