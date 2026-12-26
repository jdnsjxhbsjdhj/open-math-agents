import OMAReductions.R_oeis_a063108_R1

/-! Bounded coalescence of A063108 via a decimal crossing.

The parent reduction by samyycX bounds the meeting point by 10^20. Asieke's
earlier root submission (PR #128575) used repunit crossings. Here the barrier
is 21111111111111111111. Below its leading-two block, at most eighteen entry
offsets are possible. Within that block, deleting the maximal common run of
ones leaves a suffix of at most eighteen digits with digit-product multiplier
two. Both children ask about reaching the same point before the parent's bound.
-/

namespace OMA.DigitBarrier
open OMA.S_oeis_a063108 OMA.R_oeis_a063108_R1

theorem product_join {p r k : ℕ} (hr : r < 10^k) :
    prodNonzeroDigits (p*10^k+r) = prodNonzeroDigits p * prodNonzeroDigits r := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [show prodNonzeroDigits 0 = 1 by decide]
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) r).2 hr
  have hd := Nat.digits_append_zeroes_append_digits
    (b := 10) (k := k - (Nat.digits 10 r).length) (m := p) (n := r)
    (by decide) (by omega)
  rw [Nat.add_sub_of_le hlen, Nat.mul_comm (10^k) p, add_comm r] at hd
  simp [prodNonzeroDigits, ← hd, List.filter_append, List.prod_append, mul_comm]

theorem append_digit {p d : ℕ} (hd : d < 10) :
    prodNonzeroDigits (10*p+d) = prodNonzeroDigits p * max 1 d := by
  have hsingle : prodNonzeroDigits d = max 1 d := by
    interval_cases d <;> decide
  simpa [hsingle, Nat.mul_comm] using product_join (p:=p) (k:=1) hd

theorem first_crossing {B s : ℕ} (hs : s < B) :
    ∃ n : ℕ, step^[n] s < B ∧ B ≤ step (step^[n] s) := by
  let P := fun n : ℕ => B ≤ step^[n] s
  have ex : ∃ n, P n := ⟨B, by dsimp [P]; have := iterate_ge B s; omega⟩
  have he := Nat.find_spec ex
  cases hn : Nat.find ex with
  | zero => simp [P, hn, Nat.not_le_of_lt hs] at he
  | succ n =>
    have hh := Nat.find_min ex (m:=n) (by omega)
    refine ⟨n, Nat.lt_of_not_ge hh, ?_⟩
    simpa only [P, hn, Function.iterate_succ_apply'] using he

theorem small_product {x h : ℕ} (hx : x < 10^h) : prodNonzeroDigits x ≤ 9^h := by
  have := step_bound hx
  simp only [step] at this
  omega

theorem double_small_product {x h : ℕ} (hx : x < 2*10^h) :
    prodNonzeroDigits x ≤ 9^h := by
  by_cases h0 : x < 10^h
  · exact small_product h0
  let r := x - 10^h
  have hr : r < 10^h := by dsimp [r]; omega
  have he : 1*10^h+r = x := by dsimp [r]; omega
  have hh := product_join (p:=1) hr
  rw [he, show prodNonzeroDigits 1 = 1 by decide, one_mul] at hh
  exact hh ▸ small_product hr

theorem upper_crossing_two {x : ℕ} (h0 : 20000000000000000000 ≤ x)
    (hx : x < 21111111111111111111) : step x ≤ 21300189270593998241 := by
  by_cases h1 : x < 21000000000000000000
  · let r := x - 20000000000000000000
    have hr : r < 10^18 := by dsimp [r]; omega
    have hr' : r < 10^19 := by omega
    have he : 2*10^19+r = x := by dsimp [r]; omega
    have hh := product_join (p:=2) hr'
    rw [he, show prodNonzeroDigits 2 = 2 by decide] at hh
    have hc := small_product hr
    norm_num at hc
    unfold step
    omega
  · let r := x - 21000000000000000000
    have hr : r < 2*10^17 := by dsimp [r]; omega
    have hr' : r < 10^18 := by omega
    have he : 21*10^18+r = x := by dsimp [r]; omega
    have hh := product_join (p:=21) hr'
    rw [he, show prodNonzeroDigits 21 = 2 by decide] at hh
    have hc := double_small_product hr
    norm_num at hc
    unfold step
    omega

theorem repunit_succ (h : ℕ) :
    (10^(h+1)-1)/9 = 10^h + (10^h-1)/9 := by
  have hh : 0 < 10^h := by positivity
  rw [pow_succ]
  omega

theorem repunit_lt (h : ℕ) : (10^h-1)/9 < 10^h := by
  have hh : 0 < 10^h := by positivity
  omega

/-- Strip each common leading one until the first low decimal digit of the crossing.
Here the leading decimal block outside the suffix has digit product two. -/
theorem double_suffix (k x : ℕ) (hx : x < (10^k-1)/9)
    (hc : (10^k-1)/9 ≤ x+2*prodNonzeroDigits x) :
    ∃ t u : ℕ, t < k ∧ u < 10^t ∧ (10^(t+1)-1)/9 ≤ u+2*prodNonzeroDigits u ∧
      x+2*prodNonzeroDigits x - (10^k-1)/9 = u+2*prodNonzeroDigits u - (10^(t+1)-1)/9 := by
  induction k generalizing x with
  | zero => simp at hx
  | succ k ih =>
    by_cases h0 : x < 10^k
    · exact ⟨k,x,by omega,h0,hc,rfl⟩
    let v := x - 10^k
    have he : 10^k+v = x := by dsimp [v]; omega
    have hv : v < (10^k-1)/9 := by rw [repunit_succ] at hx; omega
    have hp := product_join (p:=1) (hv.trans (repunit_lt k))
    rw [one_mul, he, show prodNonzeroDigits 1 = 1 by decide, one_mul] at hp
    rw [repunit_succ] at hc ⊢
    obtain ⟨t,u,ht,hu,hh,hu'⟩ := ih v hv (by omega)
    exact ⟨t,u,by omega,hu,hh,by omega⟩

theorem crossing_family {x : ℕ} (hx : x < 21111111111111111111)
    (hc : 21111111111111111111 ≤ step x) :
    (∃ u : ℕ, u < 10^19 ∧ (10^20-1)/9 ≤ step u ∧
      step x = 21111111111111111111 + (step u - (10^20-1)/9)) ∨
    (∃ t u : ℕ, t ≤ 18 ∧ u < 10^t ∧ (10^(t+1)-1)/9 ≤ u+2*prodNonzeroDigits u ∧
      u+2*prodNonzeroDigits u-(10^(t+1)-1)/9 ≤ 189078159482887130 ∧
      step x = 21111111111111111111 + (u+2*prodNonzeroDigits u-(10^(t+1)-1)/9)) := by
  by_cases h0 : x < 20000000000000000000
  · have hlow : 10^19 ≤ x := by
      by_contra! hh
      have hsize := step_bound hh
      norm_num at hsize
      omega
    let u := x-10^19
    have hu : u < 10^19 := by dsimp [u]; omega
    have he : 10^19+u=x := by dsimp [u]; omega
    have hh := step_shift hu
    rw [he] at hh
    exact Or.inl ⟨u,hu,by omega,by omega⟩
  · let r := x-20000000000000000000
    have hr : r < (10^19-1)/9 := by dsimp [r]; omega
    have he : 2*10^19+r=x := by dsimp [r]; omega
    have hp := product_join (p:=2) (hr.trans (repunit_lt 19))
    rw [he, show prodNonzeroDigits 2 = 2 by decide] at hp
    have cap := upper_crossing_two (by omega) hx
    simp only [step, hp] at hc cap ⊢
    obtain ⟨t,u,ht,hu,hh,heq⟩ := double_suffix 19 r hr (by omega)
    exact Or.inr ⟨t,u,by omega,hu,hh,by omega,by omega⟩

/-- A decimal word with maximal product is all nines. The second largest
product changes exactly one digit to eight. All other products have the stated gap. -/
theorem near_nines (h u : ℕ) (hu : u < 10^h) :
    (u+1 = 10^h ∧ prodNonzeroDigits u = 9^h) ∨
    (∃ j < h, u+1+10^j = 10^h ∧ 9*prodNonzeroDigits u = 8*9^h) ∨
    81*prodNonzeroDigits u ≤ 64*9^h := by
  induction h generalizing u with
  | zero =>
    have he : u=0 := by simpa using hu
    subst u
    decide
  | succ h ih =>
    let a := u/10
    let d := u%10
    have he : 10*a+d=u := by dsimp [a,d]; omega
    have hd : d<10 := Nat.mod_lt _ (by decide)
    have ha : a<10^h := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).2 (by simpa [pow_succ] using hu)
    have hp := append_digit (p:=a) hd
    rw [he] at hp
    rw [pow_succ 10, pow_succ 9]
    rcases ih a ha with ⟨hA,hP⟩ | ⟨j,hj,hA,hP⟩ | hP
    · by_cases h9 : d=9
      · exact Or.inl ⟨by omega,by simpa [hP,h9] using hp⟩
      by_cases h8 : d=8
      · exact Or.inr (Or.inl ⟨0,by omega,by simp; omega,by rw [hp,h8,hP, show max 1 (8:ℕ) = 8 by decide]; omega⟩)
      have h7 : max 1 d ≤ 7 := by omega
      have hh := Nat.mul_le_mul_left (prodNonzeroDigits a) h7
      exact Or.inr (Or.inr (by omega))
    · by_cases h9 : d=9
      · refine Or.inr (Or.inl ⟨j+1,by omega,?_,?_⟩)
        · rw [pow_succ]; omega
        · rw [hp,h9, show max 1 (9:ℕ) = 9 by decide]; omega
      have h8 : max 1 d ≤ 8 := by omega
      have hh := Nat.mul_le_mul_left (prodNonzeroDigits a) h8
      exact Or.inr (Or.inr (by omega))
    · have h9 : max 1 d ≤ 9 := by omega
      have hh := Nat.mul_le_mul_left (prodNonzeroDigits a) h9
      exact Or.inr (Or.inr (by omega))

theorem single_offset_form {u : ℕ} (hu : u < 10^19) (hc : (10^20-1)/9 ≤ step u) :
    step u - (10^20-1)/9 = 239740606561880977 ∨
    ∃ j : Fin 17, step u - (10^20-1)/9 + 10^(j:ℕ) = 89645971264881856 := by
  simp only [step] at hc ⊢
  rcases near_nines 19 u hu with ⟨hA,hP⟩ | ⟨j,hj,hA,hP⟩ | hP
  · exact Or.inl (by omega)
  · have hj' : j < 17 := by
      by_contra! hj'
      have he : j = 17 ∨ j = 18 := by omega
      rcases he with rfl | rfl <;> omega
    exact Or.inr ⟨⟨j,hj'⟩,by simp; omega⟩
  · omega

end OMA.DigitBarrier

namespace OMA.R_oeis_a063108_R1_H2_R1
open OMA.S_oeis_a063108 OMA.DigitBarrier

/-- Check the eighteen entry offsets arriving from the leading-one block. -/
def H1 : Prop := ∀ r : ℕ,
  (r = 239740606561880977 ∨ ∃ j : Fin 17, r+10^(j:ℕ) = 89645971264881856) →
  ∃ n : ℕ, step^[n] (21111111111111111111+r) = 40002000529377945765

/-- Check the entries from the leading-two block after deleting the common
ones and the first differing digit. -/
def H2 : Prop := ∀ t u : ℕ, t ≤ 18 → u < 10^t →
  (10^(t+1)-1)/9 ≤ u+2*prodNonzeroDigits u →
  u+2*prodNonzeroDigits u-(10^(t+1)-1)/9 ≤ 189078159482887130 →
  ∃ n : ℕ, step^[n] (21111111111111111111 + (u+2*prodNonzeroDigits u-(10^(t+1)-1)/9)) =
    40002000529377945765

theorem main : H1 → H2 → OMA.R_oeis_a063108_R1.H2 := by
  intro hs hd
  have common {s : ℕ} (hb : s ≤ 9^20) : ∃ i : ℕ, step^[i] s = 40002000529377945765 := by
    obtain ⟨n,hn,hx⟩ := first_crossing (show s < 21111111111111111111 by omega)
    obtain ⟨j,hj⟩ : ∃ j : ℕ, step^[j] (step (step^[n] s)) = 40002000529377945765 := by
      rcases crossing_family hn hx with ⟨u,hu,hc,he⟩ | ⟨t,u,ht,hu,hc,hbound,he⟩
      · rw [he]; exact hs _ (single_offset_form hu hc)
      · rw [he]; exact hd t u ht hu hc hbound
    exact ⟨j+(n+1),by simpa only [Function.iterate_add_apply,Function.iterate_succ_apply'] using hj⟩
  intro s _ hu
  obtain ⟨i,hi⟩ := common hu
  obtain ⟨j,hj⟩ := common (s:=1) (by decide)
  exact ⟨i,j,hi.trans hj.symm,hi ▸ (by decide)⟩

end OMA.R_oeis_a063108_R1_H2_R1
